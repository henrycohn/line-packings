module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13229Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13229Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 13229 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box13229_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row13229Pattern row13229Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box13229_3_start : Option (Grid 12) := box13229_3_startRows.map Grid.ofRows
private theorem box13229_3_start_eq : (some (angleStart row13229Pattern row13229Cuts (204896190859312, 205265626766245))) = box13229_3_start := by decide +kernel

private def box13229_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_3_start.bind (run row13229Orientation.signs 12 0x42a6a2962130321092a6a29692a661a4b694a08321303210))).map Grid.toRows)
private def box13229_3_gram0_run0 : Option (Grid 12) := box13229_3_gram0_run0Rows.map Grid.ofRows
private theorem box13229_3_gram0_run0_eq : (box13229_3_start.bind (run row13229Orientation.signs 12 0x42a6a2962130321092a6a29692a661a4b694a08321303210)) = box13229_3_gram0_run0 := by decide +kernel

private theorem box13229_3_gram0_run : box13229_3_start.bind (run row13229Orientation.signs 12 0x42a6a2962130321092a6a29692a661a4b694a08321303210) = box13229_3_gram0_run0 :=
  box13229_3_gram0_run0_eq

private def box13229_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_3_gram0_run0 0 0 3 10 (-111046945961444) false).map Grid.toRows)
private def box13229_3_gram0_left : Option (Grid 12) := box13229_3_gram0_leftRows.map Grid.ofRows
private theorem box13229_3_gram0_left_eq : splitChild? row13229Orientation.signs box13229_3_gram0_run0 0 0 3 10 (-111046945961444) false = box13229_3_gram0_left := by decide +kernel

private def box13229_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_3_gram0_run0 0 0 3 10 (-111046945961444) true).map Grid.toRows)
private def box13229_3_gram0_right : Option (Grid 12) := box13229_3_gram0_rightRows.map Grid.ofRows
private theorem box13229_3_gram0_right_eq : splitChild? row13229Orientation.signs box13229_3_gram0_run0 0 0 3 10 (-111046945961444) true = box13229_3_gram0_right := by decide +kernel

private def box13229_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_3_gram0_left.bind (run row13229Orientation.signs 3 0xa073ba4343a1))).map Grid.toRows)
private def box13229_3_gram1_run0 : Option (Grid 12) := box13229_3_gram1_run0Rows.map Grid.ofRows
private theorem box13229_3_gram1_run0_eq : (box13229_3_gram0_left.bind (run row13229Orientation.signs 3 0xa073ba4343a1)) = box13229_3_gram1_run0 := by decide +kernel

private theorem box13229_3_gram1_run : box13229_3_gram0_left.bind (run row13229Orientation.signs 3 0xa073ba4343a1) = box13229_3_gram1_run0 :=
  box13229_3_gram1_run0_eq

private def box13229_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_3_gram1_run0 0 0 3 4 (77820545077853) false).map Grid.toRows)
private def box13229_3_gram1_left : Option (Grid 12) := box13229_3_gram1_leftRows.map Grid.ofRows
private theorem box13229_3_gram1_left_eq : splitChild? row13229Orientation.signs box13229_3_gram1_run0 0 0 3 4 (77820545077853) false = box13229_3_gram1_left := by decide +kernel

private def box13229_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_3_gram1_run0 0 0 3 4 (77820545077853) true).map Grid.toRows)
private def box13229_3_gram1_right : Option (Grid 12) := box13229_3_gram1_rightRows.map Grid.ofRows
private theorem box13229_3_gram1_right_eq : splitChild? row13229Orientation.signs box13229_3_gram1_run0 0 0 3 4 (77820545077853) true = box13229_3_gram1_right := by decide +kernel

private def box13229_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_3_gram1_left.bind (run row13229Orientation.signs 2 0xb3a7a394))).map Grid.toRows)
private def box13229_3_gram2_run0 : Option (Grid 12) := box13229_3_gram2_run0Rows.map Grid.ofRows
private theorem box13229_3_gram2_run0_eq : (box13229_3_gram1_left.bind (run row13229Orientation.signs 2 0xb3a7a394)) = box13229_3_gram2_run0 := by decide +kernel

private theorem box13229_3_gram2_run : box13229_3_gram1_left.bind (run row13229Orientation.signs 2 0xb3a7a394) = box13229_3_gram2_run0 :=
  box13229_3_gram2_run0_eq

private def box13229_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_3_gram2_run0 0 0 3 10 (-145795139040922) false).map Grid.toRows)
private def box13229_3_gram2_left : Option (Grid 12) := box13229_3_gram2_leftRows.map Grid.ofRows
private theorem box13229_3_gram2_left_eq : splitChild? row13229Orientation.signs box13229_3_gram2_run0 0 0 3 10 (-145795139040922) false = box13229_3_gram2_left := by decide +kernel

private def box13229_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_3_gram2_run0 0 0 3 10 (-145795139040922) true).map Grid.toRows)
private def box13229_3_gram2_right : Option (Grid 12) := box13229_3_gram2_rightRows.map Grid.ofRows
private theorem box13229_3_gram2_right_eq : splitChild? row13229Orientation.signs box13229_3_gram2_run0 0 0 3 10 (-145795139040922) true = box13229_3_gram2_right := by decide +kernel

private def box13229_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_3_gram2_left.bind (run row13229Orientation.signs 13 0x63b9b9a4b6a4ba73b3a7ba73b3a763a460a3a083ba73ba4363a1))).map Grid.toRows)
private def box13229_3_gram3_run0 : Option (Grid 12) := box13229_3_gram3_run0Rows.map Grid.ofRows
private theorem box13229_3_gram3_run0_eq : (box13229_3_gram2_left.bind (run row13229Orientation.signs 13 0x63b9b9a4b6a4ba73b3a7ba73b3a763a460a3a083ba73ba4363a1)) = box13229_3_gram3_run0 := by decide +kernel

private theorem box13229_3_gram3_run : box13229_3_gram2_left.bind (run row13229Orientation.signs 13 0x63b9b9a4b6a4ba73b3a7ba73b3a763a460a3a083ba73ba4363a1) = box13229_3_gram3_run0 :=
  box13229_3_gram3_run0_eq

private def box13229_3_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_3_gram3_run0 0 0 3 4 (47324405117247) false).map Grid.toRows)
private def box13229_3_gram3_left : Option (Grid 12) := box13229_3_gram3_leftRows.map Grid.ofRows
private theorem box13229_3_gram3_left_eq : splitChild? row13229Orientation.signs box13229_3_gram3_run0 0 0 3 4 (47324405117247) false = box13229_3_gram3_left := by decide +kernel

private def box13229_3_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_3_gram3_run0 0 0 3 4 (47324405117247) true).map Grid.toRows)
private def box13229_3_gram3_right : Option (Grid 12) := box13229_3_gram3_rightRows.map Grid.ofRows
private theorem box13229_3_gram3_right_eq : splitChild? row13229Orientation.signs box13229_3_gram3_run0 0 0 3 4 (47324405117247) true = box13229_3_gram3_right := by decide +kernel

private def box13229_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_3_gram3_left.bind (run row13229Orientation.signs 30 0x432032b942a992a6a29692b3b94332903260b3a792a690a6a296ba6492b34063b943b64390436043a0313260b3a790a693a463a4a394639460434031))).map Grid.toRows)
private def box13229_3_gram4_run0 : Option (Grid 12) := box13229_3_gram4_run0Rows.map Grid.ofRows
private theorem box13229_3_gram4_run0_eq : (box13229_3_gram3_left.bind (run row13229Orientation.signs 30 0x432032b942a992a6a29692b3b94332903260b3a792a690a6a296ba6492b34063b943b64390436043a0313260b3a790a693a463a4a394639460434031)) = box13229_3_gram4_run0 := by decide +kernel

private theorem box13229_3_gram4_run : box13229_3_gram3_left.bind (run row13229Orientation.signs 30 0x432032b942a992a6a29692b3b94332903260b3a792a690a6a296ba6492b34063b943b64390436043a0313260b3a790a693a463a4a394639460434031) = box13229_3_gram4_run0 :=
  box13229_3_gram4_run0_eq

def box13229_3_gram4 : Tree 12 := .close 30 0x432032b942a992a6a29692b3b94332903260b3a792a690a6a296ba6492b34063b943b64390436043a0313260b3a790a693a463a4a394639460434031
private theorem box13229_3_gram4_checked : box13229_3_gram4.checkToFrom row13229Orientation.signs (fun _ => false) box13229_3_gram3_left = true :=
  Tree.checkToFrom_close_eq box13229_3_gram4_run (by decide +kernel)

private def box13229_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_3_gram3_right.bind (run row13229Orientation.signs 1 0x94a3))).map Grid.toRows)
private def box13229_3_gram5_run0 : Option (Grid 12) := box13229_3_gram5_run0Rows.map Grid.ofRows
private theorem box13229_3_gram5_run0_eq : (box13229_3_gram3_right.bind (run row13229Orientation.signs 1 0x94a3)) = box13229_3_gram5_run0 := by decide +kernel

private theorem box13229_3_gram5_run : box13229_3_gram3_right.bind (run row13229Orientation.signs 1 0x94a3) = box13229_3_gram5_run0 :=
  box13229_3_gram5_run0_eq

def box13229_3_gram5 : Tree 12 := .close 1 0x94a3
private theorem box13229_3_gram5_checked : box13229_3_gram5.checkToFrom row13229Orientation.signs (fun _ => false) box13229_3_gram3_right = true :=
  Tree.checkToFrom_close_eq box13229_3_gram5_run (by decide +kernel)

def box13229_3_gram3 : Tree 12 := .split 13 0x63b9b9a4b6a4ba73b3a7ba73b3a763a460a3a083ba73ba4363a1 3 4 (47324405117247) box13229_3_gram4 box13229_3_gram5
private theorem box13229_3_gram3_checked : box13229_3_gram3.checkToFrom row13229Orientation.signs (fun _ => false) box13229_3_gram2_left = true :=
  Tree.checkToFrom_split_eq box13229_3_gram3_run box13229_3_gram3_left_eq box13229_3_gram3_right_eq box13229_3_gram4_checked box13229_3_gram5_checked

private def box13229_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_3_gram2_right.bind (run row13229Orientation.signs 2 0xb07370a3))).map Grid.toRows)
private def box13229_3_gram6_run0 : Option (Grid 12) := box13229_3_gram6_run0Rows.map Grid.ofRows
private theorem box13229_3_gram6_run0_eq : (box13229_3_gram2_right.bind (run row13229Orientation.signs 2 0xb07370a3)) = box13229_3_gram6_run0 := by decide +kernel

private theorem box13229_3_gram6_run : box13229_3_gram2_right.bind (run row13229Orientation.signs 2 0xb07370a3) = box13229_3_gram6_run0 :=
  box13229_3_gram6_run0_eq

private def box13229_3_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_3_gram6_run0 0 0 3 4 (47324405117247) false).map Grid.toRows)
private def box13229_3_gram6_left : Option (Grid 12) := box13229_3_gram6_leftRows.map Grid.ofRows
private theorem box13229_3_gram6_left_eq : splitChild? row13229Orientation.signs box13229_3_gram6_run0 0 0 3 4 (47324405117247) false = box13229_3_gram6_left := by decide +kernel

private def box13229_3_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_3_gram6_run0 0 0 3 4 (47324405117247) true).map Grid.toRows)
private def box13229_3_gram6_right : Option (Grid 12) := box13229_3_gram6_rightRows.map Grid.ofRows
private theorem box13229_3_gram6_right_eq : splitChild? row13229Orientation.signs box13229_3_gram6_run0 0 0 3 4 (47324405117247) true = box13229_3_gram6_right := by decide +kernel

private def box13229_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_3_gram6_left.bind (run row13229Orientation.signs 1 0x6394))).map Grid.toRows)
private def box13229_3_gram7_run0 : Option (Grid 12) := box13229_3_gram7_run0Rows.map Grid.ofRows
private theorem box13229_3_gram7_run0_eq : (box13229_3_gram6_left.bind (run row13229Orientation.signs 1 0x6394)) = box13229_3_gram7_run0 := by decide +kernel

private theorem box13229_3_gram7_run : box13229_3_gram6_left.bind (run row13229Orientation.signs 1 0x6394) = box13229_3_gram7_run0 :=
  box13229_3_gram7_run0_eq

private def box13229_3_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_3_gram7_run0 0 0 3 10 (-128421042501183) false).map Grid.toRows)
private def box13229_3_gram7_left : Option (Grid 12) := box13229_3_gram7_leftRows.map Grid.ofRows
private theorem box13229_3_gram7_left_eq : splitChild? row13229Orientation.signs box13229_3_gram7_run0 0 0 3 10 (-128421042501183) false = box13229_3_gram7_left := by decide +kernel

private def box13229_3_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_3_gram7_run0 0 0 3 10 (-128421042501183) true).map Grid.toRows)
private def box13229_3_gram7_right : Option (Grid 12) := box13229_3_gram7_rightRows.map Grid.ofRows
private theorem box13229_3_gram7_right_eq : splitChild? row13229Orientation.signs box13229_3_gram7_run0 0 0 3 10 (-128421042501183) true = box13229_3_gram7_right := by decide +kernel

private def box13229_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_3_gram7_left.bind (run row13229Orientation.signs 3 0xb3a763a4ba43))).map Grid.toRows)
private def box13229_3_gram8_run0 : Option (Grid 12) := box13229_3_gram8_run0Rows.map Grid.ofRows
private theorem box13229_3_gram8_run0_eq : (box13229_3_gram7_left.bind (run row13229Orientation.signs 3 0xb3a763a4ba43)) = box13229_3_gram8_run0 := by decide +kernel

private theorem box13229_3_gram8_run : box13229_3_gram7_left.bind (run row13229Orientation.signs 3 0xb3a763a4ba43) = box13229_3_gram8_run0 :=
  box13229_3_gram8_run0_eq

private def box13229_3_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_3_gram8_run0 0 0 3 4 (32076335136944) false).map Grid.toRows)
private def box13229_3_gram8_left : Option (Grid 12) := box13229_3_gram8_leftRows.map Grid.ofRows
private theorem box13229_3_gram8_left_eq : splitChild? row13229Orientation.signs box13229_3_gram8_run0 0 0 3 4 (32076335136944) false = box13229_3_gram8_left := by decide +kernel

private def box13229_3_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_3_gram8_run0 0 0 3 4 (32076335136944) true).map Grid.toRows)
private def box13229_3_gram8_right : Option (Grid 12) := box13229_3_gram8_rightRows.map Grid.ofRows
private theorem box13229_3_gram8_right_eq : splitChild? row13229Orientation.signs box13229_3_gram8_run0 0 0 3 4 (32076335136944) true = box13229_3_gram8_right := by decide +kernel

private def box13229_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_3_gram8_left.bind (run row13229Orientation.signs 11 0x32b4326442b3b2634263b6433260634063a460434031))).map Grid.toRows)
private def box13229_3_gram9_run0 : Option (Grid 12) := box13229_3_gram9_run0Rows.map Grid.ofRows
private theorem box13229_3_gram9_run0_eq : (box13229_3_gram8_left.bind (run row13229Orientation.signs 11 0x32b4326442b3b2634263b6433260634063a460434031)) = box13229_3_gram9_run0 := by decide +kernel

private theorem box13229_3_gram9_run : box13229_3_gram8_left.bind (run row13229Orientation.signs 11 0x32b4326442b3b2634263b6433260634063a460434031) = box13229_3_gram9_run0 :=
  box13229_3_gram9_run0_eq

def box13229_3_gram9 : Tree 12 := .close 11 0x32b4326442b3b2634263b6433260634063a460434031
private theorem box13229_3_gram9_checked : box13229_3_gram9.checkToFrom row13229Orientation.signs (fun _ => false) box13229_3_gram8_left = true :=
  Tree.checkToFrom_close_eq box13229_3_gram9_run (by decide +kernel)

private def box13229_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_3_gram8_right.bind (run row13229Orientation.signs 3 0x643060434031))).map Grid.toRows)
private def box13229_3_gram10_run0 : Option (Grid 12) := box13229_3_gram10_run0Rows.map Grid.ofRows
private theorem box13229_3_gram10_run0_eq : (box13229_3_gram8_right.bind (run row13229Orientation.signs 3 0x643060434031)) = box13229_3_gram10_run0 := by decide +kernel

private theorem box13229_3_gram10_run : box13229_3_gram8_right.bind (run row13229Orientation.signs 3 0x643060434031) = box13229_3_gram10_run0 :=
  box13229_3_gram10_run0_eq

def box13229_3_gram10 : Tree 12 := .close 3 0x643060434031
private theorem box13229_3_gram10_checked : box13229_3_gram10.checkToFrom row13229Orientation.signs (fun _ => false) box13229_3_gram8_right = true :=
  Tree.checkToFrom_close_eq box13229_3_gram10_run (by decide +kernel)

def box13229_3_gram8 : Tree 12 := .split 3 0xb3a763a4ba43 3 4 (32076335136944) box13229_3_gram9 box13229_3_gram10
private theorem box13229_3_gram8_checked : box13229_3_gram8.checkToFrom row13229Orientation.signs (fun _ => false) box13229_3_gram7_left = true :=
  Tree.checkToFrom_split_eq box13229_3_gram8_run box13229_3_gram8_left_eq box13229_3_gram8_right_eq box13229_3_gram9_checked box13229_3_gram10_checked

private def box13229_3_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_3_gram7_right.bind (run row13229Orientation.signs 1 0x63a4))).map Grid.toRows)
private def box13229_3_gram11_run0 : Option (Grid 12) := box13229_3_gram11_run0Rows.map Grid.ofRows
private theorem box13229_3_gram11_run0_eq : (box13229_3_gram7_right.bind (run row13229Orientation.signs 1 0x63a4)) = box13229_3_gram11_run0 := by decide +kernel

private theorem box13229_3_gram11_run : box13229_3_gram7_right.bind (run row13229Orientation.signs 1 0x63a4) = box13229_3_gram11_run0 :=
  box13229_3_gram11_run0_eq

private def box13229_3_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_3_gram11_run0 0 0 3 4 (32076335136944) false).map Grid.toRows)
private def box13229_3_gram11_left : Option (Grid 12) := box13229_3_gram11_leftRows.map Grid.ofRows
private theorem box13229_3_gram11_left_eq : splitChild? row13229Orientation.signs box13229_3_gram11_run0 0 0 3 4 (32076335136944) false = box13229_3_gram11_left := by decide +kernel

private def box13229_3_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_3_gram11_run0 0 0 3 4 (32076335136944) true).map Grid.toRows)
private def box13229_3_gram11_right : Option (Grid 12) := box13229_3_gram11_rightRows.map Grid.ofRows
private theorem box13229_3_gram11_right_eq : splitChild? row13229Orientation.signs box13229_3_gram11_run0 0 0 3 4 (32076335136944) true = box13229_3_gram11_right := by decide +kernel

private def box13229_3_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_3_gram11_left.bind (run row13229Orientation.signs 15 0x432032b44263b2433240b3a7b2a34263ba433260b3a763a4ba4360434031))).map Grid.toRows)
private def box13229_3_gram12_run0 : Option (Grid 12) := box13229_3_gram12_run0Rows.map Grid.ofRows
private theorem box13229_3_gram12_run0_eq : (box13229_3_gram11_left.bind (run row13229Orientation.signs 15 0x432032b44263b2433240b3a7b2a34263ba433260b3a763a4ba4360434031)) = box13229_3_gram12_run0 := by decide +kernel

private theorem box13229_3_gram12_run : box13229_3_gram11_left.bind (run row13229Orientation.signs 15 0x432032b44263b2433240b3a7b2a34263ba433260b3a763a4ba4360434031) = box13229_3_gram12_run0 :=
  box13229_3_gram12_run0_eq

def box13229_3_gram12 : Tree 12 := .close 15 0x432032b44263b2433240b3a7b2a34263ba433260b3a763a4ba4360434031
private theorem box13229_3_gram12_checked : box13229_3_gram12.checkToFrom row13229Orientation.signs (fun _ => false) box13229_3_gram11_left = true :=
  Tree.checkToFrom_close_eq box13229_3_gram12_run (by decide +kernel)

private def box13229_3_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_3_gram11_right.bind (run row13229Orientation.signs 4 0x643063a460434031))).map Grid.toRows)
private def box13229_3_gram13_run0 : Option (Grid 12) := box13229_3_gram13_run0Rows.map Grid.ofRows
private theorem box13229_3_gram13_run0_eq : (box13229_3_gram11_right.bind (run row13229Orientation.signs 4 0x643063a460434031)) = box13229_3_gram13_run0 := by decide +kernel

private theorem box13229_3_gram13_run : box13229_3_gram11_right.bind (run row13229Orientation.signs 4 0x643063a460434031) = box13229_3_gram13_run0 :=
  box13229_3_gram13_run0_eq

def box13229_3_gram13 : Tree 12 := .close 4 0x643063a460434031
private theorem box13229_3_gram13_checked : box13229_3_gram13.checkToFrom row13229Orientation.signs (fun _ => false) box13229_3_gram11_right = true :=
  Tree.checkToFrom_close_eq box13229_3_gram13_run (by decide +kernel)

def box13229_3_gram11 : Tree 12 := .split 1 0x63a4 3 4 (32076335136944) box13229_3_gram12 box13229_3_gram13
private theorem box13229_3_gram11_checked : box13229_3_gram11.checkToFrom row13229Orientation.signs (fun _ => false) box13229_3_gram7_right = true :=
  Tree.checkToFrom_split_eq box13229_3_gram11_run box13229_3_gram11_left_eq box13229_3_gram11_right_eq box13229_3_gram12_checked box13229_3_gram13_checked

def box13229_3_gram7 : Tree 12 := .split 1 0x6394 3 10 (-128421042501183) box13229_3_gram8 box13229_3_gram11
private theorem box13229_3_gram7_checked : box13229_3_gram7.checkToFrom row13229Orientation.signs (fun _ => false) box13229_3_gram6_left = true :=
  Tree.checkToFrom_split_eq box13229_3_gram7_run box13229_3_gram7_left_eq box13229_3_gram7_right_eq box13229_3_gram8_checked box13229_3_gram11_checked

private def box13229_3_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_3_gram6_right.bind (run row13229Orientation.signs 11 0x6043634060b4b643b0436340b3a763a46394ba434031))).map Grid.toRows)
private def box13229_3_gram14_run0 : Option (Grid 12) := box13229_3_gram14_run0Rows.map Grid.ofRows
private theorem box13229_3_gram14_run0_eq : (box13229_3_gram6_right.bind (run row13229Orientation.signs 11 0x6043634060b4b643b0436340b3a763a46394ba434031)) = box13229_3_gram14_run0 := by decide +kernel

private theorem box13229_3_gram14_run : box13229_3_gram6_right.bind (run row13229Orientation.signs 11 0x6043634060b4b643b0436340b3a763a46394ba434031) = box13229_3_gram14_run0 :=
  box13229_3_gram14_run0_eq

def box13229_3_gram14 : Tree 12 := .close 11 0x6043634060b4b643b0436340b3a763a46394ba434031
private theorem box13229_3_gram14_checked : box13229_3_gram14.checkToFrom row13229Orientation.signs (fun _ => false) box13229_3_gram6_right = true :=
  Tree.checkToFrom_close_eq box13229_3_gram14_run (by decide +kernel)

def box13229_3_gram6 : Tree 12 := .split 2 0xb07370a3 3 4 (47324405117247) box13229_3_gram7 box13229_3_gram14
private theorem box13229_3_gram6_checked : box13229_3_gram6.checkToFrom row13229Orientation.signs (fun _ => false) box13229_3_gram2_right = true :=
  Tree.checkToFrom_split_eq box13229_3_gram6_run box13229_3_gram6_left_eq box13229_3_gram6_right_eq box13229_3_gram7_checked box13229_3_gram14_checked

def box13229_3_gram2 : Tree 12 := .split 2 0xb3a7a394 3 10 (-145795139040922) box13229_3_gram3 box13229_3_gram6
private theorem box13229_3_gram2_checked : box13229_3_gram2.checkToFrom row13229Orientation.signs (fun _ => false) box13229_3_gram1_left = true :=
  Tree.checkToFrom_split_eq box13229_3_gram2_run box13229_3_gram2_left_eq box13229_3_gram2_right_eq box13229_3_gram3_checked box13229_3_gram6_checked

private def box13229_3_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_3_gram1_right.bind (run row13229Orientation.signs 17 0x408660b48694b064b043b041403186404310b3a7b1a7b6a486a4a36484a3ba434031))).map Grid.toRows)
private def box13229_3_gram15_run0 : Option (Grid 12) := box13229_3_gram15_run0Rows.map Grid.ofRows
private theorem box13229_3_gram15_run0_eq : (box13229_3_gram1_right.bind (run row13229Orientation.signs 17 0x408660b48694b064b043b041403186404310b3a7b1a7b6a486a4a36484a3ba434031)) = box13229_3_gram15_run0 := by decide +kernel

private theorem box13229_3_gram15_run : box13229_3_gram1_right.bind (run row13229Orientation.signs 17 0x408660b48694b064b043b041403186404310b3a7b1a7b6a486a4a36484a3ba434031) = box13229_3_gram15_run0 :=
  box13229_3_gram15_run0_eq

def box13229_3_gram15 : Tree 12 := .close 17 0x408660b48694b064b043b041403186404310b3a7b1a7b6a486a4a36484a3ba434031
private theorem box13229_3_gram15_checked : box13229_3_gram15.checkToFrom row13229Orientation.signs (fun _ => false) box13229_3_gram1_right = true :=
  Tree.checkToFrom_close_eq box13229_3_gram15_run (by decide +kernel)

def box13229_3_gram1 : Tree 12 := .split 3 0xa073ba4343a1 3 4 (77820545077853) box13229_3_gram2 box13229_3_gram15
private theorem box13229_3_gram1_checked : box13229_3_gram1.checkToFrom row13229Orientation.signs (fun _ => false) box13229_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box13229_3_gram1_run box13229_3_gram1_left_eq box13229_3_gram1_right_eq box13229_3_gram2_checked box13229_3_gram15_checked

private theorem box13229_3_gram16_run : box13229_3_gram0_right.bind (run row13229Orientation.signs 0 0x0) = box13229_3_gram0_right :=
  run_from_zero row13229Orientation.signs 0 box13229_3_gram0_right

private def box13229_3_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_3_gram0_right 0 0 3 4 (105245734053838) false).map Grid.toRows)
private def box13229_3_gram16_left : Option (Grid 12) := box13229_3_gram16_leftRows.map Grid.ofRows
private theorem box13229_3_gram16_left_eq : splitChild? row13229Orientation.signs box13229_3_gram0_right 0 0 3 4 (105245734053838) false = box13229_3_gram16_left := by decide +kernel

private def box13229_3_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_3_gram0_right 0 0 3 4 (105245734053838) true).map Grid.toRows)
private def box13229_3_gram16_right : Option (Grid 12) := box13229_3_gram16_rightRows.map Grid.ofRows
private theorem box13229_3_gram16_right_eq : splitChild? row13229Orientation.signs box13229_3_gram0_right 0 0 3 4 (105245734053838) true = box13229_3_gram16_right := by decide +kernel

private theorem box13229_3_gram17_run : box13229_3_gram16_left.bind (run row13229Orientation.signs 0 0x0) = box13229_3_gram16_left :=
  run_from_zero row13229Orientation.signs 0 box13229_3_gram16_left

private def box13229_3_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_3_gram16_left 0 0 3 10 (-63937605559043) false).map Grid.toRows)
private def box13229_3_gram17_left : Option (Grid 12) := box13229_3_gram17_leftRows.map Grid.ofRows
private theorem box13229_3_gram17_left_eq : splitChild? row13229Orientation.signs box13229_3_gram16_left 0 0 3 10 (-63937605559043) false = box13229_3_gram17_left := by decide +kernel

private def box13229_3_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_3_gram16_left 0 0 3 10 (-63937605559043) true).map Grid.toRows)
private def box13229_3_gram17_right : Option (Grid 12) := box13229_3_gram17_rightRows.map Grid.ofRows
private theorem box13229_3_gram17_right_eq : splitChild? row13229Orientation.signs box13229_3_gram16_left 0 0 3 10 (-63937605559043) true = box13229_3_gram17_right := by decide +kernel

private def box13229_3_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_3_gram17_left.bind (run row13229Orientation.signs 1 0xa083))).map Grid.toRows)
private def box13229_3_gram18_run0 : Option (Grid 12) := box13229_3_gram18_run0Rows.map Grid.ofRows
private theorem box13229_3_gram18_run0_eq : (box13229_3_gram17_left.bind (run row13229Orientation.signs 1 0xa083)) = box13229_3_gram18_run0 := by decide +kernel

private theorem box13229_3_gram18_run : box13229_3_gram17_left.bind (run row13229Orientation.signs 1 0xa083) = box13229_3_gram18_run0 :=
  box13229_3_gram18_run0_eq

private def box13229_3_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_3_gram18_run0 0 0 3 4 (61036999605240) false).map Grid.toRows)
private def box13229_3_gram18_left : Option (Grid 12) := box13229_3_gram18_leftRows.map Grid.ofRows
private theorem box13229_3_gram18_left_eq : splitChild? row13229Orientation.signs box13229_3_gram18_run0 0 0 3 4 (61036999605240) false = box13229_3_gram18_left := by decide +kernel

private def box13229_3_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_3_gram18_run0 0 0 3 4 (61036999605240) true).map Grid.toRows)
private def box13229_3_gram18_right : Option (Grid 12) := box13229_3_gram18_rightRows.map Grid.ofRows
private theorem box13229_3_gram18_right_eq : splitChild? row13229Orientation.signs box13229_3_gram18_run0 0 0 3 4 (61036999605240) true = box13229_3_gram18_right := by decide +kernel

private def box13229_3_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_3_gram18_left.bind (run row13229Orientation.signs 3 0x639493a44031))).map Grid.toRows)
private def box13229_3_gram19_run0 : Option (Grid 12) := box13229_3_gram19_run0Rows.map Grid.ofRows
private theorem box13229_3_gram19_run0_eq : (box13229_3_gram18_left.bind (run row13229Orientation.signs 3 0x639493a44031)) = box13229_3_gram19_run0 := by decide +kernel

private theorem box13229_3_gram19_run : box13229_3_gram18_left.bind (run row13229Orientation.signs 3 0x639493a44031) = box13229_3_gram19_run0 :=
  box13229_3_gram19_run0_eq

private def box13229_3_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_3_gram19_run0 0 0 3 10 (-87492275760244) false).map Grid.toRows)
private def box13229_3_gram19_left : Option (Grid 12) := box13229_3_gram19_leftRows.map Grid.ofRows
private theorem box13229_3_gram19_left_eq : splitChild? row13229Orientation.signs box13229_3_gram19_run0 0 0 3 10 (-87492275760244) false = box13229_3_gram19_left := by decide +kernel

private def box13229_3_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_3_gram19_run0 0 0 3 10 (-87492275760244) true).map Grid.toRows)
private def box13229_3_gram19_right : Option (Grid 12) := box13229_3_gram19_rightRows.map Grid.ofRows
private theorem box13229_3_gram19_right_eq : splitChild? row13229Orientation.signs box13229_3_gram19_run0 0 0 3 10 (-87492275760244) true = box13229_3_gram19_right := by decide +kernel

private def box13229_3_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_3_gram19_left.bind (run row13229Orientation.signs 1 0xa083))).map Grid.toRows)
private def box13229_3_gram20_run0 : Option (Grid 12) := box13229_3_gram20_run0Rows.map Grid.ofRows
private theorem box13229_3_gram20_run0_eq : (box13229_3_gram19_left.bind (run row13229Orientation.signs 1 0xa083)) = box13229_3_gram20_run0 := by decide +kernel

private theorem box13229_3_gram20_run : box13229_3_gram19_left.bind (run row13229Orientation.signs 1 0xa083) = box13229_3_gram20_run0 :=
  box13229_3_gram20_run0_eq

private def box13229_3_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_3_gram20_run0 0 0 3 4 (38932632380941) false).map Grid.toRows)
private def box13229_3_gram20_left : Option (Grid 12) := box13229_3_gram20_leftRows.map Grid.ofRows
private theorem box13229_3_gram20_left_eq : splitChild? row13229Orientation.signs box13229_3_gram20_run0 0 0 3 4 (38932632380941) false = box13229_3_gram20_left := by decide +kernel

private def box13229_3_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_3_gram20_run0 0 0 3 4 (38932632380941) true).map Grid.toRows)
private def box13229_3_gram20_right : Option (Grid 12) := box13229_3_gram20_rightRows.map Grid.ofRows
private theorem box13229_3_gram20_right_eq : splitChild? row13229Orientation.signs box13229_3_gram20_run0 0 0 3 4 (38932632380941) true = box13229_3_gram20_right := by decide +kernel

private def box13229_3_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_3_gram20_left.bind (run row13229Orientation.signs 1 0x4031))).map Grid.toRows)
private def box13229_3_gram21_run0 : Option (Grid 12) := box13229_3_gram21_run0Rows.map Grid.ofRows
private theorem box13229_3_gram21_run0_eq : (box13229_3_gram20_left.bind (run row13229Orientation.signs 1 0x4031)) = box13229_3_gram21_run0 := by decide +kernel

private theorem box13229_3_gram21_run : box13229_3_gram20_left.bind (run row13229Orientation.signs 1 0x4031) = box13229_3_gram21_run0 :=
  box13229_3_gram21_run0_eq

private def box13229_3_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_3_gram21_run0 0 0 3 10 (-99269610860844) false).map Grid.toRows)
private def box13229_3_gram21_left : Option (Grid 12) := box13229_3_gram21_leftRows.map Grid.ofRows
private theorem box13229_3_gram21_left_eq : splitChild? row13229Orientation.signs box13229_3_gram21_run0 0 0 3 10 (-99269610860844) false = box13229_3_gram21_left := by decide +kernel

private def box13229_3_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_3_gram21_run0 0 0 3 10 (-99269610860844) true).map Grid.toRows)
private def box13229_3_gram21_right : Option (Grid 12) := box13229_3_gram21_rightRows.map Grid.ofRows
private theorem box13229_3_gram21_right_eq : splitChild? row13229Orientation.signs box13229_3_gram21_run0 0 0 3 10 (-99269610860844) true = box13229_3_gram21_right := by decide +kernel

private def box13229_3_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_3_gram21_left.bind (run row13229Orientation.signs 32 0xba73ba6363b2b362b6326321213032102163b643b243213061203210b3a721a3b263a2634263ba4360323240b3a74263ba432130b3a742a6a263ba43b643604332a063a4a043a031))).map Grid.toRows)
private def box13229_3_gram22_run0 : Option (Grid 12) := box13229_3_gram22_run0Rows.map Grid.ofRows
private theorem box13229_3_gram22_run0_eq : (box13229_3_gram21_left.bind (run row13229Orientation.signs 32 0xba73ba6363b2b362b6326321213032102163b643b243213061203210b3a721a3b263a2634263ba4360323240b3a74263ba432130b3a742a6a263ba43b643604332a063a4a043a031)) = box13229_3_gram22_run0 := by decide +kernel

private def box13229_3_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_3_gram22_run0.bind (run row13229Orientation.signs 4 0xba73ba6363b2b362))).map Grid.toRows)
private def box13229_3_gram22_run32 : Option (Grid 12) := box13229_3_gram22_run32Rows.map Grid.ofRows
private theorem box13229_3_gram22_run32_eq : (box13229_3_gram22_run0.bind (run row13229Orientation.signs 4 0xba73ba6363b2b362)) = box13229_3_gram22_run32 := by decide +kernel

private theorem box13229_3_gram22_run : box13229_3_gram21_left.bind (run row13229Orientation.signs 36 0xba73ba6363b2b362b6326321213032102163b643b243213061203210b3a721a3b263a2634263ba4360323240b3a74263ba432130b3a742a6a263ba43b643604332a063a4a043a031) = box13229_3_gram22_run32 :=
  run_from_eq row13229Orientation.signs 32 4 0xba73ba6363b2b362b6326321213032102163b643b243213061203210b3a721a3b263a2634263ba4360323240b3a74263ba432130b3a742a6a263ba43b643604332a063a4a043a031 box13229_3_gram22_run0_eq (box13229_3_gram22_run32_eq)

def box13229_3_gram22 : Tree 12 := .close 36 0xba73ba6363b2b362b6326321213032102163b643b243213061203210b3a721a3b263a2634263ba4360323240b3a74263ba432130b3a742a6a263ba43b643604332a063a4a043a031
private theorem box13229_3_gram22_checked : box13229_3_gram22.checkToFrom row13229Orientation.signs (fun _ => false) box13229_3_gram21_left = true :=
  Tree.checkToFrom_close_eq box13229_3_gram22_run (by decide +kernel)

private def box13229_3_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_3_gram21_right.bind (run row13229Orientation.signs 22 0xa63232a1a261a231632121306120321021a6a194916421a3a263914361436043603232a0a23063a4a043a031))).map Grid.toRows)
private def box13229_3_gram23_run0 : Option (Grid 12) := box13229_3_gram23_run0Rows.map Grid.ofRows
private theorem box13229_3_gram23_run0_eq : (box13229_3_gram21_right.bind (run row13229Orientation.signs 22 0xa63232a1a261a231632121306120321021a6a194916421a3a263914361436043603232a0a23063a4a043a031)) = box13229_3_gram23_run0 := by decide +kernel

private theorem box13229_3_gram23_run : box13229_3_gram21_right.bind (run row13229Orientation.signs 22 0xa63232a1a261a231632121306120321021a6a194916421a3a263914361436043603232a0a23063a4a043a031) = box13229_3_gram23_run0 :=
  box13229_3_gram23_run0_eq

def box13229_3_gram23 : Tree 12 := .close 22 0xa63232a1a261a231632121306120321021a6a194916421a3a263914361436043603232a0a23063a4a043a031
private theorem box13229_3_gram23_checked : box13229_3_gram23.checkToFrom row13229Orientation.signs (fun _ => false) box13229_3_gram21_right = true :=
  Tree.checkToFrom_close_eq box13229_3_gram23_run (by decide +kernel)

def box13229_3_gram21 : Tree 12 := .split 1 0x4031 3 10 (-99269610860844) box13229_3_gram22 box13229_3_gram23
private theorem box13229_3_gram21_checked : box13229_3_gram21.checkToFrom row13229Orientation.signs (fun _ => false) box13229_3_gram20_left = true :=
  Tree.checkToFrom_split_eq box13229_3_gram21_run box13229_3_gram21_left_eq box13229_3_gram21_right_eq box13229_3_gram22_checked box13229_3_gram23_checked

private def box13229_3_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_3_gram20_right.bind (run row13229Orientation.signs 5 0x40636032634063a44031))).map Grid.toRows)
private def box13229_3_gram24_run0 : Option (Grid 12) := box13229_3_gram24_run0Rows.map Grid.ofRows
private theorem box13229_3_gram24_run0_eq : (box13229_3_gram20_right.bind (run row13229Orientation.signs 5 0x40636032634063a44031)) = box13229_3_gram24_run0 := by decide +kernel

private theorem box13229_3_gram24_run : box13229_3_gram20_right.bind (run row13229Orientation.signs 5 0x40636032634063a44031) = box13229_3_gram24_run0 :=
  box13229_3_gram24_run0_eq

def box13229_3_gram24 : Tree 12 := .close 5 0x40636032634063a44031
private theorem box13229_3_gram24_checked : box13229_3_gram24.checkToFrom row13229Orientation.signs (fun _ => false) box13229_3_gram20_right = true :=
  Tree.checkToFrom_close_eq box13229_3_gram24_run (by decide +kernel)

def box13229_3_gram20 : Tree 12 := .split 1 0xa083 3 4 (38932632380941) box13229_3_gram21 box13229_3_gram24
private theorem box13229_3_gram20_checked : box13229_3_gram20.checkToFrom row13229Orientation.signs (fun _ => false) box13229_3_gram19_left = true :=
  Tree.checkToFrom_split_eq box13229_3_gram20_run box13229_3_gram20_left_eq box13229_3_gram20_right_eq box13229_3_gram21_checked box13229_3_gram24_checked

private def box13229_3_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_3_gram19_right.bind (run row13229Orientation.signs 18 0xa162a132613232a1a26121306120321021a360322130321021a3604332a0a23063a4a031))).map Grid.toRows)
private def box13229_3_gram25_run0 : Option (Grid 12) := box13229_3_gram25_run0Rows.map Grid.ofRows
private theorem box13229_3_gram25_run0_eq : (box13229_3_gram19_right.bind (run row13229Orientation.signs 18 0xa162a132613232a1a26121306120321021a360322130321021a3604332a0a23063a4a031)) = box13229_3_gram25_run0 := by decide +kernel

private theorem box13229_3_gram25_run : box13229_3_gram19_right.bind (run row13229Orientation.signs 18 0xa162a132613232a1a26121306120321021a360322130321021a3604332a0a23063a4a031) = box13229_3_gram25_run0 :=
  box13229_3_gram25_run0_eq

def box13229_3_gram25 : Tree 12 := .close 18 0xa162a132613232a1a26121306120321021a360322130321021a3604332a0a23063a4a031
private theorem box13229_3_gram25_checked : box13229_3_gram25.checkToFrom row13229Orientation.signs (fun _ => false) box13229_3_gram19_right = true :=
  Tree.checkToFrom_close_eq box13229_3_gram25_run (by decide +kernel)

def box13229_3_gram19 : Tree 12 := .split 3 0x639493a44031 3 10 (-87492275760244) box13229_3_gram20 box13229_3_gram25
private theorem box13229_3_gram19_checked : box13229_3_gram19.checkToFrom row13229Orientation.signs (fun _ => false) box13229_3_gram18_left = true :=
  Tree.checkToFrom_split_eq box13229_3_gram19_run box13229_3_gram19_left_eq box13229_3_gram19_right_eq box13229_3_gram20_checked box13229_3_gram25_checked

private def box13229_3_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_3_gram18_right.bind (run row13229Orientation.signs 3 0xa031a0414031))).map Grid.toRows)
private def box13229_3_gram26_run0 : Option (Grid 12) := box13229_3_gram26_run0Rows.map Grid.ofRows
private theorem box13229_3_gram26_run0_eq : (box13229_3_gram18_right.bind (run row13229Orientation.signs 3 0xa031a0414031)) = box13229_3_gram26_run0 := by decide +kernel

private theorem box13229_3_gram26_run : box13229_3_gram18_right.bind (run row13229Orientation.signs 3 0xa031a0414031) = box13229_3_gram26_run0 :=
  box13229_3_gram26_run0_eq

private def box13229_3_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_3_gram26_run0 0 0 3 10 (-87492275760244) false).map Grid.toRows)
private def box13229_3_gram26_left : Option (Grid 12) := box13229_3_gram26_leftRows.map Grid.ofRows
private theorem box13229_3_gram26_left_eq : splitChild? row13229Orientation.signs box13229_3_gram26_run0 0 0 3 10 (-87492275760244) false = box13229_3_gram26_left := by decide +kernel

private def box13229_3_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_3_gram26_run0 0 0 3 10 (-87492275760244) true).map Grid.toRows)
private def box13229_3_gram26_right : Option (Grid 12) := box13229_3_gram26_rightRows.map Grid.ofRows
private theorem box13229_3_gram26_right_eq : splitChild? row13229Orientation.signs box13229_3_gram26_run0 0 0 3 10 (-87492275760244) true = box13229_3_gram26_right := by decide +kernel

private def box13229_3_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_3_gram26_left.bind (run row13229Orientation.signs 6 0x63a860a3864063a484a3a031))).map Grid.toRows)
private def box13229_3_gram27_run0 : Option (Grid 12) := box13229_3_gram27_run0Rows.map Grid.ofRows
private theorem box13229_3_gram27_run0_eq : (box13229_3_gram26_left.bind (run row13229Orientation.signs 6 0x63a860a3864063a484a3a031)) = box13229_3_gram27_run0 := by decide +kernel

private theorem box13229_3_gram27_run : box13229_3_gram26_left.bind (run row13229Orientation.signs 6 0x63a860a3864063a484a3a031) = box13229_3_gram27_run0 :=
  box13229_3_gram27_run0_eq

private def box13229_3_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_3_gram27_run0 0 0 3 4 (83141366829539) false).map Grid.toRows)
private def box13229_3_gram27_left : Option (Grid 12) := box13229_3_gram27_leftRows.map Grid.ofRows
private theorem box13229_3_gram27_left_eq : splitChild? row13229Orientation.signs box13229_3_gram27_run0 0 0 3 4 (83141366829539) false = box13229_3_gram27_left := by decide +kernel

private def box13229_3_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_3_gram27_run0 0 0 3 4 (83141366829539) true).map Grid.toRows)
private def box13229_3_gram27_right : Option (Grid 12) := box13229_3_gram27_rightRows.map Grid.ofRows
private theorem box13229_3_gram27_right_eq : splitChild? row13229Orientation.signs box13229_3_gram27_run0 0 0 3 4 (83141366829539) true = box13229_3_gram27_right := by decide +kernel

private def box13229_3_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_3_gram27_left.bind (run row13229Orientation.signs 5 0x634063a4639460434031))).map Grid.toRows)
private def box13229_3_gram28_run0 : Option (Grid 12) := box13229_3_gram28_run0Rows.map Grid.ofRows
private theorem box13229_3_gram28_run0_eq : (box13229_3_gram27_left.bind (run row13229Orientation.signs 5 0x634063a4639460434031)) = box13229_3_gram28_run0 := by decide +kernel

private theorem box13229_3_gram28_run : box13229_3_gram27_left.bind (run row13229Orientation.signs 5 0x634063a4639460434031) = box13229_3_gram28_run0 :=
  box13229_3_gram28_run0_eq

def box13229_3_gram28 : Tree 12 := .close 5 0x634063a4639460434031
private theorem box13229_3_gram28_checked : box13229_3_gram28.checkToFrom row13229Orientation.signs (fun _ => false) box13229_3_gram27_left = true :=
  Tree.checkToFrom_close_eq box13229_3_gram28_run (by decide +kernel)

private def box13229_3_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_3_gram27_right.bind (run row13229Orientation.signs 9 0xa0646083a06386406340431063a484a34031))).map Grid.toRows)
private def box13229_3_gram29_run0 : Option (Grid 12) := box13229_3_gram29_run0Rows.map Grid.ofRows
private theorem box13229_3_gram29_run0_eq : (box13229_3_gram27_right.bind (run row13229Orientation.signs 9 0xa0646083a06386406340431063a484a34031)) = box13229_3_gram29_run0 := by decide +kernel

private theorem box13229_3_gram29_run : box13229_3_gram27_right.bind (run row13229Orientation.signs 9 0xa0646083a06386406340431063a484a34031) = box13229_3_gram29_run0 :=
  box13229_3_gram29_run0_eq

def box13229_3_gram29 : Tree 12 := .close 9 0xa0646083a06386406340431063a484a34031
private theorem box13229_3_gram29_checked : box13229_3_gram29.checkToFrom row13229Orientation.signs (fun _ => false) box13229_3_gram27_right = true :=
  Tree.checkToFrom_close_eq box13229_3_gram29_run (by decide +kernel)

def box13229_3_gram27 : Tree 12 := .split 6 0x63a860a3864063a484a3a031 3 4 (83141366829539) box13229_3_gram28 box13229_3_gram29
private theorem box13229_3_gram27_checked : box13229_3_gram27.checkToFrom row13229Orientation.signs (fun _ => false) box13229_3_gram26_left = true :=
  Tree.checkToFrom_split_eq box13229_3_gram27_run box13229_3_gram27_left_eq box13229_3_gram27_right_eq box13229_3_gram28_checked box13229_3_gram29_checked

private def box13229_3_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_3_gram26_right.bind (run row13229Orientation.signs 8 0x432042a992a64296a23092a6a031a230))).map Grid.toRows)
private def box13229_3_gram30_run0 : Option (Grid 12) := box13229_3_gram30_run0Rows.map Grid.ofRows
private theorem box13229_3_gram30_run0_eq : (box13229_3_gram26_right.bind (run row13229Orientation.signs 8 0x432042a992a64296a23092a6a031a230)) = box13229_3_gram30_run0 := by decide +kernel

private theorem box13229_3_gram30_run : box13229_3_gram26_right.bind (run row13229Orientation.signs 8 0x432042a992a64296a23092a6a031a230) = box13229_3_gram30_run0 :=
  box13229_3_gram30_run0_eq

def box13229_3_gram30 : Tree 12 := .close 8 0x432042a992a64296a23092a6a031a230
private theorem box13229_3_gram30_checked : box13229_3_gram30.checkToFrom row13229Orientation.signs (fun _ => false) box13229_3_gram26_right = true :=
  Tree.checkToFrom_close_eq box13229_3_gram30_run (by decide +kernel)

def box13229_3_gram26 : Tree 12 := .split 3 0xa031a0414031 3 10 (-87492275760244) box13229_3_gram27 box13229_3_gram30
private theorem box13229_3_gram26_checked : box13229_3_gram26.checkToFrom row13229Orientation.signs (fun _ => false) box13229_3_gram18_right = true :=
  Tree.checkToFrom_split_eq box13229_3_gram26_run box13229_3_gram26_left_eq box13229_3_gram26_right_eq box13229_3_gram27_checked box13229_3_gram30_checked

def box13229_3_gram18 : Tree 12 := .split 1 0xa083 3 4 (61036999605240) box13229_3_gram19 box13229_3_gram26
private theorem box13229_3_gram18_checked : box13229_3_gram18.checkToFrom row13229Orientation.signs (fun _ => false) box13229_3_gram17_left = true :=
  Tree.checkToFrom_split_eq box13229_3_gram18_run box13229_3_gram18_left_eq box13229_3_gram18_right_eq box13229_3_gram19_checked box13229_3_gram26_checked

private def box13229_3_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_3_gram17_right.bind (run row13229Orientation.signs 16 0xa3212180812082a992a6a29621a382a1a2312130321092a621a3a230a08181a3))).map Grid.toRows)
private def box13229_3_gram31_run0 : Option (Grid 12) := box13229_3_gram31_run0Rows.map Grid.ofRows
private theorem box13229_3_gram31_run0_eq : (box13229_3_gram17_right.bind (run row13229Orientation.signs 16 0xa3212180812082a992a6a29621a382a1a2312130321092a621a3a230a08181a3)) = box13229_3_gram31_run0 := by decide +kernel

private theorem box13229_3_gram31_run : box13229_3_gram17_right.bind (run row13229Orientation.signs 16 0xa3212180812082a992a6a29621a382a1a2312130321092a621a3a230a08181a3) = box13229_3_gram31_run0 :=
  box13229_3_gram31_run0_eq

def box13229_3_gram31 : Tree 12 := .close 16 0xa3212180812082a992a6a29621a382a1a2312130321092a621a3a230a08181a3
private theorem box13229_3_gram31_checked : box13229_3_gram31.checkToFrom row13229Orientation.signs (fun _ => false) box13229_3_gram17_right = true :=
  Tree.checkToFrom_close_eq box13229_3_gram31_run (by decide +kernel)

def box13229_3_gram17 : Tree 12 := .split 0 0x0 3 10 (-63937605559043) box13229_3_gram18 box13229_3_gram31
private theorem box13229_3_gram17_checked : box13229_3_gram17.checkToFrom row13229Orientation.signs (fun _ => false) box13229_3_gram16_left = true :=
  Tree.checkToFrom_split_eq box13229_3_gram17_run box13229_3_gram17_left_eq box13229_3_gram17_right_eq box13229_3_gram18_checked box13229_3_gram31_checked

private def box13229_3_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_3_gram16_right.bind (run row13229Orientation.signs 1 0x3041))).map Grid.toRows)
private def box13229_3_gram32_run0 : Option (Grid 12) := box13229_3_gram32_run0Rows.map Grid.ofRows
private theorem box13229_3_gram32_run0_eq : (box13229_3_gram16_right.bind (run row13229Orientation.signs 1 0x3041)) = box13229_3_gram32_run0 := by decide +kernel

private theorem box13229_3_gram32_run : box13229_3_gram16_right.bind (run row13229Orientation.signs 1 0x3041) = box13229_3_gram32_run0 :=
  box13229_3_gram32_run0_eq

def box13229_3_gram32 : Tree 12 := .close 1 0x3041
private theorem box13229_3_gram32_checked : box13229_3_gram32.checkToFrom row13229Orientation.signs (fun _ => false) box13229_3_gram16_right = true :=
  Tree.checkToFrom_close_eq box13229_3_gram32_run (by decide +kernel)

def box13229_3_gram16 : Tree 12 := .split 0 0x0 3 4 (105245734053838) box13229_3_gram17 box13229_3_gram32
private theorem box13229_3_gram16_checked : box13229_3_gram16.checkToFrom row13229Orientation.signs (fun _ => false) box13229_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box13229_3_gram16_run box13229_3_gram16_left_eq box13229_3_gram16_right_eq box13229_3_gram17_checked box13229_3_gram32_checked

def box13229_3_gram0 : Tree 12 := .split 12 0x42a6a2962130321092a6a29692a661a4b694a08321303210 3 10 (-111046945961444) box13229_3_gram1 box13229_3_gram16
private theorem box13229_3_gram0_checked : box13229_3_gram0.checkToFrom row13229Orientation.signs (fun _ => false) box13229_3_start = true :=
  Tree.checkToFrom_split_eq box13229_3_gram0_run box13229_3_gram0_left_eq box13229_3_gram0_right_eq box13229_3_gram1_checked box13229_3_gram16_checked

def box13229_3 : CoherenceTree 12 := .box box13229_3_gram0

theorem box13229_3_checked : box13229_3.withAngles row13229Pattern row13229Orientation.signs row13229Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row13229Pattern) (s := row13229Orientation.signs) (cuts := row13229Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box13229_3_gram0)
    box13229_3_start_eq box13229_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
