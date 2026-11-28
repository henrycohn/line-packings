module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11135Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11135Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11135 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11135_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11135Pattern row11135Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box11135_11_start : Option (Grid 12) := box11135_11_startRows.map Grid.ofRows
private theorem box11135_11_start_eq : (some (angleStart row11135Pattern row11135Cuts (207851678114774, 208221114021707))) = box11135_11_start := by decide +kernel

private def box11135_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_11_start.bind (run row11135Orientation.signs 3 0xb26565b285b6))).map Grid.toRows)
private def box11135_11_gram0_run0 : Option (Grid 12) := box11135_11_gram0_run0Rows.map Grid.ofRows
private theorem box11135_11_gram0_run0_eq : (box11135_11_start.bind (run row11135Orientation.signs 3 0xb26565b285b6)) = box11135_11_gram0_run0 := by decide +kernel

private theorem box11135_11_gram0_run : box11135_11_start.bind (run row11135Orientation.signs 3 0xb26565b285b6) = box11135_11_gram0_run0 :=
  box11135_11_gram0_run0_eq

private def box11135_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_11_gram0_run0 0 0 3 6 (115078481610518) false).map Grid.toRows)
private def box11135_11_gram0_left : Option (Grid 12) := box11135_11_gram0_leftRows.map Grid.ofRows
private theorem box11135_11_gram0_left_eq : splitChild? row11135Orientation.signs box11135_11_gram0_run0 0 0 3 6 (115078481610518) false = box11135_11_gram0_left := by decide +kernel

private def box11135_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_11_gram0_run0 0 0 3 6 (115078481610518) true).map Grid.toRows)
private def box11135_11_gram0_right : Option (Grid 12) := box11135_11_gram0_rightRows.map Grid.ofRows
private theorem box11135_11_gram0_right_eq : splitChild? row11135Orientation.signs box11135_11_gram0_run0 0 0 3 6 (115078481610518) true = box11135_11_gram0_right := by decide +kernel

private theorem box11135_11_gram1_run : box11135_11_gram0_left.bind (run row11135Orientation.signs 0 0x0) = box11135_11_gram0_left :=
  run_from_zero row11135Orientation.signs 0 box11135_11_gram0_left

private def box11135_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_11_gram0_left 0 0 3 4 (104143206257738) false).map Grid.toRows)
private def box11135_11_gram1_left : Option (Grid 12) := box11135_11_gram1_leftRows.map Grid.ofRows
private theorem box11135_11_gram1_left_eq : splitChild? row11135Orientation.signs box11135_11_gram0_left 0 0 3 4 (104143206257738) false = box11135_11_gram1_left := by decide +kernel

private def box11135_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_11_gram0_left 0 0 3 4 (104143206257738) true).map Grid.toRows)
private def box11135_11_gram1_right : Option (Grid 12) := box11135_11_gram1_rightRows.map Grid.ofRows
private theorem box11135_11_gram1_right_eq : splitChild? row11135Orientation.signs box11135_11_gram0_left 0 0 3 4 (104143206257738) true = box11135_11_gram1_right := by decide +kernel

private theorem box11135_11_gram2_run : box11135_11_gram1_left.bind (run row11135Orientation.signs 0 0x0) = box11135_11_gram1_left :=
  run_from_zero row11135Orientation.signs 0 box11135_11_gram1_left

private def box11135_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_11_gram1_left 0 0 3 6 (72351285266640) false).map Grid.toRows)
private def box11135_11_gram2_left : Option (Grid 12) := box11135_11_gram2_leftRows.map Grid.ofRows
private theorem box11135_11_gram2_left_eq : splitChild? row11135Orientation.signs box11135_11_gram1_left 0 0 3 6 (72351285266640) false = box11135_11_gram2_left := by decide +kernel

private def box11135_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_11_gram1_left 0 0 3 6 (72351285266640) true).map Grid.toRows)
private def box11135_11_gram2_right : Option (Grid 12) := box11135_11_gram2_rightRows.map Grid.ofRows
private theorem box11135_11_gram2_right_eq : splitChild? row11135Orientation.signs box11135_11_gram1_left 0 0 3 6 (72351285266640) true = box11135_11_gram2_right := by decide +kernel

private def box11135_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_11_gram2_left.bind (run row11135Orientation.signs 8 0x9463439693b8b398b9a7b3769364ba63))).map Grid.toRows)
private def box11135_11_gram3_run0 : Option (Grid 12) := box11135_11_gram3_run0Rows.map Grid.ofRows
private theorem box11135_11_gram3_run0_eq : (box11135_11_gram2_left.bind (run row11135Orientation.signs 8 0x9463439693b8b398b9a7b3769364ba63)) = box11135_11_gram3_run0 := by decide +kernel

private theorem box11135_11_gram3_run : box11135_11_gram2_left.bind (run row11135Orientation.signs 8 0x9463439693b8b398b9a7b3769364ba63) = box11135_11_gram3_run0 :=
  box11135_11_gram3_run0_eq

def box11135_11_gram3 : Tree 12 := .close 8 0x9463439693b8b398b9a7b3769364ba63
private theorem box11135_11_gram3_checked : box11135_11_gram3.checkToFrom row11135Orientation.signs (fun _ => false) box11135_11_gram2_left = true :=
  Tree.checkToFrom_close_eq box11135_11_gram3_run (by decide +kernel)

private theorem box11135_11_gram4_run : box11135_11_gram2_right.bind (run row11135Orientation.signs 0 0x0) = box11135_11_gram2_right :=
  run_from_zero row11135Orientation.signs 0 box11135_11_gram2_right

private def box11135_11_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_11_gram2_right 0 0 3 4 (64819588331418) false).map Grid.toRows)
private def box11135_11_gram4_left : Option (Grid 12) := box11135_11_gram4_leftRows.map Grid.ofRows
private theorem box11135_11_gram4_left_eq : splitChild? row11135Orientation.signs box11135_11_gram2_right 0 0 3 4 (64819588331418) false = box11135_11_gram4_left := by decide +kernel

private def box11135_11_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_11_gram2_right 0 0 3 4 (64819588331418) true).map Grid.toRows)
private def box11135_11_gram4_right : Option (Grid 12) := box11135_11_gram4_rightRows.map Grid.ofRows
private theorem box11135_11_gram4_right_eq : splitChild? row11135Orientation.signs box11135_11_gram2_right 0 0 3 4 (64819588331418) true = box11135_11_gram4_right := by decide +kernel

private def box11135_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_11_gram4_left.bind (run row11135Orientation.signs 3 0x321021404031))).map Grid.toRows)
private def box11135_11_gram5_run0 : Option (Grid 12) := box11135_11_gram5_run0Rows.map Grid.ofRows
private theorem box11135_11_gram5_run0_eq : (box11135_11_gram4_left.bind (run row11135Orientation.signs 3 0x321021404031)) = box11135_11_gram5_run0 := by decide +kernel

private theorem box11135_11_gram5_run : box11135_11_gram4_left.bind (run row11135Orientation.signs 3 0x321021404031) = box11135_11_gram5_run0 :=
  box11135_11_gram5_run0_eq

private def box11135_11_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_11_gram5_run0 0 0 3 6 (93714883438579) false).map Grid.toRows)
private def box11135_11_gram5_left : Option (Grid 12) := box11135_11_gram5_leftRows.map Grid.ofRows
private theorem box11135_11_gram5_left_eq : splitChild? row11135Orientation.signs box11135_11_gram5_run0 0 0 3 6 (93714883438579) false = box11135_11_gram5_left := by decide +kernel

private def box11135_11_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_11_gram5_run0 0 0 3 6 (93714883438579) true).map Grid.toRows)
private def box11135_11_gram5_right : Option (Grid 12) := box11135_11_gram5_rightRows.map Grid.ofRows
private theorem box11135_11_gram5_right_eq : splitChild? row11135Orientation.signs box11135_11_gram5_run0 0 0 3 6 (93714883438579) true = box11135_11_gram5_right := by decide +kernel

private def box11135_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_11_gram5_left.bind (run row11135Orientation.signs 8 0x946393b8b9a7b3a6a964a673ba63a643))).map Grid.toRows)
private def box11135_11_gram6_run0 : Option (Grid 12) := box11135_11_gram6_run0Rows.map Grid.ofRows
private theorem box11135_11_gram6_run0_eq : (box11135_11_gram5_left.bind (run row11135Orientation.signs 8 0x946393b8b9a7b3a6a964a673ba63a643)) = box11135_11_gram6_run0 := by decide +kernel

private theorem box11135_11_gram6_run : box11135_11_gram5_left.bind (run row11135Orientation.signs 8 0x946393b8b9a7b3a6a964a673ba63a643) = box11135_11_gram6_run0 :=
  box11135_11_gram6_run0_eq

def box11135_11_gram6 : Tree 12 := .close 8 0x946393b8b9a7b3a6a964a673ba63a643
private theorem box11135_11_gram6_checked : box11135_11_gram6.checkToFrom row11135Orientation.signs (fun _ => false) box11135_11_gram5_left = true :=
  Tree.checkToFrom_close_eq box11135_11_gram6_run (by decide +kernel)

private def box11135_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_11_gram5_right.bind (run row11135Orientation.signs 3 0xba63b386a643))).map Grid.toRows)
private def box11135_11_gram7_run0 : Option (Grid 12) := box11135_11_gram7_run0Rows.map Grid.ofRows
private theorem box11135_11_gram7_run0_eq : (box11135_11_gram5_right.bind (run row11135Orientation.signs 3 0xba63b386a643)) = box11135_11_gram7_run0 := by decide +kernel

private theorem box11135_11_gram7_run : box11135_11_gram5_right.bind (run row11135Orientation.signs 3 0xba63b386a643) = box11135_11_gram7_run0 :=
  box11135_11_gram7_run0_eq

private def box11135_11_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_11_gram7_run0 0 0 3 4 (45157779368258) false).map Grid.toRows)
private def box11135_11_gram7_left : Option (Grid 12) := box11135_11_gram7_leftRows.map Grid.ofRows
private theorem box11135_11_gram7_left_eq : splitChild? row11135Orientation.signs box11135_11_gram7_run0 0 0 3 4 (45157779368258) false = box11135_11_gram7_left := by decide +kernel

private def box11135_11_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_11_gram7_run0 0 0 3 4 (45157779368258) true).map Grid.toRows)
private def box11135_11_gram7_right : Option (Grid 12) := box11135_11_gram7_rightRows.map Grid.ofRows
private theorem box11135_11_gram7_right_eq : splitChild? row11135Orientation.signs box11135_11_gram7_run0 0 0 3 4 (45157779368258) true = box11135_11_gram7_right := by decide +kernel

private def box11135_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_11_gram7_left.bind (run row11135Orientation.signs 15 0xb398b9a7b3a7b3a6a964a364a6b3ba63b398b9a7b3a6a9649364ba63a643))).map Grid.toRows)
private def box11135_11_gram8_run0 : Option (Grid 12) := box11135_11_gram8_run0Rows.map Grid.ofRows
private theorem box11135_11_gram8_run0_eq : (box11135_11_gram7_left.bind (run row11135Orientation.signs 15 0xb398b9a7b3a7b3a6a964a364a6b3ba63b398b9a7b3a6a9649364ba63a643)) = box11135_11_gram8_run0 := by decide +kernel

private theorem box11135_11_gram8_run : box11135_11_gram7_left.bind (run row11135Orientation.signs 15 0xb398b9a7b3a7b3a6a964a364a6b3ba63b398b9a7b3a6a9649364ba63a643) = box11135_11_gram8_run0 :=
  box11135_11_gram8_run0_eq

def box11135_11_gram8 : Tree 12 := .close 15 0xb398b9a7b3a7b3a6a964a364a6b3ba63b398b9a7b3a6a9649364ba63a643
private theorem box11135_11_gram8_checked : box11135_11_gram8.checkToFrom row11135Orientation.signs (fun _ => false) box11135_11_gram7_left = true :=
  Tree.checkToFrom_close_eq box11135_11_gram8_run (by decide +kernel)

private def box11135_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_11_gram7_right.bind (run row11135Orientation.signs 27 0x432032b6b2a5ba64a243b4323240b398b9a7b6a7b4a7b2a5ba634263a24374323240b398b9a7a9649364326474637263a64340313240))).map Grid.toRows)
private def box11135_11_gram9_run0 : Option (Grid 12) := box11135_11_gram9_run0Rows.map Grid.ofRows
private theorem box11135_11_gram9_run0_eq : (box11135_11_gram7_right.bind (run row11135Orientation.signs 27 0x432032b6b2a5ba64a243b4323240b398b9a7b6a7b4a7b2a5ba634263a24374323240b398b9a7a9649364326474637263a64340313240)) = box11135_11_gram9_run0 := by decide +kernel

private theorem box11135_11_gram9_run : box11135_11_gram7_right.bind (run row11135Orientation.signs 27 0x432032b6b2a5ba64a243b4323240b398b9a7b6a7b4a7b2a5ba634263a24374323240b398b9a7a9649364326474637263a64340313240) = box11135_11_gram9_run0 :=
  box11135_11_gram9_run0_eq

def box11135_11_gram9 : Tree 12 := .close 27 0x432032b6b2a5ba64a243b4323240b398b9a7b6a7b4a7b2a5ba634263a24374323240b398b9a7a9649364326474637263a64340313240
private theorem box11135_11_gram9_checked : box11135_11_gram9.checkToFrom row11135Orientation.signs (fun _ => false) box11135_11_gram7_right = true :=
  Tree.checkToFrom_close_eq box11135_11_gram9_run (by decide +kernel)

def box11135_11_gram7 : Tree 12 := .split 3 0xba63b386a643 3 4 (45157779368258) box11135_11_gram8 box11135_11_gram9
private theorem box11135_11_gram7_checked : box11135_11_gram7.checkToFrom row11135Orientation.signs (fun _ => false) box11135_11_gram5_right = true :=
  Tree.checkToFrom_split_eq box11135_11_gram7_run box11135_11_gram7_left_eq box11135_11_gram7_right_eq box11135_11_gram8_checked box11135_11_gram9_checked

def box11135_11_gram5 : Tree 12 := .split 3 0x321021404031 3 6 (93714883438579) box11135_11_gram6 box11135_11_gram7
private theorem box11135_11_gram5_checked : box11135_11_gram5.checkToFrom row11135Orientation.signs (fun _ => false) box11135_11_gram4_left = true :=
  Tree.checkToFrom_split_eq box11135_11_gram5_run box11135_11_gram5_left_eq box11135_11_gram5_right_eq box11135_11_gram6_checked box11135_11_gram7_checked

private def box11135_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_11_gram4_right.bind (run row11135Orientation.signs 9 0x7261324092644263924332409364a6434031))).map Grid.toRows)
private def box11135_11_gram10_run0 : Option (Grid 12) := box11135_11_gram10_run0Rows.map Grid.ofRows
private theorem box11135_11_gram10_run0_eq : (box11135_11_gram4_right.bind (run row11135Orientation.signs 9 0x7261324092644263924332409364a6434031)) = box11135_11_gram10_run0 := by decide +kernel

private theorem box11135_11_gram10_run : box11135_11_gram4_right.bind (run row11135Orientation.signs 9 0x7261324092644263924332409364a6434031) = box11135_11_gram10_run0 :=
  box11135_11_gram10_run0_eq

private def box11135_11_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_11_gram10_run0 0 0 3 6 (93714883438579) false).map Grid.toRows)
private def box11135_11_gram10_left : Option (Grid 12) := box11135_11_gram10_leftRows.map Grid.ofRows
private theorem box11135_11_gram10_left_eq : splitChild? row11135Orientation.signs box11135_11_gram10_run0 0 0 3 6 (93714883438579) false = box11135_11_gram10_left := by decide +kernel

private def box11135_11_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_11_gram10_run0 0 0 3 6 (93714883438579) true).map Grid.toRows)
private def box11135_11_gram10_right : Option (Grid 12) := box11135_11_gram10_rightRows.map Grid.ofRows
private theorem box11135_11_gram10_right_eq : splitChild? row11135Orientation.signs box11135_11_gram10_run0 0 0 3 6 (93714883438579) true = box11135_11_gram10_right := by decide +kernel

private def box11135_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_11_gram10_left.bind (run row11135Orientation.signs 32 0x432032a993b8a3b7b9a7b3a5ba64a964a2b3b2a3a673a3b25362ba32a6326532b432324053b8b398b9a7b6a7b4a7a2b5a964ba63b2634263746293625362a63232407430b398b9a7b3769264ba63a2637263426370639362a6326031))).map Grid.toRows)
private def box11135_11_gram11_run0 : Option (Grid 12) := box11135_11_gram11_run0Rows.map Grid.ofRows
private theorem box11135_11_gram11_run0_eq : (box11135_11_gram10_left.bind (run row11135Orientation.signs 32 0x432032a993b8a3b7b9a7b3a5ba64a964a2b3b2a3a673a3b25362ba32a6326532b432324053b8b398b9a7b6a7b4a7a2b5a964ba63b2634263746293625362a63232407430b398b9a7b3769264ba63a2637263426370639362a6326031)) = box11135_11_gram11_run0 := by decide +kernel

private def box11135_11_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_11_gram11_run0.bind (run row11135Orientation.signs 14 0x432032a993b8a3b7b9a7b3a5ba64a964a2b3b2a3a673a3b25362ba32))).map Grid.toRows)
private def box11135_11_gram11_run32 : Option (Grid 12) := box11135_11_gram11_run32Rows.map Grid.ofRows
private theorem box11135_11_gram11_run32_eq : (box11135_11_gram11_run0.bind (run row11135Orientation.signs 14 0x432032a993b8a3b7b9a7b3a5ba64a964a2b3b2a3a673a3b25362ba32)) = box11135_11_gram11_run32 := by decide +kernel

private theorem box11135_11_gram11_run : box11135_11_gram10_left.bind (run row11135Orientation.signs 46 0x432032a993b8a3b7b9a7b3a5ba64a964a2b3b2a3a673a3b25362ba32a6326532b432324053b8b398b9a7b6a7b4a7a2b5a964ba63b2634263746293625362a63232407430b398b9a7b3769264ba63a2637263426370639362a6326031) = box11135_11_gram11_run32 :=
  run_from_eq row11135Orientation.signs 32 14 0x432032a993b8a3b7b9a7b3a5ba64a964a2b3b2a3a673a3b25362ba32a6326532b432324053b8b398b9a7b6a7b4a7a2b5a964ba63b2634263746293625362a63232407430b398b9a7b3769264ba63a2637263426370639362a6326031 box11135_11_gram11_run0_eq (box11135_11_gram11_run32_eq)

def box11135_11_gram11 : Tree 12 := .close 46 0x432032a993b8a3b7b9a7b3a5ba64a964a2b3b2a3a673a3b25362ba32a6326532b432324053b8b398b9a7b6a7b4a7a2b5a964ba63b2634263746293625362a63232407430b398b9a7b3769264ba63a2637263426370639362a6326031
private theorem box11135_11_gram11_checked : box11135_11_gram11.checkToFrom row11135Orientation.signs (fun _ => false) box11135_11_gram10_left = true :=
  Tree.checkToFrom_close_eq box11135_11_gram11_run (by decide +kernel)

private def box11135_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_11_gram10_right.bind (run row11135Orientation.signs 4 0x3120326421434362))).map Grid.toRows)
private def box11135_11_gram12_run0 : Option (Grid 12) := box11135_11_gram12_run0Rows.map Grid.ofRows
private theorem box11135_11_gram12_run0_eq : (box11135_11_gram10_right.bind (run row11135Orientation.signs 4 0x3120326421434362)) = box11135_11_gram12_run0 := by decide +kernel

private theorem box11135_11_gram12_run : box11135_11_gram10_right.bind (run row11135Orientation.signs 4 0x3120326421434362) = box11135_11_gram12_run0 :=
  box11135_11_gram12_run0_eq

def box11135_11_gram12 : Tree 12 := .close 4 0x3120326421434362
private theorem box11135_11_gram12_checked : box11135_11_gram12.checkToFrom row11135Orientation.signs (fun _ => false) box11135_11_gram10_right = true :=
  Tree.checkToFrom_close_eq box11135_11_gram12_run (by decide +kernel)

def box11135_11_gram10 : Tree 12 := .split 9 0x7261324092644263924332409364a6434031 3 6 (93714883438579) box11135_11_gram11 box11135_11_gram12
private theorem box11135_11_gram10_checked : box11135_11_gram10.checkToFrom row11135Orientation.signs (fun _ => false) box11135_11_gram4_right = true :=
  Tree.checkToFrom_split_eq box11135_11_gram10_run box11135_11_gram10_left_eq box11135_11_gram10_right_eq box11135_11_gram11_checked box11135_11_gram12_checked

def box11135_11_gram4 : Tree 12 := .split 0 0x0 3 4 (64819588331418) box11135_11_gram5 box11135_11_gram10
private theorem box11135_11_gram4_checked : box11135_11_gram4.checkToFrom row11135Orientation.signs (fun _ => false) box11135_11_gram2_right = true :=
  Tree.checkToFrom_split_eq box11135_11_gram4_run box11135_11_gram4_left_eq box11135_11_gram4_right_eq box11135_11_gram5_checked box11135_11_gram10_checked

def box11135_11_gram2 : Tree 12 := .split 0 0x0 3 6 (72351285266640) box11135_11_gram3 box11135_11_gram4
private theorem box11135_11_gram2_checked : box11135_11_gram2.checkToFrom row11135Orientation.signs (fun _ => false) box11135_11_gram1_left = true :=
  Tree.checkToFrom_split_eq box11135_11_gram2_run box11135_11_gram2_left_eq box11135_11_gram2_right_eq box11135_11_gram3_checked box11135_11_gram4_checked

private def box11135_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_11_gram1_right.bind (run row11135Orientation.signs 1 0x3041))).map Grid.toRows)
private def box11135_11_gram13_run0 : Option (Grid 12) := box11135_11_gram13_run0Rows.map Grid.ofRows
private theorem box11135_11_gram13_run0_eq : (box11135_11_gram1_right.bind (run row11135Orientation.signs 1 0x3041)) = box11135_11_gram13_run0 := by decide +kernel

private theorem box11135_11_gram13_run : box11135_11_gram1_right.bind (run row11135Orientation.signs 1 0x3041) = box11135_11_gram13_run0 :=
  box11135_11_gram13_run0_eq

def box11135_11_gram13 : Tree 12 := .close 1 0x3041
private theorem box11135_11_gram13_checked : box11135_11_gram13.checkToFrom row11135Orientation.signs (fun _ => false) box11135_11_gram1_right = true :=
  Tree.checkToFrom_close_eq box11135_11_gram13_run (by decide +kernel)

def box11135_11_gram1 : Tree 12 := .split 0 0x0 3 4 (104143206257738) box11135_11_gram2 box11135_11_gram13
private theorem box11135_11_gram1_checked : box11135_11_gram1.checkToFrom row11135Orientation.signs (fun _ => false) box11135_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box11135_11_gram1_run box11135_11_gram1_left_eq box11135_11_gram1_right_eq box11135_11_gram2_checked box11135_11_gram13_checked

private def box11135_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_11_gram0_right.bind (run row11135Orientation.signs 4 0x8496b38643618631))).map Grid.toRows)
private def box11135_11_gram14_run0 : Option (Grid 12) := box11135_11_gram14_run0Rows.map Grid.ofRows
private theorem box11135_11_gram14_run0_eq : (box11135_11_gram0_right.bind (run row11135Orientation.signs 4 0x8496b38643618631)) = box11135_11_gram14_run0 := by decide +kernel

private theorem box11135_11_gram14_run : box11135_11_gram0_right.bind (run row11135Orientation.signs 4 0x8496b38643618631) = box11135_11_gram14_run0 :=
  box11135_11_gram14_run0_eq

private def box11135_11_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_11_gram14_run0 0 0 3 4 (70825084886761) false).map Grid.toRows)
private def box11135_11_gram14_left : Option (Grid 12) := box11135_11_gram14_leftRows.map Grid.ofRows
private theorem box11135_11_gram14_left_eq : splitChild? row11135Orientation.signs box11135_11_gram14_run0 0 0 3 4 (70825084886761) false = box11135_11_gram14_left := by decide +kernel

private def box11135_11_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_11_gram14_run0 0 0 3 4 (70825084886761) true).map Grid.toRows)
private def box11135_11_gram14_right : Option (Grid 12) := box11135_11_gram14_rightRows.map Grid.ofRows
private theorem box11135_11_gram14_right_eq : splitChild? row11135Orientation.signs box11135_11_gram14_run0 0 0 3 4 (70825084886761) true = box11135_11_gram14_right := by decide +kernel

private def box11135_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_11_gram14_left.bind (run row11135Orientation.signs 13 0x3210213032102130321021303210213032107261213063943264))).map Grid.toRows)
private def box11135_11_gram15_run0 : Option (Grid 12) := box11135_11_gram15_run0Rows.map Grid.ofRows
private theorem box11135_11_gram15_run0_eq : (box11135_11_gram14_left.bind (run row11135Orientation.signs 13 0x3210213032102130321021303210213032107261213063943264)) = box11135_11_gram15_run0 := by decide +kernel

private theorem box11135_11_gram15_run : box11135_11_gram14_left.bind (run row11135Orientation.signs 13 0x3210213032102130321021303210213032107261213063943264) = box11135_11_gram15_run0 :=
  box11135_11_gram15_run0_eq

private def box11135_11_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_11_gram15_run0 0 0 3 6 (140019137800228) false).map Grid.toRows)
private def box11135_11_gram15_left : Option (Grid 12) := box11135_11_gram15_leftRows.map Grid.ofRows
private theorem box11135_11_gram15_left_eq : splitChild? row11135Orientation.signs box11135_11_gram15_run0 0 0 3 6 (140019137800228) false = box11135_11_gram15_left := by decide +kernel

private def box11135_11_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_11_gram15_run0 0 0 3 6 (140019137800228) true).map Grid.toRows)
private def box11135_11_gram15_right : Option (Grid 12) := box11135_11_gram15_rightRows.map Grid.ofRows
private theorem box11135_11_gram15_right_eq : splitChild? row11135Orientation.signs box11135_11_gram15_run0 0 0 3 6 (140019137800228) true = box11135_11_gram15_right := by decide +kernel

private theorem box11135_11_gram16_run : box11135_11_gram15_left.bind (run row11135Orientation.signs 0 0x0) = box11135_11_gram15_left :=
  run_from_zero row11135Orientation.signs 0 box11135_11_gram15_left

private def box11135_11_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_11_gram15_left 0 0 3 4 (48160527645929) false).map Grid.toRows)
private def box11135_11_gram16_left : Option (Grid 12) := box11135_11_gram16_leftRows.map Grid.ofRows
private theorem box11135_11_gram16_left_eq : splitChild? row11135Orientation.signs box11135_11_gram15_left 0 0 3 4 (48160527645929) false = box11135_11_gram16_left := by decide +kernel

private def box11135_11_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_11_gram15_left 0 0 3 4 (48160527645929) true).map Grid.toRows)
private def box11135_11_gram16_right : Option (Grid 12) := box11135_11_gram16_rightRows.map Grid.ofRows
private theorem box11135_11_gram16_right_eq : splitChild? row11135Orientation.signs box11135_11_gram15_left 0 0 3 4 (48160527645929) true = box11135_11_gram16_right := by decide +kernel

private def box11135_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_11_gram16_left.bind (run row11135Orientation.signs 6 0x743232107263213093643264))).map Grid.toRows)
private def box11135_11_gram17_run0 : Option (Grid 12) := box11135_11_gram17_run0Rows.map Grid.ofRows
private theorem box11135_11_gram17_run0_eq : (box11135_11_gram16_left.bind (run row11135Orientation.signs 6 0x743232107263213093643264)) = box11135_11_gram17_run0 := by decide +kernel

private theorem box11135_11_gram17_run : box11135_11_gram16_left.bind (run row11135Orientation.signs 6 0x743232107263213093643264) = box11135_11_gram17_run0 :=
  box11135_11_gram17_run0_eq

private def box11135_11_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_11_gram17_run0 0 0 3 6 (127548809705373) false).map Grid.toRows)
private def box11135_11_gram17_left : Option (Grid 12) := box11135_11_gram17_leftRows.map Grid.ofRows
private theorem box11135_11_gram17_left_eq : splitChild? row11135Orientation.signs box11135_11_gram17_run0 0 0 3 6 (127548809705373) false = box11135_11_gram17_left := by decide +kernel

private def box11135_11_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_11_gram17_run0 0 0 3 6 (127548809705373) true).map Grid.toRows)
private def box11135_11_gram17_right : Option (Grid 12) := box11135_11_gram17_rightRows.map Grid.ofRows
private theorem box11135_11_gram17_right_eq : splitChild? row11135Orientation.signs box11135_11_gram17_run0 0 0 3 6 (127548809705373) true = box11135_11_gram17_right := by decide +kernel

private def box11135_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_11_gram17_left.bind (run row11135Orientation.signs 9 0xb398b9a7ba63b398b9a7a9649364ba63a643))).map Grid.toRows)
private def box11135_11_gram18_run0 : Option (Grid 12) := box11135_11_gram18_run0Rows.map Grid.ofRows
private theorem box11135_11_gram18_run0_eq : (box11135_11_gram17_left.bind (run row11135Orientation.signs 9 0xb398b9a7ba63b398b9a7a9649364ba63a643)) = box11135_11_gram18_run0 := by decide +kernel

private theorem box11135_11_gram18_run : box11135_11_gram17_left.bind (run row11135Orientation.signs 9 0xb398b9a7ba63b398b9a7a9649364ba63a643) = box11135_11_gram18_run0 :=
  box11135_11_gram18_run0_eq

private def box11135_11_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_11_gram18_run0 0 0 3 4 (36828249025513) false).map Grid.toRows)
private def box11135_11_gram18_left : Option (Grid 12) := box11135_11_gram18_leftRows.map Grid.ofRows
private theorem box11135_11_gram18_left_eq : splitChild? row11135Orientation.signs box11135_11_gram18_run0 0 0 3 4 (36828249025513) false = box11135_11_gram18_left := by decide +kernel

private def box11135_11_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_11_gram18_run0 0 0 3 4 (36828249025513) true).map Grid.toRows)
private def box11135_11_gram18_right : Option (Grid 12) := box11135_11_gram18_rightRows.map Grid.ofRows
private theorem box11135_11_gram18_right_eq : splitChild? row11135Orientation.signs box11135_11_gram18_run0 0 0 3 4 (36828249025513) true = box11135_11_gram18_right := by decide +kernel

private def box11135_11_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_11_gram18_left.bind (run row11135Orientation.signs 23 0x32a6a2b5b2a5a6b432b4ba64a6b3b463a263b643b243a243b398a3b7b9a7b4a7b3a6a96497649364ba637463a643))).map Grid.toRows)
private def box11135_11_gram19_run0 : Option (Grid 12) := box11135_11_gram19_run0Rows.map Grid.ofRows
private theorem box11135_11_gram19_run0_eq : (box11135_11_gram18_left.bind (run row11135Orientation.signs 23 0x32a6a2b5b2a5a6b432b4ba64a6b3b463a263b643b243a243b398a3b7b9a7b4a7b3a6a96497649364ba637463a643)) = box11135_11_gram19_run0 := by decide +kernel

private theorem box11135_11_gram19_run : box11135_11_gram18_left.bind (run row11135Orientation.signs 23 0x32a6a2b5b2a5a6b432b4ba64a6b3b463a263b643b243a243b398a3b7b9a7b4a7b3a6a96497649364ba637463a643) = box11135_11_gram19_run0 :=
  box11135_11_gram19_run0_eq

def box11135_11_gram19 : Tree 12 := .close 23 0x32a6a2b5b2a5a6b432b4ba64a6b3b463a263b643b243a243b398a3b7b9a7b4a7b3a6a96497649364ba637463a643
private theorem box11135_11_gram19_checked : box11135_11_gram19.checkToFrom row11135Orientation.signs (fun _ => false) box11135_11_gram18_left = true :=
  Tree.checkToFrom_close_eq box11135_11_gram19_run (by decide +kernel)

private def box11135_11_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_11_gram18_right.bind (run row11135Orientation.signs 3 0x432032644031))).map Grid.toRows)
private def box11135_11_gram20_run0 : Option (Grid 12) := box11135_11_gram20_run0Rows.map Grid.ofRows
private theorem box11135_11_gram20_run0_eq : (box11135_11_gram18_right.bind (run row11135Orientation.signs 3 0x432032644031)) = box11135_11_gram20_run0 := by decide +kernel

private theorem box11135_11_gram20_run : box11135_11_gram18_right.bind (run row11135Orientation.signs 3 0x432032644031) = box11135_11_gram20_run0 :=
  box11135_11_gram20_run0_eq

def box11135_11_gram20 : Tree 12 := .close 3 0x432032644031
private theorem box11135_11_gram20_checked : box11135_11_gram20.checkToFrom row11135Orientation.signs (fun _ => false) box11135_11_gram18_right = true :=
  Tree.checkToFrom_close_eq box11135_11_gram20_run (by decide +kernel)

def box11135_11_gram18 : Tree 12 := .split 9 0xb398b9a7ba63b398b9a7a9649364ba63a643 3 4 (36828249025513) box11135_11_gram19 box11135_11_gram20
private theorem box11135_11_gram18_checked : box11135_11_gram18.checkToFrom row11135Orientation.signs (fun _ => false) box11135_11_gram17_left = true :=
  Tree.checkToFrom_split_eq box11135_11_gram18_run box11135_11_gram18_left_eq box11135_11_gram18_right_eq box11135_11_gram19_checked box11135_11_gram20_checked

private def box11135_11_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_11_gram17_right.bind (run row11135Orientation.signs 32 0xa1b7a2b5b265ba6465b2b142b271b421b198b9a7b4a7b265ba64726365b2b1427132b271b4213210b198b9a7b4a7b265ba6465b29162b142b271b42121303210b198b9a7b4a7ba64b42121303210b198b9a7b4a7b265ba64726365b29162b14274327132b271b42121303210b4a7b186b2658694ba647263426365b221303210b4a78496b9868694ba64b1427132b271b42121303210b4a78496b186869484968694b483726321303210849686946194b183ba63746391439162743221308496b3868694a964936453643264846354638163a64392435362))).map Grid.toRows)
private def box11135_11_gram21_run0 : Option (Grid 12) := box11135_11_gram21_run0Rows.map Grid.ofRows
private theorem box11135_11_gram21_run0_eq : (box11135_11_gram17_right.bind (run row11135Orientation.signs 32 0xa1b7a2b5b265ba6465b2b142b271b421b198b9a7b4a7b265ba64726365b2b1427132b271b4213210b198b9a7b4a7b265ba6465b29162b142b271b42121303210b198b9a7b4a7ba64b42121303210b198b9a7b4a7b265ba64726365b29162b14274327132b271b42121303210b4a7b186b2658694ba647263426365b221303210b4a78496b9868694ba64b1427132b271b42121303210b4a78496b186869484968694b483726321303210849686946194b183ba63746391439162743221308496b3868694a964936453643264846354638163a64392435362)) = box11135_11_gram21_run0 := by decide +kernel

private def box11135_11_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_11_gram21_run0.bind (run row11135Orientation.signs 32 0xa1b7a2b5b265ba6465b2b142b271b421b198b9a7b4a7b265ba64726365b2b1427132b271b4213210b198b9a7b4a7b265ba6465b29162b142b271b42121303210b198b9a7b4a7ba64b42121303210b198b9a7b4a7b265ba64726365b29162b14274327132b271b42121303210b4a7b186b2658694ba647263426365b221303210b4a78496b9868694ba64b1427132b271b42121303210b4a7))).map Grid.toRows)
private def box11135_11_gram21_run32 : Option (Grid 12) := box11135_11_gram21_run32Rows.map Grid.ofRows
private theorem box11135_11_gram21_run32_eq : (box11135_11_gram21_run0.bind (run row11135Orientation.signs 32 0xa1b7a2b5b265ba6465b2b142b271b421b198b9a7b4a7b265ba64726365b2b1427132b271b4213210b198b9a7b4a7b265ba6465b29162b142b271b42121303210b198b9a7b4a7ba64b42121303210b198b9a7b4a7b265ba64726365b29162b14274327132b271b42121303210b4a7b186b2658694ba647263426365b221303210b4a78496b9868694ba64b1427132b271b42121303210b4a7)) = box11135_11_gram21_run32 := by decide +kernel

private def box11135_11_gram21_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_11_gram21_run32.bind (run row11135Orientation.signs 32 0xa1b7a2b5b265ba6465b2b142b271b421b198b9a7b4a7b265ba64726365b2b1427132b271b4213210b198b9a7b4a7b265ba6465b29162b142b271b42121303210b198b9a7b4a7ba64b42121303210b198b9a7b4a7b265ba64))).map Grid.toRows)
private def box11135_11_gram21_run64 : Option (Grid 12) := box11135_11_gram21_run64Rows.map Grid.ofRows
private theorem box11135_11_gram21_run64_eq : (box11135_11_gram21_run32.bind (run row11135Orientation.signs 32 0xa1b7a2b5b265ba6465b2b142b271b421b198b9a7b4a7b265ba64726365b2b1427132b271b4213210b198b9a7b4a7b265ba6465b29162b142b271b42121303210b198b9a7b4a7ba64b42121303210b198b9a7b4a7b265ba64)) = box11135_11_gram21_run64 := by decide +kernel

private def box11135_11_gram21_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_11_gram21_run64.bind (run row11135Orientation.signs 12 0xa1b7a2b5b265ba6465b2b142b271b421b198b9a7b4a7b265))).map Grid.toRows)
private def box11135_11_gram21_run96 : Option (Grid 12) := box11135_11_gram21_run96Rows.map Grid.ofRows
private theorem box11135_11_gram21_run96_eq : (box11135_11_gram21_run64.bind (run row11135Orientation.signs 12 0xa1b7a2b5b265ba6465b2b142b271b421b198b9a7b4a7b265)) = box11135_11_gram21_run96 := by decide +kernel

private theorem box11135_11_gram21_run : box11135_11_gram17_right.bind (run row11135Orientation.signs 108 0xa1b7a2b5b265ba6465b2b142b271b421b198b9a7b4a7b265ba64726365b2b1427132b271b4213210b198b9a7b4a7b265ba6465b29162b142b271b42121303210b198b9a7b4a7ba64b42121303210b198b9a7b4a7b265ba64726365b29162b14274327132b271b42121303210b4a7b186b2658694ba647263426365b221303210b4a78496b9868694ba64b1427132b271b42121303210b4a78496b186869484968694b483726321303210849686946194b183ba63746391439162743221308496b3868694a964936453643264846354638163a64392435362) = box11135_11_gram21_run96 :=
  run_from_eq row11135Orientation.signs 32 76 0xa1b7a2b5b265ba6465b2b142b271b421b198b9a7b4a7b265ba64726365b2b1427132b271b4213210b198b9a7b4a7b265ba6465b29162b142b271b42121303210b198b9a7b4a7ba64b42121303210b198b9a7b4a7b265ba64726365b29162b14274327132b271b42121303210b4a7b186b2658694ba647263426365b221303210b4a78496b9868694ba64b1427132b271b42121303210b4a78496b186869484968694b483726321303210849686946194b183ba63746391439162743221308496b3868694a964936453643264846354638163a64392435362 box11135_11_gram21_run0_eq (run_from_eq row11135Orientation.signs 32 44 0xa1b7a2b5b265ba6465b2b142b271b421b198b9a7b4a7b265ba64726365b2b1427132b271b4213210b198b9a7b4a7b265ba6465b29162b142b271b42121303210b198b9a7b4a7ba64b42121303210b198b9a7b4a7b265ba64726365b29162b14274327132b271b42121303210b4a7b186b2658694ba647263426365b221303210b4a78496b9868694ba64b1427132b271b42121303210b4a7 box11135_11_gram21_run32_eq (run_from_eq row11135Orientation.signs 32 12 0xa1b7a2b5b265ba6465b2b142b271b421b198b9a7b4a7b265ba64726365b2b1427132b271b4213210b198b9a7b4a7b265ba6465b29162b142b271b42121303210b198b9a7b4a7ba64b42121303210b198b9a7b4a7b265ba64 box11135_11_gram21_run64_eq (box11135_11_gram21_run96_eq)))

private def box11135_11_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_11_gram21_run96 0 0 3 4 (36828249025513) false).map Grid.toRows)
private def box11135_11_gram21_left : Option (Grid 12) := box11135_11_gram21_leftRows.map Grid.ofRows
private theorem box11135_11_gram21_left_eq : splitChild? row11135Orientation.signs box11135_11_gram21_run96 0 0 3 4 (36828249025513) false = box11135_11_gram21_left := by decide +kernel

private def box11135_11_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_11_gram21_run96 0 0 3 4 (36828249025513) true).map Grid.toRows)
private def box11135_11_gram21_right : Option (Grid 12) := box11135_11_gram21_rightRows.map Grid.ofRows
private theorem box11135_11_gram21_right_eq : splitChild? row11135Orientation.signs box11135_11_gram21_run96 0 0 3 4 (36828249025513) true = box11135_11_gram21_right := by decide +kernel

private def box11135_11_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_11_gram21_left.bind (run row11135Orientation.signs 32 0xb1a2ba52a142b271ba2121303210b198a1b7b9a7a2b5b25454a37263a243b1a29162ba525342a1427132b271ba21b42121303210b198a1b7a2b5b26553b4619454a37263914365b291625342b142a1427132b271ba212130b198b9a7b4a7a2b5b2656194a96497649364326454a374634263a643a243914365b25362b142a142b271))).map Grid.toRows)
private def box11135_11_gram22_run0 : Option (Grid 12) := box11135_11_gram22_run0Rows.map Grid.ofRows
private theorem box11135_11_gram22_run0_eq : (box11135_11_gram21_left.bind (run row11135Orientation.signs 32 0xb1a2ba52a142b271ba2121303210b198a1b7b9a7a2b5b25454a37263a243b1a29162ba525342a1427132b271ba21b42121303210b198a1b7a2b5b26553b4619454a37263914365b291625342b142a1427132b271ba212130b198b9a7b4a7a2b5b2656194a96497649364326454a374634263a643a243914365b25362b142a142b271)) = box11135_11_gram22_run0 := by decide +kernel

private def box11135_11_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_11_gram22_run0.bind (run row11135Orientation.signs 32 0xb1a2ba52a142b271ba2121303210b198a1b7b9a7a2b5b25454a37263a243b1a29162ba525342a1427132b271ba21b42121303210b198a1b7a2b5b26553b4619454a3))).map Grid.toRows)
private def box11135_11_gram22_run32 : Option (Grid 12) := box11135_11_gram22_run32Rows.map Grid.ofRows
private theorem box11135_11_gram22_run32_eq : (box11135_11_gram22_run0.bind (run row11135Orientation.signs 32 0xb1a2ba52a142b271ba2121303210b198a1b7b9a7a2b5b25454a37263a243b1a29162ba525342a1427132b271ba21b42121303210b198a1b7a2b5b26553b4619454a3)) = box11135_11_gram22_run32 := by decide +kernel

private def box11135_11_gram22_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_11_gram22_run32.bind (run row11135Orientation.signs 1 0xb1a2))).map Grid.toRows)
private def box11135_11_gram22_run64 : Option (Grid 12) := box11135_11_gram22_run64Rows.map Grid.ofRows
private theorem box11135_11_gram22_run64_eq : (box11135_11_gram22_run32.bind (run row11135Orientation.signs 1 0xb1a2)) = box11135_11_gram22_run64 := by decide +kernel

private theorem box11135_11_gram22_run : box11135_11_gram21_left.bind (run row11135Orientation.signs 65 0xb1a2ba52a142b271ba2121303210b198a1b7b9a7a2b5b25454a37263a243b1a29162ba525342a1427132b271ba21b42121303210b198a1b7a2b5b26553b4619454a37263914365b291625342b142a1427132b271ba212130b198b9a7b4a7a2b5b2656194a96497649364326454a374634263a643a243914365b25362b142a142b271) = box11135_11_gram22_run64 :=
  run_from_eq row11135Orientation.signs 32 33 0xb1a2ba52a142b271ba2121303210b198a1b7b9a7a2b5b25454a37263a243b1a29162ba525342a1427132b271ba21b42121303210b198a1b7a2b5b26553b4619454a37263914365b291625342b142a1427132b271ba212130b198b9a7b4a7a2b5b2656194a96497649364326454a374634263a643a243914365b25362b142a142b271 box11135_11_gram22_run0_eq (run_from_eq row11135Orientation.signs 32 1 0xb1a2ba52a142b271ba2121303210b198a1b7b9a7a2b5b25454a37263a243b1a29162ba525342a1427132b271ba21b42121303210b198a1b7a2b5b26553b4619454a3 box11135_11_gram22_run32_eq (box11135_11_gram22_run64_eq))

def box11135_11_gram22 : Tree 12 := .close 65 0xb1a2ba52a142b271ba2121303210b198a1b7b9a7a2b5b25454a37263a243b1a29162ba525342a1427132b271ba21b42121303210b198a1b7a2b5b26553b4619454a37263914365b291625342b142a1427132b271ba212130b198b9a7b4a7a2b5b2656194a96497649364326454a374634263a643a243914365b25362b142a142b271
private theorem box11135_11_gram22_checked : box11135_11_gram22.checkToFrom row11135Orientation.signs (fun _ => false) box11135_11_gram21_left = true :=
  Tree.checkToFrom_close_eq box11135_11_gram22_run (by decide +kernel)

private def box11135_11_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_11_gram21_right.bind (run row11135Orientation.signs 4 0x4032324142314031))).map Grid.toRows)
private def box11135_11_gram23_run0 : Option (Grid 12) := box11135_11_gram23_run0Rows.map Grid.ofRows
private theorem box11135_11_gram23_run0_eq : (box11135_11_gram21_right.bind (run row11135Orientation.signs 4 0x4032324142314031)) = box11135_11_gram23_run0 := by decide +kernel

private theorem box11135_11_gram23_run : box11135_11_gram21_right.bind (run row11135Orientation.signs 4 0x4032324142314031) = box11135_11_gram23_run0 :=
  box11135_11_gram23_run0_eq

def box11135_11_gram23 : Tree 12 := .close 4 0x4032324142314031
private theorem box11135_11_gram23_checked : box11135_11_gram23.checkToFrom row11135Orientation.signs (fun _ => false) box11135_11_gram21_right = true :=
  Tree.checkToFrom_close_eq box11135_11_gram23_run (by decide +kernel)

def box11135_11_gram21 : Tree 12 := .split 108 0xa1b7a2b5b265ba6465b2b142b271b421b198b9a7b4a7b265ba64726365b2b1427132b271b4213210b198b9a7b4a7b265ba6465b29162b142b271b42121303210b198b9a7b4a7ba64b42121303210b198b9a7b4a7b265ba64726365b29162b14274327132b271b42121303210b4a7b186b2658694ba647263426365b221303210b4a78496b9868694ba64b1427132b271b42121303210b4a78496b186869484968694b483726321303210849686946194b183ba63746391439162743221308496b3868694a964936453643264846354638163a64392435362 3 4 (36828249025513) box11135_11_gram22 box11135_11_gram23
private theorem box11135_11_gram21_checked : box11135_11_gram21.checkToFrom row11135Orientation.signs (fun _ => false) box11135_11_gram17_right = true :=
  Tree.checkToFrom_split_eq box11135_11_gram21_run box11135_11_gram21_left_eq box11135_11_gram21_right_eq box11135_11_gram22_checked box11135_11_gram23_checked

def box11135_11_gram17 : Tree 12 := .split 6 0x743232107263213093643264 3 6 (127548809705373) box11135_11_gram18 box11135_11_gram21
private theorem box11135_11_gram17_checked : box11135_11_gram17.checkToFrom row11135Orientation.signs (fun _ => false) box11135_11_gram16_left = true :=
  Tree.checkToFrom_split_eq box11135_11_gram17_run box11135_11_gram17_left_eq box11135_11_gram17_right_eq box11135_11_gram18_checked box11135_11_gram21_checked

private def box11135_11_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_11_gram16_right.bind (run row11135Orientation.signs 3 0x432032644031))).map Grid.toRows)
private def box11135_11_gram24_run0 : Option (Grid 12) := box11135_11_gram24_run0Rows.map Grid.ofRows
private theorem box11135_11_gram24_run0_eq : (box11135_11_gram16_right.bind (run row11135Orientation.signs 3 0x432032644031)) = box11135_11_gram24_run0 := by decide +kernel

private theorem box11135_11_gram24_run : box11135_11_gram16_right.bind (run row11135Orientation.signs 3 0x432032644031) = box11135_11_gram24_run0 :=
  box11135_11_gram24_run0_eq

def box11135_11_gram24 : Tree 12 := .close 3 0x432032644031
private theorem box11135_11_gram24_checked : box11135_11_gram24.checkToFrom row11135Orientation.signs (fun _ => false) box11135_11_gram16_right = true :=
  Tree.checkToFrom_close_eq box11135_11_gram24_run (by decide +kernel)

def box11135_11_gram16 : Tree 12 := .split 0 0x0 3 4 (48160527645929) box11135_11_gram17 box11135_11_gram24
private theorem box11135_11_gram16_checked : box11135_11_gram16.checkToFrom row11135Orientation.signs (fun _ => false) box11135_11_gram15_left = true :=
  Tree.checkToFrom_split_eq box11135_11_gram16_run box11135_11_gram16_left_eq box11135_11_gram16_right_eq box11135_11_gram17_checked box11135_11_gram24_checked

private def box11135_11_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_11_gram15_right.bind (run row11135Orientation.signs 32 0x21b7b186b2a58694819461949184ba647263a2434362916271326132b42121303210b4a784964286b186b2658694639461949184ba643264b463746365b29162b26192418241b4217421432161302130b498b9a78496b986b386b186ba65869463943264b183608384637263426391638163a643436232616031))).map Grid.toRows)
private def box11135_11_gram25_run0 : Option (Grid 12) := box11135_11_gram25_run0Rows.map Grid.ofRows
private theorem box11135_11_gram25_run0_eq : (box11135_11_gram15_right.bind (run row11135Orientation.signs 32 0x21b7b186b2a58694819461949184ba647263a2434362916271326132b42121303210b4a784964286b186b2658694639461949184ba643264b463746365b29162b26192418241b4217421432161302130b498b9a78496b986b386b186ba65869463943264b183608384637263426391638163a643436232616031)) = box11135_11_gram25_run0 := by decide +kernel

private def box11135_11_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_11_gram25_run0.bind (run row11135Orientation.signs 29 0x21b7b186b2a58694819461949184ba647263a2434362916271326132b42121303210b4a784964286b186b2658694639461949184ba643264b463))).map Grid.toRows)
private def box11135_11_gram25_run32 : Option (Grid 12) := box11135_11_gram25_run32Rows.map Grid.ofRows
private theorem box11135_11_gram25_run32_eq : (box11135_11_gram25_run0.bind (run row11135Orientation.signs 29 0x21b7b186b2a58694819461949184ba647263a2434362916271326132b42121303210b4a784964286b186b2658694639461949184ba643264b463)) = box11135_11_gram25_run32 := by decide +kernel

private theorem box11135_11_gram25_run : box11135_11_gram15_right.bind (run row11135Orientation.signs 61 0x21b7b186b2a58694819461949184ba647263a2434362916271326132b42121303210b4a784964286b186b2658694639461949184ba643264b463746365b29162b26192418241b4217421432161302130b498b9a78496b986b386b186ba65869463943264b183608384637263426391638163a643436232616031) = box11135_11_gram25_run32 :=
  run_from_eq row11135Orientation.signs 32 29 0x21b7b186b2a58694819461949184ba647263a2434362916271326132b42121303210b4a784964286b186b2658694639461949184ba643264b463746365b29162b26192418241b4217421432161302130b498b9a78496b986b386b186ba65869463943264b183608384637263426391638163a643436232616031 box11135_11_gram25_run0_eq (box11135_11_gram25_run32_eq)

def box11135_11_gram25 : Tree 12 := .close 61 0x21b7b186b2a58694819461949184ba647263a2434362916271326132b42121303210b4a784964286b186b2658694639461949184ba643264b463746365b29162b26192418241b4217421432161302130b498b9a78496b986b386b186ba65869463943264b183608384637263426391638163a643436232616031
private theorem box11135_11_gram25_checked : box11135_11_gram25.checkToFrom row11135Orientation.signs (fun _ => false) box11135_11_gram15_right = true :=
  Tree.checkToFrom_close_eq box11135_11_gram25_run (by decide +kernel)

def box11135_11_gram15 : Tree 12 := .split 13 0x3210213032102130321021303210213032107261213063943264 3 6 (140019137800228) box11135_11_gram16 box11135_11_gram25
private theorem box11135_11_gram15_checked : box11135_11_gram15.checkToFrom row11135Orientation.signs (fun _ => false) box11135_11_gram14_left = true :=
  Tree.checkToFrom_split_eq box11135_11_gram15_run box11135_11_gram15_left_eq box11135_11_gram15_right_eq box11135_11_gram16_checked box11135_11_gram25_checked

private def box11135_11_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_11_gram14_right.bind (run row11135Orientation.signs 2 0x31203264))).map Grid.toRows)
private def box11135_11_gram26_run0 : Option (Grid 12) := box11135_11_gram26_run0Rows.map Grid.ofRows
private theorem box11135_11_gram26_run0_eq : (box11135_11_gram14_right.bind (run row11135Orientation.signs 2 0x31203264)) = box11135_11_gram26_run0 := by decide +kernel

private theorem box11135_11_gram26_run : box11135_11_gram14_right.bind (run row11135Orientation.signs 2 0x31203264) = box11135_11_gram26_run0 :=
  box11135_11_gram26_run0_eq

def box11135_11_gram26 : Tree 12 := .close 2 0x31203264
private theorem box11135_11_gram26_checked : box11135_11_gram26.checkToFrom row11135Orientation.signs (fun _ => false) box11135_11_gram14_right = true :=
  Tree.checkToFrom_close_eq box11135_11_gram26_run (by decide +kernel)

def box11135_11_gram14 : Tree 12 := .split 4 0x8496b38643618631 3 4 (70825084886761) box11135_11_gram15 box11135_11_gram26
private theorem box11135_11_gram14_checked : box11135_11_gram14.checkToFrom row11135Orientation.signs (fun _ => false) box11135_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box11135_11_gram14_run box11135_11_gram14_left_eq box11135_11_gram14_right_eq box11135_11_gram15_checked box11135_11_gram26_checked

def box11135_11_gram0 : Tree 12 := .split 3 0xb26565b285b6 3 6 (115078481610518) box11135_11_gram1 box11135_11_gram14
private theorem box11135_11_gram0_checked : box11135_11_gram0.checkToFrom row11135Orientation.signs (fun _ => false) box11135_11_start = true :=
  Tree.checkToFrom_split_eq box11135_11_gram0_run box11135_11_gram0_left_eq box11135_11_gram0_right_eq box11135_11_gram1_checked box11135_11_gram14_checked

def box11135_11 : CoherenceTree 12 := .box box11135_11_gram0

theorem box11135_11_checked : box11135_11.withAngles row11135Pattern row11135Orientation.signs row11135Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11135Pattern) (s := row11135Orientation.signs) (cuts := row11135Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box11135_11_gram0)
    box11135_11_start_eq box11135_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
