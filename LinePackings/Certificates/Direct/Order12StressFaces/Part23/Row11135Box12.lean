module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11135Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11135Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11135 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11135_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11135Pattern row11135Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box11135_12_start : Option (Grid 12) := box11135_12_startRows.map Grid.ofRows
private theorem box11135_12_start_eq : (some (angleStart row11135Pattern row11135Cuts (208221114021707, 208590549928640))) = box11135_12_start := by decide +kernel

private def box11135_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_12_start.bind (run row11135Orientation.signs 4 0xb26565b285b67261))).map Grid.toRows)
private def box11135_12_gram0_run0 : Option (Grid 12) := box11135_12_gram0_run0Rows.map Grid.ofRows
private theorem box11135_12_gram0_run0_eq : (box11135_12_start.bind (run row11135Orientation.signs 4 0xb26565b285b67261)) = box11135_12_gram0_run0 := by decide +kernel

private theorem box11135_12_gram0_run : box11135_12_start.bind (run row11135Orientation.signs 4 0xb26565b285b67261) = box11135_12_gram0_run0 :=
  box11135_12_gram0_run0_eq

private def box11135_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_12_gram0_run0 0 0 3 6 (114762012888668) false).map Grid.toRows)
private def box11135_12_gram0_left : Option (Grid 12) := box11135_12_gram0_leftRows.map Grid.ofRows
private theorem box11135_12_gram0_left_eq : splitChild? row11135Orientation.signs box11135_12_gram0_run0 0 0 3 6 (114762012888668) false = box11135_12_gram0_left := by decide +kernel

private def box11135_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_12_gram0_run0 0 0 3 6 (114762012888668) true).map Grid.toRows)
private def box11135_12_gram0_right : Option (Grid 12) := box11135_12_gram0_rightRows.map Grid.ofRows
private theorem box11135_12_gram0_right_eq : splitChild? row11135Orientation.signs box11135_12_gram0_run0 0 0 3 6 (114762012888668) true = box11135_12_gram0_right := by decide +kernel

private theorem box11135_12_gram1_run : box11135_12_gram0_left.bind (run row11135Orientation.signs 0 0x0) = box11135_12_gram0_left :=
  run_from_zero row11135Orientation.signs 0 box11135_12_gram0_left

private def box11135_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_12_gram0_left 0 0 3 4 (104622441789191) false).map Grid.toRows)
private def box11135_12_gram1_left : Option (Grid 12) := box11135_12_gram1_leftRows.map Grid.ofRows
private theorem box11135_12_gram1_left_eq : splitChild? row11135Orientation.signs box11135_12_gram0_left 0 0 3 4 (104622441789191) false = box11135_12_gram1_left := by decide +kernel

private def box11135_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_12_gram0_left 0 0 3 4 (104622441789191) true).map Grid.toRows)
private def box11135_12_gram1_right : Option (Grid 12) := box11135_12_gram1_rightRows.map Grid.ofRows
private theorem box11135_12_gram1_right_eq : splitChild? row11135Orientation.signs box11135_12_gram0_left 0 0 3 4 (104622441789191) true = box11135_12_gram1_right := by decide +kernel

private def box11135_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_12_gram1_left.bind (run row11135Orientation.signs 1 0x3210))).map Grid.toRows)
private def box11135_12_gram2_run0 : Option (Grid 12) := box11135_12_gram2_run0Rows.map Grid.ofRows
private theorem box11135_12_gram2_run0_eq : (box11135_12_gram1_left.bind (run row11135Orientation.signs 1 0x3210)) = box11135_12_gram2_run0 := by decide +kernel

private theorem box11135_12_gram2_run : box11135_12_gram1_left.bind (run row11135Orientation.signs 1 0x3210) = box11135_12_gram2_run0 :=
  box11135_12_gram2_run0_eq

private def box11135_12_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_12_gram2_run0 0 0 3 6 (72707315197218) false).map Grid.toRows)
private def box11135_12_gram2_left : Option (Grid 12) := box11135_12_gram2_leftRows.map Grid.ofRows
private theorem box11135_12_gram2_left_eq : splitChild? row11135Orientation.signs box11135_12_gram2_run0 0 0 3 6 (72707315197218) false = box11135_12_gram2_left := by decide +kernel

private def box11135_12_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_12_gram2_run0 0 0 3 6 (72707315197218) true).map Grid.toRows)
private def box11135_12_gram2_right : Option (Grid 12) := box11135_12_gram2_rightRows.map Grid.ofRows
private theorem box11135_12_gram2_right_eq : splitChild? row11135Orientation.signs box11135_12_gram2_run0 0 0 3 6 (72707315197218) true = box11135_12_gram2_right := by decide +kernel

private def box11135_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_12_gram2_left.bind (run row11135Orientation.signs 11 0x946393b8b398b9a74396ba6393b8b9a7b3769364ba63))).map Grid.toRows)
private def box11135_12_gram3_run0 : Option (Grid 12) := box11135_12_gram3_run0Rows.map Grid.ofRows
private theorem box11135_12_gram3_run0_eq : (box11135_12_gram2_left.bind (run row11135Orientation.signs 11 0x946393b8b398b9a74396ba6393b8b9a7b3769364ba63)) = box11135_12_gram3_run0 := by decide +kernel

private theorem box11135_12_gram3_run : box11135_12_gram2_left.bind (run row11135Orientation.signs 11 0x946393b8b398b9a74396ba6393b8b9a7b3769364ba63) = box11135_12_gram3_run0 :=
  box11135_12_gram3_run0_eq

def box11135_12_gram3 : Tree 12 := .close 11 0x946393b8b398b9a74396ba6393b8b9a7b3769364ba63
private theorem box11135_12_gram3_checked : box11135_12_gram3.checkToFrom row11135Orientation.signs (fun _ => false) box11135_12_gram2_left = true :=
  Tree.checkToFrom_close_eq box11135_12_gram3_run (by decide +kernel)

private def box11135_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_12_gram2_right.bind (run row11135Orientation.signs 1 0xb386))).map Grid.toRows)
private def box11135_12_gram4_run0 : Option (Grid 12) := box11135_12_gram4_run0Rows.map Grid.ofRows
private theorem box11135_12_gram4_run0_eq : (box11135_12_gram2_right.bind (run row11135Orientation.signs 1 0xb386)) = box11135_12_gram4_run0 := by decide +kernel

private theorem box11135_12_gram4_run : box11135_12_gram2_right.bind (run row11135Orientation.signs 1 0xb386) = box11135_12_gram4_run0 :=
  box11135_12_gram4_run0_eq

private def box11135_12_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_12_gram4_run0 0 0 3 4 (65605301636824) false).map Grid.toRows)
private def box11135_12_gram4_left : Option (Grid 12) := box11135_12_gram4_leftRows.map Grid.ofRows
private theorem box11135_12_gram4_left_eq : splitChild? row11135Orientation.signs box11135_12_gram4_run0 0 0 3 4 (65605301636824) false = box11135_12_gram4_left := by decide +kernel

private def box11135_12_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_12_gram4_run0 0 0 3 4 (65605301636824) true).map Grid.toRows)
private def box11135_12_gram4_right : Option (Grid 12) := box11135_12_gram4_rightRows.map Grid.ofRows
private theorem box11135_12_gram4_right_eq : splitChild? row11135Orientation.signs box11135_12_gram4_run0 0 0 3 4 (65605301636824) true = box11135_12_gram4_right := by decide +kernel

private theorem box11135_12_gram5_run : box11135_12_gram4_left.bind (run row11135Orientation.signs 0 0x0) = box11135_12_gram4_left :=
  run_from_zero row11135Orientation.signs 0 box11135_12_gram4_left

private def box11135_12_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_12_gram4_left 0 0 3 6 (93734664042943) false).map Grid.toRows)
private def box11135_12_gram5_left : Option (Grid 12) := box11135_12_gram5_leftRows.map Grid.ofRows
private theorem box11135_12_gram5_left_eq : splitChild? row11135Orientation.signs box11135_12_gram4_left 0 0 3 6 (93734664042943) false = box11135_12_gram5_left := by decide +kernel

private def box11135_12_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_12_gram4_left 0 0 3 6 (93734664042943) true).map Grid.toRows)
private def box11135_12_gram5_right : Option (Grid 12) := box11135_12_gram5_rightRows.map Grid.ofRows
private theorem box11135_12_gram5_right_eq : splitChild? row11135Orientation.signs box11135_12_gram4_left 0 0 3 6 (93734664042943) true = box11135_12_gram5_right := by decide +kernel

private def box11135_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_12_gram5_left.bind (run row11135Orientation.signs 10 0xb376b6a3b398b9a7b3a6a9649364a673ba63a643))).map Grid.toRows)
private def box11135_12_gram6_run0 : Option (Grid 12) := box11135_12_gram6_run0Rows.map Grid.ofRows
private theorem box11135_12_gram6_run0_eq : (box11135_12_gram5_left.bind (run row11135Orientation.signs 10 0xb376b6a3b398b9a7b3a6a9649364a673ba63a643)) = box11135_12_gram6_run0 := by decide +kernel

private theorem box11135_12_gram6_run : box11135_12_gram5_left.bind (run row11135Orientation.signs 10 0xb376b6a3b398b9a7b3a6a9649364a673ba63a643) = box11135_12_gram6_run0 :=
  box11135_12_gram6_run0_eq

def box11135_12_gram6 : Tree 12 := .close 10 0xb376b6a3b398b9a7b3a6a9649364a673ba63a643
private theorem box11135_12_gram6_checked : box11135_12_gram6.checkToFrom row11135Orientation.signs (fun _ => false) box11135_12_gram5_left = true :=
  Tree.checkToFrom_close_eq box11135_12_gram6_run (by decide +kernel)

private def box11135_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_12_gram5_right.bind (run row11135Orientation.signs 2 0xba63a643))).map Grid.toRows)
private def box11135_12_gram7_run0 : Option (Grid 12) := box11135_12_gram7_run0Rows.map Grid.ofRows
private theorem box11135_12_gram7_run0_eq : (box11135_12_gram5_right.bind (run row11135Orientation.signs 2 0xba63a643)) = box11135_12_gram7_run0 := by decide +kernel

private theorem box11135_12_gram7_run : box11135_12_gram5_right.bind (run row11135Orientation.signs 2 0xba63a643) = box11135_12_gram7_run0 :=
  box11135_12_gram7_run0_eq

private def box11135_12_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_12_gram7_run0 0 0 3 4 (46096731560641) false).map Grid.toRows)
private def box11135_12_gram7_left : Option (Grid 12) := box11135_12_gram7_leftRows.map Grid.ofRows
private theorem box11135_12_gram7_left_eq : splitChild? row11135Orientation.signs box11135_12_gram7_run0 0 0 3 4 (46096731560641) false = box11135_12_gram7_left := by decide +kernel

private def box11135_12_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_12_gram7_run0 0 0 3 4 (46096731560641) true).map Grid.toRows)
private def box11135_12_gram7_right : Option (Grid 12) := box11135_12_gram7_rightRows.map Grid.ofRows
private theorem box11135_12_gram7_right_eq : splitChild? row11135Orientation.signs box11135_12_gram7_run0 0 0 3 4 (46096731560641) true = box11135_12_gram7_right := by decide +kernel

private def box11135_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_12_gram7_left.bind (run row11135Orientation.signs 19 0xb4a3ba63b463b398a3b7b9a7b6a7b3a6a964a6b3b4a3ba63b398b9a7b3a6a9649364ba63a643))).map Grid.toRows)
private def box11135_12_gram8_run0 : Option (Grid 12) := box11135_12_gram8_run0Rows.map Grid.ofRows
private theorem box11135_12_gram8_run0_eq : (box11135_12_gram7_left.bind (run row11135Orientation.signs 19 0xb4a3ba63b463b398a3b7b9a7b6a7b3a6a964a6b3b4a3ba63b398b9a7b3a6a9649364ba63a643)) = box11135_12_gram8_run0 := by decide +kernel

private theorem box11135_12_gram8_run : box11135_12_gram7_left.bind (run row11135Orientation.signs 19 0xb4a3ba63b463b398a3b7b9a7b6a7b3a6a964a6b3b4a3ba63b398b9a7b3a6a9649364ba63a643) = box11135_12_gram8_run0 :=
  box11135_12_gram8_run0_eq

def box11135_12_gram8 : Tree 12 := .close 19 0xb4a3ba63b463b398a3b7b9a7b6a7b3a6a964a6b3b4a3ba63b398b9a7b3a6a9649364ba63a643
private theorem box11135_12_gram8_checked : box11135_12_gram8.checkToFrom row11135Orientation.signs (fun _ => false) box11135_12_gram7_left = true :=
  Tree.checkToFrom_close_eq box11135_12_gram8_run (by decide +kernel)

private def box11135_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_12_gram7_right.bind (run row11135Orientation.signs 32 0x32a993b8a3b7a2b5b2a5ba64b243a243b342b432b398b6a7b4a7b265ba6365b2934274323240b398b9a7ba63b263726342633240b398b9a7a96493643264a6434031))).map Grid.toRows)
private def box11135_12_gram9_run0 : Option (Grid 12) := box11135_12_gram9_run0Rows.map Grid.ofRows
private theorem box11135_12_gram9_run0_eq : (box11135_12_gram7_right.bind (run row11135Orientation.signs 32 0x32a993b8a3b7a2b5b2a5ba64b243a243b342b432b398b6a7b4a7b265ba6365b2934274323240b398b9a7ba63b263726342633240b398b9a7a96493643264a6434031)) = box11135_12_gram9_run0 := by decide +kernel

private def box11135_12_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_12_gram9_run0.bind (run row11135Orientation.signs 1 0x32a9))).map Grid.toRows)
private def box11135_12_gram9_run32 : Option (Grid 12) := box11135_12_gram9_run32Rows.map Grid.ofRows
private theorem box11135_12_gram9_run32_eq : (box11135_12_gram9_run0.bind (run row11135Orientation.signs 1 0x32a9)) = box11135_12_gram9_run32 := by decide +kernel

private theorem box11135_12_gram9_run : box11135_12_gram7_right.bind (run row11135Orientation.signs 33 0x32a993b8a3b7a2b5b2a5ba64b243a243b342b432b398b6a7b4a7b265ba6365b2934274323240b398b9a7ba63b263726342633240b398b9a7a96493643264a6434031) = box11135_12_gram9_run32 :=
  run_from_eq row11135Orientation.signs 32 1 0x32a993b8a3b7a2b5b2a5ba64b243a243b342b432b398b6a7b4a7b265ba6365b2934274323240b398b9a7ba63b263726342633240b398b9a7a96493643264a6434031 box11135_12_gram9_run0_eq (box11135_12_gram9_run32_eq)

def box11135_12_gram9 : Tree 12 := .close 33 0x32a993b8a3b7a2b5b2a5ba64b243a243b342b432b398b6a7b4a7b265ba6365b2934274323240b398b9a7ba63b263726342633240b398b9a7a96493643264a6434031
private theorem box11135_12_gram9_checked : box11135_12_gram9.checkToFrom row11135Orientation.signs (fun _ => false) box11135_12_gram7_right = true :=
  Tree.checkToFrom_close_eq box11135_12_gram9_run (by decide +kernel)

def box11135_12_gram7 : Tree 12 := .split 2 0xba63a643 3 4 (46096731560641) box11135_12_gram8 box11135_12_gram9
private theorem box11135_12_gram7_checked : box11135_12_gram7.checkToFrom row11135Orientation.signs (fun _ => false) box11135_12_gram5_right = true :=
  Tree.checkToFrom_split_eq box11135_12_gram7_run box11135_12_gram7_left_eq box11135_12_gram7_right_eq box11135_12_gram8_checked box11135_12_gram9_checked

def box11135_12_gram5 : Tree 12 := .split 0 0x0 3 6 (93734664042943) box11135_12_gram6 box11135_12_gram7
private theorem box11135_12_gram5_checked : box11135_12_gram5.checkToFrom row11135Orientation.signs (fun _ => false) box11135_12_gram4_left = true :=
  Tree.checkToFrom_split_eq box11135_12_gram5_run box11135_12_gram5_left_eq box11135_12_gram5_right_eq box11135_12_gram6_checked box11135_12_gram7_checked

private def box11135_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_12_gram4_right.bind (run row11135Orientation.signs 9 0x324092644263924332409364a263a6434031))).map Grid.toRows)
private def box11135_12_gram10_run0 : Option (Grid 12) := box11135_12_gram10_run0Rows.map Grid.ofRows
private theorem box11135_12_gram10_run0_eq : (box11135_12_gram4_right.bind (run row11135Orientation.signs 9 0x324092644263924332409364a263a6434031)) = box11135_12_gram10_run0 := by decide +kernel

private theorem box11135_12_gram10_run : box11135_12_gram4_right.bind (run row11135Orientation.signs 9 0x324092644263924332409364a263a6434031) = box11135_12_gram10_run0 :=
  box11135_12_gram10_run0_eq

private def box11135_12_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_12_gram10_run0 0 0 3 6 (93734664042943) false).map Grid.toRows)
private def box11135_12_gram10_left : Option (Grid 12) := box11135_12_gram10_leftRows.map Grid.ofRows
private theorem box11135_12_gram10_left_eq : splitChild? row11135Orientation.signs box11135_12_gram10_run0 0 0 3 6 (93734664042943) false = box11135_12_gram10_left := by decide +kernel

private def box11135_12_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_12_gram10_run0 0 0 3 6 (93734664042943) true).map Grid.toRows)
private def box11135_12_gram10_right : Option (Grid 12) := box11135_12_gram10_rightRows.map Grid.ofRows
private theorem box11135_12_gram10_right_eq : splitChild? row11135Orientation.signs box11135_12_gram10_run0 0 0 3 6 (93734664042943) true = box11135_12_gram10_right := by decide +kernel

private def box11135_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_12_gram10_left.bind (run row11135Orientation.signs 32 0x32a993b8a3b7b9a7a2b5a964b2a3a673a3b2b3a2ba32a632a3b7a2b5b3a5b265b2a3a3b25362ba32653253b8b398b9a7a2b5a964ba63b26393625362a6323240b398b9a7b376a9649264ba63a26342639362a632))).map Grid.toRows)
private def box11135_12_gram11_run0 : Option (Grid 12) := box11135_12_gram11_run0Rows.map Grid.ofRows
private theorem box11135_12_gram11_run0_eq : (box11135_12_gram10_left.bind (run row11135Orientation.signs 32 0x32a993b8a3b7b9a7a2b5a964b2a3a673a3b2b3a2ba32a632a3b7a2b5b3a5b265b2a3a3b25362ba32653253b8b398b9a7a2b5a964ba63b26393625362a6323240b398b9a7b376a9649264ba63a26342639362a632)) = box11135_12_gram11_run0 := by decide +kernel

private def box11135_12_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_12_gram11_run0.bind (run row11135Orientation.signs 10 0x32a993b8a3b7b9a7a2b5a964b2a3a673a3b2b3a2))).map Grid.toRows)
private def box11135_12_gram11_run32 : Option (Grid 12) := box11135_12_gram11_run32Rows.map Grid.ofRows
private theorem box11135_12_gram11_run32_eq : (box11135_12_gram11_run0.bind (run row11135Orientation.signs 10 0x32a993b8a3b7b9a7a2b5a964b2a3a673a3b2b3a2)) = box11135_12_gram11_run32 := by decide +kernel

private theorem box11135_12_gram11_run : box11135_12_gram10_left.bind (run row11135Orientation.signs 42 0x32a993b8a3b7b9a7a2b5a964b2a3a673a3b2b3a2ba32a632a3b7a2b5b3a5b265b2a3a3b25362ba32653253b8b398b9a7a2b5a964ba63b26393625362a6323240b398b9a7b376a9649264ba63a26342639362a632) = box11135_12_gram11_run32 :=
  run_from_eq row11135Orientation.signs 32 10 0x32a993b8a3b7b9a7a2b5a964b2a3a673a3b2b3a2ba32a632a3b7a2b5b3a5b265b2a3a3b25362ba32653253b8b398b9a7a2b5a964ba63b26393625362a6323240b398b9a7b376a9649264ba63a26342639362a632 box11135_12_gram11_run0_eq (box11135_12_gram11_run32_eq)

def box11135_12_gram11 : Tree 12 := .close 42 0x32a993b8a3b7b9a7a2b5a964b2a3a673a3b2b3a2ba32a632a3b7a2b5b3a5b265b2a3a3b25362ba32653253b8b398b9a7a2b5a964ba63b26393625362a6323240b398b9a7b376a9649264ba63a26342639362a632
private theorem box11135_12_gram11_checked : box11135_12_gram11.checkToFrom row11135Orientation.signs (fun _ => false) box11135_12_gram10_left = true :=
  Tree.checkToFrom_close_eq box11135_12_gram11_run (by decide +kernel)

private def box11135_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_12_gram10_right.bind (run row11135Orientation.signs 4 0x3120326421434362))).map Grid.toRows)
private def box11135_12_gram12_run0 : Option (Grid 12) := box11135_12_gram12_run0Rows.map Grid.ofRows
private theorem box11135_12_gram12_run0_eq : (box11135_12_gram10_right.bind (run row11135Orientation.signs 4 0x3120326421434362)) = box11135_12_gram12_run0 := by decide +kernel

private theorem box11135_12_gram12_run : box11135_12_gram10_right.bind (run row11135Orientation.signs 4 0x3120326421434362) = box11135_12_gram12_run0 :=
  box11135_12_gram12_run0_eq

def box11135_12_gram12 : Tree 12 := .close 4 0x3120326421434362
private theorem box11135_12_gram12_checked : box11135_12_gram12.checkToFrom row11135Orientation.signs (fun _ => false) box11135_12_gram10_right = true :=
  Tree.checkToFrom_close_eq box11135_12_gram12_run (by decide +kernel)

def box11135_12_gram10 : Tree 12 := .split 9 0x324092644263924332409364a263a6434031 3 6 (93734664042943) box11135_12_gram11 box11135_12_gram12
private theorem box11135_12_gram10_checked : box11135_12_gram10.checkToFrom row11135Orientation.signs (fun _ => false) box11135_12_gram4_right = true :=
  Tree.checkToFrom_split_eq box11135_12_gram10_run box11135_12_gram10_left_eq box11135_12_gram10_right_eq box11135_12_gram11_checked box11135_12_gram12_checked

def box11135_12_gram4 : Tree 12 := .split 1 0xb386 3 4 (65605301636824) box11135_12_gram5 box11135_12_gram10
private theorem box11135_12_gram4_checked : box11135_12_gram4.checkToFrom row11135Orientation.signs (fun _ => false) box11135_12_gram2_right = true :=
  Tree.checkToFrom_split_eq box11135_12_gram4_run box11135_12_gram4_left_eq box11135_12_gram4_right_eq box11135_12_gram5_checked box11135_12_gram10_checked

def box11135_12_gram2 : Tree 12 := .split 1 0x3210 3 6 (72707315197218) box11135_12_gram3 box11135_12_gram4
private theorem box11135_12_gram2_checked : box11135_12_gram2.checkToFrom row11135Orientation.signs (fun _ => false) box11135_12_gram1_left = true :=
  Tree.checkToFrom_split_eq box11135_12_gram2_run box11135_12_gram2_left_eq box11135_12_gram2_right_eq box11135_12_gram3_checked box11135_12_gram4_checked

private def box11135_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_12_gram1_right.bind (run row11135Orientation.signs 1 0x3041))).map Grid.toRows)
private def box11135_12_gram13_run0 : Option (Grid 12) := box11135_12_gram13_run0Rows.map Grid.ofRows
private theorem box11135_12_gram13_run0_eq : (box11135_12_gram1_right.bind (run row11135Orientation.signs 1 0x3041)) = box11135_12_gram13_run0 := by decide +kernel

private theorem box11135_12_gram13_run : box11135_12_gram1_right.bind (run row11135Orientation.signs 1 0x3041) = box11135_12_gram13_run0 :=
  box11135_12_gram13_run0_eq

def box11135_12_gram13 : Tree 12 := .close 1 0x3041
private theorem box11135_12_gram13_checked : box11135_12_gram13.checkToFrom row11135Orientation.signs (fun _ => false) box11135_12_gram1_right = true :=
  Tree.checkToFrom_close_eq box11135_12_gram13_run (by decide +kernel)

def box11135_12_gram1 : Tree 12 := .split 0 0x0 3 4 (104622441789191) box11135_12_gram2 box11135_12_gram13
private theorem box11135_12_gram1_checked : box11135_12_gram1.checkToFrom row11135Orientation.signs (fun _ => false) box11135_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box11135_12_gram1_run box11135_12_gram1_left_eq box11135_12_gram1_right_eq box11135_12_gram2_checked box11135_12_gram13_checked

private def box11135_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_12_gram0_right.bind (run row11135Orientation.signs 3 0x32102130b386))).map Grid.toRows)
private def box11135_12_gram14_run0 : Option (Grid 12) := box11135_12_gram14_run0Rows.map Grid.ofRows
private theorem box11135_12_gram14_run0_eq : (box11135_12_gram0_right.bind (run row11135Orientation.signs 3 0x32102130b386)) = box11135_12_gram14_run0 := by decide +kernel

private theorem box11135_12_gram14_run : box11135_12_gram0_right.bind (run row11135Orientation.signs 3 0x32102130b386) = box11135_12_gram14_run0 :=
  box11135_12_gram14_run0_eq

private def box11135_12_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_12_gram14_run0 0 0 3 4 (70592758359865) false).map Grid.toRows)
private def box11135_12_gram14_left : Option (Grid 12) := box11135_12_gram14_leftRows.map Grid.ofRows
private theorem box11135_12_gram14_left_eq : splitChild? row11135Orientation.signs box11135_12_gram14_run0 0 0 3 4 (70592758359865) false = box11135_12_gram14_left := by decide +kernel

private def box11135_12_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_12_gram14_run0 0 0 3 4 (70592758359865) true).map Grid.toRows)
private def box11135_12_gram14_right : Option (Grid 12) := box11135_12_gram14_rightRows.map Grid.ofRows
private theorem box11135_12_gram14_right_eq : splitChild? row11135Orientation.signs box11135_12_gram14_run0 0 0 3 4 (70592758359865) true = box11135_12_gram14_right := by decide +kernel

private def box11135_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_12_gram14_left.bind (run row11135Orientation.signs 6 0x321021303210213063943264))).map Grid.toRows)
private def box11135_12_gram15_run0 : Option (Grid 12) := box11135_12_gram15_run0Rows.map Grid.ofRows
private theorem box11135_12_gram15_run0_eq : (box11135_12_gram14_left.bind (run row11135Orientation.signs 6 0x321021303210213063943264)) = box11135_12_gram15_run0 := by decide +kernel

private theorem box11135_12_gram15_run : box11135_12_gram14_left.bind (run row11135Orientation.signs 6 0x321021303210213063943264) = box11135_12_gram15_run0 :=
  box11135_12_gram15_run0_eq

private def box11135_12_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_12_gram15_run0 0 0 3 6 (138963843291753) false).map Grid.toRows)
private def box11135_12_gram15_left : Option (Grid 12) := box11135_12_gram15_leftRows.map Grid.ofRows
private theorem box11135_12_gram15_left_eq : splitChild? row11135Orientation.signs box11135_12_gram15_run0 0 0 3 6 (138963843291753) false = box11135_12_gram15_left := by decide +kernel

private def box11135_12_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_12_gram15_run0 0 0 3 6 (138963843291753) true).map Grid.toRows)
private def box11135_12_gram15_right : Option (Grid 12) := box11135_12_gram15_rightRows.map Grid.ofRows
private theorem box11135_12_gram15_right_eq : splitChild? row11135Orientation.signs box11135_12_gram15_run0 0 0 3 6 (138963843291753) true = box11135_12_gram15_right := by decide +kernel

private def box11135_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_12_gram15_left.bind (run row11135Orientation.signs 3 0xb07370636031))).map Grid.toRows)
private def box11135_12_gram16_run0 : Option (Grid 12) := box11135_12_gram16_run0Rows.map Grid.ofRows
private theorem box11135_12_gram16_run0_eq : (box11135_12_gram15_left.bind (run row11135Orientation.signs 3 0xb07370636031)) = box11135_12_gram16_run0 := by decide +kernel

private theorem box11135_12_gram16_run : box11135_12_gram15_left.bind (run row11135Orientation.signs 3 0xb07370636031) = box11135_12_gram16_run0 :=
  box11135_12_gram16_run0_eq

private def box11135_12_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_12_gram16_run0 0 0 3 4 (48590459922161) false).map Grid.toRows)
private def box11135_12_gram16_left : Option (Grid 12) := box11135_12_gram16_leftRows.map Grid.ofRows
private theorem box11135_12_gram16_left_eq : splitChild? row11135Orientation.signs box11135_12_gram16_run0 0 0 3 4 (48590459922161) false = box11135_12_gram16_left := by decide +kernel

private def box11135_12_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_12_gram16_run0 0 0 3 4 (48590459922161) true).map Grid.toRows)
private def box11135_12_gram16_right : Option (Grid 12) := box11135_12_gram16_rightRows.map Grid.ofRows
private theorem box11135_12_gram16_right_eq : splitChild? row11135Orientation.signs box11135_12_gram16_run0 0 0 3 4 (48590459922161) true = box11135_12_gram16_right := by decide +kernel

private def box11135_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_12_gram16_left.bind (run row11135Orientation.signs 5 0x74323210726321303264))).map Grid.toRows)
private def box11135_12_gram17_run0 : Option (Grid 12) := box11135_12_gram17_run0Rows.map Grid.ofRows
private theorem box11135_12_gram17_run0_eq : (box11135_12_gram16_left.bind (run row11135Orientation.signs 5 0x74323210726321303264)) = box11135_12_gram17_run0 := by decide +kernel

private theorem box11135_12_gram17_run : box11135_12_gram16_left.bind (run row11135Orientation.signs 5 0x74323210726321303264) = box11135_12_gram17_run0 :=
  box11135_12_gram17_run0_eq

private def box11135_12_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_12_gram17_run0 0 0 3 6 (126862928090210) false).map Grid.toRows)
private def box11135_12_gram17_left : Option (Grid 12) := box11135_12_gram17_leftRows.map Grid.ofRows
private theorem box11135_12_gram17_left_eq : splitChild? row11135Orientation.signs box11135_12_gram17_run0 0 0 3 6 (126862928090210) false = box11135_12_gram17_left := by decide +kernel

private def box11135_12_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_12_gram17_run0 0 0 3 6 (126862928090210) true).map Grid.toRows)
private def box11135_12_gram17_right : Option (Grid 12) := box11135_12_gram17_rightRows.map Grid.ofRows
private theorem box11135_12_gram17_right_eq : splitChild? row11135Orientation.signs box11135_12_gram17_run0 0 0 3 6 (126862928090210) true = box11135_12_gram17_right := by decide +kernel

private def box11135_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_12_gram17_left.bind (run row11135Orientation.signs 2 0xba63a643))).map Grid.toRows)
private def box11135_12_gram18_run0 : Option (Grid 12) := box11135_12_gram18_run0Rows.map Grid.ofRows
private theorem box11135_12_gram18_run0_eq : (box11135_12_gram17_left.bind (run row11135Orientation.signs 2 0xba63a643)) = box11135_12_gram18_run0 := by decide +kernel

private theorem box11135_12_gram18_run : box11135_12_gram17_left.bind (run row11135Orientation.signs 2 0xba63a643) = box11135_12_gram18_run0 :=
  box11135_12_gram18_run0_eq

private def box11135_12_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_12_gram18_run0 0 0 3 4 (37589310703309) false).map Grid.toRows)
private def box11135_12_gram18_left : Option (Grid 12) := box11135_12_gram18_leftRows.map Grid.ofRows
private theorem box11135_12_gram18_left_eq : splitChild? row11135Orientation.signs box11135_12_gram18_run0 0 0 3 4 (37589310703309) false = box11135_12_gram18_left := by decide +kernel

private def box11135_12_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_12_gram18_run0 0 0 3 4 (37589310703309) true).map Grid.toRows)
private def box11135_12_gram18_right : Option (Grid 12) := box11135_12_gram18_rightRows.map Grid.ofRows
private theorem box11135_12_gram18_right_eq : splitChild? row11135Orientation.signs box11135_12_gram18_run0 0 0 3 4 (37589310703309) true = box11135_12_gram18_right := by decide +kernel

private def box11135_12_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_12_gram18_left.bind (run row11135Orientation.signs 23 0x43a23210a3b7a2b5b26565b4b364ba63b463b643b243b4322130b398b9a7b4a7a964976493643264ba637463a643))).map Grid.toRows)
private def box11135_12_gram19_run0 : Option (Grid 12) := box11135_12_gram19_run0Rows.map Grid.ofRows
private theorem box11135_12_gram19_run0_eq : (box11135_12_gram18_left.bind (run row11135Orientation.signs 23 0x43a23210a3b7a2b5b26565b4b364ba63b463b643b243b4322130b398b9a7b4a7a964976493643264ba637463a643)) = box11135_12_gram19_run0 := by decide +kernel

private theorem box11135_12_gram19_run : box11135_12_gram18_left.bind (run row11135Orientation.signs 23 0x43a23210a3b7a2b5b26565b4b364ba63b463b643b243b4322130b398b9a7b4a7a964976493643264ba637463a643) = box11135_12_gram19_run0 :=
  box11135_12_gram19_run0_eq

def box11135_12_gram19 : Tree 12 := .close 23 0x43a23210a3b7a2b5b26565b4b364ba63b463b643b243b4322130b398b9a7b4a7a964976493643264ba637463a643
private theorem box11135_12_gram19_checked : box11135_12_gram19.checkToFrom row11135Orientation.signs (fun _ => false) box11135_12_gram18_left = true :=
  Tree.checkToFrom_close_eq box11135_12_gram19_run (by decide +kernel)

private def box11135_12_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_12_gram18_right.bind (run row11135Orientation.signs 15 0xb983b943b3429342324042304320b398b9a7b4a7a9649364326474634031))).map Grid.toRows)
private def box11135_12_gram20_run0 : Option (Grid 12) := box11135_12_gram20_run0Rows.map Grid.ofRows
private theorem box11135_12_gram20_run0_eq : (box11135_12_gram18_right.bind (run row11135Orientation.signs 15 0xb983b943b3429342324042304320b398b9a7b4a7a9649364326474634031)) = box11135_12_gram20_run0 := by decide +kernel

private theorem box11135_12_gram20_run : box11135_12_gram18_right.bind (run row11135Orientation.signs 15 0xb983b943b3429342324042304320b398b9a7b4a7a9649364326474634031) = box11135_12_gram20_run0 :=
  box11135_12_gram20_run0_eq

def box11135_12_gram20 : Tree 12 := .close 15 0xb983b943b3429342324042304320b398b9a7b4a7a9649364326474634031
private theorem box11135_12_gram20_checked : box11135_12_gram20.checkToFrom row11135Orientation.signs (fun _ => false) box11135_12_gram18_right = true :=
  Tree.checkToFrom_close_eq box11135_12_gram20_run (by decide +kernel)

def box11135_12_gram18 : Tree 12 := .split 2 0xba63a643 3 4 (37589310703309) box11135_12_gram19 box11135_12_gram20
private theorem box11135_12_gram18_checked : box11135_12_gram18.checkToFrom row11135Orientation.signs (fun _ => false) box11135_12_gram17_left = true :=
  Tree.checkToFrom_split_eq box11135_12_gram18_run box11135_12_gram18_left_eq box11135_12_gram18_right_eq box11135_12_gram19_checked box11135_12_gram20_checked

private def box11135_12_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_12_gram17_right.bind (run row11135Orientation.signs 32 0xb498b9a7b4a78496b986b186b2658694ba6465b29072b142b271b498b9a7b4a78496b986b186b2658694ba6472637063924365b29162b14271323210b498b9a7b4a78496b986b2658694ba6472634263924365b26032b27121303210b498b9a78496b986b1868694ba64b1427132b498b9a7b4a78496b9868694ba64726321303210b498b9a7b4a78496b9868694ba64b42121303210b4a78496b186b2658694ba6465b2b271b42121303210b4988496b986b186b2658694726365b28496869490627132b27121303210b9a7b4a784968694b183ba6374637263743221308496b386a964936453643264846354638163a64353628631))).map Grid.toRows)
private def box11135_12_gram21_run0 : Option (Grid 12) := box11135_12_gram21_run0Rows.map Grid.ofRows
private theorem box11135_12_gram21_run0_eq : (box11135_12_gram17_right.bind (run row11135Orientation.signs 32 0xb498b9a7b4a78496b986b186b2658694ba6465b29072b142b271b498b9a7b4a78496b986b186b2658694ba6472637063924365b29162b14271323210b498b9a7b4a78496b986b2658694ba6472634263924365b26032b27121303210b498b9a78496b986b1868694ba64b1427132b498b9a7b4a78496b9868694ba64726321303210b498b9a7b4a78496b9868694ba64b42121303210b4a78496b186b2658694ba6465b2b271b42121303210b4988496b986b186b2658694726365b28496869490627132b27121303210b9a7b4a784968694b183ba6374637263743221308496b386a964936453643264846354638163a64353628631)) = box11135_12_gram21_run0 := by decide +kernel

private def box11135_12_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_12_gram21_run0.bind (run row11135Orientation.signs 32 0xb498b9a7b4a78496b986b186b2658694ba6465b29072b142b271b498b9a7b4a78496b986b186b2658694ba6472637063924365b29162b14271323210b498b9a7b4a78496b986b2658694ba6472634263924365b26032b27121303210b498b9a78496b986b1868694ba64b1427132b498b9a7b4a78496b9868694ba64726321303210b498b9a7b4a78496b9868694ba64b42121303210b4a78496b186b2658694ba6465b2b271b42121303210b4988496b986b186b265))).map Grid.toRows)
private def box11135_12_gram21_run32 : Option (Grid 12) := box11135_12_gram21_run32Rows.map Grid.ofRows
private theorem box11135_12_gram21_run32_eq : (box11135_12_gram21_run0.bind (run row11135Orientation.signs 32 0xb498b9a7b4a78496b986b186b2658694ba6465b29072b142b271b498b9a7b4a78496b986b186b2658694ba6472637063924365b29162b14271323210b498b9a7b4a78496b986b2658694ba6472634263924365b26032b27121303210b498b9a78496b986b1868694ba64b1427132b498b9a7b4a78496b9868694ba64726321303210b498b9a7b4a78496b9868694ba64b42121303210b4a78496b186b2658694ba6465b2b271b42121303210b4988496b986b186b265)) = box11135_12_gram21_run32 := by decide +kernel

private def box11135_12_gram21_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_12_gram21_run32.bind (run row11135Orientation.signs 32 0xb498b9a7b4a78496b986b186b2658694ba6465b29072b142b271b498b9a7b4a78496b986b186b2658694ba6472637063924365b29162b14271323210b498b9a7b4a78496b986b2658694ba6472634263924365b26032b27121303210b498b9a78496b986b1868694ba64b1427132b498b9a7b4a78496))).map Grid.toRows)
private def box11135_12_gram21_run64 : Option (Grid 12) := box11135_12_gram21_run64Rows.map Grid.ofRows
private theorem box11135_12_gram21_run64_eq : (box11135_12_gram21_run32.bind (run row11135Orientation.signs 32 0xb498b9a7b4a78496b986b186b2658694ba6465b29072b142b271b498b9a7b4a78496b986b186b2658694ba6472637063924365b29162b14271323210b498b9a7b4a78496b986b2658694ba6472634263924365b26032b27121303210b498b9a78496b986b1868694ba64b1427132b498b9a7b4a78496)) = box11135_12_gram21_run64 := by decide +kernel

private def box11135_12_gram21_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_12_gram21_run64.bind (run row11135Orientation.signs 27 0xb498b9a7b4a78496b986b186b2658694ba6465b29072b142b271b498b9a7b4a78496b986b186b2658694ba6472637063924365b29162))).map Grid.toRows)
private def box11135_12_gram21_run96 : Option (Grid 12) := box11135_12_gram21_run96Rows.map Grid.ofRows
private theorem box11135_12_gram21_run96_eq : (box11135_12_gram21_run64.bind (run row11135Orientation.signs 27 0xb498b9a7b4a78496b986b186b2658694ba6465b29072b142b271b498b9a7b4a78496b986b186b2658694ba6472637063924365b29162)) = box11135_12_gram21_run96 := by decide +kernel

private theorem box11135_12_gram21_run : box11135_12_gram17_right.bind (run row11135Orientation.signs 123 0xb498b9a7b4a78496b986b186b2658694ba6465b29072b142b271b498b9a7b4a78496b986b186b2658694ba6472637063924365b29162b14271323210b498b9a7b4a78496b986b2658694ba6472634263924365b26032b27121303210b498b9a78496b986b1868694ba64b1427132b498b9a7b4a78496b9868694ba64726321303210b498b9a7b4a78496b9868694ba64b42121303210b4a78496b186b2658694ba6465b2b271b42121303210b4988496b986b186b2658694726365b28496869490627132b27121303210b9a7b4a784968694b183ba6374637263743221308496b386a964936453643264846354638163a64353628631) = box11135_12_gram21_run96 :=
  run_from_eq row11135Orientation.signs 32 91 0xb498b9a7b4a78496b986b186b2658694ba6465b29072b142b271b498b9a7b4a78496b986b186b2658694ba6472637063924365b29162b14271323210b498b9a7b4a78496b986b2658694ba6472634263924365b26032b27121303210b498b9a78496b986b1868694ba64b1427132b498b9a7b4a78496b9868694ba64726321303210b498b9a7b4a78496b9868694ba64b42121303210b4a78496b186b2658694ba6465b2b271b42121303210b4988496b986b186b2658694726365b28496869490627132b27121303210b9a7b4a784968694b183ba6374637263743221308496b386a964936453643264846354638163a64353628631 box11135_12_gram21_run0_eq (run_from_eq row11135Orientation.signs 32 59 0xb498b9a7b4a78496b986b186b2658694ba6465b29072b142b271b498b9a7b4a78496b986b186b2658694ba6472637063924365b29162b14271323210b498b9a7b4a78496b986b2658694ba6472634263924365b26032b27121303210b498b9a78496b986b1868694ba64b1427132b498b9a7b4a78496b9868694ba64726321303210b498b9a7b4a78496b9868694ba64b42121303210b4a78496b186b2658694ba6465b2b271b42121303210b4988496b986b186b265 box11135_12_gram21_run32_eq (run_from_eq row11135Orientation.signs 32 27 0xb498b9a7b4a78496b986b186b2658694ba6465b29072b142b271b498b9a7b4a78496b986b186b2658694ba6472637063924365b29162b14271323210b498b9a7b4a78496b986b2658694ba6472634263924365b26032b27121303210b498b9a78496b986b1868694ba64b1427132b498b9a7b4a78496 box11135_12_gram21_run64_eq (box11135_12_gram21_run96_eq)))

private def box11135_12_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_12_gram21_run96 0 0 3 4 (37589310703309) false).map Grid.toRows)
private def box11135_12_gram21_left : Option (Grid 12) := box11135_12_gram21_leftRows.map Grid.ofRows
private theorem box11135_12_gram21_left_eq : splitChild? row11135Orientation.signs box11135_12_gram21_run96 0 0 3 4 (37589310703309) false = box11135_12_gram21_left := by decide +kernel

private def box11135_12_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_12_gram21_run96 0 0 3 4 (37589310703309) true).map Grid.toRows)
private def box11135_12_gram21_right : Option (Grid 12) := box11135_12_gram21_rightRows.map Grid.ofRows
private theorem box11135_12_gram21_right_eq : splitChild? row11135Orientation.signs box11135_12_gram21_run96 0 0 3 4 (37589310703309) true = box11135_12_gram21_right := by decide +kernel

private def box11135_12_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_12_gram21_left.bind (run row11135Orientation.signs 32 0xb0525042b2712130321072a9b198b098b9a7a2b5b1a5a9649764b25454a37263a64351b274a2b1a291629062ba52a3425342a142514271326032b271ba21b42121303210b198a3b7a1b7b9a7a2b553b450b4b25454a372634263a24392439162ba525342b142a1427132b271ba21b42121303210b198a1b7a2b5b265ba6454a372634263a2439162b142a1427132b2716521b421213053203210b198b9a7b6a7b4a7a2b5b26550b46194ba647263914365b29162b1425142b0427132b271b4212130b198b098b9a7b4a7b2656194ba64a96497649364326454a374634263a6439143904365b25362b052b1425042b2714031))).map Grid.toRows)
private def box11135_12_gram22_run0 : Option (Grid 12) := box11135_12_gram22_run0Rows.map Grid.ofRows
private theorem box11135_12_gram22_run0_eq : (box11135_12_gram21_left.bind (run row11135Orientation.signs 32 0xb0525042b2712130321072a9b198b098b9a7a2b5b1a5a9649764b25454a37263a64351b274a2b1a291629062ba52a3425342a142514271326032b271ba21b42121303210b198a3b7a1b7b9a7a2b553b450b4b25454a372634263a24392439162ba525342b142a1427132b271ba21b42121303210b198a1b7a2b5b265ba6454a372634263a2439162b142a1427132b2716521b421213053203210b198b9a7b6a7b4a7a2b5b26550b46194ba647263914365b29162b1425142b0427132b271b4212130b198b098b9a7b4a7b2656194ba64a96497649364326454a374634263a6439143904365b25362b052b1425042b2714031)) = box11135_12_gram22_run0 := by decide +kernel

private def box11135_12_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_12_gram22_run0.bind (run row11135Orientation.signs 32 0xb0525042b2712130321072a9b198b098b9a7a2b5b1a5a9649764b25454a37263a64351b274a2b1a291629062ba52a3425342a142514271326032b271ba21b42121303210b198a3b7a1b7b9a7a2b553b450b4b25454a372634263a24392439162ba525342b142a1427132b271ba21b42121303210b198a1b7a2b5b265ba6454a372634263a2439162b142a1427132b2716521b421213053203210b198b9a7b6a7b4a7a2b5b26550b46194ba647263914365b2))).map Grid.toRows)
private def box11135_12_gram22_run32 : Option (Grid 12) := box11135_12_gram22_run32Rows.map Grid.ofRows
private theorem box11135_12_gram22_run32_eq : (box11135_12_gram22_run0.bind (run row11135Orientation.signs 32 0xb0525042b2712130321072a9b198b098b9a7a2b5b1a5a9649764b25454a37263a64351b274a2b1a291629062ba52a3425342a142514271326032b271ba21b42121303210b198a3b7a1b7b9a7a2b553b450b4b25454a372634263a24392439162ba525342b142a1427132b271ba21b42121303210b198a1b7a2b5b265ba6454a372634263a2439162b142a1427132b2716521b421213053203210b198b9a7b6a7b4a7a2b5b26550b46194ba647263914365b2)) = box11135_12_gram22_run32 := by decide +kernel

private def box11135_12_gram22_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_12_gram22_run32.bind (run row11135Orientation.signs 32 0xb0525042b2712130321072a9b198b098b9a7a2b5b1a5a9649764b25454a37263a64351b274a2b1a291629062ba52a3425342a142514271326032b271ba21b42121303210b198a3b7a1b7b9a7a2b553b450b4b25454a372634263a24392439162ba525342b142a1427132b271ba21b4212130))).map Grid.toRows)
private def box11135_12_gram22_run64 : Option (Grid 12) := box11135_12_gram22_run64Rows.map Grid.ofRows
private theorem box11135_12_gram22_run64_eq : (box11135_12_gram22_run32.bind (run row11135Orientation.signs 32 0xb0525042b2712130321072a9b198b098b9a7a2b5b1a5a9649764b25454a37263a64351b274a2b1a291629062ba52a3425342a142514271326032b271ba21b42121303210b198a3b7a1b7b9a7a2b553b450b4b25454a372634263a24392439162ba525342b142a1427132b271ba21b4212130)) = box11135_12_gram22_run64 := by decide +kernel

private def box11135_12_gram22_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_12_gram22_run64.bind (run row11135Orientation.signs 25 0xb0525042b2712130321072a9b198b098b9a7a2b5b1a5a9649764b25454a37263a64351b274a2b1a291629062ba52a3425342))).map Grid.toRows)
private def box11135_12_gram22_run96 : Option (Grid 12) := box11135_12_gram22_run96Rows.map Grid.ofRows
private theorem box11135_12_gram22_run96_eq : (box11135_12_gram22_run64.bind (run row11135Orientation.signs 25 0xb0525042b2712130321072a9b198b098b9a7a2b5b1a5a9649764b25454a37263a64351b274a2b1a291629062ba52a3425342)) = box11135_12_gram22_run96 := by decide +kernel

private theorem box11135_12_gram22_run : box11135_12_gram21_left.bind (run row11135Orientation.signs 121 0xb0525042b2712130321072a9b198b098b9a7a2b5b1a5a9649764b25454a37263a64351b274a2b1a291629062ba52a3425342a142514271326032b271ba21b42121303210b198a3b7a1b7b9a7a2b553b450b4b25454a372634263a24392439162ba525342b142a1427132b271ba21b42121303210b198a1b7a2b5b265ba6454a372634263a2439162b142a1427132b2716521b421213053203210b198b9a7b6a7b4a7a2b5b26550b46194ba647263914365b29162b1425142b0427132b271b4212130b198b098b9a7b4a7b2656194ba64a96497649364326454a374634263a6439143904365b25362b052b1425042b2714031) = box11135_12_gram22_run96 :=
  run_from_eq row11135Orientation.signs 32 89 0xb0525042b2712130321072a9b198b098b9a7a2b5b1a5a9649764b25454a37263a64351b274a2b1a291629062ba52a3425342a142514271326032b271ba21b42121303210b198a3b7a1b7b9a7a2b553b450b4b25454a372634263a24392439162ba525342b142a1427132b271ba21b42121303210b198a1b7a2b5b265ba6454a372634263a2439162b142a1427132b2716521b421213053203210b198b9a7b6a7b4a7a2b5b26550b46194ba647263914365b29162b1425142b0427132b271b4212130b198b098b9a7b4a7b2656194ba64a96497649364326454a374634263a6439143904365b25362b052b1425042b2714031 box11135_12_gram22_run0_eq (run_from_eq row11135Orientation.signs 32 57 0xb0525042b2712130321072a9b198b098b9a7a2b5b1a5a9649764b25454a37263a64351b274a2b1a291629062ba52a3425342a142514271326032b271ba21b42121303210b198a3b7a1b7b9a7a2b553b450b4b25454a372634263a24392439162ba525342b142a1427132b271ba21b42121303210b198a1b7a2b5b265ba6454a372634263a2439162b142a1427132b2716521b421213053203210b198b9a7b6a7b4a7a2b5b26550b46194ba647263914365b2 box11135_12_gram22_run32_eq (run_from_eq row11135Orientation.signs 32 25 0xb0525042b2712130321072a9b198b098b9a7a2b5b1a5a9649764b25454a37263a64351b274a2b1a291629062ba52a3425342a142514271326032b271ba21b42121303210b198a3b7a1b7b9a7a2b553b450b4b25454a372634263a24392439162ba525342b142a1427132b271ba21b4212130 box11135_12_gram22_run64_eq (box11135_12_gram22_run96_eq)))

def box11135_12_gram22 : Tree 12 := .close 121 0xb0525042b2712130321072a9b198b098b9a7a2b5b1a5a9649764b25454a37263a64351b274a2b1a291629062ba52a3425342a142514271326032b271ba21b42121303210b198a3b7a1b7b9a7a2b553b450b4b25454a372634263a24392439162ba525342b142a1427132b271ba21b42121303210b198a1b7a2b5b265ba6454a372634263a2439162b142a1427132b2716521b421213053203210b198b9a7b6a7b4a7a2b5b26550b46194ba647263914365b29162b1425142b0427132b271b4212130b198b098b9a7b4a7b2656194ba64a96497649364326454a374634263a6439143904365b25362b052b1425042b2714031
private theorem box11135_12_gram22_checked : box11135_12_gram22.checkToFrom row11135Orientation.signs (fun _ => false) box11135_12_gram21_left = true :=
  Tree.checkToFrom_close_eq box11135_12_gram22_run (by decide +kernel)

private def box11135_12_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_12_gram21_right.bind (run row11135Orientation.signs 3 0x436232414231))).map Grid.toRows)
private def box11135_12_gram23_run0 : Option (Grid 12) := box11135_12_gram23_run0Rows.map Grid.ofRows
private theorem box11135_12_gram23_run0_eq : (box11135_12_gram21_right.bind (run row11135Orientation.signs 3 0x436232414231)) = box11135_12_gram23_run0 := by decide +kernel

private theorem box11135_12_gram23_run : box11135_12_gram21_right.bind (run row11135Orientation.signs 3 0x436232414231) = box11135_12_gram23_run0 :=
  box11135_12_gram23_run0_eq

def box11135_12_gram23 : Tree 12 := .close 3 0x436232414231
private theorem box11135_12_gram23_checked : box11135_12_gram23.checkToFrom row11135Orientation.signs (fun _ => false) box11135_12_gram21_right = true :=
  Tree.checkToFrom_close_eq box11135_12_gram23_run (by decide +kernel)

def box11135_12_gram21 : Tree 12 := .split 123 0xb498b9a7b4a78496b986b186b2658694ba6465b29072b142b271b498b9a7b4a78496b986b186b2658694ba6472637063924365b29162b14271323210b498b9a7b4a78496b986b2658694ba6472634263924365b26032b27121303210b498b9a78496b986b1868694ba64b1427132b498b9a7b4a78496b9868694ba64726321303210b498b9a7b4a78496b9868694ba64b42121303210b4a78496b186b2658694ba6465b2b271b42121303210b4988496b986b186b2658694726365b28496869490627132b27121303210b9a7b4a784968694b183ba6374637263743221308496b386a964936453643264846354638163a64353628631 3 4 (37589310703309) box11135_12_gram22 box11135_12_gram23
private theorem box11135_12_gram21_checked : box11135_12_gram21.checkToFrom row11135Orientation.signs (fun _ => false) box11135_12_gram17_right = true :=
  Tree.checkToFrom_split_eq box11135_12_gram21_run box11135_12_gram21_left_eq box11135_12_gram21_right_eq box11135_12_gram22_checked box11135_12_gram23_checked

def box11135_12_gram17 : Tree 12 := .split 5 0x74323210726321303264 3 6 (126862928090210) box11135_12_gram18 box11135_12_gram21
private theorem box11135_12_gram17_checked : box11135_12_gram17.checkToFrom row11135Orientation.signs (fun _ => false) box11135_12_gram16_left = true :=
  Tree.checkToFrom_split_eq box11135_12_gram17_run box11135_12_gram17_left_eq box11135_12_gram17_right_eq box11135_12_gram18_checked box11135_12_gram21_checked

private def box11135_12_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_12_gram16_right.bind (run row11135Orientation.signs 3 0x432032644031))).map Grid.toRows)
private def box11135_12_gram24_run0 : Option (Grid 12) := box11135_12_gram24_run0Rows.map Grid.ofRows
private theorem box11135_12_gram24_run0_eq : (box11135_12_gram16_right.bind (run row11135Orientation.signs 3 0x432032644031)) = box11135_12_gram24_run0 := by decide +kernel

private theorem box11135_12_gram24_run : box11135_12_gram16_right.bind (run row11135Orientation.signs 3 0x432032644031) = box11135_12_gram24_run0 :=
  box11135_12_gram24_run0_eq

def box11135_12_gram24 : Tree 12 := .close 3 0x432032644031
private theorem box11135_12_gram24_checked : box11135_12_gram24.checkToFrom row11135Orientation.signs (fun _ => false) box11135_12_gram16_right = true :=
  Tree.checkToFrom_close_eq box11135_12_gram24_run (by decide +kernel)

def box11135_12_gram16 : Tree 12 := .split 3 0xb07370636031 3 4 (48590459922161) box11135_12_gram17 box11135_12_gram24
private theorem box11135_12_gram16_checked : box11135_12_gram16.checkToFrom row11135Orientation.signs (fun _ => false) box11135_12_gram15_left = true :=
  Tree.checkToFrom_split_eq box11135_12_gram16_run box11135_12_gram16_left_eq box11135_12_gram16_right_eq box11135_12_gram17_checked box11135_12_gram24_checked

private def box11135_12_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_12_gram15_right.bind (run row11135Orientation.signs 32 0xba52ba42b271a241b42121303210a1b7b4a7b186a2b5b265869461949184ba64326474637263426381636582856243629162743271326132b261726182418231b421432121303210b4a784964286b186b2658694639461949184ba643264b4637463726365b29162b27192418241b4217421432161302130b4968496b986b386b18663943264b18360838463726391638163a6434362326186316031))).map Grid.toRows)
private def box11135_12_gram25_run0 : Option (Grid 12) := box11135_12_gram25_run0Rows.map Grid.ofRows
private theorem box11135_12_gram25_run0_eq : (box11135_12_gram15_right.bind (run row11135Orientation.signs 32 0xba52ba42b271a241b42121303210a1b7b4a7b186a2b5b265869461949184ba64326474637263426381636582856243629162743271326132b261726182418231b421432121303210b4a784964286b186b2658694639461949184ba643264b4637463726365b29162b27192418241b4217421432161302130b4968496b986b386b18663943264b18360838463726391638163a6434362326186316031)) = box11135_12_gram25_run0 := by decide +kernel

private def box11135_12_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_12_gram25_run0.bind (run row11135Orientation.signs 32 0xba52ba42b271a241b42121303210a1b7b4a7b186a2b5b265869461949184ba64326474637263426381636582856243629162743271326132b261726182418231b421432121303210b4a784964286b186b2658694639461949184ba64))).map Grid.toRows)
private def box11135_12_gram25_run32 : Option (Grid 12) := box11135_12_gram25_run32Rows.map Grid.ofRows
private theorem box11135_12_gram25_run32_eq : (box11135_12_gram25_run0.bind (run row11135Orientation.signs 32 0xba52ba42b271a241b42121303210a1b7b4a7b186a2b5b265869461949184ba64326474637263426381636582856243629162743271326132b261726182418231b421432121303210b4a784964286b186b2658694639461949184ba64)) = box11135_12_gram25_run32 := by decide +kernel

private def box11135_12_gram25_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_12_gram25_run32.bind (run row11135Orientation.signs 14 0xba52ba42b271a241b42121303210a1b7b4a7b186a2b5b26586946194))).map Grid.toRows)
private def box11135_12_gram25_run64 : Option (Grid 12) := box11135_12_gram25_run64Rows.map Grid.ofRows
private theorem box11135_12_gram25_run64_eq : (box11135_12_gram25_run32.bind (run row11135Orientation.signs 14 0xba52ba42b271a241b42121303210a1b7b4a7b186a2b5b26586946194)) = box11135_12_gram25_run64 := by decide +kernel

private theorem box11135_12_gram25_run : box11135_12_gram15_right.bind (run row11135Orientation.signs 78 0xba52ba42b271a241b42121303210a1b7b4a7b186a2b5b265869461949184ba64326474637263426381636582856243629162743271326132b261726182418231b421432121303210b4a784964286b186b2658694639461949184ba643264b4637463726365b29162b27192418241b4217421432161302130b4968496b986b386b18663943264b18360838463726391638163a6434362326186316031) = box11135_12_gram25_run64 :=
  run_from_eq row11135Orientation.signs 32 46 0xba52ba42b271a241b42121303210a1b7b4a7b186a2b5b265869461949184ba64326474637263426381636582856243629162743271326132b261726182418231b421432121303210b4a784964286b186b2658694639461949184ba643264b4637463726365b29162b27192418241b4217421432161302130b4968496b986b386b18663943264b18360838463726391638163a6434362326186316031 box11135_12_gram25_run0_eq (run_from_eq row11135Orientation.signs 32 14 0xba52ba42b271a241b42121303210a1b7b4a7b186a2b5b265869461949184ba64326474637263426381636582856243629162743271326132b261726182418231b421432121303210b4a784964286b186b2658694639461949184ba64 box11135_12_gram25_run32_eq (box11135_12_gram25_run64_eq))

def box11135_12_gram25 : Tree 12 := .close 78 0xba52ba42b271a241b42121303210a1b7b4a7b186a2b5b265869461949184ba64326474637263426381636582856243629162743271326132b261726182418231b421432121303210b4a784964286b186b2658694639461949184ba643264b4637463726365b29162b27192418241b4217421432161302130b4968496b986b386b18663943264b18360838463726391638163a6434362326186316031
private theorem box11135_12_gram25_checked : box11135_12_gram25.checkToFrom row11135Orientation.signs (fun _ => false) box11135_12_gram15_right = true :=
  Tree.checkToFrom_close_eq box11135_12_gram25_run (by decide +kernel)

def box11135_12_gram15 : Tree 12 := .split 6 0x321021303210213063943264 3 6 (138963843291753) box11135_12_gram16 box11135_12_gram25
private theorem box11135_12_gram15_checked : box11135_12_gram15.checkToFrom row11135Orientation.signs (fun _ => false) box11135_12_gram14_left = true :=
  Tree.checkToFrom_split_eq box11135_12_gram15_run box11135_12_gram15_left_eq box11135_12_gram15_right_eq box11135_12_gram16_checked box11135_12_gram25_checked

private def box11135_12_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_12_gram14_right.bind (run row11135Orientation.signs 3 0x312032644362))).map Grid.toRows)
private def box11135_12_gram26_run0 : Option (Grid 12) := box11135_12_gram26_run0Rows.map Grid.ofRows
private theorem box11135_12_gram26_run0_eq : (box11135_12_gram14_right.bind (run row11135Orientation.signs 3 0x312032644362)) = box11135_12_gram26_run0 := by decide +kernel

private theorem box11135_12_gram26_run : box11135_12_gram14_right.bind (run row11135Orientation.signs 3 0x312032644362) = box11135_12_gram26_run0 :=
  box11135_12_gram26_run0_eq

def box11135_12_gram26 : Tree 12 := .close 3 0x312032644362
private theorem box11135_12_gram26_checked : box11135_12_gram26.checkToFrom row11135Orientation.signs (fun _ => false) box11135_12_gram14_right = true :=
  Tree.checkToFrom_close_eq box11135_12_gram26_run (by decide +kernel)

def box11135_12_gram14 : Tree 12 := .split 3 0x32102130b386 3 4 (70592758359865) box11135_12_gram15 box11135_12_gram26
private theorem box11135_12_gram14_checked : box11135_12_gram14.checkToFrom row11135Orientation.signs (fun _ => false) box11135_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box11135_12_gram14_run box11135_12_gram14_left_eq box11135_12_gram14_right_eq box11135_12_gram15_checked box11135_12_gram26_checked

def box11135_12_gram0 : Tree 12 := .split 4 0xb26565b285b67261 3 6 (114762012888668) box11135_12_gram1 box11135_12_gram14
private theorem box11135_12_gram0_checked : box11135_12_gram0.checkToFrom row11135Orientation.signs (fun _ => false) box11135_12_start = true :=
  Tree.checkToFrom_split_eq box11135_12_gram0_run box11135_12_gram0_left_eq box11135_12_gram0_right_eq box11135_12_gram1_checked box11135_12_gram14_checked

def box11135_12 : CoherenceTree 12 := .box box11135_12_gram0

theorem box11135_12_checked : box11135_12.withAngles row11135Pattern row11135Orientation.signs row11135Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11135Pattern) (s := row11135Orientation.signs) (cuts := row11135Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box11135_12_gram0)
    box11135_12_start_eq box11135_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
