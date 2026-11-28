module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13175Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13175Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 13175 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box13175_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row13175Pattern row13175Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box13175_12_start : Option (Grid 12) := box13175_12_startRows.map Grid.ofRows
private theorem box13175_12_start_eq : (some (angleStart row13175Pattern row13175Cuts (208221114021707, 208590549928640))) = box13175_12_start := by decide +kernel

private def box13175_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_12_start.bind (run row13175Orientation.signs 5 0x21309083327043b993b8))).map Grid.toRows)
private def box13175_12_gram0_run0 : Option (Grid 12) := box13175_12_gram0_run0Rows.map Grid.ofRows
private theorem box13175_12_gram0_run0_eq : (box13175_12_start.bind (run row13175Orientation.signs 5 0x21309083327043b993b8)) = box13175_12_gram0_run0 := by decide +kernel

private theorem box13175_12_gram0_run : box13175_12_start.bind (run row13175Orientation.signs 5 0x21309083327043b993b8) = box13175_12_gram0_run0 :=
  box13175_12_gram0_run0_eq

private def box13175_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_12_gram0_run0 0 0 4 7 (-119493070288183) false).map Grid.toRows)
private def box13175_12_gram0_left : Option (Grid 12) := box13175_12_gram0_leftRows.map Grid.ofRows
private theorem box13175_12_gram0_left_eq : splitChild? row13175Orientation.signs box13175_12_gram0_run0 0 0 4 7 (-119493070288183) false = box13175_12_gram0_left := by decide +kernel

private def box13175_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_12_gram0_run0 0 0 4 7 (-119493070288183) true).map Grid.toRows)
private def box13175_12_gram0_right : Option (Grid 12) := box13175_12_gram0_rightRows.map Grid.ofRows
private theorem box13175_12_gram0_right_eq : splitChild? row13175Orientation.signs box13175_12_gram0_run0 0 0 4 7 (-119493070288183) true = box13175_12_gram0_right := by decide +kernel

private def box13175_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_12_gram0_left.bind (run row13175Orientation.signs 5 0x75b474b554b774b554b7))).map Grid.toRows)
private def box13175_12_gram1_run0 : Option (Grid 12) := box13175_12_gram1_run0Rows.map Grid.ofRows
private theorem box13175_12_gram1_run0_eq : (box13175_12_gram0_left.bind (run row13175Orientation.signs 5 0x75b474b554b774b554b7)) = box13175_12_gram1_run0 := by decide +kernel

private theorem box13175_12_gram1_run : box13175_12_gram0_left.bind (run row13175Orientation.signs 5 0x75b474b554b774b554b7) = box13175_12_gram1_run0 :=
  box13175_12_gram1_run0_eq

def box13175_12_gram1 : Tree 12 := .close 5 0x75b474b554b774b554b7
private theorem box13175_12_gram1_checked : box13175_12_gram1.checkToFrom row13175Orientation.signs (fun _ => false) box13175_12_gram0_left = true :=
  Tree.checkToFrom_close_eq box13175_12_gram1_run (by decide +kernel)

private def box13175_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_12_gram0_right.bind (run row13175Orientation.signs 1 0xba74))).map Grid.toRows)
private def box13175_12_gram2_run0 : Option (Grid 12) := box13175_12_gram2_run0Rows.map Grid.ofRows
private theorem box13175_12_gram2_run0_eq : (box13175_12_gram0_right.bind (run row13175Orientation.signs 1 0xba74)) = box13175_12_gram2_run0 := by decide +kernel

private theorem box13175_12_gram2_run : box13175_12_gram0_right.bind (run row13175Orientation.signs 1 0xba74) = box13175_12_gram2_run0 :=
  box13175_12_gram2_run0_eq

private def box13175_12_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_12_gram2_run0 0 0 3 4 (94630039837890) false).map Grid.toRows)
private def box13175_12_gram2_left : Option (Grid 12) := box13175_12_gram2_leftRows.map Grid.ofRows
private theorem box13175_12_gram2_left_eq : splitChild? row13175Orientation.signs box13175_12_gram2_run0 0 0 3 4 (94630039837890) false = box13175_12_gram2_left := by decide +kernel

private def box13175_12_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_12_gram2_run0 0 0 3 4 (94630039837890) true).map Grid.toRows)
private def box13175_12_gram2_right : Option (Grid 12) := box13175_12_gram2_rightRows.map Grid.ofRows
private theorem box13175_12_gram2_right_eq : splitChild? row13175Orientation.signs box13175_12_gram2_run0 0 0 3 4 (94630039837890) true = box13175_12_gram2_right := by decide +kernel

private def box13175_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_12_gram2_left.bind (run row13175Orientation.signs 1 0x4031))).map Grid.toRows)
private def box13175_12_gram3_run0 : Option (Grid 12) := box13175_12_gram3_run0Rows.map Grid.ofRows
private theorem box13175_12_gram3_run0_eq : (box13175_12_gram2_left.bind (run row13175Orientation.signs 1 0x4031)) = box13175_12_gram3_run0 := by decide +kernel

private theorem box13175_12_gram3_run : box13175_12_gram2_left.bind (run row13175Orientation.signs 1 0x4031) = box13175_12_gram3_run0 :=
  box13175_12_gram3_run0_eq

private def box13175_12_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_12_gram3_run0 0 0 4 7 (-82356077347244) false).map Grid.toRows)
private def box13175_12_gram3_left : Option (Grid 12) := box13175_12_gram3_leftRows.map Grid.ofRows
private theorem box13175_12_gram3_left_eq : splitChild? row13175Orientation.signs box13175_12_gram3_run0 0 0 4 7 (-82356077347244) false = box13175_12_gram3_left := by decide +kernel

private def box13175_12_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_12_gram3_run0 0 0 4 7 (-82356077347244) true).map Grid.toRows)
private def box13175_12_gram3_right : Option (Grid 12) := box13175_12_gram3_rightRows.map Grid.ofRows
private theorem box13175_12_gram3_right_eq : splitChild? row13175Orientation.signs box13175_12_gram3_run0 0 0 4 7 (-82356077347244) true = box13175_12_gram3_right := by decide +kernel

private def box13175_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_12_gram3_left.bind (run row13175Orientation.signs 2 0xb05454b7))).map Grid.toRows)
private def box13175_12_gram4_run0 : Option (Grid 12) := box13175_12_gram4_run0Rows.map Grid.ofRows
private theorem box13175_12_gram4_run0_eq : (box13175_12_gram3_left.bind (run row13175Orientation.signs 2 0xb05454b7)) = box13175_12_gram4_run0 := by decide +kernel

private theorem box13175_12_gram4_run : box13175_12_gram3_left.bind (run row13175Orientation.signs 2 0xb05454b7) = box13175_12_gram4_run0 :=
  box13175_12_gram4_run0_eq

private def box13175_12_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_12_gram4_run0 0 0 3 4 (60609100661174) false).map Grid.toRows)
private def box13175_12_gram4_left : Option (Grid 12) := box13175_12_gram4_leftRows.map Grid.ofRows
private theorem box13175_12_gram4_left_eq : splitChild? row13175Orientation.signs box13175_12_gram4_run0 0 0 3 4 (60609100661174) false = box13175_12_gram4_left := by decide +kernel

private def box13175_12_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_12_gram4_run0 0 0 3 4 (60609100661174) true).map Grid.toRows)
private def box13175_12_gram4_right : Option (Grid 12) := box13175_12_gram4_rightRows.map Grid.ofRows
private theorem box13175_12_gram4_right_eq : splitChild? row13175Orientation.signs box13175_12_gram4_run0 0 0 3 4 (60609100661174) true = box13175_12_gram4_right := by decide +kernel

private def box13175_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_12_gram4_left.bind (run row13175Orientation.signs 4 0xb183814384b34031))).map Grid.toRows)
private def box13175_12_gram5_run0 : Option (Grid 12) := box13175_12_gram5_run0Rows.map Grid.ofRows
private theorem box13175_12_gram5_run0_eq : (box13175_12_gram4_left.bind (run row13175Orientation.signs 4 0xb183814384b34031)) = box13175_12_gram5_run0 := by decide +kernel

private theorem box13175_12_gram5_run : box13175_12_gram4_left.bind (run row13175Orientation.signs 4 0xb183814384b34031) = box13175_12_gram5_run0 :=
  box13175_12_gram5_run0_eq

private def box13175_12_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_12_gram5_run0 0 0 4 7 (-100924573817714) false).map Grid.toRows)
private def box13175_12_gram5_left : Option (Grid 12) := box13175_12_gram5_leftRows.map Grid.ofRows
private theorem box13175_12_gram5_left_eq : splitChild? row13175Orientation.signs box13175_12_gram5_run0 0 0 4 7 (-100924573817714) false = box13175_12_gram5_left := by decide +kernel

private def box13175_12_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_12_gram5_run0 0 0 4 7 (-100924573817714) true).map Grid.toRows)
private def box13175_12_gram5_right : Option (Grid 12) := box13175_12_gram5_rightRows.map Grid.ofRows
private theorem box13175_12_gram5_right_eq : splitChild? row13175Orientation.signs box13175_12_gram5_run0 0 0 4 7 (-100924573817714) true = box13175_12_gram5_right := by decide +kernel

private def box13175_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_12_gram5_left.bind (run row13175Orientation.signs 32 0x32b9219792a672b5b2a5ba74b254b2934293a251425192703270217093b8a5b7b3a792a6a29674b542b5a1b4b9a4ba74a974b1745174a354b2937093974391439052a2519270217093b8a5b754b792a674b5b875a1b4b9a495a4ba74a9745374b1745174b1548753974392439043704350439052a251217093b8a5b754b792a674b5b875a1b4b9a495a4ba74a9745374b1745174b15487539743924370435043a25142513270217093b8a5b754b774b5b875a1b4b9a4ba745374b17451748753704354b774b554b774b554b774b55374a9b3b94393b854b7b3a774b5a3b4ba7454b7b3a774b554b774b5a3b451b497a4a3747054a9b354b7b3a7a3b4ba74))).map Grid.toRows)
private def box13175_12_gram6_run0 : Option (Grid 12) := box13175_12_gram6_run0Rows.map Grid.ofRows
private theorem box13175_12_gram6_run0_eq : (box13175_12_gram5_left.bind (run row13175Orientation.signs 32 0x32b9219792a672b5b2a5ba74b254b2934293a251425192703270217093b8a5b7b3a792a6a29674b542b5a1b4b9a4ba74a974b1745174a354b2937093974391439052a2519270217093b8a5b754b792a674b5b875a1b4b9a495a4ba74a9745374b1745174b1548753974392439043704350439052a251217093b8a5b754b792a674b5b875a1b4b9a495a4ba74a9745374b1745174b15487539743924370435043a25142513270217093b8a5b754b774b5b875a1b4b9a4ba745374b17451748753704354b774b554b774b554b774b55374a9b3b94393b854b7b3a774b5a3b4ba7454b7b3a774b554b774b5a3b451b497a4a3747054a9b354b7b3a7a3b4ba74)) = box13175_12_gram6_run0 := by decide +kernel

private def box13175_12_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_12_gram6_run0.bind (run row13175Orientation.signs 32 0x32b9219792a672b5b2a5ba74b254b2934293a251425192703270217093b8a5b7b3a792a6a29674b542b5a1b4b9a4ba74a974b1745174a354b2937093974391439052a2519270217093b8a5b754b792a674b5b875a1b4b9a495a4ba74a9745374b1745174b1548753974392439043704350439052a251217093b8a5b754b792a674b5b875a1b4b9a495a4ba74a9745374b1745174b15487539743924370435043a25142513270217093b8a5b754b774b5b875a1b4b9a4ba745374b1745174))).map Grid.toRows)
private def box13175_12_gram6_run32 : Option (Grid 12) := box13175_12_gram6_run32Rows.map Grid.ofRows
private theorem box13175_12_gram6_run32_eq : (box13175_12_gram6_run0.bind (run row13175Orientation.signs 32 0x32b9219792a672b5b2a5ba74b254b2934293a251425192703270217093b8a5b7b3a792a6a29674b542b5a1b4b9a4ba74a974b1745174a354b2937093974391439052a2519270217093b8a5b754b792a674b5b875a1b4b9a495a4ba74a9745374b1745174b1548753974392439043704350439052a251217093b8a5b754b792a674b5b875a1b4b9a495a4ba74a9745374b1745174b15487539743924370435043a25142513270217093b8a5b754b774b5b875a1b4b9a4ba745374b1745174)) = box13175_12_gram6_run32 := by decide +kernel

private def box13175_12_gram6_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_12_gram6_run32.bind (run row13175Orientation.signs 32 0x32b9219792a672b5b2a5ba74b254b2934293a251425192703270217093b8a5b7b3a792a6a29674b542b5a1b4b9a4ba74a974b1745174a354b2937093974391439052a2519270217093b8a5b754b792a674b5b875a1b4b9a495a4ba74a9745374b1745174b1548753974392439043704350439052a251217093b8a5b754b7))).map Grid.toRows)
private def box13175_12_gram6_run64 : Option (Grid 12) := box13175_12_gram6_run64Rows.map Grid.ofRows
private theorem box13175_12_gram6_run64_eq : (box13175_12_gram6_run32.bind (run row13175Orientation.signs 32 0x32b9219792a672b5b2a5ba74b254b2934293a251425192703270217093b8a5b7b3a792a6a29674b542b5a1b4b9a4ba74a974b1745174a354b2937093974391439052a2519270217093b8a5b754b792a674b5b875a1b4b9a495a4ba74a9745374b1745174b1548753974392439043704350439052a251217093b8a5b754b7)) = box13175_12_gram6_run64 := by decide +kernel

private def box13175_12_gram6_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_12_gram6_run64.bind (run row13175Orientation.signs 31 0x32b9219792a672b5b2a5ba74b254b2934293a251425192703270217093b8a5b7b3a792a6a29674b542b5a1b4b9a4ba74a974b1745174a354b29370939743))).map Grid.toRows)
private def box13175_12_gram6_run96 : Option (Grid 12) := box13175_12_gram6_run96Rows.map Grid.ofRows
private theorem box13175_12_gram6_run96_eq : (box13175_12_gram6_run64.bind (run row13175Orientation.signs 31 0x32b9219792a672b5b2a5ba74b254b2934293a251425192703270217093b8a5b7b3a792a6a29674b542b5a1b4b9a4ba74a974b1745174a354b29370939743)) = box13175_12_gram6_run96 := by decide +kernel

private theorem box13175_12_gram6_run : box13175_12_gram5_left.bind (run row13175Orientation.signs 127 0x32b9219792a672b5b2a5ba74b254b2934293a251425192703270217093b8a5b7b3a792a6a29674b542b5a1b4b9a4ba74a974b1745174a354b2937093974391439052a2519270217093b8a5b754b792a674b5b875a1b4b9a495a4ba74a9745374b1745174b1548753974392439043704350439052a251217093b8a5b754b792a674b5b875a1b4b9a495a4ba74a9745374b1745174b15487539743924370435043a25142513270217093b8a5b754b774b5b875a1b4b9a4ba745374b17451748753704354b774b554b774b554b774b55374a9b3b94393b854b7b3a774b5a3b4ba7454b7b3a774b554b774b5a3b451b497a4a3747054a9b354b7b3a7a3b4ba74) = box13175_12_gram6_run96 :=
  run_from_eq row13175Orientation.signs 32 95 0x32b9219792a672b5b2a5ba74b254b2934293a251425192703270217093b8a5b7b3a792a6a29674b542b5a1b4b9a4ba74a974b1745174a354b2937093974391439052a2519270217093b8a5b754b792a674b5b875a1b4b9a495a4ba74a9745374b1745174b1548753974392439043704350439052a251217093b8a5b754b792a674b5b875a1b4b9a495a4ba74a9745374b1745174b15487539743924370435043a25142513270217093b8a5b754b774b5b875a1b4b9a4ba745374b17451748753704354b774b554b774b554b774b55374a9b3b94393b854b7b3a774b5a3b4ba7454b7b3a774b554b774b5a3b451b497a4a3747054a9b354b7b3a7a3b4ba74 box13175_12_gram6_run0_eq (run_from_eq row13175Orientation.signs 32 63 0x32b9219792a672b5b2a5ba74b254b2934293a251425192703270217093b8a5b7b3a792a6a29674b542b5a1b4b9a4ba74a974b1745174a354b2937093974391439052a2519270217093b8a5b754b792a674b5b875a1b4b9a495a4ba74a9745374b1745174b1548753974392439043704350439052a251217093b8a5b754b792a674b5b875a1b4b9a495a4ba74a9745374b1745174b15487539743924370435043a25142513270217093b8a5b754b774b5b875a1b4b9a4ba745374b1745174 box13175_12_gram6_run32_eq (run_from_eq row13175Orientation.signs 32 31 0x32b9219792a672b5b2a5ba74b254b2934293a251425192703270217093b8a5b7b3a792a6a29674b542b5a1b4b9a4ba74a974b1745174a354b2937093974391439052a2519270217093b8a5b754b792a674b5b875a1b4b9a495a4ba74a9745374b1745174b1548753974392439043704350439052a251217093b8a5b754b7 box13175_12_gram6_run64_eq (box13175_12_gram6_run96_eq)))

private def box13175_12_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_12_gram6_run96 0 0 3 4 (43598631072816) false).map Grid.toRows)
private def box13175_12_gram6_left : Option (Grid 12) := box13175_12_gram6_leftRows.map Grid.ofRows
private theorem box13175_12_gram6_left_eq : splitChild? row13175Orientation.signs box13175_12_gram6_run96 0 0 3 4 (43598631072816) false = box13175_12_gram6_left := by decide +kernel

private def box13175_12_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_12_gram6_run96 0 0 3 4 (43598631072816) true).map Grid.toRows)
private def box13175_12_gram6_right : Option (Grid 12) := box13175_12_gram6_rightRows.map Grid.ofRows
private theorem box13175_12_gram6_right_eq : splitChild? row13175Orientation.signs box13175_12_gram6_run96 0 0 3 4 (43598631072816) true = box13175_12_gram6_right := by decide +kernel

private def box13175_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_12_gram6_left.bind (run row13175Orientation.signs 1 0x3120))).map Grid.toRows)
private def box13175_12_gram7_run0 : Option (Grid 12) := box13175_12_gram7_run0Rows.map Grid.ofRows
private theorem box13175_12_gram7_run0_eq : (box13175_12_gram6_left.bind (run row13175Orientation.signs 1 0x3120)) = box13175_12_gram7_run0 := by decide +kernel

private theorem box13175_12_gram7_run : box13175_12_gram6_left.bind (run row13175Orientation.signs 1 0x3120) = box13175_12_gram7_run0 :=
  box13175_12_gram7_run0_eq

def box13175_12_gram7 : Tree 12 := .close 1 0x3120
private theorem box13175_12_gram7_checked : box13175_12_gram7.checkToFrom row13175Orientation.signs (fun _ => false) box13175_12_gram6_left = true :=
  Tree.checkToFrom_close_eq box13175_12_gram7_run (by decide +kernel)

private def box13175_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_12_gram6_right.bind (run row13175Orientation.signs 1 0x3120))).map Grid.toRows)
private def box13175_12_gram8_run0 : Option (Grid 12) := box13175_12_gram8_run0Rows.map Grid.ofRows
private theorem box13175_12_gram8_run0_eq : (box13175_12_gram6_right.bind (run row13175Orientation.signs 1 0x3120)) = box13175_12_gram8_run0 := by decide +kernel

private theorem box13175_12_gram8_run : box13175_12_gram6_right.bind (run row13175Orientation.signs 1 0x3120) = box13175_12_gram8_run0 :=
  box13175_12_gram8_run0_eq

def box13175_12_gram8 : Tree 12 := .close 1 0x3120
private theorem box13175_12_gram8_checked : box13175_12_gram8.checkToFrom row13175Orientation.signs (fun _ => false) box13175_12_gram6_right = true :=
  Tree.checkToFrom_close_eq box13175_12_gram8_run (by decide +kernel)

def box13175_12_gram6 : Tree 12 := .split 127 0x32b9219792a672b5b2a5ba74b254b2934293a251425192703270217093b8a5b7b3a792a6a29674b542b5a1b4b9a4ba74a974b1745174a354b2937093974391439052a2519270217093b8a5b754b792a674b5b875a1b4b9a495a4ba74a9745374b1745174b1548753974392439043704350439052a251217093b8a5b754b792a674b5b875a1b4b9a495a4ba74a9745374b1745174b15487539743924370435043a25142513270217093b8a5b754b774b5b875a1b4b9a4ba745374b17451748753704354b774b554b774b554b774b55374a9b3b94393b854b7b3a774b5a3b4ba7454b7b3a774b554b774b5a3b451b497a4a3747054a9b354b7b3a7a3b4ba74 3 4 (43598631072816) box13175_12_gram7 box13175_12_gram8
private theorem box13175_12_gram6_checked : box13175_12_gram6.checkToFrom row13175Orientation.signs (fun _ => false) box13175_12_gram5_left = true :=
  Tree.checkToFrom_split_eq box13175_12_gram6_run box13175_12_gram6_left_eq box13175_12_gram6_right_eq box13175_12_gram7_checked box13175_12_gram8_checked

private def box13175_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_12_gram5_right.bind (run row13175Orientation.signs 16 0x93b853b8b3a79785b875a3548753954353b85174a5b754b751b4ba7453747054))).map Grid.toRows)
private def box13175_12_gram9_run0 : Option (Grid 12) := box13175_12_gram9_run0Rows.map Grid.ofRows
private theorem box13175_12_gram9_run0_eq : (box13175_12_gram5_right.bind (run row13175Orientation.signs 16 0x93b853b8b3a79785b875a3548753954353b85174a5b754b751b4ba7453747054)) = box13175_12_gram9_run0 := by decide +kernel

private theorem box13175_12_gram9_run : box13175_12_gram5_right.bind (run row13175Orientation.signs 16 0x93b853b8b3a79785b875a3548753954353b85174a5b754b751b4ba7453747054) = box13175_12_gram9_run0 :=
  box13175_12_gram9_run0_eq

private def box13175_12_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_12_gram9_run0 0 0 3 4 (43598631072816) false).map Grid.toRows)
private def box13175_12_gram9_left : Option (Grid 12) := box13175_12_gram9_leftRows.map Grid.ofRows
private theorem box13175_12_gram9_left_eq : splitChild? row13175Orientation.signs box13175_12_gram9_run0 0 0 3 4 (43598631072816) false = box13175_12_gram9_left := by decide +kernel

private def box13175_12_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_12_gram9_run0 0 0 3 4 (43598631072816) true).map Grid.toRows)
private def box13175_12_gram9_right : Option (Grid 12) := box13175_12_gram9_rightRows.map Grid.ofRows
private theorem box13175_12_gram9_right_eq : splitChild? row13175Orientation.signs box13175_12_gram9_run0 0 0 3 4 (43598631072816) true = box13175_12_gram9_right := by decide +kernel

private def box13175_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_12_gram9_left.bind (run row13175Orientation.signs 32 0x9430932092a6a98532544293a8738753954390439052a25142519270321093b853b892a6a9859785b875a875a354a154a8738753b94397439543514390435043a251217093b85374a354a154b943514370434031))).map Grid.toRows)
private def box13175_12_gram10_run0 : Option (Grid 12) := box13175_12_gram10_run0Rows.map Grid.ofRows
private theorem box13175_12_gram10_run0_eq : (box13175_12_gram9_left.bind (run row13175Orientation.signs 32 0x9430932092a6a98532544293a8738753954390439052a25142519270321093b853b892a6a9859785b875a875a354a154a8738753b94397439543514390435043a251217093b85374a354a154b943514370434031)) = box13175_12_gram10_run0 := by decide +kernel

private def box13175_12_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_12_gram10_run0.bind (run row13175Orientation.signs 10 0x9430932092a6a98532544293a873875395439043))).map Grid.toRows)
private def box13175_12_gram10_run32 : Option (Grid 12) := box13175_12_gram10_run32Rows.map Grid.ofRows
private theorem box13175_12_gram10_run32_eq : (box13175_12_gram10_run0.bind (run row13175Orientation.signs 10 0x9430932092a6a98532544293a873875395439043)) = box13175_12_gram10_run32 := by decide +kernel

private theorem box13175_12_gram10_run : box13175_12_gram9_left.bind (run row13175Orientation.signs 42 0x9430932092a6a98532544293a8738753954390439052a25142519270321093b853b892a6a9859785b875a875a354a154a8738753b94397439543514390435043a251217093b85374a354a154b943514370434031) = box13175_12_gram10_run32 :=
  run_from_eq row13175Orientation.signs 32 10 0x9430932092a6a98532544293a8738753954390439052a25142519270321093b853b892a6a9859785b875a875a354a154a8738753b94397439543514390435043a251217093b85374a354a154b943514370434031 box13175_12_gram10_run0_eq (box13175_12_gram10_run32_eq)

def box13175_12_gram10 : Tree 12 := .close 42 0x9430932092a6a98532544293a8738753954390439052a25142519270321093b853b892a6a9859785b875a875a354a154a8738753b94397439543514390435043a251217093b85374a354a154b943514370434031
private theorem box13175_12_gram10_checked : box13175_12_gram10.checkToFrom row13175Orientation.signs (fun _ => false) box13175_12_gram9_left = true :=
  Tree.checkToFrom_close_eq box13175_12_gram10_run (by decide +kernel)

private def box13175_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_12_gram9_right.bind (run row13175Orientation.signs 24 0x905292a69543904350439271a2512170a94093b8b3a75374a354a154a054b943914371435143904370435043a0414031))).map Grid.toRows)
private def box13175_12_gram11_run0 : Option (Grid 12) := box13175_12_gram11_run0Rows.map Grid.ofRows
private theorem box13175_12_gram11_run0_eq : (box13175_12_gram9_right.bind (run row13175Orientation.signs 24 0x905292a69543904350439271a2512170a94093b8b3a75374a354a154a054b943914371435143904370435043a0414031)) = box13175_12_gram11_run0 := by decide +kernel

private theorem box13175_12_gram11_run : box13175_12_gram9_right.bind (run row13175Orientation.signs 24 0x905292a69543904350439271a2512170a94093b8b3a75374a354a154a054b943914371435143904370435043a0414031) = box13175_12_gram11_run0 :=
  box13175_12_gram11_run0_eq

def box13175_12_gram11 : Tree 12 := .close 24 0x905292a69543904350439271a2512170a94093b8b3a75374a354a154a054b943914371435143904370435043a0414031
private theorem box13175_12_gram11_checked : box13175_12_gram11.checkToFrom row13175Orientation.signs (fun _ => false) box13175_12_gram9_right = true :=
  Tree.checkToFrom_close_eq box13175_12_gram11_run (by decide +kernel)

def box13175_12_gram9 : Tree 12 := .split 16 0x93b853b8b3a79785b875a3548753954353b85174a5b754b751b4ba7453747054 3 4 (43598631072816) box13175_12_gram10 box13175_12_gram11
private theorem box13175_12_gram9_checked : box13175_12_gram9.checkToFrom row13175Orientation.signs (fun _ => false) box13175_12_gram5_right = true :=
  Tree.checkToFrom_split_eq box13175_12_gram9_run box13175_12_gram9_left_eq box13175_12_gram9_right_eq box13175_12_gram10_checked box13175_12_gram11_checked

def box13175_12_gram5 : Tree 12 := .split 4 0xb183814384b34031 4 7 (-100924573817714) box13175_12_gram6 box13175_12_gram9
private theorem box13175_12_gram5_checked : box13175_12_gram5.checkToFrom row13175Orientation.signs (fun _ => false) box13175_12_gram4_left = true :=
  Tree.checkToFrom_split_eq box13175_12_gram5_run box13175_12_gram5_left_eq box13175_12_gram5_right_eq box13175_12_gram6_checked box13175_12_gram9_checked

private def box13175_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_12_gram4_right.bind (run row13175Orientation.signs 5 0x53405140421090434031))).map Grid.toRows)
private def box13175_12_gram12_run0 : Option (Grid 12) := box13175_12_gram12_run0Rows.map Grid.ofRows
private theorem box13175_12_gram12_run0_eq : (box13175_12_gram4_right.bind (run row13175Orientation.signs 5 0x53405140421090434031)) = box13175_12_gram12_run0 := by decide +kernel

private theorem box13175_12_gram12_run : box13175_12_gram4_right.bind (run row13175Orientation.signs 5 0x53405140421090434031) = box13175_12_gram12_run0 :=
  box13175_12_gram12_run0_eq

private def box13175_12_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_12_gram12_run0 0 0 4 7 (-100924573817714) false).map Grid.toRows)
private def box13175_12_gram12_left : Option (Grid 12) := box13175_12_gram12_leftRows.map Grid.ofRows
private theorem box13175_12_gram12_left_eq : splitChild? row13175Orientation.signs box13175_12_gram12_run0 0 0 4 7 (-100924573817714) false = box13175_12_gram12_left := by decide +kernel

private def box13175_12_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_12_gram12_run0 0 0 4 7 (-100924573817714) true).map Grid.toRows)
private def box13175_12_gram12_right : Option (Grid 12) := box13175_12_gram12_rightRows.map Grid.ofRows
private theorem box13175_12_gram12_right_eq : splitChild? row13175Orientation.signs box13175_12_gram12_run0 0 0 4 7 (-100924573817714) true = box13175_12_gram12_right := by decide +kernel

private def box13175_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_12_gram12_left.bind (run row13175Orientation.signs 29 0xa296a254429392434231213042103210a5b754b7219792a6a276ba74a97497439143213093b874b5b9a497a43240a9b754b797a4ba7442739743))).map Grid.toRows)
private def box13175_12_gram13_run0 : Option (Grid 12) := box13175_12_gram13_run0Rows.map Grid.ofRows
private theorem box13175_12_gram13_run0_eq : (box13175_12_gram12_left.bind (run row13175Orientation.signs 29 0xa296a254429392434231213042103210a5b754b7219792a6a276ba74a97497439143213093b874b5b9a497a43240a9b754b797a4ba7442739743)) = box13175_12_gram13_run0 := by decide +kernel

private theorem box13175_12_gram13_run : box13175_12_gram12_left.bind (run row13175Orientation.signs 29 0xa296a254429392434231213042103210a5b754b7219792a6a276ba74a97497439143213093b874b5b9a497a43240a9b754b797a4ba7442739743) = box13175_12_gram13_run0 :=
  box13175_12_gram13_run0_eq

def box13175_12_gram13 : Tree 12 := .close 29 0xa296a254429392434231213042103210a5b754b7219792a6a276ba74a97497439143213093b874b5b9a497a43240a9b754b797a4ba7442739743
private theorem box13175_12_gram13_checked : box13175_12_gram13.checkToFrom row13175Orientation.signs (fun _ => false) box13175_12_gram12_left = true :=
  Tree.checkToFrom_close_eq box13175_12_gram13_run (by decide +kernel)

private def box13175_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_12_gram12_right.bind (run row13175Orientation.signs 9 0x97a4a940a05450435374a5b754b7a0b4ba74))).map Grid.toRows)
private def box13175_12_gram14_run0 : Option (Grid 12) := box13175_12_gram14_run0Rows.map Grid.ofRows
private theorem box13175_12_gram14_run0_eq : (box13175_12_gram12_right.bind (run row13175Orientation.signs 9 0x97a4a940a05450435374a5b754b7a0b4ba74)) = box13175_12_gram14_run0 := by decide +kernel

private theorem box13175_12_gram14_run : box13175_12_gram12_right.bind (run row13175Orientation.signs 9 0x97a4a940a05450435374a5b754b7a0b4ba74) = box13175_12_gram14_run0 :=
  box13175_12_gram14_run0_eq

private def box13175_12_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_12_gram14_run0 0 0 3 4 (77619570249532) false).map Grid.toRows)
private def box13175_12_gram14_left : Option (Grid 12) := box13175_12_gram14_leftRows.map Grid.ofRows
private theorem box13175_12_gram14_left_eq : splitChild? row13175Orientation.signs box13175_12_gram14_run0 0 0 3 4 (77619570249532) false = box13175_12_gram14_left := by decide +kernel

private def box13175_12_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_12_gram14_run0 0 0 3 4 (77619570249532) true).map Grid.toRows)
private def box13175_12_gram14_right : Option (Grid 12) := box13175_12_gram14_rightRows.map Grid.ofRows
private theorem box13175_12_gram14_right_eq : splitChild? row13175Orientation.signs box13175_12_gram14_run0 0 0 3 4 (77619570249532) true = box13175_12_gram14_right := by decide +kernel

private def box13175_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_12_gram14_left.bind (run row13175Orientation.signs 32 0x1053514351a250a2a05253425042a251a52132402130321042a7a29621a5a154a054924351a25042a9403240213042a7a29690439271a9403240213093b8b3a7a354a154a05497439143514390435043427142703270421093b8b37453745174714370434031))).map Grid.toRows)
private def box13175_12_gram15_run0 : Option (Grid 12) := box13175_12_gram15_run0Rows.map Grid.ofRows
private theorem box13175_12_gram15_run0_eq : (box13175_12_gram14_left.bind (run row13175Orientation.signs 32 0x1053514351a250a2a05253425042a251a52132402130321042a7a29621a5a154a054924351a25042a9403240213042a7a29690439271a9403240213093b8b3a7a354a154a05497439143514390435043427142703270421093b8b37453745174714370434031)) = box13175_12_gram15_run0 := by decide +kernel

private def box13175_12_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_12_gram15_run0.bind (run row13175Orientation.signs 19 0x1053514351a250a2a05253425042a251a52132402130321042a7a29621a5a154a054924351a2))).map Grid.toRows)
private def box13175_12_gram15_run32 : Option (Grid 12) := box13175_12_gram15_run32Rows.map Grid.ofRows
private theorem box13175_12_gram15_run32_eq : (box13175_12_gram15_run0.bind (run row13175Orientation.signs 19 0x1053514351a250a2a05253425042a251a52132402130321042a7a29621a5a154a054924351a2)) = box13175_12_gram15_run32 := by decide +kernel

private theorem box13175_12_gram15_run : box13175_12_gram14_left.bind (run row13175Orientation.signs 51 0x1053514351a250a2a05253425042a251a52132402130321042a7a29621a5a154a054924351a25042a9403240213042a7a29690439271a9403240213093b8b3a7a354a154a05497439143514390435043427142703270421093b8b37453745174714370434031) = box13175_12_gram15_run32 :=
  run_from_eq row13175Orientation.signs 32 19 0x1053514351a250a2a05253425042a251a52132402130321042a7a29621a5a154a054924351a25042a9403240213042a7a29690439271a9403240213093b8b3a7a354a154a05497439143514390435043427142703270421093b8b37453745174714370434031 box13175_12_gram15_run0_eq (box13175_12_gram15_run32_eq)

def box13175_12_gram15 : Tree 12 := .close 51 0x1053514351a250a2a05253425042a251a52132402130321042a7a29621a5a154a054924351a25042a9403240213042a7a29690439271a9403240213093b8b3a7a354a154a05497439143514390435043427142703270421093b8b37453745174714370434031
private theorem box13175_12_gram15_checked : box13175_12_gram15.checkToFrom row13175Orientation.signs (fun _ => false) box13175_12_gram14_left = true :=
  Tree.checkToFrom_close_eq box13175_12_gram15_run (by decide +kernel)

private def box13175_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_12_gram14_right.bind (run row13175Orientation.signs 22 0xa296a2544293924342313240213042a792a6a296a97492434231a94032404210a0b442739743b04390434031))).map Grid.toRows)
private def box13175_12_gram16_run0 : Option (Grid 12) := box13175_12_gram16_run0Rows.map Grid.ofRows
private theorem box13175_12_gram16_run0_eq : (box13175_12_gram14_right.bind (run row13175Orientation.signs 22 0xa296a2544293924342313240213042a792a6a296a97492434231a94032404210a0b442739743b04390434031)) = box13175_12_gram16_run0 := by decide +kernel

private theorem box13175_12_gram16_run : box13175_12_gram14_right.bind (run row13175Orientation.signs 22 0xa296a2544293924342313240213042a792a6a296a97492434231a94032404210a0b442739743b04390434031) = box13175_12_gram16_run0 :=
  box13175_12_gram16_run0_eq

def box13175_12_gram16 : Tree 12 := .close 22 0xa296a2544293924342313240213042a792a6a296a97492434231a94032404210a0b442739743b04390434031
private theorem box13175_12_gram16_checked : box13175_12_gram16.checkToFrom row13175Orientation.signs (fun _ => false) box13175_12_gram14_right = true :=
  Tree.checkToFrom_close_eq box13175_12_gram16_run (by decide +kernel)

def box13175_12_gram14 : Tree 12 := .split 9 0x97a4a940a05450435374a5b754b7a0b4ba74 3 4 (77619570249532) box13175_12_gram15 box13175_12_gram16
private theorem box13175_12_gram14_checked : box13175_12_gram14.checkToFrom row13175Orientation.signs (fun _ => false) box13175_12_gram12_right = true :=
  Tree.checkToFrom_split_eq box13175_12_gram14_run box13175_12_gram14_left_eq box13175_12_gram14_right_eq box13175_12_gram15_checked box13175_12_gram16_checked

def box13175_12_gram12 : Tree 12 := .split 5 0x53405140421090434031 4 7 (-100924573817714) box13175_12_gram13 box13175_12_gram14
private theorem box13175_12_gram12_checked : box13175_12_gram12.checkToFrom row13175Orientation.signs (fun _ => false) box13175_12_gram4_right = true :=
  Tree.checkToFrom_split_eq box13175_12_gram12_run box13175_12_gram12_left_eq box13175_12_gram12_right_eq box13175_12_gram13_checked box13175_12_gram14_checked

def box13175_12_gram4 : Tree 12 := .split 2 0xb05454b7 3 4 (60609100661174) box13175_12_gram5 box13175_12_gram12
private theorem box13175_12_gram4_checked : box13175_12_gram4.checkToFrom row13175Orientation.signs (fun _ => false) box13175_12_gram3_left = true :=
  Tree.checkToFrom_split_eq box13175_12_gram4_run box13175_12_gram4_left_eq box13175_12_gram4_right_eq box13175_12_gram5_checked box13175_12_gram12_checked

private def box13175_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_12_gram3_right.bind (run row13175Orientation.signs 13 0xa1547054a5b7ba74517451a774a551b4a5b754a7b1a797b4ba74))).map Grid.toRows)
private def box13175_12_gram17_run0 : Option (Grid 12) := box13175_12_gram17_run0Rows.map Grid.ofRows
private theorem box13175_12_gram17_run0_eq : (box13175_12_gram3_right.bind (run row13175Orientation.signs 13 0xa1547054a5b7ba74517451a774a551b4a5b754a7b1a797b4ba74)) = box13175_12_gram17_run0 := by decide +kernel

private theorem box13175_12_gram17_run : box13175_12_gram3_right.bind (run row13175Orientation.signs 13 0xa1547054a5b7ba74517451a774a551b4a5b754a7b1a797b4ba74) = box13175_12_gram17_run0 :=
  box13175_12_gram17_run0_eq

private def box13175_12_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_12_gram17_run0 0 0 3 4 (60609100661174) false).map Grid.toRows)
private def box13175_12_gram17_left : Option (Grid 12) := box13175_12_gram17_leftRows.map Grid.ofRows
private theorem box13175_12_gram17_left_eq : splitChild? row13175Orientation.signs box13175_12_gram17_run0 0 0 3 4 (60609100661174) false = box13175_12_gram17_left := by decide +kernel

private def box13175_12_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_12_gram17_run0 0 0 3 4 (60609100661174) true).map Grid.toRows)
private def box13175_12_gram17_right : Option (Grid 12) := box13175_12_gram17_rightRows.map Grid.ofRows
private theorem box13175_12_gram17_right_eq : splitChild? row13175Orientation.signs box13175_12_gram17_run0 0 0 3 4 (60609100661174) true = box13175_12_gram17_right := by decide +kernel

private def box13175_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_12_gram17_left.bind (run row13175Orientation.signs 32 0x3210325421544293924342513270217093b892a642a6a276a985b875a875a8738753b943954370434071a251217093b86497b3855374a3549743704353414031))).map Grid.toRows)
private def box13175_12_gram18_run0 : Option (Grid 12) := box13175_12_gram18_run0Rows.map Grid.ofRows
private theorem box13175_12_gram18_run0_eq : (box13175_12_gram17_left.bind (run row13175Orientation.signs 32 0x3210325421544293924342513270217093b892a642a6a276a985b875a875a8738753b943954370434071a251217093b86497b3855374a3549743704353414031)) = box13175_12_gram18_run0 := by decide +kernel

private theorem box13175_12_gram18_run : box13175_12_gram17_left.bind (run row13175Orientation.signs 32 0x3210325421544293924342513270217093b892a642a6a276a985b875a875a8738753b943954370434071a251217093b86497b3855374a3549743704353414031) = box13175_12_gram18_run0 :=
  box13175_12_gram18_run0_eq

def box13175_12_gram18 : Tree 12 := .close 32 0x3210325421544293924342513270217093b892a642a6a276a985b875a875a8738753b943954370434071a251217093b86497b3855374a3549743704353414031
private theorem box13175_12_gram18_checked : box13175_12_gram18.checkToFrom row13175Orientation.signs (fun _ => false) box13175_12_gram17_left = true :=
  Tree.checkToFrom_close_eq box13175_12_gram18_run (by decide +kernel)

private def box13175_12_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_12_gram17_right.bind (run row13175Orientation.signs 13 0x93b853b8b3a78475a35487532130537432705340b041a0414031))).map Grid.toRows)
private def box13175_12_gram19_run0 : Option (Grid 12) := box13175_12_gram19_run0Rows.map Grid.ofRows
private theorem box13175_12_gram19_run0_eq : (box13175_12_gram17_right.bind (run row13175Orientation.signs 13 0x93b853b8b3a78475a35487532130537432705340b041a0414031)) = box13175_12_gram19_run0 := by decide +kernel

private theorem box13175_12_gram19_run : box13175_12_gram17_right.bind (run row13175Orientation.signs 13 0x93b853b8b3a78475a35487532130537432705340b041a0414031) = box13175_12_gram19_run0 :=
  box13175_12_gram19_run0_eq

private def box13175_12_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_12_gram19_run0 0 0 3 4 (77619570249532) false).map Grid.toRows)
private def box13175_12_gram19_left : Option (Grid 12) := box13175_12_gram19_leftRows.map Grid.ofRows
private theorem box13175_12_gram19_left_eq : splitChild? row13175Orientation.signs box13175_12_gram19_run0 0 0 3 4 (77619570249532) false = box13175_12_gram19_left := by decide +kernel

private def box13175_12_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_12_gram19_run0 0 0 3 4 (77619570249532) true).map Grid.toRows)
private def box13175_12_gram19_right : Option (Grid 12) := box13175_12_gram19_rightRows.map Grid.ofRows
private theorem box13175_12_gram19_right_eq : splitChild? row13175Orientation.signs box13175_12_gram19_run0 0 0 3 4 (77619570249532) true = box13175_12_gram19_right := by decide +kernel

private def box13175_12_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_12_gram19_left.bind (run row13175Orientation.signs 28 0x97207210219792a697859543914390439271a2512170a94093b853b8b3a7b87553745174a354a05497438743914371439043704350434031))).map Grid.toRows)
private def box13175_12_gram20_run0 : Option (Grid 12) := box13175_12_gram20_run0Rows.map Grid.ofRows
private theorem box13175_12_gram20_run0_eq : (box13175_12_gram19_left.bind (run row13175Orientation.signs 28 0x97207210219792a697859543914390439271a2512170a94093b853b8b3a7b87553745174a354a05497438743914371439043704350434031)) = box13175_12_gram20_run0 := by decide +kernel

private theorem box13175_12_gram20_run : box13175_12_gram19_left.bind (run row13175Orientation.signs 28 0x97207210219792a697859543914390439271a2512170a94093b853b8b3a7b87553745174a354a05497438743914371439043704350434031) = box13175_12_gram20_run0 :=
  box13175_12_gram20_run0_eq

def box13175_12_gram20 : Tree 12 := .close 28 0x97207210219792a697859543914390439271a2512170a94093b853b8b3a7b87553745174a354a05497438743914371439043704350434031
private theorem box13175_12_gram20_checked : box13175_12_gram20.checkToFrom row13175Orientation.signs (fun _ => false) box13175_12_gram19_left = true :=
  Tree.checkToFrom_close_eq box13175_12_gram20_run (by decide +kernel)

private def box13175_12_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_12_gram19_right.bind (run row13175Orientation.signs 18 0x312021a5a154514351a22130a29692713270a940a0b4974391437143b043904370434031))).map Grid.toRows)
private def box13175_12_gram21_run0 : Option (Grid 12) := box13175_12_gram21_run0Rows.map Grid.ofRows
private theorem box13175_12_gram21_run0_eq : (box13175_12_gram19_right.bind (run row13175Orientation.signs 18 0x312021a5a154514351a22130a29692713270a940a0b4974391437143b043904370434031)) = box13175_12_gram21_run0 := by decide +kernel

private theorem box13175_12_gram21_run : box13175_12_gram19_right.bind (run row13175Orientation.signs 18 0x312021a5a154514351a22130a29692713270a940a0b4974391437143b043904370434031) = box13175_12_gram21_run0 :=
  box13175_12_gram21_run0_eq

def box13175_12_gram21 : Tree 12 := .close 18 0x312021a5a154514351a22130a29692713270a940a0b4974391437143b043904370434031
private theorem box13175_12_gram21_checked : box13175_12_gram21.checkToFrom row13175Orientation.signs (fun _ => false) box13175_12_gram19_right = true :=
  Tree.checkToFrom_close_eq box13175_12_gram21_run (by decide +kernel)

def box13175_12_gram19 : Tree 12 := .split 13 0x93b853b8b3a78475a35487532130537432705340b041a0414031 3 4 (77619570249532) box13175_12_gram20 box13175_12_gram21
private theorem box13175_12_gram19_checked : box13175_12_gram19.checkToFrom row13175Orientation.signs (fun _ => false) box13175_12_gram17_right = true :=
  Tree.checkToFrom_split_eq box13175_12_gram19_run box13175_12_gram19_left_eq box13175_12_gram19_right_eq box13175_12_gram20_checked box13175_12_gram21_checked

def box13175_12_gram17 : Tree 12 := .split 13 0xa1547054a5b7ba74517451a774a551b4a5b754a7b1a797b4ba74 3 4 (60609100661174) box13175_12_gram18 box13175_12_gram19
private theorem box13175_12_gram17_checked : box13175_12_gram17.checkToFrom row13175Orientation.signs (fun _ => false) box13175_12_gram3_right = true :=
  Tree.checkToFrom_split_eq box13175_12_gram17_run box13175_12_gram17_left_eq box13175_12_gram17_right_eq box13175_12_gram18_checked box13175_12_gram19_checked

def box13175_12_gram3 : Tree 12 := .split 1 0x4031 4 7 (-82356077347244) box13175_12_gram4 box13175_12_gram17
private theorem box13175_12_gram3_checked : box13175_12_gram3.checkToFrom row13175Orientation.signs (fun _ => false) box13175_12_gram2_left = true :=
  Tree.checkToFrom_split_eq box13175_12_gram3_run box13175_12_gram3_left_eq box13175_12_gram3_right_eq box13175_12_gram4_checked box13175_12_gram17_checked

private def box13175_12_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_12_gram2_right.bind (run row13175Orientation.signs 30 0x42b542a554a2423142b0213054a7b2a7a296b04392314031a940324021304310a0b4b0949143b0439043423140313240431042104031431042b34031))).map Grid.toRows)
private def box13175_12_gram22_run0 : Option (Grid 12) := box13175_12_gram22_run0Rows.map Grid.ofRows
private theorem box13175_12_gram22_run0_eq : (box13175_12_gram2_right.bind (run row13175Orientation.signs 30 0x42b542a554a2423142b0213054a7b2a7a296b04392314031a940324021304310a0b4b0949143b0439043423140313240431042104031431042b34031)) = box13175_12_gram22_run0 := by decide +kernel

private theorem box13175_12_gram22_run : box13175_12_gram2_right.bind (run row13175Orientation.signs 30 0x42b542a554a2423142b0213054a7b2a7a296b04392314031a940324021304310a0b4b0949143b0439043423140313240431042104031431042b34031) = box13175_12_gram22_run0 :=
  box13175_12_gram22_run0_eq

def box13175_12_gram22 : Tree 12 := .close 30 0x42b542a554a2423142b0213054a7b2a7a296b04392314031a940324021304310a0b4b0949143b0439043423140313240431042104031431042b34031
private theorem box13175_12_gram22_checked : box13175_12_gram22.checkToFrom row13175Orientation.signs (fun _ => false) box13175_12_gram2_right = true :=
  Tree.checkToFrom_close_eq box13175_12_gram22_run (by decide +kernel)

def box13175_12_gram2 : Tree 12 := .split 1 0xba74 3 4 (94630039837890) box13175_12_gram3 box13175_12_gram22
private theorem box13175_12_gram2_checked : box13175_12_gram2.checkToFrom row13175Orientation.signs (fun _ => false) box13175_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box13175_12_gram2_run box13175_12_gram2_left_eq box13175_12_gram2_right_eq box13175_12_gram3_checked box13175_12_gram22_checked

def box13175_12_gram0 : Tree 12 := .split 5 0x21309083327043b993b8 4 7 (-119493070288183) box13175_12_gram1 box13175_12_gram2
private theorem box13175_12_gram0_checked : box13175_12_gram0.checkToFrom row13175Orientation.signs (fun _ => false) box13175_12_start = true :=
  Tree.checkToFrom_split_eq box13175_12_gram0_run box13175_12_gram0_left_eq box13175_12_gram0_right_eq box13175_12_gram1_checked box13175_12_gram2_checked

def box13175_12 : CoherenceTree 12 := .box box13175_12_gram0

theorem box13175_12_checked : box13175_12.withAngles row13175Pattern row13175Orientation.signs row13175Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row13175Pattern) (s := row13175Orientation.signs) (cuts := row13175Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box13175_12_gram0)
    box13175_12_start_eq box13175_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
