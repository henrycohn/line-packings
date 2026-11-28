module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27810Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27810Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27810 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27810_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27810Pattern row27810Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box27810_9_start : Option (Grid 12) := box27810_9_startRows.map Grid.ofRows
private theorem box27810_9_start_eq : (some (angleStart row27810Pattern row27810Cuts (208959985835573, 209329421742506))) = box27810_9_start := by decide +kernel

private def box27810_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27810_9_start.bind (run row27810Orientation.signs 4 0x70317395715473a1))).map Grid.toRows)
private def box27810_9_gram0_run0 : Option (Grid 12) := box27810_9_gram0_run0Rows.map Grid.ofRows
private theorem box27810_9_gram0_run0_eq : (box27810_9_start.bind (run row27810Orientation.signs 4 0x70317395715473a1)) = box27810_9_gram0_run0 := by decide +kernel

private theorem box27810_9_gram0_run : box27810_9_start.bind (run row27810Orientation.signs 4 0x70317395715473a1) = box27810_9_gram0_run0 :=
  box27810_9_gram0_run0_eq

private def box27810_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27810Orientation.signs box27810_9_gram0_run0 0 0 0 7 (134716691006118) false).map Grid.toRows)
private def box27810_9_gram0_left : Option (Grid 12) := box27810_9_gram0_leftRows.map Grid.ofRows
private theorem box27810_9_gram0_left_eq : splitChild? row27810Orientation.signs box27810_9_gram0_run0 0 0 0 7 (134716691006118) false = box27810_9_gram0_left := by decide +kernel

private def box27810_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27810Orientation.signs box27810_9_gram0_run0 0 0 0 7 (134716691006118) true).map Grid.toRows)
private def box27810_9_gram0_right : Option (Grid 12) := box27810_9_gram0_rightRows.map Grid.ofRows
private theorem box27810_9_gram0_right_eq : splitChild? row27810Orientation.signs box27810_9_gram0_run0 0 0 0 7 (134716691006118) true = box27810_9_gram0_right := by decide +kernel

private def box27810_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27810_9_gram0_left.bind (run row27810Orientation.signs 4 0x7320731070317310))).map Grid.toRows)
private def box27810_9_gram1_run0 : Option (Grid 12) := box27810_9_gram1_run0Rows.map Grid.ofRows
private theorem box27810_9_gram1_run0_eq : (box27810_9_gram0_left.bind (run row27810Orientation.signs 4 0x7320731070317310)) = box27810_9_gram1_run0 := by decide +kernel

private theorem box27810_9_gram1_run : box27810_9_gram0_left.bind (run row27810Orientation.signs 4 0x7320731070317310) = box27810_9_gram1_run0 :=
  box27810_9_gram1_run0_eq

def box27810_9_gram1 : Tree 12 := .close 4 0x7320731070317310
private theorem box27810_9_gram1_checked : box27810_9_gram1.checkToFrom row27810Orientation.signs (fun _ => false) box27810_9_gram0_left = true :=
  Tree.checkToFrom_close_eq box27810_9_gram1_run (by decide +kernel)

private def box27810_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27810_9_gram0_right.bind (run row27810Orientation.signs 1 0x7320))).map Grid.toRows)
private def box27810_9_gram2_run0 : Option (Grid 12) := box27810_9_gram2_run0Rows.map Grid.ofRows
private theorem box27810_9_gram2_run0_eq : (box27810_9_gram0_right.bind (run row27810Orientation.signs 1 0x7320)) = box27810_9_gram2_run0 := by decide +kernel

private theorem box27810_9_gram2_run : box27810_9_gram0_right.bind (run row27810Orientation.signs 1 0x7320) = box27810_9_gram2_run0 :=
  box27810_9_gram2_run0_eq

private def box27810_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27810Orientation.signs box27810_9_gram2_run0 0 0 0 7 (156143910140527) false).map Grid.toRows)
private def box27810_9_gram2_left : Option (Grid 12) := box27810_9_gram2_leftRows.map Grid.ofRows
private theorem box27810_9_gram2_left_eq : splitChild? row27810Orientation.signs box27810_9_gram2_run0 0 0 0 7 (156143910140527) false = box27810_9_gram2_left := by decide +kernel

private def box27810_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27810Orientation.signs box27810_9_gram2_run0 0 0 0 7 (156143910140527) true).map Grid.toRows)
private def box27810_9_gram2_right : Option (Grid 12) := box27810_9_gram2_rightRows.map Grid.ofRows
private theorem box27810_9_gram2_right_eq : splitChild? row27810Orientation.signs box27810_9_gram2_run0 0 0 0 7 (156143910140527) true = box27810_9_gram2_right := by decide +kernel

private theorem box27810_9_gram3_run : box27810_9_gram2_left.bind (run row27810Orientation.signs 0 0x0) = box27810_9_gram2_left :=
  run_from_zero row27810Orientation.signs 0 box27810_9_gram2_left

private def box27810_9_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27810Orientation.signs box27810_9_gram2_left 0 0 0 7 (145430300573322) false).map Grid.toRows)
private def box27810_9_gram3_left : Option (Grid 12) := box27810_9_gram3_leftRows.map Grid.ofRows
private theorem box27810_9_gram3_left_eq : splitChild? row27810Orientation.signs box27810_9_gram2_left 0 0 0 7 (145430300573322) false = box27810_9_gram3_left := by decide +kernel

private def box27810_9_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27810Orientation.signs box27810_9_gram2_left 0 0 0 7 (145430300573322) true).map Grid.toRows)
private def box27810_9_gram3_right : Option (Grid 12) := box27810_9_gram3_rightRows.map Grid.ofRows
private theorem box27810_9_gram3_right_eq : splitChild? row27810Orientation.signs box27810_9_gram2_left 0 0 0 7 (145430300573322) true = box27810_9_gram3_right := by decide +kernel

private def box27810_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27810_9_gram3_left.bind (run row27810Orientation.signs 1 0x7310))).map Grid.toRows)
private def box27810_9_gram4_run0 : Option (Grid 12) := box27810_9_gram4_run0Rows.map Grid.ofRows
private theorem box27810_9_gram4_run0_eq : (box27810_9_gram3_left.bind (run row27810Orientation.signs 1 0x7310)) = box27810_9_gram4_run0 := by decide +kernel

private theorem box27810_9_gram4_run : box27810_9_gram3_left.bind (run row27810Orientation.signs 1 0x7310) = box27810_9_gram4_run0 :=
  box27810_9_gram4_run0_eq

def box27810_9_gram4 : Tree 12 := .close 1 0x7310
private theorem box27810_9_gram4_checked : box27810_9_gram4.checkToFrom row27810Orientation.signs (fun _ => false) box27810_9_gram3_left = true :=
  Tree.checkToFrom_close_eq box27810_9_gram4_run (by decide +kernel)

private def box27810_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27810_9_gram3_right.bind (run row27810Orientation.signs 1 0x7320))).map Grid.toRows)
private def box27810_9_gram5_run0 : Option (Grid 12) := box27810_9_gram5_run0Rows.map Grid.ofRows
private theorem box27810_9_gram5_run0_eq : (box27810_9_gram3_right.bind (run row27810Orientation.signs 1 0x7320)) = box27810_9_gram5_run0 := by decide +kernel

private theorem box27810_9_gram5_run : box27810_9_gram3_right.bind (run row27810Orientation.signs 1 0x7320) = box27810_9_gram5_run0 :=
  box27810_9_gram5_run0_eq

private def box27810_9_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27810Orientation.signs box27810_9_gram5_run0 0 0 0 7 (150787105356924) false).map Grid.toRows)
private def box27810_9_gram5_left : Option (Grid 12) := box27810_9_gram5_leftRows.map Grid.ofRows
private theorem box27810_9_gram5_left_eq : splitChild? row27810Orientation.signs box27810_9_gram5_run0 0 0 0 7 (150787105356924) false = box27810_9_gram5_left := by decide +kernel

private def box27810_9_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27810Orientation.signs box27810_9_gram5_run0 0 0 0 7 (150787105356924) true).map Grid.toRows)
private def box27810_9_gram5_right : Option (Grid 12) := box27810_9_gram5_rightRows.map Grid.ofRows
private theorem box27810_9_gram5_right_eq : splitChild? row27810Orientation.signs box27810_9_gram5_run0 0 0 0 7 (150787105356924) true = box27810_9_gram5_right := by decide +kernel

private def box27810_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27810_9_gram5_left.bind (run row27810Orientation.signs 1 0x7310))).map Grid.toRows)
private def box27810_9_gram6_run0 : Option (Grid 12) := box27810_9_gram6_run0Rows.map Grid.ofRows
private theorem box27810_9_gram6_run0_eq : (box27810_9_gram5_left.bind (run row27810Orientation.signs 1 0x7310)) = box27810_9_gram6_run0 := by decide +kernel

private theorem box27810_9_gram6_run : box27810_9_gram5_left.bind (run row27810Orientation.signs 1 0x7310) = box27810_9_gram6_run0 :=
  box27810_9_gram6_run0_eq

def box27810_9_gram6 : Tree 12 := .close 1 0x7310
private theorem box27810_9_gram6_checked : box27810_9_gram6.checkToFrom row27810Orientation.signs (fun _ => false) box27810_9_gram5_left = true :=
  Tree.checkToFrom_close_eq box27810_9_gram6_run (by decide +kernel)

private def box27810_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27810_9_gram5_right.bind (run row27810Orientation.signs 1 0x7320))).map Grid.toRows)
private def box27810_9_gram7_run0 : Option (Grid 12) := box27810_9_gram7_run0Rows.map Grid.ofRows
private theorem box27810_9_gram7_run0_eq : (box27810_9_gram5_right.bind (run row27810Orientation.signs 1 0x7320)) = box27810_9_gram7_run0 := by decide +kernel

private theorem box27810_9_gram7_run : box27810_9_gram5_right.bind (run row27810Orientation.signs 1 0x7320) = box27810_9_gram7_run0 :=
  box27810_9_gram7_run0_eq

private def box27810_9_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27810Orientation.signs box27810_9_gram7_run0 0 0 0 7 (153465507748725) false).map Grid.toRows)
private def box27810_9_gram7_left : Option (Grid 12) := box27810_9_gram7_leftRows.map Grid.ofRows
private theorem box27810_9_gram7_left_eq : splitChild? row27810Orientation.signs box27810_9_gram7_run0 0 0 0 7 (153465507748725) false = box27810_9_gram7_left := by decide +kernel

private def box27810_9_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27810Orientation.signs box27810_9_gram7_run0 0 0 0 7 (153465507748725) true).map Grid.toRows)
private def box27810_9_gram7_right : Option (Grid 12) := box27810_9_gram7_rightRows.map Grid.ofRows
private theorem box27810_9_gram7_right_eq : splitChild? row27810Orientation.signs box27810_9_gram7_run0 0 0 0 7 (153465507748725) true = box27810_9_gram7_right := by decide +kernel

private def box27810_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27810_9_gram7_left.bind (run row27810Orientation.signs 1 0x7310))).map Grid.toRows)
private def box27810_9_gram8_run0 : Option (Grid 12) := box27810_9_gram8_run0Rows.map Grid.ofRows
private theorem box27810_9_gram8_run0_eq : (box27810_9_gram7_left.bind (run row27810Orientation.signs 1 0x7310)) = box27810_9_gram8_run0 := by decide +kernel

private theorem box27810_9_gram8_run : box27810_9_gram7_left.bind (run row27810Orientation.signs 1 0x7310) = box27810_9_gram8_run0 :=
  box27810_9_gram8_run0_eq

def box27810_9_gram8 : Tree 12 := .close 1 0x7310
private theorem box27810_9_gram8_checked : box27810_9_gram8.checkToFrom row27810Orientation.signs (fun _ => false) box27810_9_gram7_left = true :=
  Tree.checkToFrom_close_eq box27810_9_gram8_run (by decide +kernel)

private def box27810_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27810_9_gram7_right.bind (run row27810Orientation.signs 1 0x7320))).map Grid.toRows)
private def box27810_9_gram9_run0 : Option (Grid 12) := box27810_9_gram9_run0Rows.map Grid.ofRows
private theorem box27810_9_gram9_run0_eq : (box27810_9_gram7_right.bind (run row27810Orientation.signs 1 0x7320)) = box27810_9_gram9_run0 := by decide +kernel

private theorem box27810_9_gram9_run : box27810_9_gram7_right.bind (run row27810Orientation.signs 1 0x7320) = box27810_9_gram9_run0 :=
  box27810_9_gram9_run0_eq

private def box27810_9_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27810Orientation.signs box27810_9_gram9_run0 0 0 3 7 (51472623068990) false).map Grid.toRows)
private def box27810_9_gram9_left : Option (Grid 12) := box27810_9_gram9_leftRows.map Grid.ofRows
private theorem box27810_9_gram9_left_eq : splitChild? row27810Orientation.signs box27810_9_gram9_run0 0 0 3 7 (51472623068990) false = box27810_9_gram9_left := by decide +kernel

private def box27810_9_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27810Orientation.signs box27810_9_gram9_run0 0 0 3 7 (51472623068990) true).map Grid.toRows)
private def box27810_9_gram9_right : Option (Grid 12) := box27810_9_gram9_rightRows.map Grid.ofRows
private theorem box27810_9_gram9_right_eq : splitChild? row27810Orientation.signs box27810_9_gram9_run0 0 0 3 7 (51472623068990) true = box27810_9_gram9_right := by decide +kernel

private def box27810_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27810_9_gram9_left.bind (run row27810Orientation.signs 1 0x3170))).map Grid.toRows)
private def box27810_9_gram10_run0 : Option (Grid 12) := box27810_9_gram10_run0Rows.map Grid.ofRows
private theorem box27810_9_gram10_run0_eq : (box27810_9_gram9_left.bind (run row27810Orientation.signs 1 0x3170)) = box27810_9_gram10_run0 := by decide +kernel

private theorem box27810_9_gram10_run : box27810_9_gram9_left.bind (run row27810Orientation.signs 1 0x3170) = box27810_9_gram10_run0 :=
  box27810_9_gram10_run0_eq

def box27810_9_gram10 : Tree 12 := .close 1 0x3170
private theorem box27810_9_gram10_checked : box27810_9_gram10.checkToFrom row27810Orientation.signs (fun _ => false) box27810_9_gram9_left = true :=
  Tree.checkToFrom_close_eq box27810_9_gram10_run (by decide +kernel)

private def box27810_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27810_9_gram9_right.bind (run row27810Orientation.signs 3 0x975353717310))).map Grid.toRows)
private def box27810_9_gram11_run0 : Option (Grid 12) := box27810_9_gram11_run0Rows.map Grid.ofRows
private theorem box27810_9_gram11_run0_eq : (box27810_9_gram9_right.bind (run row27810Orientation.signs 3 0x975353717310)) = box27810_9_gram11_run0 := by decide +kernel

private theorem box27810_9_gram11_run : box27810_9_gram9_right.bind (run row27810Orientation.signs 3 0x975353717310) = box27810_9_gram11_run0 :=
  box27810_9_gram11_run0_eq

def box27810_9_gram11 : Tree 12 := .close 3 0x975353717310
private theorem box27810_9_gram11_checked : box27810_9_gram11.checkToFrom row27810Orientation.signs (fun _ => false) box27810_9_gram9_right = true :=
  Tree.checkToFrom_close_eq box27810_9_gram11_run (by decide +kernel)

def box27810_9_gram9 : Tree 12 := .split 1 0x7320 3 7 (51472623068990) box27810_9_gram10 box27810_9_gram11
private theorem box27810_9_gram9_checked : box27810_9_gram9.checkToFrom row27810Orientation.signs (fun _ => false) box27810_9_gram7_right = true :=
  Tree.checkToFrom_split_eq box27810_9_gram9_run box27810_9_gram9_left_eq box27810_9_gram9_right_eq box27810_9_gram10_checked box27810_9_gram11_checked

def box27810_9_gram7 : Tree 12 := .split 1 0x7320 0 7 (153465507748725) box27810_9_gram8 box27810_9_gram9
private theorem box27810_9_gram7_checked : box27810_9_gram7.checkToFrom row27810Orientation.signs (fun _ => false) box27810_9_gram5_right = true :=
  Tree.checkToFrom_split_eq box27810_9_gram7_run box27810_9_gram7_left_eq box27810_9_gram7_right_eq box27810_9_gram8_checked box27810_9_gram9_checked

def box27810_9_gram5 : Tree 12 := .split 1 0x7320 0 7 (150787105356924) box27810_9_gram6 box27810_9_gram7
private theorem box27810_9_gram5_checked : box27810_9_gram5.checkToFrom row27810Orientation.signs (fun _ => false) box27810_9_gram3_right = true :=
  Tree.checkToFrom_split_eq box27810_9_gram5_run box27810_9_gram5_left_eq box27810_9_gram5_right_eq box27810_9_gram6_checked box27810_9_gram7_checked

def box27810_9_gram3 : Tree 12 := .split 0 0x0 0 7 (145430300573322) box27810_9_gram4 box27810_9_gram5
private theorem box27810_9_gram3_checked : box27810_9_gram3.checkToFrom row27810Orientation.signs (fun _ => false) box27810_9_gram2_left = true :=
  Tree.checkToFrom_split_eq box27810_9_gram3_run box27810_9_gram3_left_eq box27810_9_gram3_right_eq box27810_9_gram4_checked box27810_9_gram5_checked

private def box27810_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27810_9_gram2_right.bind (run row27810Orientation.signs 32 0x98748193765387a184a1634063b8608498748193807387a184a18640608498748193807387a184a1864098748193807384a19874607287a18193739543954375709498749574975387a184a153717395819385715371b3a97395a974987495749753764287a184a1a371537140717320))).map Grid.toRows)
private def box27810_9_gram12_run0 : Option (Grid 12) := box27810_9_gram12_run0Rows.map Grid.ofRows
private theorem box27810_9_gram12_run0_eq : (box27810_9_gram2_right.bind (run row27810Orientation.signs 32 0x98748193765387a184a1634063b8608498748193807387a184a18640608498748193807387a184a1864098748193807384a19874607287a18193739543954375709498749574975387a184a153717395819385715371b3a97395a974987495749753764287a184a1a371537140717320)) = box27810_9_gram12_run0 := by decide +kernel

private def box27810_9_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27810_9_gram12_run0.bind (run row27810Orientation.signs 24 0x98748193765387a184a1634063b8608498748193807387a184a18640608498748193807387a184a18640987481938073))).map Grid.toRows)
private def box27810_9_gram12_run32 : Option (Grid 12) := box27810_9_gram12_run32Rows.map Grid.ofRows
private theorem box27810_9_gram12_run32_eq : (box27810_9_gram12_run0.bind (run row27810Orientation.signs 24 0x98748193765387a184a1634063b8608498748193807387a184a18640608498748193807387a184a18640987481938073)) = box27810_9_gram12_run32 := by decide +kernel

private theorem box27810_9_gram12_run : box27810_9_gram2_right.bind (run row27810Orientation.signs 56 0x98748193765387a184a1634063b8608498748193807387a184a18640608498748193807387a184a1864098748193807384a19874607287a18193739543954375709498749574975387a184a153717395819385715371b3a97395a974987495749753764287a184a1a371537140717320) = box27810_9_gram12_run32 :=
  run_from_eq row27810Orientation.signs 32 24 0x98748193765387a184a1634063b8608498748193807387a184a18640608498748193807387a184a1864098748193807384a19874607287a18193739543954375709498749574975387a184a153717395819385715371b3a97395a974987495749753764287a184a1a371537140717320 box27810_9_gram12_run0_eq (box27810_9_gram12_run32_eq)

private def box27810_9_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27810Orientation.signs box27810_9_gram12_run32 0 0 0 7 (166844397281608) false).map Grid.toRows)
private def box27810_9_gram12_left : Option (Grid 12) := box27810_9_gram12_leftRows.map Grid.ofRows
private theorem box27810_9_gram12_left_eq : splitChild? row27810Orientation.signs box27810_9_gram12_run32 0 0 0 7 (166844397281608) false = box27810_9_gram12_left := by decide +kernel

private def box27810_9_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27810Orientation.signs box27810_9_gram12_run32 0 0 0 7 (166844397281608) true).map Grid.toRows)
private def box27810_9_gram12_right : Option (Grid 12) := box27810_9_gram12_rightRows.map Grid.ofRows
private theorem box27810_9_gram12_right_eq : splitChild? row27810Orientation.signs box27810_9_gram12_run32 0 0 0 7 (166844397281608) true = box27810_9_gram12_right := by decide +kernel

private def box27810_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27810_9_gram12_left.bind (run row27810Orientation.signs 32 0x408686a564a5a685a67560848073a653607287a185a184a1738086406340762086b996b8768560849874806481938073607287a185a184a19640864086b996b8768560849874819387a185a184a19640864086b996b8608498748193807387a184a196408640608498748193809380739053607287a184a15071))).map Grid.toRows)
private def box27810_9_gram13_run0 : Option (Grid 12) := box27810_9_gram13_run0Rows.map Grid.ofRows
private theorem box27810_9_gram13_run0_eq : (box27810_9_gram12_left.bind (run row27810Orientation.signs 32 0x408686a564a5a685a67560848073a653607287a185a184a1738086406340762086b996b8768560849874806481938073607287a185a184a19640864086b996b8768560849874819387a185a184a19640864086b996b8608498748193807387a184a196408640608498748193809380739053607287a184a15071)) = box27810_9_gram13_run0 := by decide +kernel

private def box27810_9_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27810_9_gram13_run0.bind (run row27810Orientation.signs 29 0x408686a564a5a685a67560848073a653607287a185a184a1738086406340762086b996b8768560849874806481938073607287a185a184a19640))).map Grid.toRows)
private def box27810_9_gram13_run32 : Option (Grid 12) := box27810_9_gram13_run32Rows.map Grid.ofRows
private theorem box27810_9_gram13_run32_eq : (box27810_9_gram13_run0.bind (run row27810Orientation.signs 29 0x408686a564a5a685a67560848073a653607287a185a184a1738086406340762086b996b8768560849874806481938073607287a185a184a19640)) = box27810_9_gram13_run32 := by decide +kernel

private theorem box27810_9_gram13_run : box27810_9_gram12_left.bind (run row27810Orientation.signs 61 0x408686a564a5a685a67560848073a653607287a185a184a1738086406340762086b996b8768560849874806481938073607287a185a184a19640864086b996b8768560849874819387a185a184a19640864086b996b8608498748193807387a184a196408640608498748193809380739053607287a184a15071) = box27810_9_gram13_run32 :=
  run_from_eq row27810Orientation.signs 32 29 0x408686a564a5a685a67560848073a653607287a185a184a1738086406340762086b996b8768560849874806481938073607287a185a184a19640864086b996b8768560849874819387a185a184a19640864086b996b8608498748193807387a184a196408640608498748193809380739053607287a184a15071 box27810_9_gram13_run0_eq (box27810_9_gram13_run32_eq)

def box27810_9_gram13 : Tree 12 := .close 61 0x408686a564a5a685a67560848073a653607287a185a184a1738086406340762086b996b8768560849874806481938073607287a185a184a19640864086b996b8768560849874819387a185a184a19640864086b996b8608498748193807387a184a196408640608498748193809380739053607287a184a15071
private theorem box27810_9_gram13_checked : box27810_9_gram13.checkToFrom row27810Orientation.signs (fun _ => false) box27810_9_gram12_left = true :=
  Tree.checkToFrom_close_eq box27810_9_gram13_run (by decide +kernel)

private def box27810_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27810_9_gram12_right.bind (run row27810Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27810_9_gram14_run0 : Option (Grid 12) := box27810_9_gram14_run0Rows.map Grid.ofRows
private theorem box27810_9_gram14_run0_eq : (box27810_9_gram12_right.bind (run row27810Orientation.signs 1 0x7210)) = box27810_9_gram14_run0 := by decide +kernel

private theorem box27810_9_gram14_run : box27810_9_gram12_right.bind (run row27810Orientation.signs 1 0x7210) = box27810_9_gram14_run0 :=
  box27810_9_gram14_run0_eq

def box27810_9_gram14 : Tree 12 := .close 1 0x7210
private theorem box27810_9_gram14_checked : box27810_9_gram14.checkToFrom row27810Orientation.signs (fun _ => false) box27810_9_gram12_right = true :=
  Tree.checkToFrom_close_eq box27810_9_gram14_run (by decide +kernel)

def box27810_9_gram12 : Tree 12 := .split 56 0x98748193765387a184a1634063b8608498748193807387a184a18640608498748193807387a184a1864098748193807384a19874607287a18193739543954375709498749574975387a184a153717395819385715371b3a97395a974987495749753764287a184a1a371537140717320 0 7 (166844397281608) box27810_9_gram13 box27810_9_gram14
private theorem box27810_9_gram12_checked : box27810_9_gram12.checkToFrom row27810Orientation.signs (fun _ => false) box27810_9_gram2_right = true :=
  Tree.checkToFrom_split_eq box27810_9_gram12_run box27810_9_gram12_left_eq box27810_9_gram12_right_eq box27810_9_gram13_checked box27810_9_gram14_checked

def box27810_9_gram2 : Tree 12 := .split 1 0x7320 0 7 (156143910140527) box27810_9_gram3 box27810_9_gram12
private theorem box27810_9_gram2_checked : box27810_9_gram2.checkToFrom row27810Orientation.signs (fun _ => false) box27810_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box27810_9_gram2_run box27810_9_gram2_left_eq box27810_9_gram2_right_eq box27810_9_gram3_checked box27810_9_gram12_checked

def box27810_9_gram0 : Tree 12 := .split 4 0x70317395715473a1 0 7 (134716691006118) box27810_9_gram1 box27810_9_gram2
private theorem box27810_9_gram0_checked : box27810_9_gram0.checkToFrom row27810Orientation.signs (fun _ => false) box27810_9_start = true :=
  Tree.checkToFrom_split_eq box27810_9_gram0_run box27810_9_gram0_left_eq box27810_9_gram0_right_eq box27810_9_gram1_checked box27810_9_gram2_checked

def box27810_9 : CoherenceTree 12 := .box box27810_9_gram0

theorem box27810_9_checked : box27810_9.withAngles row27810Pattern row27810Orientation.signs row27810Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27810Pattern) (s := row27810Orientation.signs) (cuts := row27810Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box27810_9_gram0)
    box27810_9_start_eq box27810_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
