module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27810Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27810Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27810 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27810_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27810Pattern row27810Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box27810_10_start : Option (Grid 12) := box27810_10_startRows.map Grid.ofRows
private theorem box27810_10_start_eq : (some (angleStart row27810Pattern row27810Cuts (209329421742506, 209698857649439))) = box27810_10_start := by decide +kernel

private def box27810_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27810_10_start.bind (run row27810Orientation.signs 5 0x703173956175715473a1))).map Grid.toRows)
private def box27810_10_gram0_run0 : Option (Grid 12) := box27810_10_gram0_run0Rows.map Grid.ofRows
private theorem box27810_10_gram0_run0_eq : (box27810_10_start.bind (run row27810Orientation.signs 5 0x703173956175715473a1)) = box27810_10_gram0_run0 := by decide +kernel

private theorem box27810_10_gram0_run : box27810_10_start.bind (run row27810Orientation.signs 5 0x703173956175715473a1) = box27810_10_gram0_run0 :=
  box27810_10_gram0_run0_eq

private def box27810_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27810Orientation.signs box27810_10_gram0_run0 0 0 0 7 (133033226360985) false).map Grid.toRows)
private def box27810_10_gram0_left : Option (Grid 12) := box27810_10_gram0_leftRows.map Grid.ofRows
private theorem box27810_10_gram0_left_eq : splitChild? row27810Orientation.signs box27810_10_gram0_run0 0 0 0 7 (133033226360985) false = box27810_10_gram0_left := by decide +kernel

private def box27810_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27810Orientation.signs box27810_10_gram0_run0 0 0 0 7 (133033226360985) true).map Grid.toRows)
private def box27810_10_gram0_right : Option (Grid 12) := box27810_10_gram0_rightRows.map Grid.ofRows
private theorem box27810_10_gram0_right_eq : splitChild? row27810Orientation.signs box27810_10_gram0_run0 0 0 0 7 (133033226360985) true = box27810_10_gram0_right := by decide +kernel

private def box27810_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27810_10_gram0_left.bind (run row27810Orientation.signs 4 0x7320731070317310))).map Grid.toRows)
private def box27810_10_gram1_run0 : Option (Grid 12) := box27810_10_gram1_run0Rows.map Grid.ofRows
private theorem box27810_10_gram1_run0_eq : (box27810_10_gram0_left.bind (run row27810Orientation.signs 4 0x7320731070317310)) = box27810_10_gram1_run0 := by decide +kernel

private theorem box27810_10_gram1_run : box27810_10_gram0_left.bind (run row27810Orientation.signs 4 0x7320731070317310) = box27810_10_gram1_run0 :=
  box27810_10_gram1_run0_eq

def box27810_10_gram1 : Tree 12 := .close 4 0x7320731070317310
private theorem box27810_10_gram1_checked : box27810_10_gram1.checkToFrom row27810Orientation.signs (fun _ => false) box27810_10_gram0_left = true :=
  Tree.checkToFrom_close_eq box27810_10_gram1_run (by decide +kernel)

private def box27810_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27810_10_gram0_right.bind (run row27810Orientation.signs 1 0x7320))).map Grid.toRows)
private def box27810_10_gram2_run0 : Option (Grid 12) := box27810_10_gram2_run0Rows.map Grid.ofRows
private theorem box27810_10_gram2_run0_eq : (box27810_10_gram0_right.bind (run row27810Orientation.signs 1 0x7320)) = box27810_10_gram2_run0 := by decide +kernel

private theorem box27810_10_gram2_run : box27810_10_gram0_right.bind (run row27810Orientation.signs 1 0x7320) = box27810_10_gram2_run0 :=
  box27810_10_gram2_run0_eq

private def box27810_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27810Orientation.signs box27810_10_gram2_run0 0 0 0 7 (154699483180324) false).map Grid.toRows)
private def box27810_10_gram2_left : Option (Grid 12) := box27810_10_gram2_leftRows.map Grid.ofRows
private theorem box27810_10_gram2_left_eq : splitChild? row27810Orientation.signs box27810_10_gram2_run0 0 0 0 7 (154699483180324) false = box27810_10_gram2_left := by decide +kernel

private def box27810_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27810Orientation.signs box27810_10_gram2_run0 0 0 0 7 (154699483180324) true).map Grid.toRows)
private def box27810_10_gram2_right : Option (Grid 12) := box27810_10_gram2_rightRows.map Grid.ofRows
private theorem box27810_10_gram2_right_eq : splitChild? row27810Orientation.signs box27810_10_gram2_run0 0 0 0 7 (154699483180324) true = box27810_10_gram2_right := by decide +kernel

private theorem box27810_10_gram3_run : box27810_10_gram2_left.bind (run row27810Orientation.signs 0 0x0) = box27810_10_gram2_left :=
  run_from_zero row27810Orientation.signs 0 box27810_10_gram2_left

private def box27810_10_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27810Orientation.signs box27810_10_gram2_left 0 0 0 7 (143866354770654) false).map Grid.toRows)
private def box27810_10_gram3_left : Option (Grid 12) := box27810_10_gram3_leftRows.map Grid.ofRows
private theorem box27810_10_gram3_left_eq : splitChild? row27810Orientation.signs box27810_10_gram2_left 0 0 0 7 (143866354770654) false = box27810_10_gram3_left := by decide +kernel

private def box27810_10_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27810Orientation.signs box27810_10_gram2_left 0 0 0 7 (143866354770654) true).map Grid.toRows)
private def box27810_10_gram3_right : Option (Grid 12) := box27810_10_gram3_rightRows.map Grid.ofRows
private theorem box27810_10_gram3_right_eq : splitChild? row27810Orientation.signs box27810_10_gram2_left 0 0 0 7 (143866354770654) true = box27810_10_gram3_right := by decide +kernel

private def box27810_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27810_10_gram3_left.bind (run row27810Orientation.signs 1 0x7310))).map Grid.toRows)
private def box27810_10_gram4_run0 : Option (Grid 12) := box27810_10_gram4_run0Rows.map Grid.ofRows
private theorem box27810_10_gram4_run0_eq : (box27810_10_gram3_left.bind (run row27810Orientation.signs 1 0x7310)) = box27810_10_gram4_run0 := by decide +kernel

private theorem box27810_10_gram4_run : box27810_10_gram3_left.bind (run row27810Orientation.signs 1 0x7310) = box27810_10_gram4_run0 :=
  box27810_10_gram4_run0_eq

def box27810_10_gram4 : Tree 12 := .close 1 0x7310
private theorem box27810_10_gram4_checked : box27810_10_gram4.checkToFrom row27810Orientation.signs (fun _ => false) box27810_10_gram3_left = true :=
  Tree.checkToFrom_close_eq box27810_10_gram4_run (by decide +kernel)

private def box27810_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27810_10_gram3_right.bind (run row27810Orientation.signs 1 0x7320))).map Grid.toRows)
private def box27810_10_gram5_run0 : Option (Grid 12) := box27810_10_gram5_run0Rows.map Grid.ofRows
private theorem box27810_10_gram5_run0_eq : (box27810_10_gram3_right.bind (run row27810Orientation.signs 1 0x7320)) = box27810_10_gram5_run0 := by decide +kernel

private theorem box27810_10_gram5_run : box27810_10_gram3_right.bind (run row27810Orientation.signs 1 0x7320) = box27810_10_gram5_run0 :=
  box27810_10_gram5_run0_eq

private def box27810_10_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27810Orientation.signs box27810_10_gram5_run0 0 0 0 7 (149282918975489) false).map Grid.toRows)
private def box27810_10_gram5_left : Option (Grid 12) := box27810_10_gram5_leftRows.map Grid.ofRows
private theorem box27810_10_gram5_left_eq : splitChild? row27810Orientation.signs box27810_10_gram5_run0 0 0 0 7 (149282918975489) false = box27810_10_gram5_left := by decide +kernel

private def box27810_10_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27810Orientation.signs box27810_10_gram5_run0 0 0 0 7 (149282918975489) true).map Grid.toRows)
private def box27810_10_gram5_right : Option (Grid 12) := box27810_10_gram5_rightRows.map Grid.ofRows
private theorem box27810_10_gram5_right_eq : splitChild? row27810Orientation.signs box27810_10_gram5_run0 0 0 0 7 (149282918975489) true = box27810_10_gram5_right := by decide +kernel

private def box27810_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27810_10_gram5_left.bind (run row27810Orientation.signs 1 0x7310))).map Grid.toRows)
private def box27810_10_gram6_run0 : Option (Grid 12) := box27810_10_gram6_run0Rows.map Grid.ofRows
private theorem box27810_10_gram6_run0_eq : (box27810_10_gram5_left.bind (run row27810Orientation.signs 1 0x7310)) = box27810_10_gram6_run0 := by decide +kernel

private theorem box27810_10_gram6_run : box27810_10_gram5_left.bind (run row27810Orientation.signs 1 0x7310) = box27810_10_gram6_run0 :=
  box27810_10_gram6_run0_eq

def box27810_10_gram6 : Tree 12 := .close 1 0x7310
private theorem box27810_10_gram6_checked : box27810_10_gram6.checkToFrom row27810Orientation.signs (fun _ => false) box27810_10_gram5_left = true :=
  Tree.checkToFrom_close_eq box27810_10_gram6_run (by decide +kernel)

private def box27810_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27810_10_gram5_right.bind (run row27810Orientation.signs 1 0x7320))).map Grid.toRows)
private def box27810_10_gram7_run0 : Option (Grid 12) := box27810_10_gram7_run0Rows.map Grid.ofRows
private theorem box27810_10_gram7_run0_eq : (box27810_10_gram5_right.bind (run row27810Orientation.signs 1 0x7320)) = box27810_10_gram7_run0 := by decide +kernel

private theorem box27810_10_gram7_run : box27810_10_gram5_right.bind (run row27810Orientation.signs 1 0x7320) = box27810_10_gram7_run0 :=
  box27810_10_gram7_run0_eq

private def box27810_10_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27810Orientation.signs box27810_10_gram7_run0 0 0 0 7 (151991201077906) false).map Grid.toRows)
private def box27810_10_gram7_left : Option (Grid 12) := box27810_10_gram7_leftRows.map Grid.ofRows
private theorem box27810_10_gram7_left_eq : splitChild? row27810Orientation.signs box27810_10_gram7_run0 0 0 0 7 (151991201077906) false = box27810_10_gram7_left := by decide +kernel

private def box27810_10_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27810Orientation.signs box27810_10_gram7_run0 0 0 0 7 (151991201077906) true).map Grid.toRows)
private def box27810_10_gram7_right : Option (Grid 12) := box27810_10_gram7_rightRows.map Grid.ofRows
private theorem box27810_10_gram7_right_eq : splitChild? row27810Orientation.signs box27810_10_gram7_run0 0 0 0 7 (151991201077906) true = box27810_10_gram7_right := by decide +kernel

private def box27810_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27810_10_gram7_left.bind (run row27810Orientation.signs 1 0x7310))).map Grid.toRows)
private def box27810_10_gram8_run0 : Option (Grid 12) := box27810_10_gram8_run0Rows.map Grid.ofRows
private theorem box27810_10_gram8_run0_eq : (box27810_10_gram7_left.bind (run row27810Orientation.signs 1 0x7310)) = box27810_10_gram8_run0 := by decide +kernel

private theorem box27810_10_gram8_run : box27810_10_gram7_left.bind (run row27810Orientation.signs 1 0x7310) = box27810_10_gram8_run0 :=
  box27810_10_gram8_run0_eq

def box27810_10_gram8 : Tree 12 := .close 1 0x7310
private theorem box27810_10_gram8_checked : box27810_10_gram8.checkToFrom row27810Orientation.signs (fun _ => false) box27810_10_gram7_left = true :=
  Tree.checkToFrom_close_eq box27810_10_gram8_run (by decide +kernel)

private def box27810_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27810_10_gram7_right.bind (run row27810Orientation.signs 17 0x63b8739553718640b3a9a3957395a97480739753607287a184a16371537140717320))).map Grid.toRows)
private def box27810_10_gram9_run0 : Option (Grid 12) := box27810_10_gram9_run0Rows.map Grid.ofRows
private theorem box27810_10_gram9_run0_eq : (box27810_10_gram7_right.bind (run row27810Orientation.signs 17 0x63b8739553718640b3a9a3957395a97480739753607287a184a16371537140717320)) = box27810_10_gram9_run0 := by decide +kernel

private theorem box27810_10_gram9_run : box27810_10_gram7_right.bind (run row27810Orientation.signs 17 0x63b8739553718640b3a9a3957395a97480739753607287a184a16371537140717320) = box27810_10_gram9_run0 :=
  box27810_10_gram9_run0_eq

private def box27810_10_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27810Orientation.signs box27810_10_gram9_run0 0 0 3 7 (50460256229913) false).map Grid.toRows)
private def box27810_10_gram9_left : Option (Grid 12) := box27810_10_gram9_leftRows.map Grid.ofRows
private theorem box27810_10_gram9_left_eq : splitChild? row27810Orientation.signs box27810_10_gram9_run0 0 0 3 7 (50460256229913) false = box27810_10_gram9_left := by decide +kernel

private def box27810_10_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27810Orientation.signs box27810_10_gram9_run0 0 0 3 7 (50460256229913) true).map Grid.toRows)
private def box27810_10_gram9_right : Option (Grid 12) := box27810_10_gram9_rightRows.map Grid.ofRows
private theorem box27810_10_gram9_right_eq : splitChild? row27810Orientation.signs box27810_10_gram9_run0 0 0 3 7 (50460256229913) true = box27810_10_gram9_right := by decide +kernel

private def box27810_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27810_10_gram9_left.bind (run row27810Orientation.signs 13 0x5286867587a382a38573a273827352737632a371537132707310))).map Grid.toRows)
private def box27810_10_gram10_run0 : Option (Grid 12) := box27810_10_gram10_run0Rows.map Grid.ofRows
private theorem box27810_10_gram10_run0_eq : (box27810_10_gram9_left.bind (run row27810Orientation.signs 13 0x5286867587a382a38573a273827352737632a371537132707310)) = box27810_10_gram10_run0 := by decide +kernel

private theorem box27810_10_gram10_run : box27810_10_gram9_left.bind (run row27810Orientation.signs 13 0x5286867587a382a38573a273827352737632a371537132707310) = box27810_10_gram10_run0 :=
  box27810_10_gram10_run0_eq

def box27810_10_gram10 : Tree 12 := .close 13 0x5286867587a382a38573a273827352737632a371537132707310
private theorem box27810_10_gram10_checked : box27810_10_gram10.checkToFrom row27810Orientation.signs (fun _ => false) box27810_10_gram9_left = true :=
  Tree.checkToFrom_close_eq box27810_10_gram10_run (by decide +kernel)

private def box27810_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27810_10_gram9_right.bind (run row27810Orientation.signs 1 0x3071))).map Grid.toRows)
private def box27810_10_gram11_run0 : Option (Grid 12) := box27810_10_gram11_run0Rows.map Grid.ofRows
private theorem box27810_10_gram11_run0_eq : (box27810_10_gram9_right.bind (run row27810Orientation.signs 1 0x3071)) = box27810_10_gram11_run0 := by decide +kernel

private theorem box27810_10_gram11_run : box27810_10_gram9_right.bind (run row27810Orientation.signs 1 0x3071) = box27810_10_gram11_run0 :=
  box27810_10_gram11_run0_eq

def box27810_10_gram11 : Tree 12 := .close 1 0x3071
private theorem box27810_10_gram11_checked : box27810_10_gram11.checkToFrom row27810Orientation.signs (fun _ => false) box27810_10_gram9_right = true :=
  Tree.checkToFrom_close_eq box27810_10_gram11_run (by decide +kernel)

def box27810_10_gram9 : Tree 12 := .split 17 0x63b8739553718640b3a9a3957395a97480739753607287a184a16371537140717320 3 7 (50460256229913) box27810_10_gram10 box27810_10_gram11
private theorem box27810_10_gram9_checked : box27810_10_gram9.checkToFrom row27810Orientation.signs (fun _ => false) box27810_10_gram7_right = true :=
  Tree.checkToFrom_split_eq box27810_10_gram9_run box27810_10_gram9_left_eq box27810_10_gram9_right_eq box27810_10_gram10_checked box27810_10_gram11_checked

def box27810_10_gram7 : Tree 12 := .split 1 0x7320 0 7 (151991201077906) box27810_10_gram8 box27810_10_gram9
private theorem box27810_10_gram7_checked : box27810_10_gram7.checkToFrom row27810Orientation.signs (fun _ => false) box27810_10_gram5_right = true :=
  Tree.checkToFrom_split_eq box27810_10_gram7_run box27810_10_gram7_left_eq box27810_10_gram7_right_eq box27810_10_gram8_checked box27810_10_gram9_checked

def box27810_10_gram5 : Tree 12 := .split 1 0x7320 0 7 (149282918975489) box27810_10_gram6 box27810_10_gram7
private theorem box27810_10_gram5_checked : box27810_10_gram5.checkToFrom row27810Orientation.signs (fun _ => false) box27810_10_gram3_right = true :=
  Tree.checkToFrom_split_eq box27810_10_gram5_run box27810_10_gram5_left_eq box27810_10_gram5_right_eq box27810_10_gram6_checked box27810_10_gram7_checked

def box27810_10_gram3 : Tree 12 := .split 0 0x0 0 7 (143866354770654) box27810_10_gram4 box27810_10_gram5
private theorem box27810_10_gram3_checked : box27810_10_gram3.checkToFrom row27810Orientation.signs (fun _ => false) box27810_10_gram2_left = true :=
  Tree.checkToFrom_split_eq box27810_10_gram3_run box27810_10_gram3_left_eq box27810_10_gram3_right_eq box27810_10_gram4_checked box27810_10_gram5_checked

private def box27810_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27810_10_gram2_right.bind (run row27810Orientation.signs 16 0x8571b3a9437591a4a9749574975387a1a3715371739560727642537140717320))).map Grid.toRows)
private def box27810_10_gram12_run0 : Option (Grid 12) := box27810_10_gram12_run0Rows.map Grid.ofRows
private theorem box27810_10_gram12_run0_eq : (box27810_10_gram2_right.bind (run row27810Orientation.signs 16 0x8571b3a9437591a4a9749574975387a1a3715371739560727642537140717320)) = box27810_10_gram12_run0 := by decide +kernel

private theorem box27810_10_gram12_run : box27810_10_gram2_right.bind (run row27810Orientation.signs 16 0x8571b3a9437591a4a9749574975387a1a3715371739560727642537140717320) = box27810_10_gram12_run0 :=
  box27810_10_gram12_run0_eq

private def box27810_10_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27810Orientation.signs box27810_10_gram12_run0 0 0 0 7 (165532611589994) false).map Grid.toRows)
private def box27810_10_gram12_left : Option (Grid 12) := box27810_10_gram12_leftRows.map Grid.ofRows
private theorem box27810_10_gram12_left_eq : splitChild? row27810Orientation.signs box27810_10_gram12_run0 0 0 0 7 (165532611589994) false = box27810_10_gram12_left := by decide +kernel

private def box27810_10_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27810Orientation.signs box27810_10_gram12_run0 0 0 0 7 (165532611589994) true).map Grid.toRows)
private def box27810_10_gram12_right : Option (Grid 12) := box27810_10_gram12_rightRows.map Grid.ofRows
private theorem box27810_10_gram12_right_eq : splitChild? row27810Orientation.signs box27810_10_gram12_run0 0 0 0 7 (165532611589994) true = box27810_10_gram12_right := by decide +kernel

private def box27810_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27810_10_gram12_left.bind (run row27810Orientation.signs 23 0x8193987487a184a18193987487a184a18193987487a184a18193987487a184a18193987487a184a18193987484a1))).map Grid.toRows)
private def box27810_10_gram13_run0 : Option (Grid 12) := box27810_10_gram13_run0Rows.map Grid.ofRows
private theorem box27810_10_gram13_run0_eq : (box27810_10_gram12_left.bind (run row27810Orientation.signs 23 0x8193987487a184a18193987487a184a18193987487a184a18193987487a184a18193987487a184a18193987484a1)) = box27810_10_gram13_run0 := by decide +kernel

private theorem box27810_10_gram13_run : box27810_10_gram12_left.bind (run row27810Orientation.signs 23 0x8193987487a184a18193987487a184a18193987487a184a18193987487a184a18193987487a184a18193987484a1) = box27810_10_gram13_run0 :=
  box27810_10_gram13_run0_eq

private def box27810_10_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27810Orientation.signs box27810_10_gram13_run0 0 0 0 7 (160116047385159) false).map Grid.toRows)
private def box27810_10_gram13_left : Option (Grid 12) := box27810_10_gram13_leftRows.map Grid.ofRows
private theorem box27810_10_gram13_left_eq : splitChild? row27810Orientation.signs box27810_10_gram13_run0 0 0 0 7 (160116047385159) false = box27810_10_gram13_left := by decide +kernel

private def box27810_10_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27810Orientation.signs box27810_10_gram13_run0 0 0 0 7 (160116047385159) true).map Grid.toRows)
private def box27810_10_gram13_right : Option (Grid 12) := box27810_10_gram13_rightRows.map Grid.ofRows
private theorem box27810_10_gram13_right_eq : splitChild? row27810Orientation.signs box27810_10_gram13_run0 0 0 0 7 (160116047385159) true = box27810_10_gram13_right := by decide +kernel

private def box27810_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27810_10_gram13_left.bind (run row27810Orientation.signs 17 0x87a184a18193634063b8987487a184a186406084819398745273807387a184a13270))).map Grid.toRows)
private def box27810_10_gram14_run0 : Option (Grid 12) := box27810_10_gram14_run0Rows.map Grid.ofRows
private theorem box27810_10_gram14_run0_eq : (box27810_10_gram13_left.bind (run row27810Orientation.signs 17 0x87a184a18193634063b8987487a184a186406084819398745273807387a184a13270)) = box27810_10_gram14_run0 := by decide +kernel

private theorem box27810_10_gram14_run : box27810_10_gram13_left.bind (run row27810Orientation.signs 17 0x87a184a18193634063b8987487a184a186406084819398745273807387a184a13270) = box27810_10_gram14_run0 :=
  box27810_10_gram14_run0_eq

private def box27810_10_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27810Orientation.signs box27810_10_gram14_run0 0 0 0 7 (157407765282741) false).map Grid.toRows)
private def box27810_10_gram14_left : Option (Grid 12) := box27810_10_gram14_leftRows.map Grid.ofRows
private theorem box27810_10_gram14_left_eq : splitChild? row27810Orientation.signs box27810_10_gram14_run0 0 0 0 7 (157407765282741) false = box27810_10_gram14_left := by decide +kernel

private def box27810_10_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27810Orientation.signs box27810_10_gram14_run0 0 0 0 7 (157407765282741) true).map Grid.toRows)
private def box27810_10_gram14_right : Option (Grid 12) := box27810_10_gram14_rightRows.map Grid.ofRows
private theorem box27810_10_gram14_right_eq : splitChild? row27810Orientation.signs box27810_10_gram14_run0 0 0 0 7 (157407765282741) true = box27810_10_gram14_right := by decide +kernel

private def box27810_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27810_10_gram14_left.bind (run row27810Orientation.signs 1 0x96b8))).map Grid.toRows)
private def box27810_10_gram15_run0 : Option (Grid 12) := box27810_10_gram15_run0Rows.map Grid.ofRows
private theorem box27810_10_gram15_run0_eq : (box27810_10_gram14_left.bind (run row27810Orientation.signs 1 0x96b8)) = box27810_10_gram15_run0 := by decide +kernel

private theorem box27810_10_gram15_run : box27810_10_gram14_left.bind (run row27810Orientation.signs 1 0x96b8) = box27810_10_gram15_run0 :=
  box27810_10_gram15_run0_eq

private def box27810_10_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27810Orientation.signs box27810_10_gram15_run0 0 0 3 7 (51584028572556) false).map Grid.toRows)
private def box27810_10_gram15_left : Option (Grid 12) := box27810_10_gram15_leftRows.map Grid.ofRows
private theorem box27810_10_gram15_left_eq : splitChild? row27810Orientation.signs box27810_10_gram15_run0 0 0 3 7 (51584028572556) false = box27810_10_gram15_left := by decide +kernel

private def box27810_10_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27810Orientation.signs box27810_10_gram15_run0 0 0 3 7 (51584028572556) true).map Grid.toRows)
private def box27810_10_gram15_right : Option (Grid 12) := box27810_10_gram15_rightRows.map Grid.ofRows
private theorem box27810_10_gram15_right_eq : splitChild? row27810Orientation.signs box27810_10_gram15_run0 0 0 3 7 (51584028572556) true = box27810_10_gram15_right := by decide +kernel

private def box27810_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27810_10_gram15_left.bind (run row27810Orientation.signs 18 0x63b996b8b39898b696a5867563759874957485739753a65363527632a371537132707310))).map Grid.toRows)
private def box27810_10_gram16_run0 : Option (Grid 12) := box27810_10_gram16_run0Rows.map Grid.ofRows
private theorem box27810_10_gram16_run0_eq : (box27810_10_gram15_left.bind (run row27810Orientation.signs 18 0x63b996b8b39898b696a5867563759874957485739753a65363527632a371537132707310)) = box27810_10_gram16_run0 := by decide +kernel

private theorem box27810_10_gram16_run : box27810_10_gram15_left.bind (run row27810Orientation.signs 18 0x63b996b8b39898b696a5867563759874957485739753a65363527632a371537132707310) = box27810_10_gram16_run0 :=
  box27810_10_gram16_run0_eq

def box27810_10_gram16 : Tree 12 := .close 18 0x63b996b8b39898b696a5867563759874957485739753a65363527632a371537132707310
private theorem box27810_10_gram16_checked : box27810_10_gram16.checkToFrom row27810Orientation.signs (fun _ => false) box27810_10_gram15_left = true :=
  Tree.checkToFrom_close_eq box27810_10_gram16_run (by decide +kernel)

private def box27810_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27810_10_gram15_right.bind (run row27810Orientation.signs 2 0x90737310))).map Grid.toRows)
private def box27810_10_gram17_run0 : Option (Grid 12) := box27810_10_gram17_run0Rows.map Grid.ofRows
private theorem box27810_10_gram17_run0_eq : (box27810_10_gram15_right.bind (run row27810Orientation.signs 2 0x90737310)) = box27810_10_gram17_run0 := by decide +kernel

private theorem box27810_10_gram17_run : box27810_10_gram15_right.bind (run row27810Orientation.signs 2 0x90737310) = box27810_10_gram17_run0 :=
  box27810_10_gram17_run0_eq

def box27810_10_gram17 : Tree 12 := .close 2 0x90737310
private theorem box27810_10_gram17_checked : box27810_10_gram17.checkToFrom row27810Orientation.signs (fun _ => false) box27810_10_gram15_right = true :=
  Tree.checkToFrom_close_eq box27810_10_gram17_run (by decide +kernel)

def box27810_10_gram15 : Tree 12 := .split 1 0x96b8 3 7 (51584028572556) box27810_10_gram16 box27810_10_gram17
private theorem box27810_10_gram15_checked : box27810_10_gram15.checkToFrom row27810Orientation.signs (fun _ => false) box27810_10_gram14_left = true :=
  Tree.checkToFrom_split_eq box27810_10_gram15_run box27810_10_gram15_left_eq box27810_10_gram15_right_eq box27810_10_gram16_checked box27810_10_gram17_checked

private def box27810_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27810_10_gram14_right.bind (run row27810Orientation.signs 32 0x408686a564a5a695a67560848073607287a185a184a17681a6718671762086b996b8867561756084987481938073975360726152763287a185a184a153713270964086b996b863b8b3987395768560849874957481938073975390536072763287a185a184a1537132709640864086b9b3a996b863b8b39873956084a97498749574819380739753905360727642a3715371427096408640b3a973956084a97498749574809380739753905360727642a3715371507140714251427021707320))).map Grid.toRows)
private def box27810_10_gram18_run0 : Option (Grid 12) := box27810_10_gram18_run0Rows.map Grid.ofRows
private theorem box27810_10_gram18_run0_eq : (box27810_10_gram14_right.bind (run row27810Orientation.signs 32 0x408686a564a5a695a67560848073607287a185a184a17681a6718671762086b996b8867561756084987481938073975360726152763287a185a184a153713270964086b996b863b8b3987395768560849874957481938073975390536072763287a185a184a1537132709640864086b9b3a996b863b8b39873956084a97498749574819380739753905360727642a3715371427096408640b3a973956084a97498749574809380739753905360727642a3715371507140714251427021707320)) = box27810_10_gram18_run0 := by decide +kernel

private def box27810_10_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27810_10_gram18_run0.bind (run row27810Orientation.signs 32 0x408686a564a5a695a67560848073607287a185a184a17681a6718671762086b996b8867561756084987481938073975360726152763287a185a184a153713270964086b996b863b8b3987395768560849874957481938073975390536072763287a185a184a1537132709640864086b9b3a996b863b8b39873956084a9749874))).map Grid.toRows)
private def box27810_10_gram18_run32 : Option (Grid 12) := box27810_10_gram18_run32Rows.map Grid.ofRows
private theorem box27810_10_gram18_run32_eq : (box27810_10_gram18_run0.bind (run row27810Orientation.signs 32 0x408686a564a5a695a67560848073607287a185a184a17681a6718671762086b996b8867561756084987481938073975360726152763287a185a184a153713270964086b996b863b8b3987395768560849874957481938073975390536072763287a185a184a1537132709640864086b9b3a996b863b8b39873956084a9749874)) = box27810_10_gram18_run32 := by decide +kernel

private def box27810_10_gram18_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27810_10_gram18_run32.bind (run row27810Orientation.signs 32 0x408686a564a5a695a67560848073607287a185a184a17681a6718671762086b996b8867561756084987481938073975360726152763287a185a184a153713270))).map Grid.toRows)
private def box27810_10_gram18_run64 : Option (Grid 12) := box27810_10_gram18_run64Rows.map Grid.ofRows
private theorem box27810_10_gram18_run64_eq : (box27810_10_gram18_run32.bind (run row27810Orientation.signs 32 0x408686a564a5a695a67560848073607287a185a184a17681a6718671762086b996b8867561756084987481938073975360726152763287a185a184a153713270)) = box27810_10_gram18_run64 := by decide +kernel

private theorem box27810_10_gram18_run : box27810_10_gram14_right.bind (run row27810Orientation.signs 96 0x408686a564a5a695a67560848073607287a185a184a17681a6718671762086b996b8867561756084987481938073975360726152763287a185a184a153713270964086b996b863b8b3987395768560849874957481938073975390536072763287a185a184a1537132709640864086b9b3a996b863b8b39873956084a97498749574819380739753905360727642a3715371427096408640b3a973956084a97498749574809380739753905360727642a3715371507140714251427021707320) = box27810_10_gram18_run64 :=
  run_from_eq row27810Orientation.signs 32 64 0x408686a564a5a695a67560848073607287a185a184a17681a6718671762086b996b8867561756084987481938073975360726152763287a185a184a153713270964086b996b863b8b3987395768560849874957481938073975390536072763287a185a184a1537132709640864086b9b3a996b863b8b39873956084a97498749574819380739753905360727642a3715371427096408640b3a973956084a97498749574809380739753905360727642a3715371507140714251427021707320 box27810_10_gram18_run0_eq (run_from_eq row27810Orientation.signs 32 32 0x408686a564a5a695a67560848073607287a185a184a17681a6718671762086b996b8867561756084987481938073975360726152763287a185a184a153713270964086b996b863b8b3987395768560849874957481938073975390536072763287a185a184a1537132709640864086b9b3a996b863b8b39873956084a9749874 box27810_10_gram18_run32_eq (box27810_10_gram18_run64_eq))

def box27810_10_gram18 : Tree 12 := .close 96 0x408686a564a5a695a67560848073607287a185a184a17681a6718671762086b996b8867561756084987481938073975360726152763287a185a184a153713270964086b996b863b8b3987395768560849874957481938073975390536072763287a185a184a1537132709640864086b9b3a996b863b8b39873956084a97498749574819380739753905360727642a3715371427096408640b3a973956084a97498749574809380739753905360727642a3715371507140714251427021707320
private theorem box27810_10_gram18_checked : box27810_10_gram18.checkToFrom row27810Orientation.signs (fun _ => false) box27810_10_gram14_right = true :=
  Tree.checkToFrom_close_eq box27810_10_gram18_run (by decide +kernel)

def box27810_10_gram14 : Tree 12 := .split 17 0x87a184a18193634063b8987487a184a186406084819398745273807387a184a13270 0 7 (157407765282741) box27810_10_gram15 box27810_10_gram18
private theorem box27810_10_gram14_checked : box27810_10_gram14.checkToFrom row27810Orientation.signs (fun _ => false) box27810_10_gram13_left = true :=
  Tree.checkToFrom_split_eq box27810_10_gram14_run box27810_10_gram14_left_eq box27810_10_gram14_right_eq box27810_10_gram15_checked box27810_10_gram18_checked

private def box27810_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27810_10_gram13_right.bind (run row27810Orientation.signs 32 0x856285a1867182718261762186b996b8867561758193527382717621964086403210608498748073975390536072615285a15371527150714071217076407310))).map Grid.toRows)
private def box27810_10_gram19_run0 : Option (Grid 12) := box27810_10_gram19_run0Rows.map Grid.ofRows
private theorem box27810_10_gram19_run0_eq : (box27810_10_gram13_right.bind (run row27810Orientation.signs 32 0x856285a1867182718261762186b996b8867561758193527382717621964086403210608498748073975390536072615285a15371527150714071217076407310)) = box27810_10_gram19_run0 := by decide +kernel

private theorem box27810_10_gram19_run : box27810_10_gram13_right.bind (run row27810Orientation.signs 32 0x856285a1867182718261762186b996b8867561758193527382717621964086403210608498748073975390536072615285a15371527150714071217076407310) = box27810_10_gram19_run0 :=
  box27810_10_gram19_run0_eq

def box27810_10_gram19 : Tree 12 := .close 32 0x856285a1867182718261762186b996b8867561758193527382717621964086403210608498748073975390536072615285a15371527150714071217076407310
private theorem box27810_10_gram19_checked : box27810_10_gram19.checkToFrom row27810Orientation.signs (fun _ => false) box27810_10_gram13_right = true :=
  Tree.checkToFrom_close_eq box27810_10_gram19_run (by decide +kernel)

def box27810_10_gram13 : Tree 12 := .split 23 0x8193987487a184a18193987487a184a18193987487a184a18193987487a184a18193987487a184a18193987484a1 0 7 (160116047385159) box27810_10_gram14 box27810_10_gram19
private theorem box27810_10_gram13_checked : box27810_10_gram13.checkToFrom row27810Orientation.signs (fun _ => false) box27810_10_gram12_left = true :=
  Tree.checkToFrom_split_eq box27810_10_gram13_run box27810_10_gram13_left_eq box27810_10_gram13_right_eq box27810_10_gram14_checked box27810_10_gram19_checked

private def box27810_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27810_10_gram12_right.bind (run row27810Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27810_10_gram20_run0 : Option (Grid 12) := box27810_10_gram20_run0Rows.map Grid.ofRows
private theorem box27810_10_gram20_run0_eq : (box27810_10_gram12_right.bind (run row27810Orientation.signs 1 0x7210)) = box27810_10_gram20_run0 := by decide +kernel

private theorem box27810_10_gram20_run : box27810_10_gram12_right.bind (run row27810Orientation.signs 1 0x7210) = box27810_10_gram20_run0 :=
  box27810_10_gram20_run0_eq

def box27810_10_gram20 : Tree 12 := .close 1 0x7210
private theorem box27810_10_gram20_checked : box27810_10_gram20.checkToFrom row27810Orientation.signs (fun _ => false) box27810_10_gram12_right = true :=
  Tree.checkToFrom_close_eq box27810_10_gram20_run (by decide +kernel)

def box27810_10_gram12 : Tree 12 := .split 16 0x8571b3a9437591a4a9749574975387a1a3715371739560727642537140717320 0 7 (165532611589994) box27810_10_gram13 box27810_10_gram20
private theorem box27810_10_gram12_checked : box27810_10_gram12.checkToFrom row27810Orientation.signs (fun _ => false) box27810_10_gram2_right = true :=
  Tree.checkToFrom_split_eq box27810_10_gram12_run box27810_10_gram12_left_eq box27810_10_gram12_right_eq box27810_10_gram13_checked box27810_10_gram20_checked

def box27810_10_gram2 : Tree 12 := .split 1 0x7320 0 7 (154699483180324) box27810_10_gram3 box27810_10_gram12
private theorem box27810_10_gram2_checked : box27810_10_gram2.checkToFrom row27810Orientation.signs (fun _ => false) box27810_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box27810_10_gram2_run box27810_10_gram2_left_eq box27810_10_gram2_right_eq box27810_10_gram3_checked box27810_10_gram12_checked

def box27810_10_gram0 : Tree 12 := .split 5 0x703173956175715473a1 0 7 (133033226360985) box27810_10_gram1 box27810_10_gram2
private theorem box27810_10_gram0_checked : box27810_10_gram0.checkToFrom row27810Orientation.signs (fun _ => false) box27810_10_start = true :=
  Tree.checkToFrom_split_eq box27810_10_gram0_run box27810_10_gram0_left_eq box27810_10_gram0_right_eq box27810_10_gram1_checked box27810_10_gram2_checked

def box27810_10 : CoherenceTree 12 := .box box27810_10_gram0

theorem box27810_10_checked : box27810_10.withAngles row27810Pattern row27810Orientation.signs row27810Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27810Pattern) (s := row27810Orientation.signs) (cuts := row27810Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box27810_10_gram0)
    box27810_10_start_eq box27810_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
