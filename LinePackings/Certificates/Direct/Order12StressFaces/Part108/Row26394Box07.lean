module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26394Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26394Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 26394 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box26394_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row26394Pattern row26394Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box26394_7_start : Option (Grid 12) := box26394_7_startRows.map Grid.ofRows
private theorem box26394_7_start_eq : (some (angleStart row26394Pattern row26394Cuts (208959985835573, 209329421742506))) = box26394_7_start := by decide +kernel

private def box26394_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26394_7_start.bind (run row26394Orientation.signs 9 0x92a38273807332107398216073a9a3989043))).map Grid.toRows)
private def box26394_7_gram0_run0 : Option (Grid 12) := box26394_7_gram0_run0Rows.map Grid.ofRows
private theorem box26394_7_gram0_run0_eq : (box26394_7_start.bind (run row26394Orientation.signs 9 0x92a38273807332107398216073a9a3989043)) = box26394_7_gram0_run0 := by decide +kernel

private theorem box26394_7_gram0_run : box26394_7_start.bind (run row26394Orientation.signs 9 0x92a38273807332107398216073a9a3989043) = box26394_7_gram0_run0 :=
  box26394_7_gram0_run0_eq

private def box26394_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26394Orientation.signs box26394_7_gram0_run0 0 0 4 8 (99746616284756) false).map Grid.toRows)
private def box26394_7_gram0_left : Option (Grid 12) := box26394_7_gram0_leftRows.map Grid.ofRows
private theorem box26394_7_gram0_left_eq : splitChild? row26394Orientation.signs box26394_7_gram0_run0 0 0 4 8 (99746616284756) false = box26394_7_gram0_left := by decide +kernel

private def box26394_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26394Orientation.signs box26394_7_gram0_run0 0 0 4 8 (99746616284756) true).map Grid.toRows)
private def box26394_7_gram0_right : Option (Grid 12) := box26394_7_gram0_rightRows.map Grid.ofRows
private theorem box26394_7_gram0_right_eq : splitChild? row26394Orientation.signs box26394_7_gram0_run0 0 0 4 8 (99746616284756) true = box26394_7_gram0_right := by decide +kernel

private def box26394_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26394_7_gram0_left.bind (run row26394Orientation.signs 9 0x92a332a07130a098a0879084908370838043))).map Grid.toRows)
private def box26394_7_gram1_run0 : Option (Grid 12) := box26394_7_gram1_run0Rows.map Grid.ofRows
private theorem box26394_7_gram1_run0_eq : (box26394_7_gram0_left.bind (run row26394Orientation.signs 9 0x92a332a07130a098a0879084908370838043)) = box26394_7_gram1_run0 := by decide +kernel

private theorem box26394_7_gram1_run : box26394_7_gram0_left.bind (run row26394Orientation.signs 9 0x92a332a07130a098a0879084908370838043) = box26394_7_gram1_run0 :=
  box26394_7_gram1_run0_eq

private def box26394_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26394Orientation.signs box26394_7_gram1_run0 0 0 4 8 (66232067557715) false).map Grid.toRows)
private def box26394_7_gram1_left : Option (Grid 12) := box26394_7_gram1_leftRows.map Grid.ofRows
private theorem box26394_7_gram1_left_eq : splitChild? row26394Orientation.signs box26394_7_gram1_run0 0 0 4 8 (66232067557715) false = box26394_7_gram1_left := by decide +kernel

private def box26394_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26394Orientation.signs box26394_7_gram1_run0 0 0 4 8 (66232067557715) true).map Grid.toRows)
private def box26394_7_gram1_right : Option (Grid 12) := box26394_7_gram1_rightRows.map Grid.ofRows
private theorem box26394_7_gram1_right_eq : splitChild? row26394Orientation.signs box26394_7_gram1_run0 0 0 4 8 (66232067557715) true = box26394_7_gram1_right := by decide +kernel

private def box26394_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26394_7_gram1_left.bind (run row26394Orientation.signs 4 0x8094908480439072))).map Grid.toRows)
private def box26394_7_gram2_run0 : Option (Grid 12) := box26394_7_gram2_run0Rows.map Grid.ofRows
private theorem box26394_7_gram2_run0_eq : (box26394_7_gram1_left.bind (run row26394Orientation.signs 4 0x8094908480439072)) = box26394_7_gram2_run0 := by decide +kernel

private theorem box26394_7_gram2_run : box26394_7_gram1_left.bind (run row26394Orientation.signs 4 0x8094908480439072) = box26394_7_gram2_run0 :=
  box26394_7_gram2_run0_eq

def box26394_7_gram2 : Tree 12 := .close 4 0x8094908480439072
private theorem box26394_7_gram2_checked : box26394_7_gram2.checkToFrom row26394Orientation.signs (fun _ => false) box26394_7_gram1_left = true :=
  Tree.checkToFrom_close_eq box26394_7_gram2_run (by decide +kernel)

private def box26394_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26394_7_gram1_right.bind (run row26394Orientation.signs 16 0x7420421074984298219874819281428182712180719821988297918481438043))).map Grid.toRows)
private def box26394_7_gram3_run0 : Option (Grid 12) := box26394_7_gram3_run0Rows.map Grid.ofRows
private theorem box26394_7_gram3_run0_eq : (box26394_7_gram1_right.bind (run row26394Orientation.signs 16 0x7420421074984298219874819281428182712180719821988297918481438043)) = box26394_7_gram3_run0 := by decide +kernel

private theorem box26394_7_gram3_run : box26394_7_gram1_right.bind (run row26394Orientation.signs 16 0x7420421074984298219874819281428182712180719821988297918481438043) = box26394_7_gram3_run0 :=
  box26394_7_gram3_run0_eq

def box26394_7_gram3 : Tree 12 := .close 16 0x7420421074984298219874819281428182712180719821988297918481438043
private theorem box26394_7_gram3_checked : box26394_7_gram3.checkToFrom row26394Orientation.signs (fun _ => false) box26394_7_gram1_right = true :=
  Tree.checkToFrom_close_eq box26394_7_gram3_run (by decide +kernel)

def box26394_7_gram1 : Tree 12 := .split 9 0x92a332a07130a098a0879084908370838043 4 8 (66232067557715) box26394_7_gram2 box26394_7_gram3
private theorem box26394_7_gram1_checked : box26394_7_gram1.checkToFrom row26394Orientation.signs (fun _ => false) box26394_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box26394_7_gram1_run box26394_7_gram1_left_eq box26394_7_gram1_right_eq box26394_7_gram2_checked box26394_7_gram3_checked

private def box26394_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26394_7_gram0_right.bind (run row26394Orientation.signs 10 0x82979280829792808297804384a7748390838043))).map Grid.toRows)
private def box26394_7_gram4_run0 : Option (Grid 12) := box26394_7_gram4_run0Rows.map Grid.ofRows
private theorem box26394_7_gram4_run0_eq : (box26394_7_gram0_right.bind (run row26394Orientation.signs 10 0x82979280829792808297804384a7748390838043)) = box26394_7_gram4_run0 := by decide +kernel

private theorem box26394_7_gram4_run : box26394_7_gram0_right.bind (run row26394Orientation.signs 10 0x82979280829792808297804384a7748390838043) = box26394_7_gram4_run0 :=
  box26394_7_gram4_run0_eq

private def box26394_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26394Orientation.signs box26394_7_gram4_run0 0 0 4 8 (132525755982219) false).map Grid.toRows)
private def box26394_7_gram4_left : Option (Grid 12) := box26394_7_gram4_leftRows.map Grid.ofRows
private theorem box26394_7_gram4_left_eq : splitChild? row26394Orientation.signs box26394_7_gram4_run0 0 0 4 8 (132525755982219) false = box26394_7_gram4_left := by decide +kernel

private def box26394_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26394Orientation.signs box26394_7_gram4_run0 0 0 4 8 (132525755982219) true).map Grid.toRows)
private def box26394_7_gram4_right : Option (Grid 12) := box26394_7_gram4_rightRows.map Grid.ofRows
private theorem box26394_7_gram4_right_eq : splitChild? row26394Orientation.signs box26394_7_gram4_run0 0 0 4 8 (132525755982219) true = box26394_7_gram4_right := by decide +kernel

private def box26394_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26394_7_gram4_left.bind (run row26394Orientation.signs 32 0x8297618486b186219280b1a5618486b1ba8190418621b1a56184a182918286b1ba8186218297b1a5a182928082979082ba8190419280a182218082979082928082979184814380439280))).map Grid.toRows)
private def box26394_7_gram5_run0 : Option (Grid 12) := box26394_7_gram5_run0Rows.map Grid.ofRows
private theorem box26394_7_gram5_run0_eq : (box26394_7_gram4_left.bind (run row26394Orientation.signs 32 0x8297618486b186219280b1a5618486b1ba8190418621b1a56184a182918286b1ba8186218297b1a5a182928082979082ba8190419280a182218082979082928082979184814380439280)) = box26394_7_gram5_run0 := by decide +kernel

private def box26394_7_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26394_7_gram5_run0.bind (run row26394Orientation.signs 5 0x8297618486b186219280))).map Grid.toRows)
private def box26394_7_gram5_run32 : Option (Grid 12) := box26394_7_gram5_run32Rows.map Grid.ofRows
private theorem box26394_7_gram5_run32_eq : (box26394_7_gram5_run0.bind (run row26394Orientation.signs 5 0x8297618486b186219280)) = box26394_7_gram5_run32 := by decide +kernel

private theorem box26394_7_gram5_run : box26394_7_gram4_left.bind (run row26394Orientation.signs 37 0x8297618486b186219280b1a5618486b1ba8190418621b1a56184a182918286b1ba8186218297b1a5a182928082979082ba8190419280a182218082979082928082979184814380439280) = box26394_7_gram5_run32 :=
  run_from_eq row26394Orientation.signs 32 5 0x8297618486b186219280b1a5618486b1ba8190418621b1a56184a182918286b1ba8186218297b1a5a182928082979082ba8190419280a182218082979082928082979184814380439280 box26394_7_gram5_run0_eq (box26394_7_gram5_run32_eq)

private def box26394_7_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26394Orientation.signs box26394_7_gram5_run32 0 0 4 8 (116136186133487) false).map Grid.toRows)
private def box26394_7_gram5_left : Option (Grid 12) := box26394_7_gram5_leftRows.map Grid.ofRows
private theorem box26394_7_gram5_left_eq : splitChild? row26394Orientation.signs box26394_7_gram5_run32 0 0 4 8 (116136186133487) false = box26394_7_gram5_left := by decide +kernel

private def box26394_7_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26394Orientation.signs box26394_7_gram5_run32 0 0 4 8 (116136186133487) true).map Grid.toRows)
private def box26394_7_gram5_right : Option (Grid 12) := box26394_7_gram5_rightRows.map Grid.ofRows
private theorem box26394_7_gram5_right_eq : splitChild? row26394Orientation.signs box26394_7_gram5_run32 0 0 4 8 (116136186133487) true = box26394_7_gram5_right := by decide +kernel

private def box26394_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26394_7_gram5_left.bind (run row26394Orientation.signs 11 0x806286b182717198b175719491847184618460848143))).map Grid.toRows)
private def box26394_7_gram6_run0 : Option (Grid 12) := box26394_7_gram6_run0Rows.map Grid.ofRows
private theorem box26394_7_gram6_run0_eq : (box26394_7_gram5_left.bind (run row26394Orientation.signs 11 0x806286b182717198b175719491847184618460848143)) = box26394_7_gram6_run0 := by decide +kernel

private theorem box26394_7_gram6_run : box26394_7_gram5_left.bind (run row26394Orientation.signs 11 0x806286b182717198b175719491847184618460848143) = box26394_7_gram6_run0 :=
  box26394_7_gram6_run0_eq

def box26394_7_gram6 : Tree 12 := .close 11 0x806286b182717198b175719491847184618460848143
private theorem box26394_7_gram6_checked : box26394_7_gram6.checkToFrom row26394Orientation.signs (fun _ => false) box26394_7_gram5_left = true :=
  Tree.checkToFrom_close_eq box26394_7_gram6_run (by decide +kernel)

private def box26394_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26394_7_gram5_right.bind (run row26394Orientation.signs 21 0xb072b062706276b1b281b0818271b261218071987098b175718461849084608471838143804386b18621))).map Grid.toRows)
private def box26394_7_gram7_run0 : Option (Grid 12) := box26394_7_gram7_run0Rows.map Grid.ofRows
private theorem box26394_7_gram7_run0_eq : (box26394_7_gram5_right.bind (run row26394Orientation.signs 21 0xb072b062706276b1b281b0818271b261218071987098b175718461849084608471838143804386b18621)) = box26394_7_gram7_run0 := by decide +kernel

private theorem box26394_7_gram7_run : box26394_7_gram5_right.bind (run row26394Orientation.signs 21 0xb072b062706276b1b281b0818271b261218071987098b175718461849084608471838143804386b18621) = box26394_7_gram7_run0 :=
  box26394_7_gram7_run0_eq

def box26394_7_gram7 : Tree 12 := .close 21 0xb072b062706276b1b281b0818271b261218071987098b175718461849084608471838143804386b18621
private theorem box26394_7_gram7_checked : box26394_7_gram7.checkToFrom row26394Orientation.signs (fun _ => false) box26394_7_gram5_right = true :=
  Tree.checkToFrom_close_eq box26394_7_gram7_run (by decide +kernel)

def box26394_7_gram5 : Tree 12 := .split 37 0x8297618486b186219280b1a5618486b1ba8190418621b1a56184a182918286b1ba8186218297b1a5a182928082979082ba8190419280a182218082979082928082979184814380439280 4 8 (116136186133487) box26394_7_gram6 box26394_7_gram7
private theorem box26394_7_gram5_checked : box26394_7_gram5.checkToFrom row26394Orientation.signs (fun _ => false) box26394_7_gram4_left = true :=
  Tree.checkToFrom_split_eq box26394_7_gram5_run box26394_7_gram5_left_eq box26394_7_gram5_right_eq box26394_7_gram6_checked box26394_7_gram7_checked

private def box26394_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26394_7_gram4_right.bind (run row26394Orientation.signs 1 0x9084))).map Grid.toRows)
private def box26394_7_gram8_run0 : Option (Grid 12) := box26394_7_gram8_run0Rows.map Grid.ofRows
private theorem box26394_7_gram8_run0_eq : (box26394_7_gram4_right.bind (run row26394Orientation.signs 1 0x9084)) = box26394_7_gram8_run0 := by decide +kernel

private theorem box26394_7_gram8_run : box26394_7_gram4_right.bind (run row26394Orientation.signs 1 0x9084) = box26394_7_gram8_run0 :=
  box26394_7_gram8_run0_eq

def box26394_7_gram8 : Tree 12 := .close 1 0x9084
private theorem box26394_7_gram8_checked : box26394_7_gram8.checkToFrom row26394Orientation.signs (fun _ => false) box26394_7_gram4_right = true :=
  Tree.checkToFrom_close_eq box26394_7_gram8_run (by decide +kernel)

def box26394_7_gram4 : Tree 12 := .split 10 0x82979280829792808297804384a7748390838043 4 8 (132525755982219) box26394_7_gram5 box26394_7_gram8
private theorem box26394_7_gram4_checked : box26394_7_gram4.checkToFrom row26394Orientation.signs (fun _ => false) box26394_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box26394_7_gram4_run box26394_7_gram4_left_eq box26394_7_gram4_right_eq box26394_7_gram5_checked box26394_7_gram8_checked

def box26394_7_gram0 : Tree 12 := .split 9 0x92a38273807332107398216073a9a3989043 4 8 (99746616284756) box26394_7_gram1 box26394_7_gram4
private theorem box26394_7_gram0_checked : box26394_7_gram0.checkToFrom row26394Orientation.signs (fun _ => false) box26394_7_start = true :=
  Tree.checkToFrom_split_eq box26394_7_gram0_run box26394_7_gram0_left_eq box26394_7_gram0_right_eq box26394_7_gram1_checked box26394_7_gram4_checked

def box26394_7 : CoherenceTree 12 := .box box26394_7_gram0

theorem box26394_7_checked : box26394_7.withAngles row26394Pattern row26394Orientation.signs row26394Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26394Pattern) (s := row26394Orientation.signs) (cuts := row26394Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box26394_7_gram0)
    box26394_7_start_eq box26394_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
