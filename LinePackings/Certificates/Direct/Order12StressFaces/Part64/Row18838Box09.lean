module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part64.Row18838Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part64.Row18838Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 18838 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box18838_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row18838Pattern row18838Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box18838_9_start : Option (Grid 12) := box18838_9_startRows.map Grid.ofRows
private theorem box18838_9_start_eq : (some (angleStart row18838Pattern row18838Cuts (207112806300908, 207482242207841))) = box18838_9_start := by decide +kernel

private def box18838_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_9_start.bind (run row18838Orientation.signs 18 0x215321303210215321303210215321303210215321303210a38698749263726321533260))).map Grid.toRows)
private def box18838_9_gram0_run0 : Option (Grid 12) := box18838_9_gram0_run0Rows.map Grid.ofRows
private theorem box18838_9_gram0_run0_eq : (box18838_9_start.bind (run row18838Orientation.signs 18 0x215321303210215321303210215321303210215321303210a38698749263726321533260)) = box18838_9_gram0_run0 := by decide +kernel

private theorem box18838_9_gram0_run : box18838_9_start.bind (run row18838Orientation.signs 18 0x215321303210215321303210215321303210215321303210a38698749263726321533260) = box18838_9_gram0_run0 :=
  box18838_9_gram0_run0_eq

private def box18838_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_9_gram0_run0 0 0 8 9 (113417175218204) false).map Grid.toRows)
private def box18838_9_gram0_left : Option (Grid 12) := box18838_9_gram0_leftRows.map Grid.ofRows
private theorem box18838_9_gram0_left_eq : splitChild? row18838Orientation.signs box18838_9_gram0_run0 0 0 8 9 (113417175218204) false = box18838_9_gram0_left := by decide +kernel

private def box18838_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_9_gram0_run0 0 0 8 9 (113417175218204) true).map Grid.toRows)
private def box18838_9_gram0_right : Option (Grid 12) := box18838_9_gram0_rightRows.map Grid.ofRows
private theorem box18838_9_gram0_right_eq : splitChild? row18838Orientation.signs box18838_9_gram0_run0 0 0 8 9 (113417175218204) true = box18838_9_gram0_right := by decide +kernel

private def box18838_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_9_gram0_left.bind (run row18838Orientation.signs 14 0x65322130321021533210a36521303210a26521536532603221303210))).map Grid.toRows)
private def box18838_9_gram1_run0 : Option (Grid 12) := box18838_9_gram1_run0Rows.map Grid.ofRows
private theorem box18838_9_gram1_run0_eq : (box18838_9_gram0_left.bind (run row18838Orientation.signs 14 0x65322130321021533210a36521303210a26521536532603221303210)) = box18838_9_gram1_run0 := by decide +kernel

private theorem box18838_9_gram1_run : box18838_9_gram0_left.bind (run row18838Orientation.signs 14 0x65322130321021533210a36521303210a26521536532603221303210) = box18838_9_gram1_run0 :=
  box18838_9_gram1_run0_eq

private def box18838_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_9_gram1_run0 0 0 7 8 (115545919763295) false).map Grid.toRows)
private def box18838_9_gram1_left : Option (Grid 12) := box18838_9_gram1_leftRows.map Grid.ofRows
private theorem box18838_9_gram1_left_eq : splitChild? row18838Orientation.signs box18838_9_gram1_run0 0 0 7 8 (115545919763295) false = box18838_9_gram1_left := by decide +kernel

private def box18838_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_9_gram1_run0 0 0 7 8 (115545919763295) true).map Grid.toRows)
private def box18838_9_gram1_right : Option (Grid 12) := box18838_9_gram1_rightRows.map Grid.ofRows
private theorem box18838_9_gram1_right_eq : splitChild? row18838Orientation.signs box18838_9_gram1_run0 0 0 7 8 (115545919763295) true = box18838_9_gram1_right := by decide +kernel

private def box18838_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_9_gram1_left.bind (run row18838Orientation.signs 1 0x8173))).map Grid.toRows)
private def box18838_9_gram2_run0 : Option (Grid 12) := box18838_9_gram2_run0Rows.map Grid.ofRows
private theorem box18838_9_gram2_run0_eq : (box18838_9_gram1_left.bind (run row18838Orientation.signs 1 0x8173)) = box18838_9_gram2_run0 := by decide +kernel

private theorem box18838_9_gram2_run : box18838_9_gram1_left.bind (run row18838Orientation.signs 1 0x8173) = box18838_9_gram2_run0 :=
  box18838_9_gram2_run0_eq

private def box18838_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_9_gram2_run0 0 0 8 9 (68367291040059) false).map Grid.toRows)
private def box18838_9_gram2_left : Option (Grid 12) := box18838_9_gram2_leftRows.map Grid.ofRows
private theorem box18838_9_gram2_left_eq : splitChild? row18838Orientation.signs box18838_9_gram2_run0 0 0 8 9 (68367291040059) false = box18838_9_gram2_left := by decide +kernel

private def box18838_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_9_gram2_run0 0 0 8 9 (68367291040059) true).map Grid.toRows)
private def box18838_9_gram2_right : Option (Grid 12) := box18838_9_gram2_rightRows.map Grid.ofRows
private theorem box18838_9_gram2_right_eq : splitChild? row18838Orientation.signs box18838_9_gram2_run0 0 0 8 9 (68367291040059) true = box18838_9_gram2_right := by decide +kernel

private def box18838_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_9_gram2_left.bind (run row18838Orientation.signs 5 0x64989864649898646498))).map Grid.toRows)
private def box18838_9_gram3_run0 : Option (Grid 12) := box18838_9_gram3_run0Rows.map Grid.ofRows
private theorem box18838_9_gram3_run0_eq : (box18838_9_gram2_left.bind (run row18838Orientation.signs 5 0x64989864649898646498)) = box18838_9_gram3_run0 := by decide +kernel

private theorem box18838_9_gram3_run : box18838_9_gram2_left.bind (run row18838Orientation.signs 5 0x64989864649898646498) = box18838_9_gram3_run0 :=
  box18838_9_gram3_run0_eq

def box18838_9_gram3 : Tree 12 := .close 5 0x64989864649898646498
private theorem box18838_9_gram3_checked : box18838_9_gram3.checkToFrom row18838Orientation.signs (fun _ => false) box18838_9_gram2_left = true :=
  Tree.checkToFrom_close_eq box18838_9_gram3_run (by decide +kernel)

private theorem box18838_9_gram4_run : box18838_9_gram2_right.bind (run row18838Orientation.signs 0 0x0) = box18838_9_gram2_right :=
  run_from_zero row18838Orientation.signs 0 box18838_9_gram2_right

private def box18838_9_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_9_gram2_right 0 0 7 8 (71560407857695) false).map Grid.toRows)
private def box18838_9_gram4_left : Option (Grid 12) := box18838_9_gram4_leftRows.map Grid.ofRows
private theorem box18838_9_gram4_left_eq : splitChild? row18838Orientation.signs box18838_9_gram2_right 0 0 7 8 (71560407857695) false = box18838_9_gram4_left := by decide +kernel

private def box18838_9_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_9_gram2_right 0 0 7 8 (71560407857695) true).map Grid.toRows)
private def box18838_9_gram4_right : Option (Grid 12) := box18838_9_gram4_rightRows.map Grid.ofRows
private theorem box18838_9_gram4_right_eq : splitChild? row18838Orientation.signs box18838_9_gram2_right 0 0 7 8 (71560407857695) true = box18838_9_gram4_right := by decide +kernel

private def box18838_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_9_gram4_left.bind (run row18838Orientation.signs 6 0x819791879184718481748173))).map Grid.toRows)
private def box18838_9_gram5_run0 : Option (Grid 12) := box18838_9_gram5_run0Rows.map Grid.ofRows
private theorem box18838_9_gram5_run0_eq : (box18838_9_gram4_left.bind (run row18838Orientation.signs 6 0x819791879184718481748173)) = box18838_9_gram5_run0 := by decide +kernel

private theorem box18838_9_gram5_run : box18838_9_gram4_left.bind (run row18838Orientation.signs 6 0x819791879184718481748173) = box18838_9_gram5_run0 :=
  box18838_9_gram5_run0_eq

def box18838_9_gram5 : Tree 12 := .close 6 0x819791879184718481748173
private theorem box18838_9_gram5_checked : box18838_9_gram5.checkToFrom row18838Orientation.signs (fun _ => false) box18838_9_gram4_left = true :=
  Tree.checkToFrom_close_eq box18838_9_gram5_run (by decide +kernel)

private def box18838_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_9_gram4_right.bind (run row18838Orientation.signs 1 0xb387))).map Grid.toRows)
private def box18838_9_gram6_run0 : Option (Grid 12) := box18838_9_gram6_run0Rows.map Grid.ofRows
private theorem box18838_9_gram6_run0_eq : (box18838_9_gram4_right.bind (run row18838Orientation.signs 1 0xb387)) = box18838_9_gram6_run0 := by decide +kernel

private theorem box18838_9_gram6_run : box18838_9_gram4_right.bind (run row18838Orientation.signs 1 0xb387) = box18838_9_gram6_run0 :=
  box18838_9_gram6_run0_eq

private def box18838_9_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_9_gram6_run0 0 0 8 9 (90892233129131) false).map Grid.toRows)
private def box18838_9_gram6_left : Option (Grid 12) := box18838_9_gram6_leftRows.map Grid.ofRows
private theorem box18838_9_gram6_left_eq : splitChild? row18838Orientation.signs box18838_9_gram6_run0 0 0 8 9 (90892233129131) false = box18838_9_gram6_left := by decide +kernel

private def box18838_9_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_9_gram6_run0 0 0 8 9 (90892233129131) true).map Grid.toRows)
private def box18838_9_gram6_right : Option (Grid 12) := box18838_9_gram6_rightRows.map Grid.ofRows
private theorem box18838_9_gram6_right_eq : splitChild? row18838Orientation.signs box18838_9_gram6_run0 0 0 8 9 (90892233129131) true = box18838_9_gram6_right := by decide +kernel

private def box18838_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_9_gram6_left.bind (run row18838Orientation.signs 5 0x61326120618460846498))).map Grid.toRows)
private def box18838_9_gram7_run0 : Option (Grid 12) := box18838_9_gram7_run0Rows.map Grid.ofRows
private theorem box18838_9_gram7_run0_eq : (box18838_9_gram6_left.bind (run row18838Orientation.signs 5 0x61326120618460846498)) = box18838_9_gram7_run0 := by decide +kernel

private theorem box18838_9_gram7_run : box18838_9_gram6_left.bind (run row18838Orientation.signs 5 0x61326120618460846498) = box18838_9_gram7_run0 :=
  box18838_9_gram7_run0_eq

private def box18838_9_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_9_gram7_run0 0 0 7 8 (93553163810495) false).map Grid.toRows)
private def box18838_9_gram7_left : Option (Grid 12) := box18838_9_gram7_leftRows.map Grid.ofRows
private theorem box18838_9_gram7_left_eq : splitChild? row18838Orientation.signs box18838_9_gram7_run0 0 0 7 8 (93553163810495) false = box18838_9_gram7_left := by decide +kernel

private def box18838_9_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_9_gram7_run0 0 0 7 8 (93553163810495) true).map Grid.toRows)
private def box18838_9_gram7_right : Option (Grid 12) := box18838_9_gram7_rightRows.map Grid.ofRows
private theorem box18838_9_gram7_right_eq : splitChild? row18838Orientation.signs box18838_9_gram7_run0 0 0 7 8 (93553163810495) true = box18838_9_gram7_right := by decide +kernel

private def box18838_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_9_gram7_left.bind (run row18838Orientation.signs 7 0x6321213032102163618481748173))).map Grid.toRows)
private def box18838_9_gram8_run0 : Option (Grid 12) := box18838_9_gram8_run0Rows.map Grid.ofRows
private theorem box18838_9_gram8_run0_eq : (box18838_9_gram7_left.bind (run row18838Orientation.signs 7 0x6321213032102163618481748173)) = box18838_9_gram8_run0 := by decide +kernel

private theorem box18838_9_gram8_run : box18838_9_gram7_left.bind (run row18838Orientation.signs 7 0x6321213032102163618481748173) = box18838_9_gram8_run0 :=
  box18838_9_gram8_run0_eq

def box18838_9_gram8 : Tree 12 := .close 7 0x6321213032102163618481748173
private theorem box18838_9_gram8_checked : box18838_9_gram8.checkToFrom row18838Orientation.signs (fun _ => false) box18838_9_gram7_left = true :=
  Tree.checkToFrom_close_eq box18838_9_gram8_run (by decide +kernel)

private def box18838_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_9_gram7_right.bind (run row18838Orientation.signs 12 0x9563a253b2a5a365b563a263a8b7a3b7b6a8a79843b7b387))).map Grid.toRows)
private def box18838_9_gram9_run0 : Option (Grid 12) := box18838_9_gram9_run0Rows.map Grid.ofRows
private theorem box18838_9_gram9_run0_eq : (box18838_9_gram7_right.bind (run row18838Orientation.signs 12 0x9563a253b2a5a365b563a263a8b7a3b7b6a8a79843b7b387)) = box18838_9_gram9_run0 := by decide +kernel

private theorem box18838_9_gram9_run : box18838_9_gram7_right.bind (run row18838Orientation.signs 12 0x9563a253b2a5a365b563a263a8b7a3b7b6a8a79843b7b387) = box18838_9_gram9_run0 :=
  box18838_9_gram9_run0_eq

private def box18838_9_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_9_gram9_run0 0 0 8 9 (79629762084595) false).map Grid.toRows)
private def box18838_9_gram9_left : Option (Grid 12) := box18838_9_gram9_leftRows.map Grid.ofRows
private theorem box18838_9_gram9_left_eq : splitChild? row18838Orientation.signs box18838_9_gram9_run0 0 0 8 9 (79629762084595) false = box18838_9_gram9_left := by decide +kernel

private def box18838_9_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_9_gram9_run0 0 0 8 9 (79629762084595) true).map Grid.toRows)
private def box18838_9_gram9_right : Option (Grid 12) := box18838_9_gram9_rightRows.map Grid.ofRows
private theorem box18838_9_gram9_right_eq : splitChild? row18838Orientation.signs box18838_9_gram9_run0 0 0 8 9 (79629762084595) true = box18838_9_gram9_right := by decide +kernel

private def box18838_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_9_gram9_left.bind (run row18838Orientation.signs 3 0xa16361846498))).map Grid.toRows)
private def box18838_9_gram10_run0 : Option (Grid 12) := box18838_9_gram10_run0Rows.map Grid.ofRows
private theorem box18838_9_gram10_run0_eq : (box18838_9_gram9_left.bind (run row18838Orientation.signs 3 0xa16361846498)) = box18838_9_gram10_run0 := by decide +kernel

private theorem box18838_9_gram10_run : box18838_9_gram9_left.bind (run row18838Orientation.signs 3 0xa16361846498) = box18838_9_gram10_run0 :=
  box18838_9_gram10_run0_eq

private def box18838_9_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_9_gram10_run0 0 0 7 8 (104549541786895) false).map Grid.toRows)
private def box18838_9_gram10_left : Option (Grid 12) := box18838_9_gram10_leftRows.map Grid.ofRows
private theorem box18838_9_gram10_left_eq : splitChild? row18838Orientation.signs box18838_9_gram10_run0 0 0 7 8 (104549541786895) false = box18838_9_gram10_left := by decide +kernel

private def box18838_9_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_9_gram10_run0 0 0 7 8 (104549541786895) true).map Grid.toRows)
private def box18838_9_gram10_right : Option (Grid 12) := box18838_9_gram10_rightRows.map Grid.ofRows
private theorem box18838_9_gram10_right_eq : splitChild? row18838Orientation.signs box18838_9_gram10_run0 0 0 7 8 (104549541786895) true = box18838_9_gram10_right := by decide +kernel

private def box18838_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_9_gram10_left.bind (run row18838Orientation.signs 32 0x2198819791a68296a19681969286a165916591846184817495a365a392a382a3a653a253653261329361213032107498a8b7a3b7b387918721a6a1659184618481748173))).map Grid.toRows)
private def box18838_9_gram11_run0 : Option (Grid 12) := box18838_9_gram11_run0Rows.map Grid.ofRows
private theorem box18838_9_gram11_run0_eq : (box18838_9_gram10_left.bind (run row18838Orientation.signs 32 0x2198819791a68296a19681969286a165916591846184817495a365a392a382a3a653a253653261329361213032107498a8b7a3b7b387918721a6a1659184618481748173)) = box18838_9_gram11_run0 := by decide +kernel

private def box18838_9_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_9_gram11_run0.bind (run row18838Orientation.signs 2 0x21988197))).map Grid.toRows)
private def box18838_9_gram11_run32 : Option (Grid 12) := box18838_9_gram11_run32Rows.map Grid.ofRows
private theorem box18838_9_gram11_run32_eq : (box18838_9_gram11_run0.bind (run row18838Orientation.signs 2 0x21988197)) = box18838_9_gram11_run32 := by decide +kernel

private theorem box18838_9_gram11_run : box18838_9_gram10_left.bind (run row18838Orientation.signs 34 0x2198819791a68296a19681969286a165916591846184817495a365a392a382a3a653a253653261329361213032107498a8b7a3b7b387918721a6a1659184618481748173) = box18838_9_gram11_run32 :=
  run_from_eq row18838Orientation.signs 32 2 0x2198819791a68296a19681969286a165916591846184817495a365a392a382a3a653a253653261329361213032107498a8b7a3b7b387918721a6a1659184618481748173 box18838_9_gram11_run0_eq (box18838_9_gram11_run32_eq)

def box18838_9_gram11 : Tree 12 := .close 34 0x2198819791a68296a19681969286a165916591846184817495a365a392a382a3a653a253653261329361213032107498a8b7a3b7b387918721a6a1659184618481748173
private theorem box18838_9_gram11_checked : box18838_9_gram11.checkToFrom row18838Orientation.signs (fun _ => false) box18838_9_gram10_left = true :=
  Tree.checkToFrom_close_eq box18838_9_gram11_run (by decide +kernel)

private def box18838_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_9_gram10_right.bind (run row18838Orientation.signs 21 0x321032a993a8a8b7a3b721a69286a165a7b365a392a382a3a263a163a653a253a8b7a3b7b3879387a783))).map Grid.toRows)
private def box18838_9_gram12_run0 : Option (Grid 12) := box18838_9_gram12_run0Rows.map Grid.ofRows
private theorem box18838_9_gram12_run0_eq : (box18838_9_gram10_right.bind (run row18838Orientation.signs 21 0x321032a993a8a8b7a3b721a69286a165a7b365a392a382a3a263a163a653a253a8b7a3b7b3879387a783)) = box18838_9_gram12_run0 := by decide +kernel

private theorem box18838_9_gram12_run : box18838_9_gram10_right.bind (run row18838Orientation.signs 21 0x321032a993a8a8b7a3b721a69286a165a7b365a392a382a3a263a163a653a253a8b7a3b7b3879387a783) = box18838_9_gram12_run0 :=
  box18838_9_gram12_run0_eq

def box18838_9_gram12 : Tree 12 := .close 21 0x321032a993a8a8b7a3b721a69286a165a7b365a392a382a3a263a163a653a253a8b7a3b7b3879387a783
private theorem box18838_9_gram12_checked : box18838_9_gram12.checkToFrom row18838Orientation.signs (fun _ => false) box18838_9_gram10_right = true :=
  Tree.checkToFrom_close_eq box18838_9_gram12_run (by decide +kernel)

def box18838_9_gram10 : Tree 12 := .split 3 0xa16361846498 7 8 (104549541786895) box18838_9_gram11 box18838_9_gram12
private theorem box18838_9_gram10_checked : box18838_9_gram10.checkToFrom row18838Orientation.signs (fun _ => false) box18838_9_gram9_left = true :=
  Tree.checkToFrom_split_eq box18838_9_gram10_run box18838_9_gram10_left_eq box18838_9_gram10_right_eq box18838_9_gram11_checked box18838_9_gram12_checked

private def box18838_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_9_gram9_right.bind (run row18838Orientation.signs 32 0x604260324271724172402130321074a972a8a4988296428672b4a8946084217492a382a37183b24381437042a4324231403143212130321072a8729882964296928692a382a32163a25393a8a8b7a3b76174a798769864984398))).map Grid.toRows)
private def box18838_9_gram13_run0 : Option (Grid 12) := box18838_9_gram13_run0Rows.map Grid.ofRows
private theorem box18838_9_gram13_run0_eq : (box18838_9_gram9_right.bind (run row18838Orientation.signs 32 0x604260324271724172402130321074a972a8a4988296428672b4a8946084217492a382a37183b24381437042a4324231403143212130321072a8729882964296928692a382a32163a25393a8a8b7a3b76174a798769864984398)) = box18838_9_gram13_run0 := by decide +kernel

private def box18838_9_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_9_gram13_run0.bind (run row18838Orientation.signs 13 0x604260324271724172402130321074a972a8a4988296428672b4))).map Grid.toRows)
private def box18838_9_gram13_run32 : Option (Grid 12) := box18838_9_gram13_run32Rows.map Grid.ofRows
private theorem box18838_9_gram13_run32_eq : (box18838_9_gram13_run0.bind (run row18838Orientation.signs 13 0x604260324271724172402130321074a972a8a4988296428672b4)) = box18838_9_gram13_run32 := by decide +kernel

private theorem box18838_9_gram13_run : box18838_9_gram9_right.bind (run row18838Orientation.signs 45 0x604260324271724172402130321074a972a8a4988296428672b4a8946084217492a382a37183b24381437042a4324231403143212130321072a8729882964296928692a382a32163a25393a8a8b7a3b76174a798769864984398) = box18838_9_gram13_run32 :=
  run_from_eq row18838Orientation.signs 32 13 0x604260324271724172402130321074a972a8a4988296428672b4a8946084217492a382a37183b24381437042a4324231403143212130321072a8729882964296928692a382a32163a25393a8a8b7a3b76174a798769864984398 box18838_9_gram13_run0_eq (box18838_9_gram13_run32_eq)

def box18838_9_gram13 : Tree 12 := .close 45 0x604260324271724172402130321074a972a8a4988296428672b4a8946084217492a382a37183b24381437042a4324231403143212130321072a8729882964296928692a382a32163a25393a8a8b7a3b76174a798769864984398
private theorem box18838_9_gram13_checked : box18838_9_gram13.checkToFrom row18838Orientation.signs (fun _ => false) box18838_9_gram9_right = true :=
  Tree.checkToFrom_close_eq box18838_9_gram13_run (by decide +kernel)

def box18838_9_gram9 : Tree 12 := .split 12 0x9563a253b2a5a365b563a263a8b7a3b7b6a8a79843b7b387 8 9 (79629762084595) box18838_9_gram10 box18838_9_gram13
private theorem box18838_9_gram9_checked : box18838_9_gram9.checkToFrom row18838Orientation.signs (fun _ => false) box18838_9_gram7_right = true :=
  Tree.checkToFrom_split_eq box18838_9_gram9_run box18838_9_gram9_left_eq box18838_9_gram9_right_eq box18838_9_gram10_checked box18838_9_gram13_checked

def box18838_9_gram7 : Tree 12 := .split 5 0x61326120618460846498 7 8 (93553163810495) box18838_9_gram8 box18838_9_gram9
private theorem box18838_9_gram7_checked : box18838_9_gram7.checkToFrom row18838Orientation.signs (fun _ => false) box18838_9_gram6_left = true :=
  Tree.checkToFrom_split_eq box18838_9_gram7_run box18838_9_gram7_left_eq box18838_9_gram7_right_eq box18838_9_gram8_checked box18838_9_gram9_checked

private def box18838_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_9_gram6_right.bind (run row18838Orientation.signs 32 0x726172312130321071a972a8a1659184617482a3a26372632163a2536532a891769121303210a1978196a165918461742163769181966174613276916120a3b761846084a7987698649882969184))).map Grid.toRows)
private def box18838_9_gram14_run0 : Option (Grid 12) := box18838_9_gram14_run0Rows.map Grid.ofRows
private theorem box18838_9_gram14_run0_eq : (box18838_9_gram6_right.bind (run row18838Orientation.signs 32 0x726172312130321071a972a8a1659184617482a3a26372632163a2536532a891769121303210a1978196a165918461742163769181966174613276916120a3b761846084a7987698649882969184)) = box18838_9_gram14_run0 := by decide +kernel

private def box18838_9_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_9_gram14_run0.bind (run row18838Orientation.signs 7 0x726172312130321071a972a8a165))).map Grid.toRows)
private def box18838_9_gram14_run32 : Option (Grid 12) := box18838_9_gram14_run32Rows.map Grid.ofRows
private theorem box18838_9_gram14_run32_eq : (box18838_9_gram14_run0.bind (run row18838Orientation.signs 7 0x726172312130321071a972a8a165)) = box18838_9_gram14_run32 := by decide +kernel

private theorem box18838_9_gram14_run : box18838_9_gram6_right.bind (run row18838Orientation.signs 39 0x726172312130321071a972a8a1659184617482a3a26372632163a2536532a891769121303210a1978196a165918461742163769181966174613276916120a3b761846084a7987698649882969184) = box18838_9_gram14_run32 :=
  run_from_eq row18838Orientation.signs 32 7 0x726172312130321071a972a8a1659184617482a3a26372632163a2536532a891769121303210a1978196a165918461742163769181966174613276916120a3b761846084a7987698649882969184 box18838_9_gram14_run0_eq (box18838_9_gram14_run32_eq)

def box18838_9_gram14 : Tree 12 := .close 39 0x726172312130321071a972a8a1659184617482a3a26372632163a2536532a891769121303210a1978196a165918461742163769181966174613276916120a3b761846084a7987698649882969184
private theorem box18838_9_gram14_checked : box18838_9_gram14.checkToFrom row18838Orientation.signs (fun _ => false) box18838_9_gram6_right = true :=
  Tree.checkToFrom_close_eq box18838_9_gram14_run (by decide +kernel)

def box18838_9_gram6 : Tree 12 := .split 1 0xb387 8 9 (90892233129131) box18838_9_gram7 box18838_9_gram14
private theorem box18838_9_gram6_checked : box18838_9_gram6.checkToFrom row18838Orientation.signs (fun _ => false) box18838_9_gram4_right = true :=
  Tree.checkToFrom_split_eq box18838_9_gram6_run box18838_9_gram6_left_eq box18838_9_gram6_right_eq box18838_9_gram7_checked box18838_9_gram14_checked

def box18838_9_gram4 : Tree 12 := .split 0 0x0 7 8 (71560407857695) box18838_9_gram5 box18838_9_gram6
private theorem box18838_9_gram4_checked : box18838_9_gram4.checkToFrom row18838Orientation.signs (fun _ => false) box18838_9_gram2_right = true :=
  Tree.checkToFrom_split_eq box18838_9_gram4_run box18838_9_gram4_left_eq box18838_9_gram4_right_eq box18838_9_gram5_checked box18838_9_gram6_checked

def box18838_9_gram2 : Tree 12 := .split 1 0x8173 8 9 (68367291040059) box18838_9_gram3 box18838_9_gram4
private theorem box18838_9_gram2_checked : box18838_9_gram2.checkToFrom row18838Orientation.signs (fun _ => false) box18838_9_gram1_left = true :=
  Tree.checkToFrom_split_eq box18838_9_gram2_run box18838_9_gram2_left_eq box18838_9_gram2_right_eq box18838_9_gram3_checked box18838_9_gram4_checked

private theorem box18838_9_gram15_run : box18838_9_gram1_right.bind (run row18838Orientation.signs 0 0x0) = box18838_9_gram1_right :=
  run_from_zero row18838Orientation.signs 0 box18838_9_gram1_right

private def box18838_9_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_9_gram1_right 0 0 8 9 (68367291040059) false).map Grid.toRows)
private def box18838_9_gram15_left : Option (Grid 12) := box18838_9_gram15_leftRows.map Grid.ofRows
private theorem box18838_9_gram15_left_eq : splitChild? row18838Orientation.signs box18838_9_gram1_right 0 0 8 9 (68367291040059) false = box18838_9_gram15_left := by decide +kernel

private def box18838_9_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_9_gram1_right 0 0 8 9 (68367291040059) true).map Grid.toRows)
private def box18838_9_gram15_right : Option (Grid 12) := box18838_9_gram15_rightRows.map Grid.ofRows
private theorem box18838_9_gram15_right_eq : splitChild? row18838Orientation.signs box18838_9_gram1_right 0 0 8 9 (68367291040059) true = box18838_9_gram15_right := by decide +kernel

private def box18838_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_9_gram15_left.bind (run row18838Orientation.signs 5 0x64989864649898646498))).map Grid.toRows)
private def box18838_9_gram16_run0 : Option (Grid 12) := box18838_9_gram16_run0Rows.map Grid.ofRows
private theorem box18838_9_gram16_run0_eq : (box18838_9_gram15_left.bind (run row18838Orientation.signs 5 0x64989864649898646498)) = box18838_9_gram16_run0 := by decide +kernel

private theorem box18838_9_gram16_run : box18838_9_gram15_left.bind (run row18838Orientation.signs 5 0x64989864649898646498) = box18838_9_gram16_run0 :=
  box18838_9_gram16_run0_eq

def box18838_9_gram16 : Tree 12 := .close 5 0x64989864649898646498
private theorem box18838_9_gram16_checked : box18838_9_gram16.checkToFrom row18838Orientation.signs (fun _ => false) box18838_9_gram15_left = true :=
  Tree.checkToFrom_close_eq box18838_9_gram16_run (by decide +kernel)

private def box18838_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_9_gram15_right.bind (run row18838Orientation.signs 1 0xa798))).map Grid.toRows)
private def box18838_9_gram17_run0 : Option (Grid 12) := box18838_9_gram17_run0Rows.map Grid.ofRows
private theorem box18838_9_gram17_run0_eq : (box18838_9_gram15_right.bind (run row18838Orientation.signs 1 0xa798)) = box18838_9_gram17_run0 := by decide +kernel

private theorem box18838_9_gram17_run : box18838_9_gram15_right.bind (run row18838Orientation.signs 1 0xa798) = box18838_9_gram17_run0 :=
  box18838_9_gram17_run0_eq

private def box18838_9_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_9_gram17_run0 0 0 7 8 (159531431668894) false).map Grid.toRows)
private def box18838_9_gram17_left : Option (Grid 12) := box18838_9_gram17_leftRows.map Grid.ofRows
private theorem box18838_9_gram17_left_eq : splitChild? row18838Orientation.signs box18838_9_gram17_run0 0 0 7 8 (159531431668894) false = box18838_9_gram17_left := by decide +kernel

private def box18838_9_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_9_gram17_run0 0 0 7 8 (159531431668894) true).map Grid.toRows)
private def box18838_9_gram17_right : Option (Grid 12) := box18838_9_gram17_rightRows.map Grid.ofRows
private theorem box18838_9_gram17_right_eq : splitChild? row18838Orientation.signs box18838_9_gram17_run0 0 0 7 8 (159531431668894) true = box18838_9_gram17_right := by decide +kernel

private theorem box18838_9_gram18_run : box18838_9_gram17_left.bind (run row18838Orientation.signs 0 0x0) = box18838_9_gram17_left :=
  run_from_zero row18838Orientation.signs 0 box18838_9_gram17_left

private def box18838_9_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_9_gram17_left 0 0 8 9 (90892233129131) false).map Grid.toRows)
private def box18838_9_gram18_left : Option (Grid 12) := box18838_9_gram18_leftRows.map Grid.ofRows
private theorem box18838_9_gram18_left_eq : splitChild? row18838Orientation.signs box18838_9_gram17_left 0 0 8 9 (90892233129131) false = box18838_9_gram18_left := by decide +kernel

private def box18838_9_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_9_gram17_left 0 0 8 9 (90892233129131) true).map Grid.toRows)
private def box18838_9_gram18_right : Option (Grid 12) := box18838_9_gram18_rightRows.map Grid.ofRows
private theorem box18838_9_gram18_right_eq : splitChild? row18838Orientation.signs box18838_9_gram17_left 0 0 8 9 (90892233129131) true = box18838_9_gram18_right := by decide +kernel

private theorem box18838_9_gram19_run : box18838_9_gram18_left.bind (run row18838Orientation.signs 0 0x0) = box18838_9_gram18_left :=
  run_from_zero row18838Orientation.signs 0 box18838_9_gram18_left

private def box18838_9_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_9_gram18_left 0 0 7 8 (137538675716094) false).map Grid.toRows)
private def box18838_9_gram19_left : Option (Grid 12) := box18838_9_gram19_leftRows.map Grid.ofRows
private theorem box18838_9_gram19_left_eq : splitChild? row18838Orientation.signs box18838_9_gram18_left 0 0 7 8 (137538675716094) false = box18838_9_gram19_left := by decide +kernel

private def box18838_9_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_9_gram18_left 0 0 7 8 (137538675716094) true).map Grid.toRows)
private def box18838_9_gram19_right : Option (Grid 12) := box18838_9_gram19_rightRows.map Grid.ofRows
private theorem box18838_9_gram19_right_eq : splitChild? row18838Orientation.signs box18838_9_gram18_left 0 0 7 8 (137538675716094) true = box18838_9_gram19_right := by decide +kernel

private def box18838_9_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_9_gram19_left.bind (run row18838Orientation.signs 8 0x32a9928682a3a25393a8a8b7a3b7b387))).map Grid.toRows)
private def box18838_9_gram20_run0 : Option (Grid 12) := box18838_9_gram20_run0Rows.map Grid.ofRows
private theorem box18838_9_gram20_run0_eq : (box18838_9_gram19_left.bind (run row18838Orientation.signs 8 0x32a9928682a3a25393a8a8b7a3b7b387)) = box18838_9_gram20_run0 := by decide +kernel

private theorem box18838_9_gram20_run : box18838_9_gram19_left.bind (run row18838Orientation.signs 8 0x32a9928682a3a25393a8a8b7a3b7b387) = box18838_9_gram20_run0 :=
  box18838_9_gram20_run0_eq

def box18838_9_gram20 : Tree 12 := .close 8 0x32a9928682a3a25393a8a8b7a3b7b387
private theorem box18838_9_gram20_checked : box18838_9_gram20.checkToFrom row18838Orientation.signs (fun _ => false) box18838_9_gram19_left = true :=
  Tree.checkToFrom_close_eq box18838_9_gram20_run (by decide +kernel)

private def box18838_9_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_9_gram19_right.bind (run row18838Orientation.signs 1 0x9087))).map Grid.toRows)
private def box18838_9_gram21_run0 : Option (Grid 12) := box18838_9_gram21_run0Rows.map Grid.ofRows
private theorem box18838_9_gram21_run0_eq : (box18838_9_gram19_right.bind (run row18838Orientation.signs 1 0x9087)) = box18838_9_gram21_run0 := by decide +kernel

private theorem box18838_9_gram21_run : box18838_9_gram19_right.bind (run row18838Orientation.signs 1 0x9087) = box18838_9_gram21_run0 :=
  box18838_9_gram21_run0_eq

def box18838_9_gram21 : Tree 12 := .close 1 0x9087
private theorem box18838_9_gram21_checked : box18838_9_gram21.checkToFrom row18838Orientation.signs (fun _ => false) box18838_9_gram19_right = true :=
  Tree.checkToFrom_close_eq box18838_9_gram21_run (by decide +kernel)

def box18838_9_gram19 : Tree 12 := .split 0 0x0 7 8 (137538675716094) box18838_9_gram20 box18838_9_gram21
private theorem box18838_9_gram19_checked : box18838_9_gram19.checkToFrom row18838Orientation.signs (fun _ => false) box18838_9_gram18_left = true :=
  Tree.checkToFrom_split_eq box18838_9_gram19_run box18838_9_gram19_left_eq box18838_9_gram19_right_eq box18838_9_gram20_checked box18838_9_gram21_checked

private def box18838_9_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_9_gram18_right.bind (run row18838Orientation.signs 1 0x9087))).map Grid.toRows)
private def box18838_9_gram22_run0 : Option (Grid 12) := box18838_9_gram22_run0Rows.map Grid.ofRows
private theorem box18838_9_gram22_run0_eq : (box18838_9_gram18_right.bind (run row18838Orientation.signs 1 0x9087)) = box18838_9_gram22_run0 := by decide +kernel

private theorem box18838_9_gram22_run : box18838_9_gram18_right.bind (run row18838Orientation.signs 1 0x9087) = box18838_9_gram22_run0 :=
  box18838_9_gram22_run0_eq

def box18838_9_gram22 : Tree 12 := .close 1 0x9087
private theorem box18838_9_gram22_checked : box18838_9_gram22.checkToFrom row18838Orientation.signs (fun _ => false) box18838_9_gram18_right = true :=
  Tree.checkToFrom_close_eq box18838_9_gram22_run (by decide +kernel)

def box18838_9_gram18 : Tree 12 := .split 0 0x0 8 9 (90892233129131) box18838_9_gram19 box18838_9_gram22
private theorem box18838_9_gram18_checked : box18838_9_gram18.checkToFrom row18838Orientation.signs (fun _ => false) box18838_9_gram17_left = true :=
  Tree.checkToFrom_split_eq box18838_9_gram18_run box18838_9_gram18_left_eq box18838_9_gram18_right_eq box18838_9_gram19_checked box18838_9_gram22_checked

private def box18838_9_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_9_gram17_right.bind (run row18838Orientation.signs 2 0x98767684))).map Grid.toRows)
private def box18838_9_gram23_run0 : Option (Grid 12) := box18838_9_gram23_run0Rows.map Grid.ofRows
private theorem box18838_9_gram23_run0_eq : (box18838_9_gram17_right.bind (run row18838Orientation.signs 2 0x98767684)) = box18838_9_gram23_run0 := by decide +kernel

private theorem box18838_9_gram23_run : box18838_9_gram17_right.bind (run row18838Orientation.signs 2 0x98767684) = box18838_9_gram23_run0 :=
  box18838_9_gram23_run0_eq

def box18838_9_gram23 : Tree 12 := .close 2 0x98767684
private theorem box18838_9_gram23_checked : box18838_9_gram23.checkToFrom row18838Orientation.signs (fun _ => false) box18838_9_gram17_right = true :=
  Tree.checkToFrom_close_eq box18838_9_gram23_run (by decide +kernel)

def box18838_9_gram17 : Tree 12 := .split 1 0xa798 7 8 (159531431668894) box18838_9_gram18 box18838_9_gram23
private theorem box18838_9_gram17_checked : box18838_9_gram17.checkToFrom row18838Orientation.signs (fun _ => false) box18838_9_gram15_right = true :=
  Tree.checkToFrom_split_eq box18838_9_gram17_run box18838_9_gram17_left_eq box18838_9_gram17_right_eq box18838_9_gram18_checked box18838_9_gram23_checked

def box18838_9_gram15 : Tree 12 := .split 0 0x0 8 9 (68367291040059) box18838_9_gram16 box18838_9_gram17
private theorem box18838_9_gram15_checked : box18838_9_gram15.checkToFrom row18838Orientation.signs (fun _ => false) box18838_9_gram1_right = true :=
  Tree.checkToFrom_split_eq box18838_9_gram15_run box18838_9_gram15_left_eq box18838_9_gram15_right_eq box18838_9_gram16_checked box18838_9_gram17_checked

def box18838_9_gram1 : Tree 12 := .split 14 0x65322130321021533210a36521303210a26521536532603221303210 7 8 (115545919763295) box18838_9_gram2 box18838_9_gram15
private theorem box18838_9_gram1_checked : box18838_9_gram1.checkToFrom row18838Orientation.signs (fun _ => false) box18838_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box18838_9_gram1_run box18838_9_gram1_left_eq box18838_9_gram1_right_eq box18838_9_gram2_checked box18838_9_gram15_checked

private def box18838_9_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_9_gram0_right.bind (run row18838Orientation.signs 32 0xa273a25372913291729092302130321093a872a8a398a39782969286918498a382a3a8938193923021309320321093a89286908498a382a3a893a25321533210a3b7a265215321303210a798b398a398938687949083215321303210))).map Grid.toRows)
private def box18838_9_gram24_run0 : Option (Grid 12) := box18838_9_gram24_run0Rows.map Grid.ofRows
private theorem box18838_9_gram24_run0_eq : (box18838_9_gram0_right.bind (run row18838Orientation.signs 32 0xa273a25372913291729092302130321093a872a8a398a39782969286918498a382a3a8938193923021309320321093a89286908498a382a3a893a25321533210a3b7a265215321303210a798b398a398938687949083215321303210)) = box18838_9_gram24_run0 := by decide +kernel

private def box18838_9_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_9_gram24_run0.bind (run row18838Orientation.signs 14 0xa273a25372913291729092302130321093a872a8a398a39782969286))).map Grid.toRows)
private def box18838_9_gram24_run32 : Option (Grid 12) := box18838_9_gram24_run32Rows.map Grid.ofRows
private theorem box18838_9_gram24_run32_eq : (box18838_9_gram24_run0.bind (run row18838Orientation.signs 14 0xa273a25372913291729092302130321093a872a8a398a39782969286)) = box18838_9_gram24_run32 := by decide +kernel

private theorem box18838_9_gram24_run : box18838_9_gram0_right.bind (run row18838Orientation.signs 46 0xa273a25372913291729092302130321093a872a8a398a39782969286918498a382a3a8938193923021309320321093a89286908498a382a3a893a25321533210a3b7a265215321303210a798b398a398938687949083215321303210) = box18838_9_gram24_run32 :=
  run_from_eq row18838Orientation.signs 32 14 0xa273a25372913291729092302130321093a872a8a398a39782969286918498a382a3a8938193923021309320321093a89286908498a382a3a893a25321533210a3b7a265215321303210a798b398a398938687949083215321303210 box18838_9_gram24_run0_eq (box18838_9_gram24_run32_eq)

def box18838_9_gram24 : Tree 12 := .close 46 0xa273a25372913291729092302130321093a872a8a398a39782969286918498a382a3a8938193923021309320321093a89286908498a382a3a893a25321533210a3b7a265215321303210a798b398a398938687949083215321303210
private theorem box18838_9_gram24_checked : box18838_9_gram24.checkToFrom row18838Orientation.signs (fun _ => false) box18838_9_gram0_right = true :=
  Tree.checkToFrom_close_eq box18838_9_gram24_run (by decide +kernel)

def box18838_9_gram0 : Tree 12 := .split 18 0x215321303210215321303210215321303210215321303210a38698749263726321533260 8 9 (113417175218204) box18838_9_gram1 box18838_9_gram24
private theorem box18838_9_gram0_checked : box18838_9_gram0.checkToFrom row18838Orientation.signs (fun _ => false) box18838_9_start = true :=
  Tree.checkToFrom_split_eq box18838_9_gram0_run box18838_9_gram0_left_eq box18838_9_gram0_right_eq box18838_9_gram1_checked box18838_9_gram24_checked

def box18838_9 : CoherenceTree 12 := .box box18838_9_gram0

theorem box18838_9_checked : box18838_9.withAngles row18838Pattern row18838Orientation.signs row18838Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row18838Pattern) (s := row18838Orientation.signs) (cuts := row18838Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box18838_9_gram0)
    box18838_9_start_eq box18838_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
