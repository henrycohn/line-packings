module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part64.Row18838Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part64.Row18838Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 18838 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box18838_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row18838Pattern row18838Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box18838_12_start : Option (Grid 12) := box18838_12_startRows.map Grid.ofRows
private theorem box18838_12_start_eq : (some (angleStart row18838Pattern row18838Cuts (208221114021707, 208590549928640))) = box18838_12_start := by decide +kernel

private def box18838_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_12_start.bind (run row18838Orientation.signs 11 0x215321303210215321303210215321303210215365a2))).map Grid.toRows)
private def box18838_12_gram0_run0 : Option (Grid 12) := box18838_12_gram0_run0Rows.map Grid.ofRows
private theorem box18838_12_gram0_run0_eq : (box18838_12_start.bind (run row18838Orientation.signs 11 0x215321303210215321303210215321303210215365a2)) = box18838_12_gram0_run0 := by decide +kernel

private theorem box18838_12_gram0_run : box18838_12_start.bind (run row18838Orientation.signs 11 0x215321303210215321303210215321303210215365a2) = box18838_12_gram0_run0 :=
  box18838_12_gram0_run0_eq

private def box18838_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_12_gram0_run0 0 0 8 9 (113718984572452) false).map Grid.toRows)
private def box18838_12_gram0_left : Option (Grid 12) := box18838_12_gram0_leftRows.map Grid.ofRows
private theorem box18838_12_gram0_left_eq : splitChild? row18838Orientation.signs box18838_12_gram0_run0 0 0 8 9 (113718984572452) false = box18838_12_gram0_left := by decide +kernel

private def box18838_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_12_gram0_run0 0 0 8 9 (113718984572452) true).map Grid.toRows)
private def box18838_12_gram0_right : Option (Grid 12) := box18838_12_gram0_rightRows.map Grid.ofRows
private theorem box18838_12_gram0_right_eq : splitChild? row18838Orientation.signs box18838_12_gram0_run0 0 0 8 9 (113718984572452) true = box18838_12_gram0_right := by decide +kernel

private def box18838_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_12_gram0_left.bind (run row18838Orientation.signs 20 0x65323210a26521536032502121303210215321303210215321303210215321303210215321303210))).map Grid.toRows)
private def box18838_12_gram1_run0 : Option (Grid 12) := box18838_12_gram1_run0Rows.map Grid.ofRows
private theorem box18838_12_gram1_run0_eq : (box18838_12_gram0_left.bind (run row18838Orientation.signs 20 0x65323210a26521536032502121303210215321303210215321303210215321303210215321303210)) = box18838_12_gram1_run0 := by decide +kernel

private theorem box18838_12_gram1_run : box18838_12_gram0_left.bind (run row18838Orientation.signs 20 0x65323210a26521536032502121303210215321303210215321303210215321303210215321303210) = box18838_12_gram1_run0 :=
  box18838_12_gram1_run0_eq

private def box18838_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_12_gram1_run0 0 0 7 8 (115751212583107) false).map Grid.toRows)
private def box18838_12_gram1_left : Option (Grid 12) := box18838_12_gram1_leftRows.map Grid.ofRows
private theorem box18838_12_gram1_left_eq : splitChild? row18838Orientation.signs box18838_12_gram1_run0 0 0 7 8 (115751212583107) false = box18838_12_gram1_left := by decide +kernel

private def box18838_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_12_gram1_run0 0 0 7 8 (115751212583107) true).map Grid.toRows)
private def box18838_12_gram1_right : Option (Grid 12) := box18838_12_gram1_rightRows.map Grid.ofRows
private theorem box18838_12_gram1_right_eq : splitChild? row18838Orientation.signs box18838_12_gram1_run0 0 0 7 8 (115751212583107) true = box18838_12_gram1_right := by decide +kernel

private theorem box18838_12_gram2_run : box18838_12_gram1_left.bind (run row18838Orientation.signs 0 0x0) = box18838_12_gram1_left :=
  run_from_zero row18838Orientation.signs 0 box18838_12_gram1_left

private def box18838_12_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_12_gram1_left 0 0 8 9 (70153573028455) false).map Grid.toRows)
private def box18838_12_gram2_left : Option (Grid 12) := box18838_12_gram2_leftRows.map Grid.ofRows
private theorem box18838_12_gram2_left_eq : splitChild? row18838Orientation.signs box18838_12_gram1_left 0 0 8 9 (70153573028455) false = box18838_12_gram2_left := by decide +kernel

private def box18838_12_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_12_gram1_left 0 0 8 9 (70153573028455) true).map Grid.toRows)
private def box18838_12_gram2_right : Option (Grid 12) := box18838_12_gram2_rightRows.map Grid.ofRows
private theorem box18838_12_gram2_right_eq : splitChild? row18838Orientation.signs box18838_12_gram1_left 0 0 8 9 (70153573028455) true = box18838_12_gram2_right := by decide +kernel

private def box18838_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_12_gram2_left.bind (run row18838Orientation.signs 3 0x649898646498))).map Grid.toRows)
private def box18838_12_gram3_run0 : Option (Grid 12) := box18838_12_gram3_run0Rows.map Grid.ofRows
private theorem box18838_12_gram3_run0_eq : (box18838_12_gram2_left.bind (run row18838Orientation.signs 3 0x649898646498)) = box18838_12_gram3_run0 := by decide +kernel

private theorem box18838_12_gram3_run : box18838_12_gram2_left.bind (run row18838Orientation.signs 3 0x649898646498) = box18838_12_gram3_run0 :=
  box18838_12_gram3_run0_eq

def box18838_12_gram3 : Tree 12 := .close 3 0x649898646498
private theorem box18838_12_gram3_checked : box18838_12_gram3.checkToFrom row18838Orientation.signs (fun _ => false) box18838_12_gram2_left = true :=
  Tree.checkToFrom_close_eq box18838_12_gram3_run (by decide +kernel)

private theorem box18838_12_gram4_run : box18838_12_gram2_right.bind (run row18838Orientation.signs 0 0x0) = box18838_12_gram2_right :=
  run_from_zero row18838Orientation.signs 0 box18838_12_gram2_right

private def box18838_12_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_12_gram2_right 0 0 7 8 (73201915044437) false).map Grid.toRows)
private def box18838_12_gram4_left : Option (Grid 12) := box18838_12_gram4_leftRows.map Grid.ofRows
private theorem box18838_12_gram4_left_eq : splitChild? row18838Orientation.signs box18838_12_gram2_right 0 0 7 8 (73201915044437) false = box18838_12_gram4_left := by decide +kernel

private def box18838_12_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_12_gram2_right 0 0 7 8 (73201915044437) true).map Grid.toRows)
private def box18838_12_gram4_right : Option (Grid 12) := box18838_12_gram4_rightRows.map Grid.ofRows
private theorem box18838_12_gram4_right_eq : splitChild? row18838Orientation.signs box18838_12_gram2_right 0 0 7 8 (73201915044437) true = box18838_12_gram4_right := by decide +kernel

private def box18838_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_12_gram4_left.bind (run row18838Orientation.signs 8 0x81979187918487b37183b38781748173))).map Grid.toRows)
private def box18838_12_gram5_run0 : Option (Grid 12) := box18838_12_gram5_run0Rows.map Grid.ofRows
private theorem box18838_12_gram5_run0_eq : (box18838_12_gram4_left.bind (run row18838Orientation.signs 8 0x81979187918487b37183b38781748173)) = box18838_12_gram5_run0 := by decide +kernel

private theorem box18838_12_gram5_run : box18838_12_gram4_left.bind (run row18838Orientation.signs 8 0x81979187918487b37183b38781748173) = box18838_12_gram5_run0 :=
  box18838_12_gram5_run0_eq

def box18838_12_gram5 : Tree 12 := .close 8 0x81979187918487b37183b38781748173
private theorem box18838_12_gram5_checked : box18838_12_gram5.checkToFrom row18838Orientation.signs (fun _ => false) box18838_12_gram4_left = true :=
  Tree.checkToFrom_close_eq box18838_12_gram5_run (by decide +kernel)

private theorem box18838_12_gram6_run : box18838_12_gram4_right.bind (run row18838Orientation.signs 0 0x0) = box18838_12_gram4_right :=
  run_from_zero row18838Orientation.signs 0 box18838_12_gram4_right

private def box18838_12_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_12_gram4_right 0 0 8 9 (91936278800453) false).map Grid.toRows)
private def box18838_12_gram6_left : Option (Grid 12) := box18838_12_gram6_leftRows.map Grid.ofRows
private theorem box18838_12_gram6_left_eq : splitChild? row18838Orientation.signs box18838_12_gram4_right 0 0 8 9 (91936278800453) false = box18838_12_gram6_left := by decide +kernel

private def box18838_12_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_12_gram4_right 0 0 8 9 (91936278800453) true).map Grid.toRows)
private def box18838_12_gram6_right : Option (Grid 12) := box18838_12_gram6_rightRows.map Grid.ofRows
private theorem box18838_12_gram6_right_eq : splitChild? row18838Orientation.signs box18838_12_gram4_right 0 0 8 9 (91936278800453) true = box18838_12_gram6_right := by decide +kernel

private def box18838_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_12_gram6_left.bind (run row18838Orientation.signs 3 0x612060846498))).map Grid.toRows)
private def box18838_12_gram7_run0 : Option (Grid 12) := box18838_12_gram7_run0Rows.map Grid.ofRows
private theorem box18838_12_gram7_run0_eq : (box18838_12_gram6_left.bind (run row18838Orientation.signs 3 0x612060846498)) = box18838_12_gram7_run0 := by decide +kernel

private theorem box18838_12_gram7_run : box18838_12_gram6_left.bind (run row18838Orientation.signs 3 0x612060846498) = box18838_12_gram7_run0 :=
  box18838_12_gram7_run0_eq

private def box18838_12_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_12_gram7_run0 0 0 7 8 (94476563813772) false).map Grid.toRows)
private def box18838_12_gram7_left : Option (Grid 12) := box18838_12_gram7_leftRows.map Grid.ofRows
private theorem box18838_12_gram7_left_eq : splitChild? row18838Orientation.signs box18838_12_gram7_run0 0 0 7 8 (94476563813772) false = box18838_12_gram7_left := by decide +kernel

private def box18838_12_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_12_gram7_run0 0 0 7 8 (94476563813772) true).map Grid.toRows)
private def box18838_12_gram7_right : Option (Grid 12) := box18838_12_gram7_rightRows.map Grid.ofRows
private theorem box18838_12_gram7_right_eq : splitChild? row18838Orientation.signs box18838_12_gram7_run0 0 0 7 8 (94476563813772) true = box18838_12_gram7_right := by decide +kernel

private def box18838_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_12_gram7_left.bind (run row18838Orientation.signs 16 0x1063603232616321213032102163613232106184817421637498618481748173))).map Grid.toRows)
private def box18838_12_gram8_run0 : Option (Grid 12) := box18838_12_gram8_run0Rows.map Grid.ofRows
private theorem box18838_12_gram8_run0_eq : (box18838_12_gram7_left.bind (run row18838Orientation.signs 16 0x1063603232616321213032102163613232106184817421637498618481748173)) = box18838_12_gram8_run0 := by decide +kernel

private theorem box18838_12_gram8_run : box18838_12_gram7_left.bind (run row18838Orientation.signs 16 0x1063603232616321213032102163613232106184817421637498618481748173) = box18838_12_gram8_run0 :=
  box18838_12_gram8_run0_eq

def box18838_12_gram8 : Tree 12 := .close 16 0x1063603232616321213032102163613232106184817421637498618481748173
private theorem box18838_12_gram8_checked : box18838_12_gram8.checkToFrom row18838Orientation.signs (fun _ => false) box18838_12_gram7_left = true :=
  Tree.checkToFrom_close_eq box18838_12_gram8_run (by decide +kernel)

private theorem box18838_12_gram9_run : box18838_12_gram7_right.bind (run row18838Orientation.signs 0 0x0) = box18838_12_gram7_right :=
  run_from_zero row18838Orientation.signs 0 box18838_12_gram7_right

private def box18838_12_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_12_gram7_right 0 0 8 9 (81044925914454) false).map Grid.toRows)
private def box18838_12_gram9_left : Option (Grid 12) := box18838_12_gram9_leftRows.map Grid.ofRows
private theorem box18838_12_gram9_left_eq : splitChild? row18838Orientation.signs box18838_12_gram7_right 0 0 8 9 (81044925914454) false = box18838_12_gram9_left := by decide +kernel

private def box18838_12_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_12_gram7_right 0 0 8 9 (81044925914454) true).map Grid.toRows)
private def box18838_12_gram9_right : Option (Grid 12) := box18838_12_gram9_rightRows.map Grid.ofRows
private theorem box18838_12_gram9_right_eq : splitChild? row18838Orientation.signs box18838_12_gram7_right 0 0 8 9 (81044925914454) true = box18838_12_gram9_right := by decide +kernel

private theorem box18838_12_gram10_run : box18838_12_gram9_left.bind (run row18838Orientation.signs 0 0x0) = box18838_12_gram9_left :=
  run_from_zero row18838Orientation.signs 0 box18838_12_gram9_left

private def box18838_12_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_12_gram9_left 0 0 7 8 (105113888198439) false).map Grid.toRows)
private def box18838_12_gram10_left : Option (Grid 12) := box18838_12_gram10_leftRows.map Grid.ofRows
private theorem box18838_12_gram10_left_eq : splitChild? row18838Orientation.signs box18838_12_gram9_left 0 0 7 8 (105113888198439) false = box18838_12_gram10_left := by decide +kernel

private def box18838_12_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_12_gram9_left 0 0 7 8 (105113888198439) true).map Grid.toRows)
private def box18838_12_gram10_right : Option (Grid 12) := box18838_12_gram10_rightRows.map Grid.ofRows
private theorem box18838_12_gram10_right_eq : splitChild? row18838Orientation.signs box18838_12_gram9_left 0 0 7 8 (105113888198439) true = box18838_12_gram10_right := by decide +kernel

private def box18838_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_12_gram10_left.bind (run row18838Orientation.signs 15 0x63212130612032106398938793842163438761848174749843b7b3878173))).map Grid.toRows)
private def box18838_12_gram11_run0 : Option (Grid 12) := box18838_12_gram11_run0Rows.map Grid.ofRows
private theorem box18838_12_gram11_run0_eq : (box18838_12_gram10_left.bind (run row18838Orientation.signs 15 0x63212130612032106398938793842163438761848174749843b7b3878173)) = box18838_12_gram11_run0 := by decide +kernel

private theorem box18838_12_gram11_run : box18838_12_gram10_left.bind (run row18838Orientation.signs 15 0x63212130612032106398938793842163438761848174749843b7b3878173) = box18838_12_gram11_run0 :=
  box18838_12_gram11_run0_eq

def box18838_12_gram11 : Tree 12 := .close 15 0x63212130612032106398938793842163438761848174749843b7b3878173
private theorem box18838_12_gram11_checked : box18838_12_gram11.checkToFrom row18838Orientation.signs (fun _ => false) box18838_12_gram10_left = true :=
  Tree.checkToFrom_close_eq box18838_12_gram11_run (by decide +kernel)

private def box18838_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_12_gram10_right.bind (run row18838Orientation.signs 11 0x92a382a3a253a36565a3b6a893a8a8b7a3b7a798b387))).map Grid.toRows)
private def box18838_12_gram12_run0 : Option (Grid 12) := box18838_12_gram12_run0Rows.map Grid.ofRows
private theorem box18838_12_gram12_run0_eq : (box18838_12_gram10_right.bind (run row18838Orientation.signs 11 0x92a382a3a253a36565a3b6a893a8a8b7a3b7a798b387)) = box18838_12_gram12_run0 := by decide +kernel

private theorem box18838_12_gram12_run : box18838_12_gram10_right.bind (run row18838Orientation.signs 11 0x92a382a3a253a36565a3b6a893a8a8b7a3b7a798b387) = box18838_12_gram12_run0 :=
  box18838_12_gram12_run0_eq

private def box18838_12_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_12_gram12_run0 0 0 8 9 (75599249471454) false).map Grid.toRows)
private def box18838_12_gram12_left : Option (Grid 12) := box18838_12_gram12_leftRows.map Grid.ofRows
private theorem box18838_12_gram12_left_eq : splitChild? row18838Orientation.signs box18838_12_gram12_run0 0 0 8 9 (75599249471454) false = box18838_12_gram12_left := by decide +kernel

private def box18838_12_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_12_gram12_run0 0 0 8 9 (75599249471454) true).map Grid.toRows)
private def box18838_12_gram12_right : Option (Grid 12) := box18838_12_gram12_rightRows.map Grid.ofRows
private theorem box18838_12_gram12_right_eq : splitChild? row18838Orientation.signs box18838_12_gram12_run0 0 0 8 9 (75599249471454) true = box18838_12_gram12_right := by decide +kernel

private def box18838_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_12_gram12_left.bind (run row18838Orientation.signs 21 0x6042603232414231403121303210438760842174749843b6428674a972a8a4988296a476726376986498))).map Grid.toRows)
private def box18838_12_gram13_run0 : Option (Grid 12) := box18838_12_gram13_run0Rows.map Grid.ofRows
private theorem box18838_12_gram13_run0_eq : (box18838_12_gram12_left.bind (run row18838Orientation.signs 21 0x6042603232414231403121303210438760842174749843b6428674a972a8a4988296a476726376986498)) = box18838_12_gram13_run0 := by decide +kernel

private theorem box18838_12_gram13_run : box18838_12_gram12_left.bind (run row18838Orientation.signs 21 0x6042603232414231403121303210438760842174749843b6428674a972a8a4988296a476726376986498) = box18838_12_gram13_run0 :=
  box18838_12_gram13_run0_eq

def box18838_12_gram13 : Tree 12 := .close 21 0x6042603232414231403121303210438760842174749843b6428674a972a8a4988296a476726376986498
private theorem box18838_12_gram13_checked : box18838_12_gram13.checkToFrom row18838Orientation.signs (fun _ => false) box18838_12_gram12_left = true :=
  Tree.checkToFrom_close_eq box18838_12_gram13_run (by decide +kernel)

private def box18838_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_12_gram12_right.bind (run row18838Orientation.signs 32 0x8374748343727241432172402130321074984286217482a3a25370424231403174a972a8a4984398a8b7a3b743b682964286a47692a3726393a8a798769864988296))).map Grid.toRows)
private def box18838_12_gram14_run0 : Option (Grid 12) := box18838_12_gram14_run0Rows.map Grid.ofRows
private theorem box18838_12_gram14_run0_eq : (box18838_12_gram12_right.bind (run row18838Orientation.signs 32 0x8374748343727241432172402130321074984286217482a3a25370424231403174a972a8a4984398a8b7a3b743b682964286a47692a3726393a8a798769864988296)) = box18838_12_gram14_run0 := by decide +kernel

private def box18838_12_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_12_gram14_run0.bind (run row18838Orientation.signs 1 0x8374))).map Grid.toRows)
private def box18838_12_gram14_run32 : Option (Grid 12) := box18838_12_gram14_run32Rows.map Grid.ofRows
private theorem box18838_12_gram14_run32_eq : (box18838_12_gram14_run0.bind (run row18838Orientation.signs 1 0x8374)) = box18838_12_gram14_run32 := by decide +kernel

private theorem box18838_12_gram14_run : box18838_12_gram12_right.bind (run row18838Orientation.signs 33 0x8374748343727241432172402130321074984286217482a3a25370424231403174a972a8a4984398a8b7a3b743b682964286a47692a3726393a8a798769864988296) = box18838_12_gram14_run32 :=
  run_from_eq row18838Orientation.signs 32 1 0x8374748343727241432172402130321074984286217482a3a25370424231403174a972a8a4984398a8b7a3b743b682964286a47692a3726393a8a798769864988296 box18838_12_gram14_run0_eq (box18838_12_gram14_run32_eq)

def box18838_12_gram14 : Tree 12 := .close 33 0x8374748343727241432172402130321074984286217482a3a25370424231403174a972a8a4984398a8b7a3b743b682964286a47692a3726393a8a798769864988296
private theorem box18838_12_gram14_checked : box18838_12_gram14.checkToFrom row18838Orientation.signs (fun _ => false) box18838_12_gram12_right = true :=
  Tree.checkToFrom_close_eq box18838_12_gram14_run (by decide +kernel)

def box18838_12_gram12 : Tree 12 := .split 11 0x92a382a3a253a36565a3b6a893a8a8b7a3b7a798b387 8 9 (75599249471454) box18838_12_gram13 box18838_12_gram14
private theorem box18838_12_gram12_checked : box18838_12_gram12.checkToFrom row18838Orientation.signs (fun _ => false) box18838_12_gram10_right = true :=
  Tree.checkToFrom_split_eq box18838_12_gram12_run box18838_12_gram12_left_eq box18838_12_gram12_right_eq box18838_12_gram13_checked box18838_12_gram14_checked

def box18838_12_gram10 : Tree 12 := .split 0 0x0 7 8 (105113888198439) box18838_12_gram11 box18838_12_gram12
private theorem box18838_12_gram10_checked : box18838_12_gram10.checkToFrom row18838Orientation.signs (fun _ => false) box18838_12_gram9_left = true :=
  Tree.checkToFrom_split_eq box18838_12_gram10_run box18838_12_gram10_left_eq box18838_12_gram10_right_eq box18838_12_gram11_checked box18838_12_gram12_checked

private def box18838_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_12_gram9_right.bind (run row18838Orientation.signs 6 0x61206084a7986498a3984398))).map Grid.toRows)
private def box18838_12_gram15_run0 : Option (Grid 12) := box18838_12_gram15_run0Rows.map Grid.ofRows
private theorem box18838_12_gram15_run0_eq : (box18838_12_gram9_right.bind (run row18838Orientation.signs 6 0x61206084a7986498a3984398)) = box18838_12_gram15_run0 := by decide +kernel

private theorem box18838_12_gram15_run : box18838_12_gram9_right.bind (run row18838Orientation.signs 6 0x61206084a7986498a3984398) = box18838_12_gram15_run0 :=
  box18838_12_gram15_run0_eq

private def box18838_12_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_12_gram15_run0 0 0 7 8 (105113888198439) false).map Grid.toRows)
private def box18838_12_gram15_left : Option (Grid 12) := box18838_12_gram15_leftRows.map Grid.ofRows
private theorem box18838_12_gram15_left_eq : splitChild? row18838Orientation.signs box18838_12_gram15_run0 0 0 7 8 (105113888198439) false = box18838_12_gram15_left := by decide +kernel

private def box18838_12_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_12_gram15_run0 0 0 7 8 (105113888198439) true).map Grid.toRows)
private def box18838_12_gram15_right : Option (Grid 12) := box18838_12_gram15_rightRows.map Grid.ofRows
private theorem box18838_12_gram15_right_eq : splitChild? row18838Orientation.signs box18838_12_gram15_run0 0 0 7 8 (105113888198439) true = box18838_12_gram15_right := by decide +kernel

private def box18838_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_12_gram15_left.bind (run row18838Orientation.signs 32 0x714343727142743242717241432172402130321074a972a87298829672964296928692a382a32163a253a432423140314321213032104286a36582a32163a2536532613221303210829692a32163a25393a8a498a8b7a3b743b7b3876184817470838173))).map Grid.toRows)
private def box18838_12_gram16_run0 : Option (Grid 12) := box18838_12_gram16_run0Rows.map Grid.ofRows
private theorem box18838_12_gram16_run0_eq : (box18838_12_gram15_left.bind (run row18838Orientation.signs 32 0x714343727142743242717241432172402130321074a972a87298829672964296928692a382a32163a253a432423140314321213032104286a36582a32163a2536532613221303210829692a32163a25393a8a498a8b7a3b743b7b3876184817470838173)) = box18838_12_gram16_run0 := by decide +kernel

private def box18838_12_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_12_gram16_run0.bind (run row18838Orientation.signs 18 0x714343727142743242717241432172402130321074a972a87298829672964296928692a3))).map Grid.toRows)
private def box18838_12_gram16_run32 : Option (Grid 12) := box18838_12_gram16_run32Rows.map Grid.ofRows
private theorem box18838_12_gram16_run32_eq : (box18838_12_gram16_run0.bind (run row18838Orientation.signs 18 0x714343727142743242717241432172402130321074a972a87298829672964296928692a3)) = box18838_12_gram16_run32 := by decide +kernel

private theorem box18838_12_gram16_run : box18838_12_gram15_left.bind (run row18838Orientation.signs 50 0x714343727142743242717241432172402130321074a972a87298829672964296928692a382a32163a253a432423140314321213032104286a36582a32163a2536532613221303210829692a32163a25393a8a498a8b7a3b743b7b3876184817470838173) = box18838_12_gram16_run32 :=
  run_from_eq row18838Orientation.signs 32 18 0x714343727142743242717241432172402130321074a972a87298829672964296928692a382a32163a253a432423140314321213032104286a36582a32163a2536532613221303210829692a32163a25393a8a498a8b7a3b743b7b3876184817470838173 box18838_12_gram16_run0_eq (box18838_12_gram16_run32_eq)

def box18838_12_gram16 : Tree 12 := .close 50 0x714343727142743242717241432172402130321074a972a87298829672964296928692a382a32163a253a432423140314321213032104286a36582a32163a2536532613221303210829692a32163a25393a8a498a8b7a3b743b7b3876184817470838173
private theorem box18838_12_gram16_checked : box18838_12_gram16.checkToFrom row18838Orientation.signs (fun _ => false) box18838_12_gram15_left = true :=
  Tree.checkToFrom_close_eq box18838_12_gram16_run (by decide +kernel)

private def box18838_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_12_gram15_right.bind (run row18838Orientation.signs 17 0x4321213032a8a8b743b682964296928692a382a3a253b6a893a8a798a8b7a3b7b387))).map Grid.toRows)
private def box18838_12_gram17_run0 : Option (Grid 12) := box18838_12_gram17_run0Rows.map Grid.ofRows
private theorem box18838_12_gram17_run0_eq : (box18838_12_gram15_right.bind (run row18838Orientation.signs 17 0x4321213032a8a8b743b682964296928692a382a3a253b6a893a8a798a8b7a3b7b387)) = box18838_12_gram17_run0 := by decide +kernel

private theorem box18838_12_gram17_run : box18838_12_gram15_right.bind (run row18838Orientation.signs 17 0x4321213032a8a8b743b682964296928692a382a3a253b6a893a8a798a8b7a3b7b387) = box18838_12_gram17_run0 :=
  box18838_12_gram17_run0_eq

def box18838_12_gram17 : Tree 12 := .close 17 0x4321213032a8a8b743b682964296928692a382a3a253b6a893a8a798a8b7a3b7b387
private theorem box18838_12_gram17_checked : box18838_12_gram17.checkToFrom row18838Orientation.signs (fun _ => false) box18838_12_gram15_right = true :=
  Tree.checkToFrom_close_eq box18838_12_gram17_run (by decide +kernel)

def box18838_12_gram15 : Tree 12 := .split 6 0x61206084a7986498a3984398 7 8 (105113888198439) box18838_12_gram16 box18838_12_gram17
private theorem box18838_12_gram15_checked : box18838_12_gram15.checkToFrom row18838Orientation.signs (fun _ => false) box18838_12_gram9_right = true :=
  Tree.checkToFrom_split_eq box18838_12_gram15_run box18838_12_gram15_left_eq box18838_12_gram15_right_eq box18838_12_gram16_checked box18838_12_gram17_checked

def box18838_12_gram9 : Tree 12 := .split 0 0x0 8 9 (81044925914454) box18838_12_gram10 box18838_12_gram15
private theorem box18838_12_gram9_checked : box18838_12_gram9.checkToFrom row18838Orientation.signs (fun _ => false) box18838_12_gram7_right = true :=
  Tree.checkToFrom_split_eq box18838_12_gram9_run box18838_12_gram9_left_eq box18838_12_gram9_right_eq box18838_12_gram10_checked box18838_12_gram15_checked

def box18838_12_gram7 : Tree 12 := .split 3 0x612060846498 7 8 (94476563813772) box18838_12_gram8 box18838_12_gram9
private theorem box18838_12_gram7_checked : box18838_12_gram7.checkToFrom row18838Orientation.signs (fun _ => false) box18838_12_gram6_left = true :=
  Tree.checkToFrom_split_eq box18838_12_gram7_run box18838_12_gram7_left_eq box18838_12_gram7_right_eq box18838_12_gram8_checked box18838_12_gram9_checked

private def box18838_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_12_gram6_right.bind (run row18838Orientation.signs 4 0x612060846498a398))).map Grid.toRows)
private def box18838_12_gram18_run0 : Option (Grid 12) := box18838_12_gram18_run0Rows.map Grid.ofRows
private theorem box18838_12_gram18_run0_eq : (box18838_12_gram6_right.bind (run row18838Orientation.signs 4 0x612060846498a398)) = box18838_12_gram18_run0 := by decide +kernel

private theorem box18838_12_gram18_run : box18838_12_gram6_right.bind (run row18838Orientation.signs 4 0x612060846498a398) = box18838_12_gram18_run0 :=
  box18838_12_gram18_run0_eq

private def box18838_12_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_12_gram18_run0 0 0 7 8 (94476563813772) false).map Grid.toRows)
private def box18838_12_gram18_left : Option (Grid 12) := box18838_12_gram18_leftRows.map Grid.ofRows
private theorem box18838_12_gram18_left_eq : splitChild? row18838Orientation.signs box18838_12_gram18_run0 0 0 7 8 (94476563813772) false = box18838_12_gram18_left := by decide +kernel

private def box18838_12_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_12_gram18_run0 0 0 7 8 (94476563813772) true).map Grid.toRows)
private def box18838_12_gram18_right : Option (Grid 12) := box18838_12_gram18_rightRows.map Grid.ofRows
private theorem box18838_12_gram18_right_eq : splitChild? row18838Orientation.signs box18838_12_gram18_run0 0 0 7 8 (94476563813772) true = box18838_12_gram18_right := by decide +kernel

private def box18838_12_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_12_gram18_left.bind (run row18838Orientation.signs 10 0x3261632121306120321021636031618481748173))).map Grid.toRows)
private def box18838_12_gram19_run0 : Option (Grid 12) := box18838_12_gram19_run0Rows.map Grid.ofRows
private theorem box18838_12_gram19_run0_eq : (box18838_12_gram18_left.bind (run row18838Orientation.signs 10 0x3261632121306120321021636031618481748173)) = box18838_12_gram19_run0 := by decide +kernel

private theorem box18838_12_gram19_run : box18838_12_gram18_left.bind (run row18838Orientation.signs 10 0x3261632121306120321021636031618481748173) = box18838_12_gram19_run0 :=
  box18838_12_gram19_run0_eq

def box18838_12_gram19 : Tree 12 := .close 10 0x3261632121306120321021636031618481748173
private theorem box18838_12_gram19_checked : box18838_12_gram19.checkToFrom row18838Orientation.signs (fun _ => false) box18838_12_gram18_left = true :=
  Tree.checkToFrom_close_eq box18838_12_gram19_run (by decide +kernel)

private def box18838_12_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_12_gram18_right.bind (run row18838Orientation.signs 16 0x4231213032a843b682964296928692a382a3a253b6a893a8a8b7a3b7a798b387))).map Grid.toRows)
private def box18838_12_gram20_run0 : Option (Grid 12) := box18838_12_gram20_run0Rows.map Grid.ofRows
private theorem box18838_12_gram20_run0_eq : (box18838_12_gram18_right.bind (run row18838Orientation.signs 16 0x4231213032a843b682964296928692a382a3a253b6a893a8a8b7a3b7a798b387)) = box18838_12_gram20_run0 := by decide +kernel

private theorem box18838_12_gram20_run : box18838_12_gram18_right.bind (run row18838Orientation.signs 16 0x4231213032a843b682964296928692a382a3a253b6a893a8a8b7a3b7a798b387) = box18838_12_gram20_run0 :=
  box18838_12_gram20_run0_eq

def box18838_12_gram20 : Tree 12 := .close 16 0x4231213032a843b682964296928692a382a3a253b6a893a8a8b7a3b7a798b387
private theorem box18838_12_gram20_checked : box18838_12_gram20.checkToFrom row18838Orientation.signs (fun _ => false) box18838_12_gram18_right = true :=
  Tree.checkToFrom_close_eq box18838_12_gram20_run (by decide +kernel)

def box18838_12_gram18 : Tree 12 := .split 4 0x612060846498a398 7 8 (94476563813772) box18838_12_gram19 box18838_12_gram20
private theorem box18838_12_gram18_checked : box18838_12_gram18.checkToFrom row18838Orientation.signs (fun _ => false) box18838_12_gram6_right = true :=
  Tree.checkToFrom_split_eq box18838_12_gram18_run box18838_12_gram18_left_eq box18838_12_gram18_right_eq box18838_12_gram19_checked box18838_12_gram20_checked

def box18838_12_gram6 : Tree 12 := .split 0 0x0 8 9 (91936278800453) box18838_12_gram7 box18838_12_gram18
private theorem box18838_12_gram6_checked : box18838_12_gram6.checkToFrom row18838Orientation.signs (fun _ => false) box18838_12_gram4_right = true :=
  Tree.checkToFrom_split_eq box18838_12_gram6_run box18838_12_gram6_left_eq box18838_12_gram6_right_eq box18838_12_gram7_checked box18838_12_gram18_checked

def box18838_12_gram4 : Tree 12 := .split 0 0x0 7 8 (73201915044437) box18838_12_gram5 box18838_12_gram6
private theorem box18838_12_gram4_checked : box18838_12_gram4.checkToFrom row18838Orientation.signs (fun _ => false) box18838_12_gram2_right = true :=
  Tree.checkToFrom_split_eq box18838_12_gram4_run box18838_12_gram4_left_eq box18838_12_gram4_right_eq box18838_12_gram5_checked box18838_12_gram6_checked

def box18838_12_gram2 : Tree 12 := .split 0 0x0 8 9 (70153573028455) box18838_12_gram3 box18838_12_gram4
private theorem box18838_12_gram2_checked : box18838_12_gram2.checkToFrom row18838Orientation.signs (fun _ => false) box18838_12_gram1_left = true :=
  Tree.checkToFrom_split_eq box18838_12_gram2_run box18838_12_gram2_left_eq box18838_12_gram2_right_eq box18838_12_gram3_checked box18838_12_gram4_checked

private theorem box18838_12_gram21_run : box18838_12_gram1_right.bind (run row18838Orientation.signs 0 0x0) = box18838_12_gram1_right :=
  run_from_zero row18838Orientation.signs 0 box18838_12_gram1_right

private def box18838_12_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_12_gram1_right 0 0 8 9 (70153573028455) false).map Grid.toRows)
private def box18838_12_gram21_left : Option (Grid 12) := box18838_12_gram21_leftRows.map Grid.ofRows
private theorem box18838_12_gram21_left_eq : splitChild? row18838Orientation.signs box18838_12_gram1_right 0 0 8 9 (70153573028455) false = box18838_12_gram21_left := by decide +kernel

private def box18838_12_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_12_gram1_right 0 0 8 9 (70153573028455) true).map Grid.toRows)
private def box18838_12_gram21_right : Option (Grid 12) := box18838_12_gram21_rightRows.map Grid.ofRows
private theorem box18838_12_gram21_right_eq : splitChild? row18838Orientation.signs box18838_12_gram1_right 0 0 8 9 (70153573028455) true = box18838_12_gram21_right := by decide +kernel

private def box18838_12_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_12_gram21_left.bind (run row18838Orientation.signs 3 0x649898646498))).map Grid.toRows)
private def box18838_12_gram22_run0 : Option (Grid 12) := box18838_12_gram22_run0Rows.map Grid.ofRows
private theorem box18838_12_gram22_run0_eq : (box18838_12_gram21_left.bind (run row18838Orientation.signs 3 0x649898646498)) = box18838_12_gram22_run0 := by decide +kernel

private theorem box18838_12_gram22_run : box18838_12_gram21_left.bind (run row18838Orientation.signs 3 0x649898646498) = box18838_12_gram22_run0 :=
  box18838_12_gram22_run0_eq

def box18838_12_gram22 : Tree 12 := .close 3 0x649898646498
private theorem box18838_12_gram22_checked : box18838_12_gram22.checkToFrom row18838Orientation.signs (fun _ => false) box18838_12_gram21_left = true :=
  Tree.checkToFrom_close_eq box18838_12_gram22_run (by decide +kernel)

private def box18838_12_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_12_gram21_right.bind (run row18838Orientation.signs 2 0xa7986498))).map Grid.toRows)
private def box18838_12_gram23_run0 : Option (Grid 12) := box18838_12_gram23_run0Rows.map Grid.ofRows
private theorem box18838_12_gram23_run0_eq : (box18838_12_gram21_right.bind (run row18838Orientation.signs 2 0xa7986498)) = box18838_12_gram23_run0 := by decide +kernel

private theorem box18838_12_gram23_run : box18838_12_gram21_right.bind (run row18838Orientation.signs 2 0xa7986498) = box18838_12_gram23_run0 :=
  box18838_12_gram23_run0_eq

private def box18838_12_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_12_gram23_run0 0 0 7 8 (158003020980928) false).map Grid.toRows)
private def box18838_12_gram23_left : Option (Grid 12) := box18838_12_gram23_leftRows.map Grid.ofRows
private theorem box18838_12_gram23_left_eq : splitChild? row18838Orientation.signs box18838_12_gram23_run0 0 0 7 8 (158003020980928) false = box18838_12_gram23_left := by decide +kernel

private def box18838_12_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_12_gram23_run0 0 0 7 8 (158003020980928) true).map Grid.toRows)
private def box18838_12_gram23_right : Option (Grid 12) := box18838_12_gram23_rightRows.map Grid.ofRows
private theorem box18838_12_gram23_right_eq : splitChild? row18838Orientation.signs box18838_12_gram23_run0 0 0 7 8 (158003020980928) true = box18838_12_gram23_right := by decide +kernel

private theorem box18838_12_gram24_run : box18838_12_gram23_left.bind (run row18838Orientation.signs 0 0x0) = box18838_12_gram23_left :=
  run_from_zero row18838Orientation.signs 0 box18838_12_gram23_left

private def box18838_12_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_12_gram23_left 0 0 8 9 (91936278800453) false).map Grid.toRows)
private def box18838_12_gram24_left : Option (Grid 12) := box18838_12_gram24_leftRows.map Grid.ofRows
private theorem box18838_12_gram24_left_eq : splitChild? row18838Orientation.signs box18838_12_gram23_left 0 0 8 9 (91936278800453) false = box18838_12_gram24_left := by decide +kernel

private def box18838_12_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_12_gram23_left 0 0 8 9 (91936278800453) true).map Grid.toRows)
private def box18838_12_gram24_right : Option (Grid 12) := box18838_12_gram24_rightRows.map Grid.ofRows
private theorem box18838_12_gram24_right_eq : splitChild? row18838Orientation.signs box18838_12_gram23_left 0 0 8 9 (91936278800453) true = box18838_12_gram24_right := by decide +kernel

private def box18838_12_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_12_gram24_left.bind (run row18838Orientation.signs 1 0x6498))).map Grid.toRows)
private def box18838_12_gram25_run0 : Option (Grid 12) := box18838_12_gram25_run0Rows.map Grid.ofRows
private theorem box18838_12_gram25_run0_eq : (box18838_12_gram24_left.bind (run row18838Orientation.signs 1 0x6498)) = box18838_12_gram25_run0 := by decide +kernel

private theorem box18838_12_gram25_run : box18838_12_gram24_left.bind (run row18838Orientation.signs 1 0x6498) = box18838_12_gram25_run0 :=
  box18838_12_gram25_run0_eq

private def box18838_12_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_12_gram25_run0 0 0 7 8 (136877116782017) false).map Grid.toRows)
private def box18838_12_gram25_left : Option (Grid 12) := box18838_12_gram25_leftRows.map Grid.ofRows
private theorem box18838_12_gram25_left_eq : splitChild? row18838Orientation.signs box18838_12_gram25_run0 0 0 7 8 (136877116782017) false = box18838_12_gram25_left := by decide +kernel

private def box18838_12_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_12_gram25_run0 0 0 7 8 (136877116782017) true).map Grid.toRows)
private def box18838_12_gram25_right : Option (Grid 12) := box18838_12_gram25_rightRows.map Grid.ofRows
private theorem box18838_12_gram25_right_eq : splitChild? row18838Orientation.signs box18838_12_gram25_run0 0 0 7 8 (136877116782017) true = box18838_12_gram25_right := by decide +kernel

private def box18838_12_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_12_gram25_left.bind (run row18838Orientation.signs 18 0xa4324286829692a382a3a253403175ba43b6a36565a3b563b6a893a8a8b7a3b743b7b387))).map Grid.toRows)
private def box18838_12_gram26_run0 : Option (Grid 12) := box18838_12_gram26_run0Rows.map Grid.ofRows
private theorem box18838_12_gram26_run0_eq : (box18838_12_gram25_left.bind (run row18838Orientation.signs 18 0xa4324286829692a382a3a253403175ba43b6a36565a3b563b6a893a8a8b7a3b743b7b387)) = box18838_12_gram26_run0 := by decide +kernel

private theorem box18838_12_gram26_run : box18838_12_gram25_left.bind (run row18838Orientation.signs 18 0xa4324286829692a382a3a253403175ba43b6a36565a3b563b6a893a8a8b7a3b743b7b387) = box18838_12_gram26_run0 :=
  box18838_12_gram26_run0_eq

private def box18838_12_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_12_gram26_run0 0 0 8 9 (81044925914454) false).map Grid.toRows)
private def box18838_12_gram26_left : Option (Grid 12) := box18838_12_gram26_leftRows.map Grid.ofRows
private theorem box18838_12_gram26_left_eq : splitChild? row18838Orientation.signs box18838_12_gram26_run0 0 0 8 9 (81044925914454) false = box18838_12_gram26_left := by decide +kernel

private def box18838_12_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_12_gram26_run0 0 0 8 9 (81044925914454) true).map Grid.toRows)
private def box18838_12_gram26_right : Option (Grid 12) := box18838_12_gram26_rightRows.map Grid.ofRows
private theorem box18838_12_gram26_right_eq : splitChild? row18838Orientation.signs box18838_12_gram26_run0 0 0 8 9 (81044925914454) true = box18838_12_gram26_right := by decide +kernel

private def box18838_12_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_12_gram26_left.bind (run row18838Orientation.signs 32 0x4062605242717241403143215021215072402130321074a943b672a642969286608465a392a382a371838073a653a253b643814350626532a4327051403143215021215021305310321072a84286a36565a382a3a2532153506253106084807350627051608471835062403143b743b682966084b674817492a3726374a993a87698a4986498))).map Grid.toRows)
private def box18838_12_gram27_run0 : Option (Grid 12) := box18838_12_gram27_run0Rows.map Grid.ofRows
private theorem box18838_12_gram27_run0_eq : (box18838_12_gram26_left.bind (run row18838Orientation.signs 32 0x4062605242717241403143215021215072402130321074a943b672a642969286608465a392a382a371838073a653a253b643814350626532a4327051403143215021215021305310321072a84286a36565a382a3a2532153506253106084807350627051608471835062403143b743b682966084b674817492a3726374a993a87698a4986498)) = box18838_12_gram27_run0 := by decide +kernel

private def box18838_12_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_12_gram27_run0.bind (run row18838Orientation.signs 32 0x4062605242717241403143215021215072402130321074a943b672a642969286608465a392a382a371838073a653a253b643814350626532a432705140314321502121502130))).map Grid.toRows)
private def box18838_12_gram27_run32 : Option (Grid 12) := box18838_12_gram27_run32Rows.map Grid.ofRows
private theorem box18838_12_gram27_run32_eq : (box18838_12_gram27_run0.bind (run row18838Orientation.signs 32 0x4062605242717241403143215021215072402130321074a943b672a642969286608465a392a382a371838073a653a253b643814350626532a432705140314321502121502130)) = box18838_12_gram27_run32 := by decide +kernel

private def box18838_12_gram27_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_12_gram27_run32.bind (run row18838Orientation.signs 3 0x406260524271))).map Grid.toRows)
private def box18838_12_gram27_run64 : Option (Grid 12) := box18838_12_gram27_run64Rows.map Grid.ofRows
private theorem box18838_12_gram27_run64_eq : (box18838_12_gram27_run32.bind (run row18838Orientation.signs 3 0x406260524271)) = box18838_12_gram27_run64 := by decide +kernel

private theorem box18838_12_gram27_run : box18838_12_gram26_left.bind (run row18838Orientation.signs 67 0x4062605242717241403143215021215072402130321074a943b672a642969286608465a392a382a371838073a653a253b643814350626532a4327051403143215021215021305310321072a84286a36565a382a3a2532153506253106084807350627051608471835062403143b743b682966084b674817492a3726374a993a87698a4986498) = box18838_12_gram27_run64 :=
  run_from_eq row18838Orientation.signs 32 35 0x4062605242717241403143215021215072402130321074a943b672a642969286608465a392a382a371838073a653a253b643814350626532a4327051403143215021215021305310321072a84286a36565a382a3a2532153506253106084807350627051608471835062403143b743b682966084b674817492a3726374a993a87698a4986498 box18838_12_gram27_run0_eq (run_from_eq row18838Orientation.signs 32 3 0x4062605242717241403143215021215072402130321074a943b672a642969286608465a392a382a371838073a653a253b643814350626532a432705140314321502121502130 box18838_12_gram27_run32_eq (box18838_12_gram27_run64_eq))

def box18838_12_gram27 : Tree 12 := .close 67 0x4062605242717241403143215021215072402130321074a943b672a642969286608465a392a382a371838073a653a253b643814350626532a4327051403143215021215021305310321072a84286a36565a382a3a2532153506253106084807350627051608471835062403143b743b682966084b674817492a3726374a993a87698a4986498
private theorem box18838_12_gram27_checked : box18838_12_gram27.checkToFrom row18838Orientation.signs (fun _ => false) box18838_12_gram26_left = true :=
  Tree.checkToFrom_close_eq box18838_12_gram27_run (by decide +kernel)

private def box18838_12_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_12_gram26_right.bind (run row18838Orientation.signs 9 0x312032a8a8b7a3b7829692a393a8a798a398))).map Grid.toRows)
private def box18838_12_gram28_run0 : Option (Grid 12) := box18838_12_gram28_run0Rows.map Grid.ofRows
private theorem box18838_12_gram28_run0_eq : (box18838_12_gram26_right.bind (run row18838Orientation.signs 9 0x312032a8a8b7a3b7829692a393a8a798a398)) = box18838_12_gram28_run0 := by decide +kernel

private theorem box18838_12_gram28_run : box18838_12_gram26_right.bind (run row18838Orientation.signs 9 0x312032a8a8b7a3b7829692a393a8a798a398) = box18838_12_gram28_run0 :=
  box18838_12_gram28_run0_eq

def box18838_12_gram28 : Tree 12 := .close 9 0x312032a8a8b7a3b7829692a393a8a798a398
private theorem box18838_12_gram28_checked : box18838_12_gram28.checkToFrom row18838Orientation.signs (fun _ => false) box18838_12_gram26_right = true :=
  Tree.checkToFrom_close_eq box18838_12_gram28_run (by decide +kernel)

def box18838_12_gram26 : Tree 12 := .split 18 0xa4324286829692a382a3a253403175ba43b6a36565a3b563b6a893a8a8b7a3b743b7b387 8 9 (81044925914454) box18838_12_gram27 box18838_12_gram28
private theorem box18838_12_gram26_checked : box18838_12_gram26.checkToFrom row18838Orientation.signs (fun _ => false) box18838_12_gram25_left = true :=
  Tree.checkToFrom_split_eq box18838_12_gram26_run box18838_12_gram26_left_eq box18838_12_gram26_right_eq box18838_12_gram27_checked box18838_12_gram28_checked

private def box18838_12_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_12_gram25_right.bind (run row18838Orientation.signs 1 0x9087))).map Grid.toRows)
private def box18838_12_gram29_run0 : Option (Grid 12) := box18838_12_gram29_run0Rows.map Grid.ofRows
private theorem box18838_12_gram29_run0_eq : (box18838_12_gram25_right.bind (run row18838Orientation.signs 1 0x9087)) = box18838_12_gram29_run0 := by decide +kernel

private theorem box18838_12_gram29_run : box18838_12_gram25_right.bind (run row18838Orientation.signs 1 0x9087) = box18838_12_gram29_run0 :=
  box18838_12_gram29_run0_eq

def box18838_12_gram29 : Tree 12 := .close 1 0x9087
private theorem box18838_12_gram29_checked : box18838_12_gram29.checkToFrom row18838Orientation.signs (fun _ => false) box18838_12_gram25_right = true :=
  Tree.checkToFrom_close_eq box18838_12_gram29_run (by decide +kernel)

def box18838_12_gram25 : Tree 12 := .split 1 0x6498 7 8 (136877116782017) box18838_12_gram26 box18838_12_gram29
private theorem box18838_12_gram25_checked : box18838_12_gram25.checkToFrom row18838Orientation.signs (fun _ => false) box18838_12_gram24_left = true :=
  Tree.checkToFrom_split_eq box18838_12_gram25_run box18838_12_gram25_left_eq box18838_12_gram25_right_eq box18838_12_gram26_checked box18838_12_gram29_checked

private def box18838_12_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_12_gram24_right.bind (run row18838Orientation.signs 1 0x9087))).map Grid.toRows)
private def box18838_12_gram30_run0 : Option (Grid 12) := box18838_12_gram30_run0Rows.map Grid.ofRows
private theorem box18838_12_gram30_run0_eq : (box18838_12_gram24_right.bind (run row18838Orientation.signs 1 0x9087)) = box18838_12_gram30_run0 := by decide +kernel

private theorem box18838_12_gram30_run : box18838_12_gram24_right.bind (run row18838Orientation.signs 1 0x9087) = box18838_12_gram30_run0 :=
  box18838_12_gram30_run0_eq

def box18838_12_gram30 : Tree 12 := .close 1 0x9087
private theorem box18838_12_gram30_checked : box18838_12_gram30.checkToFrom row18838Orientation.signs (fun _ => false) box18838_12_gram24_right = true :=
  Tree.checkToFrom_close_eq box18838_12_gram30_run (by decide +kernel)

def box18838_12_gram24 : Tree 12 := .split 0 0x0 8 9 (91936278800453) box18838_12_gram25 box18838_12_gram30
private theorem box18838_12_gram24_checked : box18838_12_gram24.checkToFrom row18838Orientation.signs (fun _ => false) box18838_12_gram23_left = true :=
  Tree.checkToFrom_split_eq box18838_12_gram24_run box18838_12_gram24_left_eq box18838_12_gram24_right_eq box18838_12_gram25_checked box18838_12_gram30_checked

private def box18838_12_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_12_gram23_right.bind (run row18838Orientation.signs 2 0x84767684))).map Grid.toRows)
private def box18838_12_gram31_run0 : Option (Grid 12) := box18838_12_gram31_run0Rows.map Grid.ofRows
private theorem box18838_12_gram31_run0_eq : (box18838_12_gram23_right.bind (run row18838Orientation.signs 2 0x84767684)) = box18838_12_gram31_run0 := by decide +kernel

private theorem box18838_12_gram31_run : box18838_12_gram23_right.bind (run row18838Orientation.signs 2 0x84767684) = box18838_12_gram31_run0 :=
  box18838_12_gram31_run0_eq

def box18838_12_gram31 : Tree 12 := .close 2 0x84767684
private theorem box18838_12_gram31_checked : box18838_12_gram31.checkToFrom row18838Orientation.signs (fun _ => false) box18838_12_gram23_right = true :=
  Tree.checkToFrom_close_eq box18838_12_gram31_run (by decide +kernel)

def box18838_12_gram23 : Tree 12 := .split 2 0xa7986498 7 8 (158003020980928) box18838_12_gram24 box18838_12_gram31
private theorem box18838_12_gram23_checked : box18838_12_gram23.checkToFrom row18838Orientation.signs (fun _ => false) box18838_12_gram21_right = true :=
  Tree.checkToFrom_split_eq box18838_12_gram23_run box18838_12_gram23_left_eq box18838_12_gram23_right_eq box18838_12_gram24_checked box18838_12_gram31_checked

def box18838_12_gram21 : Tree 12 := .split 0 0x0 8 9 (70153573028455) box18838_12_gram22 box18838_12_gram23
private theorem box18838_12_gram21_checked : box18838_12_gram21.checkToFrom row18838Orientation.signs (fun _ => false) box18838_12_gram1_right = true :=
  Tree.checkToFrom_split_eq box18838_12_gram21_run box18838_12_gram21_left_eq box18838_12_gram21_right_eq box18838_12_gram22_checked box18838_12_gram23_checked

def box18838_12_gram1 : Tree 12 := .split 20 0x65323210a26521536032502121303210215321303210215321303210215321303210215321303210 7 8 (115751212583107) box18838_12_gram2 box18838_12_gram21
private theorem box18838_12_gram1_checked : box18838_12_gram1.checkToFrom row18838Orientation.signs (fun _ => false) box18838_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box18838_12_gram1_run box18838_12_gram1_left_eq box18838_12_gram1_right_eq box18838_12_gram2_checked box18838_12_gram21_checked

private def box18838_12_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_12_gram0_right.bind (run row18838Orientation.signs 32 0x321032a82198a39782968196928692849184617498a382a3a893a25381926152653276913291427192314231932121304210321081a993a872a8a398a19743b682967296429692866194918498a382a3a893219381927290923021309320321087a9b6a893a882969286918498a382a3a8937093a253215392309320321093a8819692866194918482a3a89376938193a2532153615265322130321093a86498908498a3a893215321303210a3b7a265215321303210a798b398a39893869083215321303210))).map Grid.toRows)
private def box18838_12_gram32_run0 : Option (Grid 12) := box18838_12_gram32_run0Rows.map Grid.ofRows
private theorem box18838_12_gram32_run0_eq : (box18838_12_gram0_right.bind (run row18838Orientation.signs 32 0x321032a82198a39782968196928692849184617498a382a3a893a25381926152653276913291427192314231932121304210321081a993a872a8a398a19743b682967296429692866194918498a382a3a893219381927290923021309320321087a9b6a893a882969286918498a382a3a8937093a253215392309320321093a8819692866194918482a3a89376938193a2532153615265322130321093a86498908498a3a893215321303210a3b7a265215321303210a798b398a39893869083215321303210)) = box18838_12_gram32_run0 := by decide +kernel

private def box18838_12_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_12_gram32_run0.bind (run row18838Orientation.signs 32 0x321032a82198a39782968196928692849184617498a382a3a893a25381926152653276913291427192314231932121304210321081a993a872a8a398a19743b682967296429692866194918498a382a3a893219381927290923021309320321087a9b6a893a882969286918498a382a3a8937093a253215392309320321093a8819692866194))).map Grid.toRows)
private def box18838_12_gram32_run32 : Option (Grid 12) := box18838_12_gram32_run32Rows.map Grid.ofRows
private theorem box18838_12_gram32_run32_eq : (box18838_12_gram32_run0.bind (run row18838Orientation.signs 32 0x321032a82198a39782968196928692849184617498a382a3a893a25381926152653276913291427192314231932121304210321081a993a872a8a398a19743b682967296429692866194918498a382a3a893219381927290923021309320321087a9b6a893a882969286918498a382a3a8937093a253215392309320321093a8819692866194)) = box18838_12_gram32_run32 := by decide +kernel

private def box18838_12_gram32_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_12_gram32_run32.bind (run row18838Orientation.signs 32 0x321032a82198a39782968196928692849184617498a382a3a893a25381926152653276913291427192314231932121304210321081a993a872a8a398a19743b6829672964296))).map Grid.toRows)
private def box18838_12_gram32_run64 : Option (Grid 12) := box18838_12_gram32_run64Rows.map Grid.ofRows
private theorem box18838_12_gram32_run64_eq : (box18838_12_gram32_run32.bind (run row18838Orientation.signs 32 0x321032a82198a39782968196928692849184617498a382a3a893a25381926152653276913291427192314231932121304210321081a993a872a8a398a19743b6829672964296)) = box18838_12_gram32_run64 := by decide +kernel

private def box18838_12_gram32_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_12_gram32_run64.bind (run row18838Orientation.signs 3 0x321032a82198))).map Grid.toRows)
private def box18838_12_gram32_run96 : Option (Grid 12) := box18838_12_gram32_run96Rows.map Grid.ofRows
private theorem box18838_12_gram32_run96_eq : (box18838_12_gram32_run64.bind (run row18838Orientation.signs 3 0x321032a82198)) = box18838_12_gram32_run96 := by decide +kernel

private theorem box18838_12_gram32_run : box18838_12_gram0_right.bind (run row18838Orientation.signs 99 0x321032a82198a39782968196928692849184617498a382a3a893a25381926152653276913291427192314231932121304210321081a993a872a8a398a19743b682967296429692866194918498a382a3a893219381927290923021309320321087a9b6a893a882969286918498a382a3a8937093a253215392309320321093a8819692866194918482a3a89376938193a2532153615265322130321093a86498908498a3a893215321303210a3b7a265215321303210a798b398a39893869083215321303210) = box18838_12_gram32_run96 :=
  run_from_eq row18838Orientation.signs 32 67 0x321032a82198a39782968196928692849184617498a382a3a893a25381926152653276913291427192314231932121304210321081a993a872a8a398a19743b682967296429692866194918498a382a3a893219381927290923021309320321087a9b6a893a882969286918498a382a3a8937093a253215392309320321093a8819692866194918482a3a89376938193a2532153615265322130321093a86498908498a3a893215321303210a3b7a265215321303210a798b398a39893869083215321303210 box18838_12_gram32_run0_eq (run_from_eq row18838Orientation.signs 32 35 0x321032a82198a39782968196928692849184617498a382a3a893a25381926152653276913291427192314231932121304210321081a993a872a8a398a19743b682967296429692866194918498a382a3a893219381927290923021309320321087a9b6a893a882969286918498a382a3a8937093a253215392309320321093a8819692866194 box18838_12_gram32_run32_eq (run_from_eq row18838Orientation.signs 32 3 0x321032a82198a39782968196928692849184617498a382a3a893a25381926152653276913291427192314231932121304210321081a993a872a8a398a19743b6829672964296 box18838_12_gram32_run64_eq (box18838_12_gram32_run96_eq)))

def box18838_12_gram32 : Tree 12 := .close 99 0x321032a82198a39782968196928692849184617498a382a3a893a25381926152653276913291427192314231932121304210321081a993a872a8a398a19743b682967296429692866194918498a382a3a893219381927290923021309320321087a9b6a893a882969286918498a382a3a8937093a253215392309320321093a8819692866194918482a3a89376938193a2532153615265322130321093a86498908498a3a893215321303210a3b7a265215321303210a798b398a39893869083215321303210
private theorem box18838_12_gram32_checked : box18838_12_gram32.checkToFrom row18838Orientation.signs (fun _ => false) box18838_12_gram0_right = true :=
  Tree.checkToFrom_close_eq box18838_12_gram32_run (by decide +kernel)

def box18838_12_gram0 : Tree 12 := .split 11 0x215321303210215321303210215321303210215365a2 8 9 (113718984572452) box18838_12_gram1 box18838_12_gram32
private theorem box18838_12_gram0_checked : box18838_12_gram0.checkToFrom row18838Orientation.signs (fun _ => false) box18838_12_start = true :=
  Tree.checkToFrom_split_eq box18838_12_gram0_run box18838_12_gram0_left_eq box18838_12_gram0_right_eq box18838_12_gram1_checked box18838_12_gram32_checked

def box18838_12 : CoherenceTree 12 := .box box18838_12_gram0

theorem box18838_12_checked : box18838_12.withAngles row18838Pattern row18838Orientation.signs row18838Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row18838Pattern) (s := row18838Orientation.signs) (cuts := row18838Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box18838_12_gram0)
    box18838_12_start_eq box18838_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
