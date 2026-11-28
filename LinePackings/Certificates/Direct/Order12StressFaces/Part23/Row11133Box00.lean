module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11133Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11133Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11133 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11133_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11133Pattern row11133Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box11133_0_start : Option (Grid 12) := box11133_0_startRows.map Grid.ofRows
private theorem box11133_0_start_eq : (some (angleStart row11133Pattern row11133Cuts (203787883138514, 204157319045446))) = box11133_0_start := by decide +kernel

private def box11133_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_0_start.bind (run row11133Orientation.signs 10 0xb2a5a2b5b2a53210a2b5b2a52140a197a2b5b2a5))).map Grid.toRows)
private def box11133_0_gram0_run0 : Option (Grid 12) := box11133_0_gram0_run0Rows.map Grid.ofRows
private theorem box11133_0_gram0_run0_eq : (box11133_0_start.bind (run row11133Orientation.signs 10 0xb2a5a2b5b2a53210a2b5b2a52140a197a2b5b2a5)) = box11133_0_gram0_run0 := by decide +kernel

private theorem box11133_0_gram0_run : box11133_0_start.bind (run row11133Orientation.signs 10 0xb2a5a2b5b2a53210a2b5b2a52140a197a2b5b2a5) = box11133_0_gram0_run0 :=
  box11133_0_gram0_run0_eq

private def box11133_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_0_gram0_run0 0 0 3 6 (108883598559678) false).map Grid.toRows)
private def box11133_0_gram0_left : Option (Grid 12) := box11133_0_gram0_leftRows.map Grid.ofRows
private theorem box11133_0_gram0_left_eq : splitChild? row11133Orientation.signs box11133_0_gram0_run0 0 0 3 6 (108883598559678) false = box11133_0_gram0_left := by decide +kernel

private def box11133_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_0_gram0_run0 0 0 3 6 (108883598559678) true).map Grid.toRows)
private def box11133_0_gram0_right : Option (Grid 12) := box11133_0_gram0_rightRows.map Grid.ofRows
private theorem box11133_0_gram0_right_eq : splitChild? row11133Orientation.signs box11133_0_gram0_run0 0 0 3 6 (108883598559678) true = box11133_0_gram0_right := by decide +kernel

private theorem box11133_0_gram1_run : box11133_0_gram0_left.bind (run row11133Orientation.signs 0 0x0) = box11133_0_gram0_left :=
  run_from_zero row11133Orientation.signs 0 box11133_0_gram0_left

private def box11133_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_0_gram0_left 0 0 3 4 (98629372087334) false).map Grid.toRows)
private def box11133_0_gram1_left : Option (Grid 12) := box11133_0_gram1_leftRows.map Grid.ofRows
private theorem box11133_0_gram1_left_eq : splitChild? row11133Orientation.signs box11133_0_gram0_left 0 0 3 4 (98629372087334) false = box11133_0_gram1_left := by decide +kernel

private def box11133_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_0_gram0_left 0 0 3 4 (98629372087334) true).map Grid.toRows)
private def box11133_0_gram1_right : Option (Grid 12) := box11133_0_gram1_rightRows.map Grid.ofRows
private theorem box11133_0_gram1_right_eq : splitChild? row11133Orientation.signs box11133_0_gram0_left 0 0 3 4 (98629372087334) true = box11133_0_gram1_right := by decide +kernel

private theorem box11133_0_gram2_run : box11133_0_gram1_left.bind (run row11133Orientation.signs 0 0x0) = box11133_0_gram1_left :=
  run_from_zero row11133Orientation.signs 0 box11133_0_gram1_left

private def box11133_0_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_0_gram1_left 0 0 3 6 (61246738316794) false).map Grid.toRows)
private def box11133_0_gram2_left : Option (Grid 12) := box11133_0_gram2_leftRows.map Grid.ofRows
private theorem box11133_0_gram2_left_eq : splitChild? row11133Orientation.signs box11133_0_gram1_left 0 0 3 6 (61246738316794) false = box11133_0_gram2_left := by decide +kernel

private def box11133_0_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_0_gram1_left 0 0 3 6 (61246738316794) true).map Grid.toRows)
private def box11133_0_gram2_right : Option (Grid 12) := box11133_0_gram2_rightRows.map Grid.ofRows
private theorem box11133_0_gram2_right_eq : splitChild? row11133Orientation.signs box11133_0_gram1_left 0 0 3 6 (61246738316794) true = box11133_0_gram2_right := by decide +kernel

private def box11133_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_0_gram2_left.bind (run row11133Orientation.signs 2 0x70636031))).map Grid.toRows)
private def box11133_0_gram3_run0 : Option (Grid 12) := box11133_0_gram3_run0Rows.map Grid.ofRows
private theorem box11133_0_gram3_run0_eq : (box11133_0_gram2_left.bind (run row11133Orientation.signs 2 0x70636031)) = box11133_0_gram3_run0 := by decide +kernel

private theorem box11133_0_gram3_run : box11133_0_gram2_left.bind (run row11133Orientation.signs 2 0x70636031) = box11133_0_gram3_run0 :=
  box11133_0_gram3_run0_eq

private def box11133_0_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_0_gram3_run0 0 0 3 4 (56119625080622) false).map Grid.toRows)
private def box11133_0_gram3_left : Option (Grid 12) := box11133_0_gram3_leftRows.map Grid.ofRows
private theorem box11133_0_gram3_left_eq : splitChild? row11133Orientation.signs box11133_0_gram3_run0 0 0 3 4 (56119625080622) false = box11133_0_gram3_left := by decide +kernel

private def box11133_0_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_0_gram3_run0 0 0 3 4 (56119625080622) true).map Grid.toRows)
private def box11133_0_gram3_right : Option (Grid 12) := box11133_0_gram3_rightRows.map Grid.ofRows
private theorem box11133_0_gram3_right_eq : splitChild? row11133Orientation.signs box11133_0_gram3_run0 0 0 3 4 (56119625080622) true = box11133_0_gram3_right := by decide +kernel

private def box11133_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_0_gram3_left.bind (run row11133Orientation.signs 15 0x439884b3b3423210b2a521633210a2b52163b24332402140b39893644031))).map Grid.toRows)
private def box11133_0_gram4_run0 : Option (Grid 12) := box11133_0_gram4_run0Rows.map Grid.ofRows
private theorem box11133_0_gram4_run0_eq : (box11133_0_gram3_left.bind (run row11133Orientation.signs 15 0x439884b3b3423210b2a521633210a2b52163b24332402140b39893644031)) = box11133_0_gram4_run0 := by decide +kernel

private theorem box11133_0_gram4_run : box11133_0_gram3_left.bind (run row11133Orientation.signs 15 0x439884b3b3423210b2a521633210a2b52163b24332402140b39893644031) = box11133_0_gram4_run0 :=
  box11133_0_gram4_run0_eq

def box11133_0_gram4 : Tree 12 := .close 15 0x439884b3b3423210b2a521633210a2b52163b24332402140b39893644031
private theorem box11133_0_gram4_checked : box11133_0_gram4.checkToFrom row11133Orientation.signs (fun _ => false) box11133_0_gram3_left = true :=
  Tree.checkToFrom_close_eq box11133_0_gram4_run (by decide +kernel)

private def box11133_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_0_gram3_right.bind (run row11133Orientation.signs 26 0xa983a3b2a8b0b398b9a7a097b2a5b0439043b742a342b042a0427261213093b8a2b5b073b243b34232407430b398936490414031))).map Grid.toRows)
private def box11133_0_gram5_run0 : Option (Grid 12) := box11133_0_gram5_run0Rows.map Grid.ofRows
private theorem box11133_0_gram5_run0_eq : (box11133_0_gram3_right.bind (run row11133Orientation.signs 26 0xa983a3b2a8b0b398b9a7a097b2a5b0439043b742a342b042a0427261213093b8a2b5b073b243b34232407430b398936490414031)) = box11133_0_gram5_run0 := by decide +kernel

private theorem box11133_0_gram5_run : box11133_0_gram3_right.bind (run row11133Orientation.signs 26 0xa983a3b2a8b0b398b9a7a097b2a5b0439043b742a342b042a0427261213093b8a2b5b073b243b34232407430b398936490414031) = box11133_0_gram5_run0 :=
  box11133_0_gram5_run0_eq

def box11133_0_gram5 : Tree 12 := .close 26 0xa983a3b2a8b0b398b9a7a097b2a5b0439043b742a342b042a0427261213093b8a2b5b073b243b34232407430b398936490414031
private theorem box11133_0_gram5_checked : box11133_0_gram5.checkToFrom row11133Orientation.signs (fun _ => false) box11133_0_gram3_right = true :=
  Tree.checkToFrom_close_eq box11133_0_gram5_run (by decide +kernel)

def box11133_0_gram3 : Tree 12 := .split 2 0x70636031 3 4 (56119625080622) box11133_0_gram4 box11133_0_gram5
private theorem box11133_0_gram3_checked : box11133_0_gram3.checkToFrom row11133Orientation.signs (fun _ => false) box11133_0_gram2_left = true :=
  Tree.checkToFrom_split_eq box11133_0_gram3_run box11133_0_gram3_left_eq box11133_0_gram3_right_eq box11133_0_gram4_checked box11133_0_gram5_checked

private theorem box11133_0_gram6_run : box11133_0_gram2_right.bind (run row11133Orientation.signs 0 0x0) = box11133_0_gram2_right :=
  run_from_zero row11133Orientation.signs 0 box11133_0_gram2_right

private def box11133_0_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_0_gram2_right 0 0 3 4 (56119625080622) false).map Grid.toRows)
private def box11133_0_gram6_left : Option (Grid 12) := box11133_0_gram6_leftRows.map Grid.ofRows
private theorem box11133_0_gram6_left_eq : splitChild? row11133Orientation.signs box11133_0_gram2_right 0 0 3 4 (56119625080622) false = box11133_0_gram6_left := by decide +kernel

private def box11133_0_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_0_gram2_right 0 0 3 4 (56119625080622) true).map Grid.toRows)
private def box11133_0_gram6_right : Option (Grid 12) := box11133_0_gram6_rightRows.map Grid.ofRows
private theorem box11133_0_gram6_right_eq : splitChild? row11133Orientation.signs box11133_0_gram2_right 0 0 3 4 (56119625080622) true = box11133_0_gram6_right := by decide +kernel

private def box11133_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_0_gram6_left.bind (run row11133Orientation.signs 7 0xb2a5a2b5b2a5a2b5b24332404031))).map Grid.toRows)
private def box11133_0_gram7_run0 : Option (Grid 12) := box11133_0_gram7_run0Rows.map Grid.ofRows
private theorem box11133_0_gram7_run0_eq : (box11133_0_gram6_left.bind (run row11133Orientation.signs 7 0xb2a5a2b5b2a5a2b5b24332404031)) = box11133_0_gram7_run0 := by decide +kernel

private theorem box11133_0_gram7_run : box11133_0_gram6_left.bind (run row11133Orientation.signs 7 0xb2a5a2b5b2a5a2b5b24332404031) = box11133_0_gram7_run0 :=
  box11133_0_gram7_run0_eq

private def box11133_0_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_0_gram7_run0 0 0 3 6 (85065168438236) false).map Grid.toRows)
private def box11133_0_gram7_left : Option (Grid 12) := box11133_0_gram7_leftRows.map Grid.ofRows
private theorem box11133_0_gram7_left_eq : splitChild? row11133Orientation.signs box11133_0_gram7_run0 0 0 3 6 (85065168438236) false = box11133_0_gram7_left := by decide +kernel

private def box11133_0_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_0_gram7_run0 0 0 3 6 (85065168438236) true).map Grid.toRows)
private def box11133_0_gram7_right : Option (Grid 12) := box11133_0_gram7_rightRows.map Grid.ofRows
private theorem box11133_0_gram7_right_eq : splitChild? row11133Orientation.signs box11133_0_gram7_run0 0 0 3 6 (85065168438236) true = box11133_0_gram7_right := by decide +kernel

private theorem box11133_0_gram8_run : box11133_0_gram7_left.bind (run row11133Orientation.signs 0 0x0) = box11133_0_gram7_left :=
  run_from_zero row11133Orientation.signs 0 box11133_0_gram7_left

private def box11133_0_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_0_gram7_left 0 0 3 4 (34864751577266) false).map Grid.toRows)
private def box11133_0_gram8_left : Option (Grid 12) := box11133_0_gram8_leftRows.map Grid.ofRows
private theorem box11133_0_gram8_left_eq : splitChild? row11133Orientation.signs box11133_0_gram7_left 0 0 3 4 (34864751577266) false = box11133_0_gram8_left := by decide +kernel

private def box11133_0_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_0_gram7_left 0 0 3 4 (34864751577266) true).map Grid.toRows)
private def box11133_0_gram8_right : Option (Grid 12) := box11133_0_gram8_rightRows.map Grid.ofRows
private theorem box11133_0_gram8_right_eq : splitChild? row11133Orientation.signs box11133_0_gram7_left 0 0 3 4 (34864751577266) true = box11133_0_gram8_right := by decide +kernel

private def box11133_0_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_0_gram8_left.bind (run row11133Orientation.signs 12 0xb0848493b043b342b0423240b3989364b243b043b3424031))).map Grid.toRows)
private def box11133_0_gram9_run0 : Option (Grid 12) := box11133_0_gram9_run0Rows.map Grid.ofRows
private theorem box11133_0_gram9_run0_eq : (box11133_0_gram8_left.bind (run row11133Orientation.signs 12 0xb0848493b043b342b0423240b3989364b243b043b3424031)) = box11133_0_gram9_run0 := by decide +kernel

private theorem box11133_0_gram9_run : box11133_0_gram8_left.bind (run row11133Orientation.signs 12 0xb0848493b043b342b0423240b3989364b243b043b3424031) = box11133_0_gram9_run0 :=
  box11133_0_gram9_run0_eq

def box11133_0_gram9 : Tree 12 := .close 12 0xb0848493b043b342b0423240b3989364b243b043b3424031
private theorem box11133_0_gram9_checked : box11133_0_gram9.checkToFrom row11133Orientation.signs (fun _ => false) box11133_0_gram8_left = true :=
  Tree.checkToFrom_close_eq box11133_0_gram9_run (by decide +kernel)

private def box11133_0_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_0_gram8_right.bind (run row11133Orientation.signs 12 0xb964b983b643b652b342b4323240b3989364b24340313240))).map Grid.toRows)
private def box11133_0_gram10_run0 : Option (Grid 12) := box11133_0_gram10_run0Rows.map Grid.ofRows
private theorem box11133_0_gram10_run0_eq : (box11133_0_gram8_right.bind (run row11133Orientation.signs 12 0xb964b983b643b652b342b4323240b3989364b24340313240)) = box11133_0_gram10_run0 := by decide +kernel

private theorem box11133_0_gram10_run : box11133_0_gram8_right.bind (run row11133Orientation.signs 12 0xb964b983b643b652b342b4323240b3989364b24340313240) = box11133_0_gram10_run0 :=
  box11133_0_gram10_run0_eq

def box11133_0_gram10 : Tree 12 := .close 12 0xb964b983b643b652b342b4323240b3989364b24340313240
private theorem box11133_0_gram10_checked : box11133_0_gram10.checkToFrom row11133Orientation.signs (fun _ => false) box11133_0_gram8_right = true :=
  Tree.checkToFrom_close_eq box11133_0_gram10_run (by decide +kernel)

def box11133_0_gram8 : Tree 12 := .split 0 0x0 3 4 (34864751577266) box11133_0_gram9 box11133_0_gram10
private theorem box11133_0_gram8_checked : box11133_0_gram8.checkToFrom row11133Orientation.signs (fun _ => false) box11133_0_gram7_left = true :=
  Tree.checkToFrom_split_eq box11133_0_gram8_run box11133_0_gram8_left_eq box11133_0_gram8_right_eq box11133_0_gram9_checked box11133_0_gram10_checked

private theorem box11133_0_gram11_run : box11133_0_gram7_right.bind (run row11133Orientation.signs 0 0x0) = box11133_0_gram7_right :=
  run_from_zero row11133Orientation.signs 0 box11133_0_gram7_right

private def box11133_0_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_0_gram7_right 0 0 3 4 (34864751577266) false).map Grid.toRows)
private def box11133_0_gram11_left : Option (Grid 12) := box11133_0_gram11_leftRows.map Grid.ofRows
private theorem box11133_0_gram11_left_eq : splitChild? row11133Orientation.signs box11133_0_gram7_right 0 0 3 4 (34864751577266) false = box11133_0_gram11_left := by decide +kernel

private def box11133_0_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_0_gram7_right 0 0 3 4 (34864751577266) true).map Grid.toRows)
private def box11133_0_gram11_right : Option (Grid 12) := box11133_0_gram11_rightRows.map Grid.ofRows
private theorem box11133_0_gram11_right_eq : splitChild? row11133Orientation.signs box11133_0_gram7_right 0 0 3 4 (34864751577266) true = box11133_0_gram11_right := by decide +kernel

private def box11133_0_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_0_gram11_left.bind (run row11133Orientation.signs 7 0x83b4b3848493b342324093644031))).map Grid.toRows)
private def box11133_0_gram12_run0 : Option (Grid 12) := box11133_0_gram12_run0Rows.map Grid.ofRows
private theorem box11133_0_gram12_run0_eq : (box11133_0_gram11_left.bind (run row11133Orientation.signs 7 0x83b4b3848493b342324093644031)) = box11133_0_gram12_run0 := by decide +kernel

private theorem box11133_0_gram12_run : box11133_0_gram11_left.bind (run row11133Orientation.signs 7 0x83b4b3848493b342324093644031) = box11133_0_gram12_run0 :=
  box11133_0_gram12_run0_eq

def box11133_0_gram12 : Tree 12 := .close 7 0x83b4b3848493b342324093644031
private theorem box11133_0_gram12_checked : box11133_0_gram12.checkToFrom row11133Orientation.signs (fun _ => false) box11133_0_gram11_left = true :=
  Tree.checkToFrom_close_eq box11133_0_gram12_run (by decide +kernel)

private def box11133_0_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_0_gram11_right.bind (run row11133Orientation.signs 10 0xb2a5a2737263b243a3423240a2b5b24340313240))).map Grid.toRows)
private def box11133_0_gram13_run0 : Option (Grid 12) := box11133_0_gram13_run0Rows.map Grid.ofRows
private theorem box11133_0_gram13_run0_eq : (box11133_0_gram11_right.bind (run row11133Orientation.signs 10 0xb2a5a2737263b243a3423240a2b5b24340313240)) = box11133_0_gram13_run0 := by decide +kernel

private theorem box11133_0_gram13_run : box11133_0_gram11_right.bind (run row11133Orientation.signs 10 0xb2a5a2737263b243a3423240a2b5b24340313240) = box11133_0_gram13_run0 :=
  box11133_0_gram13_run0_eq

def box11133_0_gram13 : Tree 12 := .close 10 0xb2a5a2737263b243a3423240a2b5b24340313240
private theorem box11133_0_gram13_checked : box11133_0_gram13.checkToFrom row11133Orientation.signs (fun _ => false) box11133_0_gram11_right = true :=
  Tree.checkToFrom_close_eq box11133_0_gram13_run (by decide +kernel)

def box11133_0_gram11 : Tree 12 := .split 0 0x0 3 4 (34864751577266) box11133_0_gram12 box11133_0_gram13
private theorem box11133_0_gram11_checked : box11133_0_gram11.checkToFrom row11133Orientation.signs (fun _ => false) box11133_0_gram7_right = true :=
  Tree.checkToFrom_split_eq box11133_0_gram11_run box11133_0_gram11_left_eq box11133_0_gram11_right_eq box11133_0_gram12_checked box11133_0_gram13_checked

def box11133_0_gram7 : Tree 12 := .split 7 0xb2a5a2b5b2a5a2b5b24332404031 3 6 (85065168438236) box11133_0_gram8 box11133_0_gram11
private theorem box11133_0_gram7_checked : box11133_0_gram7.checkToFrom row11133Orientation.signs (fun _ => false) box11133_0_gram6_left = true :=
  Tree.checkToFrom_split_eq box11133_0_gram7_run box11133_0_gram7_left_eq box11133_0_gram7_right_eq box11133_0_gram8_checked box11133_0_gram11_checked

private def box11133_0_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_0_gram6_right.bind (run row11133Orientation.signs 28 0x432032a993b8b398b9a7a2b5b2a5b243a3729362b742b342a3427432726132407430a2b5926472634263b243924321437032324093644031))).map Grid.toRows)
private def box11133_0_gram14_run0 : Option (Grid 12) := box11133_0_gram14_run0Rows.map Grid.ofRows
private theorem box11133_0_gram14_run0_eq : (box11133_0_gram6_right.bind (run row11133Orientation.signs 28 0x432032a993b8b398b9a7a2b5b2a5b243a3729362b742b342a3427432726132407430a2b5926472634263b243924321437032324093644031)) = box11133_0_gram14_run0 := by decide +kernel

private theorem box11133_0_gram14_run : box11133_0_gram6_right.bind (run row11133Orientation.signs 28 0x432032a993b8b398b9a7a2b5b2a5b243a3729362b742b342a3427432726132407430a2b5926472634263b243924321437032324093644031) = box11133_0_gram14_run0 :=
  box11133_0_gram14_run0_eq

def box11133_0_gram14 : Tree 12 := .close 28 0x432032a993b8b398b9a7a2b5b2a5b243a3729362b742b342a3427432726132407430a2b5926472634263b243924321437032324093644031
private theorem box11133_0_gram14_checked : box11133_0_gram14.checkToFrom row11133Orientation.signs (fun _ => false) box11133_0_gram6_right = true :=
  Tree.checkToFrom_close_eq box11133_0_gram14_run (by decide +kernel)

def box11133_0_gram6 : Tree 12 := .split 0 0x0 3 4 (56119625080622) box11133_0_gram7 box11133_0_gram14
private theorem box11133_0_gram6_checked : box11133_0_gram6.checkToFrom row11133Orientation.signs (fun _ => false) box11133_0_gram2_right = true :=
  Tree.checkToFrom_split_eq box11133_0_gram6_run box11133_0_gram6_left_eq box11133_0_gram6_right_eq box11133_0_gram7_checked box11133_0_gram14_checked

def box11133_0_gram2 : Tree 12 := .split 0 0x0 3 6 (61246738316794) box11133_0_gram3 box11133_0_gram6
private theorem box11133_0_gram2_checked : box11133_0_gram2.checkToFrom row11133Orientation.signs (fun _ => false) box11133_0_gram1_left = true :=
  Tree.checkToFrom_split_eq box11133_0_gram2_run box11133_0_gram2_left_eq box11133_0_gram2_right_eq box11133_0_gram3_checked box11133_0_gram6_checked

private def box11133_0_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_0_gram1_right.bind (run row11133Orientation.signs 1 0x3041))).map Grid.toRows)
private def box11133_0_gram15_run0 : Option (Grid 12) := box11133_0_gram15_run0Rows.map Grid.ofRows
private theorem box11133_0_gram15_run0_eq : (box11133_0_gram1_right.bind (run row11133Orientation.signs 1 0x3041)) = box11133_0_gram15_run0 := by decide +kernel

private theorem box11133_0_gram15_run : box11133_0_gram1_right.bind (run row11133Orientation.signs 1 0x3041) = box11133_0_gram15_run0 :=
  box11133_0_gram15_run0_eq

def box11133_0_gram15 : Tree 12 := .close 1 0x3041
private theorem box11133_0_gram15_checked : box11133_0_gram15.checkToFrom row11133Orientation.signs (fun _ => false) box11133_0_gram1_right = true :=
  Tree.checkToFrom_close_eq box11133_0_gram15_run (by decide +kernel)

def box11133_0_gram1 : Tree 12 := .split 0 0x0 3 4 (98629372087334) box11133_0_gram2 box11133_0_gram15
private theorem box11133_0_gram1_checked : box11133_0_gram1.checkToFrom row11133Orientation.signs (fun _ => false) box11133_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box11133_0_gram1_run box11133_0_gram1_left_eq box11133_0_gram1_right_eq box11133_0_gram2_checked box11133_0_gram15_checked

private def box11133_0_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_0_gram0_right.bind (run row11133Orientation.signs 1 0xa643))).map Grid.toRows)
private def box11133_0_gram16_run0 : Option (Grid 12) := box11133_0_gram16_run0Rows.map Grid.ofRows
private theorem box11133_0_gram16_run0_eq : (box11133_0_gram0_right.bind (run row11133Orientation.signs 1 0xa643)) = box11133_0_gram16_run0 := by decide +kernel

private theorem box11133_0_gram16_run : box11133_0_gram0_right.bind (run row11133Orientation.signs 1 0xa643) = box11133_0_gram16_run0 :=
  box11133_0_gram16_run0_eq

private def box11133_0_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_0_gram16_run0 0 0 3 4 (73215840669136) false).map Grid.toRows)
private def box11133_0_gram16_left : Option (Grid 12) := box11133_0_gram16_leftRows.map Grid.ofRows
private theorem box11133_0_gram16_left_eq : splitChild? row11133Orientation.signs box11133_0_gram16_run0 0 0 3 4 (73215840669136) false = box11133_0_gram16_left := by decide +kernel

private def box11133_0_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_0_gram16_run0 0 0 3 4 (73215840669136) true).map Grid.toRows)
private def box11133_0_gram16_right : Option (Grid 12) := box11133_0_gram16_rightRows.map Grid.ofRows
private theorem box11133_0_gram16_right_eq : splitChild? row11133Orientation.signs box11133_0_gram16_run0 0 0 3 4 (73215840669136) true = box11133_0_gram16_right := by decide +kernel

private def box11133_0_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_0_gram16_left.bind (run row11133Orientation.signs 2 0x32404031))).map Grid.toRows)
private def box11133_0_gram17_run0 : Option (Grid 12) := box11133_0_gram17_run0Rows.map Grid.ofRows
private theorem box11133_0_gram17_run0_eq : (box11133_0_gram16_left.bind (run row11133Orientation.signs 2 0x32404031)) = box11133_0_gram17_run0 := by decide +kernel

private theorem box11133_0_gram17_run : box11133_0_gram16_left.bind (run row11133Orientation.signs 2 0x32404031) = box11133_0_gram17_run0 :=
  box11133_0_gram17_run0_eq

private def box11133_0_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_0_gram17_run0 0 0 3 6 (146430329448707) false).map Grid.toRows)
private def box11133_0_gram17_left : Option (Grid 12) := box11133_0_gram17_leftRows.map Grid.ofRows
private theorem box11133_0_gram17_left_eq : splitChild? row11133Orientation.signs box11133_0_gram17_run0 0 0 3 6 (146430329448707) false = box11133_0_gram17_left := by decide +kernel

private def box11133_0_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_0_gram17_run0 0 0 3 6 (146430329448707) true).map Grid.toRows)
private def box11133_0_gram17_right : Option (Grid 12) := box11133_0_gram17_rightRows.map Grid.ofRows
private theorem box11133_0_gram17_right_eq : splitChild? row11133Orientation.signs box11133_0_gram17_run0 0 0 3 6 (146430329448707) true = box11133_0_gram17_right := by decide +kernel

private def box11133_0_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_0_gram17_left.bind (run row11133Orientation.signs 1 0xa376))).map Grid.toRows)
private def box11133_0_gram18_run0 : Option (Grid 12) := box11133_0_gram18_run0Rows.map Grid.ofRows
private theorem box11133_0_gram18_run0_eq : (box11133_0_gram17_left.bind (run row11133Orientation.signs 1 0xa376)) = box11133_0_gram18_run0 := by decide +kernel

private theorem box11133_0_gram18_run : box11133_0_gram17_left.bind (run row11133Orientation.signs 1 0xa376) = box11133_0_gram18_run0 :=
  box11133_0_gram18_run0_eq

private def box11133_0_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_0_gram18_run0 0 0 3 4 (43412859371523) false).map Grid.toRows)
private def box11133_0_gram18_left : Option (Grid 12) := box11133_0_gram18_leftRows.map Grid.ofRows
private theorem box11133_0_gram18_left_eq : splitChild? row11133Orientation.signs box11133_0_gram18_run0 0 0 3 4 (43412859371523) false = box11133_0_gram18_left := by decide +kernel

private def box11133_0_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_0_gram18_run0 0 0 3 4 (43412859371523) true).map Grid.toRows)
private def box11133_0_gram18_right : Option (Grid 12) := box11133_0_gram18_rightRows.map Grid.ofRows
private theorem box11133_0_gram18_right_eq : splitChild? row11133Orientation.signs box11133_0_gram18_run0 0 0 3 4 (43412859371523) true = box11133_0_gram18_right := by decide +kernel

private def box11133_0_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_0_gram18_left.bind (run row11133Orientation.signs 28 0x93b4b38484b38493b983b34293b8b398b9a793a7b2a5a964a673a643b742b342a3427432a2b5b2a57263b2433240a397a2b59364b2434031))).map Grid.toRows)
private def box11133_0_gram19_run0 : Option (Grid 12) := box11133_0_gram19_run0Rows.map Grid.ofRows
private theorem box11133_0_gram19_run0_eq : (box11133_0_gram18_left.bind (run row11133Orientation.signs 28 0x93b4b38484b38493b983b34293b8b398b9a793a7b2a5a964a673a643b742b342a3427432a2b5b2a57263b2433240a397a2b59364b2434031)) = box11133_0_gram19_run0 := by decide +kernel

private theorem box11133_0_gram19_run : box11133_0_gram18_left.bind (run row11133Orientation.signs 28 0x93b4b38484b38493b983b34293b8b398b9a793a7b2a5a964a673a643b742b342a3427432a2b5b2a57263b2433240a397a2b59364b2434031) = box11133_0_gram19_run0 :=
  box11133_0_gram19_run0_eq

def box11133_0_gram19 : Tree 12 := .close 28 0x93b4b38484b38493b983b34293b8b398b9a793a7b2a5a964a673a643b742b342a3427432a2b5b2a57263b2433240a397a2b59364b2434031
private theorem box11133_0_gram19_checked : box11133_0_gram19.checkToFrom row11133Orientation.signs (fun _ => false) box11133_0_gram18_left = true :=
  Tree.checkToFrom_close_eq box11133_0_gram19_run (by decide +kernel)

private def box11133_0_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_0_gram18_right.bind (run row11133Orientation.signs 3 0x432032644031))).map Grid.toRows)
private def box11133_0_gram20_run0 : Option (Grid 12) := box11133_0_gram20_run0Rows.map Grid.ofRows
private theorem box11133_0_gram20_run0_eq : (box11133_0_gram18_right.bind (run row11133Orientation.signs 3 0x432032644031)) = box11133_0_gram20_run0 := by decide +kernel

private theorem box11133_0_gram20_run : box11133_0_gram18_right.bind (run row11133Orientation.signs 3 0x432032644031) = box11133_0_gram20_run0 :=
  box11133_0_gram20_run0_eq

def box11133_0_gram20 : Tree 12 := .close 3 0x432032644031
private theorem box11133_0_gram20_checked : box11133_0_gram20.checkToFrom row11133Orientation.signs (fun _ => false) box11133_0_gram18_right = true :=
  Tree.checkToFrom_close_eq box11133_0_gram20_run (by decide +kernel)

def box11133_0_gram18 : Tree 12 := .split 1 0xa376 3 4 (43412859371523) box11133_0_gram19 box11133_0_gram20
private theorem box11133_0_gram18_checked : box11133_0_gram18.checkToFrom row11133Orientation.signs (fun _ => false) box11133_0_gram17_left = true :=
  Tree.checkToFrom_split_eq box11133_0_gram18_run box11133_0_gram18_left_eq box11133_0_gram18_right_eq box11133_0_gram19_checked box11133_0_gram20_checked

private def box11133_0_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_0_gram17_right.bind (run row11133Orientation.signs 18 0x21a5a1b4a24351724362b14251427261324142302130a39793643264b183816343623261))).map Grid.toRows)
private def box11133_0_gram21_run0 : Option (Grid 12) := box11133_0_gram21_run0Rows.map Grid.ofRows
private theorem box11133_0_gram21_run0_eq : (box11133_0_gram17_right.bind (run row11133Orientation.signs 18 0x21a5a1b4a24351724362b14251427261324142302130a39793643264b183816343623261)) = box11133_0_gram21_run0 := by decide +kernel

private theorem box11133_0_gram21_run : box11133_0_gram17_right.bind (run row11133Orientation.signs 18 0x21a5a1b4a24351724362b14251427261324142302130a39793643264b183816343623261) = box11133_0_gram21_run0 :=
  box11133_0_gram21_run0_eq

def box11133_0_gram21 : Tree 12 := .close 18 0x21a5a1b4a24351724362b14251427261324142302130a39793643264b183816343623261
private theorem box11133_0_gram21_checked : box11133_0_gram21.checkToFrom row11133Orientation.signs (fun _ => false) box11133_0_gram17_right = true :=
  Tree.checkToFrom_close_eq box11133_0_gram21_run (by decide +kernel)

def box11133_0_gram17 : Tree 12 := .split 2 0x32404031 3 6 (146430329448707) box11133_0_gram18 box11133_0_gram21
private theorem box11133_0_gram17_checked : box11133_0_gram17.checkToFrom row11133Orientation.signs (fun _ => false) box11133_0_gram16_left = true :=
  Tree.checkToFrom_split_eq box11133_0_gram17_run box11133_0_gram17_left_eq box11133_0_gram17_right_eq box11133_0_gram18_checked box11133_0_gram21_checked

private def box11133_0_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_0_gram16_right.bind (run row11133Orientation.signs 3 0x432032644031))).map Grid.toRows)
private def box11133_0_gram22_run0 : Option (Grid 12) := box11133_0_gram22_run0Rows.map Grid.ofRows
private theorem box11133_0_gram22_run0_eq : (box11133_0_gram16_right.bind (run row11133Orientation.signs 3 0x432032644031)) = box11133_0_gram22_run0 := by decide +kernel

private theorem box11133_0_gram22_run : box11133_0_gram16_right.bind (run row11133Orientation.signs 3 0x432032644031) = box11133_0_gram22_run0 :=
  box11133_0_gram22_run0_eq

def box11133_0_gram22 : Tree 12 := .close 3 0x432032644031
private theorem box11133_0_gram22_checked : box11133_0_gram22.checkToFrom row11133Orientation.signs (fun _ => false) box11133_0_gram16_right = true :=
  Tree.checkToFrom_close_eq box11133_0_gram22_run (by decide +kernel)

def box11133_0_gram16 : Tree 12 := .split 1 0xa643 3 4 (73215840669136) box11133_0_gram17 box11133_0_gram22
private theorem box11133_0_gram16_checked : box11133_0_gram16.checkToFrom row11133Orientation.signs (fun _ => false) box11133_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box11133_0_gram16_run box11133_0_gram16_left_eq box11133_0_gram16_right_eq box11133_0_gram17_checked box11133_0_gram22_checked

def box11133_0_gram0 : Tree 12 := .split 10 0xb2a5a2b5b2a53210a2b5b2a52140a197a2b5b2a5 3 6 (108883598559678) box11133_0_gram1 box11133_0_gram16
private theorem box11133_0_gram0_checked : box11133_0_gram0.checkToFrom row11133Orientation.signs (fun _ => false) box11133_0_start = true :=
  Tree.checkToFrom_split_eq box11133_0_gram0_run box11133_0_gram0_left_eq box11133_0_gram0_right_eq box11133_0_gram1_checked box11133_0_gram16_checked

def box11133_0 : CoherenceTree 12 := .box box11133_0_gram0

theorem box11133_0_checked : box11133_0.withAngles row11133Pattern row11133Orientation.signs row11133Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11133Pattern) (s := row11133Orientation.signs) (cuts := row11133Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box11133_0_gram0)
    box11133_0_start_eq box11133_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
