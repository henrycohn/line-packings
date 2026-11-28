module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11156Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11156Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11156 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11156_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11156Pattern row11156Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box11156_0_start : Option (Grid 12) := box11156_0_startRows.map Grid.ofRows
private theorem box11156_0_start_eq : (some (angleStart row11156Pattern row11156Cuts (203787883138514, 204157319045446))) = box11156_0_start := by decide +kernel

private def box11156_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_0_start.bind (run row11156Orientation.signs 3 0x321087a92140))).map Grid.toRows)
private def box11156_0_gram0_run0 : Option (Grid 12) := box11156_0_gram0_run0Rows.map Grid.ofRows
private theorem box11156_0_gram0_run0_eq : (box11156_0_start.bind (run row11156Orientation.signs 3 0x321087a92140)) = box11156_0_gram0_run0 := by decide +kernel

private theorem box11156_0_gram0_run : box11156_0_start.bind (run row11156Orientation.signs 3 0x321087a92140) = box11156_0_gram0_run0 :=
  box11156_0_gram0_run0_eq

private def box11156_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_0_gram0_run0 0 0 3 6 (108883598559678) false).map Grid.toRows)
private def box11156_0_gram0_left : Option (Grid 12) := box11156_0_gram0_leftRows.map Grid.ofRows
private theorem box11156_0_gram0_left_eq : splitChild? row11156Orientation.signs box11156_0_gram0_run0 0 0 3 6 (108883598559678) false = box11156_0_gram0_left := by decide +kernel

private def box11156_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_0_gram0_run0 0 0 3 6 (108883598559678) true).map Grid.toRows)
private def box11156_0_gram0_right : Option (Grid 12) := box11156_0_gram0_rightRows.map Grid.ofRows
private theorem box11156_0_gram0_right_eq : splitChild? row11156Orientation.signs box11156_0_gram0_run0 0 0 3 6 (108883598559678) true = box11156_0_gram0_right := by decide +kernel

private theorem box11156_0_gram1_run : box11156_0_gram0_left.bind (run row11156Orientation.signs 0 0x0) = box11156_0_gram0_left :=
  run_from_zero row11156Orientation.signs 0 box11156_0_gram0_left

private def box11156_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_0_gram0_left 0 0 3 4 (98629372087334) false).map Grid.toRows)
private def box11156_0_gram1_left : Option (Grid 12) := box11156_0_gram1_leftRows.map Grid.ofRows
private theorem box11156_0_gram1_left_eq : splitChild? row11156Orientation.signs box11156_0_gram0_left 0 0 3 4 (98629372087334) false = box11156_0_gram1_left := by decide +kernel

private def box11156_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_0_gram0_left 0 0 3 4 (98629372087334) true).map Grid.toRows)
private def box11156_0_gram1_right : Option (Grid 12) := box11156_0_gram1_rightRows.map Grid.ofRows
private theorem box11156_0_gram1_right_eq : splitChild? row11156Orientation.signs box11156_0_gram0_left 0 0 3 4 (98629372087334) true = box11156_0_gram1_right := by decide +kernel

private theorem box11156_0_gram2_run : box11156_0_gram1_left.bind (run row11156Orientation.signs 0 0x0) = box11156_0_gram1_left :=
  run_from_zero row11156Orientation.signs 0 box11156_0_gram1_left

private def box11156_0_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_0_gram1_left 0 0 3 6 (61246738316794) false).map Grid.toRows)
private def box11156_0_gram2_left : Option (Grid 12) := box11156_0_gram2_leftRows.map Grid.ofRows
private theorem box11156_0_gram2_left_eq : splitChild? row11156Orientation.signs box11156_0_gram1_left 0 0 3 6 (61246738316794) false = box11156_0_gram2_left := by decide +kernel

private def box11156_0_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_0_gram1_left 0 0 3 6 (61246738316794) true).map Grid.toRows)
private def box11156_0_gram2_right : Option (Grid 12) := box11156_0_gram2_rightRows.map Grid.ofRows
private theorem box11156_0_gram2_right_eq : splitChild? row11156Orientation.signs box11156_0_gram1_left 0 0 3 6 (61246738316794) true = box11156_0_gram2_right := by decide +kernel

private theorem box11156_0_gram3_run : box11156_0_gram2_left.bind (run row11156Orientation.signs 0 0x0) = box11156_0_gram2_left :=
  run_from_zero row11156Orientation.signs 0 box11156_0_gram2_left

private def box11156_0_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_0_gram2_left 0 0 3 4 (56119625080622) false).map Grid.toRows)
private def box11156_0_gram3_left : Option (Grid 12) := box11156_0_gram3_leftRows.map Grid.ofRows
private theorem box11156_0_gram3_left_eq : splitChild? row11156Orientation.signs box11156_0_gram2_left 0 0 3 4 (56119625080622) false = box11156_0_gram3_left := by decide +kernel

private def box11156_0_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_0_gram2_left 0 0 3 4 (56119625080622) true).map Grid.toRows)
private def box11156_0_gram3_right : Option (Grid 12) := box11156_0_gram3_rightRows.map Grid.ofRows
private theorem box11156_0_gram3_right_eq : splitChild? row11156Orientation.signs box11156_0_gram2_left 0 0 3 4 (56119625080622) true = box11156_0_gram3_right := by decide +kernel

private def box11156_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_0_gram3_left.bind (run row11156Orientation.signs 32 0x439884b5b4a5b873b34254bab4a5b432321054bab4a52163b4322130321054bab4a52163b4322130321054ba2163b4322130321021632130321021633240214093644031))).map Grid.toRows)
private def box11156_0_gram4_run0 : Option (Grid 12) := box11156_0_gram4_run0Rows.map Grid.ofRows
private theorem box11156_0_gram4_run0_eq : (box11156_0_gram3_left.bind (run row11156Orientation.signs 32 0x439884b5b4a5b873b34254bab4a5b432321054bab4a52163b4322130321054bab4a52163b4322130321054ba2163b4322130321021632130321021633240214093644031)) = box11156_0_gram4_run0 := by decide +kernel

private def box11156_0_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_0_gram4_run0.bind (run row11156Orientation.signs 2 0x439884b5))).map Grid.toRows)
private def box11156_0_gram4_run32 : Option (Grid 12) := box11156_0_gram4_run32Rows.map Grid.ofRows
private theorem box11156_0_gram4_run32_eq : (box11156_0_gram4_run0.bind (run row11156Orientation.signs 2 0x439884b5)) = box11156_0_gram4_run32 := by decide +kernel

private theorem box11156_0_gram4_run : box11156_0_gram3_left.bind (run row11156Orientation.signs 34 0x439884b5b4a5b873b34254bab4a5b432321054bab4a52163b4322130321054bab4a52163b4322130321054ba2163b4322130321021632130321021633240214093644031) = box11156_0_gram4_run32 :=
  run_from_eq row11156Orientation.signs 32 2 0x439884b5b4a5b873b34254bab4a5b432321054bab4a52163b4322130321054bab4a52163b4322130321054ba2163b4322130321021632130321021633240214093644031 box11156_0_gram4_run0_eq (box11156_0_gram4_run32_eq)

def box11156_0_gram4 : Tree 12 := .close 34 0x439884b5b4a5b873b34254bab4a5b432321054bab4a52163b4322130321054bab4a52163b4322130321054ba2163b4322130321021632130321021633240214093644031
private theorem box11156_0_gram4_checked : box11156_0_gram4.checkToFrom row11156Orientation.signs (fun _ => false) box11156_0_gram3_left = true :=
  Tree.checkToFrom_close_eq box11156_0_gram4_run (by decide +kernel)

private def box11156_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_0_gram3_right.bind (run row11156Orientation.signs 12 0x4398845054bab4a5504254bab4a554bab432324093644031))).map Grid.toRows)
private def box11156_0_gram5_run0 : Option (Grid 12) := box11156_0_gram5_run0Rows.map Grid.ofRows
private theorem box11156_0_gram5_run0_eq : (box11156_0_gram3_right.bind (run row11156Orientation.signs 12 0x4398845054bab4a5504254bab4a554bab432324093644031)) = box11156_0_gram5_run0 := by decide +kernel

private theorem box11156_0_gram5_run : box11156_0_gram3_right.bind (run row11156Orientation.signs 12 0x4398845054bab4a5504254bab4a554bab432324093644031) = box11156_0_gram5_run0 :=
  box11156_0_gram5_run0_eq

def box11156_0_gram5 : Tree 12 := .close 12 0x4398845054bab4a5504254bab4a554bab432324093644031
private theorem box11156_0_gram5_checked : box11156_0_gram5.checkToFrom row11156Orientation.signs (fun _ => false) box11156_0_gram3_right = true :=
  Tree.checkToFrom_close_eq box11156_0_gram5_run (by decide +kernel)

def box11156_0_gram3 : Tree 12 := .split 0 0x0 3 4 (56119625080622) box11156_0_gram4 box11156_0_gram5
private theorem box11156_0_gram3_checked : box11156_0_gram3.checkToFrom row11156Orientation.signs (fun _ => false) box11156_0_gram2_left = true :=
  Tree.checkToFrom_split_eq box11156_0_gram3_run box11156_0_gram3_left_eq box11156_0_gram3_right_eq box11156_0_gram4_checked box11156_0_gram5_checked

private theorem box11156_0_gram6_run : box11156_0_gram2_right.bind (run row11156Orientation.signs 0 0x0) = box11156_0_gram2_right :=
  run_from_zero row11156Orientation.signs 0 box11156_0_gram2_right

private def box11156_0_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_0_gram2_right 0 0 3 4 (56119625080622) false).map Grid.toRows)
private def box11156_0_gram6_left : Option (Grid 12) := box11156_0_gram6_leftRows.map Grid.ofRows
private theorem box11156_0_gram6_left_eq : splitChild? row11156Orientation.signs box11156_0_gram2_right 0 0 3 4 (56119625080622) false = box11156_0_gram6_left := by decide +kernel

private def box11156_0_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_0_gram2_right 0 0 3 4 (56119625080622) true).map Grid.toRows)
private def box11156_0_gram6_right : Option (Grid 12) := box11156_0_gram6_rightRows.map Grid.ofRows
private theorem box11156_0_gram6_right_eq : splitChild? row11156Orientation.signs box11156_0_gram2_right 0 0 3 4 (56119625080622) true = box11156_0_gram6_right := by decide +kernel

private def box11156_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_0_gram6_left.bind (run row11156Orientation.signs 2 0x32404031))).map Grid.toRows)
private def box11156_0_gram7_run0 : Option (Grid 12) := box11156_0_gram7_run0Rows.map Grid.ofRows
private theorem box11156_0_gram7_run0_eq : (box11156_0_gram6_left.bind (run row11156Orientation.signs 2 0x32404031)) = box11156_0_gram7_run0 := by decide +kernel

private theorem box11156_0_gram7_run : box11156_0_gram6_left.bind (run row11156Orientation.signs 2 0x32404031) = box11156_0_gram7_run0 :=
  box11156_0_gram7_run0_eq

private def box11156_0_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_0_gram7_run0 0 0 3 6 (85065168438236) false).map Grid.toRows)
private def box11156_0_gram7_left : Option (Grid 12) := box11156_0_gram7_leftRows.map Grid.ofRows
private theorem box11156_0_gram7_left_eq : splitChild? row11156Orientation.signs box11156_0_gram7_run0 0 0 3 6 (85065168438236) false = box11156_0_gram7_left := by decide +kernel

private def box11156_0_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_0_gram7_run0 0 0 3 6 (85065168438236) true).map Grid.toRows)
private def box11156_0_gram7_right : Option (Grid 12) := box11156_0_gram7_rightRows.map Grid.ofRows
private theorem box11156_0_gram7_right_eq : splitChild? row11156Orientation.signs box11156_0_gram7_run0 0 0 3 6 (85065168438236) true = box11156_0_gram7_right := by decide +kernel

private def box11156_0_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_0_gram7_left.bind (run row11156Orientation.signs 2 0x91439364))).map Grid.toRows)
private def box11156_0_gram8_run0 : Option (Grid 12) := box11156_0_gram8_run0Rows.map Grid.ofRows
private theorem box11156_0_gram8_run0_eq : (box11156_0_gram7_left.bind (run row11156Orientation.signs 2 0x91439364)) = box11156_0_gram8_run0 := by decide +kernel

private theorem box11156_0_gram8_run : box11156_0_gram7_left.bind (run row11156Orientation.signs 2 0x91439364) = box11156_0_gram8_run0 :=
  box11156_0_gram8_run0_eq

private def box11156_0_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_0_gram8_run0 0 0 3 4 (34864751577266) false).map Grid.toRows)
private def box11156_0_gram8_left : Option (Grid 12) := box11156_0_gram8_leftRows.map Grid.ofRows
private theorem box11156_0_gram8_left_eq : splitChild? row11156Orientation.signs box11156_0_gram8_run0 0 0 3 4 (34864751577266) false = box11156_0_gram8_left := by decide +kernel

private def box11156_0_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_0_gram8_run0 0 0 3 4 (34864751577266) true).map Grid.toRows)
private def box11156_0_gram8_right : Option (Grid 12) := box11156_0_gram8_rightRows.map Grid.ofRows
private theorem box11156_0_gram8_right_eq : splitChild? row11156Orientation.signs box11156_0_gram8_run0 0 0 3 4 (34864751577266) true = box11156_0_gram8_right := by decide +kernel

private def box11156_0_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_0_gram8_left.bind (run row11156Orientation.signs 16 0xa643a631a398a1988193a380a09893649164814361439043a042a34190414031))).map Grid.toRows)
private def box11156_0_gram9_run0 : Option (Grid 12) := box11156_0_gram9_run0Rows.map Grid.ofRows
private theorem box11156_0_gram9_run0_eq : (box11156_0_gram8_left.bind (run row11156Orientation.signs 16 0xa643a631a398a1988193a380a09893649164814361439043a042a34190414031)) = box11156_0_gram9_run0 := by decide +kernel

private theorem box11156_0_gram9_run : box11156_0_gram8_left.bind (run row11156Orientation.signs 16 0xa643a631a398a1988193a380a09893649164814361439043a042a34190414031) = box11156_0_gram9_run0 :=
  box11156_0_gram9_run0_eq

def box11156_0_gram9 : Tree 12 := .close 16 0xa643a631a398a1988193a380a09893649164814361439043a042a34190414031
private theorem box11156_0_gram9_checked : box11156_0_gram9.checkToFrom row11156Orientation.signs (fun _ => false) box11156_0_gram8_left = true :=
  Tree.checkToFrom_close_eq box11156_0_gram9_run (by decide +kernel)

private def box11156_0_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_0_gram8_right.bind (run row11156Orientation.signs 5 0x32b77263b34232404031))).map Grid.toRows)
private def box11156_0_gram10_run0 : Option (Grid 12) := box11156_0_gram10_run0Rows.map Grid.ofRows
private theorem box11156_0_gram10_run0_eq : (box11156_0_gram8_right.bind (run row11156Orientation.signs 5 0x32b77263b34232404031)) = box11156_0_gram10_run0 := by decide +kernel

private theorem box11156_0_gram10_run : box11156_0_gram8_right.bind (run row11156Orientation.signs 5 0x32b77263b34232404031) = box11156_0_gram10_run0 :=
  box11156_0_gram10_run0_eq

def box11156_0_gram10 : Tree 12 := .close 5 0x32b77263b34232404031
private theorem box11156_0_gram10_checked : box11156_0_gram10.checkToFrom row11156Orientation.signs (fun _ => false) box11156_0_gram8_right = true :=
  Tree.checkToFrom_close_eq box11156_0_gram10_run (by decide +kernel)

def box11156_0_gram8 : Tree 12 := .split 2 0x91439364 3 4 (34864751577266) box11156_0_gram9 box11156_0_gram10
private theorem box11156_0_gram8_checked : box11156_0_gram8.checkToFrom row11156Orientation.signs (fun _ => false) box11156_0_gram7_left = true :=
  Tree.checkToFrom_split_eq box11156_0_gram8_run box11156_0_gram8_left_eq box11156_0_gram8_right_eq box11156_0_gram9_checked box11156_0_gram10_checked

private theorem box11156_0_gram11_run : box11156_0_gram7_right.bind (run row11156Orientation.signs 0 0x0) = box11156_0_gram7_right :=
  run_from_zero row11156Orientation.signs 0 box11156_0_gram7_right

private def box11156_0_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_0_gram7_right 0 0 3 4 (34864751577266) false).map Grid.toRows)
private def box11156_0_gram11_left : Option (Grid 12) := box11156_0_gram11_leftRows.map Grid.ofRows
private theorem box11156_0_gram11_left_eq : splitChild? row11156Orientation.signs box11156_0_gram7_right 0 0 3 4 (34864751577266) false = box11156_0_gram11_left := by decide +kernel

private def box11156_0_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_0_gram7_right 0 0 3 4 (34864751577266) true).map Grid.toRows)
private def box11156_0_gram11_right : Option (Grid 12) := box11156_0_gram11_rightRows.map Grid.ofRows
private theorem box11156_0_gram11_right_eq : splitChild? row11156Orientation.signs box11156_0_gram7_right 0 0 3 4 (34864751577266) true = box11156_0_gram11_right := by decide +kernel

private def box11156_0_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_0_gram11_left.bind (run row11156Orientation.signs 21 0xb172b162b13272613261213032b6b376b673b342b632b4a554bab4a5b342b142b432324054bab4324031))).map Grid.toRows)
private def box11156_0_gram12_run0 : Option (Grid 12) := box11156_0_gram12_run0Rows.map Grid.ofRows
private theorem box11156_0_gram12_run0_eq : (box11156_0_gram11_left.bind (run row11156Orientation.signs 21 0xb172b162b13272613261213032b6b376b673b342b632b4a554bab4a5b342b142b432324054bab4324031)) = box11156_0_gram12_run0 := by decide +kernel

private theorem box11156_0_gram12_run : box11156_0_gram11_left.bind (run row11156Orientation.signs 21 0xb172b162b13272613261213032b6b376b673b342b632b4a554bab4a5b342b142b432324054bab4324031) = box11156_0_gram12_run0 :=
  box11156_0_gram12_run0_eq

def box11156_0_gram12 : Tree 12 := .close 21 0xb172b162b13272613261213032b6b376b673b342b632b4a554bab4a5b342b142b432324054bab4324031
private theorem box11156_0_gram12_checked : box11156_0_gram12.checkToFrom row11156Orientation.signs (fun _ => false) box11156_0_gram11_left = true :=
  Tree.checkToFrom_close_eq box11156_0_gram12_run (by decide +kernel)

private def box11156_0_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_0_gram11_right.bind (run row11156Orientation.signs 5 0xb2737263b34232404031))).map Grid.toRows)
private def box11156_0_gram13_run0 : Option (Grid 12) := box11156_0_gram13_run0Rows.map Grid.ofRows
private theorem box11156_0_gram13_run0_eq : (box11156_0_gram11_right.bind (run row11156Orientation.signs 5 0xb2737263b34232404031)) = box11156_0_gram13_run0 := by decide +kernel

private theorem box11156_0_gram13_run : box11156_0_gram11_right.bind (run row11156Orientation.signs 5 0xb2737263b34232404031) = box11156_0_gram13_run0 :=
  box11156_0_gram13_run0_eq

def box11156_0_gram13 : Tree 12 := .close 5 0xb2737263b34232404031
private theorem box11156_0_gram13_checked : box11156_0_gram13.checkToFrom row11156Orientation.signs (fun _ => false) box11156_0_gram11_right = true :=
  Tree.checkToFrom_close_eq box11156_0_gram13_run (by decide +kernel)

def box11156_0_gram11 : Tree 12 := .split 0 0x0 3 4 (34864751577266) box11156_0_gram12 box11156_0_gram13
private theorem box11156_0_gram11_checked : box11156_0_gram11.checkToFrom row11156Orientation.signs (fun _ => false) box11156_0_gram7_right = true :=
  Tree.checkToFrom_split_eq box11156_0_gram11_run box11156_0_gram11_left_eq box11156_0_gram11_right_eq box11156_0_gram12_checked box11156_0_gram13_checked

def box11156_0_gram7 : Tree 12 := .split 2 0x32404031 3 6 (85065168438236) box11156_0_gram8 box11156_0_gram11
private theorem box11156_0_gram7_checked : box11156_0_gram7.checkToFrom row11156Orientation.signs (fun _ => false) box11156_0_gram6_left = true :=
  Tree.checkToFrom_split_eq box11156_0_gram7_run box11156_0_gram7_left_eq box11156_0_gram7_right_eq box11156_0_gram8_checked box11156_0_gram11_checked

private def box11156_0_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_0_gram6_right.bind (run row11156Orientation.signs 13 0x73b2b372b34272613240b4a5726354ba42632143b43232404031))).map Grid.toRows)
private def box11156_0_gram14_run0 : Option (Grid 12) := box11156_0_gram14_run0Rows.map Grid.ofRows
private theorem box11156_0_gram14_run0_eq : (box11156_0_gram6_right.bind (run row11156Orientation.signs 13 0x73b2b372b34272613240b4a5726354ba42632143b43232404031)) = box11156_0_gram14_run0 := by decide +kernel

private theorem box11156_0_gram14_run : box11156_0_gram6_right.bind (run row11156Orientation.signs 13 0x73b2b372b34272613240b4a5726354ba42632143b43232404031) = box11156_0_gram14_run0 :=
  box11156_0_gram14_run0_eq

def box11156_0_gram14 : Tree 12 := .close 13 0x73b2b372b34272613240b4a5726354ba42632143b43232404031
private theorem box11156_0_gram14_checked : box11156_0_gram14.checkToFrom row11156Orientation.signs (fun _ => false) box11156_0_gram6_right = true :=
  Tree.checkToFrom_close_eq box11156_0_gram14_run (by decide +kernel)

def box11156_0_gram6 : Tree 12 := .split 0 0x0 3 4 (56119625080622) box11156_0_gram7 box11156_0_gram14
private theorem box11156_0_gram6_checked : box11156_0_gram6.checkToFrom row11156Orientation.signs (fun _ => false) box11156_0_gram2_right = true :=
  Tree.checkToFrom_split_eq box11156_0_gram6_run box11156_0_gram6_left_eq box11156_0_gram6_right_eq box11156_0_gram7_checked box11156_0_gram14_checked

def box11156_0_gram2 : Tree 12 := .split 0 0x0 3 6 (61246738316794) box11156_0_gram3 box11156_0_gram6
private theorem box11156_0_gram2_checked : box11156_0_gram2.checkToFrom row11156Orientation.signs (fun _ => false) box11156_0_gram1_left = true :=
  Tree.checkToFrom_split_eq box11156_0_gram2_run box11156_0_gram2_left_eq box11156_0_gram2_right_eq box11156_0_gram3_checked box11156_0_gram6_checked

private def box11156_0_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_0_gram1_right.bind (run row11156Orientation.signs 1 0x3041))).map Grid.toRows)
private def box11156_0_gram15_run0 : Option (Grid 12) := box11156_0_gram15_run0Rows.map Grid.ofRows
private theorem box11156_0_gram15_run0_eq : (box11156_0_gram1_right.bind (run row11156Orientation.signs 1 0x3041)) = box11156_0_gram15_run0 := by decide +kernel

private theorem box11156_0_gram15_run : box11156_0_gram1_right.bind (run row11156Orientation.signs 1 0x3041) = box11156_0_gram15_run0 :=
  box11156_0_gram15_run0_eq

def box11156_0_gram15 : Tree 12 := .close 1 0x3041
private theorem box11156_0_gram15_checked : box11156_0_gram15.checkToFrom row11156Orientation.signs (fun _ => false) box11156_0_gram1_right = true :=
  Tree.checkToFrom_close_eq box11156_0_gram15_run (by decide +kernel)

def box11156_0_gram1 : Tree 12 := .split 0 0x0 3 4 (98629372087334) box11156_0_gram2 box11156_0_gram15
private theorem box11156_0_gram1_checked : box11156_0_gram1.checkToFrom row11156Orientation.signs (fun _ => false) box11156_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box11156_0_gram1_run box11156_0_gram1_left_eq box11156_0_gram1_right_eq box11156_0_gram2_checked box11156_0_gram15_checked

private theorem box11156_0_gram16_run : box11156_0_gram0_right.bind (run row11156Orientation.signs 0 0x0) = box11156_0_gram0_right :=
  run_from_zero row11156Orientation.signs 0 box11156_0_gram0_right

private def box11156_0_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_0_gram0_right 0 0 3 4 (73215840669136) false).map Grid.toRows)
private def box11156_0_gram16_left : Option (Grid 12) := box11156_0_gram16_leftRows.map Grid.ofRows
private theorem box11156_0_gram16_left_eq : splitChild? row11156Orientation.signs box11156_0_gram0_right 0 0 3 4 (73215840669136) false = box11156_0_gram16_left := by decide +kernel

private def box11156_0_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_0_gram0_right 0 0 3 4 (73215840669136) true).map Grid.toRows)
private def box11156_0_gram16_right : Option (Grid 12) := box11156_0_gram16_rightRows.map Grid.ofRows
private theorem box11156_0_gram16_right_eq : splitChild? row11156Orientation.signs box11156_0_gram0_right 0 0 3 4 (73215840669136) true = box11156_0_gram16_right := by decide +kernel

private def box11156_0_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_0_gram16_left.bind (run row11156Orientation.signs 2 0x32404031))).map Grid.toRows)
private def box11156_0_gram17_run0 : Option (Grid 12) := box11156_0_gram17_run0Rows.map Grid.ofRows
private theorem box11156_0_gram17_run0_eq : (box11156_0_gram16_left.bind (run row11156Orientation.signs 2 0x32404031)) = box11156_0_gram17_run0 := by decide +kernel

private theorem box11156_0_gram17_run : box11156_0_gram16_left.bind (run row11156Orientation.signs 2 0x32404031) = box11156_0_gram17_run0 :=
  box11156_0_gram17_run0_eq

private def box11156_0_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_0_gram17_run0 0 0 3 6 (146430329448707) false).map Grid.toRows)
private def box11156_0_gram17_left : Option (Grid 12) := box11156_0_gram17_leftRows.map Grid.ofRows
private theorem box11156_0_gram17_left_eq : splitChild? row11156Orientation.signs box11156_0_gram17_run0 0 0 3 6 (146430329448707) false = box11156_0_gram17_left := by decide +kernel

private def box11156_0_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_0_gram17_run0 0 0 3 6 (146430329448707) true).map Grid.toRows)
private def box11156_0_gram17_right : Option (Grid 12) := box11156_0_gram17_rightRows.map Grid.ofRows
private theorem box11156_0_gram17_right_eq : splitChild? row11156Orientation.signs box11156_0_gram17_run0 0 0 3 6 (146430329448707) true = box11156_0_gram17_right := by decide +kernel

private theorem box11156_0_gram18_run : box11156_0_gram17_left.bind (run row11156Orientation.signs 0 0x0) = box11156_0_gram17_left :=
  run_from_zero row11156Orientation.signs 0 box11156_0_gram17_left

private def box11156_0_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_0_gram17_left 0 0 3 4 (43412859371523) false).map Grid.toRows)
private def box11156_0_gram18_left : Option (Grid 12) := box11156_0_gram18_leftRows.map Grid.ofRows
private theorem box11156_0_gram18_left_eq : splitChild? row11156Orientation.signs box11156_0_gram17_left 0 0 3 4 (43412859371523) false = box11156_0_gram18_left := by decide +kernel

private def box11156_0_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_0_gram17_left 0 0 3 4 (43412859371523) true).map Grid.toRows)
private def box11156_0_gram18_right : Option (Grid 12) := box11156_0_gram18_rightRows.map Grid.ofRows
private theorem box11156_0_gram18_right_eq : splitChild? row11156Orientation.signs box11156_0_gram17_left 0 0 3 4 (43412859371523) true = box11156_0_gram18_right := by decide +kernel

private def box11156_0_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_0_gram18_left.bind (run row11156Orientation.signs 7 0xb4a554bab4a554bab43232404031))).map Grid.toRows)
private def box11156_0_gram19_run0 : Option (Grid 12) := box11156_0_gram19_run0Rows.map Grid.ofRows
private theorem box11156_0_gram19_run0_eq : (box11156_0_gram18_left.bind (run row11156Orientation.signs 7 0xb4a554bab4a554bab43232404031)) = box11156_0_gram19_run0 := by decide +kernel

private theorem box11156_0_gram19_run : box11156_0_gram18_left.bind (run row11156Orientation.signs 7 0xb4a554bab4a554bab43232404031) = box11156_0_gram19_run0 :=
  box11156_0_gram19_run0_eq

private def box11156_0_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_0_gram19_run0 0 0 3 6 (127656964004192) false).map Grid.toRows)
private def box11156_0_gram19_left : Option (Grid 12) := box11156_0_gram19_leftRows.map Grid.ofRows
private theorem box11156_0_gram19_left_eq : splitChild? row11156Orientation.signs box11156_0_gram19_run0 0 0 3 6 (127656964004192) false = box11156_0_gram19_left := by decide +kernel

private def box11156_0_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_0_gram19_run0 0 0 3 6 (127656964004192) true).map Grid.toRows)
private def box11156_0_gram19_right : Option (Grid 12) := box11156_0_gram19_rightRows.map Grid.ofRows
private theorem box11156_0_gram19_right_eq : splitChild? row11156Orientation.signs box11156_0_gram19_run0 0 0 3 6 (127656964004192) true = box11156_0_gram19_right := by decide +kernel

private def box11156_0_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_0_gram19_left.bind (run row11156Orientation.signs 12 0x321032b621b6b183b873b673b372b362b67372638163b342))).map Grid.toRows)
private def box11156_0_gram20_run0 : Option (Grid 12) := box11156_0_gram20_run0Rows.map Grid.ofRows
private theorem box11156_0_gram20_run0_eq : (box11156_0_gram19_left.bind (run row11156Orientation.signs 12 0x321032b621b6b183b873b673b372b362b67372638163b342)) = box11156_0_gram20_run0 := by decide +kernel

private theorem box11156_0_gram20_run : box11156_0_gram19_left.bind (run row11156Orientation.signs 12 0x321032b621b6b183b873b673b372b362b67372638163b342) = box11156_0_gram20_run0 :=
  box11156_0_gram20_run0_eq

def box11156_0_gram20 : Tree 12 := .close 12 0x321032b621b6b183b873b673b372b362b67372638163b342
private theorem box11156_0_gram20_checked : box11156_0_gram20.checkToFrom row11156Orientation.signs (fun _ => false) box11156_0_gram19_left = true :=
  Tree.checkToFrom_close_eq box11156_0_gram20_run (by decide +kernel)

private def box11156_0_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_0_gram19_right.bind (run row11156Orientation.signs 12 0xb183b873b372b172b142b4327261213032648163b143b342))).map Grid.toRows)
private def box11156_0_gram21_run0 : Option (Grid 12) := box11156_0_gram21_run0Rows.map Grid.ofRows
private theorem box11156_0_gram21_run0_eq : (box11156_0_gram19_right.bind (run row11156Orientation.signs 12 0xb183b873b372b172b142b4327261213032648163b143b342)) = box11156_0_gram21_run0 := by decide +kernel

private theorem box11156_0_gram21_run : box11156_0_gram19_right.bind (run row11156Orientation.signs 12 0xb183b873b372b172b142b4327261213032648163b143b342) = box11156_0_gram21_run0 :=
  box11156_0_gram21_run0_eq

def box11156_0_gram21 : Tree 12 := .close 12 0xb183b873b372b172b142b4327261213032648163b143b342
private theorem box11156_0_gram21_checked : box11156_0_gram21.checkToFrom row11156Orientation.signs (fun _ => false) box11156_0_gram19_right = true :=
  Tree.checkToFrom_close_eq box11156_0_gram21_run (by decide +kernel)

def box11156_0_gram19 : Tree 12 := .split 7 0xb4a554bab4a554bab43232404031 3 6 (127656964004192) box11156_0_gram20 box11156_0_gram21
private theorem box11156_0_gram19_checked : box11156_0_gram19.checkToFrom row11156Orientation.signs (fun _ => false) box11156_0_gram18_left = true :=
  Tree.checkToFrom_split_eq box11156_0_gram19_run box11156_0_gram19_left_eq box11156_0_gram19_right_eq box11156_0_gram20_checked box11156_0_gram21_checked

private def box11156_0_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_0_gram18_right.bind (run row11156Orientation.signs 3 0x432032644031))).map Grid.toRows)
private def box11156_0_gram22_run0 : Option (Grid 12) := box11156_0_gram22_run0Rows.map Grid.ofRows
private theorem box11156_0_gram22_run0_eq : (box11156_0_gram18_right.bind (run row11156Orientation.signs 3 0x432032644031)) = box11156_0_gram22_run0 := by decide +kernel

private theorem box11156_0_gram22_run : box11156_0_gram18_right.bind (run row11156Orientation.signs 3 0x432032644031) = box11156_0_gram22_run0 :=
  box11156_0_gram22_run0_eq

def box11156_0_gram22 : Tree 12 := .close 3 0x432032644031
private theorem box11156_0_gram22_checked : box11156_0_gram22.checkToFrom row11156Orientation.signs (fun _ => false) box11156_0_gram18_right = true :=
  Tree.checkToFrom_close_eq box11156_0_gram22_run (by decide +kernel)

def box11156_0_gram18 : Tree 12 := .split 0 0x0 3 4 (43412859371523) box11156_0_gram19 box11156_0_gram22
private theorem box11156_0_gram18_checked : box11156_0_gram18.checkToFrom row11156Orientation.signs (fun _ => false) box11156_0_gram17_left = true :=
  Tree.checkToFrom_split_eq box11156_0_gram18_run box11156_0_gram18_left_eq box11156_0_gram18_right_eq box11156_0_gram19_checked box11156_0_gram22_checked

private def box11156_0_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_0_gram17_right.bind (run row11156Orientation.signs 19 0xb172b142b432b13272613241432142302130321032644362b342324140314321423021303264))).map Grid.toRows)
private def box11156_0_gram23_run0 : Option (Grid 12) := box11156_0_gram23_run0Rows.map Grid.ofRows
private theorem box11156_0_gram23_run0_eq : (box11156_0_gram17_right.bind (run row11156Orientation.signs 19 0xb172b142b432b13272613241432142302130321032644362b342324140314321423021303264)) = box11156_0_gram23_run0 := by decide +kernel

private theorem box11156_0_gram23_run : box11156_0_gram17_right.bind (run row11156Orientation.signs 19 0xb172b142b432b13272613241432142302130321032644362b342324140314321423021303264) = box11156_0_gram23_run0 :=
  box11156_0_gram23_run0_eq

def box11156_0_gram23 : Tree 12 := .close 19 0xb172b142b432b13272613241432142302130321032644362b342324140314321423021303264
private theorem box11156_0_gram23_checked : box11156_0_gram23.checkToFrom row11156Orientation.signs (fun _ => false) box11156_0_gram17_right = true :=
  Tree.checkToFrom_close_eq box11156_0_gram23_run (by decide +kernel)

def box11156_0_gram17 : Tree 12 := .split 2 0x32404031 3 6 (146430329448707) box11156_0_gram18 box11156_0_gram23
private theorem box11156_0_gram17_checked : box11156_0_gram17.checkToFrom row11156Orientation.signs (fun _ => false) box11156_0_gram16_left = true :=
  Tree.checkToFrom_split_eq box11156_0_gram17_run box11156_0_gram17_left_eq box11156_0_gram17_right_eq box11156_0_gram18_checked box11156_0_gram23_checked

private def box11156_0_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_0_gram16_right.bind (run row11156Orientation.signs 3 0x432032644031))).map Grid.toRows)
private def box11156_0_gram24_run0 : Option (Grid 12) := box11156_0_gram24_run0Rows.map Grid.ofRows
private theorem box11156_0_gram24_run0_eq : (box11156_0_gram16_right.bind (run row11156Orientation.signs 3 0x432032644031)) = box11156_0_gram24_run0 := by decide +kernel

private theorem box11156_0_gram24_run : box11156_0_gram16_right.bind (run row11156Orientation.signs 3 0x432032644031) = box11156_0_gram24_run0 :=
  box11156_0_gram24_run0_eq

def box11156_0_gram24 : Tree 12 := .close 3 0x432032644031
private theorem box11156_0_gram24_checked : box11156_0_gram24.checkToFrom row11156Orientation.signs (fun _ => false) box11156_0_gram16_right = true :=
  Tree.checkToFrom_close_eq box11156_0_gram24_run (by decide +kernel)

def box11156_0_gram16 : Tree 12 := .split 0 0x0 3 4 (73215840669136) box11156_0_gram17 box11156_0_gram24
private theorem box11156_0_gram16_checked : box11156_0_gram16.checkToFrom row11156Orientation.signs (fun _ => false) box11156_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box11156_0_gram16_run box11156_0_gram16_left_eq box11156_0_gram16_right_eq box11156_0_gram17_checked box11156_0_gram24_checked

def box11156_0_gram0 : Tree 12 := .split 3 0x321087a92140 3 6 (108883598559678) box11156_0_gram1 box11156_0_gram16
private theorem box11156_0_gram0_checked : box11156_0_gram0.checkToFrom row11156Orientation.signs (fun _ => false) box11156_0_start = true :=
  Tree.checkToFrom_split_eq box11156_0_gram0_run box11156_0_gram0_left_eq box11156_0_gram0_right_eq box11156_0_gram1_checked box11156_0_gram16_checked

def box11156_0 : CoherenceTree 12 := .box box11156_0_gram0

theorem box11156_0_checked : box11156_0.withAngles row11156Pattern row11156Orientation.signs row11156Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11156Pattern) (s := row11156Orientation.signs) (cuts := row11156Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box11156_0_gram0)
    box11156_0_start_eq box11156_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
