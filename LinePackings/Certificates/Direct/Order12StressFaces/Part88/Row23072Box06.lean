module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23072 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box23072_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23072Pattern row23072Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box23072_6_start : Option (Grid 12) := box23072_6_startRows.map Grid.ofRows
private theorem box23072_6_start_eq : (some (angleStart row23072Pattern row23072Cuts (206004498580110, 206373934487043))) = box23072_6_start := by decide +kernel

private def box23072_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_6_start.bind (run row23072Orientation.signs 28 0x746021303210215376a2657221303210a2767185215376a2213071203210215321303210a2767385a0647064215376a2a062649021303210))).map Grid.toRows)
private def box23072_6_gram0_run0 : Option (Grid 12) := box23072_6_gram0_run0Rows.map Grid.ofRows
private theorem box23072_6_gram0_run0_eq : (box23072_6_start.bind (run row23072Orientation.signs 28 0x746021303210215376a2657221303210a2767185215376a2213071203210215321303210a2767385a0647064215376a2a062649021303210)) = box23072_6_gram0_run0 := by decide +kernel

private theorem box23072_6_gram0_run : box23072_6_start.bind (run row23072Orientation.signs 28 0x746021303210215376a2657221303210a2767185215376a2213071203210215321303210a2767385a0647064215376a2a062649021303210) = box23072_6_gram0_run0 :=
  box23072_6_gram0_run0_eq

private def box23072_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_6_gram0_run0 0 0 1 11 (113219021286510) false).map Grid.toRows)
private def box23072_6_gram0_left : Option (Grid 12) := box23072_6_gram0_leftRows.map Grid.ofRows
private theorem box23072_6_gram0_left_eq : splitChild? row23072Orientation.signs box23072_6_gram0_run0 0 0 1 11 (113219021286510) false = box23072_6_gram0_left := by decide +kernel

private def box23072_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_6_gram0_run0 0 0 1 11 (113219021286510) true).map Grid.toRows)
private def box23072_6_gram0_right : Option (Grid 12) := box23072_6_gram0_rightRows.map Grid.ofRows
private theorem box23072_6_gram0_right_eq : splitChild? row23072Orientation.signs box23072_6_gram0_run0 0 0 1 11 (113219021286510) true = box23072_6_gram0_right := by decide +kernel

private def box23072_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_6_gram0_left.bind (run row23072Orientation.signs 3 0x502121303210))).map Grid.toRows)
private def box23072_6_gram1_run0 : Option (Grid 12) := box23072_6_gram1_run0Rows.map Grid.ofRows
private theorem box23072_6_gram1_run0_eq : (box23072_6_gram0_left.bind (run row23072Orientation.signs 3 0x502121303210)) = box23072_6_gram1_run0 := by decide +kernel

private theorem box23072_6_gram1_run : box23072_6_gram0_left.bind (run row23072Orientation.signs 3 0x502121303210) = box23072_6_gram1_run0 :=
  box23072_6_gram1_run0_eq

private def box23072_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_6_gram1_run0 0 0 1 11 (66641564686244) false).map Grid.toRows)
private def box23072_6_gram1_left : Option (Grid 12) := box23072_6_gram1_leftRows.map Grid.ofRows
private theorem box23072_6_gram1_left_eq : splitChild? row23072Orientation.signs box23072_6_gram1_run0 0 0 1 11 (66641564686244) false = box23072_6_gram1_left := by decide +kernel

private def box23072_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_6_gram1_run0 0 0 1 11 (66641564686244) true).map Grid.toRows)
private def box23072_6_gram1_right : Option (Grid 12) := box23072_6_gram1_rightRows.map Grid.ofRows
private theorem box23072_6_gram1_right_eq : splitChild? row23072Orientation.signs box23072_6_gram1_run0 0 0 1 11 (66641564686244) true = box23072_6_gram1_right := by decide +kernel

private theorem box23072_6_gram2_run : box23072_6_gram1_left.bind (run row23072Orientation.signs 0 0x0) = box23072_6_gram1_left :=
  run_from_zero row23072Orientation.signs 0 box23072_6_gram1_left

private def box23072_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_6_gram1_left 0 0 0 5 (163333357039776) false).map Grid.toRows)
private def box23072_6_gram2_left : Option (Grid 12) := box23072_6_gram2_leftRows.map Grid.ofRows
private theorem box23072_6_gram2_left_eq : splitChild? row23072Orientation.signs box23072_6_gram1_left 0 0 0 5 (163333357039776) false = box23072_6_gram2_left := by decide +kernel

private def box23072_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_6_gram1_left 0 0 0 5 (163333357039776) true).map Grid.toRows)
private def box23072_6_gram2_right : Option (Grid 12) := box23072_6_gram2_rightRows.map Grid.ofRows
private theorem box23072_6_gram2_right_eq : splitChild? row23072Orientation.signs box23072_6_gram1_left 0 0 0 5 (163333357039776) true = box23072_6_gram2_right := by decide +kernel

private def box23072_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_6_gram2_left.bind (run row23072Orientation.signs 22 0x312021b661a46152b251215021303210a1b8a8b7b781b7515021215021307120321071537053502121505310))).map Grid.toRows)
private def box23072_6_gram3_run0 : Option (Grid 12) := box23072_6_gram3_run0Rows.map Grid.ofRows
private theorem box23072_6_gram3_run0_eq : (box23072_6_gram2_left.bind (run row23072Orientation.signs 22 0x312021b661a46152b251215021303210a1b8a8b7b781b7515021215021307120321071537053502121505310)) = box23072_6_gram3_run0 := by decide +kernel

private theorem box23072_6_gram3_run : box23072_6_gram2_left.bind (run row23072Orientation.signs 22 0x312021b661a46152b251215021303210a1b8a8b7b781b7515021215021307120321071537053502121505310) = box23072_6_gram3_run0 :=
  box23072_6_gram3_run0_eq

def box23072_6_gram3 : Tree 12 := .close 22 0x312021b661a46152b251215021303210a1b8a8b7b781b7515021215021307120321071537053502121505310
private theorem box23072_6_gram3_checked : box23072_6_gram3.checkToFrom row23072Orientation.signs (fun _ => false) box23072_6_gram2_left = true :=
  Tree.checkToFrom_close_eq box23072_6_gram3_run (by decide +kernel)

private theorem box23072_6_gram4_run : box23072_6_gram2_right.bind (run row23072Orientation.signs 0 0x0) = box23072_6_gram2_right :=
  run_from_zero row23072Orientation.signs 0 box23072_6_gram2_right

private def box23072_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_6_gram2_right 0 0 1 11 (43352836386111) false).map Grid.toRows)
private def box23072_6_gram4_left : Option (Grid 12) := box23072_6_gram4_leftRows.map Grid.ofRows
private theorem box23072_6_gram4_left_eq : splitChild? row23072Orientation.signs box23072_6_gram2_right 0 0 1 11 (43352836386111) false = box23072_6_gram4_left := by decide +kernel

private def box23072_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_6_gram2_right 0 0 1 11 (43352836386111) true).map Grid.toRows)
private def box23072_6_gram4_right : Option (Grid 12) := box23072_6_gram4_rightRows.map Grid.ofRows
private theorem box23072_6_gram4_right_eq : splitChild? row23072Orientation.signs box23072_6_gram2_right 0 0 1 11 (43352836386111) true = box23072_6_gram4_right := by decide +kernel

private def box23072_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_6_gram4_left.bind (run row23072Orientation.signs 7 0xb1a4b460a1b8a8b7b781b751b051))).map Grid.toRows)
private def box23072_6_gram5_run0 : Option (Grid 12) := box23072_6_gram5_run0Rows.map Grid.ofRows
private theorem box23072_6_gram5_run0_eq : (box23072_6_gram4_left.bind (run row23072Orientation.signs 7 0xb1a4b460a1b8a8b7b781b751b051)) = box23072_6_gram5_run0 := by decide +kernel

private theorem box23072_6_gram5_run : box23072_6_gram4_left.bind (run row23072Orientation.signs 7 0xb1a4b460a1b8a8b7b781b751b051) = box23072_6_gram5_run0 :=
  box23072_6_gram5_run0_eq

def box23072_6_gram5 : Tree 12 := .close 7 0xb1a4b460a1b8a8b7b781b751b051
private theorem box23072_6_gram5_checked : box23072_6_gram5.checkToFrom row23072Orientation.signs (fun _ => false) box23072_6_gram4_left = true :=
  Tree.checkToFrom_close_eq box23072_6_gram5_run (by decide +kernel)

private def box23072_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_6_gram4_right.bind (run row23072Orientation.signs 4 0x54b1b460b0516120))).map Grid.toRows)
private def box23072_6_gram6_run0 : Option (Grid 12) := box23072_6_gram6_run0Rows.map Grid.ofRows
private theorem box23072_6_gram6_run0_eq : (box23072_6_gram4_right.bind (run row23072Orientation.signs 4 0x54b1b460b0516120)) = box23072_6_gram6_run0 := by decide +kernel

private theorem box23072_6_gram6_run : box23072_6_gram4_right.bind (run row23072Orientation.signs 4 0x54b1b460b0516120) = box23072_6_gram6_run0 :=
  box23072_6_gram6_run0_eq

private def box23072_6_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_6_gram6_run0 0 0 0 5 (184853645763409) false).map Grid.toRows)
private def box23072_6_gram6_left : Option (Grid 12) := box23072_6_gram6_leftRows.map Grid.ofRows
private theorem box23072_6_gram6_left_eq : splitChild? row23072Orientation.signs box23072_6_gram6_run0 0 0 0 5 (184853645763409) false = box23072_6_gram6_left := by decide +kernel

private def box23072_6_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_6_gram6_run0 0 0 0 5 (184853645763409) true).map Grid.toRows)
private def box23072_6_gram6_right : Option (Grid 12) := box23072_6_gram6_rightRows.map Grid.ofRows
private theorem box23072_6_gram6_right_eq : splitChild? row23072Orientation.signs box23072_6_gram6_run0 0 0 0 5 (184853645763409) true = box23072_6_gram6_right := by decide +kernel

private def box23072_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_6_gram6_left.bind (run row23072Orientation.signs 20 0x21b661b561a4b25121303210a1b8a8b7b781b7516490213071203210715370537032405121505310))).map Grid.toRows)
private def box23072_6_gram7_run0 : Option (Grid 12) := box23072_6_gram7_run0Rows.map Grid.ofRows
private theorem box23072_6_gram7_run0_eq : (box23072_6_gram6_left.bind (run row23072Orientation.signs 20 0x21b661b561a4b25121303210a1b8a8b7b781b7516490213071203210715370537032405121505310)) = box23072_6_gram7_run0 := by decide +kernel

private theorem box23072_6_gram7_run : box23072_6_gram6_left.bind (run row23072Orientation.signs 20 0x21b661b561a4b25121303210a1b8a8b7b781b7516490213071203210715370537032405121505310) = box23072_6_gram7_run0 :=
  box23072_6_gram7_run0_eq

def box23072_6_gram7 : Tree 12 := .close 20 0x21b661b561a4b25121303210a1b8a8b7b781b7516490213071203210715370537032405121505310
private theorem box23072_6_gram7_checked : box23072_6_gram7.checkToFrom row23072Orientation.signs (fun _ => false) box23072_6_gram6_left = true :=
  Tree.checkToFrom_close_eq box23072_6_gram7_run (by decide +kernel)

private def box23072_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_6_gram6_right.bind (run row23072Orientation.signs 9 0xa1b8b1a8a8b1a861a164a1b461b0b460b051))).map Grid.toRows)
private def box23072_6_gram8_run0 : Option (Grid 12) := box23072_6_gram8_run0Rows.map Grid.ofRows
private theorem box23072_6_gram8_run0_eq : (box23072_6_gram6_right.bind (run row23072Orientation.signs 9 0xa1b8b1a8a8b1a861a164a1b461b0b460b051)) = box23072_6_gram8_run0 := by decide +kernel

private theorem box23072_6_gram8_run : box23072_6_gram6_right.bind (run row23072Orientation.signs 9 0xa1b8b1a8a8b1a861a164a1b461b0b460b051) = box23072_6_gram8_run0 :=
  box23072_6_gram8_run0_eq

def box23072_6_gram8 : Tree 12 := .close 9 0xa1b8b1a8a8b1a861a164a1b461b0b460b051
private theorem box23072_6_gram8_checked : box23072_6_gram8.checkToFrom row23072Orientation.signs (fun _ => false) box23072_6_gram6_right = true :=
  Tree.checkToFrom_close_eq box23072_6_gram8_run (by decide +kernel)

def box23072_6_gram6 : Tree 12 := .split 4 0x54b1b460b0516120 0 5 (184853645763409) box23072_6_gram7 box23072_6_gram8
private theorem box23072_6_gram6_checked : box23072_6_gram6.checkToFrom row23072Orientation.signs (fun _ => false) box23072_6_gram4_right = true :=
  Tree.checkToFrom_split_eq box23072_6_gram6_run box23072_6_gram6_left_eq box23072_6_gram6_right_eq box23072_6_gram7_checked box23072_6_gram8_checked

def box23072_6_gram4 : Tree 12 := .split 0 0x0 1 11 (43352836386111) box23072_6_gram5 box23072_6_gram6
private theorem box23072_6_gram4_checked : box23072_6_gram4.checkToFrom row23072Orientation.signs (fun _ => false) box23072_6_gram2_right = true :=
  Tree.checkToFrom_split_eq box23072_6_gram4_run box23072_6_gram4_left_eq box23072_6_gram4_right_eq box23072_6_gram5_checked box23072_6_gram6_checked

def box23072_6_gram2 : Tree 12 := .split 0 0x0 0 5 (163333357039776) box23072_6_gram3 box23072_6_gram4
private theorem box23072_6_gram2_checked : box23072_6_gram2.checkToFrom row23072Orientation.signs (fun _ => false) box23072_6_gram1_left = true :=
  Tree.checkToFrom_split_eq box23072_6_gram2_run box23072_6_gram2_left_eq box23072_6_gram2_right_eq box23072_6_gram3_checked box23072_6_gram4_checked

private theorem box23072_6_gram9_run : box23072_6_gram1_right.bind (run row23072Orientation.signs 0 0x0) = box23072_6_gram1_right :=
  run_from_zero row23072Orientation.signs 0 box23072_6_gram1_right

private def box23072_6_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_6_gram1_right 0 0 0 5 (163333357039776) false).map Grid.toRows)
private def box23072_6_gram9_left : Option (Grid 12) := box23072_6_gram9_leftRows.map Grid.ofRows
private theorem box23072_6_gram9_left_eq : splitChild? row23072Orientation.signs box23072_6_gram1_right 0 0 0 5 (163333357039776) false = box23072_6_gram9_left := by decide +kernel

private def box23072_6_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_6_gram1_right 0 0 0 5 (163333357039776) true).map Grid.toRows)
private def box23072_6_gram9_right : Option (Grid 12) := box23072_6_gram9_rightRows.map Grid.ofRows
private theorem box23072_6_gram9_right_eq : splitChild? row23072Orientation.signs box23072_6_gram1_right 0 0 0 5 (163333357039776) true = box23072_6_gram9_right := by decide +kernel

private def box23072_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_6_gram9_left.bind (run row23072Orientation.signs 20 0x32512130532032102153532121502130532032105021215021303210502121502130321050212150))).map Grid.toRows)
private def box23072_6_gram10_run0 : Option (Grid 12) := box23072_6_gram10_run0Rows.map Grid.ofRows
private theorem box23072_6_gram10_run0_eq : (box23072_6_gram9_left.bind (run row23072Orientation.signs 20 0x32512130532032102153532121502130532032105021215021303210502121502130321050212150)) = box23072_6_gram10_run0 := by decide +kernel

private theorem box23072_6_gram10_run : box23072_6_gram9_left.bind (run row23072Orientation.signs 20 0x32512130532032102153532121502130532032105021215021303210502121502130321050212150) = box23072_6_gram10_run0 :=
  box23072_6_gram10_run0_eq

def box23072_6_gram10 : Tree 12 := .close 20 0x32512130532032102153532121502130532032105021215021303210502121502130321050212150
private theorem box23072_6_gram10_checked : box23072_6_gram10.checkToFrom row23072Orientation.signs (fun _ => false) box23072_6_gram9_left = true :=
  Tree.checkToFrom_close_eq box23072_6_gram10_run (by decide +kernel)

private theorem box23072_6_gram11_run : box23072_6_gram9_right.bind (run row23072Orientation.signs 0 0x0) = box23072_6_gram9_right :=
  run_from_zero row23072Orientation.signs 0 box23072_6_gram9_right

private def box23072_6_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_6_gram9_right 0 0 1 11 (89930292986377) false).map Grid.toRows)
private def box23072_6_gram11_left : Option (Grid 12) := box23072_6_gram11_leftRows.map Grid.ofRows
private theorem box23072_6_gram11_left_eq : splitChild? row23072Orientation.signs box23072_6_gram9_right 0 0 1 11 (89930292986377) false = box23072_6_gram11_left := by decide +kernel

private def box23072_6_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_6_gram9_right 0 0 1 11 (89930292986377) true).map Grid.toRows)
private def box23072_6_gram11_right : Option (Grid 12) := box23072_6_gram11_rightRows.map Grid.ofRows
private theorem box23072_6_gram11_right_eq : splitChild? row23072Orientation.signs box23072_6_gram9_right 0 0 1 11 (89930292986377) true = box23072_6_gram11_right := by decide +kernel

private theorem box23072_6_gram12_run : box23072_6_gram11_left.bind (run row23072Orientation.signs 0 0x0) = box23072_6_gram11_left :=
  run_from_zero row23072Orientation.signs 0 box23072_6_gram11_left

private def box23072_6_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_6_gram11_left 0 0 0 5 (184853645763409) false).map Grid.toRows)
private def box23072_6_gram12_left : Option (Grid 12) := box23072_6_gram12_leftRows.map Grid.ofRows
private theorem box23072_6_gram12_left_eq : splitChild? row23072Orientation.signs box23072_6_gram11_left 0 0 0 5 (184853645763409) false = box23072_6_gram12_left := by decide +kernel

private def box23072_6_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_6_gram11_left 0 0 0 5 (184853645763409) true).map Grid.toRows)
private def box23072_6_gram12_right : Option (Grid 12) := box23072_6_gram12_rightRows.map Grid.ofRows
private theorem box23072_6_gram12_right_eq : splitChild? row23072Orientation.signs box23072_6_gram11_left 0 0 0 5 (184853645763409) true = box23072_6_gram12_right := by decide +kernel

private def box23072_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_6_gram12_left.bind (run row23072Orientation.signs 11 0xba81a1b8a8b1a861a164649061b5605265b061b0b051))).map Grid.toRows)
private def box23072_6_gram13_run0 : Option (Grid 12) := box23072_6_gram13_run0Rows.map Grid.ofRows
private theorem box23072_6_gram13_run0_eq : (box23072_6_gram12_left.bind (run row23072Orientation.signs 11 0xba81a1b8a8b1a861a164649061b5605265b061b0b051)) = box23072_6_gram13_run0 := by decide +kernel

private theorem box23072_6_gram13_run : box23072_6_gram12_left.bind (run row23072Orientation.signs 11 0xba81a1b8a8b1a861a164649061b5605265b061b0b051) = box23072_6_gram13_run0 :=
  box23072_6_gram13_run0_eq

def box23072_6_gram13 : Tree 12 := .close 11 0xba81a1b8a8b1a861a164649061b5605265b061b0b051
private theorem box23072_6_gram13_checked : box23072_6_gram13.checkToFrom row23072Orientation.signs (fun _ => false) box23072_6_gram12_left = true :=
  Tree.checkToFrom_close_eq box23072_6_gram13_run (by decide +kernel)

private def box23072_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_6_gram12_right.bind (run row23072Orientation.signs 5 0xa16461b0a16061b5b051))).map Grid.toRows)
private def box23072_6_gram14_run0 : Option (Grid 12) := box23072_6_gram14_run0Rows.map Grid.ofRows
private theorem box23072_6_gram14_run0_eq : (box23072_6_gram12_right.bind (run row23072Orientation.signs 5 0xa16461b0a16061b5b051)) = box23072_6_gram14_run0 := by decide +kernel

private theorem box23072_6_gram14_run : box23072_6_gram12_right.bind (run row23072Orientation.signs 5 0xa16461b0a16061b5b051) = box23072_6_gram14_run0 :=
  box23072_6_gram14_run0_eq

private def box23072_6_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_6_gram14_run0 0 0 1 11 (78285928836310) false).map Grid.toRows)
private def box23072_6_gram14_left : Option (Grid 12) := box23072_6_gram14_leftRows.map Grid.ofRows
private theorem box23072_6_gram14_left_eq : splitChild? row23072Orientation.signs box23072_6_gram14_run0 0 0 1 11 (78285928836310) false = box23072_6_gram14_left := by decide +kernel

private def box23072_6_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_6_gram14_run0 0 0 1 11 (78285928836310) true).map Grid.toRows)
private def box23072_6_gram14_right : Option (Grid 12) := box23072_6_gram14_rightRows.map Grid.ofRows
private theorem box23072_6_gram14_right_eq : splitChild? row23072Orientation.signs box23072_6_gram14_run0 0 0 1 11 (78285928836310) true = box23072_6_gram14_right := by decide +kernel

private def box23072_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_6_gram14_left.bind (run row23072Orientation.signs 5 0xa1b8a164a8b1a86161b0))).map Grid.toRows)
private def box23072_6_gram15_run0 : Option (Grid 12) := box23072_6_gram15_run0Rows.map Grid.ofRows
private theorem box23072_6_gram15_run0_eq : (box23072_6_gram14_left.bind (run row23072Orientation.signs 5 0xa1b8a164a8b1a86161b0)) = box23072_6_gram15_run0 := by decide +kernel

private theorem box23072_6_gram15_run : box23072_6_gram14_left.bind (run row23072Orientation.signs 5 0xa1b8a164a8b1a86161b0) = box23072_6_gram15_run0 :=
  box23072_6_gram15_run0_eq

def box23072_6_gram15 : Tree 12 := .close 5 0xa1b8a164a8b1a86161b0
private theorem box23072_6_gram15_checked : box23072_6_gram15.checkToFrom row23072Orientation.signs (fun _ => false) box23072_6_gram14_left = true :=
  Tree.checkToFrom_close_eq box23072_6_gram15_run (by decide +kernel)

private def box23072_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_6_gram14_right.bind (run row23072Orientation.signs 8 0x41baa1b8a8b1a86161b0b490b960b051))).map Grid.toRows)
private def box23072_6_gram16_run0 : Option (Grid 12) := box23072_6_gram16_run0Rows.map Grid.ofRows
private theorem box23072_6_gram16_run0_eq : (box23072_6_gram14_right.bind (run row23072Orientation.signs 8 0x41baa1b8a8b1a86161b0b490b960b051)) = box23072_6_gram16_run0 := by decide +kernel

private theorem box23072_6_gram16_run : box23072_6_gram14_right.bind (run row23072Orientation.signs 8 0x41baa1b8a8b1a86161b0b490b960b051) = box23072_6_gram16_run0 :=
  box23072_6_gram16_run0_eq

def box23072_6_gram16 : Tree 12 := .close 8 0x41baa1b8a8b1a86161b0b490b960b051
private theorem box23072_6_gram16_checked : box23072_6_gram16.checkToFrom row23072Orientation.signs (fun _ => false) box23072_6_gram14_right = true :=
  Tree.checkToFrom_close_eq box23072_6_gram16_run (by decide +kernel)

def box23072_6_gram14 : Tree 12 := .split 5 0xa16461b0a16061b5b051 1 11 (78285928836310) box23072_6_gram15 box23072_6_gram16
private theorem box23072_6_gram14_checked : box23072_6_gram14.checkToFrom row23072Orientation.signs (fun _ => false) box23072_6_gram12_right = true :=
  Tree.checkToFrom_split_eq box23072_6_gram14_run box23072_6_gram14_left_eq box23072_6_gram14_right_eq box23072_6_gram15_checked box23072_6_gram16_checked

def box23072_6_gram12 : Tree 12 := .split 0 0x0 0 5 (184853645763409) box23072_6_gram13 box23072_6_gram14
private theorem box23072_6_gram12_checked : box23072_6_gram12.checkToFrom row23072Orientation.signs (fun _ => false) box23072_6_gram11_left = true :=
  Tree.checkToFrom_split_eq box23072_6_gram12_run box23072_6_gram12_left_eq box23072_6_gram12_right_eq box23072_6_gram13_checked box23072_6_gram14_checked

private def box23072_6_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_6_gram11_right.bind (run row23072Orientation.signs 5 0xa16461b0a16061b5b051))).map Grid.toRows)
private def box23072_6_gram17_run0 : Option (Grid 12) := box23072_6_gram17_run0Rows.map Grid.ofRows
private theorem box23072_6_gram17_run0_eq : (box23072_6_gram11_right.bind (run row23072Orientation.signs 5 0xa16461b0a16061b5b051)) = box23072_6_gram17_run0 := by decide +kernel

private theorem box23072_6_gram17_run : box23072_6_gram11_right.bind (run row23072Orientation.signs 5 0xa16461b0a16061b5b051) = box23072_6_gram17_run0 :=
  box23072_6_gram17_run0_eq

private def box23072_6_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_6_gram17_run0 0 0 0 5 (184853645763409) false).map Grid.toRows)
private def box23072_6_gram17_left : Option (Grid 12) := box23072_6_gram17_leftRows.map Grid.ofRows
private theorem box23072_6_gram17_left_eq : splitChild? row23072Orientation.signs box23072_6_gram17_run0 0 0 0 5 (184853645763409) false = box23072_6_gram17_left := by decide +kernel

private def box23072_6_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_6_gram17_run0 0 0 0 5 (184853645763409) true).map Grid.toRows)
private def box23072_6_gram17_right : Option (Grid 12) := box23072_6_gram17_rightRows.map Grid.ofRows
private theorem box23072_6_gram17_right_eq : splitChild? row23072Orientation.signs box23072_6_gram17_run0 0 0 0 5 (184853645763409) true = box23072_6_gram17_right := by decide +kernel

private def box23072_6_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_6_gram17_left.bind (run row23072Orientation.signs 32 0xa072a281a85182a7a164a064a573a273a2538253a5b14061a32161b06490a18761b57385a16460527532a8614061a3b064902130712065103210a3b8a28761b5a16482537153705365b26052a861b351b25165b061b02130b310321061b57385b051215065105310))).map Grid.toRows)
private def box23072_6_gram18_run0 : Option (Grid 12) := box23072_6_gram18_run0Rows.map Grid.ofRows
private theorem box23072_6_gram18_run0_eq : (box23072_6_gram17_left.bind (run row23072Orientation.signs 32 0xa072a281a85182a7a164a064a573a273a2538253a5b14061a32161b06490a18761b57385a16460527532a8614061a3b064902130712065103210a3b8a28761b5a16482537153705365b26052a861b351b25165b061b02130b310321061b57385b051215065105310)) = box23072_6_gram18_run0 := by decide +kernel

private def box23072_6_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_6_gram18_run0.bind (run row23072Orientation.signs 20 0xa072a281a85182a7a164a064a573a273a2538253a5b14061a32161b06490a18761b57385a1646052))).map Grid.toRows)
private def box23072_6_gram18_run32 : Option (Grid 12) := box23072_6_gram18_run32Rows.map Grid.ofRows
private theorem box23072_6_gram18_run32_eq : (box23072_6_gram18_run0.bind (run row23072Orientation.signs 20 0xa072a281a85182a7a164a064a573a273a2538253a5b14061a32161b06490a18761b57385a1646052)) = box23072_6_gram18_run32 := by decide +kernel

private theorem box23072_6_gram18_run : box23072_6_gram17_left.bind (run row23072Orientation.signs 52 0xa072a281a85182a7a164a064a573a273a2538253a5b14061a32161b06490a18761b57385a16460527532a8614061a3b064902130712065103210a3b8a28761b5a16482537153705365b26052a861b351b25165b061b02130b310321061b57385b051215065105310) = box23072_6_gram18_run32 :=
  run_from_eq row23072Orientation.signs 32 20 0xa072a281a85182a7a164a064a573a273a2538253a5b14061a32161b06490a18761b57385a16460527532a8614061a3b064902130712065103210a3b8a28761b5a16482537153705365b26052a861b351b25165b061b02130b310321061b57385b051215065105310 box23072_6_gram18_run0_eq (box23072_6_gram18_run32_eq)

def box23072_6_gram18 : Tree 12 := .close 52 0xa072a281a85182a7a164a064a573a273a2538253a5b14061a32161b06490a18761b57385a16460527532a8614061a3b064902130712065103210a3b8a28761b5a16482537153705365b26052a861b351b25165b061b02130b310321061b57385b051215065105310
private theorem box23072_6_gram18_checked : box23072_6_gram18.checkToFrom row23072Orientation.signs (fun _ => false) box23072_6_gram17_left = true :=
  Tree.checkToFrom_close_eq box23072_6_gram18_run (by decide +kernel)

private def box23072_6_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_6_gram17_right.bind (run row23072Orientation.signs 16 0x86a1a86165103210a1648253215386b161b0321061b52153b051215065105310))).map Grid.toRows)
private def box23072_6_gram19_run0 : Option (Grid 12) := box23072_6_gram19_run0Rows.map Grid.ofRows
private theorem box23072_6_gram19_run0_eq : (box23072_6_gram17_right.bind (run row23072Orientation.signs 16 0x86a1a86165103210a1648253215386b161b0321061b52153b051215065105310)) = box23072_6_gram19_run0 := by decide +kernel

private theorem box23072_6_gram19_run : box23072_6_gram17_right.bind (run row23072Orientation.signs 16 0x86a1a86165103210a1648253215386b161b0321061b52153b051215065105310) = box23072_6_gram19_run0 :=
  box23072_6_gram19_run0_eq

private def box23072_6_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_6_gram19_run0 0 0 1 11 (101574657136443) false).map Grid.toRows)
private def box23072_6_gram19_left : Option (Grid 12) := box23072_6_gram19_leftRows.map Grid.ofRows
private theorem box23072_6_gram19_left_eq : splitChild? row23072Orientation.signs box23072_6_gram19_run0 0 0 1 11 (101574657136443) false = box23072_6_gram19_left := by decide +kernel

private def box23072_6_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_6_gram19_run0 0 0 1 11 (101574657136443) true).map Grid.toRows)
private def box23072_6_gram19_right : Option (Grid 12) := box23072_6_gram19_rightRows.map Grid.ofRows
private theorem box23072_6_gram19_right_eq : splitChild? row23072Orientation.signs box23072_6_gram19_run0 0 0 1 11 (101574657136443) true = box23072_6_gram19_right := by decide +kernel

private def box23072_6_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_6_gram19_left.bind (run row23072Orientation.signs 17 0xb5a885a7a587a875a8b1a5b1a851a587a164a86161b56510a16461b061b5a5b1b051))).map Grid.toRows)
private def box23072_6_gram20_run0 : Option (Grid 12) := box23072_6_gram20_run0Rows.map Grid.ofRows
private theorem box23072_6_gram20_run0_eq : (box23072_6_gram19_left.bind (run row23072Orientation.signs 17 0xb5a885a7a587a875a8b1a5b1a851a587a164a86161b56510a16461b061b5a5b1b051)) = box23072_6_gram20_run0 := by decide +kernel

private theorem box23072_6_gram20_run : box23072_6_gram19_left.bind (run row23072Orientation.signs 17 0xb5a885a7a587a875a8b1a5b1a851a587a164a86161b56510a16461b061b5a5b1b051) = box23072_6_gram20_run0 :=
  box23072_6_gram20_run0_eq

def box23072_6_gram20 : Tree 12 := .close 17 0xb5a885a7a587a875a8b1a5b1a851a587a164a86161b56510a16461b061b5a5b1b051
private theorem box23072_6_gram20_checked : box23072_6_gram20.checkToFrom row23072Orientation.signs (fun _ => false) box23072_6_gram19_left = true :=
  Tree.checkToFrom_close_eq box23072_6_gram20_run (by decide +kernel)

private def box23072_6_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_6_gram19_right.bind (run row23072Orientation.signs 32 0xa064a672a07270324061a2316490a28761b573a5a375a164a5b165b1a8614061a321a587a287a1b561b5a16486a1a861a3b061b06510a3b8a58761b5a861b351b05161b0))).map Grid.toRows)
private def box23072_6_gram21_run0 : Option (Grid 12) := box23072_6_gram21_run0Rows.map Grid.ofRows
private theorem box23072_6_gram21_run0_eq : (box23072_6_gram19_right.bind (run row23072Orientation.signs 32 0xa064a672a07270324061a2316490a28761b573a5a375a164a5b165b1a8614061a321a587a287a1b561b5a16486a1a861a3b061b06510a3b8a58761b5a861b351b05161b0)) = box23072_6_gram21_run0 := by decide +kernel

private def box23072_6_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_6_gram21_run0.bind (run row23072Orientation.signs 2 0xa064a672))).map Grid.toRows)
private def box23072_6_gram21_run32 : Option (Grid 12) := box23072_6_gram21_run32Rows.map Grid.ofRows
private theorem box23072_6_gram21_run32_eq : (box23072_6_gram21_run0.bind (run row23072Orientation.signs 2 0xa064a672)) = box23072_6_gram21_run32 := by decide +kernel

private theorem box23072_6_gram21_run : box23072_6_gram19_right.bind (run row23072Orientation.signs 34 0xa064a672a07270324061a2316490a28761b573a5a375a164a5b165b1a8614061a321a587a287a1b561b5a16486a1a861a3b061b06510a3b8a58761b5a861b351b05161b0) = box23072_6_gram21_run32 :=
  run_from_eq row23072Orientation.signs 32 2 0xa064a672a07270324061a2316490a28761b573a5a375a164a5b165b1a8614061a321a587a287a1b561b5a16486a1a861a3b061b06510a3b8a58761b5a861b351b05161b0 box23072_6_gram21_run0_eq (box23072_6_gram21_run32_eq)

def box23072_6_gram21 : Tree 12 := .close 34 0xa064a672a07270324061a2316490a28761b573a5a375a164a5b165b1a8614061a321a587a287a1b561b5a16486a1a861a3b061b06510a3b8a58761b5a861b351b05161b0
private theorem box23072_6_gram21_checked : box23072_6_gram21.checkToFrom row23072Orientation.signs (fun _ => false) box23072_6_gram19_right = true :=
  Tree.checkToFrom_close_eq box23072_6_gram21_run (by decide +kernel)

def box23072_6_gram19 : Tree 12 := .split 16 0x86a1a86165103210a1648253215386b161b0321061b52153b051215065105310 1 11 (101574657136443) box23072_6_gram20 box23072_6_gram21
private theorem box23072_6_gram19_checked : box23072_6_gram19.checkToFrom row23072Orientation.signs (fun _ => false) box23072_6_gram17_right = true :=
  Tree.checkToFrom_split_eq box23072_6_gram19_run box23072_6_gram19_left_eq box23072_6_gram19_right_eq box23072_6_gram20_checked box23072_6_gram21_checked

def box23072_6_gram17 : Tree 12 := .split 5 0xa16461b0a16061b5b051 0 5 (184853645763409) box23072_6_gram18 box23072_6_gram19
private theorem box23072_6_gram17_checked : box23072_6_gram17.checkToFrom row23072Orientation.signs (fun _ => false) box23072_6_gram11_right = true :=
  Tree.checkToFrom_split_eq box23072_6_gram17_run box23072_6_gram17_left_eq box23072_6_gram17_right_eq box23072_6_gram18_checked box23072_6_gram19_checked

def box23072_6_gram11 : Tree 12 := .split 0 0x0 1 11 (89930292986377) box23072_6_gram12 box23072_6_gram17
private theorem box23072_6_gram11_checked : box23072_6_gram11.checkToFrom row23072Orientation.signs (fun _ => false) box23072_6_gram9_right = true :=
  Tree.checkToFrom_split_eq box23072_6_gram11_run box23072_6_gram11_left_eq box23072_6_gram11_right_eq box23072_6_gram12_checked box23072_6_gram17_checked

def box23072_6_gram9 : Tree 12 := .split 0 0x0 0 5 (163333357039776) box23072_6_gram10 box23072_6_gram11
private theorem box23072_6_gram9_checked : box23072_6_gram9.checkToFrom row23072Orientation.signs (fun _ => false) box23072_6_gram1_right = true :=
  Tree.checkToFrom_split_eq box23072_6_gram9_run box23072_6_gram9_left_eq box23072_6_gram9_right_eq box23072_6_gram10_checked box23072_6_gram11_checked

def box23072_6_gram1 : Tree 12 := .split 3 0x502121303210 1 11 (66641564686244) box23072_6_gram2 box23072_6_gram9
private theorem box23072_6_gram1_checked : box23072_6_gram1.checkToFrom row23072Orientation.signs (fun _ => false) box23072_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box23072_6_gram1_run box23072_6_gram1_left_eq box23072_6_gram1_right_eq box23072_6_gram2_checked box23072_6_gram9_checked

private def box23072_6_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_6_gram0_right.bind (run row23072Orientation.signs 15 0x502121303210215321303210215321303210215321303210215321303210))).map Grid.toRows)
private def box23072_6_gram22_run0 : Option (Grid 12) := box23072_6_gram22_run0Rows.map Grid.ofRows
private theorem box23072_6_gram22_run0_eq : (box23072_6_gram0_right.bind (run row23072Orientation.signs 15 0x502121303210215321303210215321303210215321303210215321303210)) = box23072_6_gram22_run0 := by decide +kernel

private theorem box23072_6_gram22_run : box23072_6_gram0_right.bind (run row23072Orientation.signs 15 0x502121303210215321303210215321303210215321303210215321303210) = box23072_6_gram22_run0 :=
  box23072_6_gram22_run0_eq

private def box23072_6_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_6_gram22_run0 0 0 1 11 (159796477886776) false).map Grid.toRows)
private def box23072_6_gram22_left : Option (Grid 12) := box23072_6_gram22_leftRows.map Grid.ofRows
private theorem box23072_6_gram22_left_eq : splitChild? row23072Orientation.signs box23072_6_gram22_run0 0 0 1 11 (159796477886776) false = box23072_6_gram22_left := by decide +kernel

private def box23072_6_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_6_gram22_run0 0 0 1 11 (159796477886776) true).map Grid.toRows)
private def box23072_6_gram22_right : Option (Grid 12) := box23072_6_gram22_rightRows.map Grid.ofRows
private theorem box23072_6_gram22_right_eq : splitChild? row23072Orientation.signs box23072_6_gram22_run0 0 0 1 11 (159796477886776) true = box23072_6_gram22_right := by decide +kernel

private def box23072_6_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_6_gram22_left.bind (run row23072Orientation.signs 3 0x54b1b460b051))).map Grid.toRows)
private def box23072_6_gram23_run0 : Option (Grid 12) := box23072_6_gram23_run0Rows.map Grid.ofRows
private theorem box23072_6_gram23_run0_eq : (box23072_6_gram22_left.bind (run row23072Orientation.signs 3 0x54b1b460b051)) = box23072_6_gram23_run0 := by decide +kernel

private theorem box23072_6_gram23_run : box23072_6_gram22_left.bind (run row23072Orientation.signs 3 0x54b1b460b051) = box23072_6_gram23_run0 :=
  box23072_6_gram23_run0_eq

private def box23072_6_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_6_gram23_run0 0 0 0 5 (163333357039776) false).map Grid.toRows)
private def box23072_6_gram23_left : Option (Grid 12) := box23072_6_gram23_leftRows.map Grid.ofRows
private theorem box23072_6_gram23_left_eq : splitChild? row23072Orientation.signs box23072_6_gram23_run0 0 0 0 5 (163333357039776) false = box23072_6_gram23_left := by decide +kernel

private def box23072_6_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_6_gram23_run0 0 0 0 5 (163333357039776) true).map Grid.toRows)
private def box23072_6_gram23_right : Option (Grid 12) := box23072_6_gram23_rightRows.map Grid.ofRows
private theorem box23072_6_gram23_right_eq : splitChild? row23072Orientation.signs box23072_6_gram23_run0 0 0 0 5 (163333357039776) true = box23072_6_gram23_right := by decide +kernel

private def box23072_6_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_6_gram23_left.bind (run row23072Orientation.signs 32 0x21a3a273a372a281a871a861a2618621a321a360a2602130712063103210a0877385a164a064825371538053705360527532a86161b06490a160215021305320321061b57385a06465b26052b251b05180515021215065405310))).map Grid.toRows)
private def box23072_6_gram24_run0 : Option (Grid 12) := box23072_6_gram24_run0Rows.map Grid.ofRows
private theorem box23072_6_gram24_run0_eq : (box23072_6_gram23_left.bind (run row23072Orientation.signs 32 0x21a3a273a372a281a871a861a2618621a321a360a2602130712063103210a0877385a164a064825371538053705360527532a86161b06490a160215021305320321061b57385a06465b26052b251b05180515021215065405310)) = box23072_6_gram24_run0 := by decide +kernel

private def box23072_6_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_6_gram24_run0.bind (run row23072Orientation.signs 13 0x21a3a273a372a281a871a861a2618621a321a360a26021307120))).map Grid.toRows)
private def box23072_6_gram24_run32 : Option (Grid 12) := box23072_6_gram24_run32Rows.map Grid.ofRows
private theorem box23072_6_gram24_run32_eq : (box23072_6_gram24_run0.bind (run row23072Orientation.signs 13 0x21a3a273a372a281a871a861a2618621a321a360a26021307120)) = box23072_6_gram24_run32 := by decide +kernel

private theorem box23072_6_gram24_run : box23072_6_gram23_left.bind (run row23072Orientation.signs 45 0x21a3a273a372a281a871a861a2618621a321a360a2602130712063103210a0877385a164a064825371538053705360527532a86161b06490a160215021305320321061b57385a06465b26052b251b05180515021215065405310) = box23072_6_gram24_run32 :=
  run_from_eq row23072Orientation.signs 32 13 0x21a3a273a372a281a871a861a2618621a321a360a2602130712063103210a0877385a164a064825371538053705360527532a86161b06490a160215021305320321061b57385a06465b26052b251b05180515021215065405310 box23072_6_gram24_run0_eq (box23072_6_gram24_run32_eq)

def box23072_6_gram24 : Tree 12 := .close 45 0x21a3a273a372a281a871a861a2618621a321a360a2602130712063103210a0877385a164a064825371538053705360527532a86161b06490a160215021305320321061b57385a06465b26052b251b05180515021215065405310
private theorem box23072_6_gram24_checked : box23072_6_gram24.checkToFrom row23072Orientation.signs (fun _ => false) box23072_6_gram23_left = true :=
  Tree.checkToFrom_close_eq box23072_6_gram24_run (by decide +kernel)

private def box23072_6_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_6_gram23_right.bind (run row23072Orientation.signs 10 0x6510215361b02130321061b573852153b0515310))).map Grid.toRows)
private def box23072_6_gram25_run0 : Option (Grid 12) := box23072_6_gram25_run0Rows.map Grid.ofRows
private theorem box23072_6_gram25_run0_eq : (box23072_6_gram23_right.bind (run row23072Orientation.signs 10 0x6510215361b02130321061b573852153b0515310)) = box23072_6_gram25_run0 := by decide +kernel

private theorem box23072_6_gram25_run : box23072_6_gram23_right.bind (run row23072Orientation.signs 10 0x6510215361b02130321061b573852153b0515310) = box23072_6_gram25_run0 :=
  box23072_6_gram25_run0_eq

private def box23072_6_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_6_gram25_run0 0 0 1 11 (136507749586643) false).map Grid.toRows)
private def box23072_6_gram25_left : Option (Grid 12) := box23072_6_gram25_leftRows.map Grid.ofRows
private theorem box23072_6_gram25_left_eq : splitChild? row23072Orientation.signs box23072_6_gram25_run0 0 0 1 11 (136507749586643) false = box23072_6_gram25_left := by decide +kernel

private def box23072_6_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_6_gram25_run0 0 0 1 11 (136507749586643) true).map Grid.toRows)
private def box23072_6_gram25_right : Option (Grid 12) := box23072_6_gram25_rightRows.map Grid.ofRows
private theorem box23072_6_gram25_right_eq : splitChild? row23072Orientation.signs box23072_6_gram25_run0 0 0 1 11 (136507749586643) true = box23072_6_gram25_right := by decide +kernel

private def box23072_6_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_6_gram25_left.bind (run row23072Orientation.signs 22 0xa875a581a871a85171bab7a8a587a875a5b1a861a587a1b5a164a861a58761b5a8616510a16461b061b5b051))).map Grid.toRows)
private def box23072_6_gram26_run0 : Option (Grid 12) := box23072_6_gram26_run0Rows.map Grid.ofRows
private theorem box23072_6_gram26_run0_eq : (box23072_6_gram25_left.bind (run row23072Orientation.signs 22 0xa875a581a871a85171bab7a8a587a875a5b1a861a587a1b5a164a861a58761b5a8616510a16461b061b5b051)) = box23072_6_gram26_run0 := by decide +kernel

private theorem box23072_6_gram26_run : box23072_6_gram25_left.bind (run row23072Orientation.signs 22 0xa875a581a871a85171bab7a8a587a875a5b1a861a587a1b5a164a861a58761b5a8616510a16461b061b5b051) = box23072_6_gram26_run0 :=
  box23072_6_gram26_run0_eq

def box23072_6_gram26 : Tree 12 := .close 22 0xa875a581a871a85171bab7a8a587a875a5b1a861a587a1b5a164a861a58761b5a8616510a16461b061b5b051
private theorem box23072_6_gram26_checked : box23072_6_gram26.checkToFrom row23072Orientation.signs (fun _ => false) box23072_6_gram25_left = true :=
  Tree.checkToFrom_close_eq box23072_6_gram26_run (by decide +kernel)

private def box23072_6_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_6_gram25_right.bind (run row23072Orientation.signs 32 0x81a7a87571a4a164a5b1a861746176216490712074baa18721b5a16471647064215376a286b1a8617461b261a2614061b4906490321074ba61b521b5a16465b2b261406161b0b490b96061b5b753b25365b2b351b251b051))).map Grid.toRows)
private def box23072_6_gram27_run0 : Option (Grid 12) := box23072_6_gram27_run0Rows.map Grid.ofRows
private theorem box23072_6_gram27_run0_eq : (box23072_6_gram25_right.bind (run row23072Orientation.signs 32 0x81a7a87571a4a164a5b1a861746176216490712074baa18721b5a16471647064215376a286b1a8617461b261a2614061b4906490321074ba61b521b5a16465b2b261406161b0b490b96061b5b753b25365b2b351b251b051)) = box23072_6_gram27_run0 := by decide +kernel

private def box23072_6_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_6_gram27_run0.bind (run row23072Orientation.signs 12 0x81a7a87571a4a164a5b1a861746176216490712074baa187))).map Grid.toRows)
private def box23072_6_gram27_run32 : Option (Grid 12) := box23072_6_gram27_run32Rows.map Grid.ofRows
private theorem box23072_6_gram27_run32_eq : (box23072_6_gram27_run0.bind (run row23072Orientation.signs 12 0x81a7a87571a4a164a5b1a861746176216490712074baa187)) = box23072_6_gram27_run32 := by decide +kernel

private theorem box23072_6_gram27_run : box23072_6_gram25_right.bind (run row23072Orientation.signs 44 0x81a7a87571a4a164a5b1a861746176216490712074baa18721b5a16471647064215376a286b1a8617461b261a2614061b4906490321074ba61b521b5a16465b2b261406161b0b490b96061b5b753b25365b2b351b251b051) = box23072_6_gram27_run32 :=
  run_from_eq row23072Orientation.signs 32 12 0x81a7a87571a4a164a5b1a861746176216490712074baa18721b5a16471647064215376a286b1a8617461b261a2614061b4906490321074ba61b521b5a16465b2b261406161b0b490b96061b5b753b25365b2b351b251b051 box23072_6_gram27_run0_eq (box23072_6_gram27_run32_eq)

def box23072_6_gram27 : Tree 12 := .close 44 0x81a7a87571a4a164a5b1a861746176216490712074baa18721b5a16471647064215376a286b1a8617461b261a2614061b4906490321074ba61b521b5a16465b2b261406161b0b490b96061b5b753b25365b2b351b251b051
private theorem box23072_6_gram27_checked : box23072_6_gram27.checkToFrom row23072Orientation.signs (fun _ => false) box23072_6_gram25_right = true :=
  Tree.checkToFrom_close_eq box23072_6_gram27_run (by decide +kernel)

def box23072_6_gram25 : Tree 12 := .split 10 0x6510215361b02130321061b573852153b0515310 1 11 (136507749586643) box23072_6_gram26 box23072_6_gram27
private theorem box23072_6_gram25_checked : box23072_6_gram25.checkToFrom row23072Orientation.signs (fun _ => false) box23072_6_gram23_right = true :=
  Tree.checkToFrom_split_eq box23072_6_gram25_run box23072_6_gram25_left_eq box23072_6_gram25_right_eq box23072_6_gram26_checked box23072_6_gram27_checked

def box23072_6_gram23 : Tree 12 := .split 3 0x54b1b460b051 0 5 (163333357039776) box23072_6_gram24 box23072_6_gram25
private theorem box23072_6_gram23_checked : box23072_6_gram23.checkToFrom row23072Orientation.signs (fun _ => false) box23072_6_gram22_left = true :=
  Tree.checkToFrom_split_eq box23072_6_gram23_run box23072_6_gram23_left_eq box23072_6_gram23_right_eq box23072_6_gram24_checked box23072_6_gram25_checked

private def box23072_6_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_6_gram22_right.bind (run row23072Orientation.signs 32 0x764074ba40767064b753b451762173217460712074ba547661b521b5b2657164706465b27621b4607460712061b521b5b26571a4a164706465b2b061746074ba61b5b265706465b2b46074baa1b5b753b253b451b351b051))).map Grid.toRows)
private def box23072_6_gram28_run0 : Option (Grid 12) := box23072_6_gram28_run0Rows.map Grid.ofRows
private theorem box23072_6_gram28_run0_eq : (box23072_6_gram22_right.bind (run row23072Orientation.signs 32 0x764074ba40767064b753b451762173217460712074ba547661b521b5b2657164706465b27621b4607460712061b521b5b26571a4a164706465b2b061746074ba61b5b265706465b2b46074baa1b5b753b253b451b351b051)) = box23072_6_gram28_run0 := by decide +kernel

private def box23072_6_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_6_gram28_run0.bind (run row23072Orientation.signs 12 0x764074ba40767064b753b451762173217460712074ba5476))).map Grid.toRows)
private def box23072_6_gram28_run32 : Option (Grid 12) := box23072_6_gram28_run32Rows.map Grid.ofRows
private theorem box23072_6_gram28_run32_eq : (box23072_6_gram28_run0.bind (run row23072Orientation.signs 12 0x764074ba40767064b753b451762173217460712074ba5476)) = box23072_6_gram28_run32 := by decide +kernel

private theorem box23072_6_gram28_run : box23072_6_gram22_right.bind (run row23072Orientation.signs 44 0x764074ba40767064b753b451762173217460712074ba547661b521b5b2657164706465b27621b4607460712061b521b5b26571a4a164706465b2b061746074ba61b5b265706465b2b46074baa1b5b753b253b451b351b051) = box23072_6_gram28_run32 :=
  run_from_eq row23072Orientation.signs 32 12 0x764074ba40767064b753b451762173217460712074ba547661b521b5b2657164706465b27621b4607460712061b521b5b26571a4a164706465b2b061746074ba61b5b265706465b2b46074baa1b5b753b253b451b351b051 box23072_6_gram28_run0_eq (box23072_6_gram28_run32_eq)

def box23072_6_gram28 : Tree 12 := .close 44 0x764074ba40767064b753b451762173217460712074ba547661b521b5b2657164706465b27621b4607460712061b521b5b26571a4a164706465b2b061746074ba61b5b265706465b2b46074baa1b5b753b253b451b351b051
private theorem box23072_6_gram28_checked : box23072_6_gram28.checkToFrom row23072Orientation.signs (fun _ => false) box23072_6_gram22_right = true :=
  Tree.checkToFrom_close_eq box23072_6_gram28_run (by decide +kernel)

def box23072_6_gram22 : Tree 12 := .split 15 0x502121303210215321303210215321303210215321303210215321303210 1 11 (159796477886776) box23072_6_gram23 box23072_6_gram28
private theorem box23072_6_gram22_checked : box23072_6_gram22.checkToFrom row23072Orientation.signs (fun _ => false) box23072_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box23072_6_gram22_run box23072_6_gram22_left_eq box23072_6_gram22_right_eq box23072_6_gram23_checked box23072_6_gram28_checked

def box23072_6_gram0 : Tree 12 := .split 28 0x746021303210215376a2657221303210a2767185215376a2213071203210215321303210a2767385a0647064215376a2a062649021303210 1 11 (113219021286510) box23072_6_gram1 box23072_6_gram22
private theorem box23072_6_gram0_checked : box23072_6_gram0.checkToFrom row23072Orientation.signs (fun _ => false) box23072_6_start = true :=
  Tree.checkToFrom_split_eq box23072_6_gram0_run box23072_6_gram0_left_eq box23072_6_gram0_right_eq box23072_6_gram1_checked box23072_6_gram22_checked

def box23072_6 : CoherenceTree 12 := .box box23072_6_gram0

theorem box23072_6_checked : box23072_6.withAngles row23072Pattern row23072Orientation.signs row23072Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23072Pattern) (s := row23072Orientation.signs) (cuts := row23072Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box23072_6_gram0)
    box23072_6_start_eq box23072_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
