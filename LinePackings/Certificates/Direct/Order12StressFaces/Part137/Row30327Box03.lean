module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30327Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30327Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30327 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30327_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30327Pattern row30327Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box30327_3_start : Option (Grid 12) := box30327_3_startRows.map Grid.ofRows
private theorem box30327_3_start_eq : (some (angleStart row30327Pattern row30327Cuts (204896190859312, 205265626766245))) = box30327_3_start := by decide +kernel

private def box30327_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_3_start.bind (run row30327Orientation.signs 6 0x218553b881b582a542a565a2))).map Grid.toRows)
private def box30327_3_gram0_run0 : Option (Grid 12) := box30327_3_gram0_run0Rows.map Grid.ofRows
private theorem box30327_3_gram0_run0_eq : (box30327_3_start.bind (run row30327Orientation.signs 6 0x218553b881b582a542a565a2)) = box30327_3_gram0_run0 := by decide +kernel

private theorem box30327_3_gram0_run : box30327_3_start.bind (run row30327Orientation.signs 6 0x218553b881b582a542a565a2) = box30327_3_gram0_run0 :=
  box30327_3_gram0_run0_eq

private def box30327_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_3_gram0_run0 0 0 0 5 (111046945961443) false).map Grid.toRows)
private def box30327_3_gram0_left : Option (Grid 12) := box30327_3_gram0_leftRows.map Grid.ofRows
private theorem box30327_3_gram0_left_eq : splitChild? row30327Orientation.signs box30327_3_gram0_run0 0 0 0 5 (111046945961443) false = box30327_3_gram0_left := by decide +kernel

private def box30327_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_3_gram0_run0 0 0 0 5 (111046945961443) true).map Grid.toRows)
private def box30327_3_gram0_right : Option (Grid 12) := box30327_3_gram0_rightRows.map Grid.ofRows
private theorem box30327_3_gram0_right_eq : splitChild? row30327Orientation.signs box30327_3_gram0_run0 0 0 0 5 (111046945961443) true = box30327_3_gram0_right := by decide +kernel

private def box30327_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_3_gram0_left.bind (run row30327Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30327_3_gram1_run0 : Option (Grid 12) := box30327_3_gram1_run0Rows.map Grid.ofRows
private theorem box30327_3_gram1_run0_eq : (box30327_3_gram0_left.bind (run row30327Orientation.signs 1 0x2150)) = box30327_3_gram1_run0 := by decide +kernel

private theorem box30327_3_gram1_run : box30327_3_gram0_left.bind (run row30327Orientation.signs 1 0x2150) = box30327_3_gram1_run0 :=
  box30327_3_gram1_run0_eq

private def box30327_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_3_gram1_run0 0 0 0 8 (111046945961443) false).map Grid.toRows)
private def box30327_3_gram1_left : Option (Grid 12) := box30327_3_gram1_leftRows.map Grid.ofRows
private theorem box30327_3_gram1_left_eq : splitChild? row30327Orientation.signs box30327_3_gram1_run0 0 0 0 8 (111046945961443) false = box30327_3_gram1_left := by decide +kernel

private def box30327_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_3_gram1_run0 0 0 0 8 (111046945961443) true).map Grid.toRows)
private def box30327_3_gram1_right : Option (Grid 12) := box30327_3_gram1_rightRows.map Grid.ofRows
private theorem box30327_3_gram1_right_eq : splitChild? row30327Orientation.signs box30327_3_gram1_run0 0 0 0 8 (111046945961443) true = box30327_3_gram1_right := by decide +kernel

private def box30327_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_3_gram1_left.bind (run row30327Orientation.signs 8 0x32858253823053203210318081208210))).map Grid.toRows)
private def box30327_3_gram2_run0 : Option (Grid 12) := box30327_3_gram2_run0Rows.map Grid.ofRows
private theorem box30327_3_gram2_run0_eq : (box30327_3_gram1_left.bind (run row30327Orientation.signs 8 0x32858253823053203210318081208210)) = box30327_3_gram2_run0 := by decide +kernel

private theorem box30327_3_gram2_run : box30327_3_gram1_left.bind (run row30327Orientation.signs 8 0x32858253823053203210318081208210) = box30327_3_gram2_run0 :=
  box30327_3_gram2_run0_eq

def box30327_3_gram2 : Tree 12 := .close 8 0x32858253823053203210318081208210
private theorem box30327_3_gram2_checked : box30327_3_gram2.checkToFrom row30327Orientation.signs (fun _ => false) box30327_3_gram1_left = true :=
  Tree.checkToFrom_close_eq box30327_3_gram2_run (by decide +kernel)

private theorem box30327_3_gram3_run : box30327_3_gram1_right.bind (run row30327Orientation.signs 0 0x0) = box30327_3_gram1_right :=
  run_from_zero row30327Orientation.signs 0 box30327_3_gram1_right

private def box30327_3_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_3_gram1_right 0 0 0 8 (158156286363844) false).map Grid.toRows)
private def box30327_3_gram3_left : Option (Grid 12) := box30327_3_gram3_leftRows.map Grid.ofRows
private theorem box30327_3_gram3_left_eq : splitChild? row30327Orientation.signs box30327_3_gram1_right 0 0 0 8 (158156286363844) false = box30327_3_gram3_left := by decide +kernel

private def box30327_3_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_3_gram1_right 0 0 0 8 (158156286363844) true).map Grid.toRows)
private def box30327_3_gram3_right : Option (Grid 12) := box30327_3_gram3_rightRows.map Grid.ofRows
private theorem box30327_3_gram3_right_eq : splitChild? row30327Orientation.signs box30327_3_gram1_right 0 0 0 8 (158156286363844) true = box30327_3_gram3_right := by decide +kernel

private def box30327_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_3_gram3_left.bind (run row30327Orientation.signs 6 0x805353805310508231808210))).map Grid.toRows)
private def box30327_3_gram4_run0 : Option (Grid 12) := box30327_3_gram4_run0Rows.map Grid.ofRows
private theorem box30327_3_gram4_run0_eq : (box30327_3_gram3_left.bind (run row30327Orientation.signs 6 0x805353805310508231808210)) = box30327_3_gram4_run0 := by decide +kernel

private theorem box30327_3_gram4_run : box30327_3_gram3_left.bind (run row30327Orientation.signs 6 0x805353805310508231808210) = box30327_3_gram4_run0 :=
  box30327_3_gram4_run0_eq

def box30327_3_gram4 : Tree 12 := .close 6 0x805353805310508231808210
private theorem box30327_3_gram4_checked : box30327_3_gram4.checkToFrom row30327Orientation.signs (fun _ => false) box30327_3_gram3_left = true :=
  Tree.checkToFrom_close_eq box30327_3_gram4_run (by decide +kernel)

private def box30327_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_3_gram3_right.bind (run row30327Orientation.signs 2 0x31808130))).map Grid.toRows)
private def box30327_3_gram5_run0 : Option (Grid 12) := box30327_3_gram5_run0Rows.map Grid.ofRows
private theorem box30327_3_gram5_run0_eq : (box30327_3_gram3_right.bind (run row30327Orientation.signs 2 0x31808130)) = box30327_3_gram5_run0 := by decide +kernel

private theorem box30327_3_gram5_run : box30327_3_gram3_right.bind (run row30327Orientation.signs 2 0x31808130) = box30327_3_gram5_run0 :=
  box30327_3_gram5_run0_eq

private def box30327_3_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_3_gram5_run0 0 0 0 5 (63937605559042) false).map Grid.toRows)
private def box30327_3_gram5_left : Option (Grid 12) := box30327_3_gram5_leftRows.map Grid.ofRows
private theorem box30327_3_gram5_left_eq : splitChild? row30327Orientation.signs box30327_3_gram5_run0 0 0 0 5 (63937605559042) false = box30327_3_gram5_left := by decide +kernel

private def box30327_3_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_3_gram5_run0 0 0 0 5 (63937605559042) true).map Grid.toRows)
private def box30327_3_gram5_right : Option (Grid 12) := box30327_3_gram5_rightRows.map Grid.ofRows
private theorem box30327_3_gram5_right_eq : splitChild? row30327Orientation.signs box30327_3_gram5_run0 0 0 0 5 (63937605559042) true = box30327_3_gram5_right := by decide +kernel

private def box30327_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_3_gram5_left.bind (run row30327Orientation.signs 3 0x805353805310))).map Grid.toRows)
private def box30327_3_gram6_run0 : Option (Grid 12) := box30327_3_gram6_run0Rows.map Grid.ofRows
private theorem box30327_3_gram6_run0_eq : (box30327_3_gram5_left.bind (run row30327Orientation.signs 3 0x805353805310)) = box30327_3_gram6_run0 := by decide +kernel

private theorem box30327_3_gram6_run : box30327_3_gram5_left.bind (run row30327Orientation.signs 3 0x805353805310) = box30327_3_gram6_run0 :=
  box30327_3_gram6_run0_eq

def box30327_3_gram6 : Tree 12 := .close 3 0x805353805310
private theorem box30327_3_gram6_checked : box30327_3_gram6.checkToFrom row30327Orientation.signs (fun _ => false) box30327_3_gram5_left = true :=
  Tree.checkToFrom_close_eq box30327_3_gram6_run (by decide +kernel)

private def box30327_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_3_gram5_right.bind (run row30327Orientation.signs 3 0x312032102150))).map Grid.toRows)
private def box30327_3_gram7_run0 : Option (Grid 12) := box30327_3_gram7_run0Rows.map Grid.ofRows
private theorem box30327_3_gram7_run0_eq : (box30327_3_gram5_right.bind (run row30327Orientation.signs 3 0x312032102150)) = box30327_3_gram7_run0 := by decide +kernel

private theorem box30327_3_gram7_run : box30327_3_gram5_right.bind (run row30327Orientation.signs 3 0x312032102150) = box30327_3_gram7_run0 :=
  box30327_3_gram7_run0_eq

private def box30327_3_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_3_gram7_run0 0 0 0 5 (87492275760242) false).map Grid.toRows)
private def box30327_3_gram7_left : Option (Grid 12) := box30327_3_gram7_leftRows.map Grid.ofRows
private theorem box30327_3_gram7_left_eq : splitChild? row30327Orientation.signs box30327_3_gram7_run0 0 0 0 5 (87492275760242) false = box30327_3_gram7_left := by decide +kernel

private def box30327_3_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_3_gram7_run0 0 0 0 5 (87492275760242) true).map Grid.toRows)
private def box30327_3_gram7_right : Option (Grid 12) := box30327_3_gram7_rightRows.map Grid.ofRows
private theorem box30327_3_gram7_right_eq : splitChild? row30327Orientation.signs box30327_3_gram7_run0 0 0 0 5 (87492275760242) true = box30327_3_gram7_right := by decide +kernel

private def box30327_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_3_gram7_left.bind (run row30327Orientation.signs 3 0x805353805310))).map Grid.toRows)
private def box30327_3_gram8_run0 : Option (Grid 12) := box30327_3_gram8_run0Rows.map Grid.ofRows
private theorem box30327_3_gram8_run0_eq : (box30327_3_gram7_left.bind (run row30327Orientation.signs 3 0x805353805310)) = box30327_3_gram8_run0 := by decide +kernel

private theorem box30327_3_gram8_run : box30327_3_gram7_left.bind (run row30327Orientation.signs 3 0x805353805310) = box30327_3_gram8_run0 :=
  box30327_3_gram8_run0_eq

def box30327_3_gram8 : Tree 12 := .close 3 0x805353805310
private theorem box30327_3_gram8_checked : box30327_3_gram8.checkToFrom row30327Orientation.signs (fun _ => false) box30327_3_gram7_left = true :=
  Tree.checkToFrom_close_eq box30327_3_gram8_run (by decide +kernel)

private def box30327_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_3_gram7_right.bind (run row30327Orientation.signs 3 0x532032102150))).map Grid.toRows)
private def box30327_3_gram9_run0 : Option (Grid 12) := box30327_3_gram9_run0Rows.map Grid.ofRows
private theorem box30327_3_gram9_run0_eq : (box30327_3_gram7_right.bind (run row30327Orientation.signs 3 0x532032102150)) = box30327_3_gram9_run0 := by decide +kernel

private theorem box30327_3_gram9_run : box30327_3_gram7_right.bind (run row30327Orientation.signs 3 0x532032102150) = box30327_3_gram9_run0 :=
  box30327_3_gram9_run0_eq

private def box30327_3_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_3_gram9_run0 0 0 0 8 (181710956565044) false).map Grid.toRows)
private def box30327_3_gram9_left : Option (Grid 12) := box30327_3_gram9_leftRows.map Grid.ofRows
private theorem box30327_3_gram9_left_eq : splitChild? row30327Orientation.signs box30327_3_gram9_run0 0 0 0 8 (181710956565044) false = box30327_3_gram9_left := by decide +kernel

private def box30327_3_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_3_gram9_run0 0 0 0 8 (181710956565044) true).map Grid.toRows)
private def box30327_3_gram9_right : Option (Grid 12) := box30327_3_gram9_rightRows.map Grid.ofRows
private theorem box30327_3_gram9_right_eq : splitChild? row30327Orientation.signs box30327_3_gram9_run0 0 0 0 8 (181710956565044) true = box30327_3_gram9_right := by decide +kernel

private def box30327_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_3_gram9_left.bind (run row30327Orientation.signs 3 0x325153803180))).map Grid.toRows)
private def box30327_3_gram10_run0 : Option (Grid 12) := box30327_3_gram10_run0Rows.map Grid.ofRows
private theorem box30327_3_gram10_run0_eq : (box30327_3_gram9_left.bind (run row30327Orientation.signs 3 0x325153803180)) = box30327_3_gram10_run0 := by decide +kernel

private theorem box30327_3_gram10_run : box30327_3_gram9_left.bind (run row30327Orientation.signs 3 0x325153803180) = box30327_3_gram10_run0 :=
  box30327_3_gram10_run0_eq

def box30327_3_gram10 : Tree 12 := .close 3 0x325153803180
private theorem box30327_3_gram10_checked : box30327_3_gram10.checkToFrom row30327Orientation.signs (fun _ => false) box30327_3_gram9_left = true :=
  Tree.checkToFrom_close_eq box30327_3_gram10_run (by decide +kernel)

private def box30327_3_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_3_gram9_right.bind (run row30327Orientation.signs 5 0x32515380318081508130))).map Grid.toRows)
private def box30327_3_gram11_run0 : Option (Grid 12) := box30327_3_gram11_run0Rows.map Grid.ofRows
private theorem box30327_3_gram11_run0_eq : (box30327_3_gram9_right.bind (run row30327Orientation.signs 5 0x32515380318081508130)) = box30327_3_gram11_run0 := by decide +kernel

private theorem box30327_3_gram11_run : box30327_3_gram9_right.bind (run row30327Orientation.signs 5 0x32515380318081508130) = box30327_3_gram11_run0 :=
  box30327_3_gram11_run0_eq

def box30327_3_gram11 : Tree 12 := .close 5 0x32515380318081508130
private theorem box30327_3_gram11_checked : box30327_3_gram11.checkToFrom row30327Orientation.signs (fun _ => false) box30327_3_gram9_right = true :=
  Tree.checkToFrom_close_eq box30327_3_gram11_run (by decide +kernel)

def box30327_3_gram9 : Tree 12 := .split 3 0x532032102150 0 8 (181710956565044) box30327_3_gram10 box30327_3_gram11
private theorem box30327_3_gram9_checked : box30327_3_gram9.checkToFrom row30327Orientation.signs (fun _ => false) box30327_3_gram7_right = true :=
  Tree.checkToFrom_split_eq box30327_3_gram9_run box30327_3_gram9_left_eq box30327_3_gram9_right_eq box30327_3_gram10_checked box30327_3_gram11_checked

def box30327_3_gram7 : Tree 12 := .split 3 0x312032102150 0 5 (87492275760242) box30327_3_gram8 box30327_3_gram9
private theorem box30327_3_gram7_checked : box30327_3_gram7.checkToFrom row30327Orientation.signs (fun _ => false) box30327_3_gram5_right = true :=
  Tree.checkToFrom_split_eq box30327_3_gram7_run box30327_3_gram7_left_eq box30327_3_gram7_right_eq box30327_3_gram8_checked box30327_3_gram9_checked

def box30327_3_gram5 : Tree 12 := .split 2 0x31808130 0 5 (63937605559042) box30327_3_gram6 box30327_3_gram7
private theorem box30327_3_gram5_checked : box30327_3_gram5.checkToFrom row30327Orientation.signs (fun _ => false) box30327_3_gram3_right = true :=
  Tree.checkToFrom_split_eq box30327_3_gram5_run box30327_3_gram5_left_eq box30327_3_gram5_right_eq box30327_3_gram6_checked box30327_3_gram7_checked

def box30327_3_gram3 : Tree 12 := .split 0 0x0 0 8 (158156286363844) box30327_3_gram4 box30327_3_gram5
private theorem box30327_3_gram3_checked : box30327_3_gram3.checkToFrom row30327Orientation.signs (fun _ => false) box30327_3_gram1_right = true :=
  Tree.checkToFrom_split_eq box30327_3_gram3_run box30327_3_gram3_left_eq box30327_3_gram3_right_eq box30327_3_gram4_checked box30327_3_gram5_checked

def box30327_3_gram1 : Tree 12 := .split 1 0x2150 0 8 (111046945961443) box30327_3_gram2 box30327_3_gram3
private theorem box30327_3_gram1_checked : box30327_3_gram1.checkToFrom row30327Orientation.signs (fun _ => false) box30327_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box30327_3_gram1_run box30327_3_gram1_left_eq box30327_3_gram1_right_eq box30327_3_gram2_checked box30327_3_gram3_checked

private def box30327_3_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_3_gram0_right.bind (run row30327Orientation.signs 1 0x4051))).map Grid.toRows)
private def box30327_3_gram12_run0 : Option (Grid 12) := box30327_3_gram12_run0Rows.map Grid.ofRows
private theorem box30327_3_gram12_run0_eq : (box30327_3_gram0_right.bind (run row30327Orientation.signs 1 0x4051)) = box30327_3_gram12_run0 := by decide +kernel

private theorem box30327_3_gram12_run : box30327_3_gram0_right.bind (run row30327Orientation.signs 1 0x4051) = box30327_3_gram12_run0 :=
  box30327_3_gram12_run0_eq

private def box30327_3_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_3_gram12_run0 0 0 0 8 (111046945961443) false).map Grid.toRows)
private def box30327_3_gram12_left : Option (Grid 12) := box30327_3_gram12_leftRows.map Grid.ofRows
private theorem box30327_3_gram12_left_eq : splitChild? row30327Orientation.signs box30327_3_gram12_run0 0 0 0 8 (111046945961443) false = box30327_3_gram12_left := by decide +kernel

private def box30327_3_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_3_gram12_run0 0 0 0 8 (111046945961443) true).map Grid.toRows)
private def box30327_3_gram12_right : Option (Grid 12) := box30327_3_gram12_rightRows.map Grid.ofRows
private theorem box30327_3_gram12_right_eq : splitChild? row30327Orientation.signs box30327_3_gram12_run0 0 0 0 8 (111046945961443) true = box30327_3_gram12_right := by decide +kernel

private theorem box30327_3_gram13_run : box30327_3_gram12_left.bind (run row30327Orientation.signs 0 0x0) = box30327_3_gram12_left :=
  run_from_zero row30327Orientation.signs 0 box30327_3_gram12_left

private def box30327_3_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_3_gram12_left 0 0 0 5 (158156286363844) false).map Grid.toRows)
private def box30327_3_gram13_left : Option (Grid 12) := box30327_3_gram13_leftRows.map Grid.ofRows
private theorem box30327_3_gram13_left_eq : splitChild? row30327Orientation.signs box30327_3_gram12_left 0 0 0 5 (158156286363844) false = box30327_3_gram13_left := by decide +kernel

private def box30327_3_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_3_gram12_left 0 0 0 5 (158156286363844) true).map Grid.toRows)
private def box30327_3_gram13_right : Option (Grid 12) := box30327_3_gram13_rightRows.map Grid.ofRows
private theorem box30327_3_gram13_right_eq : splitChild? row30327Orientation.signs box30327_3_gram12_left 0 0 0 5 (158156286363844) true = box30327_3_gram13_right := by decide +kernel

private def box30327_3_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_3_gram13_left.bind (run row30327Orientation.signs 3 0x805282102150))).map Grid.toRows)
private def box30327_3_gram14_run0 : Option (Grid 12) := box30327_3_gram14_run0Rows.map Grid.ofRows
private theorem box30327_3_gram14_run0_eq : (box30327_3_gram13_left.bind (run row30327Orientation.signs 3 0x805282102150)) = box30327_3_gram14_run0 := by decide +kernel

private theorem box30327_3_gram14_run : box30327_3_gram13_left.bind (run row30327Orientation.signs 3 0x805282102150) = box30327_3_gram14_run0 :=
  box30327_3_gram14_run0_eq

def box30327_3_gram14 : Tree 12 := .close 3 0x805282102150
private theorem box30327_3_gram14_checked : box30327_3_gram14.checkToFrom row30327Orientation.signs (fun _ => false) box30327_3_gram13_left = true :=
  Tree.checkToFrom_close_eq box30327_3_gram14_run (by decide +kernel)

private def box30327_3_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_3_gram13_right.bind (run row30327Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30327_3_gram15_run0 : Option (Grid 12) := box30327_3_gram15_run0Rows.map Grid.ofRows
private theorem box30327_3_gram15_run0_eq : (box30327_3_gram13_right.bind (run row30327Orientation.signs 1 0x2150)) = box30327_3_gram15_run0 := by decide +kernel

private theorem box30327_3_gram15_run : box30327_3_gram13_right.bind (run row30327Orientation.signs 1 0x2150) = box30327_3_gram15_run0 :=
  box30327_3_gram15_run0_eq

private def box30327_3_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_3_gram15_run0 0 0 0 8 (63937605559042) false).map Grid.toRows)
private def box30327_3_gram15_left : Option (Grid 12) := box30327_3_gram15_leftRows.map Grid.ofRows
private theorem box30327_3_gram15_left_eq : splitChild? row30327Orientation.signs box30327_3_gram15_run0 0 0 0 8 (63937605559042) false = box30327_3_gram15_left := by decide +kernel

private def box30327_3_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_3_gram15_run0 0 0 0 8 (63937605559042) true).map Grid.toRows)
private def box30327_3_gram15_right : Option (Grid 12) := box30327_3_gram15_rightRows.map Grid.ofRows
private theorem box30327_3_gram15_right_eq : splitChild? row30327Orientation.signs box30327_3_gram15_run0 0 0 0 8 (63937605559042) true = box30327_3_gram15_right := by decide +kernel

private def box30327_3_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_3_gram15_left.bind (run row30327Orientation.signs 2 0x85208210))).map Grid.toRows)
private def box30327_3_gram16_run0 : Option (Grid 12) := box30327_3_gram16_run0Rows.map Grid.ofRows
private theorem box30327_3_gram16_run0_eq : (box30327_3_gram15_left.bind (run row30327Orientation.signs 2 0x85208210)) = box30327_3_gram16_run0 := by decide +kernel

private theorem box30327_3_gram16_run : box30327_3_gram15_left.bind (run row30327Orientation.signs 2 0x85208210) = box30327_3_gram16_run0 :=
  box30327_3_gram16_run0_eq

def box30327_3_gram16 : Tree 12 := .close 2 0x85208210
private theorem box30327_3_gram16_checked : box30327_3_gram16.checkToFrom row30327Orientation.signs (fun _ => false) box30327_3_gram15_left = true :=
  Tree.checkToFrom_close_eq box30327_3_gram16_run (by decide +kernel)

private def box30327_3_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_3_gram15_right.bind (run row30327Orientation.signs 1 0x8210))).map Grid.toRows)
private def box30327_3_gram17_run0 : Option (Grid 12) := box30327_3_gram17_run0Rows.map Grid.ofRows
private theorem box30327_3_gram17_run0_eq : (box30327_3_gram15_right.bind (run row30327Orientation.signs 1 0x8210)) = box30327_3_gram17_run0 := by decide +kernel

private theorem box30327_3_gram17_run : box30327_3_gram15_right.bind (run row30327Orientation.signs 1 0x8210) = box30327_3_gram17_run0 :=
  box30327_3_gram17_run0_eq

private def box30327_3_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_3_gram17_run0 0 0 0 5 (181710956565044) false).map Grid.toRows)
private def box30327_3_gram17_left : Option (Grid 12) := box30327_3_gram17_leftRows.map Grid.ofRows
private theorem box30327_3_gram17_left_eq : splitChild? row30327Orientation.signs box30327_3_gram17_run0 0 0 0 5 (181710956565044) false = box30327_3_gram17_left := by decide +kernel

private def box30327_3_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_3_gram17_run0 0 0 0 5 (181710956565044) true).map Grid.toRows)
private def box30327_3_gram17_right : Option (Grid 12) := box30327_3_gram17_rightRows.map Grid.ofRows
private theorem box30327_3_gram17_right_eq : splitChild? row30327Orientation.signs box30327_3_gram17_run0 0 0 0 5 (181710956565044) true = box30327_3_gram17_right := by decide +kernel

private def box30327_3_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_3_gram17_left.bind (run row30327Orientation.signs 2 0x80528250))).map Grid.toRows)
private def box30327_3_gram18_run0 : Option (Grid 12) := box30327_3_gram18_run0Rows.map Grid.ofRows
private theorem box30327_3_gram18_run0_eq : (box30327_3_gram17_left.bind (run row30327Orientation.signs 2 0x80528250)) = box30327_3_gram18_run0 := by decide +kernel

private theorem box30327_3_gram18_run : box30327_3_gram17_left.bind (run row30327Orientation.signs 2 0x80528250) = box30327_3_gram18_run0 :=
  box30327_3_gram18_run0_eq

def box30327_3_gram18 : Tree 12 := .close 2 0x80528250
private theorem box30327_3_gram18_checked : box30327_3_gram18.checkToFrom row30327Orientation.signs (fun _ => false) box30327_3_gram17_left = true :=
  Tree.checkToFrom_close_eq box30327_3_gram18_run (by decide +kernel)

private def box30327_3_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_3_gram17_right.bind (run row30327Orientation.signs 5 0x52808250821021858150))).map Grid.toRows)
private def box30327_3_gram19_run0 : Option (Grid 12) := box30327_3_gram19_run0Rows.map Grid.ofRows
private theorem box30327_3_gram19_run0_eq : (box30327_3_gram17_right.bind (run row30327Orientation.signs 5 0x52808250821021858150)) = box30327_3_gram19_run0 := by decide +kernel

private theorem box30327_3_gram19_run : box30327_3_gram17_right.bind (run row30327Orientation.signs 5 0x52808250821021858150) = box30327_3_gram19_run0 :=
  box30327_3_gram19_run0_eq

def box30327_3_gram19 : Tree 12 := .close 5 0x52808250821021858150
private theorem box30327_3_gram19_checked : box30327_3_gram19.checkToFrom row30327Orientation.signs (fun _ => false) box30327_3_gram17_right = true :=
  Tree.checkToFrom_close_eq box30327_3_gram19_run (by decide +kernel)

def box30327_3_gram17 : Tree 12 := .split 1 0x8210 0 5 (181710956565044) box30327_3_gram18 box30327_3_gram19
private theorem box30327_3_gram17_checked : box30327_3_gram17.checkToFrom row30327Orientation.signs (fun _ => false) box30327_3_gram15_right = true :=
  Tree.checkToFrom_split_eq box30327_3_gram17_run box30327_3_gram17_left_eq box30327_3_gram17_right_eq box30327_3_gram18_checked box30327_3_gram19_checked

def box30327_3_gram15 : Tree 12 := .split 1 0x2150 0 8 (63937605559042) box30327_3_gram16 box30327_3_gram17
private theorem box30327_3_gram15_checked : box30327_3_gram15.checkToFrom row30327Orientation.signs (fun _ => false) box30327_3_gram13_right = true :=
  Tree.checkToFrom_split_eq box30327_3_gram15_run box30327_3_gram15_left_eq box30327_3_gram15_right_eq box30327_3_gram16_checked box30327_3_gram17_checked

def box30327_3_gram13 : Tree 12 := .split 0 0x0 0 5 (158156286363844) box30327_3_gram14 box30327_3_gram15
private theorem box30327_3_gram13_checked : box30327_3_gram13.checkToFrom row30327Orientation.signs (fun _ => false) box30327_3_gram12_left = true :=
  Tree.checkToFrom_split_eq box30327_3_gram13_run box30327_3_gram13_left_eq box30327_3_gram13_right_eq box30327_3_gram14_checked box30327_3_gram15_checked

private theorem box30327_3_gram20_run : box30327_3_gram12_right.bind (run row30327Orientation.signs 0 0x0) = box30327_3_gram12_right :=
  run_from_zero row30327Orientation.signs 0 box30327_3_gram12_right

private def box30327_3_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_3_gram12_right 0 0 0 5 (158156286363844) false).map Grid.toRows)
private def box30327_3_gram20_left : Option (Grid 12) := box30327_3_gram20_leftRows.map Grid.ofRows
private theorem box30327_3_gram20_left_eq : splitChild? row30327Orientation.signs box30327_3_gram12_right 0 0 0 5 (158156286363844) false = box30327_3_gram20_left := by decide +kernel

private def box30327_3_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_3_gram12_right 0 0 0 5 (158156286363844) true).map Grid.toRows)
private def box30327_3_gram20_right : Option (Grid 12) := box30327_3_gram20_rightRows.map Grid.ofRows
private theorem box30327_3_gram20_right_eq : splitChild? row30327Orientation.signs box30327_3_gram12_right 0 0 0 5 (158156286363844) true = box30327_3_gram20_right := by decide +kernel

private def box30327_3_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_3_gram20_left.bind (run row30327Orientation.signs 1 0x6052))).map Grid.toRows)
private def box30327_3_gram21_run0 : Option (Grid 12) := box30327_3_gram21_run0Rows.map Grid.ofRows
private theorem box30327_3_gram21_run0_eq : (box30327_3_gram20_left.bind (run row30327Orientation.signs 1 0x6052)) = box30327_3_gram21_run0 := by decide +kernel

private theorem box30327_3_gram21_run : box30327_3_gram20_left.bind (run row30327Orientation.signs 1 0x6052) = box30327_3_gram21_run0 :=
  box30327_3_gram21_run0_eq

private def box30327_3_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_3_gram21_run0 0 0 0 8 (158156286363844) false).map Grid.toRows)
private def box30327_3_gram21_left : Option (Grid 12) := box30327_3_gram21_leftRows.map Grid.ofRows
private theorem box30327_3_gram21_left_eq : splitChild? row30327Orientation.signs box30327_3_gram21_run0 0 0 0 8 (158156286363844) false = box30327_3_gram21_left := by decide +kernel

private def box30327_3_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_3_gram21_run0 0 0 0 8 (158156286363844) true).map Grid.toRows)
private def box30327_3_gram21_right : Option (Grid 12) := box30327_3_gram21_rightRows.map Grid.ofRows
private theorem box30327_3_gram21_right_eq : splitChild? row30327Orientation.signs box30327_3_gram21_run0 0 0 0 8 (158156286363844) true = box30327_3_gram21_right := by decide +kernel

private theorem box30327_3_gram22_run : box30327_3_gram21_left.bind (run row30327Orientation.signs 0 0x0) = box30327_3_gram21_left :=
  run_from_zero row30327Orientation.signs 0 box30327_3_gram21_left

private def box30327_3_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_3_gram21_left 0 0 0 5 (134601616162643) false).map Grid.toRows)
private def box30327_3_gram22_left : Option (Grid 12) := box30327_3_gram22_leftRows.map Grid.ofRows
private theorem box30327_3_gram22_left_eq : splitChild? row30327Orientation.signs box30327_3_gram21_left 0 0 0 5 (134601616162643) false = box30327_3_gram22_left := by decide +kernel

private def box30327_3_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_3_gram21_left 0 0 0 5 (134601616162643) true).map Grid.toRows)
private def box30327_3_gram22_right : Option (Grid 12) := box30327_3_gram22_rightRows.map Grid.ofRows
private theorem box30327_3_gram22_right_eq : splitChild? row30327Orientation.signs box30327_3_gram21_left 0 0 0 5 (134601616162643) true = box30327_3_gram22_right := by decide +kernel

private def box30327_3_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_3_gram22_left.bind (run row30327Orientation.signs 4 0x8052825082102150))).map Grid.toRows)
private def box30327_3_gram23_run0 : Option (Grid 12) := box30327_3_gram23_run0Rows.map Grid.ofRows
private theorem box30327_3_gram23_run0_eq : (box30327_3_gram22_left.bind (run row30327Orientation.signs 4 0x8052825082102150)) = box30327_3_gram23_run0 := by decide +kernel

private theorem box30327_3_gram23_run : box30327_3_gram22_left.bind (run row30327Orientation.signs 4 0x8052825082102150) = box30327_3_gram23_run0 :=
  box30327_3_gram23_run0_eq

def box30327_3_gram23 : Tree 12 := .close 4 0x8052825082102150
private theorem box30327_3_gram23_checked : box30327_3_gram23.checkToFrom row30327Orientation.signs (fun _ => false) box30327_3_gram22_left = true :=
  Tree.checkToFrom_close_eq box30327_3_gram23_run (by decide +kernel)

private def box30327_3_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_3_gram22_right.bind (run row30327Orientation.signs 7 0x2085508280528250821081502150))).map Grid.toRows)
private def box30327_3_gram24_run0 : Option (Grid 12) := box30327_3_gram24_run0Rows.map Grid.ofRows
private theorem box30327_3_gram24_run0_eq : (box30327_3_gram22_right.bind (run row30327Orientation.signs 7 0x2085508280528250821081502150)) = box30327_3_gram24_run0 := by decide +kernel

private theorem box30327_3_gram24_run : box30327_3_gram22_right.bind (run row30327Orientation.signs 7 0x2085508280528250821081502150) = box30327_3_gram24_run0 :=
  box30327_3_gram24_run0_eq

def box30327_3_gram24 : Tree 12 := .close 7 0x2085508280528250821081502150
private theorem box30327_3_gram24_checked : box30327_3_gram24.checkToFrom row30327Orientation.signs (fun _ => false) box30327_3_gram22_right = true :=
  Tree.checkToFrom_close_eq box30327_3_gram24_run (by decide +kernel)

def box30327_3_gram22 : Tree 12 := .split 0 0x0 0 5 (134601616162643) box30327_3_gram23 box30327_3_gram24
private theorem box30327_3_gram22_checked : box30327_3_gram22.checkToFrom row30327Orientation.signs (fun _ => false) box30327_3_gram21_left = true :=
  Tree.checkToFrom_split_eq box30327_3_gram22_run box30327_3_gram22_left_eq box30327_3_gram22_right_eq box30327_3_gram23_checked box30327_3_gram24_checked

private def box30327_3_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_3_gram21_right.bind (run row30327Orientation.signs 1 0x8130))).map Grid.toRows)
private def box30327_3_gram25_run0 : Option (Grid 12) := box30327_3_gram25_run0Rows.map Grid.ofRows
private theorem box30327_3_gram25_run0_eq : (box30327_3_gram21_right.bind (run row30327Orientation.signs 1 0x8130)) = box30327_3_gram25_run0 := by decide +kernel

private theorem box30327_3_gram25_run : box30327_3_gram21_right.bind (run row30327Orientation.signs 1 0x8130) = box30327_3_gram25_run0 :=
  box30327_3_gram25_run0_eq

private def box30327_3_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_3_gram25_run0 0 0 0 5 (134601616162643) false).map Grid.toRows)
private def box30327_3_gram25_left : Option (Grid 12) := box30327_3_gram25_leftRows.map Grid.ofRows
private theorem box30327_3_gram25_left_eq : splitChild? row30327Orientation.signs box30327_3_gram25_run0 0 0 0 5 (134601616162643) false = box30327_3_gram25_left := by decide +kernel

private def box30327_3_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_3_gram25_run0 0 0 0 5 (134601616162643) true).map Grid.toRows)
private def box30327_3_gram25_right : Option (Grid 12) := box30327_3_gram25_rightRows.map Grid.ofRows
private theorem box30327_3_gram25_right_eq : splitChild? row30327Orientation.signs box30327_3_gram25_run0 0 0 0 5 (134601616162643) true = box30327_3_gram25_right := by decide +kernel

private def box30327_3_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_3_gram25_left.bind (run row30327Orientation.signs 2 0x32102150))).map Grid.toRows)
private def box30327_3_gram26_run0 : Option (Grid 12) := box30327_3_gram26_run0Rows.map Grid.ofRows
private theorem box30327_3_gram26_run0_eq : (box30327_3_gram25_left.bind (run row30327Orientation.signs 2 0x32102150)) = box30327_3_gram26_run0 := by decide +kernel

private theorem box30327_3_gram26_run : box30327_3_gram25_left.bind (run row30327Orientation.signs 2 0x32102150) = box30327_3_gram26_run0 :=
  box30327_3_gram26_run0_eq

private def box30327_3_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_3_gram26_run0 0 0 0 8 (181710956565044) false).map Grid.toRows)
private def box30327_3_gram26_left : Option (Grid 12) := box30327_3_gram26_leftRows.map Grid.ofRows
private theorem box30327_3_gram26_left_eq : splitChild? row30327Orientation.signs box30327_3_gram26_run0 0 0 0 8 (181710956565044) false = box30327_3_gram26_left := by decide +kernel

private def box30327_3_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_3_gram26_run0 0 0 0 8 (181710956565044) true).map Grid.toRows)
private def box30327_3_gram26_right : Option (Grid 12) := box30327_3_gram26_rightRows.map Grid.ofRows
private theorem box30327_3_gram26_right_eq : splitChild? row30327Orientation.signs box30327_3_gram26_run0 0 0 0 8 (181710956565044) true = box30327_3_gram26_right := by decide +kernel

private def box30327_3_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_3_gram26_left.bind (run row30327Orientation.signs 5 0x80535380531031808150))).map Grid.toRows)
private def box30327_3_gram27_run0 : Option (Grid 12) := box30327_3_gram27_run0Rows.map Grid.ofRows
private theorem box30327_3_gram27_run0_eq : (box30327_3_gram26_left.bind (run row30327Orientation.signs 5 0x80535380531031808150)) = box30327_3_gram27_run0 := by decide +kernel

private theorem box30327_3_gram27_run : box30327_3_gram26_left.bind (run row30327Orientation.signs 5 0x80535380531031808150) = box30327_3_gram27_run0 :=
  box30327_3_gram27_run0_eq

def box30327_3_gram27 : Tree 12 := .close 5 0x80535380531031808150
private theorem box30327_3_gram27_checked : box30327_3_gram27.checkToFrom row30327Orientation.signs (fun _ => false) box30327_3_gram26_left = true :=
  Tree.checkToFrom_close_eq box30327_3_gram27_run (by decide +kernel)

private def box30327_3_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_3_gram26_right.bind (run row30327Orientation.signs 32 0xa076769470b3a083b05364a260a276a074a0531074a9a4b8b3a842a6a2b5b485a385b28542854085a05470b3b083a083b053405364a2a9825431b23143508230532031204210a4b8b3a8b485a3854385a354b431543132505320312032514380315054105310b0854085318081508130))).map Grid.toRows)
private def box30327_3_gram28_run0 : Option (Grid 12) := box30327_3_gram28_run0Rows.map Grid.ofRows
private theorem box30327_3_gram28_run0_eq : (box30327_3_gram26_right.bind (run row30327Orientation.signs 32 0xa076769470b3a083b05364a260a276a074a0531074a9a4b8b3a842a6a2b5b485a385b28542854085a05470b3b083a083b053405364a2a9825431b23143508230532031204210a4b8b3a8b485a3854385a354b431543132505320312032514380315054105310b0854085318081508130)) = box30327_3_gram28_run0 := by decide +kernel

private def box30327_3_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_3_gram28_run0.bind (run row30327Orientation.signs 24 0xa076769470b3a083b05364a260a276a074a0531074a9a4b8b3a842a6a2b5b485a385b28542854085a05470b3b083a083))).map Grid.toRows)
private def box30327_3_gram28_run32 : Option (Grid 12) := box30327_3_gram28_run32Rows.map Grid.ofRows
private theorem box30327_3_gram28_run32_eq : (box30327_3_gram28_run0.bind (run row30327Orientation.signs 24 0xa076769470b3a083b05364a260a276a074a0531074a9a4b8b3a842a6a2b5b485a385b28542854085a05470b3b083a083)) = box30327_3_gram28_run32 := by decide +kernel

private theorem box30327_3_gram28_run : box30327_3_gram26_right.bind (run row30327Orientation.signs 56 0xa076769470b3a083b05364a260a276a074a0531074a9a4b8b3a842a6a2b5b485a385b28542854085a05470b3b083a083b053405364a2a9825431b23143508230532031204210a4b8b3a8b485a3854385a354b431543132505320312032514380315054105310b0854085318081508130) = box30327_3_gram28_run32 :=
  run_from_eq row30327Orientation.signs 32 24 0xa076769470b3a083b05364a260a276a074a0531074a9a4b8b3a842a6a2b5b485a385b28542854085a05470b3b083a083b053405364a2a9825431b23143508230532031204210a4b8b3a8b485a3854385a354b431543132505320312032514380315054105310b0854085318081508130 box30327_3_gram28_run0_eq (box30327_3_gram28_run32_eq)

def box30327_3_gram28 : Tree 12 := .close 56 0xa076769470b3a083b05364a260a276a074a0531074a9a4b8b3a842a6a2b5b485a385b28542854085a05470b3b083a083b053405364a2a9825431b23143508230532031204210a4b8b3a8b485a3854385a354b431543132505320312032514380315054105310b0854085318081508130
private theorem box30327_3_gram28_checked : box30327_3_gram28.checkToFrom row30327Orientation.signs (fun _ => false) box30327_3_gram26_right = true :=
  Tree.checkToFrom_close_eq box30327_3_gram28_run (by decide +kernel)

def box30327_3_gram26 : Tree 12 := .split 2 0x32102150 0 8 (181710956565044) box30327_3_gram27 box30327_3_gram28
private theorem box30327_3_gram26_checked : box30327_3_gram26.checkToFrom row30327Orientation.signs (fun _ => false) box30327_3_gram25_left = true :=
  Tree.checkToFrom_split_eq box30327_3_gram26_run box30327_3_gram26_left_eq box30327_3_gram26_right_eq box30327_3_gram27_checked box30327_3_gram28_checked

private def box30327_3_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_3_gram25_right.bind (run row30327Orientation.signs 32 0xa642a6704210a4b86497a0977496b4857694a964a054904176a074a05410a4b87496b4857694a05491b370b3a083b04364a2b052405276a074a031205410421074a9a4b8b3a8b2a893a742a6b485a385438532a4b964a964a2548254a05470b3a083b05364a2b0524052a9424350532054104210a4b8b3a8b2a8b485a38532858254325440525340541042a6b4a5438564a240525410421053a842a6a3b54052534054104052541064a240525410405253205410421042a640a6438532a464a243805410421042a640a6a085605240512150))).map Grid.toRows)
private def box30327_3_gram29_run0 : Option (Grid 12) := box30327_3_gram29_run0Rows.map Grid.ofRows
private theorem box30327_3_gram29_run0_eq : (box30327_3_gram25_right.bind (run row30327Orientation.signs 32 0xa642a6704210a4b86497a0977496b4857694a964a054904176a074a05410a4b87496b4857694a05491b370b3a083b04364a2b052405276a074a031205410421074a9a4b8b3a8b2a893a742a6b485a385438532a4b964a964a2548254a05470b3a083b05364a2b0524052a9424350532054104210a4b8b3a8b2a8b485a38532858254325440525340541042a6b4a5438564a240525410421053a842a6a3b54052534054104052541064a240525410405253205410421042a640a6438532a464a243805410421042a640a6a085605240512150)) = box30327_3_gram29_run0 := by decide +kernel

private def box30327_3_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_3_gram29_run0.bind (run row30327Orientation.signs 32 0xa642a6704210a4b86497a0977496b4857694a964a054904176a074a05410a4b87496b4857694a05491b370b3a083b04364a2b052405276a074a031205410421074a9a4b8b3a8b2a893a742a6b485a385438532a4b964a964a2548254a05470b3a083b05364a2b0524052a9424350532054104210a4b8b3a8b2a8b485a38532858254325440525340541042a6b4a5438564a2))).map Grid.toRows)
private def box30327_3_gram29_run32 : Option (Grid 12) := box30327_3_gram29_run32Rows.map Grid.ofRows
private theorem box30327_3_gram29_run32_eq : (box30327_3_gram29_run0.bind (run row30327Orientation.signs 32 0xa642a6704210a4b86497a0977496b4857694a964a054904176a074a05410a4b87496b4857694a05491b370b3a083b04364a2b052405276a074a031205410421074a9a4b8b3a8b2a893a742a6b485a385438532a4b964a964a2548254a05470b3a083b05364a2b0524052a9424350532054104210a4b8b3a8b2a8b485a38532858254325440525340541042a6b4a5438564a2)) = box30327_3_gram29_run32 := by decide +kernel

private def box30327_3_gram29_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_3_gram29_run32.bind (run row30327Orientation.signs 32 0xa642a6704210a4b86497a0977496b4857694a964a054904176a074a05410a4b87496b4857694a05491b370b3a083b04364a2b052405276a074a031205410421074a9a4b8b3a8b2a893a742a6b485a3854385))).map Grid.toRows)
private def box30327_3_gram29_run64 : Option (Grid 12) := box30327_3_gram29_run64Rows.map Grid.ofRows
private theorem box30327_3_gram29_run64_eq : (box30327_3_gram29_run32.bind (run row30327Orientation.signs 32 0xa642a6704210a4b86497a0977496b4857694a964a054904176a074a05410a4b87496b4857694a05491b370b3a083b04364a2b052405276a074a031205410421074a9a4b8b3a8b2a893a742a6b485a3854385)) = box30327_3_gram29_run64 := by decide +kernel

private def box30327_3_gram29_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_3_gram29_run64.bind (run row30327Orientation.signs 9 0xa642a6704210a4b86497a0977496b4857694))).map Grid.toRows)
private def box30327_3_gram29_run96 : Option (Grid 12) := box30327_3_gram29_run96Rows.map Grid.ofRows
private theorem box30327_3_gram29_run96_eq : (box30327_3_gram29_run64.bind (run row30327Orientation.signs 9 0xa642a6704210a4b86497a0977496b4857694)) = box30327_3_gram29_run96 := by decide +kernel

private theorem box30327_3_gram29_run : box30327_3_gram25_right.bind (run row30327Orientation.signs 105 0xa642a6704210a4b86497a0977496b4857694a964a054904176a074a05410a4b87496b4857694a05491b370b3a083b04364a2b052405276a074a031205410421074a9a4b8b3a8b2a893a742a6b485a385438532a4b964a964a2548254a05470b3a083b05364a2b0524052a9424350532054104210a4b8b3a8b2a8b485a38532858254325440525340541042a6b4a5438564a240525410421053a842a6a3b54052534054104052541064a240525410405253205410421042a640a6438532a464a243805410421042a640a6a085605240512150) = box30327_3_gram29_run96 :=
  run_from_eq row30327Orientation.signs 32 73 0xa642a6704210a4b86497a0977496b4857694a964a054904176a074a05410a4b87496b4857694a05491b370b3a083b04364a2b052405276a074a031205410421074a9a4b8b3a8b2a893a742a6b485a385438532a4b964a964a2548254a05470b3a083b05364a2b0524052a9424350532054104210a4b8b3a8b2a8b485a38532858254325440525340541042a6b4a5438564a240525410421053a842a6a3b54052534054104052541064a240525410405253205410421042a640a6438532a464a243805410421042a640a6a085605240512150 box30327_3_gram29_run0_eq (run_from_eq row30327Orientation.signs 32 41 0xa642a6704210a4b86497a0977496b4857694a964a054904176a074a05410a4b87496b4857694a05491b370b3a083b04364a2b052405276a074a031205410421074a9a4b8b3a8b2a893a742a6b485a385438532a4b964a964a2548254a05470b3a083b05364a2b0524052a9424350532054104210a4b8b3a8b2a8b485a38532858254325440525340541042a6b4a5438564a2 box30327_3_gram29_run32_eq (run_from_eq row30327Orientation.signs 32 9 0xa642a6704210a4b86497a0977496b4857694a964a054904176a074a05410a4b87496b4857694a05491b370b3a083b04364a2b052405276a074a031205410421074a9a4b8b3a8b2a893a742a6b485a3854385 box30327_3_gram29_run64_eq (box30327_3_gram29_run96_eq)))

def box30327_3_gram29 : Tree 12 := .close 105 0xa642a6704210a4b86497a0977496b4857694a964a054904176a074a05410a4b87496b4857694a05491b370b3a083b04364a2b052405276a074a031205410421074a9a4b8b3a8b2a893a742a6b485a385438532a4b964a964a2548254a05470b3a083b05364a2b0524052a9424350532054104210a4b8b3a8b2a8b485a38532858254325440525340541042a6b4a5438564a240525410421053a842a6a3b54052534054104052541064a240525410405253205410421042a640a6438532a464a243805410421042a640a6a085605240512150
private theorem box30327_3_gram29_checked : box30327_3_gram29.checkToFrom row30327Orientation.signs (fun _ => false) box30327_3_gram25_right = true :=
  Tree.checkToFrom_close_eq box30327_3_gram29_run (by decide +kernel)

def box30327_3_gram25 : Tree 12 := .split 1 0x8130 0 5 (134601616162643) box30327_3_gram26 box30327_3_gram29
private theorem box30327_3_gram25_checked : box30327_3_gram25.checkToFrom row30327Orientation.signs (fun _ => false) box30327_3_gram21_right = true :=
  Tree.checkToFrom_split_eq box30327_3_gram25_run box30327_3_gram25_left_eq box30327_3_gram25_right_eq box30327_3_gram26_checked box30327_3_gram29_checked

def box30327_3_gram21 : Tree 12 := .split 1 0x6052 0 8 (158156286363844) box30327_3_gram22 box30327_3_gram25
private theorem box30327_3_gram21_checked : box30327_3_gram21.checkToFrom row30327Orientation.signs (fun _ => false) box30327_3_gram20_left = true :=
  Tree.checkToFrom_split_eq box30327_3_gram21_run box30327_3_gram21_left_eq box30327_3_gram21_right_eq box30327_3_gram22_checked box30327_3_gram25_checked

private def box30327_3_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_3_gram20_right.bind (run row30327Orientation.signs 9 0x42a64051541040a660a2a085a05240512150))).map Grid.toRows)
private def box30327_3_gram30_run0 : Option (Grid 12) := box30327_3_gram30_run0Rows.map Grid.ofRows
private theorem box30327_3_gram30_run0_eq : (box30327_3_gram20_right.bind (run row30327Orientation.signs 9 0x42a64051541040a660a2a085a05240512150)) = box30327_3_gram30_run0 := by decide +kernel

private theorem box30327_3_gram30_run : box30327_3_gram20_right.bind (run row30327Orientation.signs 9 0x42a64051541040a660a2a085a05240512150) = box30327_3_gram30_run0 :=
  box30327_3_gram30_run0_eq

private def box30327_3_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_3_gram30_run0 0 0 0 8 (158156286363844) false).map Grid.toRows)
private def box30327_3_gram30_left : Option (Grid 12) := box30327_3_gram30_leftRows.map Grid.ofRows
private theorem box30327_3_gram30_left_eq : splitChild? row30327Orientation.signs box30327_3_gram30_run0 0 0 0 8 (158156286363844) false = box30327_3_gram30_left := by decide +kernel

private def box30327_3_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_3_gram30_run0 0 0 0 8 (158156286363844) true).map Grid.toRows)
private def box30327_3_gram30_right : Option (Grid 12) := box30327_3_gram30_rightRows.map Grid.ofRows
private theorem box30327_3_gram30_right_eq : splitChild? row30327Orientation.signs box30327_3_gram30_run0 0 0 0 8 (158156286363844) true = box30327_3_gram30_right := by decide +kernel

private def box30327_3_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_3_gram30_left.bind (run row30327Orientation.signs 15 0x40a240515410421042a664a240a240515410421040a2405154104210a085))).map Grid.toRows)
private def box30327_3_gram31_run0 : Option (Grid 12) := box30327_3_gram31_run0Rows.map Grid.ofRows
private theorem box30327_3_gram31_run0_eq : (box30327_3_gram30_left.bind (run row30327Orientation.signs 15 0x40a240515410421042a664a240a240515410421040a2405154104210a085)) = box30327_3_gram31_run0 := by decide +kernel

private theorem box30327_3_gram31_run : box30327_3_gram30_left.bind (run row30327Orientation.signs 15 0x40a240515410421042a664a240a240515410421040a2405154104210a085) = box30327_3_gram31_run0 :=
  box30327_3_gram31_run0_eq

private def box30327_3_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_3_gram31_run0 0 0 0 5 (181710956565044) false).map Grid.toRows)
private def box30327_3_gram31_left : Option (Grid 12) := box30327_3_gram31_leftRows.map Grid.ofRows
private theorem box30327_3_gram31_left_eq : splitChild? row30327Orientation.signs box30327_3_gram31_run0 0 0 0 5 (181710956565044) false = box30327_3_gram31_left := by decide +kernel

private def box30327_3_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_3_gram31_run0 0 0 0 5 (181710956565044) true).map Grid.toRows)
private def box30327_3_gram31_right : Option (Grid 12) := box30327_3_gram31_rightRows.map Grid.ofRows
private theorem box30327_3_gram31_right_eq : splitChild? row30327Orientation.signs box30327_3_gram31_run0 0 0 0 5 (181710956565044) true = box30327_3_gram31_right := by decide +kernel

private def box30327_3_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_3_gram31_left.bind (run row30327Orientation.signs 13 0x50415420405240515410421042a664a240524051425021505410))).map Grid.toRows)
private def box30327_3_gram32_run0 : Option (Grid 12) := box30327_3_gram32_run0Rows.map Grid.ofRows
private theorem box30327_3_gram32_run0_eq : (box30327_3_gram31_left.bind (run row30327Orientation.signs 13 0x50415420405240515410421042a664a240524051425021505410)) = box30327_3_gram32_run0 := by decide +kernel

private theorem box30327_3_gram32_run : box30327_3_gram31_left.bind (run row30327Orientation.signs 13 0x50415420405240515410421042a664a240524051425021505410) = box30327_3_gram32_run0 :=
  box30327_3_gram32_run0_eq

def box30327_3_gram32 : Tree 12 := .close 13 0x50415420405240515410421042a664a240524051425021505410
private theorem box30327_3_gram32_checked : box30327_3_gram32.checkToFrom row30327Orientation.signs (fun _ => false) box30327_3_gram31_left = true :=
  Tree.checkToFrom_close_eq box30327_3_gram32_run (by decide +kernel)

private def box30327_3_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_3_gram31_right.bind (run row30327Orientation.signs 10 0x50415420421042a664a240524251405121505410))).map Grid.toRows)
private def box30327_3_gram33_run0 : Option (Grid 12) := box30327_3_gram33_run0Rows.map Grid.ofRows
private theorem box30327_3_gram33_run0_eq : (box30327_3_gram31_right.bind (run row30327Orientation.signs 10 0x50415420421042a664a240524251405121505410)) = box30327_3_gram33_run0 := by decide +kernel

private theorem box30327_3_gram33_run : box30327_3_gram31_right.bind (run row30327Orientation.signs 10 0x50415420421042a664a240524251405121505410) = box30327_3_gram33_run0 :=
  box30327_3_gram33_run0_eq

def box30327_3_gram33 : Tree 12 := .close 10 0x50415420421042a664a240524251405121505410
private theorem box30327_3_gram33_checked : box30327_3_gram33.checkToFrom row30327Orientation.signs (fun _ => false) box30327_3_gram31_right = true :=
  Tree.checkToFrom_close_eq box30327_3_gram33_run (by decide +kernel)

def box30327_3_gram31 : Tree 12 := .split 15 0x40a240515410421042a664a240a240515410421040a2405154104210a085 0 5 (181710956565044) box30327_3_gram32 box30327_3_gram33
private theorem box30327_3_gram31_checked : box30327_3_gram31.checkToFrom row30327Orientation.signs (fun _ => false) box30327_3_gram30_left = true :=
  Tree.checkToFrom_split_eq box30327_3_gram31_run box30327_3_gram31_left_eq box30327_3_gram31_right_eq box30327_3_gram32_checked box30327_3_gram33_checked

private def box30327_3_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_3_gram30_right.bind (run row30327Orientation.signs 32 0x5041542042a664a240524051504142a0541042a664a240524051504142a05410405240515041541040524051504142a0541042a6a08464a24052405142a054104052405142a0541042a640a6a08464a260a2405142a0541042104085a084))).map Grid.toRows)
private def box30327_3_gram34_run0 : Option (Grid 12) := box30327_3_gram34_run0Rows.map Grid.ofRows
private theorem box30327_3_gram34_run0_eq : (box30327_3_gram30_right.bind (run row30327Orientation.signs 32 0x5041542042a664a240524051504142a0541042a664a240524051504142a05410405240515041541040524051504142a0541042a6a08464a24052405142a054104052405142a0541042a640a6a08464a260a2405142a0541042104085a084)) = box30327_3_gram34_run0 := by decide +kernel

private def box30327_3_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_3_gram34_run0.bind (run row30327Orientation.signs 15 0x5041542042a664a240524051504142a0541042a664a240524051504142a0))).map Grid.toRows)
private def box30327_3_gram34_run32 : Option (Grid 12) := box30327_3_gram34_run32Rows.map Grid.ofRows
private theorem box30327_3_gram34_run32_eq : (box30327_3_gram34_run0.bind (run row30327Orientation.signs 15 0x5041542042a664a240524051504142a0541042a664a240524051504142a0)) = box30327_3_gram34_run32 := by decide +kernel

private theorem box30327_3_gram34_run : box30327_3_gram30_right.bind (run row30327Orientation.signs 47 0x5041542042a664a240524051504142a0541042a664a240524051504142a05410405240515041541040524051504142a0541042a6a08464a24052405142a054104052405142a0541042a640a6a08464a260a2405142a0541042104085a084) = box30327_3_gram34_run32 :=
  run_from_eq row30327Orientation.signs 32 15 0x5041542042a664a240524051504142a0541042a664a240524051504142a05410405240515041541040524051504142a0541042a6a08464a24052405142a054104052405142a0541042a640a6a08464a260a2405142a0541042104085a084 box30327_3_gram34_run0_eq (box30327_3_gram34_run32_eq)

def box30327_3_gram34 : Tree 12 := .close 47 0x5041542042a664a240524051504142a0541042a664a240524051504142a05410405240515041541040524051504142a0541042a6a08464a24052405142a054104052405142a0541042a640a6a08464a260a2405142a0541042104085a084
private theorem box30327_3_gram34_checked : box30327_3_gram34.checkToFrom row30327Orientation.signs (fun _ => false) box30327_3_gram30_right = true :=
  Tree.checkToFrom_close_eq box30327_3_gram34_run (by decide +kernel)

def box30327_3_gram30 : Tree 12 := .split 9 0x42a64051541040a660a2a085a05240512150 0 8 (158156286363844) box30327_3_gram31 box30327_3_gram34
private theorem box30327_3_gram30_checked : box30327_3_gram30.checkToFrom row30327Orientation.signs (fun _ => false) box30327_3_gram20_right = true :=
  Tree.checkToFrom_split_eq box30327_3_gram30_run box30327_3_gram30_left_eq box30327_3_gram30_right_eq box30327_3_gram31_checked box30327_3_gram34_checked

def box30327_3_gram20 : Tree 12 := .split 0 0x0 0 5 (158156286363844) box30327_3_gram21 box30327_3_gram30
private theorem box30327_3_gram20_checked : box30327_3_gram20.checkToFrom row30327Orientation.signs (fun _ => false) box30327_3_gram12_right = true :=
  Tree.checkToFrom_split_eq box30327_3_gram20_run box30327_3_gram20_left_eq box30327_3_gram20_right_eq box30327_3_gram21_checked box30327_3_gram30_checked

def box30327_3_gram12 : Tree 12 := .split 1 0x4051 0 8 (111046945961443) box30327_3_gram13 box30327_3_gram20
private theorem box30327_3_gram12_checked : box30327_3_gram12.checkToFrom row30327Orientation.signs (fun _ => false) box30327_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box30327_3_gram12_run box30327_3_gram12_left_eq box30327_3_gram12_right_eq box30327_3_gram13_checked box30327_3_gram20_checked

def box30327_3_gram0 : Tree 12 := .split 6 0x218553b881b582a542a565a2 0 5 (111046945961443) box30327_3_gram1 box30327_3_gram12
private theorem box30327_3_gram0_checked : box30327_3_gram0.checkToFrom row30327Orientation.signs (fun _ => false) box30327_3_start = true :=
  Tree.checkToFrom_split_eq box30327_3_gram0_run box30327_3_gram0_left_eq box30327_3_gram0_right_eq box30327_3_gram1_checked box30327_3_gram12_checked

def box30327_3 : CoherenceTree 12 := .box box30327_3_gram0

theorem box30327_3_checked : box30327_3.withAngles row30327Pattern row30327Orientation.signs row30327Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30327Pattern) (s := row30327Orientation.signs) (cuts := row30327Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box30327_3_gram0)
    box30327_3_start_eq box30327_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
