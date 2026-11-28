module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30327Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30327Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30327 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30327_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30327Pattern row30327Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box30327_7_start : Option (Grid 12) := box30327_7_startRows.map Grid.ofRows
private theorem box30327_7_start_eq : (some (angleStart row30327Pattern row30327Cuts (206373934487043, 206743370393976))) = box30327_7_start := by decide +kernel

private def box30327_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_7_start.bind (run row30327Orientation.signs 8 0x218554a153b881b582a542a5a18565a2))).map Grid.toRows)
private def box30327_7_gram0_run0 : Option (Grid 12) := box30327_7_gram0_run0Rows.map Grid.ofRows
private theorem box30327_7_gram0_run0_eq : (box30327_7_start.bind (run row30327Orientation.signs 8 0x218554a153b881b582a542a5a18565a2)) = box30327_7_gram0_run0 := by decide +kernel

private theorem box30327_7_gram0_run : box30327_7_start.bind (run row30327Orientation.signs 8 0x218554a153b881b582a542a5a18565a2) = box30327_7_gram0_run0 :=
  box30327_7_gram0_run0_eq

private def box30327_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_7_gram0_run0 0 0 0 5 (113944985933378) false).map Grid.toRows)
private def box30327_7_gram0_left : Option (Grid 12) := box30327_7_gram0_leftRows.map Grid.ofRows
private theorem box30327_7_gram0_left_eq : splitChild? row30327Orientation.signs box30327_7_gram0_run0 0 0 0 5 (113944985933378) false = box30327_7_gram0_left := by decide +kernel

private def box30327_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_7_gram0_run0 0 0 0 5 (113944985933378) true).map Grid.toRows)
private def box30327_7_gram0_right : Option (Grid 12) := box30327_7_gram0_rightRows.map Grid.ofRows
private theorem box30327_7_gram0_right_eq : splitChild? row30327Orientation.signs box30327_7_gram0_run0 0 0 0 5 (113944985933378) true = box30327_7_gram0_right := by decide +kernel

private def box30327_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_7_gram0_left.bind (run row30327Orientation.signs 2 0x31202150))).map Grid.toRows)
private def box30327_7_gram1_run0 : Option (Grid 12) := box30327_7_gram1_run0Rows.map Grid.ofRows
private theorem box30327_7_gram1_run0_eq : (box30327_7_gram0_left.bind (run row30327Orientation.signs 2 0x31202150)) = box30327_7_gram1_run0 := by decide +kernel

private theorem box30327_7_gram1_run : box30327_7_gram0_left.bind (run row30327Orientation.signs 2 0x31202150) = box30327_7_gram1_run0 :=
  box30327_7_gram1_run0_eq

private def box30327_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_7_gram1_run0 0 0 0 8 (113944985933378) false).map Grid.toRows)
private def box30327_7_gram1_left : Option (Grid 12) := box30327_7_gram1_leftRows.map Grid.ofRows
private theorem box30327_7_gram1_left_eq : splitChild? row30327Orientation.signs box30327_7_gram1_run0 0 0 0 8 (113944985933378) false = box30327_7_gram1_left := by decide +kernel

private def box30327_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_7_gram1_run0 0 0 0 8 (113944985933378) true).map Grid.toRows)
private def box30327_7_gram1_right : Option (Grid 12) := box30327_7_gram1_rightRows.map Grid.ofRows
private theorem box30327_7_gram1_right_eq : splitChild? row30327Orientation.signs box30327_7_gram1_run0 0 0 0 8 (113944985933378) true = box30327_7_gram1_right := by decide +kernel

private def box30327_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_7_gram1_left.bind (run row30327Orientation.signs 12 0x81308120312032a8a3b58053823053203210318081208210))).map Grid.toRows)
private def box30327_7_gram2_run0 : Option (Grid 12) := box30327_7_gram2_run0Rows.map Grid.ofRows
private theorem box30327_7_gram2_run0_eq : (box30327_7_gram1_left.bind (run row30327Orientation.signs 12 0x81308120312032a8a3b58053823053203210318081208210)) = box30327_7_gram2_run0 := by decide +kernel

private theorem box30327_7_gram2_run : box30327_7_gram1_left.bind (run row30327Orientation.signs 12 0x81308120312032a8a3b58053823053203210318081208210) = box30327_7_gram2_run0 :=
  box30327_7_gram2_run0_eq

def box30327_7_gram2 : Tree 12 := .close 12 0x81308120312032a8a3b58053823053203210318081208210
private theorem box30327_7_gram2_checked : box30327_7_gram2.checkToFrom row30327Orientation.signs (fun _ => false) box30327_7_gram1_left = true :=
  Tree.checkToFrom_close_eq box30327_7_gram2_run (by decide +kernel)

private theorem box30327_7_gram3_run : box30327_7_gram1_right.bind (run row30327Orientation.signs 0 0x0) = box30327_7_gram1_right :=
  run_from_zero row30327Orientation.signs 0 box30327_7_gram1_right

private def box30327_7_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_7_gram1_right 0 0 0 5 (67545793703079) false).map Grid.toRows)
private def box30327_7_gram3_left : Option (Grid 12) := box30327_7_gram3_leftRows.map Grid.ofRows
private theorem box30327_7_gram3_left_eq : splitChild? row30327Orientation.signs box30327_7_gram1_right 0 0 0 5 (67545793703079) false = box30327_7_gram3_left := by decide +kernel

private def box30327_7_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_7_gram1_right 0 0 0 5 (67545793703079) true).map Grid.toRows)
private def box30327_7_gram3_right : Option (Grid 12) := box30327_7_gram3_rightRows.map Grid.ofRows
private theorem box30327_7_gram3_right_eq : splitChild? row30327Orientation.signs box30327_7_gram1_right 0 0 0 5 (67545793703079) true = box30327_7_gram3_right := by decide +kernel

private def box30327_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_7_gram3_left.bind (run row30327Orientation.signs 5 0x85308053502121505310))).map Grid.toRows)
private def box30327_7_gram4_run0 : Option (Grid 12) := box30327_7_gram4_run0Rows.map Grid.ofRows
private theorem box30327_7_gram4_run0_eq : (box30327_7_gram3_left.bind (run row30327Orientation.signs 5 0x85308053502121505310)) = box30327_7_gram4_run0 := by decide +kernel

private theorem box30327_7_gram4_run : box30327_7_gram3_left.bind (run row30327Orientation.signs 5 0x85308053502121505310) = box30327_7_gram4_run0 :=
  box30327_7_gram4_run0_eq

def box30327_7_gram4 : Tree 12 := .close 5 0x85308053502121505310
private theorem box30327_7_gram4_checked : box30327_7_gram4.checkToFrom row30327Orientation.signs (fun _ => false) box30327_7_gram3_left = true :=
  Tree.checkToFrom_close_eq box30327_7_gram4_run (by decide +kernel)

private def box30327_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_7_gram3_right.bind (run row30327Orientation.signs 3 0x312032102150))).map Grid.toRows)
private def box30327_7_gram5_run0 : Option (Grid 12) := box30327_7_gram5_run0Rows.map Grid.ofRows
private theorem box30327_7_gram5_run0_eq : (box30327_7_gram3_right.bind (run row30327Orientation.signs 3 0x312032102150)) = box30327_7_gram5_run0 := by decide +kernel

private theorem box30327_7_gram5_run : box30327_7_gram3_right.bind (run row30327Orientation.signs 3 0x312032102150) = box30327_7_gram5_run0 :=
  box30327_7_gram5_run0_eq

private def box30327_7_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_7_gram5_run0 0 0 0 8 (160344178163677) false).map Grid.toRows)
private def box30327_7_gram5_left : Option (Grid 12) := box30327_7_gram5_leftRows.map Grid.ofRows
private theorem box30327_7_gram5_left_eq : splitChild? row30327Orientation.signs box30327_7_gram5_run0 0 0 0 8 (160344178163677) false = box30327_7_gram5_left := by decide +kernel

private def box30327_7_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_7_gram5_run0 0 0 0 8 (160344178163677) true).map Grid.toRows)
private def box30327_7_gram5_right : Option (Grid 12) := box30327_7_gram5_rightRows.map Grid.ofRows
private theorem box30327_7_gram5_right_eq : splitChild? row30327Orientation.signs box30327_7_gram5_run0 0 0 0 8 (160344178163677) true = box30327_7_gram5_right := by decide +kernel

private def box30327_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_7_gram5_left.bind (run row30327Orientation.signs 9 0x5380532032b5508380535310b2a831808210))).map Grid.toRows)
private def box30327_7_gram6_run0 : Option (Grid 12) := box30327_7_gram6_run0Rows.map Grid.ofRows
private theorem box30327_7_gram6_run0_eq : (box30327_7_gram5_left.bind (run row30327Orientation.signs 9 0x5380532032b5508380535310b2a831808210)) = box30327_7_gram6_run0 := by decide +kernel

private theorem box30327_7_gram6_run : box30327_7_gram5_left.bind (run row30327Orientation.signs 9 0x5380532032b5508380535310b2a831808210) = box30327_7_gram6_run0 :=
  box30327_7_gram6_run0_eq

def box30327_7_gram6 : Tree 12 := .close 9 0x5380532032b5508380535310b2a831808210
private theorem box30327_7_gram6_checked : box30327_7_gram6.checkToFrom row30327Orientation.signs (fun _ => false) box30327_7_gram5_left = true :=
  Tree.checkToFrom_close_eq box30327_7_gram6_run (by decide +kernel)

private def box30327_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_7_gram5_right.bind (run row30327Orientation.signs 1 0x8130))).map Grid.toRows)
private def box30327_7_gram7_run0 : Option (Grid 12) := box30327_7_gram7_run0Rows.map Grid.ofRows
private theorem box30327_7_gram7_run0_eq : (box30327_7_gram5_right.bind (run row30327Orientation.signs 1 0x8130)) = box30327_7_gram7_run0 := by decide +kernel

private theorem box30327_7_gram7_run : box30327_7_gram5_right.bind (run row30327Orientation.signs 1 0x8130) = box30327_7_gram7_run0 :=
  box30327_7_gram7_run0_eq

private def box30327_7_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_7_gram7_run0 0 0 0 5 (90745389818228) false).map Grid.toRows)
private def box30327_7_gram7_left : Option (Grid 12) := box30327_7_gram7_leftRows.map Grid.ofRows
private theorem box30327_7_gram7_left_eq : splitChild? row30327Orientation.signs box30327_7_gram7_run0 0 0 0 5 (90745389818228) false = box30327_7_gram7_left := by decide +kernel

private def box30327_7_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_7_gram7_run0 0 0 0 5 (90745389818228) true).map Grid.toRows)
private def box30327_7_gram7_right : Option (Grid 12) := box30327_7_gram7_rightRows.map Grid.ofRows
private theorem box30327_7_gram7_right_eq : splitChild? row30327Orientation.signs box30327_7_gram7_run0 0 0 0 5 (90745389818228) true = box30327_7_gram7_right := by decide +kernel

private def box30327_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_7_gram7_left.bind (run row30327Orientation.signs 13 0x3052503232515380318081508130531080535320312032102150))).map Grid.toRows)
private def box30327_7_gram8_run0 : Option (Grid 12) := box30327_7_gram8_run0Rows.map Grid.ofRows
private theorem box30327_7_gram8_run0_eq : (box30327_7_gram7_left.bind (run row30327Orientation.signs 13 0x3052503232515380318081508130531080535320312032102150)) = box30327_7_gram8_run0 := by decide +kernel

private theorem box30327_7_gram8_run : box30327_7_gram7_left.bind (run row30327Orientation.signs 13 0x3052503232515380318081508130531080535320312032102150) = box30327_7_gram8_run0 :=
  box30327_7_gram8_run0_eq

def box30327_7_gram8 : Tree 12 := .close 13 0x3052503232515380318081508130531080535320312032102150
private theorem box30327_7_gram8_checked : box30327_7_gram8.checkToFrom row30327Orientation.signs (fun _ => false) box30327_7_gram7_left = true :=
  Tree.checkToFrom_close_eq box30327_7_gram8_run (by decide +kernel)

private def box30327_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_7_gram7_right.bind (run row30327Orientation.signs 3 0x532032102150))).map Grid.toRows)
private def box30327_7_gram9_run0 : Option (Grid 12) := box30327_7_gram9_run0Rows.map Grid.ofRows
private theorem box30327_7_gram9_run0_eq : (box30327_7_gram7_right.bind (run row30327Orientation.signs 3 0x532032102150)) = box30327_7_gram9_run0 := by decide +kernel

private theorem box30327_7_gram9_run : box30327_7_gram7_right.bind (run row30327Orientation.signs 3 0x532032102150) = box30327_7_gram9_run0 :=
  box30327_7_gram9_run0_eq

private def box30327_7_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_7_gram9_run0 0 0 0 8 (183543774278826) false).map Grid.toRows)
private def box30327_7_gram9_left : Option (Grid 12) := box30327_7_gram9_leftRows.map Grid.ofRows
private theorem box30327_7_gram9_left_eq : splitChild? row30327Orientation.signs box30327_7_gram9_run0 0 0 0 8 (183543774278826) false = box30327_7_gram9_left := by decide +kernel

private def box30327_7_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_7_gram9_run0 0 0 0 8 (183543774278826) true).map Grid.toRows)
private def box30327_7_gram9_right : Option (Grid 12) := box30327_7_gram9_rightRows.map Grid.ofRows
private theorem box30327_7_gram9_right_eq : splitChild? row30327Orientation.signs box30327_7_gram9_run0 0 0 0 8 (183543774278826) true = box30327_7_gram9_right := by decide +kernel

private def box30327_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_7_gram9_left.bind (run row30327Orientation.signs 4 0x3251538031808150))).map Grid.toRows)
private def box30327_7_gram10_run0 : Option (Grid 12) := box30327_7_gram10_run0Rows.map Grid.ofRows
private theorem box30327_7_gram10_run0_eq : (box30327_7_gram9_left.bind (run row30327Orientation.signs 4 0x3251538031808150)) = box30327_7_gram10_run0 := by decide +kernel

private theorem box30327_7_gram10_run : box30327_7_gram9_left.bind (run row30327Orientation.signs 4 0x3251538031808150) = box30327_7_gram10_run0 :=
  box30327_7_gram10_run0_eq

def box30327_7_gram10 : Tree 12 := .close 4 0x3251538031808150
private theorem box30327_7_gram10_checked : box30327_7_gram10.checkToFrom row30327Orientation.signs (fun _ => false) box30327_7_gram9_left = true :=
  Tree.checkToFrom_close_eq box30327_7_gram10_run (by decide +kernel)

private def box30327_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_7_gram9_right.bind (run row30327Orientation.signs 6 0x835053203251318081508130))).map Grid.toRows)
private def box30327_7_gram11_run0 : Option (Grid 12) := box30327_7_gram11_run0Rows.map Grid.ofRows
private theorem box30327_7_gram11_run0_eq : (box30327_7_gram9_right.bind (run row30327Orientation.signs 6 0x835053203251318081508130)) = box30327_7_gram11_run0 := by decide +kernel

private theorem box30327_7_gram11_run : box30327_7_gram9_right.bind (run row30327Orientation.signs 6 0x835053203251318081508130) = box30327_7_gram11_run0 :=
  box30327_7_gram11_run0_eq

def box30327_7_gram11 : Tree 12 := .close 6 0x835053203251318081508130
private theorem box30327_7_gram11_checked : box30327_7_gram11.checkToFrom row30327Orientation.signs (fun _ => false) box30327_7_gram9_right = true :=
  Tree.checkToFrom_close_eq box30327_7_gram11_run (by decide +kernel)

def box30327_7_gram9 : Tree 12 := .split 3 0x532032102150 0 8 (183543774278826) box30327_7_gram10 box30327_7_gram11
private theorem box30327_7_gram9_checked : box30327_7_gram9.checkToFrom row30327Orientation.signs (fun _ => false) box30327_7_gram7_right = true :=
  Tree.checkToFrom_split_eq box30327_7_gram9_run box30327_7_gram9_left_eq box30327_7_gram9_right_eq box30327_7_gram10_checked box30327_7_gram11_checked

def box30327_7_gram7 : Tree 12 := .split 1 0x8130 0 5 (90745389818228) box30327_7_gram8 box30327_7_gram9
private theorem box30327_7_gram7_checked : box30327_7_gram7.checkToFrom row30327Orientation.signs (fun _ => false) box30327_7_gram5_right = true :=
  Tree.checkToFrom_split_eq box30327_7_gram7_run box30327_7_gram7_left_eq box30327_7_gram7_right_eq box30327_7_gram8_checked box30327_7_gram9_checked

def box30327_7_gram5 : Tree 12 := .split 3 0x312032102150 0 8 (160344178163677) box30327_7_gram6 box30327_7_gram7
private theorem box30327_7_gram5_checked : box30327_7_gram5.checkToFrom row30327Orientation.signs (fun _ => false) box30327_7_gram3_right = true :=
  Tree.checkToFrom_split_eq box30327_7_gram5_run box30327_7_gram5_left_eq box30327_7_gram5_right_eq box30327_7_gram6_checked box30327_7_gram7_checked

def box30327_7_gram3 : Tree 12 := .split 0 0x0 0 5 (67545793703079) box30327_7_gram4 box30327_7_gram5
private theorem box30327_7_gram3_checked : box30327_7_gram3.checkToFrom row30327Orientation.signs (fun _ => false) box30327_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box30327_7_gram3_run box30327_7_gram3_left_eq box30327_7_gram3_right_eq box30327_7_gram4_checked box30327_7_gram5_checked

def box30327_7_gram1 : Tree 12 := .split 2 0x31202150 0 8 (113944985933378) box30327_7_gram2 box30327_7_gram3
private theorem box30327_7_gram1_checked : box30327_7_gram1.checkToFrom row30327Orientation.signs (fun _ => false) box30327_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box30327_7_gram1_run box30327_7_gram1_left_eq box30327_7_gram1_right_eq box30327_7_gram2_checked box30327_7_gram3_checked

private def box30327_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_7_gram0_right.bind (run row30327Orientation.signs 1 0x4051))).map Grid.toRows)
private def box30327_7_gram12_run0 : Option (Grid 12) := box30327_7_gram12_run0Rows.map Grid.ofRows
private theorem box30327_7_gram12_run0_eq : (box30327_7_gram0_right.bind (run row30327Orientation.signs 1 0x4051)) = box30327_7_gram12_run0 := by decide +kernel

private theorem box30327_7_gram12_run : box30327_7_gram0_right.bind (run row30327Orientation.signs 1 0x4051) = box30327_7_gram12_run0 :=
  box30327_7_gram12_run0_eq

private def box30327_7_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_7_gram12_run0 0 0 0 8 (113944985933378) false).map Grid.toRows)
private def box30327_7_gram12_left : Option (Grid 12) := box30327_7_gram12_leftRows.map Grid.ofRows
private theorem box30327_7_gram12_left_eq : splitChild? row30327Orientation.signs box30327_7_gram12_run0 0 0 0 8 (113944985933378) false = box30327_7_gram12_left := by decide +kernel

private def box30327_7_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_7_gram12_run0 0 0 0 8 (113944985933378) true).map Grid.toRows)
private def box30327_7_gram12_right : Option (Grid 12) := box30327_7_gram12_rightRows.map Grid.ofRows
private theorem box30327_7_gram12_right_eq : splitChild? row30327Orientation.signs box30327_7_gram12_run0 0 0 0 8 (113944985933378) true = box30327_7_gram12_right := by decide +kernel

private theorem box30327_7_gram13_run : box30327_7_gram12_left.bind (run row30327Orientation.signs 0 0x0) = box30327_7_gram12_left :=
  run_from_zero row30327Orientation.signs 0 box30327_7_gram12_left

private def box30327_7_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_7_gram12_left 0 0 0 5 (160344178163677) false).map Grid.toRows)
private def box30327_7_gram13_left : Option (Grid 12) := box30327_7_gram13_leftRows.map Grid.ofRows
private theorem box30327_7_gram13_left_eq : splitChild? row30327Orientation.signs box30327_7_gram12_left 0 0 0 5 (160344178163677) false = box30327_7_gram13_left := by decide +kernel

private def box30327_7_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_7_gram12_left 0 0 0 5 (160344178163677) true).map Grid.toRows)
private def box30327_7_gram13_right : Option (Grid 12) := box30327_7_gram13_rightRows.map Grid.ofRows
private theorem box30327_7_gram13_right_eq : splitChild? row30327Orientation.signs box30327_7_gram12_left 0 0 0 5 (160344178163677) true = box30327_7_gram13_right := by decide +kernel

private def box30327_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_7_gram13_left.bind (run row30327Orientation.signs 3 0x508282102150))).map Grid.toRows)
private def box30327_7_gram14_run0 : Option (Grid 12) := box30327_7_gram14_run0Rows.map Grid.ofRows
private theorem box30327_7_gram14_run0_eq : (box30327_7_gram13_left.bind (run row30327Orientation.signs 3 0x508282102150)) = box30327_7_gram14_run0 := by decide +kernel

private theorem box30327_7_gram14_run : box30327_7_gram13_left.bind (run row30327Orientation.signs 3 0x508282102150) = box30327_7_gram14_run0 :=
  box30327_7_gram14_run0_eq

def box30327_7_gram14 : Tree 12 := .close 3 0x508282102150
private theorem box30327_7_gram14_checked : box30327_7_gram14.checkToFrom row30327Orientation.signs (fun _ => false) box30327_7_gram13_left = true :=
  Tree.checkToFrom_close_eq box30327_7_gram14_run (by decide +kernel)

private def box30327_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_7_gram13_right.bind (run row30327Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30327_7_gram15_run0 : Option (Grid 12) := box30327_7_gram15_run0Rows.map Grid.ofRows
private theorem box30327_7_gram15_run0_eq : (box30327_7_gram13_right.bind (run row30327Orientation.signs 1 0x2150)) = box30327_7_gram15_run0 := by decide +kernel

private theorem box30327_7_gram15_run : box30327_7_gram13_right.bind (run row30327Orientation.signs 1 0x2150) = box30327_7_gram15_run0 :=
  box30327_7_gram15_run0_eq

private def box30327_7_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_7_gram15_run0 0 0 0 8 (67545793703079) false).map Grid.toRows)
private def box30327_7_gram15_left : Option (Grid 12) := box30327_7_gram15_leftRows.map Grid.ofRows
private theorem box30327_7_gram15_left_eq : splitChild? row30327Orientation.signs box30327_7_gram15_run0 0 0 0 8 (67545793703079) false = box30327_7_gram15_left := by decide +kernel

private def box30327_7_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_7_gram15_run0 0 0 0 8 (67545793703079) true).map Grid.toRows)
private def box30327_7_gram15_right : Option (Grid 12) := box30327_7_gram15_rightRows.map Grid.ofRows
private theorem box30327_7_gram15_right_eq : splitChild? row30327Orientation.signs box30327_7_gram15_run0 0 0 0 8 (67545793703079) true = box30327_7_gram15_right := by decide +kernel

private def box30327_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_7_gram15_left.bind (run row30327Orientation.signs 2 0x85208210))).map Grid.toRows)
private def box30327_7_gram16_run0 : Option (Grid 12) := box30327_7_gram16_run0Rows.map Grid.ofRows
private theorem box30327_7_gram16_run0_eq : (box30327_7_gram15_left.bind (run row30327Orientation.signs 2 0x85208210)) = box30327_7_gram16_run0 := by decide +kernel

private theorem box30327_7_gram16_run : box30327_7_gram15_left.bind (run row30327Orientation.signs 2 0x85208210) = box30327_7_gram16_run0 :=
  box30327_7_gram16_run0_eq

def box30327_7_gram16 : Tree 12 := .close 2 0x85208210
private theorem box30327_7_gram16_checked : box30327_7_gram16.checkToFrom row30327Orientation.signs (fun _ => false) box30327_7_gram15_left = true :=
  Tree.checkToFrom_close_eq box30327_7_gram16_run (by decide +kernel)

private def box30327_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_7_gram15_right.bind (run row30327Orientation.signs 1 0x8210))).map Grid.toRows)
private def box30327_7_gram17_run0 : Option (Grid 12) := box30327_7_gram17_run0Rows.map Grid.ofRows
private theorem box30327_7_gram17_run0_eq : (box30327_7_gram15_right.bind (run row30327Orientation.signs 1 0x8210)) = box30327_7_gram17_run0 := by decide +kernel

private theorem box30327_7_gram17_run : box30327_7_gram15_right.bind (run row30327Orientation.signs 1 0x8210) = box30327_7_gram17_run0 :=
  box30327_7_gram17_run0_eq

private def box30327_7_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_7_gram17_run0 0 0 0 5 (183543774278826) false).map Grid.toRows)
private def box30327_7_gram17_left : Option (Grid 12) := box30327_7_gram17_leftRows.map Grid.ofRows
private theorem box30327_7_gram17_left_eq : splitChild? row30327Orientation.signs box30327_7_gram17_run0 0 0 0 5 (183543774278826) false = box30327_7_gram17_left := by decide +kernel

private def box30327_7_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_7_gram17_run0 0 0 0 5 (183543774278826) true).map Grid.toRows)
private def box30327_7_gram17_right : Option (Grid 12) := box30327_7_gram17_rightRows.map Grid.ofRows
private theorem box30327_7_gram17_right_eq : splitChild? row30327Orientation.signs box30327_7_gram17_run0 0 0 0 5 (183543774278826) true = box30327_7_gram17_right := by decide +kernel

private def box30327_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_7_gram17_left.bind (run row30327Orientation.signs 2 0x80528250))).map Grid.toRows)
private def box30327_7_gram18_run0 : Option (Grid 12) := box30327_7_gram18_run0Rows.map Grid.ofRows
private theorem box30327_7_gram18_run0_eq : (box30327_7_gram17_left.bind (run row30327Orientation.signs 2 0x80528250)) = box30327_7_gram18_run0 := by decide +kernel

private theorem box30327_7_gram18_run : box30327_7_gram17_left.bind (run row30327Orientation.signs 2 0x80528250) = box30327_7_gram18_run0 :=
  box30327_7_gram18_run0_eq

def box30327_7_gram18 : Tree 12 := .close 2 0x80528250
private theorem box30327_7_gram18_checked : box30327_7_gram18.checkToFrom row30327Orientation.signs (fun _ => false) box30327_7_gram17_left = true :=
  Tree.checkToFrom_close_eq box30327_7_gram18_run (by decide +kernel)

private def box30327_7_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_7_gram17_right.bind (run row30327Orientation.signs 15 0x52808250821080528142821081422180821042a621858152425181502150))).map Grid.toRows)
private def box30327_7_gram19_run0 : Option (Grid 12) := box30327_7_gram19_run0Rows.map Grid.ofRows
private theorem box30327_7_gram19_run0_eq : (box30327_7_gram17_right.bind (run row30327Orientation.signs 15 0x52808250821080528142821081422180821042a621858152425181502150)) = box30327_7_gram19_run0 := by decide +kernel

private theorem box30327_7_gram19_run : box30327_7_gram17_right.bind (run row30327Orientation.signs 15 0x52808250821080528142821081422180821042a621858152425181502150) = box30327_7_gram19_run0 :=
  box30327_7_gram19_run0_eq

def box30327_7_gram19 : Tree 12 := .close 15 0x52808250821080528142821081422180821042a621858152425181502150
private theorem box30327_7_gram19_checked : box30327_7_gram19.checkToFrom row30327Orientation.signs (fun _ => false) box30327_7_gram17_right = true :=
  Tree.checkToFrom_close_eq box30327_7_gram19_run (by decide +kernel)

def box30327_7_gram17 : Tree 12 := .split 1 0x8210 0 5 (183543774278826) box30327_7_gram18 box30327_7_gram19
private theorem box30327_7_gram17_checked : box30327_7_gram17.checkToFrom row30327Orientation.signs (fun _ => false) box30327_7_gram15_right = true :=
  Tree.checkToFrom_split_eq box30327_7_gram17_run box30327_7_gram17_left_eq box30327_7_gram17_right_eq box30327_7_gram18_checked box30327_7_gram19_checked

def box30327_7_gram15 : Tree 12 := .split 1 0x2150 0 8 (67545793703079) box30327_7_gram16 box30327_7_gram17
private theorem box30327_7_gram15_checked : box30327_7_gram15.checkToFrom row30327Orientation.signs (fun _ => false) box30327_7_gram13_right = true :=
  Tree.checkToFrom_split_eq box30327_7_gram15_run box30327_7_gram15_left_eq box30327_7_gram15_right_eq box30327_7_gram16_checked box30327_7_gram17_checked

def box30327_7_gram13 : Tree 12 := .split 0 0x0 0 5 (160344178163677) box30327_7_gram14 box30327_7_gram15
private theorem box30327_7_gram13_checked : box30327_7_gram13.checkToFrom row30327Orientation.signs (fun _ => false) box30327_7_gram12_left = true :=
  Tree.checkToFrom_split_eq box30327_7_gram13_run box30327_7_gram13_left_eq box30327_7_gram13_right_eq box30327_7_gram14_checked box30327_7_gram15_checked

private theorem box30327_7_gram20_run : box30327_7_gram12_right.bind (run row30327Orientation.signs 0 0x0) = box30327_7_gram12_right :=
  run_from_zero row30327Orientation.signs 0 box30327_7_gram12_right

private def box30327_7_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_7_gram12_right 0 0 0 5 (160344178163677) false).map Grid.toRows)
private def box30327_7_gram20_left : Option (Grid 12) := box30327_7_gram20_leftRows.map Grid.ofRows
private theorem box30327_7_gram20_left_eq : splitChild? row30327Orientation.signs box30327_7_gram12_right 0 0 0 5 (160344178163677) false = box30327_7_gram20_left := by decide +kernel

private def box30327_7_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_7_gram12_right 0 0 0 5 (160344178163677) true).map Grid.toRows)
private def box30327_7_gram20_right : Option (Grid 12) := box30327_7_gram20_rightRows.map Grid.ofRows
private theorem box30327_7_gram20_right_eq : splitChild? row30327Orientation.signs box30327_7_gram12_right 0 0 0 5 (160344178163677) true = box30327_7_gram20_right := by decide +kernel

private def box30327_7_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_7_gram20_left.bind (run row30327Orientation.signs 1 0x6052))).map Grid.toRows)
private def box30327_7_gram21_run0 : Option (Grid 12) := box30327_7_gram21_run0Rows.map Grid.ofRows
private theorem box30327_7_gram21_run0_eq : (box30327_7_gram20_left.bind (run row30327Orientation.signs 1 0x6052)) = box30327_7_gram21_run0 := by decide +kernel

private theorem box30327_7_gram21_run : box30327_7_gram20_left.bind (run row30327Orientation.signs 1 0x6052) = box30327_7_gram21_run0 :=
  box30327_7_gram21_run0_eq

private def box30327_7_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_7_gram21_run0 0 0 0 8 (160344178163677) false).map Grid.toRows)
private def box30327_7_gram21_left : Option (Grid 12) := box30327_7_gram21_leftRows.map Grid.ofRows
private theorem box30327_7_gram21_left_eq : splitChild? row30327Orientation.signs box30327_7_gram21_run0 0 0 0 8 (160344178163677) false = box30327_7_gram21_left := by decide +kernel

private def box30327_7_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_7_gram21_run0 0 0 0 8 (160344178163677) true).map Grid.toRows)
private def box30327_7_gram21_right : Option (Grid 12) := box30327_7_gram21_rightRows.map Grid.ofRows
private theorem box30327_7_gram21_right_eq : splitChild? row30327Orientation.signs box30327_7_gram21_run0 0 0 0 8 (160344178163677) true = box30327_7_gram21_right := by decide +kernel

private def box30327_7_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_7_gram21_left.bind (run row30327Orientation.signs 1 0x3180))).map Grid.toRows)
private def box30327_7_gram22_run0 : Option (Grid 12) := box30327_7_gram22_run0Rows.map Grid.ofRows
private theorem box30327_7_gram22_run0_eq : (box30327_7_gram21_left.bind (run row30327Orientation.signs 1 0x3180)) = box30327_7_gram22_run0 := by decide +kernel

private theorem box30327_7_gram22_run : box30327_7_gram21_left.bind (run row30327Orientation.signs 1 0x3180) = box30327_7_gram22_run0 :=
  box30327_7_gram22_run0_eq

private def box30327_7_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_7_gram22_run0 0 0 0 5 (137144582048527) false).map Grid.toRows)
private def box30327_7_gram22_left : Option (Grid 12) := box30327_7_gram22_leftRows.map Grid.ofRows
private theorem box30327_7_gram22_left_eq : splitChild? row30327Orientation.signs box30327_7_gram22_run0 0 0 0 5 (137144582048527) false = box30327_7_gram22_left := by decide +kernel

private def box30327_7_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_7_gram22_run0 0 0 0 5 (137144582048527) true).map Grid.toRows)
private def box30327_7_gram22_right : Option (Grid 12) := box30327_7_gram22_rightRows.map Grid.ofRows
private theorem box30327_7_gram22_right_eq : splitChild? row30327Orientation.signs box30327_7_gram22_run0 0 0 0 5 (137144582048527) true = box30327_7_gram22_right := by decide +kernel

private def box30327_7_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_7_gram22_left.bind (run row30327Orientation.signs 4 0x5082825082102150))).map Grid.toRows)
private def box30327_7_gram23_run0 : Option (Grid 12) := box30327_7_gram23_run0Rows.map Grid.ofRows
private theorem box30327_7_gram23_run0_eq : (box30327_7_gram22_left.bind (run row30327Orientation.signs 4 0x5082825082102150)) = box30327_7_gram23_run0 := by decide +kernel

private theorem box30327_7_gram23_run : box30327_7_gram22_left.bind (run row30327Orientation.signs 4 0x5082825082102150) = box30327_7_gram23_run0 :=
  box30327_7_gram23_run0_eq

def box30327_7_gram23 : Tree 12 := .close 4 0x5082825082102150
private theorem box30327_7_gram23_checked : box30327_7_gram23.checkToFrom row30327Orientation.signs (fun _ => false) box30327_7_gram22_left = true :=
  Tree.checkToFrom_close_eq box30327_7_gram23_run (by decide +kernel)

private def box30327_7_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_7_gram22_right.bind (run row30327Orientation.signs 31 0x824182508150215042a6508364a2a48280525380825053405410421042a640a6a285a085a082805264a043808250821040a6a08560524051815021505310))).map Grid.toRows)
private def box30327_7_gram24_run0 : Option (Grid 12) := box30327_7_gram24_run0Rows.map Grid.ofRows
private theorem box30327_7_gram24_run0_eq : (box30327_7_gram22_right.bind (run row30327Orientation.signs 31 0x824182508150215042a6508364a2a48280525380825053405410421042a640a6a285a085a082805264a043808250821040a6a08560524051815021505310)) = box30327_7_gram24_run0 := by decide +kernel

private theorem box30327_7_gram24_run : box30327_7_gram22_right.bind (run row30327Orientation.signs 31 0x824182508150215042a6508364a2a48280525380825053405410421042a640a6a285a085a082805264a043808250821040a6a08560524051815021505310) = box30327_7_gram24_run0 :=
  box30327_7_gram24_run0_eq

def box30327_7_gram24 : Tree 12 := .close 31 0x824182508150215042a6508364a2a48280525380825053405410421042a640a6a285a085a082805264a043808250821040a6a08560524051815021505310
private theorem box30327_7_gram24_checked : box30327_7_gram24.checkToFrom row30327Orientation.signs (fun _ => false) box30327_7_gram22_right = true :=
  Tree.checkToFrom_close_eq box30327_7_gram24_run (by decide +kernel)

def box30327_7_gram22 : Tree 12 := .split 1 0x3180 0 5 (137144582048527) box30327_7_gram23 box30327_7_gram24
private theorem box30327_7_gram22_checked : box30327_7_gram22.checkToFrom row30327Orientation.signs (fun _ => false) box30327_7_gram21_left = true :=
  Tree.checkToFrom_split_eq box30327_7_gram22_run box30327_7_gram22_left_eq box30327_7_gram22_right_eq box30327_7_gram23_checked box30327_7_gram24_checked

private theorem box30327_7_gram25_run : box30327_7_gram21_right.bind (run row30327Orientation.signs 0 0x0) = box30327_7_gram21_right :=
  run_from_zero row30327Orientation.signs 0 box30327_7_gram21_right

private def box30327_7_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_7_gram21_right 0 0 0 5 (137144582048527) false).map Grid.toRows)
private def box30327_7_gram25_left : Option (Grid 12) := box30327_7_gram25_leftRows.map Grid.ofRows
private theorem box30327_7_gram25_left_eq : splitChild? row30327Orientation.signs box30327_7_gram21_right 0 0 0 5 (137144582048527) false = box30327_7_gram25_left := by decide +kernel

private def box30327_7_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_7_gram21_right 0 0 0 5 (137144582048527) true).map Grid.toRows)
private def box30327_7_gram25_right : Option (Grid 12) := box30327_7_gram25_rightRows.map Grid.ofRows
private theorem box30327_7_gram25_right_eq : splitChild? row30327Orientation.signs box30327_7_gram21_right 0 0 0 5 (137144582048527) true = box30327_7_gram25_right := by decide +kernel

private def box30327_7_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_7_gram25_left.bind (run row30327Orientation.signs 2 0x32102150))).map Grid.toRows)
private def box30327_7_gram26_run0 : Option (Grid 12) := box30327_7_gram26_run0Rows.map Grid.ofRows
private theorem box30327_7_gram26_run0_eq : (box30327_7_gram25_left.bind (run row30327Orientation.signs 2 0x32102150)) = box30327_7_gram26_run0 := by decide +kernel

private theorem box30327_7_gram26_run : box30327_7_gram25_left.bind (run row30327Orientation.signs 2 0x32102150) = box30327_7_gram26_run0 :=
  box30327_7_gram26_run0_eq

private def box30327_7_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_7_gram26_run0 0 0 0 8 (183543774278826) false).map Grid.toRows)
private def box30327_7_gram26_left : Option (Grid 12) := box30327_7_gram26_leftRows.map Grid.ofRows
private theorem box30327_7_gram26_left_eq : splitChild? row30327Orientation.signs box30327_7_gram26_run0 0 0 0 8 (183543774278826) false = box30327_7_gram26_left := by decide +kernel

private def box30327_7_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_7_gram26_run0 0 0 0 8 (183543774278826) true).map Grid.toRows)
private def box30327_7_gram26_right : Option (Grid 12) := box30327_7_gram26_rightRows.map Grid.ofRows
private theorem box30327_7_gram26_right_eq : splitChild? row30327Orientation.signs box30327_7_gram26_run0 0 0 0 8 (183543774278826) true = box30327_7_gram26_right := by decide +kernel

private def box30327_7_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_7_gram26_left.bind (run row30327Orientation.signs 7 0x3085805353805310315053103180))).map Grid.toRows)
private def box30327_7_gram27_run0 : Option (Grid 12) := box30327_7_gram27_run0Rows.map Grid.ofRows
private theorem box30327_7_gram27_run0_eq : (box30327_7_gram26_left.bind (run row30327Orientation.signs 7 0x3085805353805310315053103180)) = box30327_7_gram27_run0 := by decide +kernel

private theorem box30327_7_gram27_run : box30327_7_gram26_left.bind (run row30327Orientation.signs 7 0x3085805353805310315053103180) = box30327_7_gram27_run0 :=
  box30327_7_gram27_run0_eq

def box30327_7_gram27 : Tree 12 := .close 7 0x3085805353805310315053103180
private theorem box30327_7_gram27_checked : box30327_7_gram27.checkToFrom row30327Orientation.signs (fun _ => false) box30327_7_gram26_left = true :=
  Tree.checkToFrom_close_eq box30327_7_gram27_run (by decide +kernel)

private def box30327_7_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_7_gram26_right.bind (run row30327Orientation.signs 32 0xa076769474b370b3a08364a260a2b052b7a076a0a4b8b3a864977496a2b574a5b485a3854385b285428576948254a05475b370b3a083405364a260a2b052543176a074a05310421074a9a4b8b3a842a6a2b5b485a3854385b285a05470b3b083a083405364a260a25431b231823053203120a4b8b3a8b485a3854385a08332505320a385a9423251543153203120421032514350312040533251b431543143803150532053a8a3b54053325154313150531042a6438031505310b0854085318081508130))).map Grid.toRows)
private def box30327_7_gram28_run0 : Option (Grid 12) := box30327_7_gram28_run0Rows.map Grid.ofRows
private theorem box30327_7_gram28_run0_eq : (box30327_7_gram26_right.bind (run row30327Orientation.signs 32 0xa076769474b370b3a08364a260a2b052b7a076a0a4b8b3a864977496a2b574a5b485a3854385b285428576948254a05475b370b3a083405364a260a2b052543176a074a05310421074a9a4b8b3a842a6a2b5b485a3854385b285a05470b3b083a083405364a260a25431b231823053203120a4b8b3a8b485a3854385a08332505320a385a9423251543153203120421032514350312040533251b431543143803150532053a8a3b54053325154313150531042a6438031505310b0854085318081508130)) = box30327_7_gram28_run0 := by decide +kernel

private def box30327_7_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_7_gram28_run0.bind (run row30327Orientation.signs 32 0xa076769474b370b3a08364a260a2b052b7a076a0a4b8b3a864977496a2b574a5b485a3854385b285428576948254a05475b370b3a083405364a260a2b052543176a074a05310421074a9a4b8b3a842a6a2b5b485a3854385b285a05470b3b083a083405364a260a25431b231823053203120a4b8b3a8b485a3854385a08332505320a385))).map Grid.toRows)
private def box30327_7_gram28_run32 : Option (Grid 12) := box30327_7_gram28_run32Rows.map Grid.ofRows
private theorem box30327_7_gram28_run32_eq : (box30327_7_gram28_run0.bind (run row30327Orientation.signs 32 0xa076769474b370b3a08364a260a2b052b7a076a0a4b8b3a864977496a2b574a5b485a3854385b285428576948254a05475b370b3a083405364a260a2b052543176a074a05310421074a9a4b8b3a842a6a2b5b485a3854385b285a05470b3b083a083405364a260a25431b231823053203120a4b8b3a8b485a3854385a08332505320a385)) = box30327_7_gram28_run32 := by decide +kernel

private def box30327_7_gram28_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_7_gram28_run32.bind (run row30327Orientation.signs 32 0xa076769474b370b3a08364a260a2b052b7a076a0a4b8b3a864977496a2b574a5b485a3854385b285428576948254a05475b370b3a083405364a260a2b052543176a074a0))).map Grid.toRows)
private def box30327_7_gram28_run64 : Option (Grid 12) := box30327_7_gram28_run64Rows.map Grid.ofRows
private theorem box30327_7_gram28_run64_eq : (box30327_7_gram28_run32.bind (run row30327Orientation.signs 32 0xa076769474b370b3a08364a260a2b052b7a076a0a4b8b3a864977496a2b574a5b485a3854385b285428576948254a05475b370b3a083405364a260a2b052543176a074a0)) = box30327_7_gram28_run64 := by decide +kernel

private def box30327_7_gram28_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_7_gram28_run64.bind (run row30327Orientation.signs 2 0xa0767694))).map Grid.toRows)
private def box30327_7_gram28_run96 : Option (Grid 12) := box30327_7_gram28_run96Rows.map Grid.ofRows
private theorem box30327_7_gram28_run96_eq : (box30327_7_gram28_run64.bind (run row30327Orientation.signs 2 0xa0767694)) = box30327_7_gram28_run96 := by decide +kernel

private theorem box30327_7_gram28_run : box30327_7_gram26_right.bind (run row30327Orientation.signs 98 0xa076769474b370b3a08364a260a2b052b7a076a0a4b8b3a864977496a2b574a5b485a3854385b285428576948254a05475b370b3a083405364a260a2b052543176a074a05310421074a9a4b8b3a842a6a2b5b485a3854385b285a05470b3b083a083405364a260a25431b231823053203120a4b8b3a8b485a3854385a08332505320a385a9423251543153203120421032514350312040533251b431543143803150532053a8a3b54053325154313150531042a6438031505310b0854085318081508130) = box30327_7_gram28_run96 :=
  run_from_eq row30327Orientation.signs 32 66 0xa076769474b370b3a08364a260a2b052b7a076a0a4b8b3a864977496a2b574a5b485a3854385b285428576948254a05475b370b3a083405364a260a2b052543176a074a05310421074a9a4b8b3a842a6a2b5b485a3854385b285a05470b3b083a083405364a260a25431b231823053203120a4b8b3a8b485a3854385a08332505320a385a9423251543153203120421032514350312040533251b431543143803150532053a8a3b54053325154313150531042a6438031505310b0854085318081508130 box30327_7_gram28_run0_eq (run_from_eq row30327Orientation.signs 32 34 0xa076769474b370b3a08364a260a2b052b7a076a0a4b8b3a864977496a2b574a5b485a3854385b285428576948254a05475b370b3a083405364a260a2b052543176a074a05310421074a9a4b8b3a842a6a2b5b485a3854385b285a05470b3b083a083405364a260a25431b231823053203120a4b8b3a8b485a3854385a08332505320a385 box30327_7_gram28_run32_eq (run_from_eq row30327Orientation.signs 32 2 0xa076769474b370b3a08364a260a2b052b7a076a0a4b8b3a864977496a2b574a5b485a3854385b285428576948254a05475b370b3a083405364a260a2b052543176a074a0 box30327_7_gram28_run64_eq (box30327_7_gram28_run96_eq)))

def box30327_7_gram28 : Tree 12 := .close 98 0xa076769474b370b3a08364a260a2b052b7a076a0a4b8b3a864977496a2b574a5b485a3854385b285428576948254a05475b370b3a083405364a260a2b052543176a074a05310421074a9a4b8b3a842a6a2b5b485a3854385b285a05470b3b083a083405364a260a25431b231823053203120a4b8b3a8b485a3854385a08332505320a385a9423251543153203120421032514350312040533251b431543143803150532053a8a3b54053325154313150531042a6438031505310b0854085318081508130
private theorem box30327_7_gram28_checked : box30327_7_gram28.checkToFrom row30327Orientation.signs (fun _ => false) box30327_7_gram26_right = true :=
  Tree.checkToFrom_close_eq box30327_7_gram28_run (by decide +kernel)

def box30327_7_gram26 : Tree 12 := .split 2 0x32102150 0 8 (183543774278826) box30327_7_gram27 box30327_7_gram28
private theorem box30327_7_gram26_checked : box30327_7_gram26.checkToFrom row30327Orientation.signs (fun _ => false) box30327_7_gram25_left = true :=
  Tree.checkToFrom_split_eq box30327_7_gram26_run box30327_7_gram26_left_eq box30327_7_gram26_right_eq box30327_7_gram27_checked box30327_7_gram28_checked

private def box30327_7_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_7_gram25_right.bind (run row30327Orientation.signs 4 0x4085605240512150))).map Grid.toRows)
private def box30327_7_gram29_run0 : Option (Grid 12) := box30327_7_gram29_run0Rows.map Grid.ofRows
private theorem box30327_7_gram29_run0_eq : (box30327_7_gram25_right.bind (run row30327Orientation.signs 4 0x4085605240512150)) = box30327_7_gram29_run0 := by decide +kernel

private theorem box30327_7_gram29_run : box30327_7_gram25_right.bind (run row30327Orientation.signs 4 0x4085605240512150) = box30327_7_gram29_run0 :=
  box30327_7_gram29_run0_eq

private def box30327_7_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_7_gram29_run0 0 0 0 8 (183543774278826) false).map Grid.toRows)
private def box30327_7_gram29_left : Option (Grid 12) := box30327_7_gram29_leftRows.map Grid.ofRows
private theorem box30327_7_gram29_left_eq : splitChild? row30327Orientation.signs box30327_7_gram29_run0 0 0 0 8 (183543774278826) false = box30327_7_gram29_left := by decide +kernel

private def box30327_7_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_7_gram29_run0 0 0 0 8 (183543774278826) true).map Grid.toRows)
private def box30327_7_gram29_right : Option (Grid 12) := box30327_7_gram29_rightRows.map Grid.ofRows
private theorem box30327_7_gram29_right_eq : splitChild? row30327Orientation.signs box30327_7_gram29_run0 0 0 0 8 (183543774278826) true = box30327_7_gram29_right := by decide +kernel

private def box30327_7_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_7_gram29_left.bind (run row30327Orientation.signs 9 0x5431534042a631b043805320b08532b13180))).map Grid.toRows)
private def box30327_7_gram30_run0 : Option (Grid 12) := box30327_7_gram30_run0Rows.map Grid.ofRows
private theorem box30327_7_gram30_run0_eq : (box30327_7_gram29_left.bind (run row30327Orientation.signs 9 0x5431534042a631b043805320b08532b13180)) = box30327_7_gram30_run0 := by decide +kernel

private theorem box30327_7_gram30_run : box30327_7_gram29_left.bind (run row30327Orientation.signs 9 0x5431534042a631b043805320b08532b13180) = box30327_7_gram30_run0 :=
  box30327_7_gram30_run0_eq

private def box30327_7_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_7_gram30_run0 0 0 0 5 (148744380106102) false).map Grid.toRows)
private def box30327_7_gram30_left : Option (Grid 12) := box30327_7_gram30_leftRows.map Grid.ofRows
private theorem box30327_7_gram30_left_eq : splitChild? row30327Orientation.signs box30327_7_gram30_run0 0 0 0 5 (148744380106102) false = box30327_7_gram30_left := by decide +kernel

private def box30327_7_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_7_gram30_run0 0 0 0 5 (148744380106102) true).map Grid.toRows)
private def box30327_7_gram30_right : Option (Grid 12) := box30327_7_gram30_rightRows.map Grid.ofRows
private theorem box30327_7_gram30_right_eq : splitChild? row30327Orientation.signs box30327_7_gram30_run0 0 0 0 5 (148744380106102) true = box30327_7_gram30_right := by decide +kernel

private def box30327_7_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_7_gram30_left.bind (run row30327Orientation.signs 26 0x769464a276b0b7a074a0421074a9a4b8b485b085a08570b3b083a083b053b3a8a385a3544052b431543153803150215053404210))).map Grid.toRows)
private def box30327_7_gram31_run0 : Option (Grid 12) := box30327_7_gram31_run0Rows.map Grid.ofRows
private theorem box30327_7_gram31_run0_eq : (box30327_7_gram30_left.bind (run row30327Orientation.signs 26 0x769464a276b0b7a074a0421074a9a4b8b485b085a08570b3b083a083b053b3a8a385a3544052b431543153803150215053404210)) = box30327_7_gram31_run0 := by decide +kernel

private theorem box30327_7_gram31_run : box30327_7_gram30_left.bind (run row30327Orientation.signs 26 0x769464a276b0b7a074a0421074a9a4b8b485b085a08570b3b083a083b053b3a8a385a3544052b431543153803150215053404210) = box30327_7_gram31_run0 :=
  box30327_7_gram31_run0_eq

def box30327_7_gram31 : Tree 12 := .close 26 0x769464a276b0b7a074a0421074a9a4b8b485b085a08570b3b083a083b053b3a8a385a3544052b431543153803150215053404210
private theorem box30327_7_gram31_checked : box30327_7_gram31.checkToFrom row30327Orientation.signs (fun _ => false) box30327_7_gram30_left = true :=
  Tree.checkToFrom_close_eq box30327_7_gram31_run (by decide +kernel)

private def box30327_7_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_7_gram30_right.bind (run row30327Orientation.signs 32 0xa076769470b3a08364a2b05274a04210a4b8b3a842a67496a2b5b485a385b2857694a3548254a05470b364a2b0526052405276a074a0534065205410421074a9a4b8b2a842a6b485a2548254a05470b364a2b4315431402131b043805340421042a64385b085a08564a2605240524051542121504210))).map Grid.toRows)
private def box30327_7_gram32_run0 : Option (Grid 12) := box30327_7_gram32_run0Rows.map Grid.ofRows
private theorem box30327_7_gram32_run0_eq : (box30327_7_gram30_right.bind (run row30327Orientation.signs 32 0xa076769470b3a08364a2b05274a04210a4b8b3a842a67496a2b5b485a385b2857694a3548254a05470b364a2b0526052405276a074a0534065205410421074a9a4b8b2a842a6b485a2548254a05470b364a2b4315431402131b043805340421042a64385b085a08564a2605240524051542121504210)) = box30327_7_gram32_run0 := by decide +kernel

private def box30327_7_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_7_gram32_run0.bind (run row30327Orientation.signs 27 0xa076769470b3a08364a2b05274a04210a4b8b3a842a67496a2b5b485a385b2857694a3548254a05470b364a2b0526052405276a074a0))).map Grid.toRows)
private def box30327_7_gram32_run32 : Option (Grid 12) := box30327_7_gram32_run32Rows.map Grid.ofRows
private theorem box30327_7_gram32_run32_eq : (box30327_7_gram32_run0.bind (run row30327Orientation.signs 27 0xa076769470b3a08364a2b05274a04210a4b8b3a842a67496a2b5b485a385b2857694a3548254a05470b364a2b0526052405276a074a0)) = box30327_7_gram32_run32 := by decide +kernel

private theorem box30327_7_gram32_run : box30327_7_gram30_right.bind (run row30327Orientation.signs 59 0xa076769470b3a08364a2b05274a04210a4b8b3a842a67496a2b5b485a385b2857694a3548254a05470b364a2b0526052405276a074a0534065205410421074a9a4b8b2a842a6b485a2548254a05470b364a2b4315431402131b043805340421042a64385b085a08564a2605240524051542121504210) = box30327_7_gram32_run32 :=
  run_from_eq row30327Orientation.signs 32 27 0xa076769470b3a08364a2b05274a04210a4b8b3a842a67496a2b5b485a385b2857694a3548254a05470b364a2b0526052405276a074a0534065205410421074a9a4b8b2a842a6b485a2548254a05470b364a2b4315431402131b043805340421042a64385b085a08564a2605240524051542121504210 box30327_7_gram32_run0_eq (box30327_7_gram32_run32_eq)

def box30327_7_gram32 : Tree 12 := .close 59 0xa076769470b3a08364a2b05274a04210a4b8b3a842a67496a2b5b485a385b2857694a3548254a05470b364a2b0526052405276a074a0534065205410421074a9a4b8b2a842a6b485a2548254a05470b364a2b4315431402131b043805340421042a64385b085a08564a2605240524051542121504210
private theorem box30327_7_gram32_checked : box30327_7_gram32.checkToFrom row30327Orientation.signs (fun _ => false) box30327_7_gram30_right = true :=
  Tree.checkToFrom_close_eq box30327_7_gram32_run (by decide +kernel)

def box30327_7_gram30 : Tree 12 := .split 9 0x5431534042a631b043805320b08532b13180 0 5 (148744380106102) box30327_7_gram31 box30327_7_gram32
private theorem box30327_7_gram30_checked : box30327_7_gram30.checkToFrom row30327Orientation.signs (fun _ => false) box30327_7_gram29_left = true :=
  Tree.checkToFrom_split_eq box30327_7_gram30_run box30327_7_gram30_left_eq box30327_7_gram30_right_eq box30327_7_gram31_checked box30327_7_gram32_checked

private def box30327_7_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_7_gram29_right.bind (run row30327Orientation.signs 32 0x74a67496769476b064977496769464a2b05276a074a042a6a2b5b285a08470b3b04374a9a4b8b2a8b485438582544380b430541082104210b085a085408543808150))).map Grid.toRows)
private def box30327_7_gram33_run0 : Option (Grid 12) := box30327_7_gram33_run0Rows.map Grid.ofRows
private theorem box30327_7_gram33_run0_eq : (box30327_7_gram29_right.bind (run row30327Orientation.signs 32 0x74a67496769476b064977496769464a2b05276a074a042a6a2b5b285a08470b3b04374a9a4b8b2a8b485438582544380b430541082104210b085a085408543808150)) = box30327_7_gram33_run0 := by decide +kernel

private def box30327_7_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_7_gram33_run0.bind (run row30327Orientation.signs 1 0x74a6))).map Grid.toRows)
private def box30327_7_gram33_run32 : Option (Grid 12) := box30327_7_gram33_run32Rows.map Grid.ofRows
private theorem box30327_7_gram33_run32_eq : (box30327_7_gram33_run0.bind (run row30327Orientation.signs 1 0x74a6)) = box30327_7_gram33_run32 := by decide +kernel

private theorem box30327_7_gram33_run : box30327_7_gram29_right.bind (run row30327Orientation.signs 33 0x74a67496769476b064977496769464a2b05276a074a042a6a2b5b285a08470b3b04374a9a4b8b2a8b485438582544380b430541082104210b085a085408543808150) = box30327_7_gram33_run32 :=
  run_from_eq row30327Orientation.signs 32 1 0x74a67496769476b064977496769464a2b05276a074a042a6a2b5b285a08470b3b04374a9a4b8b2a8b485438582544380b430541082104210b085a085408543808150 box30327_7_gram33_run0_eq (box30327_7_gram33_run32_eq)

def box30327_7_gram33 : Tree 12 := .close 33 0x74a67496769476b064977496769464a2b05276a074a042a6a2b5b285a08470b3b04374a9a4b8b2a8b485438582544380b430541082104210b085a085408543808150
private theorem box30327_7_gram33_checked : box30327_7_gram33.checkToFrom row30327Orientation.signs (fun _ => false) box30327_7_gram29_right = true :=
  Tree.checkToFrom_close_eq box30327_7_gram33_run (by decide +kernel)

def box30327_7_gram29 : Tree 12 := .split 4 0x4085605240512150 0 8 (183543774278826) box30327_7_gram30 box30327_7_gram33
private theorem box30327_7_gram29_checked : box30327_7_gram29.checkToFrom row30327Orientation.signs (fun _ => false) box30327_7_gram25_right = true :=
  Tree.checkToFrom_split_eq box30327_7_gram29_run box30327_7_gram29_left_eq box30327_7_gram29_right_eq box30327_7_gram30_checked box30327_7_gram33_checked

def box30327_7_gram25 : Tree 12 := .split 0 0x0 0 5 (137144582048527) box30327_7_gram26 box30327_7_gram29
private theorem box30327_7_gram25_checked : box30327_7_gram25.checkToFrom row30327Orientation.signs (fun _ => false) box30327_7_gram21_right = true :=
  Tree.checkToFrom_split_eq box30327_7_gram25_run box30327_7_gram25_left_eq box30327_7_gram25_right_eq box30327_7_gram26_checked box30327_7_gram29_checked

def box30327_7_gram21 : Tree 12 := .split 1 0x6052 0 8 (160344178163677) box30327_7_gram22 box30327_7_gram25
private theorem box30327_7_gram21_checked : box30327_7_gram21.checkToFrom row30327Orientation.signs (fun _ => false) box30327_7_gram20_left = true :=
  Tree.checkToFrom_split_eq box30327_7_gram21_run box30327_7_gram21_left_eq box30327_7_gram21_right_eq box30327_7_gram22_checked box30327_7_gram25_checked

private theorem box30327_7_gram34_run : box30327_7_gram20_right.bind (run row30327Orientation.signs 0 0x0) = box30327_7_gram20_right :=
  run_from_zero row30327Orientation.signs 0 box30327_7_gram20_right

private def box30327_7_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_7_gram20_right 0 0 0 8 (160344178163677) false).map Grid.toRows)
private def box30327_7_gram34_left : Option (Grid 12) := box30327_7_gram34_leftRows.map Grid.ofRows
private theorem box30327_7_gram34_left_eq : splitChild? row30327Orientation.signs box30327_7_gram20_right 0 0 0 8 (160344178163677) false = box30327_7_gram34_left := by decide +kernel

private def box30327_7_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_7_gram20_right 0 0 0 8 (160344178163677) true).map Grid.toRows)
private def box30327_7_gram34_right : Option (Grid 12) := box30327_7_gram34_rightRows.map Grid.ofRows
private theorem box30327_7_gram34_right_eq : splitChild? row30327Orientation.signs box30327_7_gram20_right 0 0 0 8 (160344178163677) true = box30327_7_gram34_right := by decide +kernel

private def box30327_7_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_7_gram34_left.bind (run row30327Orientation.signs 2 0x60a2a085))).map Grid.toRows)
private def box30327_7_gram35_run0 : Option (Grid 12) := box30327_7_gram35_run0Rows.map Grid.ofRows
private theorem box30327_7_gram35_run0_eq : (box30327_7_gram34_left.bind (run row30327Orientation.signs 2 0x60a2a085)) = box30327_7_gram35_run0 := by decide +kernel

private theorem box30327_7_gram35_run : box30327_7_gram34_left.bind (run row30327Orientation.signs 2 0x60a2a085) = box30327_7_gram35_run0 :=
  box30327_7_gram35_run0_eq

private def box30327_7_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_7_gram35_run0 0 0 0 5 (183543774278826) false).map Grid.toRows)
private def box30327_7_gram35_left : Option (Grid 12) := box30327_7_gram35_leftRows.map Grid.ofRows
private theorem box30327_7_gram35_left_eq : splitChild? row30327Orientation.signs box30327_7_gram35_run0 0 0 0 5 (183543774278826) false = box30327_7_gram35_left := by decide +kernel

private def box30327_7_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_7_gram35_run0 0 0 0 5 (183543774278826) true).map Grid.toRows)
private def box30327_7_gram35_right : Option (Grid 12) := box30327_7_gram35_rightRows.map Grid.ofRows
private theorem box30327_7_gram35_right_eq : splitChild? row30327Orientation.signs box30327_7_gram35_run0 0 0 0 5 (183543774278826) true = box30327_7_gram35_right := by decide +kernel

private def box30327_7_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_7_gram35_left.bind (run row30327Orientation.signs 32 0x5042405150415420541042a664a24052405154104210a4b842a6b485a485a25464a2405240515410421042a6b4a5a25464a2405240515410421042a664a24052405154104210405240515410421042a640a664a260a2a05140515410421042a640a6a085a1526052405121506520))).map Grid.toRows)
private def box30327_7_gram36_run0 : Option (Grid 12) := box30327_7_gram36_run0Rows.map Grid.ofRows
private theorem box30327_7_gram36_run0_eq : (box30327_7_gram35_left.bind (run row30327Orientation.signs 32 0x5042405150415420541042a664a24052405154104210a4b842a6b485a485a25464a2405240515410421042a6b4a5a25464a2405240515410421042a664a24052405154104210405240515410421042a640a664a260a2a05140515410421042a640a6a085a1526052405121506520)) = box30327_7_gram36_run0 := by decide +kernel

private def box30327_7_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_7_gram36_run0.bind (run row30327Orientation.signs 23 0x5042405150415420541042a664a24052405154104210a4b842a6b485a485a25464a2405240515410421042a6b4a5))).map Grid.toRows)
private def box30327_7_gram36_run32 : Option (Grid 12) := box30327_7_gram36_run32Rows.map Grid.ofRows
private theorem box30327_7_gram36_run32_eq : (box30327_7_gram36_run0.bind (run row30327Orientation.signs 23 0x5042405150415420541042a664a24052405154104210a4b842a6b485a485a25464a2405240515410421042a6b4a5)) = box30327_7_gram36_run32 := by decide +kernel

private theorem box30327_7_gram36_run : box30327_7_gram35_left.bind (run row30327Orientation.signs 55 0x5042405150415420541042a664a24052405154104210a4b842a6b485a485a25464a2405240515410421042a6b4a5a25464a2405240515410421042a664a24052405154104210405240515410421042a640a664a260a2a05140515410421042a640a6a085a1526052405121506520) = box30327_7_gram36_run32 :=
  run_from_eq row30327Orientation.signs 32 23 0x5042405150415420541042a664a24052405154104210a4b842a6b485a485a25464a2405240515410421042a6b4a5a25464a2405240515410421042a664a24052405154104210405240515410421042a640a664a260a2a05140515410421042a640a6a085a1526052405121506520 box30327_7_gram36_run0_eq (box30327_7_gram36_run32_eq)

def box30327_7_gram36 : Tree 12 := .close 55 0x5042405150415420541042a664a24052405154104210a4b842a6b485a485a25464a2405240515410421042a6b4a5a25464a2405240515410421042a664a24052405154104210405240515410421042a640a664a260a2a05140515410421042a640a6a085a1526052405121506520
private theorem box30327_7_gram36_checked : box30327_7_gram36.checkToFrom row30327Orientation.signs (fun _ => false) box30327_7_gram35_left = true :=
  Tree.checkToFrom_close_eq box30327_7_gram36_run (by decide +kernel)

private def box30327_7_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_7_gram35_right.bind (run row30327Orientation.signs 19 0x50415420421042a621a5a15464a242514051541040a240515410421042a640a6a08540512150))).map Grid.toRows)
private def box30327_7_gram37_run0 : Option (Grid 12) := box30327_7_gram37_run0Rows.map Grid.ofRows
private theorem box30327_7_gram37_run0_eq : (box30327_7_gram35_right.bind (run row30327Orientation.signs 19 0x50415420421042a621a5a15464a242514051541040a240515410421042a640a6a08540512150)) = box30327_7_gram37_run0 := by decide +kernel

private theorem box30327_7_gram37_run : box30327_7_gram35_right.bind (run row30327Orientation.signs 19 0x50415420421042a621a5a15464a242514051541040a240515410421042a640a6a08540512150) = box30327_7_gram37_run0 :=
  box30327_7_gram37_run0_eq

def box30327_7_gram37 : Tree 12 := .close 19 0x50415420421042a621a5a15464a242514051541040a240515410421042a640a6a08540512150
private theorem box30327_7_gram37_checked : box30327_7_gram37.checkToFrom row30327Orientation.signs (fun _ => false) box30327_7_gram35_right = true :=
  Tree.checkToFrom_close_eq box30327_7_gram37_run (by decide +kernel)

def box30327_7_gram35 : Tree 12 := .split 2 0x60a2a085 0 5 (183543774278826) box30327_7_gram36 box30327_7_gram37
private theorem box30327_7_gram35_checked : box30327_7_gram35.checkToFrom row30327Orientation.signs (fun _ => false) box30327_7_gram34_left = true :=
  Tree.checkToFrom_split_eq box30327_7_gram35_run box30327_7_gram35_left_eq box30327_7_gram35_right_eq box30327_7_gram36_checked box30327_7_gram37_checked

private def box30327_7_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_7_gram34_right.bind (run row30327Orientation.signs 23 0x31b0534042a670b3b04364a2405142a0438053205410b4854385b0854051504154104210a0854085405131808130))).map Grid.toRows)
private def box30327_7_gram38_run0 : Option (Grid 12) := box30327_7_gram38_run0Rows.map Grid.ofRows
private theorem box30327_7_gram38_run0_eq : (box30327_7_gram34_right.bind (run row30327Orientation.signs 23 0x31b0534042a670b3b04364a2405142a0438053205410b4854385b0854051504154104210a0854085405131808130)) = box30327_7_gram38_run0 := by decide +kernel

private theorem box30327_7_gram38_run : box30327_7_gram34_right.bind (run row30327Orientation.signs 23 0x31b0534042a670b3b04364a2405142a0438053205410b4854385b0854051504154104210a0854085405131808130) = box30327_7_gram38_run0 :=
  box30327_7_gram38_run0_eq

private def box30327_7_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_7_gram38_run0 0 0 0 8 (183543774278826) false).map Grid.toRows)
private def box30327_7_gram38_left : Option (Grid 12) := box30327_7_gram38_leftRows.map Grid.ofRows
private theorem box30327_7_gram38_left_eq : splitChild? row30327Orientation.signs box30327_7_gram38_run0 0 0 0 8 (183543774278826) false = box30327_7_gram38_left := by decide +kernel

private def box30327_7_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_7_gram38_run0 0 0 0 8 (183543774278826) true).map Grid.toRows)
private def box30327_7_gram38_right : Option (Grid 12) := box30327_7_gram38_rightRows.map Grid.ofRows
private theorem box30327_7_gram38_right_eq : splitChild? row30327Orientation.signs box30327_7_gram38_run0 0 0 0 8 (183543774278826) true = box30327_7_gram38_right := by decide +kernel

private def box30327_7_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_7_gram38_left.bind (run row30327Orientation.signs 32 0xa076a085769470b364a260a2504176a074a042a0a4b842a67496a2b5b485b285b08560a47694825464a260a24052a04240515041543131b076a074a042a04380532074a9a4b853a842a640a6a2b5b485b285b2a432a460a4a384a084a964a2548254b04364a260a2a9424051543131b042a05320a4b8b485a08532a4a384a084b043b43154314380))).map Grid.toRows)
private def box30327_7_gram39_run0 : Option (Grid 12) := box30327_7_gram39_run0Rows.map Grid.ofRows
private theorem box30327_7_gram39_run0_eq : (box30327_7_gram38_left.bind (run row30327Orientation.signs 32 0xa076a085769470b364a260a2504176a074a042a0a4b842a67496a2b5b485b285b08560a47694825464a260a24052a04240515041543131b076a074a042a04380532074a9a4b853a842a640a6a2b5b485b285b2a432a460a4a384a084a964a2548254b04364a260a2a9424051543131b042a05320a4b8b485a08532a4a384a084b043b43154314380)) = box30327_7_gram39_run0 := by decide +kernel

private def box30327_7_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_7_gram39_run0.bind (run row30327Orientation.signs 32 0xa076a085769470b364a260a2504176a074a042a0a4b842a67496a2b5b485b285b08560a47694825464a260a24052a04240515041543131b076a074a042a04380532074a9a4b853a8))).map Grid.toRows)
private def box30327_7_gram39_run32 : Option (Grid 12) := box30327_7_gram39_run32Rows.map Grid.ofRows
private theorem box30327_7_gram39_run32_eq : (box30327_7_gram39_run0.bind (run row30327Orientation.signs 32 0xa076a085769470b364a260a2504176a074a042a0a4b842a67496a2b5b485b285b08560a47694825464a260a24052a04240515041543131b076a074a042a04380532074a9a4b853a8)) = box30327_7_gram39_run32 := by decide +kernel

private def box30327_7_gram39_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_7_gram39_run32.bind (run row30327Orientation.signs 4 0xa076a085769470b3))).map Grid.toRows)
private def box30327_7_gram39_run64 : Option (Grid 12) := box30327_7_gram39_run64Rows.map Grid.ofRows
private theorem box30327_7_gram39_run64_eq : (box30327_7_gram39_run32.bind (run row30327Orientation.signs 4 0xa076a085769470b3)) = box30327_7_gram39_run64 := by decide +kernel

private theorem box30327_7_gram39_run : box30327_7_gram38_left.bind (run row30327Orientation.signs 68 0xa076a085769470b364a260a2504176a074a042a0a4b842a67496a2b5b485b285b08560a47694825464a260a24052a04240515041543131b076a074a042a04380532074a9a4b853a842a640a6a2b5b485b285b2a432a460a4a384a084a964a2548254b04364a260a2a9424051543131b042a05320a4b8b485a08532a4a384a084b043b43154314380) = box30327_7_gram39_run64 :=
  run_from_eq row30327Orientation.signs 32 36 0xa076a085769470b364a260a2504176a074a042a0a4b842a67496a2b5b485b285b08560a47694825464a260a24052a04240515041543131b076a074a042a04380532074a9a4b853a842a640a6a2b5b485b285b2a432a460a4a384a084a964a2548254b04364a260a2a9424051543131b042a05320a4b8b485a08532a4a384a084b043b43154314380 box30327_7_gram39_run0_eq (run_from_eq row30327Orientation.signs 32 4 0xa076a085769470b364a260a2504176a074a042a0a4b842a67496a2b5b485b285b08560a47694825464a260a24052a04240515041543131b076a074a042a04380532074a9a4b853a8 box30327_7_gram39_run32_eq (box30327_7_gram39_run64_eq))

def box30327_7_gram39 : Tree 12 := .close 68 0xa076a085769470b364a260a2504176a074a042a0a4b842a67496a2b5b485b285b08560a47694825464a260a24052a04240515041543131b076a074a042a04380532074a9a4b853a842a640a6a2b5b485b285b2a432a460a4a384a084a964a2548254b04364a260a2a9424051543131b042a05320a4b8b485a08532a4a384a084b043b43154314380
private theorem box30327_7_gram39_checked : box30327_7_gram39.checkToFrom row30327Orientation.signs (fun _ => false) box30327_7_gram38_left = true :=
  Tree.checkToFrom_close_eq box30327_7_gram39_run (by decide +kernel)

private def box30327_7_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_7_gram38_right.bind (run row30327Orientation.signs 2 0x50845480))).map Grid.toRows)
private def box30327_7_gram40_run0 : Option (Grid 12) := box30327_7_gram40_run0Rows.map Grid.ofRows
private theorem box30327_7_gram40_run0_eq : (box30327_7_gram38_right.bind (run row30327Orientation.signs 2 0x50845480)) = box30327_7_gram40_run0 := by decide +kernel

private theorem box30327_7_gram40_run : box30327_7_gram38_right.bind (run row30327Orientation.signs 2 0x50845480) = box30327_7_gram40_run0 :=
  box30327_7_gram40_run0_eq

def box30327_7_gram40 : Tree 12 := .close 2 0x50845480
private theorem box30327_7_gram40_checked : box30327_7_gram40.checkToFrom row30327Orientation.signs (fun _ => false) box30327_7_gram38_right = true :=
  Tree.checkToFrom_close_eq box30327_7_gram40_run (by decide +kernel)

def box30327_7_gram38 : Tree 12 := .split 23 0x31b0534042a670b3b04364a2405142a0438053205410b4854385b0854051504154104210a0854085405131808130 0 8 (183543774278826) box30327_7_gram39 box30327_7_gram40
private theorem box30327_7_gram38_checked : box30327_7_gram38.checkToFrom row30327Orientation.signs (fun _ => false) box30327_7_gram34_right = true :=
  Tree.checkToFrom_split_eq box30327_7_gram38_run box30327_7_gram38_left_eq box30327_7_gram38_right_eq box30327_7_gram39_checked box30327_7_gram40_checked

def box30327_7_gram34 : Tree 12 := .split 0 0x0 0 8 (160344178163677) box30327_7_gram35 box30327_7_gram38
private theorem box30327_7_gram34_checked : box30327_7_gram34.checkToFrom row30327Orientation.signs (fun _ => false) box30327_7_gram20_right = true :=
  Tree.checkToFrom_split_eq box30327_7_gram34_run box30327_7_gram34_left_eq box30327_7_gram34_right_eq box30327_7_gram35_checked box30327_7_gram38_checked

def box30327_7_gram20 : Tree 12 := .split 0 0x0 0 5 (160344178163677) box30327_7_gram21 box30327_7_gram34
private theorem box30327_7_gram20_checked : box30327_7_gram20.checkToFrom row30327Orientation.signs (fun _ => false) box30327_7_gram12_right = true :=
  Tree.checkToFrom_split_eq box30327_7_gram20_run box30327_7_gram20_left_eq box30327_7_gram20_right_eq box30327_7_gram21_checked box30327_7_gram34_checked

def box30327_7_gram12 : Tree 12 := .split 1 0x4051 0 8 (113944985933378) box30327_7_gram13 box30327_7_gram20
private theorem box30327_7_gram12_checked : box30327_7_gram12.checkToFrom row30327Orientation.signs (fun _ => false) box30327_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box30327_7_gram12_run box30327_7_gram12_left_eq box30327_7_gram12_right_eq box30327_7_gram13_checked box30327_7_gram20_checked

def box30327_7_gram0 : Tree 12 := .split 8 0x218554a153b881b582a542a5a18565a2 0 5 (113944985933378) box30327_7_gram1 box30327_7_gram12
private theorem box30327_7_gram0_checked : box30327_7_gram0.checkToFrom row30327Orientation.signs (fun _ => false) box30327_7_start = true :=
  Tree.checkToFrom_split_eq box30327_7_gram0_run box30327_7_gram0_left_eq box30327_7_gram0_right_eq box30327_7_gram1_checked box30327_7_gram12_checked

def box30327_7 : CoherenceTree 12 := .box box30327_7_gram0

theorem box30327_7_checked : box30327_7.withAngles row30327Pattern row30327Orientation.signs row30327Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30327Pattern) (s := row30327Orientation.signs) (cuts := row30327Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box30327_7_gram0)
    box30327_7_start_eq box30327_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
