module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30327Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30327Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30327 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30327_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30327Pattern row30327Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box30327_8_start : Option (Grid 12) := box30327_8_startRows.map Grid.ofRows
private theorem box30327_8_start_eq : (some (angleStart row30327Pattern row30327Cuts (206743370393976, 207112806300908))) = box30327_8_start := by decide +kernel

private def box30327_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_8_start.bind (run row30327Orientation.signs 8 0x218554a153b881b582a542a5a18565a2))).map Grid.toRows)
private def box30327_8_gram0_run0 : Option (Grid 12) := box30327_8_gram0_run0Rows.map Grid.ofRows
private theorem box30327_8_gram0_run0_eq : (box30327_8_start.bind (run row30327Orientation.signs 8 0x218554a153b881b582a542a5a18565a2)) = box30327_8_gram0_run0 := by decide +kernel

private theorem box30327_8_gram0_run : box30327_8_start.bind (run row30327Orientation.signs 8 0x218554a153b881b582a542a5a18565a2) = box30327_8_gram0_run0 :=
  box30327_8_gram0_run0_eq

private def box30327_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_8_gram0_run0 0 0 0 5 (114671920349500) false).map Grid.toRows)
private def box30327_8_gram0_left : Option (Grid 12) := box30327_8_gram0_leftRows.map Grid.ofRows
private theorem box30327_8_gram0_left_eq : splitChild? row30327Orientation.signs box30327_8_gram0_run0 0 0 0 5 (114671920349500) false = box30327_8_gram0_left := by decide +kernel

private def box30327_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_8_gram0_run0 0 0 0 5 (114671920349500) true).map Grid.toRows)
private def box30327_8_gram0_right : Option (Grid 12) := box30327_8_gram0_rightRows.map Grid.ofRows
private theorem box30327_8_gram0_right_eq : splitChild? row30327Orientation.signs box30327_8_gram0_run0 0 0 0 5 (114671920349500) true = box30327_8_gram0_right := by decide +kernel

private def box30327_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_8_gram0_left.bind (run row30327Orientation.signs 2 0x31202150))).map Grid.toRows)
private def box30327_8_gram1_run0 : Option (Grid 12) := box30327_8_gram1_run0Rows.map Grid.ofRows
private theorem box30327_8_gram1_run0_eq : (box30327_8_gram0_left.bind (run row30327Orientation.signs 2 0x31202150)) = box30327_8_gram1_run0 := by decide +kernel

private theorem box30327_8_gram1_run : box30327_8_gram0_left.bind (run row30327Orientation.signs 2 0x31202150) = box30327_8_gram1_run0 :=
  box30327_8_gram1_run0_eq

private def box30327_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_8_gram1_run0 0 0 0 8 (114671920349500) false).map Grid.toRows)
private def box30327_8_gram1_left : Option (Grid 12) := box30327_8_gram1_leftRows.map Grid.ofRows
private theorem box30327_8_gram1_left_eq : splitChild? row30327Orientation.signs box30327_8_gram1_run0 0 0 0 8 (114671920349500) false = box30327_8_gram1_left := by decide +kernel

private def box30327_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_8_gram1_run0 0 0 0 8 (114671920349500) true).map Grid.toRows)
private def box30327_8_gram1_right : Option (Grid 12) := box30327_8_gram1_rightRows.map Grid.ofRows
private theorem box30327_8_gram1_right_eq : splitChild? row30327Orientation.signs box30327_8_gram1_run0 0 0 0 8 (114671920349500) true = box30327_8_gram1_right := by decide +kernel

private def box30327_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_8_gram1_left.bind (run row30327Orientation.signs 15 0x8021218081308120312032a8a3b580535082823053203210318081208210))).map Grid.toRows)
private def box30327_8_gram2_run0 : Option (Grid 12) := box30327_8_gram2_run0Rows.map Grid.ofRows
private theorem box30327_8_gram2_run0_eq : (box30327_8_gram1_left.bind (run row30327Orientation.signs 15 0x8021218081308120312032a8a3b580535082823053203210318081208210)) = box30327_8_gram2_run0 := by decide +kernel

private theorem box30327_8_gram2_run : box30327_8_gram1_left.bind (run row30327Orientation.signs 15 0x8021218081308120312032a8a3b580535082823053203210318081208210) = box30327_8_gram2_run0 :=
  box30327_8_gram2_run0_eq

def box30327_8_gram2 : Tree 12 := .close 15 0x8021218081308120312032a8a3b580535082823053203210318081208210
private theorem box30327_8_gram2_checked : box30327_8_gram2.checkToFrom row30327Orientation.signs (fun _ => false) box30327_8_gram1_left = true :=
  Tree.checkToFrom_close_eq box30327_8_gram2_run (by decide +kernel)

private theorem box30327_8_gram3_run : box30327_8_gram1_right.bind (run row30327Orientation.signs 0 0x0) = box30327_8_gram1_right :=
  run_from_zero row30327Orientation.signs 0 box30327_8_gram1_right

private def box30327_8_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_8_gram1_right 0 0 0 5 (68451477373796) false).map Grid.toRows)
private def box30327_8_gram3_left : Option (Grid 12) := box30327_8_gram3_leftRows.map Grid.ofRows
private theorem box30327_8_gram3_left_eq : splitChild? row30327Orientation.signs box30327_8_gram1_right 0 0 0 5 (68451477373796) false = box30327_8_gram3_left := by decide +kernel

private def box30327_8_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_8_gram1_right 0 0 0 5 (68451477373796) true).map Grid.toRows)
private def box30327_8_gram3_right : Option (Grid 12) := box30327_8_gram3_rightRows.map Grid.ofRows
private theorem box30327_8_gram3_right_eq : splitChild? row30327Orientation.signs box30327_8_gram1_right 0 0 0 5 (68451477373796) true = box30327_8_gram3_right := by decide +kernel

private def box30327_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_8_gram3_left.bind (run row30327Orientation.signs 5 0x85305320321050212150))).map Grid.toRows)
private def box30327_8_gram4_run0 : Option (Grid 12) := box30327_8_gram4_run0Rows.map Grid.ofRows
private theorem box30327_8_gram4_run0_eq : (box30327_8_gram3_left.bind (run row30327Orientation.signs 5 0x85305320321050212150)) = box30327_8_gram4_run0 := by decide +kernel

private theorem box30327_8_gram4_run : box30327_8_gram3_left.bind (run row30327Orientation.signs 5 0x85305320321050212150) = box30327_8_gram4_run0 :=
  box30327_8_gram4_run0_eq

def box30327_8_gram4 : Tree 12 := .close 5 0x85305320321050212150
private theorem box30327_8_gram4_checked : box30327_8_gram4.checkToFrom row30327Orientation.signs (fun _ => false) box30327_8_gram3_left = true :=
  Tree.checkToFrom_close_eq box30327_8_gram4_run (by decide +kernel)

private def box30327_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_8_gram3_right.bind (run row30327Orientation.signs 1 0x3210))).map Grid.toRows)
private def box30327_8_gram5_run0 : Option (Grid 12) := box30327_8_gram5_run0Rows.map Grid.ofRows
private theorem box30327_8_gram5_run0_eq : (box30327_8_gram3_right.bind (run row30327Orientation.signs 1 0x3210)) = box30327_8_gram5_run0 := by decide +kernel

private theorem box30327_8_gram5_run : box30327_8_gram3_right.bind (run row30327Orientation.signs 1 0x3210) = box30327_8_gram5_run0 :=
  box30327_8_gram5_run0_eq

private def box30327_8_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_8_gram5_run0 0 0 0 8 (160892363325204) false).map Grid.toRows)
private def box30327_8_gram5_left : Option (Grid 12) := box30327_8_gram5_leftRows.map Grid.ofRows
private theorem box30327_8_gram5_left_eq : splitChild? row30327Orientation.signs box30327_8_gram5_run0 0 0 0 8 (160892363325204) false = box30327_8_gram5_left := by decide +kernel

private def box30327_8_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_8_gram5_run0 0 0 0 8 (160892363325204) true).map Grid.toRows)
private def box30327_8_gram5_right : Option (Grid 12) := box30327_8_gram5_rightRows.map Grid.ofRows
private theorem box30327_8_gram5_right_eq : splitChild? row30327Orientation.signs box30327_8_gram5_run0 0 0 0 8 (160892363325204) true = box30327_8_gram5_right := by decide +kernel

private def box30327_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_8_gram5_left.bind (run row30327Orientation.signs 9 0x503232515380318081505083805353103180))).map Grid.toRows)
private def box30327_8_gram6_run0 : Option (Grid 12) := box30327_8_gram6_run0Rows.map Grid.ofRows
private theorem box30327_8_gram6_run0_eq : (box30327_8_gram5_left.bind (run row30327Orientation.signs 9 0x503232515380318081505083805353103180)) = box30327_8_gram6_run0 := by decide +kernel

private theorem box30327_8_gram6_run : box30327_8_gram5_left.bind (run row30327Orientation.signs 9 0x503232515380318081505083805353103180) = box30327_8_gram6_run0 :=
  box30327_8_gram6_run0_eq

def box30327_8_gram6 : Tree 12 := .close 9 0x503232515380318081505083805353103180
private theorem box30327_8_gram6_checked : box30327_8_gram6.checkToFrom row30327Orientation.signs (fun _ => false) box30327_8_gram5_left = true :=
  Tree.checkToFrom_close_eq box30327_8_gram6_run (by decide +kernel)

private def box30327_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_8_gram5_right.bind (run row30327Orientation.signs 1 0x8130))).map Grid.toRows)
private def box30327_8_gram7_run0 : Option (Grid 12) := box30327_8_gram7_run0Rows.map Grid.ofRows
private theorem box30327_8_gram7_run0_eq : (box30327_8_gram5_right.bind (run row30327Orientation.signs 1 0x8130)) = box30327_8_gram7_run0 := by decide +kernel

private theorem box30327_8_gram7_run : box30327_8_gram5_right.bind (run row30327Orientation.signs 1 0x8130) = box30327_8_gram7_run0 :=
  box30327_8_gram7_run0_eq

private def box30327_8_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_8_gram7_run0 0 0 0 5 (91561698861648) false).map Grid.toRows)
private def box30327_8_gram7_left : Option (Grid 12) := box30327_8_gram7_leftRows.map Grid.ofRows
private theorem box30327_8_gram7_left_eq : splitChild? row30327Orientation.signs box30327_8_gram7_run0 0 0 0 5 (91561698861648) false = box30327_8_gram7_left := by decide +kernel

private def box30327_8_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_8_gram7_run0 0 0 0 5 (91561698861648) true).map Grid.toRows)
private def box30327_8_gram7_right : Option (Grid 12) := box30327_8_gram7_rightRows.map Grid.ofRows
private theorem box30327_8_gram7_right_eq : splitChild? row30327Orientation.signs box30327_8_gram7_run0 0 0 0 5 (91561698861648) true = box30327_8_gram7_right := by decide +kernel

private def box30327_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_8_gram7_left.bind (run row30327Orientation.signs 11 0x50323251538031808130805353203210312032102150))).map Grid.toRows)
private def box30327_8_gram8_run0 : Option (Grid 12) := box30327_8_gram8_run0Rows.map Grid.ofRows
private theorem box30327_8_gram8_run0_eq : (box30327_8_gram7_left.bind (run row30327Orientation.signs 11 0x50323251538031808130805353203210312032102150)) = box30327_8_gram8_run0 := by decide +kernel

private theorem box30327_8_gram8_run : box30327_8_gram7_left.bind (run row30327Orientation.signs 11 0x50323251538031808130805353203210312032102150) = box30327_8_gram8_run0 :=
  box30327_8_gram8_run0_eq

def box30327_8_gram8 : Tree 12 := .close 11 0x50323251538031808130805353203210312032102150
private theorem box30327_8_gram8_checked : box30327_8_gram8.checkToFrom row30327Orientation.signs (fun _ => false) box30327_8_gram7_left = true :=
  Tree.checkToFrom_close_eq box30327_8_gram8_run (by decide +kernel)

private def box30327_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_8_gram7_right.bind (run row30327Orientation.signs 3 0x532032102150))).map Grid.toRows)
private def box30327_8_gram9_run0 : Option (Grid 12) := box30327_8_gram9_run0Rows.map Grid.ofRows
private theorem box30327_8_gram9_run0_eq : (box30327_8_gram7_right.bind (run row30327Orientation.signs 3 0x532032102150)) = box30327_8_gram9_run0 := by decide +kernel

private theorem box30327_8_gram9_run : box30327_8_gram7_right.bind (run row30327Orientation.signs 3 0x532032102150) = box30327_8_gram9_run0 :=
  box30327_8_gram9_run0_eq

private def box30327_8_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_8_gram9_run0 0 0 0 8 (184002584813056) false).map Grid.toRows)
private def box30327_8_gram9_left : Option (Grid 12) := box30327_8_gram9_leftRows.map Grid.ofRows
private theorem box30327_8_gram9_left_eq : splitChild? row30327Orientation.signs box30327_8_gram9_run0 0 0 0 8 (184002584813056) false = box30327_8_gram9_left := by decide +kernel

private def box30327_8_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_8_gram9_run0 0 0 0 8 (184002584813056) true).map Grid.toRows)
private def box30327_8_gram9_right : Option (Grid 12) := box30327_8_gram9_rightRows.map Grid.ofRows
private theorem box30327_8_gram9_right_eq : splitChild? row30327Orientation.signs box30327_8_gram9_run0 0 0 0 8 (184002584813056) true = box30327_8_gram9_right := by decide +kernel

private def box30327_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_8_gram9_left.bind (run row30327Orientation.signs 4 0x3251538031808150))).map Grid.toRows)
private def box30327_8_gram10_run0 : Option (Grid 12) := box30327_8_gram10_run0Rows.map Grid.ofRows
private theorem box30327_8_gram10_run0_eq : (box30327_8_gram9_left.bind (run row30327Orientation.signs 4 0x3251538031808150)) = box30327_8_gram10_run0 := by decide +kernel

private theorem box30327_8_gram10_run : box30327_8_gram9_left.bind (run row30327Orientation.signs 4 0x3251538031808150) = box30327_8_gram10_run0 :=
  box30327_8_gram10_run0_eq

def box30327_8_gram10 : Tree 12 := .close 4 0x3251538031808150
private theorem box30327_8_gram10_checked : box30327_8_gram10.checkToFrom row30327Orientation.signs (fun _ => false) box30327_8_gram9_left = true :=
  Tree.checkToFrom_close_eq box30327_8_gram10_run (by decide +kernel)

private def box30327_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_8_gram9_right.bind (run row30327Orientation.signs 6 0x308580535380531031808130))).map Grid.toRows)
private def box30327_8_gram11_run0 : Option (Grid 12) := box30327_8_gram11_run0Rows.map Grid.ofRows
private theorem box30327_8_gram11_run0_eq : (box30327_8_gram9_right.bind (run row30327Orientation.signs 6 0x308580535380531031808130)) = box30327_8_gram11_run0 := by decide +kernel

private theorem box30327_8_gram11_run : box30327_8_gram9_right.bind (run row30327Orientation.signs 6 0x308580535380531031808130) = box30327_8_gram11_run0 :=
  box30327_8_gram11_run0_eq

def box30327_8_gram11 : Tree 12 := .close 6 0x308580535380531031808130
private theorem box30327_8_gram11_checked : box30327_8_gram11.checkToFrom row30327Orientation.signs (fun _ => false) box30327_8_gram9_right = true :=
  Tree.checkToFrom_close_eq box30327_8_gram11_run (by decide +kernel)

def box30327_8_gram9 : Tree 12 := .split 3 0x532032102150 0 8 (184002584813056) box30327_8_gram10 box30327_8_gram11
private theorem box30327_8_gram9_checked : box30327_8_gram9.checkToFrom row30327Orientation.signs (fun _ => false) box30327_8_gram7_right = true :=
  Tree.checkToFrom_split_eq box30327_8_gram9_run box30327_8_gram9_left_eq box30327_8_gram9_right_eq box30327_8_gram10_checked box30327_8_gram11_checked

def box30327_8_gram7 : Tree 12 := .split 1 0x8130 0 5 (91561698861648) box30327_8_gram8 box30327_8_gram9
private theorem box30327_8_gram7_checked : box30327_8_gram7.checkToFrom row30327Orientation.signs (fun _ => false) box30327_8_gram5_right = true :=
  Tree.checkToFrom_split_eq box30327_8_gram7_run box30327_8_gram7_left_eq box30327_8_gram7_right_eq box30327_8_gram8_checked box30327_8_gram9_checked

def box30327_8_gram5 : Tree 12 := .split 1 0x3210 0 8 (160892363325204) box30327_8_gram6 box30327_8_gram7
private theorem box30327_8_gram5_checked : box30327_8_gram5.checkToFrom row30327Orientation.signs (fun _ => false) box30327_8_gram3_right = true :=
  Tree.checkToFrom_split_eq box30327_8_gram5_run box30327_8_gram5_left_eq box30327_8_gram5_right_eq box30327_8_gram6_checked box30327_8_gram7_checked

def box30327_8_gram3 : Tree 12 := .split 0 0x0 0 5 (68451477373796) box30327_8_gram4 box30327_8_gram5
private theorem box30327_8_gram3_checked : box30327_8_gram3.checkToFrom row30327Orientation.signs (fun _ => false) box30327_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box30327_8_gram3_run box30327_8_gram3_left_eq box30327_8_gram3_right_eq box30327_8_gram4_checked box30327_8_gram5_checked

def box30327_8_gram1 : Tree 12 := .split 2 0x31202150 0 8 (114671920349500) box30327_8_gram2 box30327_8_gram3
private theorem box30327_8_gram1_checked : box30327_8_gram1.checkToFrom row30327Orientation.signs (fun _ => false) box30327_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box30327_8_gram1_run box30327_8_gram1_left_eq box30327_8_gram1_right_eq box30327_8_gram2_checked box30327_8_gram3_checked

private def box30327_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_8_gram0_right.bind (run row30327Orientation.signs 1 0x4051))).map Grid.toRows)
private def box30327_8_gram12_run0 : Option (Grid 12) := box30327_8_gram12_run0Rows.map Grid.ofRows
private theorem box30327_8_gram12_run0_eq : (box30327_8_gram0_right.bind (run row30327Orientation.signs 1 0x4051)) = box30327_8_gram12_run0 := by decide +kernel

private theorem box30327_8_gram12_run : box30327_8_gram0_right.bind (run row30327Orientation.signs 1 0x4051) = box30327_8_gram12_run0 :=
  box30327_8_gram12_run0_eq

private def box30327_8_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_8_gram12_run0 0 0 0 8 (114671920349500) false).map Grid.toRows)
private def box30327_8_gram12_left : Option (Grid 12) := box30327_8_gram12_leftRows.map Grid.ofRows
private theorem box30327_8_gram12_left_eq : splitChild? row30327Orientation.signs box30327_8_gram12_run0 0 0 0 8 (114671920349500) false = box30327_8_gram12_left := by decide +kernel

private def box30327_8_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_8_gram12_run0 0 0 0 8 (114671920349500) true).map Grid.toRows)
private def box30327_8_gram12_right : Option (Grid 12) := box30327_8_gram12_rightRows.map Grid.ofRows
private theorem box30327_8_gram12_right_eq : splitChild? row30327Orientation.signs box30327_8_gram12_run0 0 0 0 8 (114671920349500) true = box30327_8_gram12_right := by decide +kernel

private theorem box30327_8_gram13_run : box30327_8_gram12_left.bind (run row30327Orientation.signs 0 0x0) = box30327_8_gram12_left :=
  run_from_zero row30327Orientation.signs 0 box30327_8_gram12_left

private def box30327_8_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_8_gram12_left 0 0 0 5 (160892363325204) false).map Grid.toRows)
private def box30327_8_gram13_left : Option (Grid 12) := box30327_8_gram13_leftRows.map Grid.ofRows
private theorem box30327_8_gram13_left_eq : splitChild? row30327Orientation.signs box30327_8_gram12_left 0 0 0 5 (160892363325204) false = box30327_8_gram13_left := by decide +kernel

private def box30327_8_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_8_gram12_left 0 0 0 5 (160892363325204) true).map Grid.toRows)
private def box30327_8_gram13_right : Option (Grid 12) := box30327_8_gram13_rightRows.map Grid.ofRows
private theorem box30327_8_gram13_right_eq : splitChild? row30327Orientation.signs box30327_8_gram12_left 0 0 0 5 (160892363325204) true = box30327_8_gram13_right := by decide +kernel

private def box30327_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_8_gram13_left.bind (run row30327Orientation.signs 3 0x508282102150))).map Grid.toRows)
private def box30327_8_gram14_run0 : Option (Grid 12) := box30327_8_gram14_run0Rows.map Grid.ofRows
private theorem box30327_8_gram14_run0_eq : (box30327_8_gram13_left.bind (run row30327Orientation.signs 3 0x508282102150)) = box30327_8_gram14_run0 := by decide +kernel

private theorem box30327_8_gram14_run : box30327_8_gram13_left.bind (run row30327Orientation.signs 3 0x508282102150) = box30327_8_gram14_run0 :=
  box30327_8_gram14_run0_eq

def box30327_8_gram14 : Tree 12 := .close 3 0x508282102150
private theorem box30327_8_gram14_checked : box30327_8_gram14.checkToFrom row30327Orientation.signs (fun _ => false) box30327_8_gram13_left = true :=
  Tree.checkToFrom_close_eq box30327_8_gram14_run (by decide +kernel)

private def box30327_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_8_gram13_right.bind (run row30327Orientation.signs 2 0x60522150))).map Grid.toRows)
private def box30327_8_gram15_run0 : Option (Grid 12) := box30327_8_gram15_run0Rows.map Grid.ofRows
private theorem box30327_8_gram15_run0_eq : (box30327_8_gram13_right.bind (run row30327Orientation.signs 2 0x60522150)) = box30327_8_gram15_run0 := by decide +kernel

private theorem box30327_8_gram15_run : box30327_8_gram13_right.bind (run row30327Orientation.signs 2 0x60522150) = box30327_8_gram15_run0 :=
  box30327_8_gram15_run0_eq

private def box30327_8_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_8_gram15_run0 0 0 0 8 (68451477373796) false).map Grid.toRows)
private def box30327_8_gram15_left : Option (Grid 12) := box30327_8_gram15_leftRows.map Grid.ofRows
private theorem box30327_8_gram15_left_eq : splitChild? row30327Orientation.signs box30327_8_gram15_run0 0 0 0 8 (68451477373796) false = box30327_8_gram15_left := by decide +kernel

private def box30327_8_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_8_gram15_run0 0 0 0 8 (68451477373796) true).map Grid.toRows)
private def box30327_8_gram15_right : Option (Grid 12) := box30327_8_gram15_rightRows.map Grid.ofRows
private theorem box30327_8_gram15_right_eq : splitChild? row30327Orientation.signs box30327_8_gram15_run0 0 0 0 8 (68451477373796) true = box30327_8_gram15_right := by decide +kernel

private def box30327_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_8_gram15_left.bind (run row30327Orientation.signs 2 0x85208210))).map Grid.toRows)
private def box30327_8_gram16_run0 : Option (Grid 12) := box30327_8_gram16_run0Rows.map Grid.ofRows
private theorem box30327_8_gram16_run0_eq : (box30327_8_gram15_left.bind (run row30327Orientation.signs 2 0x85208210)) = box30327_8_gram16_run0 := by decide +kernel

private theorem box30327_8_gram16_run : box30327_8_gram15_left.bind (run row30327Orientation.signs 2 0x85208210) = box30327_8_gram16_run0 :=
  box30327_8_gram16_run0_eq

def box30327_8_gram16 : Tree 12 := .close 2 0x85208210
private theorem box30327_8_gram16_checked : box30327_8_gram16.checkToFrom row30327Orientation.signs (fun _ => false) box30327_8_gram15_left = true :=
  Tree.checkToFrom_close_eq box30327_8_gram16_run (by decide +kernel)

private def box30327_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_8_gram15_right.bind (run row30327Orientation.signs 1 0x8210))).map Grid.toRows)
private def box30327_8_gram17_run0 : Option (Grid 12) := box30327_8_gram17_run0Rows.map Grid.ofRows
private theorem box30327_8_gram17_run0_eq : (box30327_8_gram15_right.bind (run row30327Orientation.signs 1 0x8210)) = box30327_8_gram17_run0 := by decide +kernel

private theorem box30327_8_gram17_run : box30327_8_gram15_right.bind (run row30327Orientation.signs 1 0x8210) = box30327_8_gram17_run0 :=
  box30327_8_gram17_run0_eq

private def box30327_8_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_8_gram17_run0 0 0 0 5 (184002584813056) false).map Grid.toRows)
private def box30327_8_gram17_left : Option (Grid 12) := box30327_8_gram17_leftRows.map Grid.ofRows
private theorem box30327_8_gram17_left_eq : splitChild? row30327Orientation.signs box30327_8_gram17_run0 0 0 0 5 (184002584813056) false = box30327_8_gram17_left := by decide +kernel

private def box30327_8_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_8_gram17_run0 0 0 0 5 (184002584813056) true).map Grid.toRows)
private def box30327_8_gram17_right : Option (Grid 12) := box30327_8_gram17_rightRows.map Grid.ofRows
private theorem box30327_8_gram17_right_eq : splitChild? row30327Orientation.signs box30327_8_gram17_run0 0 0 0 5 (184002584813056) true = box30327_8_gram17_right := by decide +kernel

private def box30327_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_8_gram17_left.bind (run row30327Orientation.signs 2 0x80528250))).map Grid.toRows)
private def box30327_8_gram18_run0 : Option (Grid 12) := box30327_8_gram18_run0Rows.map Grid.ofRows
private theorem box30327_8_gram18_run0_eq : (box30327_8_gram17_left.bind (run row30327Orientation.signs 2 0x80528250)) = box30327_8_gram18_run0 := by decide +kernel

private theorem box30327_8_gram18_run : box30327_8_gram17_left.bind (run row30327Orientation.signs 2 0x80528250) = box30327_8_gram18_run0 :=
  box30327_8_gram18_run0_eq

def box30327_8_gram18 : Tree 12 := .close 2 0x80528250
private theorem box30327_8_gram18_checked : box30327_8_gram18.checkToFrom row30327Orientation.signs (fun _ => false) box30327_8_gram17_left = true :=
  Tree.checkToFrom_close_eq box30327_8_gram18_run (by decide +kernel)

private def box30327_8_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_8_gram17_right.bind (run row30327Orientation.signs 32 0x50415420421040a2a0514051541042a6a2b5b28564a240a2a152a05140512180541082104210b2a840a2a1528142a05121808210421042a640a6a1852185a08564a2a1528152605242514051815021506520))).map Grid.toRows)
private def box30327_8_gram19_run0 : Option (Grid 12) := box30327_8_gram19_run0Rows.map Grid.ofRows
private theorem box30327_8_gram19_run0_eq : (box30327_8_gram17_right.bind (run row30327Orientation.signs 32 0x50415420421040a2a0514051541042a6a2b5b28564a240a2a152a05140512180541082104210b2a840a2a1528142a05121808210421042a640a6a1852185a08564a2a1528152605242514051815021506520)) = box30327_8_gram19_run0 := by decide +kernel

private def box30327_8_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_8_gram19_run0.bind (run row30327Orientation.signs 9 0x50415420421040a2a0514051541042a6a2b5))).map Grid.toRows)
private def box30327_8_gram19_run32 : Option (Grid 12) := box30327_8_gram19_run32Rows.map Grid.ofRows
private theorem box30327_8_gram19_run32_eq : (box30327_8_gram19_run0.bind (run row30327Orientation.signs 9 0x50415420421040a2a0514051541042a6a2b5)) = box30327_8_gram19_run32 := by decide +kernel

private theorem box30327_8_gram19_run : box30327_8_gram17_right.bind (run row30327Orientation.signs 41 0x50415420421040a2a0514051541042a6a2b5b28564a240a2a152a05140512180541082104210b2a840a2a1528142a05121808210421042a640a6a1852185a08564a2a1528152605242514051815021506520) = box30327_8_gram19_run32 :=
  run_from_eq row30327Orientation.signs 32 9 0x50415420421040a2a0514051541042a6a2b5b28564a240a2a152a05140512180541082104210b2a840a2a1528142a05121808210421042a640a6a1852185a08564a2a1528152605242514051815021506520 box30327_8_gram19_run0_eq (box30327_8_gram19_run32_eq)

def box30327_8_gram19 : Tree 12 := .close 41 0x50415420421040a2a0514051541042a6a2b5b28564a240a2a152a05140512180541082104210b2a840a2a1528142a05121808210421042a640a6a1852185a08564a2a1528152605242514051815021506520
private theorem box30327_8_gram19_checked : box30327_8_gram19.checkToFrom row30327Orientation.signs (fun _ => false) box30327_8_gram17_right = true :=
  Tree.checkToFrom_close_eq box30327_8_gram19_run (by decide +kernel)

def box30327_8_gram17 : Tree 12 := .split 1 0x8210 0 5 (184002584813056) box30327_8_gram18 box30327_8_gram19
private theorem box30327_8_gram17_checked : box30327_8_gram17.checkToFrom row30327Orientation.signs (fun _ => false) box30327_8_gram15_right = true :=
  Tree.checkToFrom_split_eq box30327_8_gram17_run box30327_8_gram17_left_eq box30327_8_gram17_right_eq box30327_8_gram18_checked box30327_8_gram19_checked

def box30327_8_gram15 : Tree 12 := .split 2 0x60522150 0 8 (68451477373796) box30327_8_gram16 box30327_8_gram17
private theorem box30327_8_gram15_checked : box30327_8_gram15.checkToFrom row30327Orientation.signs (fun _ => false) box30327_8_gram13_right = true :=
  Tree.checkToFrom_split_eq box30327_8_gram15_run box30327_8_gram15_left_eq box30327_8_gram15_right_eq box30327_8_gram16_checked box30327_8_gram17_checked

def box30327_8_gram13 : Tree 12 := .split 0 0x0 0 5 (160892363325204) box30327_8_gram14 box30327_8_gram15
private theorem box30327_8_gram13_checked : box30327_8_gram13.checkToFrom row30327Orientation.signs (fun _ => false) box30327_8_gram12_left = true :=
  Tree.checkToFrom_split_eq box30327_8_gram13_run box30327_8_gram13_left_eq box30327_8_gram13_right_eq box30327_8_gram14_checked box30327_8_gram15_checked

private theorem box30327_8_gram20_run : box30327_8_gram12_right.bind (run row30327Orientation.signs 0 0x0) = box30327_8_gram12_right :=
  run_from_zero row30327Orientation.signs 0 box30327_8_gram12_right

private def box30327_8_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_8_gram12_right 0 0 0 5 (160892363325204) false).map Grid.toRows)
private def box30327_8_gram20_left : Option (Grid 12) := box30327_8_gram20_leftRows.map Grid.ofRows
private theorem box30327_8_gram20_left_eq : splitChild? row30327Orientation.signs box30327_8_gram12_right 0 0 0 5 (160892363325204) false = box30327_8_gram20_left := by decide +kernel

private def box30327_8_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_8_gram12_right 0 0 0 5 (160892363325204) true).map Grid.toRows)
private def box30327_8_gram20_right : Option (Grid 12) := box30327_8_gram20_rightRows.map Grid.ofRows
private theorem box30327_8_gram20_right_eq : splitChild? row30327Orientation.signs box30327_8_gram12_right 0 0 0 5 (160892363325204) true = box30327_8_gram20_right := by decide +kernel

private def box30327_8_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_8_gram20_left.bind (run row30327Orientation.signs 1 0x6052))).map Grid.toRows)
private def box30327_8_gram21_run0 : Option (Grid 12) := box30327_8_gram21_run0Rows.map Grid.ofRows
private theorem box30327_8_gram21_run0_eq : (box30327_8_gram20_left.bind (run row30327Orientation.signs 1 0x6052)) = box30327_8_gram21_run0 := by decide +kernel

private theorem box30327_8_gram21_run : box30327_8_gram20_left.bind (run row30327Orientation.signs 1 0x6052) = box30327_8_gram21_run0 :=
  box30327_8_gram21_run0_eq

private def box30327_8_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_8_gram21_run0 0 0 0 8 (160892363325204) false).map Grid.toRows)
private def box30327_8_gram21_left : Option (Grid 12) := box30327_8_gram21_leftRows.map Grid.ofRows
private theorem box30327_8_gram21_left_eq : splitChild? row30327Orientation.signs box30327_8_gram21_run0 0 0 0 8 (160892363325204) false = box30327_8_gram21_left := by decide +kernel

private def box30327_8_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_8_gram21_run0 0 0 0 8 (160892363325204) true).map Grid.toRows)
private def box30327_8_gram21_right : Option (Grid 12) := box30327_8_gram21_rightRows.map Grid.ofRows
private theorem box30327_8_gram21_right_eq : splitChild? row30327Orientation.signs box30327_8_gram21_run0 0 0 0 8 (160892363325204) true = box30327_8_gram21_right := by decide +kernel

private theorem box30327_8_gram22_run : box30327_8_gram21_left.bind (run row30327Orientation.signs 0 0x0) = box30327_8_gram21_left :=
  run_from_zero row30327Orientation.signs 0 box30327_8_gram21_left

private def box30327_8_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_8_gram21_left 0 0 0 5 (137782141837352) false).map Grid.toRows)
private def box30327_8_gram22_left : Option (Grid 12) := box30327_8_gram22_leftRows.map Grid.ofRows
private theorem box30327_8_gram22_left_eq : splitChild? row30327Orientation.signs box30327_8_gram21_left 0 0 0 5 (137782141837352) false = box30327_8_gram22_left := by decide +kernel

private def box30327_8_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_8_gram21_left 0 0 0 5 (137782141837352) true).map Grid.toRows)
private def box30327_8_gram22_right : Option (Grid 12) := box30327_8_gram22_rightRows.map Grid.ofRows
private theorem box30327_8_gram22_right_eq : splitChild? row30327Orientation.signs box30327_8_gram21_left 0 0 0 5 (137782141837352) true = box30327_8_gram22_right := by decide +kernel

private def box30327_8_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_8_gram22_left.bind (run row30327Orientation.signs 8 0x85208210508281528052825082102150))).map Grid.toRows)
private def box30327_8_gram23_run0 : Option (Grid 12) := box30327_8_gram23_run0Rows.map Grid.ofRows
private theorem box30327_8_gram23_run0_eq : (box30327_8_gram22_left.bind (run row30327Orientation.signs 8 0x85208210508281528052825082102150)) = box30327_8_gram23_run0 := by decide +kernel

private theorem box30327_8_gram23_run : box30327_8_gram22_left.bind (run row30327Orientation.signs 8 0x85208210508281528052825082102150) = box30327_8_gram23_run0 :=
  box30327_8_gram23_run0_eq

def box30327_8_gram23 : Tree 12 := .close 8 0x85208210508281528052825082102150
private theorem box30327_8_gram23_checked : box30327_8_gram23.checkToFrom row30327Orientation.signs (fun _ => false) box30327_8_gram22_left = true :=
  Tree.checkToFrom_close_eq box30327_8_gram23_run (by decide +kernel)

private def box30327_8_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_8_gram22_right.bind (run row30327Orientation.signs 32 0xa0767694a08364a260a2a482a6b076b0b7a074a042a0a380a285b085a08570b3a08360a240a2a482a082b052a0528052a3b13180825081508120421074a940a682b5b2a5a285a08581528052a942b2a182508210421042a640a6a185a08564a24251405181502150))).map Grid.toRows)
private def box30327_8_gram24_run0 : Option (Grid 12) := box30327_8_gram24_run0Rows.map Grid.ofRows
private theorem box30327_8_gram24_run0_eq : (box30327_8_gram22_right.bind (run row30327Orientation.signs 32 0xa0767694a08364a260a2a482a6b076b0b7a074a042a0a380a285b085a08570b3a08360a240a2a482a082b052a0528052a3b13180825081508120421074a940a682b5b2a5a285a08581528052a942b2a182508210421042a640a6a185a08564a24251405181502150)) = box30327_8_gram24_run0 := by decide +kernel

private def box30327_8_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_8_gram24_run0.bind (run row30327Orientation.signs 20 0xa0767694a08364a260a2a482a6b076b0b7a074a042a0a380a285b085a08570b3a08360a240a2a482))).map Grid.toRows)
private def box30327_8_gram24_run32 : Option (Grid 12) := box30327_8_gram24_run32Rows.map Grid.ofRows
private theorem box30327_8_gram24_run32_eq : (box30327_8_gram24_run0.bind (run row30327Orientation.signs 20 0xa0767694a08364a260a2a482a6b076b0b7a074a042a0a380a285b085a08570b3a08360a240a2a482)) = box30327_8_gram24_run32 := by decide +kernel

private theorem box30327_8_gram24_run : box30327_8_gram22_right.bind (run row30327Orientation.signs 52 0xa0767694a08364a260a2a482a6b076b0b7a074a042a0a380a285b085a08570b3a08360a240a2a482a082b052a0528052a3b13180825081508120421074a940a682b5b2a5a285a08581528052a942b2a182508210421042a640a6a185a08564a24251405181502150) = box30327_8_gram24_run32 :=
  run_from_eq row30327Orientation.signs 32 20 0xa0767694a08364a260a2a482a6b076b0b7a074a042a0a380a285b085a08570b3a08360a240a2a482a082b052a0528052a3b13180825081508120421074a940a682b5b2a5a285a08581528052a942b2a182508210421042a640a6a185a08564a24251405181502150 box30327_8_gram24_run0_eq (box30327_8_gram24_run32_eq)

def box30327_8_gram24 : Tree 12 := .close 52 0xa0767694a08364a260a2a482a6b076b0b7a074a042a0a380a285b085a08570b3a08360a240a2a482a082b052a0528052a3b13180825081508120421074a940a682b5b2a5a285a08581528052a942b2a182508210421042a640a6a185a08564a24251405181502150
private theorem box30327_8_gram24_checked : box30327_8_gram24.checkToFrom row30327Orientation.signs (fun _ => false) box30327_8_gram22_right = true :=
  Tree.checkToFrom_close_eq box30327_8_gram24_run (by decide +kernel)

def box30327_8_gram22 : Tree 12 := .split 0 0x0 0 5 (137782141837352) box30327_8_gram23 box30327_8_gram24
private theorem box30327_8_gram22_checked : box30327_8_gram22.checkToFrom row30327Orientation.signs (fun _ => false) box30327_8_gram21_left = true :=
  Tree.checkToFrom_split_eq box30327_8_gram22_run box30327_8_gram22_left_eq box30327_8_gram22_right_eq box30327_8_gram23_checked box30327_8_gram24_checked

private def box30327_8_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_8_gram21_right.bind (run row30327Orientation.signs 1 0x3180))).map Grid.toRows)
private def box30327_8_gram25_run0 : Option (Grid 12) := box30327_8_gram25_run0Rows.map Grid.ofRows
private theorem box30327_8_gram25_run0_eq : (box30327_8_gram21_right.bind (run row30327Orientation.signs 1 0x3180)) = box30327_8_gram25_run0 := by decide +kernel

private theorem box30327_8_gram25_run : box30327_8_gram21_right.bind (run row30327Orientation.signs 1 0x3180) = box30327_8_gram25_run0 :=
  box30327_8_gram25_run0_eq

private def box30327_8_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_8_gram25_run0 0 0 0 5 (137782141837352) false).map Grid.toRows)
private def box30327_8_gram25_left : Option (Grid 12) := box30327_8_gram25_leftRows.map Grid.ofRows
private theorem box30327_8_gram25_left_eq : splitChild? row30327Orientation.signs box30327_8_gram25_run0 0 0 0 5 (137782141837352) false = box30327_8_gram25_left := by decide +kernel

private def box30327_8_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_8_gram25_run0 0 0 0 5 (137782141837352) true).map Grid.toRows)
private def box30327_8_gram25_right : Option (Grid 12) := box30327_8_gram25_rightRows.map Grid.ofRows
private theorem box30327_8_gram25_right_eq : splitChild? row30327Orientation.signs box30327_8_gram25_run0 0 0 0 5 (137782141837352) true = box30327_8_gram25_right := by decide +kernel

private def box30327_8_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_8_gram25_left.bind (run row30327Orientation.signs 2 0x32102150))).map Grid.toRows)
private def box30327_8_gram26_run0 : Option (Grid 12) := box30327_8_gram26_run0Rows.map Grid.ofRows
private theorem box30327_8_gram26_run0_eq : (box30327_8_gram25_left.bind (run row30327Orientation.signs 2 0x32102150)) = box30327_8_gram26_run0 := by decide +kernel

private theorem box30327_8_gram26_run : box30327_8_gram25_left.bind (run row30327Orientation.signs 2 0x32102150) = box30327_8_gram26_run0 :=
  box30327_8_gram26_run0_eq

private def box30327_8_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_8_gram26_run0 0 0 0 8 (184002584813056) false).map Grid.toRows)
private def box30327_8_gram26_left : Option (Grid 12) := box30327_8_gram26_leftRows.map Grid.ofRows
private theorem box30327_8_gram26_left_eq : splitChild? row30327Orientation.signs box30327_8_gram26_run0 0 0 0 8 (184002584813056) false = box30327_8_gram26_left := by decide +kernel

private def box30327_8_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_8_gram26_run0 0 0 0 8 (184002584813056) true).map Grid.toRows)
private def box30327_8_gram26_right : Option (Grid 12) := box30327_8_gram26_rightRows.map Grid.ofRows
private theorem box30327_8_gram26_right_eq : splitChild? row30327Orientation.signs box30327_8_gram26_run0 0 0 0 8 (184002584813056) true = box30327_8_gram26_right := by decide +kernel

private def box30327_8_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_8_gram26_left.bind (run row30327Orientation.signs 9 0x308550838053538053103150531031808150))).map Grid.toRows)
private def box30327_8_gram27_run0 : Option (Grid 12) := box30327_8_gram27_run0Rows.map Grid.ofRows
private theorem box30327_8_gram27_run0_eq : (box30327_8_gram26_left.bind (run row30327Orientation.signs 9 0x308550838053538053103150531031808150)) = box30327_8_gram27_run0 := by decide +kernel

private theorem box30327_8_gram27_run : box30327_8_gram26_left.bind (run row30327Orientation.signs 9 0x308550838053538053103150531031808150) = box30327_8_gram27_run0 :=
  box30327_8_gram27_run0_eq

def box30327_8_gram27 : Tree 12 := .close 9 0x308550838053538053103150531031808150
private theorem box30327_8_gram27_checked : box30327_8_gram27.checkToFrom row30327Orientation.signs (fun _ => false) box30327_8_gram26_left = true :=
  Tree.checkToFrom_close_eq box30327_8_gram27_run (by decide +kernel)

private def box30327_8_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_8_gram26_right.bind (run row30327Orientation.signs 32 0xb3a83250a08332513120a38532858230532032a44210a4b842a6b485a485a3854385405364a2b431543143505320312042104053325154314380315053204385405332515431315053104385b285438031505310821053a842a6a3b581534053543143803150531031505310315053104085b083318081508130))).map Grid.toRows)
private def box30327_8_gram28_run0 : Option (Grid 12) := box30327_8_gram28_run0Rows.map Grid.ofRows
private theorem box30327_8_gram28_run0_eq : (box30327_8_gram26_right.bind (run row30327Orientation.signs 32 0xb3a83250a08332513120a38532858230532032a44210a4b842a6b485a485a3854385405364a2b431543143505320312042104053325154314380315053204385405332515431315053104385b285438031505310821053a842a6a3b581534053543143803150531031505310315053104085b083318081508130)) = box30327_8_gram28_run0 := by decide +kernel

private def box30327_8_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_8_gram28_run0.bind (run row30327Orientation.signs 29 0xb3a83250a08332513120a38532858230532032a44210a4b842a6b485a485a3854385405364a2b431543143505320312042104053325154314380))).map Grid.toRows)
private def box30327_8_gram28_run32 : Option (Grid 12) := box30327_8_gram28_run32Rows.map Grid.ofRows
private theorem box30327_8_gram28_run32_eq : (box30327_8_gram28_run0.bind (run row30327Orientation.signs 29 0xb3a83250a08332513120a38532858230532032a44210a4b842a6b485a485a3854385405364a2b431543143505320312042104053325154314380)) = box30327_8_gram28_run32 := by decide +kernel

private theorem box30327_8_gram28_run : box30327_8_gram26_right.bind (run row30327Orientation.signs 61 0xb3a83250a08332513120a38532858230532032a44210a4b842a6b485a485a3854385405364a2b431543143505320312042104053325154314380315053204385405332515431315053104385b285438031505310821053a842a6a3b581534053543143803150531031505310315053104085b083318081508130) = box30327_8_gram28_run32 :=
  run_from_eq row30327Orientation.signs 32 29 0xb3a83250a08332513120a38532858230532032a44210a4b842a6b485a485a3854385405364a2b431543143505320312042104053325154314380315053204385405332515431315053104385b285438031505310821053a842a6a3b581534053543143803150531031505310315053104085b083318081508130 box30327_8_gram28_run0_eq (box30327_8_gram28_run32_eq)

private def box30327_8_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_8_gram28_run32 0 0 0 5 (126227031093426) false).map Grid.toRows)
private def box30327_8_gram28_left : Option (Grid 12) := box30327_8_gram28_leftRows.map Grid.ofRows
private theorem box30327_8_gram28_left_eq : splitChild? row30327Orientation.signs box30327_8_gram28_run32 0 0 0 5 (126227031093426) false = box30327_8_gram28_left := by decide +kernel

private def box30327_8_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_8_gram28_run32 0 0 0 5 (126227031093426) true).map Grid.toRows)
private def box30327_8_gram28_right : Option (Grid 12) := box30327_8_gram28_rightRows.map Grid.ofRows
private theorem box30327_8_gram28_right_eq : splitChild? row30327Orientation.signs box30327_8_gram28_run32 0 0 0 5 (126227031093426) true = box30327_8_gram28_right := by decide +kernel

private def box30327_8_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_8_gram28_left.bind (run row30327Orientation.signs 31 0x6497749674a5a485769475b364a25431423176a074a0532031204210321074a9b3854085a05470b3b053405360a2a9825431435032502150823053203120))).map Grid.toRows)
private def box30327_8_gram29_run0 : Option (Grid 12) := box30327_8_gram29_run0Rows.map Grid.ofRows
private theorem box30327_8_gram29_run0_eq : (box30327_8_gram28_left.bind (run row30327Orientation.signs 31 0x6497749674a5a485769475b364a25431423176a074a0532031204210321074a9b3854085a05470b3b053405360a2a9825431435032502150823053203120)) = box30327_8_gram29_run0 := by decide +kernel

private theorem box30327_8_gram29_run : box30327_8_gram28_left.bind (run row30327Orientation.signs 31 0x6497749674a5a485769475b364a25431423176a074a0532031204210321074a9b3854085a05470b3b053405360a2a9825431435032502150823053203120) = box30327_8_gram29_run0 :=
  box30327_8_gram29_run0_eq

def box30327_8_gram29 : Tree 12 := .close 31 0x6497749674a5a485769475b364a25431423176a074a0532031204210321074a9b3854085a05470b3b053405360a2a9825431435032502150823053203120
private theorem box30327_8_gram29_checked : box30327_8_gram29.checkToFrom row30327Orientation.signs (fun _ => false) box30327_8_gram28_left = true :=
  Tree.checkToFrom_close_eq box30327_8_gram29_run (by decide +kernel)

private def box30327_8_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_8_gram28_right.bind (run row30327Orientation.signs 32 0x6497749674a5769475b364a2543176a074a0532031204210321074a9a4b8b3a842a6a2b5b485a3854385b285a05470b3b053405364a260a2a982b052425140515431b23132502150823053203120))).map Grid.toRows)
private def box30327_8_gram30_run0 : Option (Grid 12) := box30327_8_gram30_run0Rows.map Grid.ofRows
private theorem box30327_8_gram30_run0_eq : (box30327_8_gram28_right.bind (run row30327Orientation.signs 32 0x6497749674a5769475b364a2543176a074a0532031204210321074a9a4b8b3a842a6a2b5b485a3854385b285a05470b3b053405364a260a2a982b052425140515431b23132502150823053203120)) = box30327_8_gram30_run0 := by decide +kernel

private def box30327_8_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_8_gram30_run0.bind (run row30327Orientation.signs 7 0x6497749674a5769475b364a25431))).map Grid.toRows)
private def box30327_8_gram30_run32 : Option (Grid 12) := box30327_8_gram30_run32Rows.map Grid.ofRows
private theorem box30327_8_gram30_run32_eq : (box30327_8_gram30_run0.bind (run row30327Orientation.signs 7 0x6497749674a5769475b364a25431)) = box30327_8_gram30_run32 := by decide +kernel

private theorem box30327_8_gram30_run : box30327_8_gram28_right.bind (run row30327Orientation.signs 39 0x6497749674a5769475b364a2543176a074a0532031204210321074a9a4b8b3a842a6a2b5b485a3854385b285a05470b3b053405364a260a2a982b052425140515431b23132502150823053203120) = box30327_8_gram30_run32 :=
  run_from_eq row30327Orientation.signs 32 7 0x6497749674a5769475b364a2543176a074a0532031204210321074a9a4b8b3a842a6a2b5b485a3854385b285a05470b3b053405364a260a2a982b052425140515431b23132502150823053203120 box30327_8_gram30_run0_eq (box30327_8_gram30_run32_eq)

def box30327_8_gram30 : Tree 12 := .close 39 0x6497749674a5769475b364a2543176a074a0532031204210321074a9a4b8b3a842a6a2b5b485a3854385b285a05470b3b053405364a260a2a982b052425140515431b23132502150823053203120
private theorem box30327_8_gram30_checked : box30327_8_gram30.checkToFrom row30327Orientation.signs (fun _ => false) box30327_8_gram28_right = true :=
  Tree.checkToFrom_close_eq box30327_8_gram30_run (by decide +kernel)

def box30327_8_gram28 : Tree 12 := .split 61 0xb3a83250a08332513120a38532858230532032a44210a4b842a6b485a485a3854385405364a2b431543143505320312042104053325154314380315053204385405332515431315053104385b285438031505310821053a842a6a3b581534053543143803150531031505310315053104085b083318081508130 0 5 (126227031093426) box30327_8_gram29 box30327_8_gram30
private theorem box30327_8_gram28_checked : box30327_8_gram28.checkToFrom row30327Orientation.signs (fun _ => false) box30327_8_gram26_right = true :=
  Tree.checkToFrom_split_eq box30327_8_gram28_run box30327_8_gram28_left_eq box30327_8_gram28_right_eq box30327_8_gram29_checked box30327_8_gram30_checked

def box30327_8_gram26 : Tree 12 := .split 2 0x32102150 0 8 (184002584813056) box30327_8_gram27 box30327_8_gram28
private theorem box30327_8_gram26_checked : box30327_8_gram26.checkToFrom row30327Orientation.signs (fun _ => false) box30327_8_gram25_left = true :=
  Tree.checkToFrom_split_eq box30327_8_gram26_run box30327_8_gram26_left_eq box30327_8_gram26_right_eq box30327_8_gram27_checked box30327_8_gram28_checked

private def box30327_8_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_8_gram25_right.bind (run row30327Orientation.signs 9 0x42a664a25410421040856052405121505310))).map Grid.toRows)
private def box30327_8_gram31_run0 : Option (Grid 12) := box30327_8_gram31_run0Rows.map Grid.ofRows
private theorem box30327_8_gram31_run0_eq : (box30327_8_gram25_right.bind (run row30327Orientation.signs 9 0x42a664a25410421040856052405121505310)) = box30327_8_gram31_run0 := by decide +kernel

private theorem box30327_8_gram31_run : box30327_8_gram25_right.bind (run row30327Orientation.signs 9 0x42a664a25410421040856052405121505310) = box30327_8_gram31_run0 :=
  box30327_8_gram31_run0_eq

private def box30327_8_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_8_gram31_run0 0 0 0 8 (184002584813056) false).map Grid.toRows)
private def box30327_8_gram31_left : Option (Grid 12) := box30327_8_gram31_leftRows.map Grid.ofRows
private theorem box30327_8_gram31_left_eq : splitChild? row30327Orientation.signs box30327_8_gram31_run0 0 0 0 8 (184002584813056) false = box30327_8_gram31_left := by decide +kernel

private def box30327_8_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_8_gram31_run0 0 0 0 8 (184002584813056) true).map Grid.toRows)
private def box30327_8_gram31_right : Option (Grid 12) := box30327_8_gram31_rightRows.map Grid.ofRows
private theorem box30327_8_gram31_right_eq : splitChild? row30327Orientation.signs box30327_8_gram31_run0 0 0 0 8 (184002584813056) true = box30327_8_gram31_right := by decide +kernel

private def box30327_8_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_8_gram31_left.bind (run row30327Orientation.signs 4 0x4385438031808150))).map Grid.toRows)
private def box30327_8_gram32_run0 : Option (Grid 12) := box30327_8_gram32_run0Rows.map Grid.ofRows
private theorem box30327_8_gram32_run0_eq : (box30327_8_gram31_left.bind (run row30327Orientation.signs 4 0x4385438031808150)) = box30327_8_gram32_run0 := by decide +kernel

private theorem box30327_8_gram32_run : box30327_8_gram31_left.bind (run row30327Orientation.signs 4 0x4385438031808150) = box30327_8_gram32_run0 :=
  box30327_8_gram32_run0_eq

private def box30327_8_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_8_gram32_run0 0 0 0 5 (149337252581278) false).map Grid.toRows)
private def box30327_8_gram32_left : Option (Grid 12) := box30327_8_gram32_leftRows.map Grid.ofRows
private theorem box30327_8_gram32_left_eq : splitChild? row30327Orientation.signs box30327_8_gram32_run0 0 0 0 5 (149337252581278) false = box30327_8_gram32_left := by decide +kernel

private def box30327_8_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_8_gram32_run0 0 0 0 5 (149337252581278) true).map Grid.toRows)
private def box30327_8_gram32_right : Option (Grid 12) := box30327_8_gram32_rightRows.map Grid.ofRows
private theorem box30327_8_gram32_right_eq : splitChild? row30327Orientation.signs box30327_8_gram32_run0 0 0 0 5 (149337252581278) true = box30327_8_gram32_right := by decide +kernel

private def box30327_8_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_8_gram32_left.bind (run row30327Orientation.signs 32 0x769464a2a6b076b0b7a074a0421074a9a4b8a2b5a0b5b485b285b08570b3b083a083b0524052a9425431b23182503250315082103210b3a853a8a38543853285a3548254b15381533251b43154315380315021505340))).map Grid.toRows)
private def box30327_8_gram33_run0 : Option (Grid 12) := box30327_8_gram33_run0Rows.map Grid.ofRows
private theorem box30327_8_gram33_run0_eq : (box30327_8_gram32_left.bind (run row30327Orientation.signs 32 0x769464a2a6b076b0b7a074a0421074a9a4b8a2b5a0b5b485b285b08570b3b083a083b0524052a9425431b23182503250315082103210b3a853a8a38543853285a3548254b15381533251b43154315380315021505340)) = box30327_8_gram33_run0 := by decide +kernel

private def box30327_8_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_8_gram33_run0.bind (run row30327Orientation.signs 11 0x769464a2a6b076b0b7a074a0421074a9a4b8a2b5a0b5))).map Grid.toRows)
private def box30327_8_gram33_run32 : Option (Grid 12) := box30327_8_gram33_run32Rows.map Grid.ofRows
private theorem box30327_8_gram33_run32_eq : (box30327_8_gram33_run0.bind (run row30327Orientation.signs 11 0x769464a2a6b076b0b7a074a0421074a9a4b8a2b5a0b5)) = box30327_8_gram33_run32 := by decide +kernel

private theorem box30327_8_gram33_run : box30327_8_gram32_left.bind (run row30327Orientation.signs 43 0x769464a2a6b076b0b7a074a0421074a9a4b8a2b5a0b5b485b285b08570b3b083a083b0524052a9425431b23182503250315082103210b3a853a8a38543853285a3548254b15381533251b43154315380315021505340) = box30327_8_gram33_run32 :=
  run_from_eq row30327Orientation.signs 32 11 0x769464a2a6b076b0b7a074a0421074a9a4b8a2b5a0b5b485b285b08570b3b083a083b0524052a9425431b23182503250315082103210b3a853a8a38543853285a3548254b15381533251b43154315380315021505340 box30327_8_gram33_run0_eq (box30327_8_gram33_run32_eq)

def box30327_8_gram33 : Tree 12 := .close 43 0x769464a2a6b076b0b7a074a0421074a9a4b8a2b5a0b5b485b285b08570b3b083a083b0524052a9425431b23182503250315082103210b3a853a8a38543853285a3548254b15381533251b43154315380315021505340
private theorem box30327_8_gram33_checked : box30327_8_gram33.checkToFrom row30327Orientation.signs (fun _ => false) box30327_8_gram32_left = true :=
  Tree.checkToFrom_close_eq box30327_8_gram33_run (by decide +kernel)

private def box30327_8_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_8_gram32_right.bind (run row30327Orientation.signs 32 0x64977496769464a276a074a0421074a9a4b842a6a2b5b485b285a9648254a05470b364a2b05260524052a94265205410a4b8b2a8b48582544021b4a054104210b085a085408540512150))).map Grid.toRows)
private def box30327_8_gram34_run0 : Option (Grid 12) := box30327_8_gram34_run0Rows.map Grid.ofRows
private theorem box30327_8_gram34_run0_eq : (box30327_8_gram32_right.bind (run row30327Orientation.signs 32 0x64977496769464a276a074a0421074a9a4b842a6a2b5b485b285a9648254a05470b364a2b05260524052a94265205410a4b8b2a8b48582544021b4a054104210b085a085408540512150)) = box30327_8_gram34_run0 := by decide +kernel

private def box30327_8_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_8_gram34_run0.bind (run row30327Orientation.signs 5 0x64977496769464a276a0))).map Grid.toRows)
private def box30327_8_gram34_run32 : Option (Grid 12) := box30327_8_gram34_run32Rows.map Grid.ofRows
private theorem box30327_8_gram34_run32_eq : (box30327_8_gram34_run0.bind (run row30327Orientation.signs 5 0x64977496769464a276a0)) = box30327_8_gram34_run32 := by decide +kernel

private theorem box30327_8_gram34_run : box30327_8_gram32_right.bind (run row30327Orientation.signs 37 0x64977496769464a276a074a0421074a9a4b842a6a2b5b485b285a9648254a05470b364a2b05260524052a94265205410a4b8b2a8b48582544021b4a054104210b085a085408540512150) = box30327_8_gram34_run32 :=
  run_from_eq row30327Orientation.signs 32 5 0x64977496769464a276a074a0421074a9a4b842a6a2b5b485b285a9648254a05470b364a2b05260524052a94265205410a4b8b2a8b48582544021b4a054104210b085a085408540512150 box30327_8_gram34_run0_eq (box30327_8_gram34_run32_eq)

def box30327_8_gram34 : Tree 12 := .close 37 0x64977496769464a276a074a0421074a9a4b842a6a2b5b485b285a9648254a05470b364a2b05260524052a94265205410a4b8b2a8b48582544021b4a054104210b085a085408540512150
private theorem box30327_8_gram34_checked : box30327_8_gram34.checkToFrom row30327Orientation.signs (fun _ => false) box30327_8_gram32_right = true :=
  Tree.checkToFrom_close_eq box30327_8_gram34_run (by decide +kernel)

def box30327_8_gram32 : Tree 12 := .split 4 0x4385438031808150 0 5 (149337252581278) box30327_8_gram33 box30327_8_gram34
private theorem box30327_8_gram32_checked : box30327_8_gram32.checkToFrom row30327Orientation.signs (fun _ => false) box30327_8_gram31_left = true :=
  Tree.checkToFrom_split_eq box30327_8_gram32_run box30327_8_gram32_left_eq box30327_8_gram32_right_eq box30327_8_gram33_checked box30327_8_gram34_checked

private def box30327_8_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_8_gram31_right.bind (run row30327Orientation.signs 32 0xa07660a47694a07464a2605276b074a0649742a67496769470b365a264a260a2b05276a074a074a9b3a842a6a2b5a385b285a384a084a97470b3b04374a0534074a9a4b8b2a8b4854385825470b34380b430541082104210b085a085408543808150))).map Grid.toRows)
private def box30327_8_gram35_run0 : Option (Grid 12) := box30327_8_gram35_run0Rows.map Grid.ofRows
private theorem box30327_8_gram35_run0_eq : (box30327_8_gram31_right.bind (run row30327Orientation.signs 32 0xa07660a47694a07464a2605276b074a0649742a67496769470b365a264a260a2b05276a074a074a9b3a842a6a2b5a385b285a384a084a97470b3b04374a0534074a9a4b8b2a8b4854385825470b34380b430541082104210b085a085408543808150)) = box30327_8_gram35_run0 := by decide +kernel

private def box30327_8_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_8_gram35_run0.bind (run row30327Orientation.signs 17 0xa07660a47694a07464a2605276b074a0649742a67496769470b365a264a260a2b052))).map Grid.toRows)
private def box30327_8_gram35_run32 : Option (Grid 12) := box30327_8_gram35_run32Rows.map Grid.ofRows
private theorem box30327_8_gram35_run32_eq : (box30327_8_gram35_run0.bind (run row30327Orientation.signs 17 0xa07660a47694a07464a2605276b074a0649742a67496769470b365a264a260a2b052)) = box30327_8_gram35_run32 := by decide +kernel

private theorem box30327_8_gram35_run : box30327_8_gram31_right.bind (run row30327Orientation.signs 49 0xa07660a47694a07464a2605276b074a0649742a67496769470b365a264a260a2b05276a074a074a9b3a842a6a2b5a385b285a384a084a97470b3b04374a0534074a9a4b8b2a8b4854385825470b34380b430541082104210b085a085408543808150) = box30327_8_gram35_run32 :=
  run_from_eq row30327Orientation.signs 32 17 0xa07660a47694a07464a2605276b074a0649742a67496769470b365a264a260a2b05276a074a074a9b3a842a6a2b5a385b285a384a084a97470b3b04374a0534074a9a4b8b2a8b4854385825470b34380b430541082104210b085a085408543808150 box30327_8_gram35_run0_eq (box30327_8_gram35_run32_eq)

def box30327_8_gram35 : Tree 12 := .close 49 0xa07660a47694a07464a2605276b074a0649742a67496769470b365a264a260a2b05276a074a074a9b3a842a6a2b5a385b285a384a084a97470b3b04374a0534074a9a4b8b2a8b4854385825470b34380b430541082104210b085a085408543808150
private theorem box30327_8_gram35_checked : box30327_8_gram35.checkToFrom row30327Orientation.signs (fun _ => false) box30327_8_gram31_right = true :=
  Tree.checkToFrom_close_eq box30327_8_gram35_run (by decide +kernel)

def box30327_8_gram31 : Tree 12 := .split 9 0x42a664a25410421040856052405121505310 0 8 (184002584813056) box30327_8_gram32 box30327_8_gram35
private theorem box30327_8_gram31_checked : box30327_8_gram31.checkToFrom row30327Orientation.signs (fun _ => false) box30327_8_gram25_right = true :=
  Tree.checkToFrom_split_eq box30327_8_gram31_run box30327_8_gram31_left_eq box30327_8_gram31_right_eq box30327_8_gram32_checked box30327_8_gram35_checked

def box30327_8_gram25 : Tree 12 := .split 1 0x3180 0 5 (137782141837352) box30327_8_gram26 box30327_8_gram31
private theorem box30327_8_gram25_checked : box30327_8_gram25.checkToFrom row30327Orientation.signs (fun _ => false) box30327_8_gram21_right = true :=
  Tree.checkToFrom_split_eq box30327_8_gram25_run box30327_8_gram25_left_eq box30327_8_gram25_right_eq box30327_8_gram26_checked box30327_8_gram31_checked

def box30327_8_gram21 : Tree 12 := .split 1 0x6052 0 8 (160892363325204) box30327_8_gram22 box30327_8_gram25
private theorem box30327_8_gram21_checked : box30327_8_gram21.checkToFrom row30327Orientation.signs (fun _ => false) box30327_8_gram20_left = true :=
  Tree.checkToFrom_split_eq box30327_8_gram21_run box30327_8_gram21_left_eq box30327_8_gram21_right_eq box30327_8_gram22_checked box30327_8_gram25_checked

private def box30327_8_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_8_gram20_right.bind (run row30327Orientation.signs 2 0x40512150))).map Grid.toRows)
private def box30327_8_gram36_run0 : Option (Grid 12) := box30327_8_gram36_run0Rows.map Grid.ofRows
private theorem box30327_8_gram36_run0_eq : (box30327_8_gram20_right.bind (run row30327Orientation.signs 2 0x40512150)) = box30327_8_gram36_run0 := by decide +kernel

private theorem box30327_8_gram36_run : box30327_8_gram20_right.bind (run row30327Orientation.signs 2 0x40512150) = box30327_8_gram36_run0 :=
  box30327_8_gram36_run0_eq

private def box30327_8_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_8_gram36_run0 0 0 0 8 (160892363325204) false).map Grid.toRows)
private def box30327_8_gram36_left : Option (Grid 12) := box30327_8_gram36_leftRows.map Grid.ofRows
private theorem box30327_8_gram36_left_eq : splitChild? row30327Orientation.signs box30327_8_gram36_run0 0 0 0 8 (160892363325204) false = box30327_8_gram36_left := by decide +kernel

private def box30327_8_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_8_gram36_run0 0 0 0 8 (160892363325204) true).map Grid.toRows)
private def box30327_8_gram36_right : Option (Grid 12) := box30327_8_gram36_rightRows.map Grid.ofRows
private theorem box30327_8_gram36_right_eq : splitChild? row30327Orientation.signs box30327_8_gram36_run0 0 0 0 8 (160892363325204) true = box30327_8_gram36_right := by decide +kernel

private def box30327_8_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_8_gram36_left.bind (run row30327Orientation.signs 7 0x42a640a664a2421040a660a2a085))).map Grid.toRows)
private def box30327_8_gram37_run0 : Option (Grid 12) := box30327_8_gram37_run0Rows.map Grid.ofRows
private theorem box30327_8_gram37_run0_eq : (box30327_8_gram36_left.bind (run row30327Orientation.signs 7 0x42a640a664a2421040a660a2a085)) = box30327_8_gram37_run0 := by decide +kernel

private theorem box30327_8_gram37_run : box30327_8_gram36_left.bind (run row30327Orientation.signs 7 0x42a640a664a2421040a660a2a085) = box30327_8_gram37_run0 :=
  box30327_8_gram37_run0_eq

private def box30327_8_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_8_gram37_run0 0 0 0 5 (184002584813056) false).map Grid.toRows)
private def box30327_8_gram37_left : Option (Grid 12) := box30327_8_gram37_leftRows.map Grid.ofRows
private theorem box30327_8_gram37_left_eq : splitChild? row30327Orientation.signs box30327_8_gram37_run0 0 0 0 5 (184002584813056) false = box30327_8_gram37_left := by decide +kernel

private def box30327_8_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_8_gram37_run0 0 0 0 5 (184002584813056) true).map Grid.toRows)
private def box30327_8_gram37_right : Option (Grid 12) := box30327_8_gram37_rightRows.map Grid.ofRows
private theorem box30327_8_gram37_right_eq : splitChild? row30327Orientation.signs box30327_8_gram37_run0 0 0 0 5 (184002584813056) true = box30327_8_gram37_right := by decide +kernel

private def box30327_8_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_8_gram37_left.bind (run row30327Orientation.signs 32 0xa4b890a7b485a96490b370b3a083906364a2b0524052a04250424051904163b042a05410a4b8b3a893a742a6a2b5b485a385b28563a4a964a3548254a054a08364a260a29182b052405298425042405142a05340814063205410a4b892b642a6a3b5a2b5b4854385b285328598b4b96482543254a054a08364a24052405142a053405410a4b842a6a3b5b485a4854385a254a054a08364a240524051534054104210b2a842a6a3b5b4a5a4854385a254825464a24052405153405410421042a664a2405240514380541042104052405154104210405240515410421040525410421042a664a2405240515410421042a640a6438564a260a2a05140515410421040a6a085a15260524051215065205410))).map Grid.toRows)
private def box30327_8_gram38_run0 : Option (Grid 12) := box30327_8_gram38_run0Rows.map Grid.ofRows
private theorem box30327_8_gram38_run0_eq : (box30327_8_gram37_left.bind (run row30327Orientation.signs 32 0xa4b890a7b485a96490b370b3a083906364a2b0524052a04250424051904163b042a05410a4b8b3a893a742a6a2b5b485a385b28563a4a964a3548254a054a08364a260a29182b052405298425042405142a05340814063205410a4b892b642a6a3b5a2b5b4854385b285328598b4b96482543254a054a08364a24052405142a053405410a4b842a6a3b5b485a4854385a254a054a08364a240524051534054104210b2a842a6a3b5b4a5a4854385a254825464a24052405153405410421042a664a2405240514380541042104052405154104210405240515410421040525410421042a664a2405240515410421042a640a6438564a260a2a05140515410421040a6a085a15260524051215065205410)) = box30327_8_gram38_run0 := by decide +kernel

private def box30327_8_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_8_gram38_run0.bind (run row30327Orientation.signs 32 0xa4b890a7b485a96490b370b3a083906364a2b0524052a04250424051904163b042a05410a4b8b3a893a742a6a2b5b485a385b28563a4a964a3548254a054a08364a260a29182b052405298425042405142a05340814063205410a4b892b642a6a3b5a2b5b4854385b285328598b4b96482543254a054a08364a24052405142a053405410a4b842a6a3b5b485a4854385a254a054a08364a240524051534054104210b2a842a6a3b5b4a5a4854385a254825464a24052405153405410421042a664a24052405143805410421040524051))).map Grid.toRows)
private def box30327_8_gram38_run32 : Option (Grid 12) := box30327_8_gram38_run32Rows.map Grid.ofRows
private theorem box30327_8_gram38_run32_eq : (box30327_8_gram38_run0.bind (run row30327Orientation.signs 32 0xa4b890a7b485a96490b370b3a083906364a2b0524052a04250424051904163b042a05410a4b8b3a893a742a6a2b5b485a385b28563a4a964a3548254a054a08364a260a29182b052405298425042405142a05340814063205410a4b892b642a6a3b5a2b5b4854385b285328598b4b96482543254a054a08364a24052405142a053405410a4b842a6a3b5b485a4854385a254a054a08364a240524051534054104210b2a842a6a3b5b4a5a4854385a254825464a24052405153405410421042a664a24052405143805410421040524051)) = box30327_8_gram38_run32 := by decide +kernel

private def box30327_8_gram38_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_8_gram38_run32.bind (run row30327Orientation.signs 32 0xa4b890a7b485a96490b370b3a083906364a2b0524052a04250424051904163b042a05410a4b8b3a893a742a6a2b5b485a385b28563a4a964a3548254a054a08364a260a29182b052405298425042405142a05340814063205410a4b892b642a6a3b5a2b5b4854385b285328598b4b96482543254a054a08364a24052405142a053405410a4b842a6a3b5b485a4854385))).map Grid.toRows)
private def box30327_8_gram38_run64 : Option (Grid 12) := box30327_8_gram38_run64Rows.map Grid.ofRows
private theorem box30327_8_gram38_run64_eq : (box30327_8_gram38_run32.bind (run row30327Orientation.signs 32 0xa4b890a7b485a96490b370b3a083906364a2b0524052a04250424051904163b042a05410a4b8b3a893a742a6a2b5b485a385b28563a4a964a3548254a054a08364a260a29182b052405298425042405142a05340814063205410a4b892b642a6a3b5a2b5b4854385b285328598b4b96482543254a054a08364a24052405142a053405410a4b842a6a3b5b485a4854385)) = box30327_8_gram38_run64 := by decide +kernel

private def box30327_8_gram38_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_8_gram38_run64.bind (run row30327Orientation.signs 32 0xa4b890a7b485a96490b370b3a083906364a2b0524052a04250424051904163b042a05410a4b8b3a893a742a6a2b5b485a385b28563a4a964a3548254a054a08364a260a29182b0524052984250424051))).map Grid.toRows)
private def box30327_8_gram38_run96 : Option (Grid 12) := box30327_8_gram38_run96Rows.map Grid.ofRows
private theorem box30327_8_gram38_run96_eq : (box30327_8_gram38_run64.bind (run row30327Orientation.signs 32 0xa4b890a7b485a96490b370b3a083906364a2b0524052a04250424051904163b042a05410a4b8b3a893a742a6a2b5b485a385b28563a4a964a3548254a054a08364a260a29182b0524052984250424051)) = box30327_8_gram38_run96 := by decide +kernel

private def box30327_8_gram38_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_8_gram38_run96.bind (run row30327Orientation.signs 8 0xa4b890a7b485a96490b370b3a0839063))).map Grid.toRows)
private def box30327_8_gram38_run128 : Option (Grid 12) := box30327_8_gram38_run128Rows.map Grid.ofRows
private theorem box30327_8_gram38_run128_eq : (box30327_8_gram38_run96.bind (run row30327Orientation.signs 8 0xa4b890a7b485a96490b370b3a0839063)) = box30327_8_gram38_run128 := by decide +kernel

private theorem box30327_8_gram38_run : box30327_8_gram37_left.bind (run row30327Orientation.signs 136 0xa4b890a7b485a96490b370b3a083906364a2b0524052a04250424051904163b042a05410a4b8b3a893a742a6a2b5b485a385b28563a4a964a3548254a054a08364a260a29182b052405298425042405142a05340814063205410a4b892b642a6a3b5a2b5b4854385b285328598b4b96482543254a054a08364a24052405142a053405410a4b842a6a3b5b485a4854385a254a054a08364a240524051534054104210b2a842a6a3b5b4a5a4854385a254825464a24052405153405410421042a664a2405240514380541042104052405154104210405240515410421040525410421042a664a2405240515410421042a640a6438564a260a2a05140515410421040a6a085a15260524051215065205410) = box30327_8_gram38_run128 :=
  run_from_eq row30327Orientation.signs 32 104 0xa4b890a7b485a96490b370b3a083906364a2b0524052a04250424051904163b042a05410a4b8b3a893a742a6a2b5b485a385b28563a4a964a3548254a054a08364a260a29182b052405298425042405142a05340814063205410a4b892b642a6a3b5a2b5b4854385b285328598b4b96482543254a054a08364a24052405142a053405410a4b842a6a3b5b485a4854385a254a054a08364a240524051534054104210b2a842a6a3b5b4a5a4854385a254825464a24052405153405410421042a664a2405240514380541042104052405154104210405240515410421040525410421042a664a2405240515410421042a640a6438564a260a2a05140515410421040a6a085a15260524051215065205410 box30327_8_gram38_run0_eq (run_from_eq row30327Orientation.signs 32 72 0xa4b890a7b485a96490b370b3a083906364a2b0524052a04250424051904163b042a05410a4b8b3a893a742a6a2b5b485a385b28563a4a964a3548254a054a08364a260a29182b052405298425042405142a05340814063205410a4b892b642a6a3b5a2b5b4854385b285328598b4b96482543254a054a08364a24052405142a053405410a4b842a6a3b5b485a4854385a254a054a08364a240524051534054104210b2a842a6a3b5b4a5a4854385a254825464a24052405153405410421042a664a24052405143805410421040524051 box30327_8_gram38_run32_eq (run_from_eq row30327Orientation.signs 32 40 0xa4b890a7b485a96490b370b3a083906364a2b0524052a04250424051904163b042a05410a4b8b3a893a742a6a2b5b485a385b28563a4a964a3548254a054a08364a260a29182b052405298425042405142a05340814063205410a4b892b642a6a3b5a2b5b4854385b285328598b4b96482543254a054a08364a24052405142a053405410a4b842a6a3b5b485a4854385 box30327_8_gram38_run64_eq (run_from_eq row30327Orientation.signs 32 8 0xa4b890a7b485a96490b370b3a083906364a2b0524052a04250424051904163b042a05410a4b8b3a893a742a6a2b5b485a385b28563a4a964a3548254a054a08364a260a29182b0524052984250424051 box30327_8_gram38_run96_eq (box30327_8_gram38_run128_eq))))

private def box30327_8_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_8_gram38_run128 0 0 0 8 (145316456816171) false).map Grid.toRows)
private def box30327_8_gram38_left : Option (Grid 12) := box30327_8_gram38_leftRows.map Grid.ofRows
private theorem box30327_8_gram38_left_eq : splitChild? row30327Orientation.signs box30327_8_gram38_run128 0 0 0 8 (145316456816171) false = box30327_8_gram38_left := by decide +kernel

private def box30327_8_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_8_gram38_run128 0 0 0 8 (145316456816171) true).map Grid.toRows)
private def box30327_8_gram38_right : Option (Grid 12) := box30327_8_gram38_rightRows.map Grid.ofRows
private theorem box30327_8_gram38_right_eq : splitChild? row30327Orientation.signs box30327_8_gram38_run128 0 0 0 8 (145316456816171) true = box30327_8_gram38_right := by decide +kernel

private def box30327_8_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_8_gram38_left.bind (run row30327Orientation.signs 2 0xa970a940))).map Grid.toRows)
private def box30327_8_gram39_run0 : Option (Grid 12) := box30327_8_gram39_run0Rows.map Grid.ofRows
private theorem box30327_8_gram39_run0_eq : (box30327_8_gram38_left.bind (run row30327Orientation.signs 2 0xa970a940)) = box30327_8_gram39_run0 := by decide +kernel

private theorem box30327_8_gram39_run : box30327_8_gram38_left.bind (run row30327Orientation.signs 2 0xa970a940) = box30327_8_gram39_run0 :=
  box30327_8_gram39_run0_eq

def box30327_8_gram39 : Tree 12 := .close 2 0xa970a940
private theorem box30327_8_gram39_checked : box30327_8_gram39.checkToFrom row30327Orientation.signs (fun _ => false) box30327_8_gram38_left = true :=
  Tree.checkToFrom_close_eq box30327_8_gram39_run (by decide +kernel)

private def box30327_8_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_8_gram38_right.bind (run row30327Orientation.signs 2 0xa970a940))).map Grid.toRows)
private def box30327_8_gram40_run0 : Option (Grid 12) := box30327_8_gram40_run0Rows.map Grid.ofRows
private theorem box30327_8_gram40_run0_eq : (box30327_8_gram38_right.bind (run row30327Orientation.signs 2 0xa970a940)) = box30327_8_gram40_run0 := by decide +kernel

private theorem box30327_8_gram40_run : box30327_8_gram38_right.bind (run row30327Orientation.signs 2 0xa970a940) = box30327_8_gram40_run0 :=
  box30327_8_gram40_run0_eq

def box30327_8_gram40 : Tree 12 := .close 2 0xa970a940
private theorem box30327_8_gram40_checked : box30327_8_gram40.checkToFrom row30327Orientation.signs (fun _ => false) box30327_8_gram38_right = true :=
  Tree.checkToFrom_close_eq box30327_8_gram40_run (by decide +kernel)

def box30327_8_gram38 : Tree 12 := .split 136 0xa4b890a7b485a96490b370b3a083906364a2b0524052a04250424051904163b042a05410a4b8b3a893a742a6a2b5b485a385b28563a4a964a3548254a054a08364a260a29182b052405298425042405142a05340814063205410a4b892b642a6a3b5a2b5b4854385b285328598b4b96482543254a054a08364a24052405142a053405410a4b842a6a3b5b485a4854385a254a054a08364a240524051534054104210b2a842a6a3b5b4a5a4854385a254825464a24052405153405410421042a664a2405240514380541042104052405154104210405240515410421040525410421042a664a2405240515410421042a640a6438564a260a2a05140515410421040a6a085a15260524051215065205410 0 8 (145316456816171) box30327_8_gram39 box30327_8_gram40
private theorem box30327_8_gram38_checked : box30327_8_gram38.checkToFrom row30327Orientation.signs (fun _ => false) box30327_8_gram37_left = true :=
  Tree.checkToFrom_split_eq box30327_8_gram38_run box30327_8_gram38_left_eq box30327_8_gram38_right_eq box30327_8_gram39_checked box30327_8_gram40_checked

private def box30327_8_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_8_gram37_right.bind (run row30327Orientation.signs 27 0x50415420421042a621a5a15464a2405242514051541042a664a240a240515410421042a640a6a08564a260a2a0524251405121505410))).map Grid.toRows)
private def box30327_8_gram41_run0 : Option (Grid 12) := box30327_8_gram41_run0Rows.map Grid.ofRows
private theorem box30327_8_gram41_run0_eq : (box30327_8_gram37_right.bind (run row30327Orientation.signs 27 0x50415420421042a621a5a15464a2405242514051541042a664a240a240515410421042a640a6a08564a260a2a0524251405121505410)) = box30327_8_gram41_run0 := by decide +kernel

private theorem box30327_8_gram41_run : box30327_8_gram37_right.bind (run row30327Orientation.signs 27 0x50415420421042a621a5a15464a2405242514051541042a664a240a240515410421042a640a6a08564a260a2a0524251405121505410) = box30327_8_gram41_run0 :=
  box30327_8_gram41_run0_eq

def box30327_8_gram41 : Tree 12 := .close 27 0x50415420421042a621a5a15464a2405242514051541042a664a240a240515410421042a640a6a08564a260a2a0524251405121505410
private theorem box30327_8_gram41_checked : box30327_8_gram41.checkToFrom row30327Orientation.signs (fun _ => false) box30327_8_gram37_right = true :=
  Tree.checkToFrom_close_eq box30327_8_gram41_run (by decide +kernel)

def box30327_8_gram37 : Tree 12 := .split 7 0x42a640a664a2421040a660a2a085 0 5 (184002584813056) box30327_8_gram38 box30327_8_gram41
private theorem box30327_8_gram37_checked : box30327_8_gram37.checkToFrom row30327Orientation.signs (fun _ => false) box30327_8_gram36_left = true :=
  Tree.checkToFrom_split_eq box30327_8_gram37_run box30327_8_gram37_left_eq box30327_8_gram37_right_eq box30327_8_gram38_checked box30327_8_gram41_checked

private def box30327_8_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_8_gram36_right.bind (run row30327Orientation.signs 32 0xa64242a0a460a64064977496769464a276a074a042a060a2a042405142a660a4a084a25464a242a074a9a4b842a6b485a084a25442a05410a4b8b485a08464a2a942405142a6b4a570b35410b085a08540515041541042104085))).map Grid.toRows)
private def box30327_8_gram42_run0 : Option (Grid 12) := box30327_8_gram42_run0Rows.map Grid.ofRows
private theorem box30327_8_gram42_run0_eq : (box30327_8_gram36_right.bind (run row30327Orientation.signs 32 0xa64242a0a460a64064977496769464a276a074a042a060a2a042405142a660a4a084a25464a242a074a9a4b842a6b485a084a25442a05410a4b8b485a08464a2a942405142a6b4a570b35410b085a08540515041541042104085)) = box30327_8_gram42_run0 := by decide +kernel

private def box30327_8_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_8_gram42_run0.bind (run row30327Orientation.signs 13 0xa64242a0a460a64064977496769464a276a074a042a060a2a042))).map Grid.toRows)
private def box30327_8_gram42_run32 : Option (Grid 12) := box30327_8_gram42_run32Rows.map Grid.ofRows
private theorem box30327_8_gram42_run32_eq : (box30327_8_gram42_run0.bind (run row30327Orientation.signs 13 0xa64242a0a460a64064977496769464a276a074a042a060a2a042)) = box30327_8_gram42_run32 := by decide +kernel

private theorem box30327_8_gram42_run : box30327_8_gram36_right.bind (run row30327Orientation.signs 45 0xa64242a0a460a64064977496769464a276a074a042a060a2a042405142a660a4a084a25464a242a074a9a4b842a6b485a084a25442a05410a4b8b485a08464a2a942405142a6b4a570b35410b085a08540515041541042104085) = box30327_8_gram42_run32 :=
  run_from_eq row30327Orientation.signs 32 13 0xa64242a0a460a64064977496769464a276a074a042a060a2a042405142a660a4a084a25464a242a074a9a4b842a6b485a084a25442a05410a4b8b485a08464a2a942405142a6b4a570b35410b085a08540515041541042104085 box30327_8_gram42_run0_eq (box30327_8_gram42_run32_eq)

def box30327_8_gram42 : Tree 12 := .close 45 0xa64242a0a460a64064977496769464a276a074a042a060a2a042405142a660a4a084a25464a242a074a9a4b842a6b485a084a25442a05410a4b8b485a08464a2a942405142a6b4a570b35410b085a08540515041541042104085
private theorem box30327_8_gram42_checked : box30327_8_gram42.checkToFrom row30327Orientation.signs (fun _ => false) box30327_8_gram36_right = true :=
  Tree.checkToFrom_close_eq box30327_8_gram42_run (by decide +kernel)

def box30327_8_gram36 : Tree 12 := .split 2 0x40512150 0 8 (160892363325204) box30327_8_gram37 box30327_8_gram42
private theorem box30327_8_gram36_checked : box30327_8_gram36.checkToFrom row30327Orientation.signs (fun _ => false) box30327_8_gram20_right = true :=
  Tree.checkToFrom_split_eq box30327_8_gram36_run box30327_8_gram36_left_eq box30327_8_gram36_right_eq box30327_8_gram37_checked box30327_8_gram42_checked

def box30327_8_gram20 : Tree 12 := .split 0 0x0 0 5 (160892363325204) box30327_8_gram21 box30327_8_gram36
private theorem box30327_8_gram20_checked : box30327_8_gram20.checkToFrom row30327Orientation.signs (fun _ => false) box30327_8_gram12_right = true :=
  Tree.checkToFrom_split_eq box30327_8_gram20_run box30327_8_gram20_left_eq box30327_8_gram20_right_eq box30327_8_gram21_checked box30327_8_gram36_checked

def box30327_8_gram12 : Tree 12 := .split 1 0x4051 0 8 (114671920349500) box30327_8_gram13 box30327_8_gram20
private theorem box30327_8_gram12_checked : box30327_8_gram12.checkToFrom row30327Orientation.signs (fun _ => false) box30327_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box30327_8_gram12_run box30327_8_gram12_left_eq box30327_8_gram12_right_eq box30327_8_gram13_checked box30327_8_gram20_checked

def box30327_8_gram0 : Tree 12 := .split 8 0x218554a153b881b582a542a5a18565a2 0 5 (114671920349500) box30327_8_gram1 box30327_8_gram12
private theorem box30327_8_gram0_checked : box30327_8_gram0.checkToFrom row30327Orientation.signs (fun _ => false) box30327_8_start = true :=
  Tree.checkToFrom_split_eq box30327_8_gram0_run box30327_8_gram0_left_eq box30327_8_gram0_right_eq box30327_8_gram1_checked box30327_8_gram12_checked

def box30327_8 : CoherenceTree 12 := .box box30327_8_gram0

theorem box30327_8_checked : box30327_8.withAngles row30327Pattern row30327Orientation.signs row30327Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30327Pattern) (s := row30327Orientation.signs) (cuts := row30327Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box30327_8_gram0)
    box30327_8_start_eq box30327_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
