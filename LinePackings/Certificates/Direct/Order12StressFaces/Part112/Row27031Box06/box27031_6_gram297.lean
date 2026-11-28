module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box06.Bounds

/-! # Gram checks for row 27031 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27031_6_gram297_run : box27031_6_gram223_right.bind (run row27031Orientation.signs 0 0x0) = box27031_6_gram223_right :=
  run_from_zero row27031Orientation.signs 0 box27031_6_gram223_right

private def box27031_6_gram297_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram223_right 0 0 0 10 (-64470224410969) false).map Grid.toRows)
private def box27031_6_gram297_left : Option (Grid 12) := box27031_6_gram297_leftRows.map Grid.ofRows
private theorem box27031_6_gram297_left_eq : splitChild? row27031Orientation.signs box27031_6_gram223_right 0 0 0 10 (-64470224410969) false = box27031_6_gram297_left := by decide +kernel

private def box27031_6_gram297_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram223_right 0 0 0 10 (-64470224410969) true).map Grid.toRows)
private def box27031_6_gram297_right : Option (Grid 12) := box27031_6_gram297_rightRows.map Grid.ofRows
private theorem box27031_6_gram297_right_eq : splitChild? row27031Orientation.signs box27031_6_gram223_right 0 0 0 10 (-64470224410969) true = box27031_6_gram297_right := by decide +kernel

private theorem box27031_6_gram298_run : box27031_6_gram297_left.bind (run row27031Orientation.signs 0 0x0) = box27031_6_gram297_left :=
  run_from_zero row27031Orientation.signs 0 box27031_6_gram297_left

private def box27031_6_gram298_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram297_left 0 0 0 7 (159796477886776) false).map Grid.toRows)
private def box27031_6_gram298_left : Option (Grid 12) := box27031_6_gram298_leftRows.map Grid.ofRows
private theorem box27031_6_gram298_left_eq : splitChild? row27031Orientation.signs box27031_6_gram297_left 0 0 0 7 (159796477886776) false = box27031_6_gram298_left := by decide +kernel

private def box27031_6_gram298_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram297_left 0 0 0 7 (159796477886776) true).map Grid.toRows)
private def box27031_6_gram298_right : Option (Grid 12) := box27031_6_gram298_rightRows.map Grid.ofRows
private theorem box27031_6_gram298_right_eq : splitChild? row27031Orientation.signs box27031_6_gram297_left 0 0 0 7 (159796477886776) true = box27031_6_gram298_right := by decide +kernel

private theorem box27031_6_gram299_run : box27031_6_gram298_left.bind (run row27031Orientation.signs 0 0x0) = box27031_6_gram298_left :=
  run_from_zero row27031Orientation.signs 0 box27031_6_gram298_left

private def box27031_6_gram299_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram298_left 0 0 4 7 (-66641564686245) false).map Grid.toRows)
private def box27031_6_gram299_left : Option (Grid 12) := box27031_6_gram299_leftRows.map Grid.ofRows
private theorem box27031_6_gram299_left_eq : splitChild? row27031Orientation.signs box27031_6_gram298_left 0 0 4 7 (-66641564686245) false = box27031_6_gram299_left := by decide +kernel

private def box27031_6_gram299_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram298_left 0 0 4 7 (-66641564686245) true).map Grid.toRows)
private def box27031_6_gram299_right : Option (Grid 12) := box27031_6_gram299_rightRows.map Grid.ofRows
private theorem box27031_6_gram299_right_eq : splitChild? row27031Orientation.signs box27031_6_gram298_left 0 0 4 7 (-66641564686245) true = box27031_6_gram299_right := by decide +kernel

private def box27031_6_gram300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram299_left.bind (run row27031Orientation.signs 1 0x4297))).map Grid.toRows)
private def box27031_6_gram300_run0 : Option (Grid 12) := box27031_6_gram300_run0Rows.map Grid.ofRows
private theorem box27031_6_gram300_run0_eq : (box27031_6_gram299_left.bind (run row27031Orientation.signs 1 0x4297)) = box27031_6_gram300_run0 := by decide +kernel

private theorem box27031_6_gram300_run : box27031_6_gram299_left.bind (run row27031Orientation.signs 1 0x4297) = box27031_6_gram300_run0 :=
  box27031_6_gram300_run0_eq

private def box27031_6_gram300_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram300_run0 0 0 0 10 (-88120842756982) false).map Grid.toRows)
private def box27031_6_gram300_left : Option (Grid 12) := box27031_6_gram300_leftRows.map Grid.ofRows
private theorem box27031_6_gram300_left_eq : splitChild? row27031Orientation.signs box27031_6_gram300_run0 0 0 0 10 (-88120842756982) false = box27031_6_gram300_left := by decide +kernel

private def box27031_6_gram300_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram300_run0 0 0 0 10 (-88120842756982) true).map Grid.toRows)
private def box27031_6_gram300_right : Option (Grid 12) := box27031_6_gram300_rightRows.map Grid.ofRows
private theorem box27031_6_gram300_right_eq : splitChild? row27031Orientation.signs box27031_6_gram300_run0 0 0 0 10 (-88120842756982) true = box27031_6_gram300_right := by decide +kernel

private def box27031_6_gram301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram300_left.bind (run row27031Orientation.signs 8 0x42314230213073a032a0a270a130a410))).map Grid.toRows)
private def box27031_6_gram301_run0 : Option (Grid 12) := box27031_6_gram301_run0Rows.map Grid.ofRows
private theorem box27031_6_gram301_run0_eq : (box27031_6_gram300_left.bind (run row27031Orientation.signs 8 0x42314230213073a032a0a270a130a410)) = box27031_6_gram301_run0 := by decide +kernel

private theorem box27031_6_gram301_run : box27031_6_gram300_left.bind (run row27031Orientation.signs 8 0x42314230213073a032a0a270a130a410) = box27031_6_gram301_run0 :=
  box27031_6_gram301_run0_eq

private def box27031_6_gram301_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram301_run0 0 0 0 7 (136507749586643) false).map Grid.toRows)
private def box27031_6_gram301_left : Option (Grid 12) := box27031_6_gram301_leftRows.map Grid.ofRows
private theorem box27031_6_gram301_left_eq : splitChild? row27031Orientation.signs box27031_6_gram301_run0 0 0 0 7 (136507749586643) false = box27031_6_gram301_left := by decide +kernel

private def box27031_6_gram301_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram301_run0 0 0 0 7 (136507749586643) true).map Grid.toRows)
private def box27031_6_gram301_right : Option (Grid 12) := box27031_6_gram301_rightRows.map Grid.ofRows
private theorem box27031_6_gram301_right_eq : splitChild? row27031Orientation.signs box27031_6_gram301_run0 0 0 0 7 (136507749586643) true = box27031_6_gram301_right := by decide +kernel

private def box27031_6_gram302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram301_left.bind (run row27031Orientation.signs 4 0xa074a47171407130))).map Grid.toRows)
private def box27031_6_gram302_run0 : Option (Grid 12) := box27031_6_gram302_run0Rows.map Grid.ofRows
private theorem box27031_6_gram302_run0_eq : (box27031_6_gram301_left.bind (run row27031Orientation.signs 4 0xa074a47171407130)) = box27031_6_gram302_run0 := by decide +kernel

private theorem box27031_6_gram302_run : box27031_6_gram301_left.bind (run row27031Orientation.signs 4 0xa074a47171407130) = box27031_6_gram302_run0 :=
  box27031_6_gram302_run0_eq

def box27031_6_gram302 : Tree 12 := .close 4 0xa074a47171407130
private theorem box27031_6_gram302_checked : box27031_6_gram302.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram301_left = true :=
  Tree.checkToFrom_close_eq box27031_6_gram302_run (by decide +kernel)

private def box27031_6_gram303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram301_right.bind (run row27031Orientation.signs 10 0x704242a0a47042979274a4714270714071307320))).map Grid.toRows)
private def box27031_6_gram303_run0 : Option (Grid 12) := box27031_6_gram303_run0Rows.map Grid.ofRows
private theorem box27031_6_gram303_run0_eq : (box27031_6_gram301_right.bind (run row27031Orientation.signs 10 0x704242a0a47042979274a4714270714071307320)) = box27031_6_gram303_run0 := by decide +kernel

private theorem box27031_6_gram303_run : box27031_6_gram301_right.bind (run row27031Orientation.signs 10 0x704242a0a47042979274a4714270714071307320) = box27031_6_gram303_run0 :=
  box27031_6_gram303_run0_eq

def box27031_6_gram303 : Tree 12 := .close 10 0x704242a0a47042979274a4714270714071307320
private theorem box27031_6_gram303_checked : box27031_6_gram303.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram301_right = true :=
  Tree.checkToFrom_close_eq box27031_6_gram303_run (by decide +kernel)

def box27031_6_gram301 : Tree 12 := .split 8 0x42314230213073a032a0a270a130a410 0 7 (136507749586643) box27031_6_gram302 box27031_6_gram303
private theorem box27031_6_gram301_checked : box27031_6_gram301.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram300_left = true :=
  Tree.checkToFrom_split_eq box27031_6_gram301_run box27031_6_gram301_left_eq box27031_6_gram301_right_eq box27031_6_gram302_checked box27031_6_gram303_checked

private def box27031_6_gram304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram300_right.bind (run row27031Orientation.signs 7 0x42a0423032a0a270a430a410a310))).map Grid.toRows)
private def box27031_6_gram304_run0 : Option (Grid 12) := box27031_6_gram304_run0Rows.map Grid.ofRows
private theorem box27031_6_gram304_run0_eq : (box27031_6_gram300_right.bind (run row27031Orientation.signs 7 0x42a0423032a0a270a430a410a310)) = box27031_6_gram304_run0 := by decide +kernel

private theorem box27031_6_gram304_run : box27031_6_gram300_right.bind (run row27031Orientation.signs 7 0x42a0423032a0a270a430a410a310) = box27031_6_gram304_run0 :=
  box27031_6_gram304_run0_eq

private def box27031_6_gram304_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram304_run0 0 0 0 7 (136507749586643) false).map Grid.toRows)
private def box27031_6_gram304_left : Option (Grid 12) := box27031_6_gram304_leftRows.map Grid.ofRows
private theorem box27031_6_gram304_left_eq : splitChild? row27031Orientation.signs box27031_6_gram304_run0 0 0 0 7 (136507749586643) false = box27031_6_gram304_left := by decide +kernel

private def box27031_6_gram304_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram304_run0 0 0 0 7 (136507749586643) true).map Grid.toRows)
private def box27031_6_gram304_right : Option (Grid 12) := box27031_6_gram304_rightRows.map Grid.ofRows
private theorem box27031_6_gram304_right_eq : splitChild? row27031Orientation.signs box27031_6_gram304_run0 0 0 0 7 (136507749586643) true = box27031_6_gram304_right := by decide +kernel

private def box27031_6_gram305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram304_left.bind (run row27031Orientation.signs 5 0xa4707420429792744270))).map Grid.toRows)
private def box27031_6_gram305_run0 : Option (Grid 12) := box27031_6_gram305_run0Rows.map Grid.ofRows
private theorem box27031_6_gram305_run0_eq : (box27031_6_gram304_left.bind (run row27031Orientation.signs 5 0xa4707420429792744270)) = box27031_6_gram305_run0 := by decide +kernel

private theorem box27031_6_gram305_run : box27031_6_gram304_left.bind (run row27031Orientation.signs 5 0xa4707420429792744270) = box27031_6_gram305_run0 :=
  box27031_6_gram305_run0_eq

def box27031_6_gram305 : Tree 12 := .close 5 0xa4707420429792744270
private theorem box27031_6_gram305_checked : box27031_6_gram305.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram304_left = true :=
  Tree.checkToFrom_close_eq box27031_6_gram305_run (by decide +kernel)

private def box27031_6_gram306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram304_right.bind (run row27031Orientation.signs 7 0x704242a0a4707420429792744270))).map Grid.toRows)
private def box27031_6_gram306_run0 : Option (Grid 12) := box27031_6_gram306_run0Rows.map Grid.ofRows
private theorem box27031_6_gram306_run0_eq : (box27031_6_gram304_right.bind (run row27031Orientation.signs 7 0x704242a0a4707420429792744270)) = box27031_6_gram306_run0 := by decide +kernel

private theorem box27031_6_gram306_run : box27031_6_gram304_right.bind (run row27031Orientation.signs 7 0x704242a0a4707420429792744270) = box27031_6_gram306_run0 :=
  box27031_6_gram306_run0_eq

def box27031_6_gram306 : Tree 12 := .close 7 0x704242a0a4707420429792744270
private theorem box27031_6_gram306_checked : box27031_6_gram306.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram304_right = true :=
  Tree.checkToFrom_close_eq box27031_6_gram306_run (by decide +kernel)

def box27031_6_gram304 : Tree 12 := .split 7 0x42a0423032a0a270a430a410a310 0 7 (136507749586643) box27031_6_gram305 box27031_6_gram306
private theorem box27031_6_gram304_checked : box27031_6_gram304.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram300_right = true :=
  Tree.checkToFrom_split_eq box27031_6_gram304_run box27031_6_gram304_left_eq box27031_6_gram304_right_eq box27031_6_gram305_checked box27031_6_gram306_checked

def box27031_6_gram300 : Tree 12 := .split 1 0x4297 0 10 (-88120842756982) box27031_6_gram301 box27031_6_gram304
private theorem box27031_6_gram300_checked : box27031_6_gram300.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram299_left = true :=
  Tree.checkToFrom_split_eq box27031_6_gram300_run box27031_6_gram300_left_eq box27031_6_gram300_right_eq box27031_6_gram301_checked box27031_6_gram304_checked

private def box27031_6_gram307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram299_right.bind (run row27031Orientation.signs 1 0x7140))).map Grid.toRows)
private def box27031_6_gram307_run0 : Option (Grid 12) := box27031_6_gram307_run0Rows.map Grid.ofRows
private theorem box27031_6_gram307_run0_eq : (box27031_6_gram299_right.bind (run row27031Orientation.signs 1 0x7140)) = box27031_6_gram307_run0 := by decide +kernel

private theorem box27031_6_gram307_run : box27031_6_gram299_right.bind (run row27031Orientation.signs 1 0x7140) = box27031_6_gram307_run0 :=
  box27031_6_gram307_run0_eq

private def box27031_6_gram307_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram307_run0 0 0 0 10 (-88120842756982) false).map Grid.toRows)
private def box27031_6_gram307_left : Option (Grid 12) := box27031_6_gram307_leftRows.map Grid.ofRows
private theorem box27031_6_gram307_left_eq : splitChild? row27031Orientation.signs box27031_6_gram307_run0 0 0 0 10 (-88120842756982) false = box27031_6_gram307_left := by decide +kernel

private def box27031_6_gram307_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram307_run0 0 0 0 10 (-88120842756982) true).map Grid.toRows)
private def box27031_6_gram307_right : Option (Grid 12) := box27031_6_gram307_rightRows.map Grid.ofRows
private theorem box27031_6_gram307_right_eq : splitChild? row27031Orientation.signs box27031_6_gram307_run0 0 0 0 10 (-88120842756982) true = box27031_6_gram307_right := by decide +kernel

private def box27031_6_gram308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram307_left.bind (run row27031Orientation.signs 10 0x4270423042a774a032a0a470a270a430a410a310))).map Grid.toRows)
private def box27031_6_gram308_run0 : Option (Grid 12) := box27031_6_gram308_run0Rows.map Grid.ofRows
private theorem box27031_6_gram308_run0_eq : (box27031_6_gram307_left.bind (run row27031Orientation.signs 10 0x4270423042a774a032a0a470a270a430a410a310)) = box27031_6_gram308_run0 := by decide +kernel

private theorem box27031_6_gram308_run : box27031_6_gram307_left.bind (run row27031Orientation.signs 10 0x4270423042a774a032a0a470a270a430a410a310) = box27031_6_gram308_run0 :=
  box27031_6_gram308_run0_eq

def box27031_6_gram308 : Tree 12 := .close 10 0x4270423042a774a032a0a470a270a430a410a310
private theorem box27031_6_gram308_checked : box27031_6_gram308.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram307_left = true :=
  Tree.checkToFrom_close_eq box27031_6_gram308_run (by decide +kernel)

private def box27031_6_gram309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram307_right.bind (run row27031Orientation.signs 13 0xa074a4717140713073417120213073a032a0a270a130a410a310))).map Grid.toRows)
private def box27031_6_gram309_run0 : Option (Grid 12) := box27031_6_gram309_run0Rows.map Grid.ofRows
private theorem box27031_6_gram309_run0_eq : (box27031_6_gram307_right.bind (run row27031Orientation.signs 13 0xa074a4717140713073417120213073a032a0a270a130a410a310)) = box27031_6_gram309_run0 := by decide +kernel

private theorem box27031_6_gram309_run : box27031_6_gram307_right.bind (run row27031Orientation.signs 13 0xa074a4717140713073417120213073a032a0a270a130a410a310) = box27031_6_gram309_run0 :=
  box27031_6_gram309_run0_eq

def box27031_6_gram309 : Tree 12 := .close 13 0xa074a4717140713073417120213073a032a0a270a130a410a310
private theorem box27031_6_gram309_checked : box27031_6_gram309.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram307_right = true :=
  Tree.checkToFrom_close_eq box27031_6_gram309_run (by decide +kernel)

def box27031_6_gram307 : Tree 12 := .split 1 0x7140 0 10 (-88120842756982) box27031_6_gram308 box27031_6_gram309
private theorem box27031_6_gram307_checked : box27031_6_gram307.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram299_right = true :=
  Tree.checkToFrom_split_eq box27031_6_gram307_run box27031_6_gram307_left_eq box27031_6_gram307_right_eq box27031_6_gram308_checked box27031_6_gram309_checked

def box27031_6_gram299 : Tree 12 := .split 0 0x0 4 7 (-66641564686245) box27031_6_gram300 box27031_6_gram307
private theorem box27031_6_gram299_checked : box27031_6_gram299.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram298_left = true :=
  Tree.checkToFrom_split_eq box27031_6_gram299_run box27031_6_gram299_left_eq box27031_6_gram299_right_eq box27031_6_gram300_checked box27031_6_gram307_checked

private def box27031_6_gram310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram298_right.bind (run row27031Orientation.signs 1 0x7320))).map Grid.toRows)
private def box27031_6_gram310_run0 : Option (Grid 12) := box27031_6_gram310_run0Rows.map Grid.ofRows
private theorem box27031_6_gram310_run0_eq : (box27031_6_gram298_right.bind (run row27031Orientation.signs 1 0x7320)) = box27031_6_gram310_run0 := by decide +kernel

private theorem box27031_6_gram310_run : box27031_6_gram298_right.bind (run row27031Orientation.signs 1 0x7320) = box27031_6_gram310_run0 :=
  box27031_6_gram310_run0_eq

private def box27031_6_gram310_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram310_run0 0 0 4 7 (-66641564686245) false).map Grid.toRows)
private def box27031_6_gram310_left : Option (Grid 12) := box27031_6_gram310_leftRows.map Grid.ofRows
private theorem box27031_6_gram310_left_eq : splitChild? row27031Orientation.signs box27031_6_gram310_run0 0 0 4 7 (-66641564686245) false = box27031_6_gram310_left := by decide +kernel

private def box27031_6_gram310_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram310_run0 0 0 4 7 (-66641564686245) true).map Grid.toRows)
private def box27031_6_gram310_right : Option (Grid 12) := box27031_6_gram310_rightRows.map Grid.ofRows
private theorem box27031_6_gram310_right_eq : splitChild? row27031Orientation.signs box27031_6_gram310_run0 0 0 4 7 (-66641564686245) true = box27031_6_gram310_right := by decide +kernel

private def box27031_6_gram311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram310_left.bind (run row27031Orientation.signs 2 0x42977340))).map Grid.toRows)
private def box27031_6_gram311_run0 : Option (Grid 12) := box27031_6_gram311_run0Rows.map Grid.ofRows
private theorem box27031_6_gram311_run0_eq : (box27031_6_gram310_left.bind (run row27031Orientation.signs 2 0x42977340)) = box27031_6_gram311_run0 := by decide +kernel

private theorem box27031_6_gram311_run : box27031_6_gram310_left.bind (run row27031Orientation.signs 2 0x42977340) = box27031_6_gram311_run0 :=
  box27031_6_gram311_run0_eq

private def box27031_6_gram311_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram311_run0 0 0 0 10 (-88120842756982) false).map Grid.toRows)
private def box27031_6_gram311_left : Option (Grid 12) := box27031_6_gram311_leftRows.map Grid.ofRows
private theorem box27031_6_gram311_left_eq : splitChild? row27031Orientation.signs box27031_6_gram311_run0 0 0 0 10 (-88120842756982) false = box27031_6_gram311_left := by decide +kernel

private def box27031_6_gram311_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram311_run0 0 0 0 10 (-88120842756982) true).map Grid.toRows)
private def box27031_6_gram311_right : Option (Grid 12) := box27031_6_gram311_rightRows.map Grid.ofRows
private theorem box27031_6_gram311_right_eq : splitChild? row27031Orientation.signs box27031_6_gram311_run0 0 0 0 10 (-88120842756982) true = box27031_6_gram311_right := by decide +kernel

private def box27031_6_gram312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram311_left.bind (run row27031Orientation.signs 6 0x4231423032a0a270a410a310))).map Grid.toRows)
private def box27031_6_gram312_run0 : Option (Grid 12) := box27031_6_gram312_run0Rows.map Grid.ofRows
private theorem box27031_6_gram312_run0_eq : (box27031_6_gram311_left.bind (run row27031Orientation.signs 6 0x4231423032a0a270a410a310)) = box27031_6_gram312_run0 := by decide +kernel

private theorem box27031_6_gram312_run : box27031_6_gram311_left.bind (run row27031Orientation.signs 6 0x4231423032a0a270a410a310) = box27031_6_gram312_run0 :=
  box27031_6_gram312_run0_eq

private def box27031_6_gram312_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram312_run0 0 0 0 7 (183085206186909) false).map Grid.toRows)
private def box27031_6_gram312_left : Option (Grid 12) := box27031_6_gram312_leftRows.map Grid.ofRows
private theorem box27031_6_gram312_left_eq : splitChild? row27031Orientation.signs box27031_6_gram312_run0 0 0 0 7 (183085206186909) false = box27031_6_gram312_left := by decide +kernel

private def box27031_6_gram312_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram312_run0 0 0 0 7 (183085206186909) true).map Grid.toRows)
private def box27031_6_gram312_right : Option (Grid 12) := box27031_6_gram312_rightRows.map Grid.ofRows
private theorem box27031_6_gram312_right_eq : splitChild? row27031Orientation.signs box27031_6_gram312_run0 0 0 0 7 (183085206186909) true = box27031_6_gram312_right := by decide +kernel

private def box27031_6_gram313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram312_left.bind (run row27031Orientation.signs 15 0xa0949074907292a1a971a470a430a13021309174a370a270734071407130))).map Grid.toRows)
private def box27031_6_gram313_run0 : Option (Grid 12) := box27031_6_gram313_run0Rows.map Grid.ofRows
private theorem box27031_6_gram313_run0_eq : (box27031_6_gram312_left.bind (run row27031Orientation.signs 15 0xa0949074907292a1a971a470a430a13021309174a370a270734071407130)) = box27031_6_gram313_run0 := by decide +kernel

private theorem box27031_6_gram313_run : box27031_6_gram312_left.bind (run row27031Orientation.signs 15 0xa0949074907292a1a971a470a430a13021309174a370a270734071407130) = box27031_6_gram313_run0 :=
  box27031_6_gram313_run0_eq

def box27031_6_gram313 : Tree 12 := .close 15 0xa0949074907292a1a971a470a430a13021309174a370a270734071407130
private theorem box27031_6_gram313_checked : box27031_6_gram313.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram312_left = true :=
  Tree.checkToFrom_close_eq box27031_6_gram313_run (by decide +kernel)

private def box27031_6_gram314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram312_right.bind (run row27031Orientation.signs 14 0x7240429792a1a97191747140a13071302130a370a270427073407320))).map Grid.toRows)
private def box27031_6_gram314_run0 : Option (Grid 12) := box27031_6_gram314_run0Rows.map Grid.ofRows
private theorem box27031_6_gram314_run0_eq : (box27031_6_gram312_right.bind (run row27031Orientation.signs 14 0x7240429792a1a97191747140a13071302130a370a270427073407320)) = box27031_6_gram314_run0 := by decide +kernel

private theorem box27031_6_gram314_run : box27031_6_gram312_right.bind (run row27031Orientation.signs 14 0x7240429792a1a97191747140a13071302130a370a270427073407320) = box27031_6_gram314_run0 :=
  box27031_6_gram314_run0_eq

def box27031_6_gram314 : Tree 12 := .close 14 0x7240429792a1a97191747140a13071302130a370a270427073407320
private theorem box27031_6_gram314_checked : box27031_6_gram314.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram312_right = true :=
  Tree.checkToFrom_close_eq box27031_6_gram314_run (by decide +kernel)

def box27031_6_gram312 : Tree 12 := .split 6 0x4231423032a0a270a410a310 0 7 (183085206186909) box27031_6_gram313 box27031_6_gram314
private theorem box27031_6_gram312_checked : box27031_6_gram312.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram311_left = true :=
  Tree.checkToFrom_split_eq box27031_6_gram312_run box27031_6_gram312_left_eq box27031_6_gram312_right_eq box27031_6_gram313_checked box27031_6_gram314_checked

private def box27031_6_gram315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram311_right.bind (run row27031Orientation.signs 5 0x423032a0a270a430a410))).map Grid.toRows)
private def box27031_6_gram315_run0 : Option (Grid 12) := box27031_6_gram315_run0Rows.map Grid.ofRows
private theorem box27031_6_gram315_run0_eq : (box27031_6_gram311_right.bind (run row27031Orientation.signs 5 0x423032a0a270a430a410)) = box27031_6_gram315_run0 := by decide +kernel

private theorem box27031_6_gram315_run : box27031_6_gram311_right.bind (run row27031Orientation.signs 5 0x423032a0a270a430a410) = box27031_6_gram315_run0 :=
  box27031_6_gram315_run0_eq

private def box27031_6_gram315_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram315_run0 0 0 0 7 (183085206186909) false).map Grid.toRows)
private def box27031_6_gram315_left : Option (Grid 12) := box27031_6_gram315_leftRows.map Grid.ofRows
private theorem box27031_6_gram315_left_eq : splitChild? row27031Orientation.signs box27031_6_gram315_run0 0 0 0 7 (183085206186909) false = box27031_6_gram315_left := by decide +kernel

private def box27031_6_gram315_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram315_run0 0 0 0 7 (183085206186909) true).map Grid.toRows)
private def box27031_6_gram315_right : Option (Grid 12) := box27031_6_gram315_rightRows.map Grid.ofRows
private theorem box27031_6_gram315_right_eq : splitChild? row27031Orientation.signs box27031_6_gram315_run0 0 0 0 7 (183085206186909) true = box27031_6_gram315_right := by decide +kernel

private def box27031_6_gram316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram315_left.bind (run row27031Orientation.signs 14 0x429792a1a97142a0a430a13021309174a370a2703270734071407130))).map Grid.toRows)
private def box27031_6_gram316_run0 : Option (Grid 12) := box27031_6_gram316_run0Rows.map Grid.ofRows
private theorem box27031_6_gram316_run0_eq : (box27031_6_gram315_left.bind (run row27031Orientation.signs 14 0x429792a1a97142a0a430a13021309174a370a2703270734071407130)) = box27031_6_gram316_run0 := by decide +kernel

private theorem box27031_6_gram316_run : box27031_6_gram315_left.bind (run row27031Orientation.signs 14 0x429792a1a97142a0a430a13021309174a370a2703270734071407130) = box27031_6_gram316_run0 :=
  box27031_6_gram316_run0_eq

def box27031_6_gram316 : Tree 12 := .close 14 0x429792a1a97142a0a430a13021309174a370a2703270734071407130
private theorem box27031_6_gram316_checked : box27031_6_gram316.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram315_left = true :=
  Tree.checkToFrom_close_eq box27031_6_gram316_run (by decide +kernel)

private def box27031_6_gram317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram315_right.bind (run row27031Orientation.signs 6 0x713070a242a0a27073407320))).map Grid.toRows)
private def box27031_6_gram317_run0 : Option (Grid 12) := box27031_6_gram317_run0Rows.map Grid.ofRows
private theorem box27031_6_gram317_run0_eq : (box27031_6_gram315_right.bind (run row27031Orientation.signs 6 0x713070a242a0a27073407320)) = box27031_6_gram317_run0 := by decide +kernel

private theorem box27031_6_gram317_run : box27031_6_gram315_right.bind (run row27031Orientation.signs 6 0x713070a242a0a27073407320) = box27031_6_gram317_run0 :=
  box27031_6_gram317_run0_eq

private def box27031_6_gram317_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram317_run0 0 0 4 7 (-89930292986378) false).map Grid.toRows)
private def box27031_6_gram317_left : Option (Grid 12) := box27031_6_gram317_leftRows.map Grid.ofRows
private theorem box27031_6_gram317_left_eq : splitChild? row27031Orientation.signs box27031_6_gram317_run0 0 0 4 7 (-89930292986378) false = box27031_6_gram317_left := by decide +kernel

private def box27031_6_gram317_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram317_run0 0 0 4 7 (-89930292986378) true).map Grid.toRows)
private def box27031_6_gram317_right : Option (Grid 12) := box27031_6_gram317_rightRows.map Grid.ofRows
private theorem box27031_6_gram317_right_eq : splitChild? row27031Orientation.signs box27031_6_gram317_run0 0 0 4 7 (-89930292986378) true = box27031_6_gram317_right := by decide +kernel

private def box27031_6_gram318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram317_left.bind (run row27031Orientation.signs 9 0x429792312130937491744270327073407140))).map Grid.toRows)
private def box27031_6_gram318_run0 : Option (Grid 12) := box27031_6_gram318_run0Rows.map Grid.ofRows
private theorem box27031_6_gram318_run0_eq : (box27031_6_gram317_left.bind (run row27031Orientation.signs 9 0x429792312130937491744270327073407140)) = box27031_6_gram318_run0 := by decide +kernel

private theorem box27031_6_gram318_run : box27031_6_gram317_left.bind (run row27031Orientation.signs 9 0x429792312130937491744270327073407140) = box27031_6_gram318_run0 :=
  box27031_6_gram318_run0_eq

def box27031_6_gram318 : Tree 12 := .close 9 0x429792312130937491744270327073407140
private theorem box27031_6_gram318_checked : box27031_6_gram318.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram317_left = true :=
  Tree.checkToFrom_close_eq box27031_6_gram318_run (by decide +kernel)

private def box27031_6_gram319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram317_right.bind (run row27031Orientation.signs 3 0x429792744270))).map Grid.toRows)
private def box27031_6_gram319_run0 : Option (Grid 12) := box27031_6_gram319_run0Rows.map Grid.ofRows
private theorem box27031_6_gram319_run0_eq : (box27031_6_gram317_right.bind (run row27031Orientation.signs 3 0x429792744270)) = box27031_6_gram319_run0 := by decide +kernel

private theorem box27031_6_gram319_run : box27031_6_gram317_right.bind (run row27031Orientation.signs 3 0x429792744270) = box27031_6_gram319_run0 :=
  box27031_6_gram319_run0_eq

def box27031_6_gram319 : Tree 12 := .close 3 0x429792744270
private theorem box27031_6_gram319_checked : box27031_6_gram319.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram317_right = true :=
  Tree.checkToFrom_close_eq box27031_6_gram319_run (by decide +kernel)

def box27031_6_gram317 : Tree 12 := .split 6 0x713070a242a0a27073407320 4 7 (-89930292986378) box27031_6_gram318 box27031_6_gram319
private theorem box27031_6_gram317_checked : box27031_6_gram317.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram315_right = true :=
  Tree.checkToFrom_split_eq box27031_6_gram317_run box27031_6_gram317_left_eq box27031_6_gram317_right_eq box27031_6_gram318_checked box27031_6_gram319_checked

def box27031_6_gram315 : Tree 12 := .split 5 0x423032a0a270a430a410 0 7 (183085206186909) box27031_6_gram316 box27031_6_gram317
private theorem box27031_6_gram315_checked : box27031_6_gram315.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram311_right = true :=
  Tree.checkToFrom_split_eq box27031_6_gram315_run box27031_6_gram315_left_eq box27031_6_gram315_right_eq box27031_6_gram316_checked box27031_6_gram317_checked

def box27031_6_gram311 : Tree 12 := .split 2 0x42977340 0 10 (-88120842756982) box27031_6_gram312 box27031_6_gram315
private theorem box27031_6_gram311_checked : box27031_6_gram311.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram310_left = true :=
  Tree.checkToFrom_split_eq box27031_6_gram311_run box27031_6_gram311_left_eq box27031_6_gram311_right_eq box27031_6_gram312_checked box27031_6_gram315_checked

private def box27031_6_gram320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram310_right.bind (run row27031Orientation.signs 1 0x4297))).map Grid.toRows)
private def box27031_6_gram320_run0 : Option (Grid 12) := box27031_6_gram320_run0Rows.map Grid.ofRows
private theorem box27031_6_gram320_run0_eq : (box27031_6_gram310_right.bind (run row27031Orientation.signs 1 0x4297)) = box27031_6_gram320_run0 := by decide +kernel

private theorem box27031_6_gram320_run : box27031_6_gram310_right.bind (run row27031Orientation.signs 1 0x4297) = box27031_6_gram320_run0 :=
  box27031_6_gram320_run0_eq

private def box27031_6_gram320_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram320_run0 0 0 0 10 (-88120842756982) false).map Grid.toRows)
private def box27031_6_gram320_left : Option (Grid 12) := box27031_6_gram320_leftRows.map Grid.ofRows
private theorem box27031_6_gram320_left_eq : splitChild? row27031Orientation.signs box27031_6_gram320_run0 0 0 0 10 (-88120842756982) false = box27031_6_gram320_left := by decide +kernel

private def box27031_6_gram320_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram320_run0 0 0 0 10 (-88120842756982) true).map Grid.toRows)
private def box27031_6_gram320_right : Option (Grid 12) := box27031_6_gram320_rightRows.map Grid.ofRows
private theorem box27031_6_gram320_right_eq : splitChild? row27031Orientation.signs box27031_6_gram320_run0 0 0 0 10 (-88120842756982) true = box27031_6_gram320_right := by decide +kernel

private def box27031_6_gram321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram320_left.bind (run row27031Orientation.signs 7 0x427042314230a13032a0a270a410))).map Grid.toRows)
private def box27031_6_gram321_run0 : Option (Grid 12) := box27031_6_gram321_run0Rows.map Grid.ofRows
private theorem box27031_6_gram321_run0_eq : (box27031_6_gram320_left.bind (run row27031Orientation.signs 7 0x427042314230a13032a0a270a410)) = box27031_6_gram321_run0 := by decide +kernel

private theorem box27031_6_gram321_run : box27031_6_gram320_left.bind (run row27031Orientation.signs 7 0x427042314230a13032a0a270a410) = box27031_6_gram321_run0 :=
  box27031_6_gram321_run0_eq

private def box27031_6_gram321_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram321_run0 0 0 0 7 (183085206186909) false).map Grid.toRows)
private def box27031_6_gram321_left : Option (Grid 12) := box27031_6_gram321_leftRows.map Grid.ofRows
private theorem box27031_6_gram321_left_eq : splitChild? row27031Orientation.signs box27031_6_gram321_run0 0 0 0 7 (183085206186909) false = box27031_6_gram321_left := by decide +kernel

private def box27031_6_gram321_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram321_run0 0 0 0 7 (183085206186909) true).map Grid.toRows)
private def box27031_6_gram321_right : Option (Grid 12) := box27031_6_gram321_rightRows.map Grid.ofRows
private theorem box27031_6_gram321_right_eq : splitChild? row27031Orientation.signs box27031_6_gram321_run0 0 0 0 7 (183085206186909) true = box27031_6_gram321_right := by decide +kernel

private def box27031_6_gram322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram321_left.bind (run row27031Orientation.signs 4 0xa471a47071407130))).map Grid.toRows)
private def box27031_6_gram322_run0 : Option (Grid 12) := box27031_6_gram322_run0Rows.map Grid.ofRows
private theorem box27031_6_gram322_run0_eq : (box27031_6_gram321_left.bind (run row27031Orientation.signs 4 0xa471a47071407130)) = box27031_6_gram322_run0 := by decide +kernel

private theorem box27031_6_gram322_run : box27031_6_gram321_left.bind (run row27031Orientation.signs 4 0xa471a47071407130) = box27031_6_gram322_run0 :=
  box27031_6_gram322_run0_eq

def box27031_6_gram322 : Tree 12 := .close 4 0xa471a47071407130
private theorem box27031_6_gram322_checked : box27031_6_gram322.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram321_left = true :=
  Tree.checkToFrom_close_eq box27031_6_gram322_run (by decide +kernel)

private def box27031_6_gram323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram321_right.bind (run row27031Orientation.signs 4 0x7420429792747420))).map Grid.toRows)
private def box27031_6_gram323_run0 : Option (Grid 12) := box27031_6_gram323_run0Rows.map Grid.ofRows
private theorem box27031_6_gram323_run0_eq : (box27031_6_gram321_right.bind (run row27031Orientation.signs 4 0x7420429792747420)) = box27031_6_gram323_run0 := by decide +kernel

private theorem box27031_6_gram323_run : box27031_6_gram321_right.bind (run row27031Orientation.signs 4 0x7420429792747420) = box27031_6_gram323_run0 :=
  box27031_6_gram323_run0_eq

def box27031_6_gram323 : Tree 12 := .close 4 0x7420429792747420
private theorem box27031_6_gram323_checked : box27031_6_gram323.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram321_right = true :=
  Tree.checkToFrom_close_eq box27031_6_gram323_run (by decide +kernel)

def box27031_6_gram321 : Tree 12 := .split 7 0x427042314230a13032a0a270a410 0 7 (183085206186909) box27031_6_gram322 box27031_6_gram323
private theorem box27031_6_gram321_checked : box27031_6_gram321.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram320_left = true :=
  Tree.checkToFrom_split_eq box27031_6_gram321_run box27031_6_gram321_left_eq box27031_6_gram321_right_eq box27031_6_gram322_checked box27031_6_gram323_checked

private def box27031_6_gram324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram320_right.bind (run row27031Orientation.signs 2 0xa130a410))).map Grid.toRows)
private def box27031_6_gram324_run0 : Option (Grid 12) := box27031_6_gram324_run0Rows.map Grid.ofRows
private theorem box27031_6_gram324_run0_eq : (box27031_6_gram320_right.bind (run row27031Orientation.signs 2 0xa130a410)) = box27031_6_gram324_run0 := by decide +kernel

private theorem box27031_6_gram324_run : box27031_6_gram320_right.bind (run row27031Orientation.signs 2 0xa130a410) = box27031_6_gram324_run0 :=
  box27031_6_gram324_run0_eq

private def box27031_6_gram324_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram324_run0 0 0 0 7 (183085206186909) false).map Grid.toRows)
private def box27031_6_gram324_left : Option (Grid 12) := box27031_6_gram324_leftRows.map Grid.ofRows
private theorem box27031_6_gram324_left_eq : splitChild? row27031Orientation.signs box27031_6_gram324_run0 0 0 0 7 (183085206186909) false = box27031_6_gram324_left := by decide +kernel

private def box27031_6_gram324_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram324_run0 0 0 0 7 (183085206186909) true).map Grid.toRows)
private def box27031_6_gram324_right : Option (Grid 12) := box27031_6_gram324_rightRows.map Grid.ofRows
private theorem box27031_6_gram324_right_eq : splitChild? row27031Orientation.signs box27031_6_gram324_run0 0 0 0 7 (183085206186909) true = box27031_6_gram324_right := by decide +kernel

private def box27031_6_gram325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram324_left.bind (run row27031Orientation.signs 9 0x4297927474a042a0a470a471a27071407130))).map Grid.toRows)
private def box27031_6_gram325_run0 : Option (Grid 12) := box27031_6_gram325_run0Rows.map Grid.ofRows
private theorem box27031_6_gram325_run0_eq : (box27031_6_gram324_left.bind (run row27031Orientation.signs 9 0x4297927474a042a0a470a471a27071407130)) = box27031_6_gram325_run0 := by decide +kernel

private theorem box27031_6_gram325_run : box27031_6_gram324_left.bind (run row27031Orientation.signs 9 0x4297927474a042a0a470a471a27071407130) = box27031_6_gram325_run0 :=
  box27031_6_gram325_run0_eq

def box27031_6_gram325 : Tree 12 := .close 9 0x4297927474a042a0a470a471a27071407130
private theorem box27031_6_gram325_checked : box27031_6_gram325.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram324_left = true :=
  Tree.checkToFrom_close_eq box27031_6_gram325_run (by decide +kernel)

private def box27031_6_gram326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram324_right.bind (run row27031Orientation.signs 10 0x7240742070a242a0a470a270a430a37073407320))).map Grid.toRows)
private def box27031_6_gram326_run0 : Option (Grid 12) := box27031_6_gram326_run0Rows.map Grid.ofRows
private theorem box27031_6_gram326_run0_eq : (box27031_6_gram324_right.bind (run row27031Orientation.signs 10 0x7240742070a242a0a470a270a430a37073407320)) = box27031_6_gram326_run0 := by decide +kernel

private theorem box27031_6_gram326_run : box27031_6_gram324_right.bind (run row27031Orientation.signs 10 0x7240742070a242a0a470a270a430a37073407320) = box27031_6_gram326_run0 :=
  box27031_6_gram326_run0_eq

def box27031_6_gram326 : Tree 12 := .close 10 0x7240742070a242a0a470a270a430a37073407320
private theorem box27031_6_gram326_checked : box27031_6_gram326.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram324_right = true :=
  Tree.checkToFrom_close_eq box27031_6_gram326_run (by decide +kernel)

def box27031_6_gram324 : Tree 12 := .split 2 0xa130a410 0 7 (183085206186909) box27031_6_gram325 box27031_6_gram326
private theorem box27031_6_gram324_checked : box27031_6_gram324.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram320_right = true :=
  Tree.checkToFrom_split_eq box27031_6_gram324_run box27031_6_gram324_left_eq box27031_6_gram324_right_eq box27031_6_gram325_checked box27031_6_gram326_checked

def box27031_6_gram320 : Tree 12 := .split 1 0x4297 0 10 (-88120842756982) box27031_6_gram321 box27031_6_gram324
private theorem box27031_6_gram320_checked : box27031_6_gram320.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram310_right = true :=
  Tree.checkToFrom_split_eq box27031_6_gram320_run box27031_6_gram320_left_eq box27031_6_gram320_right_eq box27031_6_gram321_checked box27031_6_gram324_checked

def box27031_6_gram310 : Tree 12 := .split 1 0x7320 4 7 (-66641564686245) box27031_6_gram311 box27031_6_gram320
private theorem box27031_6_gram310_checked : box27031_6_gram310.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram298_right = true :=
  Tree.checkToFrom_split_eq box27031_6_gram310_run box27031_6_gram310_left_eq box27031_6_gram310_right_eq box27031_6_gram311_checked box27031_6_gram320_checked

def box27031_6_gram298 : Tree 12 := .split 0 0x0 0 7 (159796477886776) box27031_6_gram299 box27031_6_gram310
private theorem box27031_6_gram298_checked : box27031_6_gram298.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram297_left = true :=
  Tree.checkToFrom_split_eq box27031_6_gram298_run box27031_6_gram298_left_eq box27031_6_gram298_right_eq box27031_6_gram299_checked box27031_6_gram310_checked

private theorem box27031_6_gram327_run : box27031_6_gram297_right.bind (run row27031Orientation.signs 0 0x0) = box27031_6_gram297_right :=
  run_from_zero row27031Orientation.signs 0 box27031_6_gram297_right

private def box27031_6_gram327_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram297_right 0 0 0 7 (159796477886776) false).map Grid.toRows)
private def box27031_6_gram327_left : Option (Grid 12) := box27031_6_gram327_leftRows.map Grid.ofRows
private theorem box27031_6_gram327_left_eq : splitChild? row27031Orientation.signs box27031_6_gram297_right 0 0 0 7 (159796477886776) false = box27031_6_gram327_left := by decide +kernel

private def box27031_6_gram327_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram297_right 0 0 0 7 (159796477886776) true).map Grid.toRows)
private def box27031_6_gram327_right : Option (Grid 12) := box27031_6_gram327_rightRows.map Grid.ofRows
private theorem box27031_6_gram327_right_eq : splitChild? row27031Orientation.signs box27031_6_gram297_right 0 0 0 7 (159796477886776) true = box27031_6_gram327_right := by decide +kernel

private def box27031_6_gram328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram327_left.bind (run row27031Orientation.signs 1 0x7120))).map Grid.toRows)
private def box27031_6_gram328_run0 : Option (Grid 12) := box27031_6_gram328_run0Rows.map Grid.ofRows
private theorem box27031_6_gram328_run0_eq : (box27031_6_gram327_left.bind (run row27031Orientation.signs 1 0x7120)) = box27031_6_gram328_run0 := by decide +kernel

private theorem box27031_6_gram328_run : box27031_6_gram327_left.bind (run row27031Orientation.signs 1 0x7120) = box27031_6_gram328_run0 :=
  box27031_6_gram328_run0_eq

private def box27031_6_gram328_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram328_run0 0 0 4 7 (-66641564686245) false).map Grid.toRows)
private def box27031_6_gram328_left : Option (Grid 12) := box27031_6_gram328_leftRows.map Grid.ofRows
private theorem box27031_6_gram328_left_eq : splitChild? row27031Orientation.signs box27031_6_gram328_run0 0 0 4 7 (-66641564686245) false = box27031_6_gram328_left := by decide +kernel

private def box27031_6_gram328_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram328_run0 0 0 4 7 (-66641564686245) true).map Grid.toRows)
private def box27031_6_gram328_right : Option (Grid 12) := box27031_6_gram328_rightRows.map Grid.ofRows
private theorem box27031_6_gram328_right_eq : splitChild? row27031Orientation.signs box27031_6_gram328_run0 0 0 4 7 (-66641564686245) true = box27031_6_gram328_right := by decide +kernel

private def box27031_6_gram329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram328_left.bind (run row27031Orientation.signs 1 0x7340))).map Grid.toRows)
private def box27031_6_gram329_run0 : Option (Grid 12) := box27031_6_gram329_run0Rows.map Grid.ofRows
private theorem box27031_6_gram329_run0_eq : (box27031_6_gram328_left.bind (run row27031Orientation.signs 1 0x7340)) = box27031_6_gram329_run0 := by decide +kernel

private theorem box27031_6_gram329_run : box27031_6_gram328_left.bind (run row27031Orientation.signs 1 0x7340) = box27031_6_gram329_run0 :=
  box27031_6_gram329_run0_eq

private def box27031_6_gram329_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram329_run0 0 0 0 10 (-40819606064957) false).map Grid.toRows)
private def box27031_6_gram329_left : Option (Grid 12) := box27031_6_gram329_leftRows.map Grid.ofRows
private theorem box27031_6_gram329_left_eq : splitChild? row27031Orientation.signs box27031_6_gram329_run0 0 0 0 10 (-40819606064957) false = box27031_6_gram329_left := by decide +kernel

private def box27031_6_gram329_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram329_run0 0 0 0 10 (-40819606064957) true).map Grid.toRows)
private def box27031_6_gram329_right : Option (Grid 12) := box27031_6_gram329_rightRows.map Grid.ofRows
private theorem box27031_6_gram329_right_eq : splitChild? row27031Orientation.signs box27031_6_gram329_run0 0 0 0 10 (-40819606064957) true = box27031_6_gram329_right := by decide +kernel

private def box27031_6_gram330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram329_left.bind (run row27031Orientation.signs 3 0xa430a130a410))).map Grid.toRows)
private def box27031_6_gram330_run0 : Option (Grid 12) := box27031_6_gram330_run0Rows.map Grid.ofRows
private theorem box27031_6_gram330_run0_eq : (box27031_6_gram329_left.bind (run row27031Orientation.signs 3 0xa430a130a410)) = box27031_6_gram330_run0 := by decide +kernel

private theorem box27031_6_gram330_run : box27031_6_gram329_left.bind (run row27031Orientation.signs 3 0xa430a130a410) = box27031_6_gram330_run0 :=
  box27031_6_gram330_run0_eq

private def box27031_6_gram330_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram330_run0 0 0 0 7 (136507749586643) false).map Grid.toRows)
private def box27031_6_gram330_left : Option (Grid 12) := box27031_6_gram330_leftRows.map Grid.ofRows
private theorem box27031_6_gram330_left_eq : splitChild? row27031Orientation.signs box27031_6_gram330_run0 0 0 0 7 (136507749586643) false = box27031_6_gram330_left := by decide +kernel

private def box27031_6_gram330_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram330_run0 0 0 0 7 (136507749586643) true).map Grid.toRows)
private def box27031_6_gram330_right : Option (Grid 12) := box27031_6_gram330_rightRows.map Grid.ofRows
private theorem box27031_6_gram330_right_eq : splitChild? row27031Orientation.signs box27031_6_gram330_run0 0 0 0 7 (136507749586643) true = box27031_6_gram330_right := by decide +kernel

private def box27031_6_gram331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram330_left.bind (run row27031Orientation.signs 5 0x4297927442a0a470a270))).map Grid.toRows)
private def box27031_6_gram331_run0 : Option (Grid 12) := box27031_6_gram331_run0Rows.map Grid.ofRows
private theorem box27031_6_gram331_run0_eq : (box27031_6_gram330_left.bind (run row27031Orientation.signs 5 0x4297927442a0a470a270)) = box27031_6_gram331_run0 := by decide +kernel

private theorem box27031_6_gram331_run : box27031_6_gram330_left.bind (run row27031Orientation.signs 5 0x4297927442a0a470a270) = box27031_6_gram331_run0 :=
  box27031_6_gram331_run0_eq

def box27031_6_gram331 : Tree 12 := .close 5 0x4297927442a0a470a270
private theorem box27031_6_gram331_checked : box27031_6_gram331.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram330_left = true :=
  Tree.checkToFrom_close_eq box27031_6_gram331_run (by decide +kernel)

private def box27031_6_gram332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram330_right.bind (run row27031Orientation.signs 9 0x4297927442a0a470a471a270714071307320))).map Grid.toRows)
private def box27031_6_gram332_run0 : Option (Grid 12) := box27031_6_gram332_run0Rows.map Grid.ofRows
private theorem box27031_6_gram332_run0_eq : (box27031_6_gram330_right.bind (run row27031Orientation.signs 9 0x4297927442a0a470a471a270714071307320)) = box27031_6_gram332_run0 := by decide +kernel

private theorem box27031_6_gram332_run : box27031_6_gram330_right.bind (run row27031Orientation.signs 9 0x4297927442a0a470a471a270714071307320) = box27031_6_gram332_run0 :=
  box27031_6_gram332_run0_eq

def box27031_6_gram332 : Tree 12 := .close 9 0x4297927442a0a470a471a270714071307320
private theorem box27031_6_gram332_checked : box27031_6_gram332.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram330_right = true :=
  Tree.checkToFrom_close_eq box27031_6_gram332_run (by decide +kernel)

def box27031_6_gram330 : Tree 12 := .split 3 0xa430a130a410 0 7 (136507749586643) box27031_6_gram331 box27031_6_gram332
private theorem box27031_6_gram330_checked : box27031_6_gram330.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram329_left = true :=
  Tree.checkToFrom_split_eq box27031_6_gram330_run box27031_6_gram330_left_eq box27031_6_gram330_right_eq box27031_6_gram331_checked box27031_6_gram332_checked

private def box27031_6_gram333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram329_right.bind (run row27031Orientation.signs 1 0xa430))).map Grid.toRows)
private def box27031_6_gram333_run0 : Option (Grid 12) := box27031_6_gram333_run0Rows.map Grid.ofRows
private theorem box27031_6_gram333_run0_eq : (box27031_6_gram329_right.bind (run row27031Orientation.signs 1 0xa430)) = box27031_6_gram333_run0 := by decide +kernel

private theorem box27031_6_gram333_run : box27031_6_gram329_right.bind (run row27031Orientation.signs 1 0xa430) = box27031_6_gram333_run0 :=
  box27031_6_gram333_run0_eq

private def box27031_6_gram333_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram333_run0 0 0 0 7 (136507749586643) false).map Grid.toRows)
private def box27031_6_gram333_left : Option (Grid 12) := box27031_6_gram333_leftRows.map Grid.ofRows
private theorem box27031_6_gram333_left_eq : splitChild? row27031Orientation.signs box27031_6_gram333_run0 0 0 0 7 (136507749586643) false = box27031_6_gram333_left := by decide +kernel

private def box27031_6_gram333_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram333_run0 0 0 0 7 (136507749586643) true).map Grid.toRows)
private def box27031_6_gram333_right : Option (Grid 12) := box27031_6_gram333_rightRows.map Grid.ofRows
private theorem box27031_6_gram333_right_eq : splitChild? row27031Orientation.signs box27031_6_gram333_run0 0 0 0 7 (136507749586643) true = box27031_6_gram333_right := by decide +kernel

private def box27031_6_gram334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram333_left.bind (run row27031Orientation.signs 6 0x74204297927442a0a470a270))).map Grid.toRows)
private def box27031_6_gram334_run0 : Option (Grid 12) := box27031_6_gram334_run0Rows.map Grid.ofRows
private theorem box27031_6_gram334_run0_eq : (box27031_6_gram333_left.bind (run row27031Orientation.signs 6 0x74204297927442a0a470a270)) = box27031_6_gram334_run0 := by decide +kernel

private theorem box27031_6_gram334_run : box27031_6_gram333_left.bind (run row27031Orientation.signs 6 0x74204297927442a0a470a270) = box27031_6_gram334_run0 :=
  box27031_6_gram334_run0_eq

def box27031_6_gram334 : Tree 12 := .close 6 0x74204297927442a0a470a270
private theorem box27031_6_gram334_checked : box27031_6_gram334.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram333_left = true :=
  Tree.checkToFrom_close_eq box27031_6_gram334_run (by decide +kernel)

private def box27031_6_gram335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram333_right.bind (run row27031Orientation.signs 6 0x74204297927442a0a470a270))).map Grid.toRows)
private def box27031_6_gram335_run0 : Option (Grid 12) := box27031_6_gram335_run0Rows.map Grid.ofRows
private theorem box27031_6_gram335_run0_eq : (box27031_6_gram333_right.bind (run row27031Orientation.signs 6 0x74204297927442a0a470a270)) = box27031_6_gram335_run0 := by decide +kernel

private theorem box27031_6_gram335_run : box27031_6_gram333_right.bind (run row27031Orientation.signs 6 0x74204297927442a0a470a270) = box27031_6_gram335_run0 :=
  box27031_6_gram335_run0_eq

def box27031_6_gram335 : Tree 12 := .close 6 0x74204297927442a0a470a270
private theorem box27031_6_gram335_checked : box27031_6_gram335.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram333_right = true :=
  Tree.checkToFrom_close_eq box27031_6_gram335_run (by decide +kernel)

def box27031_6_gram333 : Tree 12 := .split 1 0xa430 0 7 (136507749586643) box27031_6_gram334 box27031_6_gram335
private theorem box27031_6_gram333_checked : box27031_6_gram333.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram329_right = true :=
  Tree.checkToFrom_split_eq box27031_6_gram333_run box27031_6_gram333_left_eq box27031_6_gram333_right_eq box27031_6_gram334_checked box27031_6_gram335_checked

def box27031_6_gram329 : Tree 12 := .split 1 0x7340 0 10 (-40819606064957) box27031_6_gram330 box27031_6_gram333
private theorem box27031_6_gram329_checked : box27031_6_gram329.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram328_left = true :=
  Tree.checkToFrom_split_eq box27031_6_gram329_run box27031_6_gram329_left_eq box27031_6_gram329_right_eq box27031_6_gram330_checked box27031_6_gram333_checked

private theorem box27031_6_gram336_run : box27031_6_gram328_right.bind (run row27031Orientation.signs 0 0x0) = box27031_6_gram328_right :=
  run_from_zero row27031Orientation.signs 0 box27031_6_gram328_right

private def box27031_6_gram336_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram328_right 0 0 0 10 (-40819606064957) false).map Grid.toRows)
private def box27031_6_gram336_left : Option (Grid 12) := box27031_6_gram336_leftRows.map Grid.ofRows
private theorem box27031_6_gram336_left_eq : splitChild? row27031Orientation.signs box27031_6_gram328_right 0 0 0 10 (-40819606064957) false = box27031_6_gram336_left := by decide +kernel

private def box27031_6_gram336_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram328_right 0 0 0 10 (-40819606064957) true).map Grid.toRows)
private def box27031_6_gram336_right : Option (Grid 12) := box27031_6_gram336_rightRows.map Grid.ofRows
private theorem box27031_6_gram336_right_eq : splitChild? row27031Orientation.signs box27031_6_gram328_right 0 0 0 10 (-40819606064957) true = box27031_6_gram336_right := by decide +kernel

private def box27031_6_gram337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram336_left.bind (run row27031Orientation.signs 3 0xa430a130a410))).map Grid.toRows)
private def box27031_6_gram337_run0 : Option (Grid 12) := box27031_6_gram337_run0Rows.map Grid.ofRows
private theorem box27031_6_gram337_run0_eq : (box27031_6_gram336_left.bind (run row27031Orientation.signs 3 0xa430a130a410)) = box27031_6_gram337_run0 := by decide +kernel

private theorem box27031_6_gram337_run : box27031_6_gram336_left.bind (run row27031Orientation.signs 3 0xa430a130a410) = box27031_6_gram337_run0 :=
  box27031_6_gram337_run0_eq

private def box27031_6_gram337_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram337_run0 0 0 4 7 (-43352836386112) false).map Grid.toRows)
private def box27031_6_gram337_left : Option (Grid 12) := box27031_6_gram337_leftRows.map Grid.ofRows
private theorem box27031_6_gram337_left_eq : splitChild? row27031Orientation.signs box27031_6_gram337_run0 0 0 4 7 (-43352836386112) false = box27031_6_gram337_left := by decide +kernel

private def box27031_6_gram337_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram337_run0 0 0 4 7 (-43352836386112) true).map Grid.toRows)
private def box27031_6_gram337_right : Option (Grid 12) := box27031_6_gram337_rightRows.map Grid.ofRows
private theorem box27031_6_gram337_right_eq : splitChild? row27031Orientation.signs box27031_6_gram337_run0 0 0 4 7 (-43352836386112) true = box27031_6_gram337_right := by decide +kernel

private def box27031_6_gram338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram337_left.bind (run row27031Orientation.signs 1 0x4297))).map Grid.toRows)
private def box27031_6_gram338_run0 : Option (Grid 12) := box27031_6_gram338_run0Rows.map Grid.ofRows
private theorem box27031_6_gram338_run0_eq : (box27031_6_gram337_left.bind (run row27031Orientation.signs 1 0x4297)) = box27031_6_gram338_run0 := by decide +kernel

private theorem box27031_6_gram338_run : box27031_6_gram337_left.bind (run row27031Orientation.signs 1 0x4297) = box27031_6_gram338_run0 :=
  box27031_6_gram338_run0_eq

private def box27031_6_gram338_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram338_run0 0 0 0 7 (136507749586643) false).map Grid.toRows)
private def box27031_6_gram338_left : Option (Grid 12) := box27031_6_gram338_leftRows.map Grid.ofRows
private theorem box27031_6_gram338_left_eq : splitChild? row27031Orientation.signs box27031_6_gram338_run0 0 0 0 7 (136507749586643) false = box27031_6_gram338_left := by decide +kernel

private def box27031_6_gram338_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram338_run0 0 0 0 7 (136507749586643) true).map Grid.toRows)
private def box27031_6_gram338_right : Option (Grid 12) := box27031_6_gram338_rightRows.map Grid.ofRows
private theorem box27031_6_gram338_right_eq : splitChild? row27031Orientation.signs box27031_6_gram338_run0 0 0 0 7 (136507749586643) true = box27031_6_gram338_right := by decide +kernel

private def box27031_6_gram339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram338_left.bind (run row27031Orientation.signs 6 0xa294a974927442a0a470a270))).map Grid.toRows)
private def box27031_6_gram339_run0 : Option (Grid 12) := box27031_6_gram339_run0Rows.map Grid.ofRows
private theorem box27031_6_gram339_run0_eq : (box27031_6_gram338_left.bind (run row27031Orientation.signs 6 0xa294a974927442a0a470a270)) = box27031_6_gram339_run0 := by decide +kernel

private theorem box27031_6_gram339_run : box27031_6_gram338_left.bind (run row27031Orientation.signs 6 0xa294a974927442a0a470a270) = box27031_6_gram339_run0 :=
  box27031_6_gram339_run0_eq

def box27031_6_gram339 : Tree 12 := .close 6 0xa294a974927442a0a470a270
private theorem box27031_6_gram339_checked : box27031_6_gram339.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram338_left = true :=
  Tree.checkToFrom_close_eq box27031_6_gram339_run (by decide +kernel)

private def box27031_6_gram340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram338_right.bind (run row27031Orientation.signs 4 0x704242a0a470a270))).map Grid.toRows)
private def box27031_6_gram340_run0 : Option (Grid 12) := box27031_6_gram340_run0Rows.map Grid.ofRows
private theorem box27031_6_gram340_run0_eq : (box27031_6_gram338_right.bind (run row27031Orientation.signs 4 0x704242a0a470a270)) = box27031_6_gram340_run0 := by decide +kernel

private theorem box27031_6_gram340_run : box27031_6_gram338_right.bind (run row27031Orientation.signs 4 0x704242a0a470a270) = box27031_6_gram340_run0 :=
  box27031_6_gram340_run0_eq

def box27031_6_gram340 : Tree 12 := .close 4 0x704242a0a470a270
private theorem box27031_6_gram340_checked : box27031_6_gram340.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram338_right = true :=
  Tree.checkToFrom_close_eq box27031_6_gram340_run (by decide +kernel)

def box27031_6_gram338 : Tree 12 := .split 1 0x4297 0 7 (136507749586643) box27031_6_gram339 box27031_6_gram340
private theorem box27031_6_gram338_checked : box27031_6_gram338.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram337_left = true :=
  Tree.checkToFrom_split_eq box27031_6_gram338_run box27031_6_gram338_left_eq box27031_6_gram338_right_eq box27031_6_gram339_checked box27031_6_gram340_checked

private def box27031_6_gram341_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram337_right.bind (run row27031Orientation.signs 10 0xa074704242a0a270a47171407130429773417140))).map Grid.toRows)
private def box27031_6_gram341_run0 : Option (Grid 12) := box27031_6_gram341_run0Rows.map Grid.ofRows
private theorem box27031_6_gram341_run0_eq : (box27031_6_gram337_right.bind (run row27031Orientation.signs 10 0xa074704242a0a270a47171407130429773417140)) = box27031_6_gram341_run0 := by decide +kernel

private theorem box27031_6_gram341_run : box27031_6_gram337_right.bind (run row27031Orientation.signs 10 0xa074704242a0a270a47171407130429773417140) = box27031_6_gram341_run0 :=
  box27031_6_gram341_run0_eq

def box27031_6_gram341 : Tree 12 := .close 10 0xa074704242a0a270a47171407130429773417140
private theorem box27031_6_gram341_checked : box27031_6_gram341.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram337_right = true :=
  Tree.checkToFrom_close_eq box27031_6_gram341_run (by decide +kernel)

def box27031_6_gram337 : Tree 12 := .split 3 0xa430a130a410 4 7 (-43352836386112) box27031_6_gram338 box27031_6_gram341
private theorem box27031_6_gram337_checked : box27031_6_gram337.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram336_left = true :=
  Tree.checkToFrom_split_eq box27031_6_gram337_run box27031_6_gram337_left_eq box27031_6_gram337_right_eq box27031_6_gram338_checked box27031_6_gram341_checked

private def box27031_6_gram342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram336_right.bind (run row27031Orientation.signs 5 0x80a3a270a430a130a410))).map Grid.toRows)
private def box27031_6_gram342_run0 : Option (Grid 12) := box27031_6_gram342_run0Rows.map Grid.ofRows
private theorem box27031_6_gram342_run0_eq : (box27031_6_gram336_right.bind (run row27031Orientation.signs 5 0x80a3a270a430a130a410)) = box27031_6_gram342_run0 := by decide +kernel

private theorem box27031_6_gram342_run : box27031_6_gram336_right.bind (run row27031Orientation.signs 5 0x80a3a270a430a130a410) = box27031_6_gram342_run0 :=
  box27031_6_gram342_run0_eq

private def box27031_6_gram342_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram342_run0 0 0 4 7 (-43352836386112) false).map Grid.toRows)
private def box27031_6_gram342_left : Option (Grid 12) := box27031_6_gram342_leftRows.map Grid.ofRows
private theorem box27031_6_gram342_left_eq : splitChild? row27031Orientation.signs box27031_6_gram342_run0 0 0 4 7 (-43352836386112) false = box27031_6_gram342_left := by decide +kernel

private def box27031_6_gram342_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram342_run0 0 0 4 7 (-43352836386112) true).map Grid.toRows)
private def box27031_6_gram342_right : Option (Grid 12) := box27031_6_gram342_rightRows.map Grid.ofRows
private theorem box27031_6_gram342_right_eq : splitChild? row27031Orientation.signs box27031_6_gram342_run0 0 0 4 7 (-43352836386112) true = box27031_6_gram342_right := by decide +kernel

private def box27031_6_gram343_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram342_left.bind (run row27031Orientation.signs 1 0x4297))).map Grid.toRows)
private def box27031_6_gram343_run0 : Option (Grid 12) := box27031_6_gram343_run0Rows.map Grid.ofRows
private theorem box27031_6_gram343_run0_eq : (box27031_6_gram342_left.bind (run row27031Orientation.signs 1 0x4297)) = box27031_6_gram343_run0 := by decide +kernel

private theorem box27031_6_gram343_run : box27031_6_gram342_left.bind (run row27031Orientation.signs 1 0x4297) = box27031_6_gram343_run0 :=
  box27031_6_gram343_run0_eq

private def box27031_6_gram343_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram343_run0 0 0 0 7 (136507749586643) false).map Grid.toRows)
private def box27031_6_gram343_left : Option (Grid 12) := box27031_6_gram343_leftRows.map Grid.ofRows
private theorem box27031_6_gram343_left_eq : splitChild? row27031Orientation.signs box27031_6_gram343_run0 0 0 0 7 (136507749586643) false = box27031_6_gram343_left := by decide +kernel

private def box27031_6_gram343_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram343_run0 0 0 0 7 (136507749586643) true).map Grid.toRows)
private def box27031_6_gram343_right : Option (Grid 12) := box27031_6_gram343_rightRows.map Grid.ofRows
private theorem box27031_6_gram343_right_eq : splitChild? row27031Orientation.signs box27031_6_gram343_run0 0 0 0 7 (136507749586643) true = box27031_6_gram343_right := by decide +kernel

private def box27031_6_gram344_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram343_left.bind (run row27031Orientation.signs 4 0x4297927442a0a470))).map Grid.toRows)
private def box27031_6_gram344_run0 : Option (Grid 12) := box27031_6_gram344_run0Rows.map Grid.ofRows
private theorem box27031_6_gram344_run0_eq : (box27031_6_gram343_left.bind (run row27031Orientation.signs 4 0x4297927442a0a470)) = box27031_6_gram344_run0 := by decide +kernel

private theorem box27031_6_gram344_run : box27031_6_gram343_left.bind (run row27031Orientation.signs 4 0x4297927442a0a470) = box27031_6_gram344_run0 :=
  box27031_6_gram344_run0_eq

def box27031_6_gram344 : Tree 12 := .close 4 0x4297927442a0a470
private theorem box27031_6_gram344_checked : box27031_6_gram344.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram343_left = true :=
  Tree.checkToFrom_close_eq box27031_6_gram344_run (by decide +kernel)

private def box27031_6_gram345_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram343_right.bind (run row27031Orientation.signs 3 0x407242a0a470))).map Grid.toRows)
private def box27031_6_gram345_run0 : Option (Grid 12) := box27031_6_gram345_run0Rows.map Grid.ofRows
private theorem box27031_6_gram345_run0_eq : (box27031_6_gram343_right.bind (run row27031Orientation.signs 3 0x407242a0a470)) = box27031_6_gram345_run0 := by decide +kernel

private theorem box27031_6_gram345_run : box27031_6_gram343_right.bind (run row27031Orientation.signs 3 0x407242a0a470) = box27031_6_gram345_run0 :=
  box27031_6_gram345_run0_eq

def box27031_6_gram345 : Tree 12 := .close 3 0x407242a0a470
private theorem box27031_6_gram345_checked : box27031_6_gram345.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram343_right = true :=
  Tree.checkToFrom_close_eq box27031_6_gram345_run (by decide +kernel)

def box27031_6_gram343 : Tree 12 := .split 1 0x4297 0 7 (136507749586643) box27031_6_gram344 box27031_6_gram345
private theorem box27031_6_gram343_checked : box27031_6_gram343.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram342_left = true :=
  Tree.checkToFrom_split_eq box27031_6_gram343_run box27031_6_gram343_left_eq box27031_6_gram343_right_eq box27031_6_gram344_checked box27031_6_gram345_checked

private def box27031_6_gram346_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram342_right.bind (run row27031Orientation.signs 12 0xa074704242a0a4808043a471847171407130429773417140))).map Grid.toRows)
private def box27031_6_gram346_run0 : Option (Grid 12) := box27031_6_gram346_run0Rows.map Grid.ofRows
private theorem box27031_6_gram346_run0_eq : (box27031_6_gram342_right.bind (run row27031Orientation.signs 12 0xa074704242a0a4808043a471847171407130429773417140)) = box27031_6_gram346_run0 := by decide +kernel

private theorem box27031_6_gram346_run : box27031_6_gram342_right.bind (run row27031Orientation.signs 12 0xa074704242a0a4808043a471847171407130429773417140) = box27031_6_gram346_run0 :=
  box27031_6_gram346_run0_eq

def box27031_6_gram346 : Tree 12 := .close 12 0xa074704242a0a4808043a471847171407130429773417140
private theorem box27031_6_gram346_checked : box27031_6_gram346.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram342_right = true :=
  Tree.checkToFrom_close_eq box27031_6_gram346_run (by decide +kernel)

def box27031_6_gram342 : Tree 12 := .split 5 0x80a3a270a430a130a410 4 7 (-43352836386112) box27031_6_gram343 box27031_6_gram346
private theorem box27031_6_gram342_checked : box27031_6_gram342.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram336_right = true :=
  Tree.checkToFrom_split_eq box27031_6_gram342_run box27031_6_gram342_left_eq box27031_6_gram342_right_eq box27031_6_gram343_checked box27031_6_gram346_checked

def box27031_6_gram336 : Tree 12 := .split 0 0x0 0 10 (-40819606064957) box27031_6_gram337 box27031_6_gram342
private theorem box27031_6_gram336_checked : box27031_6_gram336.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram328_right = true :=
  Tree.checkToFrom_split_eq box27031_6_gram336_run box27031_6_gram336_left_eq box27031_6_gram336_right_eq box27031_6_gram337_checked box27031_6_gram342_checked

def box27031_6_gram328 : Tree 12 := .split 1 0x7120 4 7 (-66641564686245) box27031_6_gram329 box27031_6_gram336
private theorem box27031_6_gram328_checked : box27031_6_gram328.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram327_left = true :=
  Tree.checkToFrom_split_eq box27031_6_gram328_run box27031_6_gram328_left_eq box27031_6_gram328_right_eq box27031_6_gram329_checked box27031_6_gram336_checked

private def box27031_6_gram347_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram327_right.bind (run row27031Orientation.signs 1 0x7320))).map Grid.toRows)
private def box27031_6_gram347_run0 : Option (Grid 12) := box27031_6_gram347_run0Rows.map Grid.ofRows
private theorem box27031_6_gram347_run0_eq : (box27031_6_gram327_right.bind (run row27031Orientation.signs 1 0x7320)) = box27031_6_gram347_run0 := by decide +kernel

private theorem box27031_6_gram347_run : box27031_6_gram327_right.bind (run row27031Orientation.signs 1 0x7320) = box27031_6_gram347_run0 :=
  box27031_6_gram347_run0_eq

private def box27031_6_gram347_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram347_run0 0 0 4 7 (-66641564686245) false).map Grid.toRows)
private def box27031_6_gram347_left : Option (Grid 12) := box27031_6_gram347_leftRows.map Grid.ofRows
private theorem box27031_6_gram347_left_eq : splitChild? row27031Orientation.signs box27031_6_gram347_run0 0 0 4 7 (-66641564686245) false = box27031_6_gram347_left := by decide +kernel

private def box27031_6_gram347_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram347_run0 0 0 4 7 (-66641564686245) true).map Grid.toRows)
private def box27031_6_gram347_right : Option (Grid 12) := box27031_6_gram347_rightRows.map Grid.ofRows
private theorem box27031_6_gram347_right_eq : splitChild? row27031Orientation.signs box27031_6_gram347_run0 0 0 4 7 (-66641564686245) true = box27031_6_gram347_right := by decide +kernel

private def box27031_6_gram348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram347_left.bind (run row27031Orientation.signs 1 0x4297))).map Grid.toRows)
private def box27031_6_gram348_run0 : Option (Grid 12) := box27031_6_gram348_run0Rows.map Grid.ofRows
private theorem box27031_6_gram348_run0_eq : (box27031_6_gram347_left.bind (run row27031Orientation.signs 1 0x4297)) = box27031_6_gram348_run0 := by decide +kernel

private theorem box27031_6_gram348_run : box27031_6_gram347_left.bind (run row27031Orientation.signs 1 0x4297) = box27031_6_gram348_run0 :=
  box27031_6_gram348_run0_eq

private def box27031_6_gram348_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram348_run0 0 0 0 7 (183085206186909) false).map Grid.toRows)
private def box27031_6_gram348_left : Option (Grid 12) := box27031_6_gram348_leftRows.map Grid.ofRows
private theorem box27031_6_gram348_left_eq : splitChild? row27031Orientation.signs box27031_6_gram348_run0 0 0 0 7 (183085206186909) false = box27031_6_gram348_left := by decide +kernel

private def box27031_6_gram348_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram348_run0 0 0 0 7 (183085206186909) true).map Grid.toRows)
private def box27031_6_gram348_right : Option (Grid 12) := box27031_6_gram348_rightRows.map Grid.ofRows
private theorem box27031_6_gram348_right_eq : splitChild? row27031Orientation.signs box27031_6_gram348_run0 0 0 0 7 (183085206186909) true = box27031_6_gram348_right := by decide +kernel

private def box27031_6_gram349_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram348_left.bind (run row27031Orientation.signs 5 0x42a0a270423032707340))).map Grid.toRows)
private def box27031_6_gram349_run0 : Option (Grid 12) := box27031_6_gram349_run0Rows.map Grid.ofRows
private theorem box27031_6_gram349_run0_eq : (box27031_6_gram348_left.bind (run row27031Orientation.signs 5 0x42a0a270423032707340)) = box27031_6_gram349_run0 := by decide +kernel

private theorem box27031_6_gram349_run : box27031_6_gram348_left.bind (run row27031Orientation.signs 5 0x42a0a270423032707340) = box27031_6_gram349_run0 :=
  box27031_6_gram349_run0_eq

private def box27031_6_gram349_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram349_run0 0 0 4 7 (-89930292986378) false).map Grid.toRows)
private def box27031_6_gram349_left : Option (Grid 12) := box27031_6_gram349_leftRows.map Grid.ofRows
private theorem box27031_6_gram349_left_eq : splitChild? row27031Orientation.signs box27031_6_gram349_run0 0 0 4 7 (-89930292986378) false = box27031_6_gram349_left := by decide +kernel

private def box27031_6_gram349_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram349_run0 0 0 4 7 (-89930292986378) true).map Grid.toRows)
private def box27031_6_gram349_right : Option (Grid 12) := box27031_6_gram349_rightRows.map Grid.ofRows
private theorem box27031_6_gram349_right_eq : splitChild? row27031Orientation.signs box27031_6_gram349_run0 0 0 4 7 (-89930292986378) true = box27031_6_gram349_right := by decide +kernel

private def box27031_6_gram350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram349_left.bind (run row27031Orientation.signs 4 0x7420429792744270))).map Grid.toRows)
private def box27031_6_gram350_run0 : Option (Grid 12) := box27031_6_gram350_run0Rows.map Grid.ofRows
private theorem box27031_6_gram350_run0_eq : (box27031_6_gram349_left.bind (run row27031Orientation.signs 4 0x7420429792744270)) = box27031_6_gram350_run0 := by decide +kernel

private theorem box27031_6_gram350_run : box27031_6_gram349_left.bind (run row27031Orientation.signs 4 0x7420429792744270) = box27031_6_gram350_run0 :=
  box27031_6_gram350_run0_eq

def box27031_6_gram350 : Tree 12 := .close 4 0x7420429792744270
private theorem box27031_6_gram350_checked : box27031_6_gram350.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram349_left = true :=
  Tree.checkToFrom_close_eq box27031_6_gram350_run (by decide +kernel)

private def box27031_6_gram351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram349_right.bind (run row27031Orientation.signs 3 0x429792744270))).map Grid.toRows)
private def box27031_6_gram351_run0 : Option (Grid 12) := box27031_6_gram351_run0Rows.map Grid.ofRows
private theorem box27031_6_gram351_run0_eq : (box27031_6_gram349_right.bind (run row27031Orientation.signs 3 0x429792744270)) = box27031_6_gram351_run0 := by decide +kernel

private theorem box27031_6_gram351_run : box27031_6_gram349_right.bind (run row27031Orientation.signs 3 0x429792744270) = box27031_6_gram351_run0 :=
  box27031_6_gram351_run0_eq

def box27031_6_gram351 : Tree 12 := .close 3 0x429792744270
private theorem box27031_6_gram351_checked : box27031_6_gram351.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram349_right = true :=
  Tree.checkToFrom_close_eq box27031_6_gram351_run (by decide +kernel)

def box27031_6_gram349 : Tree 12 := .split 5 0x42a0a270423032707340 4 7 (-89930292986378) box27031_6_gram350 box27031_6_gram351
private theorem box27031_6_gram349_checked : box27031_6_gram349.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram348_left = true :=
  Tree.checkToFrom_split_eq box27031_6_gram349_run box27031_6_gram349_left_eq box27031_6_gram349_right_eq box27031_6_gram350_checked box27031_6_gram351_checked

private def box27031_6_gram352_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram348_right.bind (run row27031Orientation.signs 24 0x4297923142a021a0a470a27032707340a430a13021309374917470a2a072a2703270713070a2a072a270734071407320))).map Grid.toRows)
private def box27031_6_gram352_run0 : Option (Grid 12) := box27031_6_gram352_run0Rows.map Grid.ofRows
private theorem box27031_6_gram352_run0_eq : (box27031_6_gram348_right.bind (run row27031Orientation.signs 24 0x4297923142a021a0a470a27032707340a430a13021309374917470a2a072a2703270713070a2a072a270734071407320)) = box27031_6_gram352_run0 := by decide +kernel

private theorem box27031_6_gram352_run : box27031_6_gram348_right.bind (run row27031Orientation.signs 24 0x4297923142a021a0a470a27032707340a430a13021309374917470a2a072a2703270713070a2a072a270734071407320) = box27031_6_gram352_run0 :=
  box27031_6_gram352_run0_eq

def box27031_6_gram352 : Tree 12 := .close 24 0x4297923142a021a0a470a27032707340a430a13021309374917470a2a072a2703270713070a2a072a270734071407320
private theorem box27031_6_gram352_checked : box27031_6_gram352.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram348_right = true :=
  Tree.checkToFrom_close_eq box27031_6_gram352_run (by decide +kernel)

def box27031_6_gram348 : Tree 12 := .split 1 0x4297 0 7 (183085206186909) box27031_6_gram349 box27031_6_gram352
private theorem box27031_6_gram348_checked : box27031_6_gram348.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram347_left = true :=
  Tree.checkToFrom_split_eq box27031_6_gram348_run box27031_6_gram348_left_eq box27031_6_gram348_right_eq box27031_6_gram349_checked box27031_6_gram352_checked

private def box27031_6_gram353_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram347_right.bind (run row27031Orientation.signs 1 0x4297))).map Grid.toRows)
private def box27031_6_gram353_run0 : Option (Grid 12) := box27031_6_gram353_run0Rows.map Grid.ofRows
private theorem box27031_6_gram353_run0_eq : (box27031_6_gram347_right.bind (run row27031Orientation.signs 1 0x4297)) = box27031_6_gram353_run0 := by decide +kernel

private theorem box27031_6_gram353_run : box27031_6_gram347_right.bind (run row27031Orientation.signs 1 0x4297) = box27031_6_gram353_run0 :=
  box27031_6_gram353_run0_eq

private def box27031_6_gram353_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram353_run0 0 0 0 7 (183085206186909) false).map Grid.toRows)
private def box27031_6_gram353_left : Option (Grid 12) := box27031_6_gram353_leftRows.map Grid.ofRows
private theorem box27031_6_gram353_left_eq : splitChild? row27031Orientation.signs box27031_6_gram353_run0 0 0 0 7 (183085206186909) false = box27031_6_gram353_left := by decide +kernel

private def box27031_6_gram353_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram353_run0 0 0 0 7 (183085206186909) true).map Grid.toRows)
private def box27031_6_gram353_right : Option (Grid 12) := box27031_6_gram353_rightRows.map Grid.ofRows
private theorem box27031_6_gram353_right_eq : splitChild? row27031Orientation.signs box27031_6_gram353_run0 0 0 0 7 (183085206186909) true = box27031_6_gram353_right := by decide +kernel

private def box27031_6_gram354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram353_left.bind (run row27031Orientation.signs 10 0x7420429774204270423032707341734071407130))).map Grid.toRows)
private def box27031_6_gram354_run0 : Option (Grid 12) := box27031_6_gram354_run0Rows.map Grid.ofRows
private theorem box27031_6_gram354_run0_eq : (box27031_6_gram353_left.bind (run row27031Orientation.signs 10 0x7420429774204270423032707341734071407130)) = box27031_6_gram354_run0 := by decide +kernel

private theorem box27031_6_gram354_run : box27031_6_gram353_left.bind (run row27031Orientation.signs 10 0x7420429774204270423032707341734071407130) = box27031_6_gram354_run0 :=
  box27031_6_gram354_run0_eq

def box27031_6_gram354 : Tree 12 := .close 10 0x7420429774204270423032707341734071407130
private theorem box27031_6_gram354_checked : box27031_6_gram354.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram353_left = true :=
  Tree.checkToFrom_close_eq box27031_6_gram354_run (by decide +kernel)

private def box27031_6_gram355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram353_right.bind (run row27031Orientation.signs 11 0x7240742070a2a2704270423070a2a270327073407320))).map Grid.toRows)
private def box27031_6_gram355_run0 : Option (Grid 12) := box27031_6_gram355_run0Rows.map Grid.ofRows
private theorem box27031_6_gram355_run0_eq : (box27031_6_gram353_right.bind (run row27031Orientation.signs 11 0x7240742070a2a2704270423070a2a270327073407320)) = box27031_6_gram355_run0 := by decide +kernel

private theorem box27031_6_gram355_run : box27031_6_gram353_right.bind (run row27031Orientation.signs 11 0x7240742070a2a2704270423070a2a270327073407320) = box27031_6_gram355_run0 :=
  box27031_6_gram355_run0_eq

def box27031_6_gram355 : Tree 12 := .close 11 0x7240742070a2a2704270423070a2a270327073407320
private theorem box27031_6_gram355_checked : box27031_6_gram355.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram353_right = true :=
  Tree.checkToFrom_close_eq box27031_6_gram355_run (by decide +kernel)

def box27031_6_gram353 : Tree 12 := .split 1 0x4297 0 7 (183085206186909) box27031_6_gram354 box27031_6_gram355
private theorem box27031_6_gram353_checked : box27031_6_gram353.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram347_right = true :=
  Tree.checkToFrom_split_eq box27031_6_gram353_run box27031_6_gram353_left_eq box27031_6_gram353_right_eq box27031_6_gram354_checked box27031_6_gram355_checked

def box27031_6_gram347 : Tree 12 := .split 1 0x7320 4 7 (-66641564686245) box27031_6_gram348 box27031_6_gram353
private theorem box27031_6_gram347_checked : box27031_6_gram347.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram327_right = true :=
  Tree.checkToFrom_split_eq box27031_6_gram347_run box27031_6_gram347_left_eq box27031_6_gram347_right_eq box27031_6_gram348_checked box27031_6_gram353_checked

def box27031_6_gram327 : Tree 12 := .split 0 0x0 0 7 (159796477886776) box27031_6_gram328 box27031_6_gram347
private theorem box27031_6_gram327_checked : box27031_6_gram327.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram297_right = true :=
  Tree.checkToFrom_split_eq box27031_6_gram327_run box27031_6_gram327_left_eq box27031_6_gram327_right_eq box27031_6_gram328_checked box27031_6_gram347_checked

def box27031_6_gram297 : Tree 12 := .split 0 0x0 0 10 (-64470224410969) box27031_6_gram298 box27031_6_gram327
theorem box27031_6_gram297_checked : box27031_6_gram297.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram223_right = true :=
  Tree.checkToFrom_split_eq box27031_6_gram297_run box27031_6_gram297_left_eq box27031_6_gram297_right_eq box27031_6_gram298_checked box27031_6_gram327_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
