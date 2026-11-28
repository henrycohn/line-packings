module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box03.Bounds

/-! # Gram checks for row 27031 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27031_3_gram301_run : box27031_3_gram225_right.bind (run row27031Orientation.signs 0 0x0) = box27031_3_gram225_right :=
  run_from_zero row27031Orientation.signs 0 box27031_3_gram225_right

private def box27031_3_gram301_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram225_right 0 0 0 10 (-62473175381809) false).map Grid.toRows)
private def box27031_3_gram301_left : Option (Grid 12) := box27031_3_gram301_leftRows.map Grid.ofRows
private theorem box27031_3_gram301_left_eq : splitChild? row27031Orientation.signs box27031_3_gram225_right 0 0 0 10 (-62473175381809) false = box27031_3_gram301_left := by decide +kernel

private def box27031_3_gram301_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram225_right 0 0 0 10 (-62473175381809) true).map Grid.toRows)
private def box27031_3_gram301_right : Option (Grid 12) := box27031_3_gram301_rightRows.map Grid.ofRows
private theorem box27031_3_gram301_right_eq : splitChild? row27031Orientation.signs box27031_3_gram225_right 0 0 0 10 (-62473175381809) true = box27031_3_gram301_right := by decide +kernel

private def box27031_3_gram302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram301_left.bind (run row27031Orientation.signs 2 0xa130a410))).map Grid.toRows)
private def box27031_3_gram302_run0 : Option (Grid 12) := box27031_3_gram302_run0Rows.map Grid.ofRows
private theorem box27031_3_gram302_run0_eq : (box27031_3_gram301_left.bind (run row27031Orientation.signs 2 0xa130a410)) = box27031_3_gram302_run0 := by decide +kernel

private theorem box27031_3_gram302_run : box27031_3_gram301_left.bind (run row27031Orientation.signs 2 0xa130a410) = box27031_3_gram302_run0 :=
  box27031_3_gram302_run0_eq

private def box27031_3_gram302_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram302_run0 0 0 0 7 (158156286363844) false).map Grid.toRows)
private def box27031_3_gram302_left : Option (Grid 12) := box27031_3_gram302_leftRows.map Grid.ofRows
private theorem box27031_3_gram302_left_eq : splitChild? row27031Orientation.signs box27031_3_gram302_run0 0 0 0 7 (158156286363844) false = box27031_3_gram302_left := by decide +kernel

private def box27031_3_gram302_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram302_run0 0 0 0 7 (158156286363844) true).map Grid.toRows)
private def box27031_3_gram302_right : Option (Grid 12) := box27031_3_gram302_rightRows.map Grid.ofRows
private theorem box27031_3_gram302_right_eq : splitChild? row27031Orientation.signs box27031_3_gram302_run0 0 0 0 7 (158156286363844) true = box27031_3_gram302_right := by decide +kernel

private def box27031_3_gram303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram302_left.bind (run row27031Orientation.signs 2 0x73407120))).map Grid.toRows)
private def box27031_3_gram303_run0 : Option (Grid 12) := box27031_3_gram303_run0Rows.map Grid.ofRows
private theorem box27031_3_gram303_run0_eq : (box27031_3_gram302_left.bind (run row27031Orientation.signs 2 0x73407120)) = box27031_3_gram303_run0 := by decide +kernel

private theorem box27031_3_gram303_run : box27031_3_gram302_left.bind (run row27031Orientation.signs 2 0x73407120) = box27031_3_gram303_run0 :=
  box27031_3_gram303_run0_eq

private def box27031_3_gram303_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram303_run0 0 0 4 7 (-63937605559043) false).map Grid.toRows)
private def box27031_3_gram303_left : Option (Grid 12) := box27031_3_gram303_leftRows.map Grid.ofRows
private theorem box27031_3_gram303_left_eq : splitChild? row27031Orientation.signs box27031_3_gram303_run0 0 0 4 7 (-63937605559043) false = box27031_3_gram303_left := by decide +kernel

private def box27031_3_gram303_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram303_run0 0 0 4 7 (-63937605559043) true).map Grid.toRows)
private def box27031_3_gram303_right : Option (Grid 12) := box27031_3_gram303_rightRows.map Grid.ofRows
private theorem box27031_3_gram303_right_eq : splitChild? row27031Orientation.signs box27031_3_gram303_run0 0 0 4 7 (-63937605559043) true = box27031_3_gram303_right := by decide +kernel

private def box27031_3_gram304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram303_left.bind (run row27031Orientation.signs 1 0x4297))).map Grid.toRows)
private def box27031_3_gram304_run0 : Option (Grid 12) := box27031_3_gram304_run0Rows.map Grid.ofRows
private theorem box27031_3_gram304_run0_eq : (box27031_3_gram303_left.bind (run row27031Orientation.signs 1 0x4297)) = box27031_3_gram304_run0 := by decide +kernel

private theorem box27031_3_gram304_run : box27031_3_gram303_left.bind (run row27031Orientation.signs 1 0x4297) = box27031_3_gram304_run0 :=
  box27031_3_gram304_run0_eq

private def box27031_3_gram304_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram304_run0 0 0 0 10 (-86271917279215) false).map Grid.toRows)
private def box27031_3_gram304_left : Option (Grid 12) := box27031_3_gram304_leftRows.map Grid.ofRows
private theorem box27031_3_gram304_left_eq : splitChild? row27031Orientation.signs box27031_3_gram304_run0 0 0 0 10 (-86271917279215) false = box27031_3_gram304_left := by decide +kernel

private def box27031_3_gram304_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram304_run0 0 0 0 10 (-86271917279215) true).map Grid.toRows)
private def box27031_3_gram304_right : Option (Grid 12) := box27031_3_gram304_rightRows.map Grid.ofRows
private theorem box27031_3_gram304_right_eq : splitChild? row27031Orientation.signs box27031_3_gram304_run0 0 0 0 10 (-86271917279215) true = box27031_3_gram304_right := by decide +kernel

private def box27031_3_gram305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram304_left.bind (run row27031Orientation.signs 6 0x42314230213032a0a270a410))).map Grid.toRows)
private def box27031_3_gram305_run0 : Option (Grid 12) := box27031_3_gram305_run0Rows.map Grid.ofRows
private theorem box27031_3_gram305_run0_eq : (box27031_3_gram304_left.bind (run row27031Orientation.signs 6 0x42314230213032a0a270a410)) = box27031_3_gram305_run0 := by decide +kernel

private theorem box27031_3_gram305_run : box27031_3_gram304_left.bind (run row27031Orientation.signs 6 0x42314230213032a0a270a410) = box27031_3_gram305_run0 :=
  box27031_3_gram305_run0_eq

private def box27031_3_gram305_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram305_run0 0 0 0 7 (134601616162643) false).map Grid.toRows)
private def box27031_3_gram305_left : Option (Grid 12) := box27031_3_gram305_leftRows.map Grid.ofRows
private theorem box27031_3_gram305_left_eq : splitChild? row27031Orientation.signs box27031_3_gram305_run0 0 0 0 7 (134601616162643) false = box27031_3_gram305_left := by decide +kernel

private def box27031_3_gram305_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram305_run0 0 0 0 7 (134601616162643) true).map Grid.toRows)
private def box27031_3_gram305_right : Option (Grid 12) := box27031_3_gram305_rightRows.map Grid.ofRows
private theorem box27031_3_gram305_right_eq : splitChild? row27031Orientation.signs box27031_3_gram305_run0 0 0 0 7 (134601616162643) true = box27031_3_gram305_right := by decide +kernel

private def box27031_3_gram306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram305_left.bind (run row27031Orientation.signs 4 0xa074a47171407130))).map Grid.toRows)
private def box27031_3_gram306_run0 : Option (Grid 12) := box27031_3_gram306_run0Rows.map Grid.ofRows
private theorem box27031_3_gram306_run0_eq : (box27031_3_gram305_left.bind (run row27031Orientation.signs 4 0xa074a47171407130)) = box27031_3_gram306_run0 := by decide +kernel

private theorem box27031_3_gram306_run : box27031_3_gram305_left.bind (run row27031Orientation.signs 4 0xa074a47171407130) = box27031_3_gram306_run0 :=
  box27031_3_gram306_run0_eq

def box27031_3_gram306 : Tree 12 := .close 4 0xa074a47171407130
private theorem box27031_3_gram306_checked : box27031_3_gram306.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram305_left = true :=
  Tree.checkToFrom_close_eq box27031_3_gram306_run (by decide +kernel)

private def box27031_3_gram307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram305_right.bind (run row27031Orientation.signs 4 0x7420429792744270))).map Grid.toRows)
private def box27031_3_gram307_run0 : Option (Grid 12) := box27031_3_gram307_run0Rows.map Grid.ofRows
private theorem box27031_3_gram307_run0_eq : (box27031_3_gram305_right.bind (run row27031Orientation.signs 4 0x7420429792744270)) = box27031_3_gram307_run0 := by decide +kernel

private theorem box27031_3_gram307_run : box27031_3_gram305_right.bind (run row27031Orientation.signs 4 0x7420429792744270) = box27031_3_gram307_run0 :=
  box27031_3_gram307_run0_eq

def box27031_3_gram307 : Tree 12 := .close 4 0x7420429792744270
private theorem box27031_3_gram307_checked : box27031_3_gram307.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram305_right = true :=
  Tree.checkToFrom_close_eq box27031_3_gram307_run (by decide +kernel)

def box27031_3_gram305 : Tree 12 := .split 6 0x42314230213032a0a270a410 0 7 (134601616162643) box27031_3_gram306 box27031_3_gram307
private theorem box27031_3_gram305_checked : box27031_3_gram305.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram304_left = true :=
  Tree.checkToFrom_split_eq box27031_3_gram305_run box27031_3_gram305_left_eq box27031_3_gram305_right_eq box27031_3_gram306_checked box27031_3_gram307_checked

private theorem box27031_3_gram308_run : box27031_3_gram304_right.bind (run row27031Orientation.signs 0 0x0) = box27031_3_gram304_right :=
  run_from_zero row27031Orientation.signs 0 box27031_3_gram304_right

private def box27031_3_gram308_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram304_right 0 0 0 7 (134601616162643) false).map Grid.toRows)
private def box27031_3_gram308_left : Option (Grid 12) := box27031_3_gram308_leftRows.map Grid.ofRows
private theorem box27031_3_gram308_left_eq : splitChild? row27031Orientation.signs box27031_3_gram304_right 0 0 0 7 (134601616162643) false = box27031_3_gram308_left := by decide +kernel

private def box27031_3_gram308_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram304_right 0 0 0 7 (134601616162643) true).map Grid.toRows)
private def box27031_3_gram308_right : Option (Grid 12) := box27031_3_gram308_rightRows.map Grid.ofRows
private theorem box27031_3_gram308_right_eq : splitChild? row27031Orientation.signs box27031_3_gram304_right 0 0 0 7 (134601616162643) true = box27031_3_gram308_right := by decide +kernel

private def box27031_3_gram309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram308_left.bind (run row27031Orientation.signs 8 0x4297927442a0a470a471a27071407130))).map Grid.toRows)
private def box27031_3_gram309_run0 : Option (Grid 12) := box27031_3_gram309_run0Rows.map Grid.ofRows
private theorem box27031_3_gram309_run0_eq : (box27031_3_gram308_left.bind (run row27031Orientation.signs 8 0x4297927442a0a470a471a27071407130)) = box27031_3_gram309_run0 := by decide +kernel

private theorem box27031_3_gram309_run : box27031_3_gram308_left.bind (run row27031Orientation.signs 8 0x4297927442a0a470a471a27071407130) = box27031_3_gram309_run0 :=
  box27031_3_gram309_run0_eq

def box27031_3_gram309 : Tree 12 := .close 8 0x4297927442a0a470a471a27071407130
private theorem box27031_3_gram309_checked : box27031_3_gram309.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram308_left = true :=
  Tree.checkToFrom_close_eq box27031_3_gram309_run (by decide +kernel)

private def box27031_3_gram310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram308_right.bind (run row27031Orientation.signs 9 0x4297927442a0a470a471a270714071307320))).map Grid.toRows)
private def box27031_3_gram310_run0 : Option (Grid 12) := box27031_3_gram310_run0Rows.map Grid.ofRows
private theorem box27031_3_gram310_run0_eq : (box27031_3_gram308_right.bind (run row27031Orientation.signs 9 0x4297927442a0a470a471a270714071307320)) = box27031_3_gram310_run0 := by decide +kernel

private theorem box27031_3_gram310_run : box27031_3_gram308_right.bind (run row27031Orientation.signs 9 0x4297927442a0a470a471a270714071307320) = box27031_3_gram310_run0 :=
  box27031_3_gram310_run0_eq

def box27031_3_gram310 : Tree 12 := .close 9 0x4297927442a0a470a471a270714071307320
private theorem box27031_3_gram310_checked : box27031_3_gram310.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram308_right = true :=
  Tree.checkToFrom_close_eq box27031_3_gram310_run (by decide +kernel)

def box27031_3_gram308 : Tree 12 := .split 0 0x0 0 7 (134601616162643) box27031_3_gram309 box27031_3_gram310
private theorem box27031_3_gram308_checked : box27031_3_gram308.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram304_right = true :=
  Tree.checkToFrom_split_eq box27031_3_gram308_run box27031_3_gram308_left_eq box27031_3_gram308_right_eq box27031_3_gram309_checked box27031_3_gram310_checked

def box27031_3_gram304 : Tree 12 := .split 1 0x4297 0 10 (-86271917279215) box27031_3_gram305 box27031_3_gram308
private theorem box27031_3_gram304_checked : box27031_3_gram304.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram303_left = true :=
  Tree.checkToFrom_split_eq box27031_3_gram304_run box27031_3_gram304_left_eq box27031_3_gram304_right_eq box27031_3_gram305_checked box27031_3_gram308_checked

private def box27031_3_gram311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram303_right.bind (run row27031Orientation.signs 11 0x74a0a470a410a074a471714071307341713073417140))).map Grid.toRows)
private def box27031_3_gram311_run0 : Option (Grid 12) := box27031_3_gram311_run0Rows.map Grid.ofRows
private theorem box27031_3_gram311_run0_eq : (box27031_3_gram303_right.bind (run row27031Orientation.signs 11 0x74a0a470a410a074a471714071307341713073417140)) = box27031_3_gram311_run0 := by decide +kernel

private theorem box27031_3_gram311_run : box27031_3_gram303_right.bind (run row27031Orientation.signs 11 0x74a0a470a410a074a471714071307341713073417140) = box27031_3_gram311_run0 :=
  box27031_3_gram311_run0_eq

def box27031_3_gram311 : Tree 12 := .close 11 0x74a0a470a410a074a471714071307341713073417140
private theorem box27031_3_gram311_checked : box27031_3_gram311.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram303_right = true :=
  Tree.checkToFrom_close_eq box27031_3_gram311_run (by decide +kernel)

def box27031_3_gram303 : Tree 12 := .split 2 0x73407120 4 7 (-63937605559043) box27031_3_gram304 box27031_3_gram311
private theorem box27031_3_gram303_checked : box27031_3_gram303.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram302_left = true :=
  Tree.checkToFrom_split_eq box27031_3_gram303_run box27031_3_gram303_left_eq box27031_3_gram303_right_eq box27031_3_gram304_checked box27031_3_gram311_checked

private def box27031_3_gram312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram302_right.bind (run row27031Orientation.signs 1 0x7320))).map Grid.toRows)
private def box27031_3_gram312_run0 : Option (Grid 12) := box27031_3_gram312_run0Rows.map Grid.ofRows
private theorem box27031_3_gram312_run0_eq : (box27031_3_gram302_right.bind (run row27031Orientation.signs 1 0x7320)) = box27031_3_gram312_run0 := by decide +kernel

private theorem box27031_3_gram312_run : box27031_3_gram302_right.bind (run row27031Orientation.signs 1 0x7320) = box27031_3_gram312_run0 :=
  box27031_3_gram312_run0_eq

private def box27031_3_gram312_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram312_run0 0 0 4 7 (-63937605559043) false).map Grid.toRows)
private def box27031_3_gram312_left : Option (Grid 12) := box27031_3_gram312_leftRows.map Grid.ofRows
private theorem box27031_3_gram312_left_eq : splitChild? row27031Orientation.signs box27031_3_gram312_run0 0 0 4 7 (-63937605559043) false = box27031_3_gram312_left := by decide +kernel

private def box27031_3_gram312_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram312_run0 0 0 4 7 (-63937605559043) true).map Grid.toRows)
private def box27031_3_gram312_right : Option (Grid 12) := box27031_3_gram312_rightRows.map Grid.ofRows
private theorem box27031_3_gram312_right_eq : splitChild? row27031Orientation.signs box27031_3_gram312_run0 0 0 4 7 (-63937605559043) true = box27031_3_gram312_right := by decide +kernel

private def box27031_3_gram313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram312_left.bind (run row27031Orientation.signs 1 0x7340))).map Grid.toRows)
private def box27031_3_gram313_run0 : Option (Grid 12) := box27031_3_gram313_run0Rows.map Grid.ofRows
private theorem box27031_3_gram313_run0_eq : (box27031_3_gram312_left.bind (run row27031Orientation.signs 1 0x7340)) = box27031_3_gram313_run0 := by decide +kernel

private theorem box27031_3_gram313_run : box27031_3_gram312_left.bind (run row27031Orientation.signs 1 0x7340) = box27031_3_gram313_run0 :=
  box27031_3_gram313_run0_eq

private def box27031_3_gram313_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram313_run0 0 0 0 10 (-86271917279215) false).map Grid.toRows)
private def box27031_3_gram313_left : Option (Grid 12) := box27031_3_gram313_leftRows.map Grid.ofRows
private theorem box27031_3_gram313_left_eq : splitChild? row27031Orientation.signs box27031_3_gram313_run0 0 0 0 10 (-86271917279215) false = box27031_3_gram313_left := by decide +kernel

private def box27031_3_gram313_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram313_run0 0 0 0 10 (-86271917279215) true).map Grid.toRows)
private def box27031_3_gram313_right : Option (Grid 12) := box27031_3_gram313_rightRows.map Grid.ofRows
private theorem box27031_3_gram313_right_eq : splitChild? row27031Orientation.signs box27031_3_gram313_run0 0 0 0 10 (-86271917279215) true = box27031_3_gram313_right := by decide +kernel

private def box27031_3_gram314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram313_left.bind (run row27031Orientation.signs 5 0x4231423032a0a270a410))).map Grid.toRows)
private def box27031_3_gram314_run0 : Option (Grid 12) := box27031_3_gram314_run0Rows.map Grid.ofRows
private theorem box27031_3_gram314_run0_eq : (box27031_3_gram313_left.bind (run row27031Orientation.signs 5 0x4231423032a0a270a410)) = box27031_3_gram314_run0 := by decide +kernel

private theorem box27031_3_gram314_run : box27031_3_gram313_left.bind (run row27031Orientation.signs 5 0x4231423032a0a270a410) = box27031_3_gram314_run0 :=
  box27031_3_gram314_run0_eq

private def box27031_3_gram314_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram314_run0 0 0 0 7 (181710956565044) false).map Grid.toRows)
private def box27031_3_gram314_left : Option (Grid 12) := box27031_3_gram314_leftRows.map Grid.ofRows
private theorem box27031_3_gram314_left_eq : splitChild? row27031Orientation.signs box27031_3_gram314_run0 0 0 0 7 (181710956565044) false = box27031_3_gram314_left := by decide +kernel

private def box27031_3_gram314_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram314_run0 0 0 0 7 (181710956565044) true).map Grid.toRows)
private def box27031_3_gram314_right : Option (Grid 12) := box27031_3_gram314_rightRows.map Grid.ofRows
private theorem box27031_3_gram314_right_eq : splitChild? row27031Orientation.signs box27031_3_gram314_run0 0 0 0 7 (181710956565044) true = box27031_3_gram314_right := by decide +kernel

private def box27031_3_gram315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram314_left.bind (run row27031Orientation.signs 15 0xa0949074907292a1a97121a0a470a430a1309174a370a270734071407130))).map Grid.toRows)
private def box27031_3_gram315_run0 : Option (Grid 12) := box27031_3_gram315_run0Rows.map Grid.ofRows
private theorem box27031_3_gram315_run0_eq : (box27031_3_gram314_left.bind (run row27031Orientation.signs 15 0xa0949074907292a1a97121a0a470a430a1309174a370a270734071407130)) = box27031_3_gram315_run0 := by decide +kernel

private theorem box27031_3_gram315_run : box27031_3_gram314_left.bind (run row27031Orientation.signs 15 0xa0949074907292a1a97121a0a470a430a1309174a370a270734071407130) = box27031_3_gram315_run0 :=
  box27031_3_gram315_run0_eq

def box27031_3_gram315 : Tree 12 := .close 15 0xa0949074907292a1a97121a0a470a430a1309174a370a270734071407130
private theorem box27031_3_gram315_checked : box27031_3_gram315.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram314_left = true :=
  Tree.checkToFrom_close_eq box27031_3_gram315_run (by decide +kernel)

private def box27031_3_gram316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram314_right.bind (run row27031Orientation.signs 17 0x7420429792a1a9717140a13071302130917432a0a370a27042707340714071307320))).map Grid.toRows)
private def box27031_3_gram316_run0 : Option (Grid 12) := box27031_3_gram316_run0Rows.map Grid.ofRows
private theorem box27031_3_gram316_run0_eq : (box27031_3_gram314_right.bind (run row27031Orientation.signs 17 0x7420429792a1a9717140a13071302130917432a0a370a27042707340714071307320)) = box27031_3_gram316_run0 := by decide +kernel

private theorem box27031_3_gram316_run : box27031_3_gram314_right.bind (run row27031Orientation.signs 17 0x7420429792a1a9717140a13071302130917432a0a370a27042707340714071307320) = box27031_3_gram316_run0 :=
  box27031_3_gram316_run0_eq

def box27031_3_gram316 : Tree 12 := .close 17 0x7420429792a1a9717140a13071302130917432a0a370a27042707340714071307320
private theorem box27031_3_gram316_checked : box27031_3_gram316.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram314_right = true :=
  Tree.checkToFrom_close_eq box27031_3_gram316_run (by decide +kernel)

def box27031_3_gram314 : Tree 12 := .split 5 0x4231423032a0a270a410 0 7 (181710956565044) box27031_3_gram315 box27031_3_gram316
private theorem box27031_3_gram314_checked : box27031_3_gram314.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram313_left = true :=
  Tree.checkToFrom_split_eq box27031_3_gram314_run box27031_3_gram314_left_eq box27031_3_gram314_right_eq box27031_3_gram315_checked box27031_3_gram316_checked

private def box27031_3_gram317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram313_right.bind (run row27031Orientation.signs 4 0x423032a0a270a430))).map Grid.toRows)
private def box27031_3_gram317_run0 : Option (Grid 12) := box27031_3_gram317_run0Rows.map Grid.ofRows
private theorem box27031_3_gram317_run0_eq : (box27031_3_gram313_right.bind (run row27031Orientation.signs 4 0x423032a0a270a430)) = box27031_3_gram317_run0 := by decide +kernel

private theorem box27031_3_gram317_run : box27031_3_gram313_right.bind (run row27031Orientation.signs 4 0x423032a0a270a430) = box27031_3_gram317_run0 :=
  box27031_3_gram317_run0_eq

private def box27031_3_gram317_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram317_run0 0 0 0 7 (181710956565044) false).map Grid.toRows)
private def box27031_3_gram317_left : Option (Grid 12) := box27031_3_gram317_leftRows.map Grid.ofRows
private theorem box27031_3_gram317_left_eq : splitChild? row27031Orientation.signs box27031_3_gram317_run0 0 0 0 7 (181710956565044) false = box27031_3_gram317_left := by decide +kernel

private def box27031_3_gram317_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram317_run0 0 0 0 7 (181710956565044) true).map Grid.toRows)
private def box27031_3_gram317_right : Option (Grid 12) := box27031_3_gram317_rightRows.map Grid.ofRows
private theorem box27031_3_gram317_right_eq : splitChild? row27031Orientation.signs box27031_3_gram317_run0 0 0 0 7 (181710956565044) true = box27031_3_gram317_right := by decide +kernel

private def box27031_3_gram318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram317_left.bind (run row27031Orientation.signs 15 0x429792a1a97142a0a470a430a130713021309174a370a270327073407130))).map Grid.toRows)
private def box27031_3_gram318_run0 : Option (Grid 12) := box27031_3_gram318_run0Rows.map Grid.ofRows
private theorem box27031_3_gram318_run0_eq : (box27031_3_gram317_left.bind (run row27031Orientation.signs 15 0x429792a1a97142a0a470a430a130713021309174a370a270327073407130)) = box27031_3_gram318_run0 := by decide +kernel

private theorem box27031_3_gram318_run : box27031_3_gram317_left.bind (run row27031Orientation.signs 15 0x429792a1a97142a0a470a430a130713021309174a370a270327073407130) = box27031_3_gram318_run0 :=
  box27031_3_gram318_run0_eq

def box27031_3_gram318 : Tree 12 := .close 15 0x429792a1a97142a0a470a430a130713021309174a370a270327073407130
private theorem box27031_3_gram318_checked : box27031_3_gram318.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram317_left = true :=
  Tree.checkToFrom_close_eq box27031_3_gram318_run (by decide +kernel)

private def box27031_3_gram319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram317_right.bind (run row27031Orientation.signs 25 0x4297923132a04270a340a4207420429792a1a9719341a13021309174a370a2704270327073407140713070a242a0a2707320))).map Grid.toRows)
private def box27031_3_gram319_run0 : Option (Grid 12) := box27031_3_gram319_run0Rows.map Grid.ofRows
private theorem box27031_3_gram319_run0_eq : (box27031_3_gram317_right.bind (run row27031Orientation.signs 25 0x4297923132a04270a340a4207420429792a1a9719341a13021309174a370a2704270327073407140713070a242a0a2707320)) = box27031_3_gram319_run0 := by decide +kernel

private theorem box27031_3_gram319_run : box27031_3_gram317_right.bind (run row27031Orientation.signs 25 0x4297923132a04270a340a4207420429792a1a9719341a13021309174a370a2704270327073407140713070a242a0a2707320) = box27031_3_gram319_run0 :=
  box27031_3_gram319_run0_eq

def box27031_3_gram319 : Tree 12 := .close 25 0x4297923132a04270a340a4207420429792a1a9719341a13021309174a370a2704270327073407140713070a242a0a2707320
private theorem box27031_3_gram319_checked : box27031_3_gram319.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram317_right = true :=
  Tree.checkToFrom_close_eq box27031_3_gram319_run (by decide +kernel)

def box27031_3_gram317 : Tree 12 := .split 4 0x423032a0a270a430 0 7 (181710956565044) box27031_3_gram318 box27031_3_gram319
private theorem box27031_3_gram317_checked : box27031_3_gram317.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram313_right = true :=
  Tree.checkToFrom_split_eq box27031_3_gram317_run box27031_3_gram317_left_eq box27031_3_gram317_right_eq box27031_3_gram318_checked box27031_3_gram319_checked

def box27031_3_gram313 : Tree 12 := .split 1 0x7340 0 10 (-86271917279215) box27031_3_gram314 box27031_3_gram317
private theorem box27031_3_gram313_checked : box27031_3_gram313.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram312_left = true :=
  Tree.checkToFrom_split_eq box27031_3_gram313_run box27031_3_gram313_left_eq box27031_3_gram313_right_eq box27031_3_gram314_checked box27031_3_gram317_checked

private def box27031_3_gram320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram312_right.bind (run row27031Orientation.signs 1 0x4297))).map Grid.toRows)
private def box27031_3_gram320_run0 : Option (Grid 12) := box27031_3_gram320_run0Rows.map Grid.ofRows
private theorem box27031_3_gram320_run0_eq : (box27031_3_gram312_right.bind (run row27031Orientation.signs 1 0x4297)) = box27031_3_gram320_run0 := by decide +kernel

private theorem box27031_3_gram320_run : box27031_3_gram312_right.bind (run row27031Orientation.signs 1 0x4297) = box27031_3_gram320_run0 :=
  box27031_3_gram320_run0_eq

private def box27031_3_gram320_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram320_run0 0 0 0 10 (-86271917279215) false).map Grid.toRows)
private def box27031_3_gram320_left : Option (Grid 12) := box27031_3_gram320_leftRows.map Grid.ofRows
private theorem box27031_3_gram320_left_eq : splitChild? row27031Orientation.signs box27031_3_gram320_run0 0 0 0 10 (-86271917279215) false = box27031_3_gram320_left := by decide +kernel

private def box27031_3_gram320_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram320_run0 0 0 0 10 (-86271917279215) true).map Grid.toRows)
private def box27031_3_gram320_right : Option (Grid 12) := box27031_3_gram320_rightRows.map Grid.ofRows
private theorem box27031_3_gram320_right_eq : splitChild? row27031Orientation.signs box27031_3_gram320_run0 0 0 0 10 (-86271917279215) true = box27031_3_gram320_right := by decide +kernel

private def box27031_3_gram321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram320_left.bind (run row27031Orientation.signs 5 0x42704231423032a0a270))).map Grid.toRows)
private def box27031_3_gram321_run0 : Option (Grid 12) := box27031_3_gram321_run0Rows.map Grid.ofRows
private theorem box27031_3_gram321_run0_eq : (box27031_3_gram320_left.bind (run row27031Orientation.signs 5 0x42704231423032a0a270)) = box27031_3_gram321_run0 := by decide +kernel

private theorem box27031_3_gram321_run : box27031_3_gram320_left.bind (run row27031Orientation.signs 5 0x42704231423032a0a270) = box27031_3_gram321_run0 :=
  box27031_3_gram321_run0_eq

private def box27031_3_gram321_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram321_run0 0 0 0 7 (181710956565044) false).map Grid.toRows)
private def box27031_3_gram321_left : Option (Grid 12) := box27031_3_gram321_leftRows.map Grid.ofRows
private theorem box27031_3_gram321_left_eq : splitChild? row27031Orientation.signs box27031_3_gram321_run0 0 0 0 7 (181710956565044) false = box27031_3_gram321_left := by decide +kernel

private def box27031_3_gram321_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram321_run0 0 0 0 7 (181710956565044) true).map Grid.toRows)
private def box27031_3_gram321_right : Option (Grid 12) := box27031_3_gram321_rightRows.map Grid.ofRows
private theorem box27031_3_gram321_right_eq : splitChild? row27031Orientation.signs box27031_3_gram321_run0 0 0 0 7 (181710956565044) true = box27031_3_gram321_right := by decide +kernel

private def box27031_3_gram322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram321_left.bind (run row27031Orientation.signs 6 0x874184a0a470714071307420))).map Grid.toRows)
private def box27031_3_gram322_run0 : Option (Grid 12) := box27031_3_gram322_run0Rows.map Grid.ofRows
private theorem box27031_3_gram322_run0_eq : (box27031_3_gram321_left.bind (run row27031Orientation.signs 6 0x874184a0a470714071307420)) = box27031_3_gram322_run0 := by decide +kernel

private theorem box27031_3_gram322_run : box27031_3_gram321_left.bind (run row27031Orientation.signs 6 0x874184a0a470714071307420) = box27031_3_gram322_run0 :=
  box27031_3_gram322_run0_eq

def box27031_3_gram322 : Tree 12 := .close 6 0x874184a0a470714071307420
private theorem box27031_3_gram322_checked : box27031_3_gram322.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram321_left = true :=
  Tree.checkToFrom_close_eq box27031_3_gram322_run (by decide +kernel)

private def box27031_3_gram323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram321_right.bind (run row27031Orientation.signs 4 0x4297927442707420))).map Grid.toRows)
private def box27031_3_gram323_run0 : Option (Grid 12) := box27031_3_gram323_run0Rows.map Grid.ofRows
private theorem box27031_3_gram323_run0_eq : (box27031_3_gram321_right.bind (run row27031Orientation.signs 4 0x4297927442707420)) = box27031_3_gram323_run0 := by decide +kernel

private theorem box27031_3_gram323_run : box27031_3_gram321_right.bind (run row27031Orientation.signs 4 0x4297927442707420) = box27031_3_gram323_run0 :=
  box27031_3_gram323_run0_eq

def box27031_3_gram323 : Tree 12 := .close 4 0x4297927442707420
private theorem box27031_3_gram323_checked : box27031_3_gram323.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram321_right = true :=
  Tree.checkToFrom_close_eq box27031_3_gram323_run (by decide +kernel)

def box27031_3_gram321 : Tree 12 := .split 5 0x42704231423032a0a270 0 7 (181710956565044) box27031_3_gram322 box27031_3_gram323
private theorem box27031_3_gram321_checked : box27031_3_gram321.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram320_left = true :=
  Tree.checkToFrom_split_eq box27031_3_gram321_run box27031_3_gram321_left_eq box27031_3_gram321_right_eq box27031_3_gram322_checked box27031_3_gram323_checked

private def box27031_3_gram324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram320_right.bind (run row27031Orientation.signs 4 0x423032a0a270a430))).map Grid.toRows)
private def box27031_3_gram324_run0 : Option (Grid 12) := box27031_3_gram324_run0Rows.map Grid.ofRows
private theorem box27031_3_gram324_run0_eq : (box27031_3_gram320_right.bind (run row27031Orientation.signs 4 0x423032a0a270a430)) = box27031_3_gram324_run0 := by decide +kernel

private theorem box27031_3_gram324_run : box27031_3_gram320_right.bind (run row27031Orientation.signs 4 0x423032a0a270a430) = box27031_3_gram324_run0 :=
  box27031_3_gram324_run0_eq

private def box27031_3_gram324_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram324_run0 0 0 0 7 (181710956565044) false).map Grid.toRows)
private def box27031_3_gram324_left : Option (Grid 12) := box27031_3_gram324_leftRows.map Grid.ofRows
private theorem box27031_3_gram324_left_eq : splitChild? row27031Orientation.signs box27031_3_gram324_run0 0 0 0 7 (181710956565044) false = box27031_3_gram324_left := by decide +kernel

private def box27031_3_gram324_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram324_run0 0 0 0 7 (181710956565044) true).map Grid.toRows)
private def box27031_3_gram324_right : Option (Grid 12) := box27031_3_gram324_rightRows.map Grid.ofRows
private theorem box27031_3_gram324_right_eq : splitChild? row27031Orientation.signs box27031_3_gram324_run0 0 0 0 7 (181710956565044) true = box27031_3_gram324_right := by decide +kernel

private def box27031_3_gram325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram324_left.bind (run row27031Orientation.signs 7 0x704274a042a0a470a47171407130))).map Grid.toRows)
private def box27031_3_gram325_run0 : Option (Grid 12) := box27031_3_gram325_run0Rows.map Grid.ofRows
private theorem box27031_3_gram325_run0_eq : (box27031_3_gram324_left.bind (run row27031Orientation.signs 7 0x704274a042a0a470a47171407130)) = box27031_3_gram325_run0 := by decide +kernel

private theorem box27031_3_gram325_run : box27031_3_gram324_left.bind (run row27031Orientation.signs 7 0x704274a042a0a470a47171407130) = box27031_3_gram325_run0 :=
  box27031_3_gram325_run0_eq

def box27031_3_gram325 : Tree 12 := .close 7 0x704274a042a0a470a47171407130
private theorem box27031_3_gram325_checked : box27031_3_gram325.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram324_left = true :=
  Tree.checkToFrom_close_eq box27031_3_gram325_run (by decide +kernel)

private def box27031_3_gram326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram324_right.bind (run row27031Orientation.signs 6 0x429792744270742042a0a270))).map Grid.toRows)
private def box27031_3_gram326_run0 : Option (Grid 12) := box27031_3_gram326_run0Rows.map Grid.ofRows
private theorem box27031_3_gram326_run0_eq : (box27031_3_gram324_right.bind (run row27031Orientation.signs 6 0x429792744270742042a0a270)) = box27031_3_gram326_run0 := by decide +kernel

private theorem box27031_3_gram326_run : box27031_3_gram324_right.bind (run row27031Orientation.signs 6 0x429792744270742042a0a270) = box27031_3_gram326_run0 :=
  box27031_3_gram326_run0_eq

def box27031_3_gram326 : Tree 12 := .close 6 0x429792744270742042a0a270
private theorem box27031_3_gram326_checked : box27031_3_gram326.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram324_right = true :=
  Tree.checkToFrom_close_eq box27031_3_gram326_run (by decide +kernel)

def box27031_3_gram324 : Tree 12 := .split 4 0x423032a0a270a430 0 7 (181710956565044) box27031_3_gram325 box27031_3_gram326
private theorem box27031_3_gram324_checked : box27031_3_gram324.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram320_right = true :=
  Tree.checkToFrom_split_eq box27031_3_gram324_run box27031_3_gram324_left_eq box27031_3_gram324_right_eq box27031_3_gram325_checked box27031_3_gram326_checked

def box27031_3_gram320 : Tree 12 := .split 1 0x4297 0 10 (-86271917279215) box27031_3_gram321 box27031_3_gram324
private theorem box27031_3_gram320_checked : box27031_3_gram320.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram312_right = true :=
  Tree.checkToFrom_split_eq box27031_3_gram320_run box27031_3_gram320_left_eq box27031_3_gram320_right_eq box27031_3_gram321_checked box27031_3_gram324_checked

def box27031_3_gram312 : Tree 12 := .split 1 0x7320 4 7 (-63937605559043) box27031_3_gram313 box27031_3_gram320
private theorem box27031_3_gram312_checked : box27031_3_gram312.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram302_right = true :=
  Tree.checkToFrom_split_eq box27031_3_gram312_run box27031_3_gram312_left_eq box27031_3_gram312_right_eq box27031_3_gram313_checked box27031_3_gram320_checked

def box27031_3_gram302 : Tree 12 := .split 2 0xa130a410 0 7 (158156286363844) box27031_3_gram303 box27031_3_gram312
private theorem box27031_3_gram302_checked : box27031_3_gram302.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram301_left = true :=
  Tree.checkToFrom_split_eq box27031_3_gram302_run box27031_3_gram302_left_eq box27031_3_gram302_right_eq box27031_3_gram303_checked box27031_3_gram312_checked

private theorem box27031_3_gram327_run : box27031_3_gram301_right.bind (run row27031Orientation.signs 0 0x0) = box27031_3_gram301_right :=
  run_from_zero row27031Orientation.signs 0 box27031_3_gram301_right

private def box27031_3_gram327_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram301_right 0 0 0 7 (158156286363844) false).map Grid.toRows)
private def box27031_3_gram327_left : Option (Grid 12) := box27031_3_gram327_leftRows.map Grid.ofRows
private theorem box27031_3_gram327_left_eq : splitChild? row27031Orientation.signs box27031_3_gram301_right 0 0 0 7 (158156286363844) false = box27031_3_gram327_left := by decide +kernel

private def box27031_3_gram327_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram301_right 0 0 0 7 (158156286363844) true).map Grid.toRows)
private def box27031_3_gram327_right : Option (Grid 12) := box27031_3_gram327_rightRows.map Grid.ofRows
private theorem box27031_3_gram327_right_eq : splitChild? row27031Orientation.signs box27031_3_gram301_right 0 0 0 7 (158156286363844) true = box27031_3_gram327_right := by decide +kernel

private def box27031_3_gram328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram327_left.bind (run row27031Orientation.signs 2 0x73407120))).map Grid.toRows)
private def box27031_3_gram328_run0 : Option (Grid 12) := box27031_3_gram328_run0Rows.map Grid.ofRows
private theorem box27031_3_gram328_run0_eq : (box27031_3_gram327_left.bind (run row27031Orientation.signs 2 0x73407120)) = box27031_3_gram328_run0 := by decide +kernel

private theorem box27031_3_gram328_run : box27031_3_gram327_left.bind (run row27031Orientation.signs 2 0x73407120) = box27031_3_gram328_run0 :=
  box27031_3_gram328_run0_eq

private def box27031_3_gram328_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram328_run0 0 0 4 7 (-63937605559043) false).map Grid.toRows)
private def box27031_3_gram328_left : Option (Grid 12) := box27031_3_gram328_leftRows.map Grid.ofRows
private theorem box27031_3_gram328_left_eq : splitChild? row27031Orientation.signs box27031_3_gram328_run0 0 0 4 7 (-63937605559043) false = box27031_3_gram328_left := by decide +kernel

private def box27031_3_gram328_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram328_run0 0 0 4 7 (-63937605559043) true).map Grid.toRows)
private def box27031_3_gram328_right : Option (Grid 12) := box27031_3_gram328_rightRows.map Grid.ofRows
private theorem box27031_3_gram328_right_eq : splitChild? row27031Orientation.signs box27031_3_gram328_run0 0 0 4 7 (-63937605559043) true = box27031_3_gram328_right := by decide +kernel

private theorem box27031_3_gram329_run : box27031_3_gram328_left.bind (run row27031Orientation.signs 0 0x0) = box27031_3_gram328_left :=
  run_from_zero row27031Orientation.signs 0 box27031_3_gram328_left

private def box27031_3_gram329_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram328_left 0 0 0 10 (-38674433484403) false).map Grid.toRows)
private def box27031_3_gram329_left : Option (Grid 12) := box27031_3_gram329_leftRows.map Grid.ofRows
private theorem box27031_3_gram329_left_eq : splitChild? row27031Orientation.signs box27031_3_gram328_left 0 0 0 10 (-38674433484403) false = box27031_3_gram329_left := by decide +kernel

private def box27031_3_gram329_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram328_left 0 0 0 10 (-38674433484403) true).map Grid.toRows)
private def box27031_3_gram329_right : Option (Grid 12) := box27031_3_gram329_rightRows.map Grid.ofRows
private theorem box27031_3_gram329_right_eq : splitChild? row27031Orientation.signs box27031_3_gram328_left 0 0 0 10 (-38674433484403) true = box27031_3_gram329_right := by decide +kernel

private def box27031_3_gram330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram329_left.bind (run row27031Orientation.signs 3 0xa430a130a410))).map Grid.toRows)
private def box27031_3_gram330_run0 : Option (Grid 12) := box27031_3_gram330_run0Rows.map Grid.ofRows
private theorem box27031_3_gram330_run0_eq : (box27031_3_gram329_left.bind (run row27031Orientation.signs 3 0xa430a130a410)) = box27031_3_gram330_run0 := by decide +kernel

private theorem box27031_3_gram330_run : box27031_3_gram329_left.bind (run row27031Orientation.signs 3 0xa430a130a410) = box27031_3_gram330_run0 :=
  box27031_3_gram330_run0_eq

private def box27031_3_gram330_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram330_run0 0 0 0 7 (134601616162643) false).map Grid.toRows)
private def box27031_3_gram330_left : Option (Grid 12) := box27031_3_gram330_leftRows.map Grid.ofRows
private theorem box27031_3_gram330_left_eq : splitChild? row27031Orientation.signs box27031_3_gram330_run0 0 0 0 7 (134601616162643) false = box27031_3_gram330_left := by decide +kernel

private def box27031_3_gram330_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram330_run0 0 0 0 7 (134601616162643) true).map Grid.toRows)
private def box27031_3_gram330_right : Option (Grid 12) := box27031_3_gram330_rightRows.map Grid.ofRows
private theorem box27031_3_gram330_right_eq : splitChild? row27031Orientation.signs box27031_3_gram330_run0 0 0 0 7 (134601616162643) true = box27031_3_gram330_right := by decide +kernel

private def box27031_3_gram331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram330_left.bind (run row27031Orientation.signs 5 0x4297927442a0a470a270))).map Grid.toRows)
private def box27031_3_gram331_run0 : Option (Grid 12) := box27031_3_gram331_run0Rows.map Grid.ofRows
private theorem box27031_3_gram331_run0_eq : (box27031_3_gram330_left.bind (run row27031Orientation.signs 5 0x4297927442a0a470a270)) = box27031_3_gram331_run0 := by decide +kernel

private theorem box27031_3_gram331_run : box27031_3_gram330_left.bind (run row27031Orientation.signs 5 0x4297927442a0a470a270) = box27031_3_gram331_run0 :=
  box27031_3_gram331_run0_eq

def box27031_3_gram331 : Tree 12 := .close 5 0x4297927442a0a470a270
private theorem box27031_3_gram331_checked : box27031_3_gram331.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram330_left = true :=
  Tree.checkToFrom_close_eq box27031_3_gram331_run (by decide +kernel)

private def box27031_3_gram332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram330_right.bind (run row27031Orientation.signs 9 0x4297927442a0a470a471a270714071307320))).map Grid.toRows)
private def box27031_3_gram332_run0 : Option (Grid 12) := box27031_3_gram332_run0Rows.map Grid.ofRows
private theorem box27031_3_gram332_run0_eq : (box27031_3_gram330_right.bind (run row27031Orientation.signs 9 0x4297927442a0a470a471a270714071307320)) = box27031_3_gram332_run0 := by decide +kernel

private theorem box27031_3_gram332_run : box27031_3_gram330_right.bind (run row27031Orientation.signs 9 0x4297927442a0a470a471a270714071307320) = box27031_3_gram332_run0 :=
  box27031_3_gram332_run0_eq

def box27031_3_gram332 : Tree 12 := .close 9 0x4297927442a0a470a471a270714071307320
private theorem box27031_3_gram332_checked : box27031_3_gram332.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram330_right = true :=
  Tree.checkToFrom_close_eq box27031_3_gram332_run (by decide +kernel)

def box27031_3_gram330 : Tree 12 := .split 3 0xa430a130a410 0 7 (134601616162643) box27031_3_gram331 box27031_3_gram332
private theorem box27031_3_gram330_checked : box27031_3_gram330.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram329_left = true :=
  Tree.checkToFrom_split_eq box27031_3_gram330_run box27031_3_gram330_left_eq box27031_3_gram330_right_eq box27031_3_gram331_checked box27031_3_gram332_checked

private def box27031_3_gram333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram329_right.bind (run row27031Orientation.signs 1 0xa430))).map Grid.toRows)
private def box27031_3_gram333_run0 : Option (Grid 12) := box27031_3_gram333_run0Rows.map Grid.ofRows
private theorem box27031_3_gram333_run0_eq : (box27031_3_gram329_right.bind (run row27031Orientation.signs 1 0xa430)) = box27031_3_gram333_run0 := by decide +kernel

private theorem box27031_3_gram333_run : box27031_3_gram329_right.bind (run row27031Orientation.signs 1 0xa430) = box27031_3_gram333_run0 :=
  box27031_3_gram333_run0_eq

private def box27031_3_gram333_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram333_run0 0 0 0 7 (134601616162643) false).map Grid.toRows)
private def box27031_3_gram333_left : Option (Grid 12) := box27031_3_gram333_leftRows.map Grid.ofRows
private theorem box27031_3_gram333_left_eq : splitChild? row27031Orientation.signs box27031_3_gram333_run0 0 0 0 7 (134601616162643) false = box27031_3_gram333_left := by decide +kernel

private def box27031_3_gram333_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram333_run0 0 0 0 7 (134601616162643) true).map Grid.toRows)
private def box27031_3_gram333_right : Option (Grid 12) := box27031_3_gram333_rightRows.map Grid.ofRows
private theorem box27031_3_gram333_right_eq : splitChild? row27031Orientation.signs box27031_3_gram333_run0 0 0 0 7 (134601616162643) true = box27031_3_gram333_right := by decide +kernel

private def box27031_3_gram334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram333_left.bind (run row27031Orientation.signs 6 0x74204297927442a0a470a270))).map Grid.toRows)
private def box27031_3_gram334_run0 : Option (Grid 12) := box27031_3_gram334_run0Rows.map Grid.ofRows
private theorem box27031_3_gram334_run0_eq : (box27031_3_gram333_left.bind (run row27031Orientation.signs 6 0x74204297927442a0a470a270)) = box27031_3_gram334_run0 := by decide +kernel

private theorem box27031_3_gram334_run : box27031_3_gram333_left.bind (run row27031Orientation.signs 6 0x74204297927442a0a470a270) = box27031_3_gram334_run0 :=
  box27031_3_gram334_run0_eq

def box27031_3_gram334 : Tree 12 := .close 6 0x74204297927442a0a470a270
private theorem box27031_3_gram334_checked : box27031_3_gram334.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram333_left = true :=
  Tree.checkToFrom_close_eq box27031_3_gram334_run (by decide +kernel)

private def box27031_3_gram335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram333_right.bind (run row27031Orientation.signs 5 0x4297927442a0a470a270))).map Grid.toRows)
private def box27031_3_gram335_run0 : Option (Grid 12) := box27031_3_gram335_run0Rows.map Grid.ofRows
private theorem box27031_3_gram335_run0_eq : (box27031_3_gram333_right.bind (run row27031Orientation.signs 5 0x4297927442a0a470a270)) = box27031_3_gram335_run0 := by decide +kernel

private theorem box27031_3_gram335_run : box27031_3_gram333_right.bind (run row27031Orientation.signs 5 0x4297927442a0a470a270) = box27031_3_gram335_run0 :=
  box27031_3_gram335_run0_eq

def box27031_3_gram335 : Tree 12 := .close 5 0x4297927442a0a470a270
private theorem box27031_3_gram335_checked : box27031_3_gram335.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram333_right = true :=
  Tree.checkToFrom_close_eq box27031_3_gram335_run (by decide +kernel)

def box27031_3_gram333 : Tree 12 := .split 1 0xa430 0 7 (134601616162643) box27031_3_gram334 box27031_3_gram335
private theorem box27031_3_gram333_checked : box27031_3_gram333.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram329_right = true :=
  Tree.checkToFrom_split_eq box27031_3_gram333_run box27031_3_gram333_left_eq box27031_3_gram333_right_eq box27031_3_gram334_checked box27031_3_gram335_checked

def box27031_3_gram329 : Tree 12 := .split 0 0x0 0 10 (-38674433484403) box27031_3_gram330 box27031_3_gram333
private theorem box27031_3_gram329_checked : box27031_3_gram329.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram328_left = true :=
  Tree.checkToFrom_split_eq box27031_3_gram329_run box27031_3_gram329_left_eq box27031_3_gram329_right_eq box27031_3_gram330_checked box27031_3_gram333_checked

private def box27031_3_gram336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram328_right.bind (run row27031Orientation.signs 12 0xa43080a3a370734073417140713073417130429773417140))).map Grid.toRows)
private def box27031_3_gram336_run0 : Option (Grid 12) := box27031_3_gram336_run0Rows.map Grid.ofRows
private theorem box27031_3_gram336_run0_eq : (box27031_3_gram328_right.bind (run row27031Orientation.signs 12 0xa43080a3a370734073417140713073417130429773417140)) = box27031_3_gram336_run0 := by decide +kernel

private theorem box27031_3_gram336_run : box27031_3_gram328_right.bind (run row27031Orientation.signs 12 0xa43080a3a370734073417140713073417130429773417140) = box27031_3_gram336_run0 :=
  box27031_3_gram336_run0_eq

private def box27031_3_gram336_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram336_run0 0 0 0 10 (-38674433484403) false).map Grid.toRows)
private def box27031_3_gram336_left : Option (Grid 12) := box27031_3_gram336_leftRows.map Grid.ofRows
private theorem box27031_3_gram336_left_eq : splitChild? row27031Orientation.signs box27031_3_gram336_run0 0 0 0 10 (-38674433484403) false = box27031_3_gram336_left := by decide +kernel

private def box27031_3_gram336_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram336_run0 0 0 0 10 (-38674433484403) true).map Grid.toRows)
private def box27031_3_gram336_right : Option (Grid 12) := box27031_3_gram336_rightRows.map Grid.ofRows
private theorem box27031_3_gram336_right_eq : splitChild? row27031Orientation.signs box27031_3_gram336_run0 0 0 0 10 (-38674433484403) true = box27031_3_gram336_right := by decide +kernel

private def box27031_3_gram337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram336_left.bind (run row27031Orientation.signs 5 0x40a8804184a0a470a410))).map Grid.toRows)
private def box27031_3_gram337_run0 : Option (Grid 12) := box27031_3_gram337_run0Rows.map Grid.ofRows
private theorem box27031_3_gram337_run0_eq : (box27031_3_gram336_left.bind (run row27031Orientation.signs 5 0x40a8804184a0a470a410)) = box27031_3_gram337_run0 := by decide +kernel

private theorem box27031_3_gram337_run : box27031_3_gram336_left.bind (run row27031Orientation.signs 5 0x40a8804184a0a470a410) = box27031_3_gram337_run0 :=
  box27031_3_gram337_run0_eq

def box27031_3_gram337 : Tree 12 := .close 5 0x40a8804184a0a470a410
private theorem box27031_3_gram337_checked : box27031_3_gram337.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram336_left = true :=
  Tree.checkToFrom_close_eq box27031_3_gram337_run (by decide +kernel)

private def box27031_3_gram338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram336_right.bind (run row27031Orientation.signs 25 0xa472a27174a042a021a0a480a1807180a2408074a48387a1a271804187a084a021a08740a340a14080a3a470a270a410a310))).map Grid.toRows)
private def box27031_3_gram338_run0 : Option (Grid 12) := box27031_3_gram338_run0Rows.map Grid.ofRows
private theorem box27031_3_gram338_run0_eq : (box27031_3_gram336_right.bind (run row27031Orientation.signs 25 0xa472a27174a042a021a0a480a1807180a2408074a48387a1a271804187a084a021a08740a340a14080a3a470a270a410a310)) = box27031_3_gram338_run0 := by decide +kernel

private theorem box27031_3_gram338_run : box27031_3_gram336_right.bind (run row27031Orientation.signs 25 0xa472a27174a042a021a0a480a1807180a2408074a48387a1a271804187a084a021a08740a340a14080a3a470a270a410a310) = box27031_3_gram338_run0 :=
  box27031_3_gram338_run0_eq

def box27031_3_gram338 : Tree 12 := .close 25 0xa472a27174a042a021a0a480a1807180a2408074a48387a1a271804187a084a021a08740a340a14080a3a470a270a410a310
private theorem box27031_3_gram338_checked : box27031_3_gram338.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram336_right = true :=
  Tree.checkToFrom_close_eq box27031_3_gram338_run (by decide +kernel)

def box27031_3_gram336 : Tree 12 := .split 12 0xa43080a3a370734073417140713073417130429773417140 0 10 (-38674433484403) box27031_3_gram337 box27031_3_gram338
private theorem box27031_3_gram336_checked : box27031_3_gram336.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram328_right = true :=
  Tree.checkToFrom_split_eq box27031_3_gram336_run box27031_3_gram336_left_eq box27031_3_gram336_right_eq box27031_3_gram337_checked box27031_3_gram338_checked

def box27031_3_gram328 : Tree 12 := .split 2 0x73407120 4 7 (-63937605559043) box27031_3_gram329 box27031_3_gram336
private theorem box27031_3_gram328_checked : box27031_3_gram328.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram327_left = true :=
  Tree.checkToFrom_split_eq box27031_3_gram328_run box27031_3_gram328_left_eq box27031_3_gram328_right_eq box27031_3_gram329_checked box27031_3_gram336_checked

private def box27031_3_gram339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram327_right.bind (run row27031Orientation.signs 1 0x7320))).map Grid.toRows)
private def box27031_3_gram339_run0 : Option (Grid 12) := box27031_3_gram339_run0Rows.map Grid.ofRows
private theorem box27031_3_gram339_run0_eq : (box27031_3_gram327_right.bind (run row27031Orientation.signs 1 0x7320)) = box27031_3_gram339_run0 := by decide +kernel

private theorem box27031_3_gram339_run : box27031_3_gram327_right.bind (run row27031Orientation.signs 1 0x7320) = box27031_3_gram339_run0 :=
  box27031_3_gram339_run0_eq

private def box27031_3_gram339_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram339_run0 0 0 4 7 (-63937605559043) false).map Grid.toRows)
private def box27031_3_gram339_left : Option (Grid 12) := box27031_3_gram339_leftRows.map Grid.ofRows
private theorem box27031_3_gram339_left_eq : splitChild? row27031Orientation.signs box27031_3_gram339_run0 0 0 4 7 (-63937605559043) false = box27031_3_gram339_left := by decide +kernel

private def box27031_3_gram339_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram339_run0 0 0 4 7 (-63937605559043) true).map Grid.toRows)
private def box27031_3_gram339_right : Option (Grid 12) := box27031_3_gram339_rightRows.map Grid.ofRows
private theorem box27031_3_gram339_right_eq : splitChild? row27031Orientation.signs box27031_3_gram339_run0 0 0 4 7 (-63937605559043) true = box27031_3_gram339_right := by decide +kernel

private def box27031_3_gram340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram339_left.bind (run row27031Orientation.signs 1 0x4297))).map Grid.toRows)
private def box27031_3_gram340_run0 : Option (Grid 12) := box27031_3_gram340_run0Rows.map Grid.ofRows
private theorem box27031_3_gram340_run0_eq : (box27031_3_gram339_left.bind (run row27031Orientation.signs 1 0x4297)) = box27031_3_gram340_run0 := by decide +kernel

private theorem box27031_3_gram340_run : box27031_3_gram339_left.bind (run row27031Orientation.signs 1 0x4297) = box27031_3_gram340_run0 :=
  box27031_3_gram340_run0_eq

private def box27031_3_gram340_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram340_run0 0 0 0 7 (181710956565044) false).map Grid.toRows)
private def box27031_3_gram340_left : Option (Grid 12) := box27031_3_gram340_leftRows.map Grid.ofRows
private theorem box27031_3_gram340_left_eq : splitChild? row27031Orientation.signs box27031_3_gram340_run0 0 0 0 7 (181710956565044) false = box27031_3_gram340_left := by decide +kernel

private def box27031_3_gram340_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram340_run0 0 0 0 7 (181710956565044) true).map Grid.toRows)
private def box27031_3_gram340_right : Option (Grid 12) := box27031_3_gram340_rightRows.map Grid.ofRows
private theorem box27031_3_gram340_right_eq : splitChild? row27031Orientation.signs box27031_3_gram340_run0 0 0 0 7 (181710956565044) true = box27031_3_gram340_right := by decide +kernel

private def box27031_3_gram341_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram340_left.bind (run row27031Orientation.signs 10 0x7420429792747420429792744270423032707340))).map Grid.toRows)
private def box27031_3_gram341_run0 : Option (Grid 12) := box27031_3_gram341_run0Rows.map Grid.ofRows
private theorem box27031_3_gram341_run0_eq : (box27031_3_gram340_left.bind (run row27031Orientation.signs 10 0x7420429792747420429792744270423032707340)) = box27031_3_gram341_run0 := by decide +kernel

private theorem box27031_3_gram341_run : box27031_3_gram340_left.bind (run row27031Orientation.signs 10 0x7420429792747420429792744270423032707340) = box27031_3_gram341_run0 :=
  box27031_3_gram341_run0_eq

def box27031_3_gram341 : Tree 12 := .close 10 0x7420429792747420429792744270423032707340
private theorem box27031_3_gram341_checked : box27031_3_gram341.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram340_left = true :=
  Tree.checkToFrom_close_eq box27031_3_gram341_run (by decide +kernel)

private def box27031_3_gram342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram340_right.bind (run row27031Orientation.signs 19 0x4297923142703270734021309374917470a2a270327073404230713070a2a270327073407320))).map Grid.toRows)
private def box27031_3_gram342_run0 : Option (Grid 12) := box27031_3_gram342_run0Rows.map Grid.ofRows
private theorem box27031_3_gram342_run0_eq : (box27031_3_gram340_right.bind (run row27031Orientation.signs 19 0x4297923142703270734021309374917470a2a270327073404230713070a2a270327073407320)) = box27031_3_gram342_run0 := by decide +kernel

private theorem box27031_3_gram342_run : box27031_3_gram340_right.bind (run row27031Orientation.signs 19 0x4297923142703270734021309374917470a2a270327073404230713070a2a270327073407320) = box27031_3_gram342_run0 :=
  box27031_3_gram342_run0_eq

def box27031_3_gram342 : Tree 12 := .close 19 0x4297923142703270734021309374917470a2a270327073404230713070a2a270327073407320
private theorem box27031_3_gram342_checked : box27031_3_gram342.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram340_right = true :=
  Tree.checkToFrom_close_eq box27031_3_gram342_run (by decide +kernel)

def box27031_3_gram340 : Tree 12 := .split 1 0x4297 0 7 (181710956565044) box27031_3_gram341 box27031_3_gram342
private theorem box27031_3_gram340_checked : box27031_3_gram340.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram339_left = true :=
  Tree.checkToFrom_split_eq box27031_3_gram340_run box27031_3_gram340_left_eq box27031_3_gram340_right_eq box27031_3_gram341_checked box27031_3_gram342_checked

private def box27031_3_gram343_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram339_right.bind (run row27031Orientation.signs 1 0x4297))).map Grid.toRows)
private def box27031_3_gram343_run0 : Option (Grid 12) := box27031_3_gram343_run0Rows.map Grid.ofRows
private theorem box27031_3_gram343_run0_eq : (box27031_3_gram339_right.bind (run row27031Orientation.signs 1 0x4297)) = box27031_3_gram343_run0 := by decide +kernel

private theorem box27031_3_gram343_run : box27031_3_gram339_right.bind (run row27031Orientation.signs 1 0x4297) = box27031_3_gram343_run0 :=
  box27031_3_gram343_run0_eq

private def box27031_3_gram343_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram343_run0 0 0 0 7 (181710956565044) false).map Grid.toRows)
private def box27031_3_gram343_left : Option (Grid 12) := box27031_3_gram343_leftRows.map Grid.ofRows
private theorem box27031_3_gram343_left_eq : splitChild? row27031Orientation.signs box27031_3_gram343_run0 0 0 0 7 (181710956565044) false = box27031_3_gram343_left := by decide +kernel

private def box27031_3_gram343_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram343_run0 0 0 0 7 (181710956565044) true).map Grid.toRows)
private def box27031_3_gram343_right : Option (Grid 12) := box27031_3_gram343_rightRows.map Grid.ofRows
private theorem box27031_3_gram343_right_eq : splitChild? row27031Orientation.signs box27031_3_gram343_run0 0 0 0 7 (181710956565044) true = box27031_3_gram343_right := by decide +kernel

private def box27031_3_gram344_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram343_left.bind (run row27031Orientation.signs 21 0xa480a47074208043704284a0a4704270a4304230a4108073a37032707340a07284717341a27071407130))).map Grid.toRows)
private def box27031_3_gram344_run0 : Option (Grid 12) := box27031_3_gram344_run0Rows.map Grid.ofRows
private theorem box27031_3_gram344_run0_eq : (box27031_3_gram343_left.bind (run row27031Orientation.signs 21 0xa480a47074208043704284a0a4704270a4304230a4108073a37032707340a07284717341a27071407130)) = box27031_3_gram344_run0 := by decide +kernel

private theorem box27031_3_gram344_run : box27031_3_gram343_left.bind (run row27031Orientation.signs 21 0xa480a47074208043704284a0a4704270a4304230a4108073a37032707340a07284717341a27071407130) = box27031_3_gram344_run0 :=
  box27031_3_gram344_run0_eq

def box27031_3_gram344 : Tree 12 := .close 21 0xa480a47074208043704284a0a4704270a4304230a4108073a37032707340a07284717341a27071407130
private theorem box27031_3_gram344_checked : box27031_3_gram344.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram343_left = true :=
  Tree.checkToFrom_close_eq box27031_3_gram344_run (by decide +kernel)

private def box27031_3_gram345_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram343_right.bind (run row27031Orientation.signs 11 0x70a27042a2704270423070a2a072a270327073407320))).map Grid.toRows)
private def box27031_3_gram345_run0 : Option (Grid 12) := box27031_3_gram345_run0Rows.map Grid.ofRows
private theorem box27031_3_gram345_run0_eq : (box27031_3_gram343_right.bind (run row27031Orientation.signs 11 0x70a27042a2704270423070a2a072a270327073407320)) = box27031_3_gram345_run0 := by decide +kernel

private theorem box27031_3_gram345_run : box27031_3_gram343_right.bind (run row27031Orientation.signs 11 0x70a27042a2704270423070a2a072a270327073407320) = box27031_3_gram345_run0 :=
  box27031_3_gram345_run0_eq

def box27031_3_gram345 : Tree 12 := .close 11 0x70a27042a2704270423070a2a072a270327073407320
private theorem box27031_3_gram345_checked : box27031_3_gram345.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram343_right = true :=
  Tree.checkToFrom_close_eq box27031_3_gram345_run (by decide +kernel)

def box27031_3_gram343 : Tree 12 := .split 1 0x4297 0 7 (181710956565044) box27031_3_gram344 box27031_3_gram345
private theorem box27031_3_gram343_checked : box27031_3_gram343.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram339_right = true :=
  Tree.checkToFrom_split_eq box27031_3_gram343_run box27031_3_gram343_left_eq box27031_3_gram343_right_eq box27031_3_gram344_checked box27031_3_gram345_checked

def box27031_3_gram339 : Tree 12 := .split 1 0x7320 4 7 (-63937605559043) box27031_3_gram340 box27031_3_gram343
private theorem box27031_3_gram339_checked : box27031_3_gram339.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram327_right = true :=
  Tree.checkToFrom_split_eq box27031_3_gram339_run box27031_3_gram339_left_eq box27031_3_gram339_right_eq box27031_3_gram340_checked box27031_3_gram343_checked

def box27031_3_gram327 : Tree 12 := .split 0 0x0 0 7 (158156286363844) box27031_3_gram328 box27031_3_gram339
private theorem box27031_3_gram327_checked : box27031_3_gram327.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram301_right = true :=
  Tree.checkToFrom_split_eq box27031_3_gram327_run box27031_3_gram327_left_eq box27031_3_gram327_right_eq box27031_3_gram328_checked box27031_3_gram339_checked

def box27031_3_gram301 : Tree 12 := .split 0 0x0 0 10 (-62473175381809) box27031_3_gram302 box27031_3_gram327
theorem box27031_3_gram301_checked : box27031_3_gram301.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram225_right = true :=
  Tree.checkToFrom_split_eq box27031_3_gram301_run box27031_3_gram301_left_eq box27031_3_gram301_right_eq box27031_3_gram302_checked box27031_3_gram327_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
