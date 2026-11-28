module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box02.Bounds

/-! # Gram checks for row 27031 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27031_2_gram303_run : box27031_2_gram221_right.bind (run row27031Orientation.signs 0 0x0) = box27031_2_gram221_right :=
  run_from_zero row27031Orientation.signs 0 box27031_2_gram221_right

private def box27031_2_gram303_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram221_right 0 0 0 10 (-61814350029590) false).map Grid.toRows)
private def box27031_2_gram303_left : Option (Grid 12) := box27031_2_gram303_leftRows.map Grid.ofRows
private theorem box27031_2_gram303_left_eq : splitChild? row27031Orientation.signs box27031_2_gram221_right 0 0 0 10 (-61814350029590) false = box27031_2_gram303_left := by decide +kernel

private def box27031_2_gram303_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram221_right 0 0 0 10 (-61814350029590) true).map Grid.toRows)
private def box27031_2_gram303_right : Option (Grid 12) := box27031_2_gram303_rightRows.map Grid.ofRows
private theorem box27031_2_gram303_right_eq : splitChild? row27031Orientation.signs box27031_2_gram221_right 0 0 0 10 (-61814350029590) true = box27031_2_gram303_right := by decide +kernel

private def box27031_2_gram304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram303_left.bind (run row27031Orientation.signs 2 0xa130a410))).map Grid.toRows)
private def box27031_2_gram304_run0 : Option (Grid 12) := box27031_2_gram304_run0Rows.map Grid.ofRows
private theorem box27031_2_gram304_run0_eq : (box27031_2_gram303_left.bind (run row27031Orientation.signs 2 0xa130a410)) = box27031_2_gram304_run0 := by decide +kernel

private theorem box27031_2_gram304_run : box27031_2_gram303_left.bind (run row27031Orientation.signs 2 0xa130a410) = box27031_2_gram304_run0 :=
  box27031_2_gram304_run0_eq

private def box27031_2_gram304_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram304_run0 0 0 0 7 (157610525625455) false).map Grid.toRows)
private def box27031_2_gram304_left : Option (Grid 12) := box27031_2_gram304_leftRows.map Grid.ofRows
private theorem box27031_2_gram304_left_eq : splitChild? row27031Orientation.signs box27031_2_gram304_run0 0 0 0 7 (157610525625455) false = box27031_2_gram304_left := by decide +kernel

private def box27031_2_gram304_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram304_run0 0 0 0 7 (157610525625455) true).map Grid.toRows)
private def box27031_2_gram304_right : Option (Grid 12) := box27031_2_gram304_rightRows.map Grid.ofRows
private theorem box27031_2_gram304_right_eq : splitChild? row27031Orientation.signs box27031_2_gram304_run0 0 0 0 7 (157610525625455) true = box27031_2_gram304_right := by decide +kernel

private def box27031_2_gram305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram304_left.bind (run row27031Orientation.signs 5 0x7120213032a0a2707340))).map Grid.toRows)
private def box27031_2_gram305_run0 : Option (Grid 12) := box27031_2_gram305_run0Rows.map Grid.ofRows
private theorem box27031_2_gram305_run0_eq : (box27031_2_gram304_left.bind (run row27031Orientation.signs 5 0x7120213032a0a2707340)) = box27031_2_gram305_run0 := by decide +kernel

private theorem box27031_2_gram305_run : box27031_2_gram304_left.bind (run row27031Orientation.signs 5 0x7120213032a0a2707340) = box27031_2_gram305_run0 :=
  box27031_2_gram305_run0_eq

private def box27031_2_gram305_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram305_run0 0 0 4 7 (-63039195157743) false).map Grid.toRows)
private def box27031_2_gram305_left : Option (Grid 12) := box27031_2_gram305_leftRows.map Grid.ofRows
private theorem box27031_2_gram305_left_eq : splitChild? row27031Orientation.signs box27031_2_gram305_run0 0 0 4 7 (-63039195157743) false = box27031_2_gram305_left := by decide +kernel

private def box27031_2_gram305_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram305_run0 0 0 4 7 (-63039195157743) true).map Grid.toRows)
private def box27031_2_gram305_right : Option (Grid 12) := box27031_2_gram305_rightRows.map Grid.ofRows
private theorem box27031_2_gram305_right_eq : splitChild? row27031Orientation.signs box27031_2_gram305_run0 0 0 4 7 (-63039195157743) true = box27031_2_gram305_right := by decide +kernel

private def box27031_2_gram306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram305_left.bind (run row27031Orientation.signs 1 0x4297))).map Grid.toRows)
private def box27031_2_gram306_run0 : Option (Grid 12) := box27031_2_gram306_run0Rows.map Grid.ofRows
private theorem box27031_2_gram306_run0_eq : (box27031_2_gram305_left.bind (run row27031Orientation.signs 1 0x4297)) = box27031_2_gram306_run0 := by decide +kernel

private theorem box27031_2_gram306_run : box27031_2_gram305_left.bind (run row27031Orientation.signs 1 0x4297) = box27031_2_gram306_run0 :=
  box27031_2_gram306_run0_eq

private def box27031_2_gram306_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram306_run0 0 0 0 10 (-85661323501211) false).map Grid.toRows)
private def box27031_2_gram306_left : Option (Grid 12) := box27031_2_gram306_leftRows.map Grid.ofRows
private theorem box27031_2_gram306_left_eq : splitChild? row27031Orientation.signs box27031_2_gram306_run0 0 0 0 10 (-85661323501211) false = box27031_2_gram306_left := by decide +kernel

private def box27031_2_gram306_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram306_run0 0 0 0 10 (-85661323501211) true).map Grid.toRows)
private def box27031_2_gram306_right : Option (Grid 12) := box27031_2_gram306_rightRows.map Grid.ofRows
private theorem box27031_2_gram306_right_eq : splitChild? row27031Orientation.signs box27031_2_gram306_run0 0 0 0 10 (-85661323501211) true = box27031_2_gram306_right := by decide +kernel

private def box27031_2_gram307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram306_left.bind (run row27031Orientation.signs 6 0x42314230213032a0a270a410))).map Grid.toRows)
private def box27031_2_gram307_run0 : Option (Grid 12) := box27031_2_gram307_run0Rows.map Grid.ofRows
private theorem box27031_2_gram307_run0_eq : (box27031_2_gram306_left.bind (run row27031Orientation.signs 6 0x42314230213032a0a270a410)) = box27031_2_gram307_run0 := by decide +kernel

private theorem box27031_2_gram307_run : box27031_2_gram306_left.bind (run row27031Orientation.signs 6 0x42314230213032a0a270a410) = box27031_2_gram307_run0 :=
  box27031_2_gram307_run0_eq

private def box27031_2_gram307_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram307_run0 0 0 0 7 (133967693008527) false).map Grid.toRows)
private def box27031_2_gram307_left : Option (Grid 12) := box27031_2_gram307_leftRows.map Grid.ofRows
private theorem box27031_2_gram307_left_eq : splitChild? row27031Orientation.signs box27031_2_gram307_run0 0 0 0 7 (133967693008527) false = box27031_2_gram307_left := by decide +kernel

private def box27031_2_gram307_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram307_run0 0 0 0 7 (133967693008527) true).map Grid.toRows)
private def box27031_2_gram307_right : Option (Grid 12) := box27031_2_gram307_rightRows.map Grid.ofRows
private theorem box27031_2_gram307_right_eq : splitChild? row27031Orientation.signs box27031_2_gram307_run0 0 0 0 7 (133967693008527) true = box27031_2_gram307_right := by decide +kernel

private def box27031_2_gram308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram307_left.bind (run row27031Orientation.signs 4 0xa074a47171407130))).map Grid.toRows)
private def box27031_2_gram308_run0 : Option (Grid 12) := box27031_2_gram308_run0Rows.map Grid.ofRows
private theorem box27031_2_gram308_run0_eq : (box27031_2_gram307_left.bind (run row27031Orientation.signs 4 0xa074a47171407130)) = box27031_2_gram308_run0 := by decide +kernel

private theorem box27031_2_gram308_run : box27031_2_gram307_left.bind (run row27031Orientation.signs 4 0xa074a47171407130) = box27031_2_gram308_run0 :=
  box27031_2_gram308_run0_eq

def box27031_2_gram308 : Tree 12 := .close 4 0xa074a47171407130
private theorem box27031_2_gram308_checked : box27031_2_gram308.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram307_left = true :=
  Tree.checkToFrom_close_eq box27031_2_gram308_run (by decide +kernel)

private def box27031_2_gram309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram307_right.bind (run row27031Orientation.signs 4 0x7420429792744270))).map Grid.toRows)
private def box27031_2_gram309_run0 : Option (Grid 12) := box27031_2_gram309_run0Rows.map Grid.ofRows
private theorem box27031_2_gram309_run0_eq : (box27031_2_gram307_right.bind (run row27031Orientation.signs 4 0x7420429792744270)) = box27031_2_gram309_run0 := by decide +kernel

private theorem box27031_2_gram309_run : box27031_2_gram307_right.bind (run row27031Orientation.signs 4 0x7420429792744270) = box27031_2_gram309_run0 :=
  box27031_2_gram309_run0_eq

def box27031_2_gram309 : Tree 12 := .close 4 0x7420429792744270
private theorem box27031_2_gram309_checked : box27031_2_gram309.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram307_right = true :=
  Tree.checkToFrom_close_eq box27031_2_gram309_run (by decide +kernel)

def box27031_2_gram307 : Tree 12 := .split 6 0x42314230213032a0a270a410 0 7 (133967693008527) box27031_2_gram308 box27031_2_gram309
private theorem box27031_2_gram307_checked : box27031_2_gram307.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram306_left = true :=
  Tree.checkToFrom_split_eq box27031_2_gram307_run box27031_2_gram307_left_eq box27031_2_gram307_right_eq box27031_2_gram308_checked box27031_2_gram309_checked

private theorem box27031_2_gram310_run : box27031_2_gram306_right.bind (run row27031Orientation.signs 0 0x0) = box27031_2_gram306_right :=
  run_from_zero row27031Orientation.signs 0 box27031_2_gram306_right

private def box27031_2_gram310_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram306_right 0 0 0 7 (133967693008527) false).map Grid.toRows)
private def box27031_2_gram310_left : Option (Grid 12) := box27031_2_gram310_leftRows.map Grid.ofRows
private theorem box27031_2_gram310_left_eq : splitChild? row27031Orientation.signs box27031_2_gram306_right 0 0 0 7 (133967693008527) false = box27031_2_gram310_left := by decide +kernel

private def box27031_2_gram310_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram306_right 0 0 0 7 (133967693008527) true).map Grid.toRows)
private def box27031_2_gram310_right : Option (Grid 12) := box27031_2_gram310_rightRows.map Grid.ofRows
private theorem box27031_2_gram310_right_eq : splitChild? row27031Orientation.signs box27031_2_gram306_right 0 0 0 7 (133967693008527) true = box27031_2_gram310_right := by decide +kernel

private def box27031_2_gram311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram310_left.bind (run row27031Orientation.signs 8 0x4297927442a0a470a471a27071407130))).map Grid.toRows)
private def box27031_2_gram311_run0 : Option (Grid 12) := box27031_2_gram311_run0Rows.map Grid.ofRows
private theorem box27031_2_gram311_run0_eq : (box27031_2_gram310_left.bind (run row27031Orientation.signs 8 0x4297927442a0a470a471a27071407130)) = box27031_2_gram311_run0 := by decide +kernel

private theorem box27031_2_gram311_run : box27031_2_gram310_left.bind (run row27031Orientation.signs 8 0x4297927442a0a470a471a27071407130) = box27031_2_gram311_run0 :=
  box27031_2_gram311_run0_eq

def box27031_2_gram311 : Tree 12 := .close 8 0x4297927442a0a470a471a27071407130
private theorem box27031_2_gram311_checked : box27031_2_gram311.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram310_left = true :=
  Tree.checkToFrom_close_eq box27031_2_gram311_run (by decide +kernel)

private def box27031_2_gram312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram310_right.bind (run row27031Orientation.signs 9 0x4297927442a0a470a471a270714071307320))).map Grid.toRows)
private def box27031_2_gram312_run0 : Option (Grid 12) := box27031_2_gram312_run0Rows.map Grid.ofRows
private theorem box27031_2_gram312_run0_eq : (box27031_2_gram310_right.bind (run row27031Orientation.signs 9 0x4297927442a0a470a471a270714071307320)) = box27031_2_gram312_run0 := by decide +kernel

private theorem box27031_2_gram312_run : box27031_2_gram310_right.bind (run row27031Orientation.signs 9 0x4297927442a0a470a471a270714071307320) = box27031_2_gram312_run0 :=
  box27031_2_gram312_run0_eq

def box27031_2_gram312 : Tree 12 := .close 9 0x4297927442a0a470a471a270714071307320
private theorem box27031_2_gram312_checked : box27031_2_gram312.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram310_right = true :=
  Tree.checkToFrom_close_eq box27031_2_gram312_run (by decide +kernel)

def box27031_2_gram310 : Tree 12 := .split 0 0x0 0 7 (133967693008527) box27031_2_gram311 box27031_2_gram312
private theorem box27031_2_gram310_checked : box27031_2_gram310.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram306_right = true :=
  Tree.checkToFrom_split_eq box27031_2_gram310_run box27031_2_gram310_left_eq box27031_2_gram310_right_eq box27031_2_gram311_checked box27031_2_gram312_checked

def box27031_2_gram306 : Tree 12 := .split 1 0x4297 0 10 (-85661323501211) box27031_2_gram307 box27031_2_gram310
private theorem box27031_2_gram306_checked : box27031_2_gram306.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram305_left = true :=
  Tree.checkToFrom_split_eq box27031_2_gram306_run box27031_2_gram306_left_eq box27031_2_gram306_right_eq box27031_2_gram307_checked box27031_2_gram310_checked

private def box27031_2_gram313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram305_right.bind (run row27031Orientation.signs 9 0x74a0a470a410a074a4717140713073417140))).map Grid.toRows)
private def box27031_2_gram313_run0 : Option (Grid 12) := box27031_2_gram313_run0Rows.map Grid.ofRows
private theorem box27031_2_gram313_run0_eq : (box27031_2_gram305_right.bind (run row27031Orientation.signs 9 0x74a0a470a410a074a4717140713073417140)) = box27031_2_gram313_run0 := by decide +kernel

private theorem box27031_2_gram313_run : box27031_2_gram305_right.bind (run row27031Orientation.signs 9 0x74a0a470a410a074a4717140713073417140) = box27031_2_gram313_run0 :=
  box27031_2_gram313_run0_eq

def box27031_2_gram313 : Tree 12 := .close 9 0x74a0a470a410a074a4717140713073417140
private theorem box27031_2_gram313_checked : box27031_2_gram313.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram305_right = true :=
  Tree.checkToFrom_close_eq box27031_2_gram313_run (by decide +kernel)

def box27031_2_gram305 : Tree 12 := .split 5 0x7120213032a0a2707340 4 7 (-63039195157743) box27031_2_gram306 box27031_2_gram313
private theorem box27031_2_gram305_checked : box27031_2_gram305.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram304_left = true :=
  Tree.checkToFrom_split_eq box27031_2_gram305_run box27031_2_gram305_left_eq box27031_2_gram305_right_eq box27031_2_gram306_checked box27031_2_gram313_checked

private def box27031_2_gram314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram304_right.bind (run row27031Orientation.signs 1 0x7320))).map Grid.toRows)
private def box27031_2_gram314_run0 : Option (Grid 12) := box27031_2_gram314_run0Rows.map Grid.ofRows
private theorem box27031_2_gram314_run0_eq : (box27031_2_gram304_right.bind (run row27031Orientation.signs 1 0x7320)) = box27031_2_gram314_run0 := by decide +kernel

private theorem box27031_2_gram314_run : box27031_2_gram304_right.bind (run row27031Orientation.signs 1 0x7320) = box27031_2_gram314_run0 :=
  box27031_2_gram314_run0_eq

private def box27031_2_gram314_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram314_run0 0 0 4 7 (-63039195157743) false).map Grid.toRows)
private def box27031_2_gram314_left : Option (Grid 12) := box27031_2_gram314_leftRows.map Grid.ofRows
private theorem box27031_2_gram314_left_eq : splitChild? row27031Orientation.signs box27031_2_gram314_run0 0 0 4 7 (-63039195157743) false = box27031_2_gram314_left := by decide +kernel

private def box27031_2_gram314_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram314_run0 0 0 4 7 (-63039195157743) true).map Grid.toRows)
private def box27031_2_gram314_right : Option (Grid 12) := box27031_2_gram314_rightRows.map Grid.ofRows
private theorem box27031_2_gram314_right_eq : splitChild? row27031Orientation.signs box27031_2_gram314_run0 0 0 4 7 (-63039195157743) true = box27031_2_gram314_right := by decide +kernel

private def box27031_2_gram315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram314_left.bind (run row27031Orientation.signs 2 0x42977340))).map Grid.toRows)
private def box27031_2_gram315_run0 : Option (Grid 12) := box27031_2_gram315_run0Rows.map Grid.ofRows
private theorem box27031_2_gram315_run0_eq : (box27031_2_gram314_left.bind (run row27031Orientation.signs 2 0x42977340)) = box27031_2_gram315_run0 := by decide +kernel

private theorem box27031_2_gram315_run : box27031_2_gram314_left.bind (run row27031Orientation.signs 2 0x42977340) = box27031_2_gram315_run0 :=
  box27031_2_gram315_run0_eq

private def box27031_2_gram315_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram315_run0 0 0 0 10 (-85661323501211) false).map Grid.toRows)
private def box27031_2_gram315_left : Option (Grid 12) := box27031_2_gram315_leftRows.map Grid.ofRows
private theorem box27031_2_gram315_left_eq : splitChild? row27031Orientation.signs box27031_2_gram315_run0 0 0 0 10 (-85661323501211) false = box27031_2_gram315_left := by decide +kernel

private def box27031_2_gram315_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram315_run0 0 0 0 10 (-85661323501211) true).map Grid.toRows)
private def box27031_2_gram315_right : Option (Grid 12) := box27031_2_gram315_rightRows.map Grid.ofRows
private theorem box27031_2_gram315_right_eq : splitChild? row27031Orientation.signs box27031_2_gram315_run0 0 0 0 10 (-85661323501211) true = box27031_2_gram315_right := by decide +kernel

private def box27031_2_gram316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram315_left.bind (run row27031Orientation.signs 4 0x4231423032a0a270))).map Grid.toRows)
private def box27031_2_gram316_run0 : Option (Grid 12) := box27031_2_gram316_run0Rows.map Grid.ofRows
private theorem box27031_2_gram316_run0_eq : (box27031_2_gram315_left.bind (run row27031Orientation.signs 4 0x4231423032a0a270)) = box27031_2_gram316_run0 := by decide +kernel

private theorem box27031_2_gram316_run : box27031_2_gram315_left.bind (run row27031Orientation.signs 4 0x4231423032a0a270) = box27031_2_gram316_run0 :=
  box27031_2_gram316_run0_eq

private def box27031_2_gram316_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram316_run0 0 0 0 7 (181253358242383) false).map Grid.toRows)
private def box27031_2_gram316_left : Option (Grid 12) := box27031_2_gram316_leftRows.map Grid.ofRows
private theorem box27031_2_gram316_left_eq : splitChild? row27031Orientation.signs box27031_2_gram316_run0 0 0 0 7 (181253358242383) false = box27031_2_gram316_left := by decide +kernel

private def box27031_2_gram316_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram316_run0 0 0 0 7 (181253358242383) true).map Grid.toRows)
private def box27031_2_gram316_right : Option (Grid 12) := box27031_2_gram316_rightRows.map Grid.ofRows
private theorem box27031_2_gram316_right_eq : splitChild? row27031Orientation.signs box27031_2_gram316_run0 0 0 0 7 (181253358242383) true = box27031_2_gram316_right := by decide +kernel

private def box27031_2_gram317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram316_left.bind (run row27031Orientation.signs 5 0x72407420429792744270))).map Grid.toRows)
private def box27031_2_gram317_run0 : Option (Grid 12) := box27031_2_gram317_run0Rows.map Grid.ofRows
private theorem box27031_2_gram317_run0_eq : (box27031_2_gram316_left.bind (run row27031Orientation.signs 5 0x72407420429792744270)) = box27031_2_gram317_run0 := by decide +kernel

private theorem box27031_2_gram317_run : box27031_2_gram316_left.bind (run row27031Orientation.signs 5 0x72407420429792744270) = box27031_2_gram317_run0 :=
  box27031_2_gram317_run0_eq

def box27031_2_gram317 : Tree 12 := .close 5 0x72407420429792744270
private theorem box27031_2_gram317_checked : box27031_2_gram317.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram316_left = true :=
  Tree.checkToFrom_close_eq box27031_2_gram317_run (by decide +kernel)

private def box27031_2_gram318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram316_right.bind (run row27031Orientation.signs 16 0x7420429792a1a9717140a13071302130917432a0a370a2704270734071307320))).map Grid.toRows)
private def box27031_2_gram318_run0 : Option (Grid 12) := box27031_2_gram318_run0Rows.map Grid.ofRows
private theorem box27031_2_gram318_run0_eq : (box27031_2_gram316_right.bind (run row27031Orientation.signs 16 0x7420429792a1a9717140a13071302130917432a0a370a2704270734071307320)) = box27031_2_gram318_run0 := by decide +kernel

private theorem box27031_2_gram318_run : box27031_2_gram316_right.bind (run row27031Orientation.signs 16 0x7420429792a1a9717140a13071302130917432a0a370a2704270734071307320) = box27031_2_gram318_run0 :=
  box27031_2_gram318_run0_eq

def box27031_2_gram318 : Tree 12 := .close 16 0x7420429792a1a9717140a13071302130917432a0a370a2704270734071307320
private theorem box27031_2_gram318_checked : box27031_2_gram318.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram316_right = true :=
  Tree.checkToFrom_close_eq box27031_2_gram318_run (by decide +kernel)

def box27031_2_gram316 : Tree 12 := .split 4 0x4231423032a0a270 0 7 (181253358242383) box27031_2_gram317 box27031_2_gram318
private theorem box27031_2_gram316_checked : box27031_2_gram316.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram315_left = true :=
  Tree.checkToFrom_split_eq box27031_2_gram316_run box27031_2_gram316_left_eq box27031_2_gram316_right_eq box27031_2_gram317_checked box27031_2_gram318_checked

private def box27031_2_gram319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram315_right.bind (run row27031Orientation.signs 4 0x423032a0a270a430))).map Grid.toRows)
private def box27031_2_gram319_run0 : Option (Grid 12) := box27031_2_gram319_run0Rows.map Grid.ofRows
private theorem box27031_2_gram319_run0_eq : (box27031_2_gram315_right.bind (run row27031Orientation.signs 4 0x423032a0a270a430)) = box27031_2_gram319_run0 := by decide +kernel

private theorem box27031_2_gram319_run : box27031_2_gram315_right.bind (run row27031Orientation.signs 4 0x423032a0a270a430) = box27031_2_gram319_run0 :=
  box27031_2_gram319_run0_eq

private def box27031_2_gram319_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram319_run0 0 0 0 7 (181253358242383) false).map Grid.toRows)
private def box27031_2_gram319_left : Option (Grid 12) := box27031_2_gram319_leftRows.map Grid.ofRows
private theorem box27031_2_gram319_left_eq : splitChild? row27031Orientation.signs box27031_2_gram319_run0 0 0 0 7 (181253358242383) false = box27031_2_gram319_left := by decide +kernel

private def box27031_2_gram319_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram319_run0 0 0 0 7 (181253358242383) true).map Grid.toRows)
private def box27031_2_gram319_right : Option (Grid 12) := box27031_2_gram319_rightRows.map Grid.ofRows
private theorem box27031_2_gram319_right_eq : splitChild? row27031Orientation.signs box27031_2_gram319_run0 0 0 0 7 (181253358242383) true = box27031_2_gram319_right := by decide +kernel

private def box27031_2_gram320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram319_left.bind (run row27031Orientation.signs 15 0x429792a1a97142a0a470a430a130713021309174a370a270327073407130))).map Grid.toRows)
private def box27031_2_gram320_run0 : Option (Grid 12) := box27031_2_gram320_run0Rows.map Grid.ofRows
private theorem box27031_2_gram320_run0_eq : (box27031_2_gram319_left.bind (run row27031Orientation.signs 15 0x429792a1a97142a0a470a430a130713021309174a370a270327073407130)) = box27031_2_gram320_run0 := by decide +kernel

private theorem box27031_2_gram320_run : box27031_2_gram319_left.bind (run row27031Orientation.signs 15 0x429792a1a97142a0a470a430a130713021309174a370a270327073407130) = box27031_2_gram320_run0 :=
  box27031_2_gram320_run0_eq

def box27031_2_gram320 : Tree 12 := .close 15 0x429792a1a97142a0a470a430a130713021309174a370a270327073407130
private theorem box27031_2_gram320_checked : box27031_2_gram320.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram319_left = true :=
  Tree.checkToFrom_close_eq box27031_2_gram320_run (by decide +kernel)

private def box27031_2_gram321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram319_right.bind (run row27031Orientation.signs 18 0x7240429792a1a971a2704270213091747140a130713070a242a0a370a270327073407320))).map Grid.toRows)
private def box27031_2_gram321_run0 : Option (Grid 12) := box27031_2_gram321_run0Rows.map Grid.ofRows
private theorem box27031_2_gram321_run0_eq : (box27031_2_gram319_right.bind (run row27031Orientation.signs 18 0x7240429792a1a971a2704270213091747140a130713070a242a0a370a270327073407320)) = box27031_2_gram321_run0 := by decide +kernel

private theorem box27031_2_gram321_run : box27031_2_gram319_right.bind (run row27031Orientation.signs 18 0x7240429792a1a971a2704270213091747140a130713070a242a0a370a270327073407320) = box27031_2_gram321_run0 :=
  box27031_2_gram321_run0_eq

def box27031_2_gram321 : Tree 12 := .close 18 0x7240429792a1a971a2704270213091747140a130713070a242a0a370a270327073407320
private theorem box27031_2_gram321_checked : box27031_2_gram321.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram319_right = true :=
  Tree.checkToFrom_close_eq box27031_2_gram321_run (by decide +kernel)

def box27031_2_gram319 : Tree 12 := .split 4 0x423032a0a270a430 0 7 (181253358242383) box27031_2_gram320 box27031_2_gram321
private theorem box27031_2_gram319_checked : box27031_2_gram319.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram315_right = true :=
  Tree.checkToFrom_split_eq box27031_2_gram319_run box27031_2_gram319_left_eq box27031_2_gram319_right_eq box27031_2_gram320_checked box27031_2_gram321_checked

def box27031_2_gram315 : Tree 12 := .split 2 0x42977340 0 10 (-85661323501211) box27031_2_gram316 box27031_2_gram319
private theorem box27031_2_gram315_checked : box27031_2_gram315.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram314_left = true :=
  Tree.checkToFrom_split_eq box27031_2_gram315_run box27031_2_gram315_left_eq box27031_2_gram315_right_eq box27031_2_gram316_checked box27031_2_gram319_checked

private def box27031_2_gram322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram314_right.bind (run row27031Orientation.signs 1 0x4297))).map Grid.toRows)
private def box27031_2_gram322_run0 : Option (Grid 12) := box27031_2_gram322_run0Rows.map Grid.ofRows
private theorem box27031_2_gram322_run0_eq : (box27031_2_gram314_right.bind (run row27031Orientation.signs 1 0x4297)) = box27031_2_gram322_run0 := by decide +kernel

private theorem box27031_2_gram322_run : box27031_2_gram314_right.bind (run row27031Orientation.signs 1 0x4297) = box27031_2_gram322_run0 :=
  box27031_2_gram322_run0_eq

private def box27031_2_gram322_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram322_run0 0 0 0 10 (-85661323501211) false).map Grid.toRows)
private def box27031_2_gram322_left : Option (Grid 12) := box27031_2_gram322_leftRows.map Grid.ofRows
private theorem box27031_2_gram322_left_eq : splitChild? row27031Orientation.signs box27031_2_gram322_run0 0 0 0 10 (-85661323501211) false = box27031_2_gram322_left := by decide +kernel

private def box27031_2_gram322_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram322_run0 0 0 0 10 (-85661323501211) true).map Grid.toRows)
private def box27031_2_gram322_right : Option (Grid 12) := box27031_2_gram322_rightRows.map Grid.ofRows
private theorem box27031_2_gram322_right_eq : splitChild? row27031Orientation.signs box27031_2_gram322_run0 0 0 0 10 (-85661323501211) true = box27031_2_gram322_right := by decide +kernel

private def box27031_2_gram323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram322_left.bind (run row27031Orientation.signs 10 0x4297927442707420704242704231423032a0a270))).map Grid.toRows)
private def box27031_2_gram323_run0 : Option (Grid 12) := box27031_2_gram323_run0Rows.map Grid.ofRows
private theorem box27031_2_gram323_run0_eq : (box27031_2_gram322_left.bind (run row27031Orientation.signs 10 0x4297927442707420704242704231423032a0a270)) = box27031_2_gram323_run0 := by decide +kernel

private theorem box27031_2_gram323_run : box27031_2_gram322_left.bind (run row27031Orientation.signs 10 0x4297927442707420704242704231423032a0a270) = box27031_2_gram323_run0 :=
  box27031_2_gram323_run0_eq

def box27031_2_gram323 : Tree 12 := .close 10 0x4297927442707420704242704231423032a0a270
private theorem box27031_2_gram323_checked : box27031_2_gram323.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram322_left = true :=
  Tree.checkToFrom_close_eq box27031_2_gram323_run (by decide +kernel)

private def box27031_2_gram324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram322_right.bind (run row27031Orientation.signs 4 0x423032a0a270a430))).map Grid.toRows)
private def box27031_2_gram324_run0 : Option (Grid 12) := box27031_2_gram324_run0Rows.map Grid.ofRows
private theorem box27031_2_gram324_run0_eq : (box27031_2_gram322_right.bind (run row27031Orientation.signs 4 0x423032a0a270a430)) = box27031_2_gram324_run0 := by decide +kernel

private theorem box27031_2_gram324_run : box27031_2_gram322_right.bind (run row27031Orientation.signs 4 0x423032a0a270a430) = box27031_2_gram324_run0 :=
  box27031_2_gram324_run0_eq

private def box27031_2_gram324_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram324_run0 0 0 0 7 (181253358242383) false).map Grid.toRows)
private def box27031_2_gram324_left : Option (Grid 12) := box27031_2_gram324_leftRows.map Grid.ofRows
private theorem box27031_2_gram324_left_eq : splitChild? row27031Orientation.signs box27031_2_gram324_run0 0 0 0 7 (181253358242383) false = box27031_2_gram324_left := by decide +kernel

private def box27031_2_gram324_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram324_run0 0 0 0 7 (181253358242383) true).map Grid.toRows)
private def box27031_2_gram324_right : Option (Grid 12) := box27031_2_gram324_rightRows.map Grid.ofRows
private theorem box27031_2_gram324_right_eq : splitChild? row27031Orientation.signs box27031_2_gram324_run0 0 0 0 7 (181253358242383) true = box27031_2_gram324_right := by decide +kernel

private def box27031_2_gram325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram324_left.bind (run row27031Orientation.signs 4 0x7420704242a0a270))).map Grid.toRows)
private def box27031_2_gram325_run0 : Option (Grid 12) := box27031_2_gram325_run0Rows.map Grid.ofRows
private theorem box27031_2_gram325_run0_eq : (box27031_2_gram324_left.bind (run row27031Orientation.signs 4 0x7420704242a0a270)) = box27031_2_gram325_run0 := by decide +kernel

private theorem box27031_2_gram325_run : box27031_2_gram324_left.bind (run row27031Orientation.signs 4 0x7420704242a0a270) = box27031_2_gram325_run0 :=
  box27031_2_gram325_run0_eq

def box27031_2_gram325 : Tree 12 := .close 4 0x7420704242a0a270
private theorem box27031_2_gram325_checked : box27031_2_gram325.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram324_left = true :=
  Tree.checkToFrom_close_eq box27031_2_gram325_run (by decide +kernel)

private def box27031_2_gram326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram324_right.bind (run row27031Orientation.signs 6 0x429792744270742042a0a270))).map Grid.toRows)
private def box27031_2_gram326_run0 : Option (Grid 12) := box27031_2_gram326_run0Rows.map Grid.ofRows
private theorem box27031_2_gram326_run0_eq : (box27031_2_gram324_right.bind (run row27031Orientation.signs 6 0x429792744270742042a0a270)) = box27031_2_gram326_run0 := by decide +kernel

private theorem box27031_2_gram326_run : box27031_2_gram324_right.bind (run row27031Orientation.signs 6 0x429792744270742042a0a270) = box27031_2_gram326_run0 :=
  box27031_2_gram326_run0_eq

def box27031_2_gram326 : Tree 12 := .close 6 0x429792744270742042a0a270
private theorem box27031_2_gram326_checked : box27031_2_gram326.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram324_right = true :=
  Tree.checkToFrom_close_eq box27031_2_gram326_run (by decide +kernel)

def box27031_2_gram324 : Tree 12 := .split 4 0x423032a0a270a430 0 7 (181253358242383) box27031_2_gram325 box27031_2_gram326
private theorem box27031_2_gram324_checked : box27031_2_gram324.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram322_right = true :=
  Tree.checkToFrom_split_eq box27031_2_gram324_run box27031_2_gram324_left_eq box27031_2_gram324_right_eq box27031_2_gram325_checked box27031_2_gram326_checked

def box27031_2_gram322 : Tree 12 := .split 1 0x4297 0 10 (-85661323501211) box27031_2_gram323 box27031_2_gram324
private theorem box27031_2_gram322_checked : box27031_2_gram322.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram314_right = true :=
  Tree.checkToFrom_split_eq box27031_2_gram322_run box27031_2_gram322_left_eq box27031_2_gram322_right_eq box27031_2_gram323_checked box27031_2_gram324_checked

def box27031_2_gram314 : Tree 12 := .split 1 0x7320 4 7 (-63039195157743) box27031_2_gram315 box27031_2_gram322
private theorem box27031_2_gram314_checked : box27031_2_gram314.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram304_right = true :=
  Tree.checkToFrom_split_eq box27031_2_gram314_run box27031_2_gram314_left_eq box27031_2_gram314_right_eq box27031_2_gram315_checked box27031_2_gram322_checked

def box27031_2_gram304 : Tree 12 := .split 2 0xa130a410 0 7 (157610525625455) box27031_2_gram305 box27031_2_gram314
private theorem box27031_2_gram304_checked : box27031_2_gram304.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram303_left = true :=
  Tree.checkToFrom_split_eq box27031_2_gram304_run box27031_2_gram304_left_eq box27031_2_gram304_right_eq box27031_2_gram305_checked box27031_2_gram314_checked

private def box27031_2_gram327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram303_right.bind (run row27031Orientation.signs 1 0xa410))).map Grid.toRows)
private def box27031_2_gram327_run0 : Option (Grid 12) := box27031_2_gram327_run0Rows.map Grid.ofRows
private theorem box27031_2_gram327_run0_eq : (box27031_2_gram303_right.bind (run row27031Orientation.signs 1 0xa410)) = box27031_2_gram327_run0 := by decide +kernel

private theorem box27031_2_gram327_run : box27031_2_gram303_right.bind (run row27031Orientation.signs 1 0xa410) = box27031_2_gram327_run0 :=
  box27031_2_gram327_run0_eq

private def box27031_2_gram327_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram327_run0 0 0 0 7 (157610525625455) false).map Grid.toRows)
private def box27031_2_gram327_left : Option (Grid 12) := box27031_2_gram327_leftRows.map Grid.ofRows
private theorem box27031_2_gram327_left_eq : splitChild? row27031Orientation.signs box27031_2_gram327_run0 0 0 0 7 (157610525625455) false = box27031_2_gram327_left := by decide +kernel

private def box27031_2_gram327_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram327_run0 0 0 0 7 (157610525625455) true).map Grid.toRows)
private def box27031_2_gram327_right : Option (Grid 12) := box27031_2_gram327_rightRows.map Grid.ofRows
private theorem box27031_2_gram327_right_eq : splitChild? row27031Orientation.signs box27031_2_gram327_run0 0 0 0 7 (157610525625455) true = box27031_2_gram327_right := by decide +kernel

private def box27031_2_gram328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram327_left.bind (run row27031Orientation.signs 2 0xa2707120))).map Grid.toRows)
private def box27031_2_gram328_run0 : Option (Grid 12) := box27031_2_gram328_run0Rows.map Grid.ofRows
private theorem box27031_2_gram328_run0_eq : (box27031_2_gram327_left.bind (run row27031Orientation.signs 2 0xa2707120)) = box27031_2_gram328_run0 := by decide +kernel

private theorem box27031_2_gram328_run : box27031_2_gram327_left.bind (run row27031Orientation.signs 2 0xa2707120) = box27031_2_gram328_run0 :=
  box27031_2_gram328_run0_eq

private def box27031_2_gram328_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram328_run0 0 0 4 7 (-63039195157743) false).map Grid.toRows)
private def box27031_2_gram328_left : Option (Grid 12) := box27031_2_gram328_leftRows.map Grid.ofRows
private theorem box27031_2_gram328_left_eq : splitChild? row27031Orientation.signs box27031_2_gram328_run0 0 0 4 7 (-63039195157743) false = box27031_2_gram328_left := by decide +kernel

private def box27031_2_gram328_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram328_run0 0 0 4 7 (-63039195157743) true).map Grid.toRows)
private def box27031_2_gram328_right : Option (Grid 12) := box27031_2_gram328_rightRows.map Grid.ofRows
private theorem box27031_2_gram328_right_eq : splitChild? row27031Orientation.signs box27031_2_gram328_run0 0 0 4 7 (-63039195157743) true = box27031_2_gram328_right := by decide +kernel

private theorem box27031_2_gram329_run : box27031_2_gram328_left.bind (run row27031Orientation.signs 0 0x0) = box27031_2_gram328_left :=
  run_from_zero row27031Orientation.signs 0 box27031_2_gram328_left

private def box27031_2_gram329_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram328_left 0 0 0 10 (-37967376557970) false).map Grid.toRows)
private def box27031_2_gram329_left : Option (Grid 12) := box27031_2_gram329_leftRows.map Grid.ofRows
private theorem box27031_2_gram329_left_eq : splitChild? row27031Orientation.signs box27031_2_gram328_left 0 0 0 10 (-37967376557970) false = box27031_2_gram329_left := by decide +kernel

private def box27031_2_gram329_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram328_left 0 0 0 10 (-37967376557970) true).map Grid.toRows)
private def box27031_2_gram329_right : Option (Grid 12) := box27031_2_gram329_rightRows.map Grid.ofRows
private theorem box27031_2_gram329_right_eq : splitChild? row27031Orientation.signs box27031_2_gram328_left 0 0 0 10 (-37967376557970) true = box27031_2_gram329_right := by decide +kernel

private def box27031_2_gram330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram329_left.bind (run row27031Orientation.signs 3 0xa430a130a410))).map Grid.toRows)
private def box27031_2_gram330_run0 : Option (Grid 12) := box27031_2_gram330_run0Rows.map Grid.ofRows
private theorem box27031_2_gram330_run0_eq : (box27031_2_gram329_left.bind (run row27031Orientation.signs 3 0xa430a130a410)) = box27031_2_gram330_run0 := by decide +kernel

private theorem box27031_2_gram330_run : box27031_2_gram329_left.bind (run row27031Orientation.signs 3 0xa430a130a410) = box27031_2_gram330_run0 :=
  box27031_2_gram330_run0_eq

private def box27031_2_gram330_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram330_run0 0 0 0 7 (133967693008527) false).map Grid.toRows)
private def box27031_2_gram330_left : Option (Grid 12) := box27031_2_gram330_leftRows.map Grid.ofRows
private theorem box27031_2_gram330_left_eq : splitChild? row27031Orientation.signs box27031_2_gram330_run0 0 0 0 7 (133967693008527) false = box27031_2_gram330_left := by decide +kernel

private def box27031_2_gram330_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram330_run0 0 0 0 7 (133967693008527) true).map Grid.toRows)
private def box27031_2_gram330_right : Option (Grid 12) := box27031_2_gram330_rightRows.map Grid.ofRows
private theorem box27031_2_gram330_right_eq : splitChild? row27031Orientation.signs box27031_2_gram330_run0 0 0 0 7 (133967693008527) true = box27031_2_gram330_right := by decide +kernel

private def box27031_2_gram331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram330_left.bind (run row27031Orientation.signs 5 0x4297927442a0a470a270))).map Grid.toRows)
private def box27031_2_gram331_run0 : Option (Grid 12) := box27031_2_gram331_run0Rows.map Grid.ofRows
private theorem box27031_2_gram331_run0_eq : (box27031_2_gram330_left.bind (run row27031Orientation.signs 5 0x4297927442a0a470a270)) = box27031_2_gram331_run0 := by decide +kernel

private theorem box27031_2_gram331_run : box27031_2_gram330_left.bind (run row27031Orientation.signs 5 0x4297927442a0a470a270) = box27031_2_gram331_run0 :=
  box27031_2_gram331_run0_eq

def box27031_2_gram331 : Tree 12 := .close 5 0x4297927442a0a470a270
private theorem box27031_2_gram331_checked : box27031_2_gram331.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram330_left = true :=
  Tree.checkToFrom_close_eq box27031_2_gram331_run (by decide +kernel)

private def box27031_2_gram332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram330_right.bind (run row27031Orientation.signs 9 0x4297927442a0a470a471a270714071307320))).map Grid.toRows)
private def box27031_2_gram332_run0 : Option (Grid 12) := box27031_2_gram332_run0Rows.map Grid.ofRows
private theorem box27031_2_gram332_run0_eq : (box27031_2_gram330_right.bind (run row27031Orientation.signs 9 0x4297927442a0a470a471a270714071307320)) = box27031_2_gram332_run0 := by decide +kernel

private theorem box27031_2_gram332_run : box27031_2_gram330_right.bind (run row27031Orientation.signs 9 0x4297927442a0a470a471a270714071307320) = box27031_2_gram332_run0 :=
  box27031_2_gram332_run0_eq

def box27031_2_gram332 : Tree 12 := .close 9 0x4297927442a0a470a471a270714071307320
private theorem box27031_2_gram332_checked : box27031_2_gram332.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram330_right = true :=
  Tree.checkToFrom_close_eq box27031_2_gram332_run (by decide +kernel)

def box27031_2_gram330 : Tree 12 := .split 3 0xa430a130a410 0 7 (133967693008527) box27031_2_gram331 box27031_2_gram332
private theorem box27031_2_gram330_checked : box27031_2_gram330.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram329_left = true :=
  Tree.checkToFrom_split_eq box27031_2_gram330_run box27031_2_gram330_left_eq box27031_2_gram330_right_eq box27031_2_gram331_checked box27031_2_gram332_checked

private def box27031_2_gram333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram329_right.bind (run row27031Orientation.signs 1 0xa430))).map Grid.toRows)
private def box27031_2_gram333_run0 : Option (Grid 12) := box27031_2_gram333_run0Rows.map Grid.ofRows
private theorem box27031_2_gram333_run0_eq : (box27031_2_gram329_right.bind (run row27031Orientation.signs 1 0xa430)) = box27031_2_gram333_run0 := by decide +kernel

private theorem box27031_2_gram333_run : box27031_2_gram329_right.bind (run row27031Orientation.signs 1 0xa430) = box27031_2_gram333_run0 :=
  box27031_2_gram333_run0_eq

private def box27031_2_gram333_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram333_run0 0 0 0 7 (133967693008527) false).map Grid.toRows)
private def box27031_2_gram333_left : Option (Grid 12) := box27031_2_gram333_leftRows.map Grid.ofRows
private theorem box27031_2_gram333_left_eq : splitChild? row27031Orientation.signs box27031_2_gram333_run0 0 0 0 7 (133967693008527) false = box27031_2_gram333_left := by decide +kernel

private def box27031_2_gram333_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram333_run0 0 0 0 7 (133967693008527) true).map Grid.toRows)
private def box27031_2_gram333_right : Option (Grid 12) := box27031_2_gram333_rightRows.map Grid.ofRows
private theorem box27031_2_gram333_right_eq : splitChild? row27031Orientation.signs box27031_2_gram333_run0 0 0 0 7 (133967693008527) true = box27031_2_gram333_right := by decide +kernel

private def box27031_2_gram334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram333_left.bind (run row27031Orientation.signs 6 0x74204297927442a0a470a270))).map Grid.toRows)
private def box27031_2_gram334_run0 : Option (Grid 12) := box27031_2_gram334_run0Rows.map Grid.ofRows
private theorem box27031_2_gram334_run0_eq : (box27031_2_gram333_left.bind (run row27031Orientation.signs 6 0x74204297927442a0a470a270)) = box27031_2_gram334_run0 := by decide +kernel

private theorem box27031_2_gram334_run : box27031_2_gram333_left.bind (run row27031Orientation.signs 6 0x74204297927442a0a470a270) = box27031_2_gram334_run0 :=
  box27031_2_gram334_run0_eq

def box27031_2_gram334 : Tree 12 := .close 6 0x74204297927442a0a470a270
private theorem box27031_2_gram334_checked : box27031_2_gram334.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram333_left = true :=
  Tree.checkToFrom_close_eq box27031_2_gram334_run (by decide +kernel)

private def box27031_2_gram335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram333_right.bind (run row27031Orientation.signs 5 0x4297927442a0a470a270))).map Grid.toRows)
private def box27031_2_gram335_run0 : Option (Grid 12) := box27031_2_gram335_run0Rows.map Grid.ofRows
private theorem box27031_2_gram335_run0_eq : (box27031_2_gram333_right.bind (run row27031Orientation.signs 5 0x4297927442a0a470a270)) = box27031_2_gram335_run0 := by decide +kernel

private theorem box27031_2_gram335_run : box27031_2_gram333_right.bind (run row27031Orientation.signs 5 0x4297927442a0a470a270) = box27031_2_gram335_run0 :=
  box27031_2_gram335_run0_eq

def box27031_2_gram335 : Tree 12 := .close 5 0x4297927442a0a470a270
private theorem box27031_2_gram335_checked : box27031_2_gram335.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram333_right = true :=
  Tree.checkToFrom_close_eq box27031_2_gram335_run (by decide +kernel)

def box27031_2_gram333 : Tree 12 := .split 1 0xa430 0 7 (133967693008527) box27031_2_gram334 box27031_2_gram335
private theorem box27031_2_gram333_checked : box27031_2_gram333.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram329_right = true :=
  Tree.checkToFrom_split_eq box27031_2_gram333_run box27031_2_gram333_left_eq box27031_2_gram333_right_eq box27031_2_gram334_checked box27031_2_gram335_checked

def box27031_2_gram329 : Tree 12 := .split 0 0x0 0 10 (-37967376557970) box27031_2_gram330 box27031_2_gram333
private theorem box27031_2_gram329_checked : box27031_2_gram329.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram328_left = true :=
  Tree.checkToFrom_split_eq box27031_2_gram329_run box27031_2_gram329_left_eq box27031_2_gram329_right_eq box27031_2_gram330_checked box27031_2_gram333_checked

private def box27031_2_gram336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram328_right.bind (run row27031Orientation.signs 26 0xa480a470a0848074804387a187a084a0a14080a3a340704242a0a470a471a130a370734073417140713073417130429773417140))).map Grid.toRows)
private def box27031_2_gram336_run0 : Option (Grid 12) := box27031_2_gram336_run0Rows.map Grid.ofRows
private theorem box27031_2_gram336_run0_eq : (box27031_2_gram328_right.bind (run row27031Orientation.signs 26 0xa480a470a0848074804387a187a084a0a14080a3a340704242a0a470a471a130a370734073417140713073417130429773417140)) = box27031_2_gram336_run0 := by decide +kernel

private theorem box27031_2_gram336_run : box27031_2_gram328_right.bind (run row27031Orientation.signs 26 0xa480a470a0848074804387a187a084a0a14080a3a340704242a0a470a471a130a370734073417140713073417130429773417140) = box27031_2_gram336_run0 :=
  box27031_2_gram336_run0_eq

def box27031_2_gram336 : Tree 12 := .close 26 0xa480a470a0848074804387a187a084a0a14080a3a340704242a0a470a471a130a370734073417140713073417130429773417140
private theorem box27031_2_gram336_checked : box27031_2_gram336.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram328_right = true :=
  Tree.checkToFrom_close_eq box27031_2_gram336_run (by decide +kernel)

def box27031_2_gram328 : Tree 12 := .split 2 0xa2707120 4 7 (-63039195157743) box27031_2_gram329 box27031_2_gram336
private theorem box27031_2_gram328_checked : box27031_2_gram328.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram327_left = true :=
  Tree.checkToFrom_split_eq box27031_2_gram328_run box27031_2_gram328_left_eq box27031_2_gram328_right_eq box27031_2_gram329_checked box27031_2_gram336_checked

private def box27031_2_gram337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram327_right.bind (run row27031Orientation.signs 1 0x7320))).map Grid.toRows)
private def box27031_2_gram337_run0 : Option (Grid 12) := box27031_2_gram337_run0Rows.map Grid.ofRows
private theorem box27031_2_gram337_run0_eq : (box27031_2_gram327_right.bind (run row27031Orientation.signs 1 0x7320)) = box27031_2_gram337_run0 := by decide +kernel

private theorem box27031_2_gram337_run : box27031_2_gram327_right.bind (run row27031Orientation.signs 1 0x7320) = box27031_2_gram337_run0 :=
  box27031_2_gram337_run0_eq

private def box27031_2_gram337_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram337_run0 0 0 4 7 (-63039195157743) false).map Grid.toRows)
private def box27031_2_gram337_left : Option (Grid 12) := box27031_2_gram337_leftRows.map Grid.ofRows
private theorem box27031_2_gram337_left_eq : splitChild? row27031Orientation.signs box27031_2_gram337_run0 0 0 4 7 (-63039195157743) false = box27031_2_gram337_left := by decide +kernel

private def box27031_2_gram337_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram337_run0 0 0 4 7 (-63039195157743) true).map Grid.toRows)
private def box27031_2_gram337_right : Option (Grid 12) := box27031_2_gram337_rightRows.map Grid.ofRows
private theorem box27031_2_gram337_right_eq : splitChild? row27031Orientation.signs box27031_2_gram337_run0 0 0 4 7 (-63039195157743) true = box27031_2_gram337_right := by decide +kernel

private def box27031_2_gram338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram337_left.bind (run row27031Orientation.signs 1 0x4297))).map Grid.toRows)
private def box27031_2_gram338_run0 : Option (Grid 12) := box27031_2_gram338_run0Rows.map Grid.ofRows
private theorem box27031_2_gram338_run0_eq : (box27031_2_gram337_left.bind (run row27031Orientation.signs 1 0x4297)) = box27031_2_gram338_run0 := by decide +kernel

private theorem box27031_2_gram338_run : box27031_2_gram337_left.bind (run row27031Orientation.signs 1 0x4297) = box27031_2_gram338_run0 :=
  box27031_2_gram338_run0_eq

private def box27031_2_gram338_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram338_run0 0 0 0 7 (181253358242383) false).map Grid.toRows)
private def box27031_2_gram338_left : Option (Grid 12) := box27031_2_gram338_leftRows.map Grid.ofRows
private theorem box27031_2_gram338_left_eq : splitChild? row27031Orientation.signs box27031_2_gram338_run0 0 0 0 7 (181253358242383) false = box27031_2_gram338_left := by decide +kernel

private def box27031_2_gram338_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram338_run0 0 0 0 7 (181253358242383) true).map Grid.toRows)
private def box27031_2_gram338_right : Option (Grid 12) := box27031_2_gram338_rightRows.map Grid.ofRows
private theorem box27031_2_gram338_right_eq : splitChild? row27031Orientation.signs box27031_2_gram338_run0 0 0 0 7 (181253358242383) true = box27031_2_gram338_right := by decide +kernel

private def box27031_2_gram339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram338_left.bind (run row27031Orientation.signs 8 0x72407420429792744270423032707340))).map Grid.toRows)
private def box27031_2_gram339_run0 : Option (Grid 12) := box27031_2_gram339_run0Rows.map Grid.ofRows
private theorem box27031_2_gram339_run0_eq : (box27031_2_gram338_left.bind (run row27031Orientation.signs 8 0x72407420429792744270423032707340)) = box27031_2_gram339_run0 := by decide +kernel

private theorem box27031_2_gram339_run : box27031_2_gram338_left.bind (run row27031Orientation.signs 8 0x72407420429792744270423032707340) = box27031_2_gram339_run0 :=
  box27031_2_gram339_run0_eq

def box27031_2_gram339 : Tree 12 := .close 8 0x72407420429792744270423032707340
private theorem box27031_2_gram339_checked : box27031_2_gram339.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram338_left = true :=
  Tree.checkToFrom_close_eq box27031_2_gram339_run (by decide +kernel)

private def box27031_2_gram340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram338_right.bind (run row27031Orientation.signs 22 0x4297923142a0a470a27032707340a43021309374917470a2a072a27032707340714070a2a072a27071307320))).map Grid.toRows)
private def box27031_2_gram340_run0 : Option (Grid 12) := box27031_2_gram340_run0Rows.map Grid.ofRows
private theorem box27031_2_gram340_run0_eq : (box27031_2_gram338_right.bind (run row27031Orientation.signs 22 0x4297923142a0a470a27032707340a43021309374917470a2a072a27032707340714070a2a072a27071307320)) = box27031_2_gram340_run0 := by decide +kernel

private theorem box27031_2_gram340_run : box27031_2_gram338_right.bind (run row27031Orientation.signs 22 0x4297923142a0a470a27032707340a43021309374917470a2a072a27032707340714070a2a072a27071307320) = box27031_2_gram340_run0 :=
  box27031_2_gram340_run0_eq

def box27031_2_gram340 : Tree 12 := .close 22 0x4297923142a0a470a27032707340a43021309374917470a2a072a27032707340714070a2a072a27071307320
private theorem box27031_2_gram340_checked : box27031_2_gram340.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram338_right = true :=
  Tree.checkToFrom_close_eq box27031_2_gram340_run (by decide +kernel)

def box27031_2_gram338 : Tree 12 := .split 1 0x4297 0 7 (181253358242383) box27031_2_gram339 box27031_2_gram340
private theorem box27031_2_gram338_checked : box27031_2_gram338.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram337_left = true :=
  Tree.checkToFrom_split_eq box27031_2_gram338_run box27031_2_gram338_left_eq box27031_2_gram338_right_eq box27031_2_gram339_checked box27031_2_gram340_checked

private def box27031_2_gram341_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram337_right.bind (run row27031Orientation.signs 1 0x4297))).map Grid.toRows)
private def box27031_2_gram341_run0 : Option (Grid 12) := box27031_2_gram341_run0Rows.map Grid.ofRows
private theorem box27031_2_gram341_run0_eq : (box27031_2_gram337_right.bind (run row27031Orientation.signs 1 0x4297)) = box27031_2_gram341_run0 := by decide +kernel

private theorem box27031_2_gram341_run : box27031_2_gram337_right.bind (run row27031Orientation.signs 1 0x4297) = box27031_2_gram341_run0 :=
  box27031_2_gram341_run0_eq

private def box27031_2_gram341_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram341_run0 0 0 0 7 (181253358242383) false).map Grid.toRows)
private def box27031_2_gram341_left : Option (Grid 12) := box27031_2_gram341_leftRows.map Grid.ofRows
private theorem box27031_2_gram341_left_eq : splitChild? row27031Orientation.signs box27031_2_gram341_run0 0 0 0 7 (181253358242383) false = box27031_2_gram341_left := by decide +kernel

private def box27031_2_gram341_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram341_run0 0 0 0 7 (181253358242383) true).map Grid.toRows)
private def box27031_2_gram341_right : Option (Grid 12) := box27031_2_gram341_rightRows.map Grid.ofRows
private theorem box27031_2_gram341_right_eq : splitChild? row27031Orientation.signs box27031_2_gram341_run0 0 0 0 7 (181253358242383) true = box27031_2_gram341_right := by decide +kernel

private def box27031_2_gram342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram341_left.bind (run row27031Orientation.signs 8 0x70424270423032707340734171407130))).map Grid.toRows)
private def box27031_2_gram342_run0 : Option (Grid 12) := box27031_2_gram342_run0Rows.map Grid.ofRows
private theorem box27031_2_gram342_run0_eq : (box27031_2_gram341_left.bind (run row27031Orientation.signs 8 0x70424270423032707340734171407130)) = box27031_2_gram342_run0 := by decide +kernel

private theorem box27031_2_gram342_run : box27031_2_gram341_left.bind (run row27031Orientation.signs 8 0x70424270423032707340734171407130) = box27031_2_gram342_run0 :=
  box27031_2_gram342_run0_eq

def box27031_2_gram342 : Tree 12 := .close 8 0x70424270423032707340734171407130
private theorem box27031_2_gram342_checked : box27031_2_gram342.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram341_left = true :=
  Tree.checkToFrom_close_eq box27031_2_gram342_run (by decide +kernel)

private def box27031_2_gram343_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram341_right.bind (run row27031Orientation.signs 9 0x70a27042a2704270423070a2a27032707320))).map Grid.toRows)
private def box27031_2_gram343_run0 : Option (Grid 12) := box27031_2_gram343_run0Rows.map Grid.ofRows
private theorem box27031_2_gram343_run0_eq : (box27031_2_gram341_right.bind (run row27031Orientation.signs 9 0x70a27042a2704270423070a2a27032707320)) = box27031_2_gram343_run0 := by decide +kernel

private theorem box27031_2_gram343_run : box27031_2_gram341_right.bind (run row27031Orientation.signs 9 0x70a27042a2704270423070a2a27032707320) = box27031_2_gram343_run0 :=
  box27031_2_gram343_run0_eq

def box27031_2_gram343 : Tree 12 := .close 9 0x70a27042a2704270423070a2a27032707320
private theorem box27031_2_gram343_checked : box27031_2_gram343.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram341_right = true :=
  Tree.checkToFrom_close_eq box27031_2_gram343_run (by decide +kernel)

def box27031_2_gram341 : Tree 12 := .split 1 0x4297 0 7 (181253358242383) box27031_2_gram342 box27031_2_gram343
private theorem box27031_2_gram341_checked : box27031_2_gram341.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram337_right = true :=
  Tree.checkToFrom_split_eq box27031_2_gram341_run box27031_2_gram341_left_eq box27031_2_gram341_right_eq box27031_2_gram342_checked box27031_2_gram343_checked

def box27031_2_gram337 : Tree 12 := .split 1 0x7320 4 7 (-63039195157743) box27031_2_gram338 box27031_2_gram341
private theorem box27031_2_gram337_checked : box27031_2_gram337.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram327_right = true :=
  Tree.checkToFrom_split_eq box27031_2_gram337_run box27031_2_gram337_left_eq box27031_2_gram337_right_eq box27031_2_gram338_checked box27031_2_gram341_checked

def box27031_2_gram327 : Tree 12 := .split 1 0xa410 0 7 (157610525625455) box27031_2_gram328 box27031_2_gram337
private theorem box27031_2_gram327_checked : box27031_2_gram327.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram303_right = true :=
  Tree.checkToFrom_split_eq box27031_2_gram327_run box27031_2_gram327_left_eq box27031_2_gram327_right_eq box27031_2_gram328_checked box27031_2_gram337_checked

def box27031_2_gram303 : Tree 12 := .split 0 0x0 0 10 (-61814350029590) box27031_2_gram304 box27031_2_gram327
theorem box27031_2_gram303_checked : box27031_2_gram303.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram221_right = true :=
  Tree.checkToFrom_split_eq box27031_2_gram303_run box27031_2_gram303_left_eq box27031_2_gram303_right_eq box27031_2_gram304_checked box27031_2_gram327_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
