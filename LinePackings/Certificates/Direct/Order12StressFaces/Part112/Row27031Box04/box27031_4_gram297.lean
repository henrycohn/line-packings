module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box04.Bounds

/-! # Gram checks for row 27031 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27031_4_gram297_run : box27031_4_gram221_right.bind (run row27031Orientation.signs 0 0x0) = box27031_4_gram221_right :=
  run_from_zero row27031Orientation.signs 0 box27031_4_gram221_right

private def box27031_4_gram297_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram221_right 0 0 0 10 (-63135425826828) false).map Grid.toRows)
private def box27031_4_gram297_left : Option (Grid 12) := box27031_4_gram297_leftRows.map Grid.ofRows
private theorem box27031_4_gram297_left_eq : splitChild? row27031Orientation.signs box27031_4_gram221_right 0 0 0 10 (-63135425826828) false = box27031_4_gram297_left := by decide +kernel

private def box27031_4_gram297_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram221_right 0 0 0 10 (-63135425826828) true).map Grid.toRows)
private def box27031_4_gram297_right : Option (Grid 12) := box27031_4_gram297_rightRows.map Grid.ofRows
private theorem box27031_4_gram297_right_eq : splitChild? row27031Orientation.signs box27031_4_gram221_right 0 0 0 10 (-63135425826828) true = box27031_4_gram297_right := by decide +kernel

private theorem box27031_4_gram298_run : box27031_4_gram297_left.bind (run row27031Orientation.signs 0 0x0) = box27031_4_gram297_left :=
  run_from_zero row27031Orientation.signs 0 box27031_4_gram297_left

private def box27031_4_gram298_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram297_left 0 0 0 7 (158702531986860) false).map Grid.toRows)
private def box27031_4_gram298_left : Option (Grid 12) := box27031_4_gram298_leftRows.map Grid.ofRows
private theorem box27031_4_gram298_left_eq : splitChild? row27031Orientation.signs box27031_4_gram297_left 0 0 0 7 (158702531986860) false = box27031_4_gram298_left := by decide +kernel

private def box27031_4_gram298_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram297_left 0 0 0 7 (158702531986860) true).map Grid.toRows)
private def box27031_4_gram298_right : Option (Grid 12) := box27031_4_gram298_rightRows.map Grid.ofRows
private theorem box27031_4_gram298_right_eq : splitChild? row27031Orientation.signs box27031_4_gram297_left 0 0 0 7 (158702531986860) true = box27031_4_gram298_right := by decide +kernel

private def box27031_4_gram299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram298_left.bind (run row27031Orientation.signs 4 0x7120213032a0a270))).map Grid.toRows)
private def box27031_4_gram299_run0 : Option (Grid 12) := box27031_4_gram299_run0Rows.map Grid.ofRows
private theorem box27031_4_gram299_run0_eq : (box27031_4_gram298_left.bind (run row27031Orientation.signs 4 0x7120213032a0a270)) = box27031_4_gram299_run0 := by decide +kernel

private theorem box27031_4_gram299_run : box27031_4_gram298_left.bind (run row27031Orientation.signs 4 0x7120213032a0a270) = box27031_4_gram299_run0 :=
  box27031_4_gram299_run0_eq

private def box27031_4_gram299_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram299_run0 0 0 4 7 (-64837470614227) false).map Grid.toRows)
private def box27031_4_gram299_left : Option (Grid 12) := box27031_4_gram299_leftRows.map Grid.ofRows
private theorem box27031_4_gram299_left_eq : splitChild? row27031Orientation.signs box27031_4_gram299_run0 0 0 4 7 (-64837470614227) false = box27031_4_gram299_left := by decide +kernel

private def box27031_4_gram299_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram299_run0 0 0 4 7 (-64837470614227) true).map Grid.toRows)
private def box27031_4_gram299_right : Option (Grid 12) := box27031_4_gram299_rightRows.map Grid.ofRows
private theorem box27031_4_gram299_right_eq : splitChild? row27031Orientation.signs box27031_4_gram299_run0 0 0 4 7 (-64837470614227) true = box27031_4_gram299_right := by decide +kernel

private def box27031_4_gram300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram299_left.bind (run row27031Orientation.signs 1 0x4297))).map Grid.toRows)
private def box27031_4_gram300_run0 : Option (Grid 12) := box27031_4_gram300_run0Rows.map Grid.ofRows
private theorem box27031_4_gram300_run0_eq : (box27031_4_gram299_left.bind (run row27031Orientation.signs 1 0x4297)) = box27031_4_gram300_run0 := by decide +kernel

private theorem box27031_4_gram300_run : box27031_4_gram299_left.bind (run row27031Orientation.signs 1 0x4297) = box27031_4_gram300_run0 :=
  box27031_4_gram300_run0_eq

private def box27031_4_gram300_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram300_run0 0 0 0 10 (-86885365301220) false).map Grid.toRows)
private def box27031_4_gram300_left : Option (Grid 12) := box27031_4_gram300_leftRows.map Grid.ofRows
private theorem box27031_4_gram300_left_eq : splitChild? row27031Orientation.signs box27031_4_gram300_run0 0 0 0 10 (-86885365301220) false = box27031_4_gram300_left := by decide +kernel

private def box27031_4_gram300_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram300_run0 0 0 0 10 (-86885365301220) true).map Grid.toRows)
private def box27031_4_gram300_right : Option (Grid 12) := box27031_4_gram300_rightRows.map Grid.ofRows
private theorem box27031_4_gram300_right_eq : splitChild? row27031Orientation.signs box27031_4_gram300_run0 0 0 0 10 (-86885365301220) true = box27031_4_gram300_right := by decide +kernel

private def box27031_4_gram301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram300_left.bind (run row27031Orientation.signs 8 0x42314230213073a032a0a270a130a410))).map Grid.toRows)
private def box27031_4_gram301_run0 : Option (Grid 12) := box27031_4_gram301_run0Rows.map Grid.ofRows
private theorem box27031_4_gram301_run0_eq : (box27031_4_gram300_left.bind (run row27031Orientation.signs 8 0x42314230213073a032a0a270a130a410)) = box27031_4_gram301_run0 := by decide +kernel

private theorem box27031_4_gram301_run : box27031_4_gram300_left.bind (run row27031Orientation.signs 8 0x42314230213073a032a0a270a130a410) = box27031_4_gram301_run0 :=
  box27031_4_gram301_run0_eq

private def box27031_4_gram301_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram301_run0 0 0 0 7 (135236266643701) false).map Grid.toRows)
private def box27031_4_gram301_left : Option (Grid 12) := box27031_4_gram301_leftRows.map Grid.ofRows
private theorem box27031_4_gram301_left_eq : splitChild? row27031Orientation.signs box27031_4_gram301_run0 0 0 0 7 (135236266643701) false = box27031_4_gram301_left := by decide +kernel

private def box27031_4_gram301_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram301_run0 0 0 0 7 (135236266643701) true).map Grid.toRows)
private def box27031_4_gram301_right : Option (Grid 12) := box27031_4_gram301_rightRows.map Grid.ofRows
private theorem box27031_4_gram301_right_eq : splitChild? row27031Orientation.signs box27031_4_gram301_run0 0 0 0 7 (135236266643701) true = box27031_4_gram301_right := by decide +kernel

private def box27031_4_gram302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram301_left.bind (run row27031Orientation.signs 4 0xa074a47171407130))).map Grid.toRows)
private def box27031_4_gram302_run0 : Option (Grid 12) := box27031_4_gram302_run0Rows.map Grid.ofRows
private theorem box27031_4_gram302_run0_eq : (box27031_4_gram301_left.bind (run row27031Orientation.signs 4 0xa074a47171407130)) = box27031_4_gram302_run0 := by decide +kernel

private theorem box27031_4_gram302_run : box27031_4_gram301_left.bind (run row27031Orientation.signs 4 0xa074a47171407130) = box27031_4_gram302_run0 :=
  box27031_4_gram302_run0_eq

def box27031_4_gram302 : Tree 12 := .close 4 0xa074a47171407130
private theorem box27031_4_gram302_checked : box27031_4_gram302.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram301_left = true :=
  Tree.checkToFrom_close_eq box27031_4_gram302_run (by decide +kernel)

private def box27031_4_gram303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram301_right.bind (run row27031Orientation.signs 4 0x7420429792744270))).map Grid.toRows)
private def box27031_4_gram303_run0 : Option (Grid 12) := box27031_4_gram303_run0Rows.map Grid.ofRows
private theorem box27031_4_gram303_run0_eq : (box27031_4_gram301_right.bind (run row27031Orientation.signs 4 0x7420429792744270)) = box27031_4_gram303_run0 := by decide +kernel

private theorem box27031_4_gram303_run : box27031_4_gram301_right.bind (run row27031Orientation.signs 4 0x7420429792744270) = box27031_4_gram303_run0 :=
  box27031_4_gram303_run0_eq

def box27031_4_gram303 : Tree 12 := .close 4 0x7420429792744270
private theorem box27031_4_gram303_checked : box27031_4_gram303.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram301_right = true :=
  Tree.checkToFrom_close_eq box27031_4_gram303_run (by decide +kernel)

def box27031_4_gram301 : Tree 12 := .split 8 0x42314230213073a032a0a270a130a410 0 7 (135236266643701) box27031_4_gram302 box27031_4_gram303
private theorem box27031_4_gram301_checked : box27031_4_gram301.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram300_left = true :=
  Tree.checkToFrom_split_eq box27031_4_gram301_run box27031_4_gram301_left_eq box27031_4_gram301_right_eq box27031_4_gram302_checked box27031_4_gram303_checked

private def box27031_4_gram304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram300_right.bind (run row27031Orientation.signs 6 0x42a0423032a0a270a430a310))).map Grid.toRows)
private def box27031_4_gram304_run0 : Option (Grid 12) := box27031_4_gram304_run0Rows.map Grid.ofRows
private theorem box27031_4_gram304_run0_eq : (box27031_4_gram300_right.bind (run row27031Orientation.signs 6 0x42a0423032a0a270a430a310)) = box27031_4_gram304_run0 := by decide +kernel

private theorem box27031_4_gram304_run : box27031_4_gram300_right.bind (run row27031Orientation.signs 6 0x42a0423032a0a270a430a310) = box27031_4_gram304_run0 :=
  box27031_4_gram304_run0_eq

private def box27031_4_gram304_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram304_run0 0 0 0 7 (135236266643701) false).map Grid.toRows)
private def box27031_4_gram304_left : Option (Grid 12) := box27031_4_gram304_leftRows.map Grid.ofRows
private theorem box27031_4_gram304_left_eq : splitChild? row27031Orientation.signs box27031_4_gram304_run0 0 0 0 7 (135236266643701) false = box27031_4_gram304_left := by decide +kernel

private def box27031_4_gram304_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram304_run0 0 0 0 7 (135236266643701) true).map Grid.toRows)
private def box27031_4_gram304_right : Option (Grid 12) := box27031_4_gram304_rightRows.map Grid.ofRows
private theorem box27031_4_gram304_right_eq : splitChild? row27031Orientation.signs box27031_4_gram304_run0 0 0 0 7 (135236266643701) true = box27031_4_gram304_right := by decide +kernel

private def box27031_4_gram305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram304_left.bind (run row27031Orientation.signs 4 0x7420429792744270))).map Grid.toRows)
private def box27031_4_gram305_run0 : Option (Grid 12) := box27031_4_gram305_run0Rows.map Grid.ofRows
private theorem box27031_4_gram305_run0_eq : (box27031_4_gram304_left.bind (run row27031Orientation.signs 4 0x7420429792744270)) = box27031_4_gram305_run0 := by decide +kernel

private theorem box27031_4_gram305_run : box27031_4_gram304_left.bind (run row27031Orientation.signs 4 0x7420429792744270) = box27031_4_gram305_run0 :=
  box27031_4_gram305_run0_eq

def box27031_4_gram305 : Tree 12 := .close 4 0x7420429792744270
private theorem box27031_4_gram305_checked : box27031_4_gram305.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram304_left = true :=
  Tree.checkToFrom_close_eq box27031_4_gram305_run (by decide +kernel)

private def box27031_4_gram306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram304_right.bind (run row27031Orientation.signs 4 0x7420429792744270))).map Grid.toRows)
private def box27031_4_gram306_run0 : Option (Grid 12) := box27031_4_gram306_run0Rows.map Grid.ofRows
private theorem box27031_4_gram306_run0_eq : (box27031_4_gram304_right.bind (run row27031Orientation.signs 4 0x7420429792744270)) = box27031_4_gram306_run0 := by decide +kernel

private theorem box27031_4_gram306_run : box27031_4_gram304_right.bind (run row27031Orientation.signs 4 0x7420429792744270) = box27031_4_gram306_run0 :=
  box27031_4_gram306_run0_eq

def box27031_4_gram306 : Tree 12 := .close 4 0x7420429792744270
private theorem box27031_4_gram306_checked : box27031_4_gram306.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram304_right = true :=
  Tree.checkToFrom_close_eq box27031_4_gram306_run (by decide +kernel)

def box27031_4_gram304 : Tree 12 := .split 6 0x42a0423032a0a270a430a310 0 7 (135236266643701) box27031_4_gram305 box27031_4_gram306
private theorem box27031_4_gram304_checked : box27031_4_gram304.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram300_right = true :=
  Tree.checkToFrom_split_eq box27031_4_gram304_run box27031_4_gram304_left_eq box27031_4_gram304_right_eq box27031_4_gram305_checked box27031_4_gram306_checked

def box27031_4_gram300 : Tree 12 := .split 1 0x4297 0 10 (-86885365301220) box27031_4_gram301 box27031_4_gram304
private theorem box27031_4_gram300_checked : box27031_4_gram300.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram299_left = true :=
  Tree.checkToFrom_split_eq box27031_4_gram300_run box27031_4_gram300_left_eq box27031_4_gram300_right_eq box27031_4_gram301_checked box27031_4_gram304_checked

private def box27031_4_gram307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram299_right.bind (run row27031Orientation.signs 2 0x73417140))).map Grid.toRows)
private def box27031_4_gram307_run0 : Option (Grid 12) := box27031_4_gram307_run0Rows.map Grid.ofRows
private theorem box27031_4_gram307_run0_eq : (box27031_4_gram299_right.bind (run row27031Orientation.signs 2 0x73417140)) = box27031_4_gram307_run0 := by decide +kernel

private theorem box27031_4_gram307_run : box27031_4_gram299_right.bind (run row27031Orientation.signs 2 0x73417140) = box27031_4_gram307_run0 :=
  box27031_4_gram307_run0_eq

private def box27031_4_gram307_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram307_run0 0 0 0 10 (-86885365301220) false).map Grid.toRows)
private def box27031_4_gram307_left : Option (Grid 12) := box27031_4_gram307_leftRows.map Grid.ofRows
private theorem box27031_4_gram307_left_eq : splitChild? row27031Orientation.signs box27031_4_gram307_run0 0 0 0 10 (-86885365301220) false = box27031_4_gram307_left := by decide +kernel

private def box27031_4_gram307_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram307_run0 0 0 0 10 (-86885365301220) true).map Grid.toRows)
private def box27031_4_gram307_right : Option (Grid 12) := box27031_4_gram307_rightRows.map Grid.ofRows
private theorem box27031_4_gram307_right_eq : splitChild? row27031Orientation.signs box27031_4_gram307_run0 0 0 0 10 (-86885365301220) true = box27031_4_gram307_right := by decide +kernel

private def box27031_4_gram308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram307_left.bind (run row27031Orientation.signs 9 0x43212140423042a732a0a470a270a410a310))).map Grid.toRows)
private def box27031_4_gram308_run0 : Option (Grid 12) := box27031_4_gram308_run0Rows.map Grid.ofRows
private theorem box27031_4_gram308_run0_eq : (box27031_4_gram307_left.bind (run row27031Orientation.signs 9 0x43212140423042a732a0a470a270a410a310)) = box27031_4_gram308_run0 := by decide +kernel

private theorem box27031_4_gram308_run : box27031_4_gram307_left.bind (run row27031Orientation.signs 9 0x43212140423042a732a0a470a270a410a310) = box27031_4_gram308_run0 :=
  box27031_4_gram308_run0_eq

def box27031_4_gram308 : Tree 12 := .close 9 0x43212140423042a732a0a470a270a410a310
private theorem box27031_4_gram308_checked : box27031_4_gram308.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram307_left = true :=
  Tree.checkToFrom_close_eq box27031_4_gram308_run (by decide +kernel)

private def box27031_4_gram309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram307_right.bind (run row27031Orientation.signs 10 0xa074a471714071307341713073a0a130a410a310))).map Grid.toRows)
private def box27031_4_gram309_run0 : Option (Grid 12) := box27031_4_gram309_run0Rows.map Grid.ofRows
private theorem box27031_4_gram309_run0_eq : (box27031_4_gram307_right.bind (run row27031Orientation.signs 10 0xa074a471714071307341713073a0a130a410a310)) = box27031_4_gram309_run0 := by decide +kernel

private theorem box27031_4_gram309_run : box27031_4_gram307_right.bind (run row27031Orientation.signs 10 0xa074a471714071307341713073a0a130a410a310) = box27031_4_gram309_run0 :=
  box27031_4_gram309_run0_eq

def box27031_4_gram309 : Tree 12 := .close 10 0xa074a471714071307341713073a0a130a410a310
private theorem box27031_4_gram309_checked : box27031_4_gram309.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram307_right = true :=
  Tree.checkToFrom_close_eq box27031_4_gram309_run (by decide +kernel)

def box27031_4_gram307 : Tree 12 := .split 2 0x73417140 0 10 (-86885365301220) box27031_4_gram308 box27031_4_gram309
private theorem box27031_4_gram307_checked : box27031_4_gram307.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram299_right = true :=
  Tree.checkToFrom_split_eq box27031_4_gram307_run box27031_4_gram307_left_eq box27031_4_gram307_right_eq box27031_4_gram308_checked box27031_4_gram309_checked

def box27031_4_gram299 : Tree 12 := .split 4 0x7120213032a0a270 4 7 (-64837470614227) box27031_4_gram300 box27031_4_gram307
private theorem box27031_4_gram299_checked : box27031_4_gram299.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram298_left = true :=
  Tree.checkToFrom_split_eq box27031_4_gram299_run box27031_4_gram299_left_eq box27031_4_gram299_right_eq box27031_4_gram300_checked box27031_4_gram307_checked

private def box27031_4_gram310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram298_right.bind (run row27031Orientation.signs 1 0x7320))).map Grid.toRows)
private def box27031_4_gram310_run0 : Option (Grid 12) := box27031_4_gram310_run0Rows.map Grid.ofRows
private theorem box27031_4_gram310_run0_eq : (box27031_4_gram298_right.bind (run row27031Orientation.signs 1 0x7320)) = box27031_4_gram310_run0 := by decide +kernel

private theorem box27031_4_gram310_run : box27031_4_gram298_right.bind (run row27031Orientation.signs 1 0x7320) = box27031_4_gram310_run0 :=
  box27031_4_gram310_run0_eq

private def box27031_4_gram310_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram310_run0 0 0 4 7 (-64837470614227) false).map Grid.toRows)
private def box27031_4_gram310_left : Option (Grid 12) := box27031_4_gram310_leftRows.map Grid.ofRows
private theorem box27031_4_gram310_left_eq : splitChild? row27031Orientation.signs box27031_4_gram310_run0 0 0 4 7 (-64837470614227) false = box27031_4_gram310_left := by decide +kernel

private def box27031_4_gram310_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram310_run0 0 0 4 7 (-64837470614227) true).map Grid.toRows)
private def box27031_4_gram310_right : Option (Grid 12) := box27031_4_gram310_rightRows.map Grid.ofRows
private theorem box27031_4_gram310_right_eq : splitChild? row27031Orientation.signs box27031_4_gram310_run0 0 0 4 7 (-64837470614227) true = box27031_4_gram310_right := by decide +kernel

private def box27031_4_gram311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram310_left.bind (run row27031Orientation.signs 1 0x7340))).map Grid.toRows)
private def box27031_4_gram311_run0 : Option (Grid 12) := box27031_4_gram311_run0Rows.map Grid.ofRows
private theorem box27031_4_gram311_run0_eq : (box27031_4_gram310_left.bind (run row27031Orientation.signs 1 0x7340)) = box27031_4_gram311_run0 := by decide +kernel

private theorem box27031_4_gram311_run : box27031_4_gram310_left.bind (run row27031Orientation.signs 1 0x7340) = box27031_4_gram311_run0 :=
  box27031_4_gram311_run0_eq

private def box27031_4_gram311_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram311_run0 0 0 0 10 (-86885365301220) false).map Grid.toRows)
private def box27031_4_gram311_left : Option (Grid 12) := box27031_4_gram311_leftRows.map Grid.ofRows
private theorem box27031_4_gram311_left_eq : splitChild? row27031Orientation.signs box27031_4_gram311_run0 0 0 0 10 (-86885365301220) false = box27031_4_gram311_left := by decide +kernel

private def box27031_4_gram311_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram311_run0 0 0 0 10 (-86885365301220) true).map Grid.toRows)
private def box27031_4_gram311_right : Option (Grid 12) := box27031_4_gram311_rightRows.map Grid.ofRows
private theorem box27031_4_gram311_right_eq : splitChild? row27031Orientation.signs box27031_4_gram311_run0 0 0 0 10 (-86885365301220) true = box27031_4_gram311_right := by decide +kernel

private def box27031_4_gram312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram311_left.bind (run row27031Orientation.signs 5 0x4231423032a0a270a410))).map Grid.toRows)
private def box27031_4_gram312_run0 : Option (Grid 12) := box27031_4_gram312_run0Rows.map Grid.ofRows
private theorem box27031_4_gram312_run0_eq : (box27031_4_gram311_left.bind (run row27031Orientation.signs 5 0x4231423032a0a270a410)) = box27031_4_gram312_run0 := by decide +kernel

private theorem box27031_4_gram312_run : box27031_4_gram311_left.bind (run row27031Orientation.signs 5 0x4231423032a0a270a410) = box27031_4_gram312_run0 :=
  box27031_4_gram312_run0_eq

private def box27031_4_gram312_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram312_run0 0 0 0 7 (182168797330018) false).map Grid.toRows)
private def box27031_4_gram312_left : Option (Grid 12) := box27031_4_gram312_leftRows.map Grid.ofRows
private theorem box27031_4_gram312_left_eq : splitChild? row27031Orientation.signs box27031_4_gram312_run0 0 0 0 7 (182168797330018) false = box27031_4_gram312_left := by decide +kernel

private def box27031_4_gram312_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram312_run0 0 0 0 7 (182168797330018) true).map Grid.toRows)
private def box27031_4_gram312_right : Option (Grid 12) := box27031_4_gram312_rightRows.map Grid.ofRows
private theorem box27031_4_gram312_right_eq : splitChild? row27031Orientation.signs box27031_4_gram312_run0 0 0 0 7 (182168797330018) true = box27031_4_gram312_right := by decide +kernel

private def box27031_4_gram313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram312_left.bind (run row27031Orientation.signs 15 0xa0949074907292a1a971a470a430a13021309174a370a270734071407130))).map Grid.toRows)
private def box27031_4_gram313_run0 : Option (Grid 12) := box27031_4_gram313_run0Rows.map Grid.ofRows
private theorem box27031_4_gram313_run0_eq : (box27031_4_gram312_left.bind (run row27031Orientation.signs 15 0xa0949074907292a1a971a470a430a13021309174a370a270734071407130)) = box27031_4_gram313_run0 := by decide +kernel

private theorem box27031_4_gram313_run : box27031_4_gram312_left.bind (run row27031Orientation.signs 15 0xa0949074907292a1a971a470a430a13021309174a370a270734071407130) = box27031_4_gram313_run0 :=
  box27031_4_gram313_run0_eq

def box27031_4_gram313 : Tree 12 := .close 15 0xa0949074907292a1a971a470a430a13021309174a370a270734071407130
private theorem box27031_4_gram313_checked : box27031_4_gram313.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram312_left = true :=
  Tree.checkToFrom_close_eq box27031_4_gram313_run (by decide +kernel)

private def box27031_4_gram314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram312_right.bind (run row27031Orientation.signs 16 0x7240429792a1a9717140a130713021309174a370a27042707340714071307320))).map Grid.toRows)
private def box27031_4_gram314_run0 : Option (Grid 12) := box27031_4_gram314_run0Rows.map Grid.ofRows
private theorem box27031_4_gram314_run0_eq : (box27031_4_gram312_right.bind (run row27031Orientation.signs 16 0x7240429792a1a9717140a130713021309174a370a27042707340714071307320)) = box27031_4_gram314_run0 := by decide +kernel

private theorem box27031_4_gram314_run : box27031_4_gram312_right.bind (run row27031Orientation.signs 16 0x7240429792a1a9717140a130713021309174a370a27042707340714071307320) = box27031_4_gram314_run0 :=
  box27031_4_gram314_run0_eq

def box27031_4_gram314 : Tree 12 := .close 16 0x7240429792a1a9717140a130713021309174a370a27042707340714071307320
private theorem box27031_4_gram314_checked : box27031_4_gram314.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram312_right = true :=
  Tree.checkToFrom_close_eq box27031_4_gram314_run (by decide +kernel)

def box27031_4_gram312 : Tree 12 := .split 5 0x4231423032a0a270a410 0 7 (182168797330018) box27031_4_gram313 box27031_4_gram314
private theorem box27031_4_gram312_checked : box27031_4_gram312.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram311_left = true :=
  Tree.checkToFrom_split_eq box27031_4_gram312_run box27031_4_gram312_left_eq box27031_4_gram312_right_eq box27031_4_gram313_checked box27031_4_gram314_checked

private def box27031_4_gram315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram311_right.bind (run row27031Orientation.signs 5 0x423032a0a270a430a410))).map Grid.toRows)
private def box27031_4_gram315_run0 : Option (Grid 12) := box27031_4_gram315_run0Rows.map Grid.ofRows
private theorem box27031_4_gram315_run0_eq : (box27031_4_gram311_right.bind (run row27031Orientation.signs 5 0x423032a0a270a430a410)) = box27031_4_gram315_run0 := by decide +kernel

private theorem box27031_4_gram315_run : box27031_4_gram311_right.bind (run row27031Orientation.signs 5 0x423032a0a270a430a410) = box27031_4_gram315_run0 :=
  box27031_4_gram315_run0_eq

private def box27031_4_gram315_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram315_run0 0 0 0 7 (182168797330018) false).map Grid.toRows)
private def box27031_4_gram315_left : Option (Grid 12) := box27031_4_gram315_leftRows.map Grid.ofRows
private theorem box27031_4_gram315_left_eq : splitChild? row27031Orientation.signs box27031_4_gram315_run0 0 0 0 7 (182168797330018) false = box27031_4_gram315_left := by decide +kernel

private def box27031_4_gram315_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram315_run0 0 0 0 7 (182168797330018) true).map Grid.toRows)
private def box27031_4_gram315_right : Option (Grid 12) := box27031_4_gram315_rightRows.map Grid.ofRows
private theorem box27031_4_gram315_right_eq : splitChild? row27031Orientation.signs box27031_4_gram315_run0 0 0 0 7 (182168797330018) true = box27031_4_gram315_right := by decide +kernel

private def box27031_4_gram316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram315_left.bind (run row27031Orientation.signs 12 0x429792a1a97142a0a430a1309174a370a270734071407130))).map Grid.toRows)
private def box27031_4_gram316_run0 : Option (Grid 12) := box27031_4_gram316_run0Rows.map Grid.ofRows
private theorem box27031_4_gram316_run0_eq : (box27031_4_gram315_left.bind (run row27031Orientation.signs 12 0x429792a1a97142a0a430a1309174a370a270734071407130)) = box27031_4_gram316_run0 := by decide +kernel

private theorem box27031_4_gram316_run : box27031_4_gram315_left.bind (run row27031Orientation.signs 12 0x429792a1a97142a0a430a1309174a370a270734071407130) = box27031_4_gram316_run0 :=
  box27031_4_gram316_run0_eq

def box27031_4_gram316 : Tree 12 := .close 12 0x429792a1a97142a0a430a1309174a370a270734071407130
private theorem box27031_4_gram316_checked : box27031_4_gram316.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram315_left = true :=
  Tree.checkToFrom_close_eq box27031_4_gram316_run (by decide +kernel)

private def box27031_4_gram317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram315_right.bind (run row27031Orientation.signs 13 0xa270a1309174a37071407130213070a242a0a270327073407320))).map Grid.toRows)
private def box27031_4_gram317_run0 : Option (Grid 12) := box27031_4_gram317_run0Rows.map Grid.ofRows
private theorem box27031_4_gram317_run0_eq : (box27031_4_gram315_right.bind (run row27031Orientation.signs 13 0xa270a1309174a37071407130213070a242a0a270327073407320)) = box27031_4_gram317_run0 := by decide +kernel

private theorem box27031_4_gram317_run : box27031_4_gram315_right.bind (run row27031Orientation.signs 13 0xa270a1309174a37071407130213070a242a0a270327073407320) = box27031_4_gram317_run0 :=
  box27031_4_gram317_run0_eq

private def box27031_4_gram317_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram317_run0 0 0 4 7 (-88303735957386) false).map Grid.toRows)
private def box27031_4_gram317_left : Option (Grid 12) := box27031_4_gram317_leftRows.map Grid.ofRows
private theorem box27031_4_gram317_left_eq : splitChild? row27031Orientation.signs box27031_4_gram317_run0 0 0 4 7 (-88303735957386) false = box27031_4_gram317_left := by decide +kernel

private def box27031_4_gram317_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram317_run0 0 0 4 7 (-88303735957386) true).map Grid.toRows)
private def box27031_4_gram317_right : Option (Grid 12) := box27031_4_gram317_rightRows.map Grid.ofRows
private theorem box27031_4_gram317_right_eq : splitChild? row27031Orientation.signs box27031_4_gram317_run0 0 0 4 7 (-88303735957386) true = box27031_4_gram317_right := by decide +kernel

private def box27031_4_gram318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram317_left.bind (run row27031Orientation.signs 6 0x7420429792a1a97142707140))).map Grid.toRows)
private def box27031_4_gram318_run0 : Option (Grid 12) := box27031_4_gram318_run0Rows.map Grid.ofRows
private theorem box27031_4_gram318_run0_eq : (box27031_4_gram317_left.bind (run row27031Orientation.signs 6 0x7420429792a1a97142707140)) = box27031_4_gram318_run0 := by decide +kernel

private theorem box27031_4_gram318_run : box27031_4_gram317_left.bind (run row27031Orientation.signs 6 0x7420429792a1a97142707140) = box27031_4_gram318_run0 :=
  box27031_4_gram318_run0_eq

def box27031_4_gram318 : Tree 12 := .close 6 0x7420429792a1a97142707140
private theorem box27031_4_gram318_checked : box27031_4_gram318.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram317_left = true :=
  Tree.checkToFrom_close_eq box27031_4_gram318_run (by decide +kernel)

private def box27031_4_gram319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram317_right.bind (run row27031Orientation.signs 3 0x429792744270))).map Grid.toRows)
private def box27031_4_gram319_run0 : Option (Grid 12) := box27031_4_gram319_run0Rows.map Grid.ofRows
private theorem box27031_4_gram319_run0_eq : (box27031_4_gram317_right.bind (run row27031Orientation.signs 3 0x429792744270)) = box27031_4_gram319_run0 := by decide +kernel

private theorem box27031_4_gram319_run : box27031_4_gram317_right.bind (run row27031Orientation.signs 3 0x429792744270) = box27031_4_gram319_run0 :=
  box27031_4_gram319_run0_eq

def box27031_4_gram319 : Tree 12 := .close 3 0x429792744270
private theorem box27031_4_gram319_checked : box27031_4_gram319.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram317_right = true :=
  Tree.checkToFrom_close_eq box27031_4_gram319_run (by decide +kernel)

def box27031_4_gram317 : Tree 12 := .split 13 0xa270a1309174a37071407130213070a242a0a270327073407320 4 7 (-88303735957386) box27031_4_gram318 box27031_4_gram319
private theorem box27031_4_gram317_checked : box27031_4_gram317.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram315_right = true :=
  Tree.checkToFrom_split_eq box27031_4_gram317_run box27031_4_gram317_left_eq box27031_4_gram317_right_eq box27031_4_gram318_checked box27031_4_gram319_checked

def box27031_4_gram315 : Tree 12 := .split 5 0x423032a0a270a430a410 0 7 (182168797330018) box27031_4_gram316 box27031_4_gram317
private theorem box27031_4_gram315_checked : box27031_4_gram315.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram311_right = true :=
  Tree.checkToFrom_split_eq box27031_4_gram315_run box27031_4_gram315_left_eq box27031_4_gram315_right_eq box27031_4_gram316_checked box27031_4_gram317_checked

def box27031_4_gram311 : Tree 12 := .split 1 0x7340 0 10 (-86885365301220) box27031_4_gram312 box27031_4_gram315
private theorem box27031_4_gram311_checked : box27031_4_gram311.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram310_left = true :=
  Tree.checkToFrom_split_eq box27031_4_gram311_run box27031_4_gram311_left_eq box27031_4_gram311_right_eq box27031_4_gram312_checked box27031_4_gram315_checked

private def box27031_4_gram320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram310_right.bind (run row27031Orientation.signs 1 0x4297))).map Grid.toRows)
private def box27031_4_gram320_run0 : Option (Grid 12) := box27031_4_gram320_run0Rows.map Grid.ofRows
private theorem box27031_4_gram320_run0_eq : (box27031_4_gram310_right.bind (run row27031Orientation.signs 1 0x4297)) = box27031_4_gram320_run0 := by decide +kernel

private theorem box27031_4_gram320_run : box27031_4_gram310_right.bind (run row27031Orientation.signs 1 0x4297) = box27031_4_gram320_run0 :=
  box27031_4_gram320_run0_eq

private def box27031_4_gram320_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram320_run0 0 0 0 10 (-86885365301220) false).map Grid.toRows)
private def box27031_4_gram320_left : Option (Grid 12) := box27031_4_gram320_leftRows.map Grid.ofRows
private theorem box27031_4_gram320_left_eq : splitChild? row27031Orientation.signs box27031_4_gram320_run0 0 0 0 10 (-86885365301220) false = box27031_4_gram320_left := by decide +kernel

private def box27031_4_gram320_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram320_run0 0 0 0 10 (-86885365301220) true).map Grid.toRows)
private def box27031_4_gram320_right : Option (Grid 12) := box27031_4_gram320_rightRows.map Grid.ofRows
private theorem box27031_4_gram320_right_eq : splitChild? row27031Orientation.signs box27031_4_gram320_run0 0 0 0 10 (-86885365301220) true = box27031_4_gram320_right := by decide +kernel

private def box27031_4_gram321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram320_left.bind (run row27031Orientation.signs 7 0x427042314230a13032a0a270a410))).map Grid.toRows)
private def box27031_4_gram321_run0 : Option (Grid 12) := box27031_4_gram321_run0Rows.map Grid.ofRows
private theorem box27031_4_gram321_run0_eq : (box27031_4_gram320_left.bind (run row27031Orientation.signs 7 0x427042314230a13032a0a270a410)) = box27031_4_gram321_run0 := by decide +kernel

private theorem box27031_4_gram321_run : box27031_4_gram320_left.bind (run row27031Orientation.signs 7 0x427042314230a13032a0a270a410) = box27031_4_gram321_run0 :=
  box27031_4_gram321_run0_eq

private def box27031_4_gram321_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram321_run0 0 0 0 7 (182168797330018) false).map Grid.toRows)
private def box27031_4_gram321_left : Option (Grid 12) := box27031_4_gram321_leftRows.map Grid.ofRows
private theorem box27031_4_gram321_left_eq : splitChild? row27031Orientation.signs box27031_4_gram321_run0 0 0 0 7 (182168797330018) false = box27031_4_gram321_left := by decide +kernel

private def box27031_4_gram321_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram321_run0 0 0 0 7 (182168797330018) true).map Grid.toRows)
private def box27031_4_gram321_right : Option (Grid 12) := box27031_4_gram321_rightRows.map Grid.ofRows
private theorem box27031_4_gram321_right_eq : splitChild? row27031Orientation.signs box27031_4_gram321_run0 0 0 0 7 (182168797330018) true = box27031_4_gram321_right := by decide +kernel

private def box27031_4_gram322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram321_left.bind (run row27031Orientation.signs 4 0xa471a47071407130))).map Grid.toRows)
private def box27031_4_gram322_run0 : Option (Grid 12) := box27031_4_gram322_run0Rows.map Grid.ofRows
private theorem box27031_4_gram322_run0_eq : (box27031_4_gram321_left.bind (run row27031Orientation.signs 4 0xa471a47071407130)) = box27031_4_gram322_run0 := by decide +kernel

private theorem box27031_4_gram322_run : box27031_4_gram321_left.bind (run row27031Orientation.signs 4 0xa471a47071407130) = box27031_4_gram322_run0 :=
  box27031_4_gram322_run0_eq

def box27031_4_gram322 : Tree 12 := .close 4 0xa471a47071407130
private theorem box27031_4_gram322_checked : box27031_4_gram322.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram321_left = true :=
  Tree.checkToFrom_close_eq box27031_4_gram322_run (by decide +kernel)

private def box27031_4_gram323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram321_right.bind (run row27031Orientation.signs 4 0x4297927442707420))).map Grid.toRows)
private def box27031_4_gram323_run0 : Option (Grid 12) := box27031_4_gram323_run0Rows.map Grid.ofRows
private theorem box27031_4_gram323_run0_eq : (box27031_4_gram321_right.bind (run row27031Orientation.signs 4 0x4297927442707420)) = box27031_4_gram323_run0 := by decide +kernel

private theorem box27031_4_gram323_run : box27031_4_gram321_right.bind (run row27031Orientation.signs 4 0x4297927442707420) = box27031_4_gram323_run0 :=
  box27031_4_gram323_run0_eq

def box27031_4_gram323 : Tree 12 := .close 4 0x4297927442707420
private theorem box27031_4_gram323_checked : box27031_4_gram323.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram321_right = true :=
  Tree.checkToFrom_close_eq box27031_4_gram323_run (by decide +kernel)

def box27031_4_gram321 : Tree 12 := .split 7 0x427042314230a13032a0a270a410 0 7 (182168797330018) box27031_4_gram322 box27031_4_gram323
private theorem box27031_4_gram321_checked : box27031_4_gram321.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram320_left = true :=
  Tree.checkToFrom_split_eq box27031_4_gram321_run box27031_4_gram321_left_eq box27031_4_gram321_right_eq box27031_4_gram322_checked box27031_4_gram323_checked

private def box27031_4_gram324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram320_right.bind (run row27031Orientation.signs 6 0x423032a0a270a430a130a410))).map Grid.toRows)
private def box27031_4_gram324_run0 : Option (Grid 12) := box27031_4_gram324_run0Rows.map Grid.ofRows
private theorem box27031_4_gram324_run0_eq : (box27031_4_gram320_right.bind (run row27031Orientation.signs 6 0x423032a0a270a430a130a410)) = box27031_4_gram324_run0 := by decide +kernel

private theorem box27031_4_gram324_run : box27031_4_gram320_right.bind (run row27031Orientation.signs 6 0x423032a0a270a430a130a410) = box27031_4_gram324_run0 :=
  box27031_4_gram324_run0_eq

private def box27031_4_gram324_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram324_run0 0 0 0 7 (182168797330018) false).map Grid.toRows)
private def box27031_4_gram324_left : Option (Grid 12) := box27031_4_gram324_leftRows.map Grid.ofRows
private theorem box27031_4_gram324_left_eq : splitChild? row27031Orientation.signs box27031_4_gram324_run0 0 0 0 7 (182168797330018) false = box27031_4_gram324_left := by decide +kernel

private def box27031_4_gram324_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram324_run0 0 0 0 7 (182168797330018) true).map Grid.toRows)
private def box27031_4_gram324_right : Option (Grid 12) := box27031_4_gram324_rightRows.map Grid.ofRows
private theorem box27031_4_gram324_right_eq : splitChild? row27031Orientation.signs box27031_4_gram324_run0 0 0 0 7 (182168797330018) true = box27031_4_gram324_right := by decide +kernel

private def box27031_4_gram325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram324_left.bind (run row27031Orientation.signs 7 0x704274a042a0a470a47171407130))).map Grid.toRows)
private def box27031_4_gram325_run0 : Option (Grid 12) := box27031_4_gram325_run0Rows.map Grid.ofRows
private theorem box27031_4_gram325_run0_eq : (box27031_4_gram324_left.bind (run row27031Orientation.signs 7 0x704274a042a0a470a47171407130)) = box27031_4_gram325_run0 := by decide +kernel

private theorem box27031_4_gram325_run : box27031_4_gram324_left.bind (run row27031Orientation.signs 7 0x704274a042a0a470a47171407130) = box27031_4_gram325_run0 :=
  box27031_4_gram325_run0_eq

def box27031_4_gram325 : Tree 12 := .close 7 0x704274a042a0a470a47171407130
private theorem box27031_4_gram325_checked : box27031_4_gram325.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram324_left = true :=
  Tree.checkToFrom_close_eq box27031_4_gram325_run (by decide +kernel)

private def box27031_4_gram326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram324_right.bind (run row27031Orientation.signs 6 0x429792744270742042a0a270))).map Grid.toRows)
private def box27031_4_gram326_run0 : Option (Grid 12) := box27031_4_gram326_run0Rows.map Grid.ofRows
private theorem box27031_4_gram326_run0_eq : (box27031_4_gram324_right.bind (run row27031Orientation.signs 6 0x429792744270742042a0a270)) = box27031_4_gram326_run0 := by decide +kernel

private theorem box27031_4_gram326_run : box27031_4_gram324_right.bind (run row27031Orientation.signs 6 0x429792744270742042a0a270) = box27031_4_gram326_run0 :=
  box27031_4_gram326_run0_eq

def box27031_4_gram326 : Tree 12 := .close 6 0x429792744270742042a0a270
private theorem box27031_4_gram326_checked : box27031_4_gram326.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram324_right = true :=
  Tree.checkToFrom_close_eq box27031_4_gram326_run (by decide +kernel)

def box27031_4_gram324 : Tree 12 := .split 6 0x423032a0a270a430a130a410 0 7 (182168797330018) box27031_4_gram325 box27031_4_gram326
private theorem box27031_4_gram324_checked : box27031_4_gram324.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram320_right = true :=
  Tree.checkToFrom_split_eq box27031_4_gram324_run box27031_4_gram324_left_eq box27031_4_gram324_right_eq box27031_4_gram325_checked box27031_4_gram326_checked

def box27031_4_gram320 : Tree 12 := .split 1 0x4297 0 10 (-86885365301220) box27031_4_gram321 box27031_4_gram324
private theorem box27031_4_gram320_checked : box27031_4_gram320.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram310_right = true :=
  Tree.checkToFrom_split_eq box27031_4_gram320_run box27031_4_gram320_left_eq box27031_4_gram320_right_eq box27031_4_gram321_checked box27031_4_gram324_checked

def box27031_4_gram310 : Tree 12 := .split 1 0x7320 4 7 (-64837470614227) box27031_4_gram311 box27031_4_gram320
private theorem box27031_4_gram310_checked : box27031_4_gram310.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram298_right = true :=
  Tree.checkToFrom_split_eq box27031_4_gram310_run box27031_4_gram310_left_eq box27031_4_gram310_right_eq box27031_4_gram311_checked box27031_4_gram320_checked

def box27031_4_gram298 : Tree 12 := .split 0 0x0 0 7 (158702531986860) box27031_4_gram299 box27031_4_gram310
private theorem box27031_4_gram298_checked : box27031_4_gram298.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram297_left = true :=
  Tree.checkToFrom_split_eq box27031_4_gram298_run box27031_4_gram298_left_eq box27031_4_gram298_right_eq box27031_4_gram299_checked box27031_4_gram310_checked

private theorem box27031_4_gram327_run : box27031_4_gram297_right.bind (run row27031Orientation.signs 0 0x0) = box27031_4_gram297_right :=
  run_from_zero row27031Orientation.signs 0 box27031_4_gram297_right

private def box27031_4_gram327_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram297_right 0 0 0 7 (158702531986860) false).map Grid.toRows)
private def box27031_4_gram327_left : Option (Grid 12) := box27031_4_gram327_leftRows.map Grid.ofRows
private theorem box27031_4_gram327_left_eq : splitChild? row27031Orientation.signs box27031_4_gram297_right 0 0 0 7 (158702531986860) false = box27031_4_gram327_left := by decide +kernel

private def box27031_4_gram327_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram297_right 0 0 0 7 (158702531986860) true).map Grid.toRows)
private def box27031_4_gram327_right : Option (Grid 12) := box27031_4_gram327_rightRows.map Grid.ofRows
private theorem box27031_4_gram327_right_eq : splitChild? row27031Orientation.signs box27031_4_gram297_right 0 0 0 7 (158702531986860) true = box27031_4_gram327_right := by decide +kernel

private def box27031_4_gram328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram327_left.bind (run row27031Orientation.signs 1 0x7340))).map Grid.toRows)
private def box27031_4_gram328_run0 : Option (Grid 12) := box27031_4_gram328_run0Rows.map Grid.ofRows
private theorem box27031_4_gram328_run0_eq : (box27031_4_gram327_left.bind (run row27031Orientation.signs 1 0x7340)) = box27031_4_gram328_run0 := by decide +kernel

private theorem box27031_4_gram328_run : box27031_4_gram327_left.bind (run row27031Orientation.signs 1 0x7340) = box27031_4_gram328_run0 :=
  box27031_4_gram328_run0_eq

private def box27031_4_gram328_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram328_run0 0 0 4 7 (-64837470614227) false).map Grid.toRows)
private def box27031_4_gram328_left : Option (Grid 12) := box27031_4_gram328_leftRows.map Grid.ofRows
private theorem box27031_4_gram328_left_eq : splitChild? row27031Orientation.signs box27031_4_gram328_run0 0 0 4 7 (-64837470614227) false = box27031_4_gram328_left := by decide +kernel

private def box27031_4_gram328_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram328_run0 0 0 4 7 (-64837470614227) true).map Grid.toRows)
private def box27031_4_gram328_right : Option (Grid 12) := box27031_4_gram328_rightRows.map Grid.ofRows
private theorem box27031_4_gram328_right_eq : splitChild? row27031Orientation.signs box27031_4_gram328_run0 0 0 4 7 (-64837470614227) true = box27031_4_gram328_right := by decide +kernel

private theorem box27031_4_gram329_run : box27031_4_gram328_left.bind (run row27031Orientation.signs 0 0x0) = box27031_4_gram328_left :=
  run_from_zero row27031Orientation.signs 0 box27031_4_gram328_left

private def box27031_4_gram329_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram328_left 0 0 0 10 (-39385486352437) false).map Grid.toRows)
private def box27031_4_gram329_left : Option (Grid 12) := box27031_4_gram329_leftRows.map Grid.ofRows
private theorem box27031_4_gram329_left_eq : splitChild? row27031Orientation.signs box27031_4_gram328_left 0 0 0 10 (-39385486352437) false = box27031_4_gram329_left := by decide +kernel

private def box27031_4_gram329_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram328_left 0 0 0 10 (-39385486352437) true).map Grid.toRows)
private def box27031_4_gram329_right : Option (Grid 12) := box27031_4_gram329_rightRows.map Grid.ofRows
private theorem box27031_4_gram329_right_eq : splitChild? row27031Orientation.signs box27031_4_gram328_left 0 0 0 10 (-39385486352437) true = box27031_4_gram329_right := by decide +kernel

private def box27031_4_gram330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram329_left.bind (run row27031Orientation.signs 3 0xa430a130a410))).map Grid.toRows)
private def box27031_4_gram330_run0 : Option (Grid 12) := box27031_4_gram330_run0Rows.map Grid.ofRows
private theorem box27031_4_gram330_run0_eq : (box27031_4_gram329_left.bind (run row27031Orientation.signs 3 0xa430a130a410)) = box27031_4_gram330_run0 := by decide +kernel

private theorem box27031_4_gram330_run : box27031_4_gram329_left.bind (run row27031Orientation.signs 3 0xa430a130a410) = box27031_4_gram330_run0 :=
  box27031_4_gram330_run0_eq

private def box27031_4_gram330_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram330_run0 0 0 0 7 (135236266643701) false).map Grid.toRows)
private def box27031_4_gram330_left : Option (Grid 12) := box27031_4_gram330_leftRows.map Grid.ofRows
private theorem box27031_4_gram330_left_eq : splitChild? row27031Orientation.signs box27031_4_gram330_run0 0 0 0 7 (135236266643701) false = box27031_4_gram330_left := by decide +kernel

private def box27031_4_gram330_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram330_run0 0 0 0 7 (135236266643701) true).map Grid.toRows)
private def box27031_4_gram330_right : Option (Grid 12) := box27031_4_gram330_rightRows.map Grid.ofRows
private theorem box27031_4_gram330_right_eq : splitChild? row27031Orientation.signs box27031_4_gram330_run0 0 0 0 7 (135236266643701) true = box27031_4_gram330_right := by decide +kernel

private def box27031_4_gram331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram330_left.bind (run row27031Orientation.signs 5 0x4297927442a0a470a270))).map Grid.toRows)
private def box27031_4_gram331_run0 : Option (Grid 12) := box27031_4_gram331_run0Rows.map Grid.ofRows
private theorem box27031_4_gram331_run0_eq : (box27031_4_gram330_left.bind (run row27031Orientation.signs 5 0x4297927442a0a470a270)) = box27031_4_gram331_run0 := by decide +kernel

private theorem box27031_4_gram331_run : box27031_4_gram330_left.bind (run row27031Orientation.signs 5 0x4297927442a0a470a270) = box27031_4_gram331_run0 :=
  box27031_4_gram331_run0_eq

def box27031_4_gram331 : Tree 12 := .close 5 0x4297927442a0a470a270
private theorem box27031_4_gram331_checked : box27031_4_gram331.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram330_left = true :=
  Tree.checkToFrom_close_eq box27031_4_gram331_run (by decide +kernel)

private def box27031_4_gram332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram330_right.bind (run row27031Orientation.signs 9 0x4297927442a0a470a471a270714071307320))).map Grid.toRows)
private def box27031_4_gram332_run0 : Option (Grid 12) := box27031_4_gram332_run0Rows.map Grid.ofRows
private theorem box27031_4_gram332_run0_eq : (box27031_4_gram330_right.bind (run row27031Orientation.signs 9 0x4297927442a0a470a471a270714071307320)) = box27031_4_gram332_run0 := by decide +kernel

private theorem box27031_4_gram332_run : box27031_4_gram330_right.bind (run row27031Orientation.signs 9 0x4297927442a0a470a471a270714071307320) = box27031_4_gram332_run0 :=
  box27031_4_gram332_run0_eq

def box27031_4_gram332 : Tree 12 := .close 9 0x4297927442a0a470a471a270714071307320
private theorem box27031_4_gram332_checked : box27031_4_gram332.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram330_right = true :=
  Tree.checkToFrom_close_eq box27031_4_gram332_run (by decide +kernel)

def box27031_4_gram330 : Tree 12 := .split 3 0xa430a130a410 0 7 (135236266643701) box27031_4_gram331 box27031_4_gram332
private theorem box27031_4_gram330_checked : box27031_4_gram330.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram329_left = true :=
  Tree.checkToFrom_split_eq box27031_4_gram330_run box27031_4_gram330_left_eq box27031_4_gram330_right_eq box27031_4_gram331_checked box27031_4_gram332_checked

private def box27031_4_gram333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram329_right.bind (run row27031Orientation.signs 1 0xa430))).map Grid.toRows)
private def box27031_4_gram333_run0 : Option (Grid 12) := box27031_4_gram333_run0Rows.map Grid.ofRows
private theorem box27031_4_gram333_run0_eq : (box27031_4_gram329_right.bind (run row27031Orientation.signs 1 0xa430)) = box27031_4_gram333_run0 := by decide +kernel

private theorem box27031_4_gram333_run : box27031_4_gram329_right.bind (run row27031Orientation.signs 1 0xa430) = box27031_4_gram333_run0 :=
  box27031_4_gram333_run0_eq

private def box27031_4_gram333_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram333_run0 0 0 0 7 (135236266643701) false).map Grid.toRows)
private def box27031_4_gram333_left : Option (Grid 12) := box27031_4_gram333_leftRows.map Grid.ofRows
private theorem box27031_4_gram333_left_eq : splitChild? row27031Orientation.signs box27031_4_gram333_run0 0 0 0 7 (135236266643701) false = box27031_4_gram333_left := by decide +kernel

private def box27031_4_gram333_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram333_run0 0 0 0 7 (135236266643701) true).map Grid.toRows)
private def box27031_4_gram333_right : Option (Grid 12) := box27031_4_gram333_rightRows.map Grid.ofRows
private theorem box27031_4_gram333_right_eq : splitChild? row27031Orientation.signs box27031_4_gram333_run0 0 0 0 7 (135236266643701) true = box27031_4_gram333_right := by decide +kernel

private def box27031_4_gram334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram333_left.bind (run row27031Orientation.signs 6 0x74204297927442a0a470a270))).map Grid.toRows)
private def box27031_4_gram334_run0 : Option (Grid 12) := box27031_4_gram334_run0Rows.map Grid.ofRows
private theorem box27031_4_gram334_run0_eq : (box27031_4_gram333_left.bind (run row27031Orientation.signs 6 0x74204297927442a0a470a270)) = box27031_4_gram334_run0 := by decide +kernel

private theorem box27031_4_gram334_run : box27031_4_gram333_left.bind (run row27031Orientation.signs 6 0x74204297927442a0a470a270) = box27031_4_gram334_run0 :=
  box27031_4_gram334_run0_eq

def box27031_4_gram334 : Tree 12 := .close 6 0x74204297927442a0a470a270
private theorem box27031_4_gram334_checked : box27031_4_gram334.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram333_left = true :=
  Tree.checkToFrom_close_eq box27031_4_gram334_run (by decide +kernel)

private def box27031_4_gram335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram333_right.bind (run row27031Orientation.signs 5 0x4297927442a0a470a270))).map Grid.toRows)
private def box27031_4_gram335_run0 : Option (Grid 12) := box27031_4_gram335_run0Rows.map Grid.ofRows
private theorem box27031_4_gram335_run0_eq : (box27031_4_gram333_right.bind (run row27031Orientation.signs 5 0x4297927442a0a470a270)) = box27031_4_gram335_run0 := by decide +kernel

private theorem box27031_4_gram335_run : box27031_4_gram333_right.bind (run row27031Orientation.signs 5 0x4297927442a0a470a270) = box27031_4_gram335_run0 :=
  box27031_4_gram335_run0_eq

def box27031_4_gram335 : Tree 12 := .close 5 0x4297927442a0a470a270
private theorem box27031_4_gram335_checked : box27031_4_gram335.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram333_right = true :=
  Tree.checkToFrom_close_eq box27031_4_gram335_run (by decide +kernel)

def box27031_4_gram333 : Tree 12 := .split 1 0xa430 0 7 (135236266643701) box27031_4_gram334 box27031_4_gram335
private theorem box27031_4_gram333_checked : box27031_4_gram333.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram329_right = true :=
  Tree.checkToFrom_split_eq box27031_4_gram333_run box27031_4_gram333_left_eq box27031_4_gram333_right_eq box27031_4_gram334_checked box27031_4_gram335_checked

def box27031_4_gram329 : Tree 12 := .split 0 0x0 0 10 (-39385486352437) box27031_4_gram330 box27031_4_gram333
private theorem box27031_4_gram329_checked : box27031_4_gram329.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram328_left = true :=
  Tree.checkToFrom_split_eq box27031_4_gram329_run box27031_4_gram329_left_eq box27031_4_gram329_right_eq box27031_4_gram330_checked box27031_4_gram333_checked

private def box27031_4_gram336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram328_right.bind (run row27031Orientation.signs 2 0x42977140))).map Grid.toRows)
private def box27031_4_gram336_run0 : Option (Grid 12) := box27031_4_gram336_run0Rows.map Grid.ofRows
private theorem box27031_4_gram336_run0_eq : (box27031_4_gram328_right.bind (run row27031Orientation.signs 2 0x42977140)) = box27031_4_gram336_run0 := by decide +kernel

private theorem box27031_4_gram336_run : box27031_4_gram328_right.bind (run row27031Orientation.signs 2 0x42977140) = box27031_4_gram336_run0 :=
  box27031_4_gram336_run0_eq

private def box27031_4_gram336_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram336_run0 0 0 0 10 (-39385486352437) false).map Grid.toRows)
private def box27031_4_gram336_left : Option (Grid 12) := box27031_4_gram336_leftRows.map Grid.ofRows
private theorem box27031_4_gram336_left_eq : splitChild? row27031Orientation.signs box27031_4_gram336_run0 0 0 0 10 (-39385486352437) false = box27031_4_gram336_left := by decide +kernel

private def box27031_4_gram336_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram336_run0 0 0 0 10 (-39385486352437) true).map Grid.toRows)
private def box27031_4_gram336_right : Option (Grid 12) := box27031_4_gram336_rightRows.map Grid.ofRows
private theorem box27031_4_gram336_right_eq : splitChild? row27031Orientation.signs box27031_4_gram336_run0 0 0 0 10 (-39385486352437) true = box27031_4_gram336_right := by decide +kernel

private def box27031_4_gram337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram336_left.bind (run row27031Orientation.signs 25 0xa72121a0a240a1407140a42074204297927474a042a0a470a471714071307341713073417120213032a0a270a130a410a310))).map Grid.toRows)
private def box27031_4_gram337_run0 : Option (Grid 12) := box27031_4_gram337_run0Rows.map Grid.ofRows
private theorem box27031_4_gram337_run0_eq : (box27031_4_gram336_left.bind (run row27031Orientation.signs 25 0xa72121a0a240a1407140a42074204297927474a042a0a470a471714071307341713073417120213032a0a270a130a410a310)) = box27031_4_gram337_run0 := by decide +kernel

private theorem box27031_4_gram337_run : box27031_4_gram336_left.bind (run row27031Orientation.signs 25 0xa72121a0a240a1407140a42074204297927474a042a0a470a471714071307341713073417120213032a0a270a130a410a310) = box27031_4_gram337_run0 :=
  box27031_4_gram337_run0_eq

def box27031_4_gram337 : Tree 12 := .close 25 0xa72121a0a240a1407140a42074204297927474a042a0a470a471714071307341713073417120213032a0a270a130a410a310
private theorem box27031_4_gram337_checked : box27031_4_gram337.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram336_left = true :=
  Tree.checkToFrom_close_eq box27031_4_gram337_run (by decide +kernel)

private def box27031_4_gram338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram336_right.bind (run row27031Orientation.signs 5 0x80a3a430a130a410a310))).map Grid.toRows)
private def box27031_4_gram338_run0 : Option (Grid 12) := box27031_4_gram338_run0Rows.map Grid.ofRows
private theorem box27031_4_gram338_run0_eq : (box27031_4_gram336_right.bind (run row27031Orientation.signs 5 0x80a3a430a130a410a310)) = box27031_4_gram338_run0 := by decide +kernel

private theorem box27031_4_gram338_run : box27031_4_gram336_right.bind (run row27031Orientation.signs 5 0x80a3a430a130a410a310) = box27031_4_gram338_run0 :=
  box27031_4_gram338_run0_eq

private def box27031_4_gram338_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram338_run0 0 0 0 7 (135236266643701) false).map Grid.toRows)
private def box27031_4_gram338_left : Option (Grid 12) := box27031_4_gram338_leftRows.map Grid.ofRows
private theorem box27031_4_gram338_left_eq : splitChild? row27031Orientation.signs box27031_4_gram338_run0 0 0 0 7 (135236266643701) false = box27031_4_gram338_left := by decide +kernel

private def box27031_4_gram338_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram338_run0 0 0 0 7 (135236266643701) true).map Grid.toRows)
private def box27031_4_gram338_right : Option (Grid 12) := box27031_4_gram338_rightRows.map Grid.ofRows
private theorem box27031_4_gram338_right_eq : splitChild? row27031Orientation.signs box27031_4_gram338_run0 0 0 0 7 (135236266643701) true = box27031_4_gram338_right := by decide +kernel

private def box27031_4_gram339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram338_left.bind (run row27031Orientation.signs 7 0x40a88043847187a0a47071407130))).map Grid.toRows)
private def box27031_4_gram339_run0 : Option (Grid 12) := box27031_4_gram339_run0Rows.map Grid.ofRows
private theorem box27031_4_gram339_run0_eq : (box27031_4_gram338_left.bind (run row27031Orientation.signs 7 0x40a88043847187a0a47071407130)) = box27031_4_gram339_run0 := by decide +kernel

private theorem box27031_4_gram339_run : box27031_4_gram338_left.bind (run row27031Orientation.signs 7 0x40a88043847187a0a47071407130) = box27031_4_gram339_run0 :=
  box27031_4_gram339_run0_eq

def box27031_4_gram339 : Tree 12 := .close 7 0x40a88043847187a0a47071407130
private theorem box27031_4_gram339_checked : box27031_4_gram339.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram338_left = true :=
  Tree.checkToFrom_close_eq box27031_4_gram339_run (by decide +kernel)

private def box27031_4_gram340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram338_right.bind (run row27031Orientation.signs 32 0x70838042704287a182a180a1a271804184a082a042a021a0a4807340a1408730a42074204297a48380438471a470a370734071407420a471734142a0a270714071307320))).map Grid.toRows)
private def box27031_4_gram340_run0 : Option (Grid 12) := box27031_4_gram340_run0Rows.map Grid.ofRows
private theorem box27031_4_gram340_run0_eq : (box27031_4_gram338_right.bind (run row27031Orientation.signs 32 0x70838042704287a182a180a1a271804184a082a042a021a0a4807340a1408730a42074204297a48380438471a470a370734071407420a471734142a0a270714071307320)) = box27031_4_gram340_run0 := by decide +kernel

private def box27031_4_gram340_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram340_run0.bind (run row27031Orientation.signs 2 0x70838042))).map Grid.toRows)
private def box27031_4_gram340_run32 : Option (Grid 12) := box27031_4_gram340_run32Rows.map Grid.ofRows
private theorem box27031_4_gram340_run32_eq : (box27031_4_gram340_run0.bind (run row27031Orientation.signs 2 0x70838042)) = box27031_4_gram340_run32 := by decide +kernel

private theorem box27031_4_gram340_run : box27031_4_gram338_right.bind (run row27031Orientation.signs 34 0x70838042704287a182a180a1a271804184a082a042a021a0a4807340a1408730a42074204297a48380438471a470a370734071407420a471734142a0a270714071307320) = box27031_4_gram340_run32 :=
  run_from_eq row27031Orientation.signs 32 2 0x70838042704287a182a180a1a271804184a082a042a021a0a4807340a1408730a42074204297a48380438471a470a370734071407420a471734142a0a270714071307320 box27031_4_gram340_run0_eq (box27031_4_gram340_run32_eq)

def box27031_4_gram340 : Tree 12 := .close 34 0x70838042704287a182a180a1a271804184a082a042a021a0a4807340a1408730a42074204297a48380438471a470a370734071407420a471734142a0a270714071307320
private theorem box27031_4_gram340_checked : box27031_4_gram340.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram338_right = true :=
  Tree.checkToFrom_close_eq box27031_4_gram340_run (by decide +kernel)

def box27031_4_gram338 : Tree 12 := .split 5 0x80a3a430a130a410a310 0 7 (135236266643701) box27031_4_gram339 box27031_4_gram340
private theorem box27031_4_gram338_checked : box27031_4_gram338.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram336_right = true :=
  Tree.checkToFrom_split_eq box27031_4_gram338_run box27031_4_gram338_left_eq box27031_4_gram338_right_eq box27031_4_gram339_checked box27031_4_gram340_checked

def box27031_4_gram336 : Tree 12 := .split 2 0x42977140 0 10 (-39385486352437) box27031_4_gram337 box27031_4_gram338
private theorem box27031_4_gram336_checked : box27031_4_gram336.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram328_right = true :=
  Tree.checkToFrom_split_eq box27031_4_gram336_run box27031_4_gram336_left_eq box27031_4_gram336_right_eq box27031_4_gram337_checked box27031_4_gram338_checked

def box27031_4_gram328 : Tree 12 := .split 1 0x7340 4 7 (-64837470614227) box27031_4_gram329 box27031_4_gram336
private theorem box27031_4_gram328_checked : box27031_4_gram328.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram327_left = true :=
  Tree.checkToFrom_split_eq box27031_4_gram328_run box27031_4_gram328_left_eq box27031_4_gram328_right_eq box27031_4_gram329_checked box27031_4_gram336_checked

private def box27031_4_gram341_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram327_right.bind (run row27031Orientation.signs 1 0x7320))).map Grid.toRows)
private def box27031_4_gram341_run0 : Option (Grid 12) := box27031_4_gram341_run0Rows.map Grid.ofRows
private theorem box27031_4_gram341_run0_eq : (box27031_4_gram327_right.bind (run row27031Orientation.signs 1 0x7320)) = box27031_4_gram341_run0 := by decide +kernel

private theorem box27031_4_gram341_run : box27031_4_gram327_right.bind (run row27031Orientation.signs 1 0x7320) = box27031_4_gram341_run0 :=
  box27031_4_gram341_run0_eq

private def box27031_4_gram341_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram341_run0 0 0 4 7 (-64837470614227) false).map Grid.toRows)
private def box27031_4_gram341_left : Option (Grid 12) := box27031_4_gram341_leftRows.map Grid.ofRows
private theorem box27031_4_gram341_left_eq : splitChild? row27031Orientation.signs box27031_4_gram341_run0 0 0 4 7 (-64837470614227) false = box27031_4_gram341_left := by decide +kernel

private def box27031_4_gram341_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram341_run0 0 0 4 7 (-64837470614227) true).map Grid.toRows)
private def box27031_4_gram341_right : Option (Grid 12) := box27031_4_gram341_rightRows.map Grid.ofRows
private theorem box27031_4_gram341_right_eq : splitChild? row27031Orientation.signs box27031_4_gram341_run0 0 0 4 7 (-64837470614227) true = box27031_4_gram341_right := by decide +kernel

private def box27031_4_gram342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram341_left.bind (run row27031Orientation.signs 1 0x4297))).map Grid.toRows)
private def box27031_4_gram342_run0 : Option (Grid 12) := box27031_4_gram342_run0Rows.map Grid.ofRows
private theorem box27031_4_gram342_run0_eq : (box27031_4_gram341_left.bind (run row27031Orientation.signs 1 0x4297)) = box27031_4_gram342_run0 := by decide +kernel

private theorem box27031_4_gram342_run : box27031_4_gram341_left.bind (run row27031Orientation.signs 1 0x4297) = box27031_4_gram342_run0 :=
  box27031_4_gram342_run0_eq

private def box27031_4_gram342_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram342_run0 0 0 0 7 (182168797330018) false).map Grid.toRows)
private def box27031_4_gram342_left : Option (Grid 12) := box27031_4_gram342_leftRows.map Grid.ofRows
private theorem box27031_4_gram342_left_eq : splitChild? row27031Orientation.signs box27031_4_gram342_run0 0 0 0 7 (182168797330018) false = box27031_4_gram342_left := by decide +kernel

private def box27031_4_gram342_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram342_run0 0 0 0 7 (182168797330018) true).map Grid.toRows)
private def box27031_4_gram342_right : Option (Grid 12) := box27031_4_gram342_rightRows.map Grid.ofRows
private theorem box27031_4_gram342_right_eq : splitChild? row27031Orientation.signs box27031_4_gram342_run0 0 0 0 7 (182168797330018) true = box27031_4_gram342_right := by decide +kernel

private def box27031_4_gram343_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram342_left.bind (run row27031Orientation.signs 14 0x72407420429792744297927442979274427042a0a270423032707340))).map Grid.toRows)
private def box27031_4_gram343_run0 : Option (Grid 12) := box27031_4_gram343_run0Rows.map Grid.ofRows
private theorem box27031_4_gram343_run0_eq : (box27031_4_gram342_left.bind (run row27031Orientation.signs 14 0x72407420429792744297927442979274427042a0a270423032707340)) = box27031_4_gram343_run0 := by decide +kernel

private theorem box27031_4_gram343_run : box27031_4_gram342_left.bind (run row27031Orientation.signs 14 0x72407420429792744297927442979274427042a0a270423032707340) = box27031_4_gram343_run0 :=
  box27031_4_gram343_run0_eq

def box27031_4_gram343 : Tree 12 := .close 14 0x72407420429792744297927442979274427042a0a270423032707340
private theorem box27031_4_gram343_checked : box27031_4_gram343.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram342_left = true :=
  Tree.checkToFrom_close_eq box27031_4_gram343_run (by decide +kernel)

private def box27031_4_gram344_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram342_right.bind (run row27031Orientation.signs 21 0x4297923142a0a470a2703270a43021309374917470a2a372a072a27032707340713070a2a27073407320))).map Grid.toRows)
private def box27031_4_gram344_run0 : Option (Grid 12) := box27031_4_gram344_run0Rows.map Grid.ofRows
private theorem box27031_4_gram344_run0_eq : (box27031_4_gram342_right.bind (run row27031Orientation.signs 21 0x4297923142a0a470a2703270a43021309374917470a2a372a072a27032707340713070a2a27073407320)) = box27031_4_gram344_run0 := by decide +kernel

private theorem box27031_4_gram344_run : box27031_4_gram342_right.bind (run row27031Orientation.signs 21 0x4297923142a0a470a2703270a43021309374917470a2a372a072a27032707340713070a2a27073407320) = box27031_4_gram344_run0 :=
  box27031_4_gram344_run0_eq

def box27031_4_gram344 : Tree 12 := .close 21 0x4297923142a0a470a2703270a43021309374917470a2a372a072a27032707340713070a2a27073407320
private theorem box27031_4_gram344_checked : box27031_4_gram344.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram342_right = true :=
  Tree.checkToFrom_close_eq box27031_4_gram344_run (by decide +kernel)

def box27031_4_gram342 : Tree 12 := .split 1 0x4297 0 7 (182168797330018) box27031_4_gram343 box27031_4_gram344
private theorem box27031_4_gram342_checked : box27031_4_gram342.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram341_left = true :=
  Tree.checkToFrom_split_eq box27031_4_gram342_run box27031_4_gram342_left_eq box27031_4_gram342_right_eq box27031_4_gram343_checked box27031_4_gram344_checked

private def box27031_4_gram345_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram341_right.bind (run row27031Orientation.signs 1 0x4297))).map Grid.toRows)
private def box27031_4_gram345_run0 : Option (Grid 12) := box27031_4_gram345_run0Rows.map Grid.ofRows
private theorem box27031_4_gram345_run0_eq : (box27031_4_gram341_right.bind (run row27031Orientation.signs 1 0x4297)) = box27031_4_gram345_run0 := by decide +kernel

private theorem box27031_4_gram345_run : box27031_4_gram341_right.bind (run row27031Orientation.signs 1 0x4297) = box27031_4_gram345_run0 :=
  box27031_4_gram345_run0_eq

private def box27031_4_gram345_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram345_run0 0 0 0 7 (182168797330018) false).map Grid.toRows)
private def box27031_4_gram345_left : Option (Grid 12) := box27031_4_gram345_leftRows.map Grid.ofRows
private theorem box27031_4_gram345_left_eq : splitChild? row27031Orientation.signs box27031_4_gram345_run0 0 0 0 7 (182168797330018) false = box27031_4_gram345_left := by decide +kernel

private def box27031_4_gram345_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram345_run0 0 0 0 7 (182168797330018) true).map Grid.toRows)
private def box27031_4_gram345_right : Option (Grid 12) := box27031_4_gram345_rightRows.map Grid.ofRows
private theorem box27031_4_gram345_right_eq : splitChild? row27031Orientation.signs box27031_4_gram345_run0 0 0 0 7 (182168797330018) true = box27031_4_gram345_right := by decide +kernel

private def box27031_4_gram346_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram345_left.bind (run row27031Orientation.signs 23 0xa074a0727042a4807420804384a0a470a2704270a4304230a4108073a37032707340a07284717341a27071407130))).map Grid.toRows)
private def box27031_4_gram346_run0 : Option (Grid 12) := box27031_4_gram346_run0Rows.map Grid.ofRows
private theorem box27031_4_gram346_run0_eq : (box27031_4_gram345_left.bind (run row27031Orientation.signs 23 0xa074a0727042a4807420804384a0a470a2704270a4304230a4108073a37032707340a07284717341a27071407130)) = box27031_4_gram346_run0 := by decide +kernel

private theorem box27031_4_gram346_run : box27031_4_gram345_left.bind (run row27031Orientation.signs 23 0xa074a0727042a4807420804384a0a470a2704270a4304230a4108073a37032707340a07284717341a27071407130) = box27031_4_gram346_run0 :=
  box27031_4_gram346_run0_eq

def box27031_4_gram346 : Tree 12 := .close 23 0xa074a0727042a4807420804384a0a470a2704270a4304230a4108073a37032707340a07284717341a27071407130
private theorem box27031_4_gram346_checked : box27031_4_gram346.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram345_left = true :=
  Tree.checkToFrom_close_eq box27031_4_gram346_run (by decide +kernel)

private def box27031_4_gram347_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram345_right.bind (run row27031Orientation.signs 8 0x74204270423070a2a270327073407320))).map Grid.toRows)
private def box27031_4_gram347_run0 : Option (Grid 12) := box27031_4_gram347_run0Rows.map Grid.ofRows
private theorem box27031_4_gram347_run0_eq : (box27031_4_gram345_right.bind (run row27031Orientation.signs 8 0x74204270423070a2a270327073407320)) = box27031_4_gram347_run0 := by decide +kernel

private theorem box27031_4_gram347_run : box27031_4_gram345_right.bind (run row27031Orientation.signs 8 0x74204270423070a2a270327073407320) = box27031_4_gram347_run0 :=
  box27031_4_gram347_run0_eq

def box27031_4_gram347 : Tree 12 := .close 8 0x74204270423070a2a270327073407320
private theorem box27031_4_gram347_checked : box27031_4_gram347.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram345_right = true :=
  Tree.checkToFrom_close_eq box27031_4_gram347_run (by decide +kernel)

def box27031_4_gram345 : Tree 12 := .split 1 0x4297 0 7 (182168797330018) box27031_4_gram346 box27031_4_gram347
private theorem box27031_4_gram345_checked : box27031_4_gram345.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram341_right = true :=
  Tree.checkToFrom_split_eq box27031_4_gram345_run box27031_4_gram345_left_eq box27031_4_gram345_right_eq box27031_4_gram346_checked box27031_4_gram347_checked

def box27031_4_gram341 : Tree 12 := .split 1 0x7320 4 7 (-64837470614227) box27031_4_gram342 box27031_4_gram345
private theorem box27031_4_gram341_checked : box27031_4_gram341.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram327_right = true :=
  Tree.checkToFrom_split_eq box27031_4_gram341_run box27031_4_gram341_left_eq box27031_4_gram341_right_eq box27031_4_gram342_checked box27031_4_gram345_checked

def box27031_4_gram327 : Tree 12 := .split 0 0x0 0 7 (158702531986860) box27031_4_gram328 box27031_4_gram341
private theorem box27031_4_gram327_checked : box27031_4_gram327.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram297_right = true :=
  Tree.checkToFrom_split_eq box27031_4_gram327_run box27031_4_gram327_left_eq box27031_4_gram327_right_eq box27031_4_gram328_checked box27031_4_gram341_checked

def box27031_4_gram297 : Tree 12 := .split 0 0x0 0 10 (-63135425826828) box27031_4_gram298 box27031_4_gram327
theorem box27031_4_gram297_checked : box27031_4_gram297.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram221_right = true :=
  Tree.checkToFrom_split_eq box27031_4_gram297_run box27031_4_gram297_left_eq box27031_4_gram297_right_eq box27031_4_gram298_checked box27031_4_gram327_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
