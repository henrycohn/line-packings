module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box01.Bounds

/-! # Gram checks for row 27031 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27031_1_gram295_run : box27031_1_gram223_right.bind (run row27031Orientation.signs 0 0x0) = box27031_1_gram223_right :=
  run_from_zero row27031Orientation.signs 0 box27031_1_gram223_right

private def box27031_1_gram295_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram223_right 0 0 0 10 (-61158944150462) false).map Grid.toRows)
private def box27031_1_gram295_left : Option (Grid 12) := box27031_1_gram295_leftRows.map Grid.ofRows
private theorem box27031_1_gram295_left_eq : splitChild? row27031Orientation.signs box27031_1_gram223_right 0 0 0 10 (-61158944150462) false = box27031_1_gram295_left := by decide +kernel

private def box27031_1_gram295_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram223_right 0 0 0 10 (-61158944150462) true).map Grid.toRows)
private def box27031_1_gram295_right : Option (Grid 12) := box27031_1_gram295_rightRows.map Grid.ofRows
private theorem box27031_1_gram295_right_eq : splitChild? row27031Orientation.signs box27031_1_gram223_right 0 0 0 10 (-61158944150462) true = box27031_1_gram295_right := by decide +kernel

private def box27031_1_gram296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram295_left.bind (run row27031Orientation.signs 2 0xa130a410))).map Grid.toRows)
private def box27031_1_gram296_run0 : Option (Grid 12) := box27031_1_gram296_run0Rows.map Grid.ofRows
private theorem box27031_1_gram296_run0_eq : (box27031_1_gram295_left.bind (run row27031Orientation.signs 2 0xa130a410)) = box27031_1_gram296_run0 := by decide +kernel

private theorem box27031_1_gram296_run : box27031_1_gram295_left.bind (run row27031Orientation.signs 2 0xa130a410) = box27031_1_gram296_run0 :=
  box27031_1_gram296_run0_eq

private def box27031_1_gram296_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram296_run0 0 0 0 7 (157065249771694) false).map Grid.toRows)
private def box27031_1_gram296_left : Option (Grid 12) := box27031_1_gram296_leftRows.map Grid.ofRows
private theorem box27031_1_gram296_left_eq : splitChild? row27031Orientation.signs box27031_1_gram296_run0 0 0 0 7 (157065249771694) false = box27031_1_gram296_left := by decide +kernel

private def box27031_1_gram296_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram296_run0 0 0 0 7 (157065249771694) true).map Grid.toRows)
private def box27031_1_gram296_right : Option (Grid 12) := box27031_1_gram296_rightRows.map Grid.ofRows
private theorem box27031_1_gram296_right_eq : splitChild? row27031Orientation.signs box27031_1_gram296_run0 0 0 0 7 (157065249771694) true = box27031_1_gram296_right := by decide +kernel

private def box27031_1_gram297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram296_left.bind (run row27031Orientation.signs 2 0x73407120))).map Grid.toRows)
private def box27031_1_gram297_run0 : Option (Grid 12) := box27031_1_gram297_run0Rows.map Grid.ofRows
private theorem box27031_1_gram297_run0_eq : (box27031_1_gram296_left.bind (run row27031Orientation.signs 2 0x73407120)) = box27031_1_gram297_run0 := by decide +kernel

private theorem box27031_1_gram297_run : box27031_1_gram296_left.bind (run row27031Orientation.signs 2 0x73407120) = box27031_1_gram297_run0 :=
  box27031_1_gram297_run0_eq

private def box27031_1_gram297_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram297_run0 0 0 4 7 (-62142239410325) false).map Grid.toRows)
private def box27031_1_gram297_left : Option (Grid 12) := box27031_1_gram297_leftRows.map Grid.ofRows
private theorem box27031_1_gram297_left_eq : splitChild? row27031Orientation.signs box27031_1_gram297_run0 0 0 4 7 (-62142239410325) false = box27031_1_gram297_left := by decide +kernel

private def box27031_1_gram297_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram297_run0 0 0 4 7 (-62142239410325) true).map Grid.toRows)
private def box27031_1_gram297_right : Option (Grid 12) := box27031_1_gram297_rightRows.map Grid.ofRows
private theorem box27031_1_gram297_right_eq : splitChild? row27031Orientation.signs box27031_1_gram297_run0 0 0 4 7 (-62142239410325) true = box27031_1_gram297_right := by decide +kernel

private theorem box27031_1_gram298_run : box27031_1_gram297_left.bind (run row27031Orientation.signs 0 0x0) = box27031_1_gram297_left :=
  run_from_zero row27031Orientation.signs 0 box27031_1_gram297_left

private def box27031_1_gram298_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram297_left 0 0 0 10 (-85053579284115) false).map Grid.toRows)
private def box27031_1_gram298_left : Option (Grid 12) := box27031_1_gram298_leftRows.map Grid.ofRows
private theorem box27031_1_gram298_left_eq : splitChild? row27031Orientation.signs box27031_1_gram297_left 0 0 0 10 (-85053579284115) false = box27031_1_gram298_left := by decide +kernel

private def box27031_1_gram298_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram297_left 0 0 0 10 (-85053579284115) true).map Grid.toRows)
private def box27031_1_gram298_right : Option (Grid 12) := box27031_1_gram298_rightRows.map Grid.ofRows
private theorem box27031_1_gram298_right_eq : splitChild? row27031Orientation.signs box27031_1_gram297_left 0 0 0 10 (-85053579284115) true = box27031_1_gram298_right := by decide +kernel

private def box27031_1_gram299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram298_left.bind (run row27031Orientation.signs 6 0x42314230213032a0a270a410))).map Grid.toRows)
private def box27031_1_gram299_run0 : Option (Grid 12) := box27031_1_gram299_run0Rows.map Grid.ofRows
private theorem box27031_1_gram299_run0_eq : (box27031_1_gram298_left.bind (run row27031Orientation.signs 6 0x42314230213032a0a270a410)) = box27031_1_gram299_run0 := by decide +kernel

private theorem box27031_1_gram299_run : box27031_1_gram298_left.bind (run row27031Orientation.signs 6 0x42314230213032a0a270a410) = box27031_1_gram299_run0 :=
  box27031_1_gram299_run0_eq

private def box27031_1_gram299_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram299_run0 0 0 0 7 (133334497181351) false).map Grid.toRows)
private def box27031_1_gram299_left : Option (Grid 12) := box27031_1_gram299_leftRows.map Grid.ofRows
private theorem box27031_1_gram299_left_eq : splitChild? row27031Orientation.signs box27031_1_gram299_run0 0 0 0 7 (133334497181351) false = box27031_1_gram299_left := by decide +kernel

private def box27031_1_gram299_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram299_run0 0 0 0 7 (133334497181351) true).map Grid.toRows)
private def box27031_1_gram299_right : Option (Grid 12) := box27031_1_gram299_rightRows.map Grid.ofRows
private theorem box27031_1_gram299_right_eq : splitChild? row27031Orientation.signs box27031_1_gram299_run0 0 0 0 7 (133334497181351) true = box27031_1_gram299_right := by decide +kernel

private def box27031_1_gram300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram299_left.bind (run row27031Orientation.signs 4 0xa074a47171407130))).map Grid.toRows)
private def box27031_1_gram300_run0 : Option (Grid 12) := box27031_1_gram300_run0Rows.map Grid.ofRows
private theorem box27031_1_gram300_run0_eq : (box27031_1_gram299_left.bind (run row27031Orientation.signs 4 0xa074a47171407130)) = box27031_1_gram300_run0 := by decide +kernel

private theorem box27031_1_gram300_run : box27031_1_gram299_left.bind (run row27031Orientation.signs 4 0xa074a47171407130) = box27031_1_gram300_run0 :=
  box27031_1_gram300_run0_eq

def box27031_1_gram300 : Tree 12 := .close 4 0xa074a47171407130
private theorem box27031_1_gram300_checked : box27031_1_gram300.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram299_left = true :=
  Tree.checkToFrom_close_eq box27031_1_gram300_run (by decide +kernel)

private def box27031_1_gram301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram299_right.bind (run row27031Orientation.signs 4 0x7420429792744270))).map Grid.toRows)
private def box27031_1_gram301_run0 : Option (Grid 12) := box27031_1_gram301_run0Rows.map Grid.ofRows
private theorem box27031_1_gram301_run0_eq : (box27031_1_gram299_right.bind (run row27031Orientation.signs 4 0x7420429792744270)) = box27031_1_gram301_run0 := by decide +kernel

private theorem box27031_1_gram301_run : box27031_1_gram299_right.bind (run row27031Orientation.signs 4 0x7420429792744270) = box27031_1_gram301_run0 :=
  box27031_1_gram301_run0_eq

def box27031_1_gram301 : Tree 12 := .close 4 0x7420429792744270
private theorem box27031_1_gram301_checked : box27031_1_gram301.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram299_right = true :=
  Tree.checkToFrom_close_eq box27031_1_gram301_run (by decide +kernel)

def box27031_1_gram299 : Tree 12 := .split 6 0x42314230213032a0a270a410 0 7 (133334497181351) box27031_1_gram300 box27031_1_gram301
private theorem box27031_1_gram299_checked : box27031_1_gram299.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram298_left = true :=
  Tree.checkToFrom_split_eq box27031_1_gram299_run box27031_1_gram299_left_eq box27031_1_gram299_right_eq box27031_1_gram300_checked box27031_1_gram301_checked

private theorem box27031_1_gram302_run : box27031_1_gram298_right.bind (run row27031Orientation.signs 0 0x0) = box27031_1_gram298_right :=
  run_from_zero row27031Orientation.signs 0 box27031_1_gram298_right

private def box27031_1_gram302_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram298_right 0 0 0 7 (133334497181351) false).map Grid.toRows)
private def box27031_1_gram302_left : Option (Grid 12) := box27031_1_gram302_leftRows.map Grid.ofRows
private theorem box27031_1_gram302_left_eq : splitChild? row27031Orientation.signs box27031_1_gram298_right 0 0 0 7 (133334497181351) false = box27031_1_gram302_left := by decide +kernel

private def box27031_1_gram302_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram298_right 0 0 0 7 (133334497181351) true).map Grid.toRows)
private def box27031_1_gram302_right : Option (Grid 12) := box27031_1_gram302_rightRows.map Grid.ofRows
private theorem box27031_1_gram302_right_eq : splitChild? row27031Orientation.signs box27031_1_gram298_right 0 0 0 7 (133334497181351) true = box27031_1_gram302_right := by decide +kernel

private def box27031_1_gram303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram302_left.bind (run row27031Orientation.signs 8 0x4297927442a0a470a471a27071407130))).map Grid.toRows)
private def box27031_1_gram303_run0 : Option (Grid 12) := box27031_1_gram303_run0Rows.map Grid.ofRows
private theorem box27031_1_gram303_run0_eq : (box27031_1_gram302_left.bind (run row27031Orientation.signs 8 0x4297927442a0a470a471a27071407130)) = box27031_1_gram303_run0 := by decide +kernel

private theorem box27031_1_gram303_run : box27031_1_gram302_left.bind (run row27031Orientation.signs 8 0x4297927442a0a470a471a27071407130) = box27031_1_gram303_run0 :=
  box27031_1_gram303_run0_eq

def box27031_1_gram303 : Tree 12 := .close 8 0x4297927442a0a470a471a27071407130
private theorem box27031_1_gram303_checked : box27031_1_gram303.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram302_left = true :=
  Tree.checkToFrom_close_eq box27031_1_gram303_run (by decide +kernel)

private def box27031_1_gram304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram302_right.bind (run row27031Orientation.signs 9 0x4297927442a0a470a471a270714071307320))).map Grid.toRows)
private def box27031_1_gram304_run0 : Option (Grid 12) := box27031_1_gram304_run0Rows.map Grid.ofRows
private theorem box27031_1_gram304_run0_eq : (box27031_1_gram302_right.bind (run row27031Orientation.signs 9 0x4297927442a0a470a471a270714071307320)) = box27031_1_gram304_run0 := by decide +kernel

private theorem box27031_1_gram304_run : box27031_1_gram302_right.bind (run row27031Orientation.signs 9 0x4297927442a0a470a471a270714071307320) = box27031_1_gram304_run0 :=
  box27031_1_gram304_run0_eq

def box27031_1_gram304 : Tree 12 := .close 9 0x4297927442a0a470a471a270714071307320
private theorem box27031_1_gram304_checked : box27031_1_gram304.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram302_right = true :=
  Tree.checkToFrom_close_eq box27031_1_gram304_run (by decide +kernel)

def box27031_1_gram302 : Tree 12 := .split 0 0x0 0 7 (133334497181351) box27031_1_gram303 box27031_1_gram304
private theorem box27031_1_gram302_checked : box27031_1_gram302.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram298_right = true :=
  Tree.checkToFrom_split_eq box27031_1_gram302_run box27031_1_gram302_left_eq box27031_1_gram302_right_eq box27031_1_gram303_checked box27031_1_gram304_checked

def box27031_1_gram298 : Tree 12 := .split 0 0x0 0 10 (-85053579284115) box27031_1_gram299 box27031_1_gram302
private theorem box27031_1_gram298_checked : box27031_1_gram298.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram297_left = true :=
  Tree.checkToFrom_split_eq box27031_1_gram298_run box27031_1_gram298_left_eq box27031_1_gram298_right_eq box27031_1_gram299_checked box27031_1_gram302_checked

private def box27031_1_gram305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram297_right.bind (run row27031Orientation.signs 9 0x74a0a470a410a074a4717140713073417140))).map Grid.toRows)
private def box27031_1_gram305_run0 : Option (Grid 12) := box27031_1_gram305_run0Rows.map Grid.ofRows
private theorem box27031_1_gram305_run0_eq : (box27031_1_gram297_right.bind (run row27031Orientation.signs 9 0x74a0a470a410a074a4717140713073417140)) = box27031_1_gram305_run0 := by decide +kernel

private theorem box27031_1_gram305_run : box27031_1_gram297_right.bind (run row27031Orientation.signs 9 0x74a0a470a410a074a4717140713073417140) = box27031_1_gram305_run0 :=
  box27031_1_gram305_run0_eq

def box27031_1_gram305 : Tree 12 := .close 9 0x74a0a470a410a074a4717140713073417140
private theorem box27031_1_gram305_checked : box27031_1_gram305.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram297_right = true :=
  Tree.checkToFrom_close_eq box27031_1_gram305_run (by decide +kernel)

def box27031_1_gram297 : Tree 12 := .split 2 0x73407120 4 7 (-62142239410325) box27031_1_gram298 box27031_1_gram305
private theorem box27031_1_gram297_checked : box27031_1_gram297.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram296_left = true :=
  Tree.checkToFrom_split_eq box27031_1_gram297_run box27031_1_gram297_left_eq box27031_1_gram297_right_eq box27031_1_gram298_checked box27031_1_gram305_checked

private def box27031_1_gram306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram296_right.bind (run row27031Orientation.signs 1 0x7320))).map Grid.toRows)
private def box27031_1_gram306_run0 : Option (Grid 12) := box27031_1_gram306_run0Rows.map Grid.ofRows
private theorem box27031_1_gram306_run0_eq : (box27031_1_gram296_right.bind (run row27031Orientation.signs 1 0x7320)) = box27031_1_gram306_run0 := by decide +kernel

private theorem box27031_1_gram306_run : box27031_1_gram296_right.bind (run row27031Orientation.signs 1 0x7320) = box27031_1_gram306_run0 :=
  box27031_1_gram306_run0_eq

private def box27031_1_gram306_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram306_run0 0 0 4 7 (-62142239410325) false).map Grid.toRows)
private def box27031_1_gram306_left : Option (Grid 12) := box27031_1_gram306_leftRows.map Grid.ofRows
private theorem box27031_1_gram306_left_eq : splitChild? row27031Orientation.signs box27031_1_gram306_run0 0 0 4 7 (-62142239410325) false = box27031_1_gram306_left := by decide +kernel

private def box27031_1_gram306_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram306_run0 0 0 4 7 (-62142239410325) true).map Grid.toRows)
private def box27031_1_gram306_right : Option (Grid 12) := box27031_1_gram306_rightRows.map Grid.ofRows
private theorem box27031_1_gram306_right_eq : splitChild? row27031Orientation.signs box27031_1_gram306_run0 0 0 4 7 (-62142239410325) true = box27031_1_gram306_right := by decide +kernel

private def box27031_1_gram307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram306_left.bind (run row27031Orientation.signs 2 0x42977340))).map Grid.toRows)
private def box27031_1_gram307_run0 : Option (Grid 12) := box27031_1_gram307_run0Rows.map Grid.ofRows
private theorem box27031_1_gram307_run0_eq : (box27031_1_gram306_left.bind (run row27031Orientation.signs 2 0x42977340)) = box27031_1_gram307_run0 := by decide +kernel

private theorem box27031_1_gram307_run : box27031_1_gram306_left.bind (run row27031Orientation.signs 2 0x42977340) = box27031_1_gram307_run0 :=
  box27031_1_gram307_run0_eq

private def box27031_1_gram307_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram307_run0 0 0 0 10 (-85053579284115) false).map Grid.toRows)
private def box27031_1_gram307_left : Option (Grid 12) := box27031_1_gram307_leftRows.map Grid.ofRows
private theorem box27031_1_gram307_left_eq : splitChild? row27031Orientation.signs box27031_1_gram307_run0 0 0 0 10 (-85053579284115) false = box27031_1_gram307_left := by decide +kernel

private def box27031_1_gram307_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram307_run0 0 0 0 10 (-85053579284115) true).map Grid.toRows)
private def box27031_1_gram307_right : Option (Grid 12) := box27031_1_gram307_rightRows.map Grid.ofRows
private theorem box27031_1_gram307_right_eq : splitChild? row27031Orientation.signs box27031_1_gram307_run0 0 0 0 10 (-85053579284115) true = box27031_1_gram307_right := by decide +kernel

private def box27031_1_gram308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram307_left.bind (run row27031Orientation.signs 4 0x4231423032a0a270))).map Grid.toRows)
private def box27031_1_gram308_run0 : Option (Grid 12) := box27031_1_gram308_run0Rows.map Grid.ofRows
private theorem box27031_1_gram308_run0_eq : (box27031_1_gram307_left.bind (run row27031Orientation.signs 4 0x4231423032a0a270)) = box27031_1_gram308_run0 := by decide +kernel

private theorem box27031_1_gram308_run : box27031_1_gram307_left.bind (run row27031Orientation.signs 4 0x4231423032a0a270) = box27031_1_gram308_run0 :=
  box27031_1_gram308_run0_eq

private def box27031_1_gram308_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram308_run0 0 0 0 7 (180796002362036) false).map Grid.toRows)
private def box27031_1_gram308_left : Option (Grid 12) := box27031_1_gram308_leftRows.map Grid.ofRows
private theorem box27031_1_gram308_left_eq : splitChild? row27031Orientation.signs box27031_1_gram308_run0 0 0 0 7 (180796002362036) false = box27031_1_gram308_left := by decide +kernel

private def box27031_1_gram308_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram308_run0 0 0 0 7 (180796002362036) true).map Grid.toRows)
private def box27031_1_gram308_right : Option (Grid 12) := box27031_1_gram308_rightRows.map Grid.ofRows
private theorem box27031_1_gram308_right_eq : splitChild? row27031Orientation.signs box27031_1_gram308_run0 0 0 0 7 (180796002362036) true = box27031_1_gram308_right := by decide +kernel

private def box27031_1_gram309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram308_left.bind (run row27031Orientation.signs 4 0x7420429792744270))).map Grid.toRows)
private def box27031_1_gram309_run0 : Option (Grid 12) := box27031_1_gram309_run0Rows.map Grid.ofRows
private theorem box27031_1_gram309_run0_eq : (box27031_1_gram308_left.bind (run row27031Orientation.signs 4 0x7420429792744270)) = box27031_1_gram309_run0 := by decide +kernel

private theorem box27031_1_gram309_run : box27031_1_gram308_left.bind (run row27031Orientation.signs 4 0x7420429792744270) = box27031_1_gram309_run0 :=
  box27031_1_gram309_run0_eq

def box27031_1_gram309 : Tree 12 := .close 4 0x7420429792744270
private theorem box27031_1_gram309_checked : box27031_1_gram309.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram308_left = true :=
  Tree.checkToFrom_close_eq box27031_1_gram309_run (by decide +kernel)

private def box27031_1_gram310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram308_right.bind (run row27031Orientation.signs 17 0x429792a1a97142a0a4707140a430a130713021309174a370a2707340714071307320))).map Grid.toRows)
private def box27031_1_gram310_run0 : Option (Grid 12) := box27031_1_gram310_run0Rows.map Grid.ofRows
private theorem box27031_1_gram310_run0_eq : (box27031_1_gram308_right.bind (run row27031Orientation.signs 17 0x429792a1a97142a0a4707140a430a130713021309174a370a2707340714071307320)) = box27031_1_gram310_run0 := by decide +kernel

private theorem box27031_1_gram310_run : box27031_1_gram308_right.bind (run row27031Orientation.signs 17 0x429792a1a97142a0a4707140a430a130713021309174a370a2707340714071307320) = box27031_1_gram310_run0 :=
  box27031_1_gram310_run0_eq

def box27031_1_gram310 : Tree 12 := .close 17 0x429792a1a97142a0a4707140a430a130713021309174a370a2707340714071307320
private theorem box27031_1_gram310_checked : box27031_1_gram310.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram308_right = true :=
  Tree.checkToFrom_close_eq box27031_1_gram310_run (by decide +kernel)

def box27031_1_gram308 : Tree 12 := .split 4 0x4231423032a0a270 0 7 (180796002362036) box27031_1_gram309 box27031_1_gram310
private theorem box27031_1_gram308_checked : box27031_1_gram308.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram307_left = true :=
  Tree.checkToFrom_split_eq box27031_1_gram308_run box27031_1_gram308_left_eq box27031_1_gram308_right_eq box27031_1_gram309_checked box27031_1_gram310_checked

private def box27031_1_gram311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram307_right.bind (run row27031Orientation.signs 4 0x423032a0a270a430))).map Grid.toRows)
private def box27031_1_gram311_run0 : Option (Grid 12) := box27031_1_gram311_run0Rows.map Grid.ofRows
private theorem box27031_1_gram311_run0_eq : (box27031_1_gram307_right.bind (run row27031Orientation.signs 4 0x423032a0a270a430)) = box27031_1_gram311_run0 := by decide +kernel

private theorem box27031_1_gram311_run : box27031_1_gram307_right.bind (run row27031Orientation.signs 4 0x423032a0a270a430) = box27031_1_gram311_run0 :=
  box27031_1_gram311_run0_eq

private def box27031_1_gram311_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram311_run0 0 0 0 7 (180796002362036) false).map Grid.toRows)
private def box27031_1_gram311_left : Option (Grid 12) := box27031_1_gram311_leftRows.map Grid.ofRows
private theorem box27031_1_gram311_left_eq : splitChild? row27031Orientation.signs box27031_1_gram311_run0 0 0 0 7 (180796002362036) false = box27031_1_gram311_left := by decide +kernel

private def box27031_1_gram311_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram311_run0 0 0 0 7 (180796002362036) true).map Grid.toRows)
private def box27031_1_gram311_right : Option (Grid 12) := box27031_1_gram311_rightRows.map Grid.ofRows
private theorem box27031_1_gram311_right_eq : splitChild? row27031Orientation.signs box27031_1_gram311_run0 0 0 0 7 (180796002362036) true = box27031_1_gram311_right := by decide +kernel

private def box27031_1_gram312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram311_left.bind (run row27031Orientation.signs 14 0x429792a1a97142a0a430a130713021309174a370a270327073407130))).map Grid.toRows)
private def box27031_1_gram312_run0 : Option (Grid 12) := box27031_1_gram312_run0Rows.map Grid.ofRows
private theorem box27031_1_gram312_run0_eq : (box27031_1_gram311_left.bind (run row27031Orientation.signs 14 0x429792a1a97142a0a430a130713021309174a370a270327073407130)) = box27031_1_gram312_run0 := by decide +kernel

private theorem box27031_1_gram312_run : box27031_1_gram311_left.bind (run row27031Orientation.signs 14 0x429792a1a97142a0a430a130713021309174a370a270327073407130) = box27031_1_gram312_run0 :=
  box27031_1_gram312_run0_eq

def box27031_1_gram312 : Tree 12 := .close 14 0x429792a1a97142a0a430a130713021309174a370a270327073407130
private theorem box27031_1_gram312_checked : box27031_1_gram312.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram311_left = true :=
  Tree.checkToFrom_close_eq box27031_1_gram312_run (by decide +kernel)

private def box27031_1_gram313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram311_right.bind (run row27031Orientation.signs 17 0x7420429792a1a9714270a13021309174a370714070a242a0a2703270734071307320))).map Grid.toRows)
private def box27031_1_gram313_run0 : Option (Grid 12) := box27031_1_gram313_run0Rows.map Grid.ofRows
private theorem box27031_1_gram313_run0_eq : (box27031_1_gram311_right.bind (run row27031Orientation.signs 17 0x7420429792a1a9714270a13021309174a370714070a242a0a2703270734071307320)) = box27031_1_gram313_run0 := by decide +kernel

private theorem box27031_1_gram313_run : box27031_1_gram311_right.bind (run row27031Orientation.signs 17 0x7420429792a1a9714270a13021309174a370714070a242a0a2703270734071307320) = box27031_1_gram313_run0 :=
  box27031_1_gram313_run0_eq

def box27031_1_gram313 : Tree 12 := .close 17 0x7420429792a1a9714270a13021309174a370714070a242a0a2703270734071307320
private theorem box27031_1_gram313_checked : box27031_1_gram313.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram311_right = true :=
  Tree.checkToFrom_close_eq box27031_1_gram313_run (by decide +kernel)

def box27031_1_gram311 : Tree 12 := .split 4 0x423032a0a270a430 0 7 (180796002362036) box27031_1_gram312 box27031_1_gram313
private theorem box27031_1_gram311_checked : box27031_1_gram311.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram307_right = true :=
  Tree.checkToFrom_split_eq box27031_1_gram311_run box27031_1_gram311_left_eq box27031_1_gram311_right_eq box27031_1_gram312_checked box27031_1_gram313_checked

def box27031_1_gram307 : Tree 12 := .split 2 0x42977340 0 10 (-85053579284115) box27031_1_gram308 box27031_1_gram311
private theorem box27031_1_gram307_checked : box27031_1_gram307.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram306_left = true :=
  Tree.checkToFrom_split_eq box27031_1_gram307_run box27031_1_gram307_left_eq box27031_1_gram307_right_eq box27031_1_gram308_checked box27031_1_gram311_checked

private def box27031_1_gram314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram306_right.bind (run row27031Orientation.signs 1 0x4297))).map Grid.toRows)
private def box27031_1_gram314_run0 : Option (Grid 12) := box27031_1_gram314_run0Rows.map Grid.ofRows
private theorem box27031_1_gram314_run0_eq : (box27031_1_gram306_right.bind (run row27031Orientation.signs 1 0x4297)) = box27031_1_gram314_run0 := by decide +kernel

private theorem box27031_1_gram314_run : box27031_1_gram306_right.bind (run row27031Orientation.signs 1 0x4297) = box27031_1_gram314_run0 :=
  box27031_1_gram314_run0_eq

private def box27031_1_gram314_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram314_run0 0 0 0 10 (-85053579284115) false).map Grid.toRows)
private def box27031_1_gram314_left : Option (Grid 12) := box27031_1_gram314_leftRows.map Grid.ofRows
private theorem box27031_1_gram314_left_eq : splitChild? row27031Orientation.signs box27031_1_gram314_run0 0 0 0 10 (-85053579284115) false = box27031_1_gram314_left := by decide +kernel

private def box27031_1_gram314_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram314_run0 0 0 0 10 (-85053579284115) true).map Grid.toRows)
private def box27031_1_gram314_right : Option (Grid 12) := box27031_1_gram314_rightRows.map Grid.ofRows
private theorem box27031_1_gram314_right_eq : splitChild? row27031Orientation.signs box27031_1_gram314_run0 0 0 0 10 (-85053579284115) true = box27031_1_gram314_right := by decide +kernel

private def box27031_1_gram315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram314_left.bind (run row27031Orientation.signs 15 0x219792749174217442707140713074207320704242704231423032a0a270))).map Grid.toRows)
private def box27031_1_gram315_run0 : Option (Grid 12) := box27031_1_gram315_run0Rows.map Grid.ofRows
private theorem box27031_1_gram315_run0_eq : (box27031_1_gram314_left.bind (run row27031Orientation.signs 15 0x219792749174217442707140713074207320704242704231423032a0a270)) = box27031_1_gram315_run0 := by decide +kernel

private theorem box27031_1_gram315_run : box27031_1_gram314_left.bind (run row27031Orientation.signs 15 0x219792749174217442707140713074207320704242704231423032a0a270) = box27031_1_gram315_run0 :=
  box27031_1_gram315_run0_eq

def box27031_1_gram315 : Tree 12 := .close 15 0x219792749174217442707140713074207320704242704231423032a0a270
private theorem box27031_1_gram315_checked : box27031_1_gram315.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram314_left = true :=
  Tree.checkToFrom_close_eq box27031_1_gram315_run (by decide +kernel)

private def box27031_1_gram316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram314_right.bind (run row27031Orientation.signs 4 0x423032a0a270a430))).map Grid.toRows)
private def box27031_1_gram316_run0 : Option (Grid 12) := box27031_1_gram316_run0Rows.map Grid.ofRows
private theorem box27031_1_gram316_run0_eq : (box27031_1_gram314_right.bind (run row27031Orientation.signs 4 0x423032a0a270a430)) = box27031_1_gram316_run0 := by decide +kernel

private theorem box27031_1_gram316_run : box27031_1_gram314_right.bind (run row27031Orientation.signs 4 0x423032a0a270a430) = box27031_1_gram316_run0 :=
  box27031_1_gram316_run0_eq

private def box27031_1_gram316_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram316_run0 0 0 0 7 (180796002362036) false).map Grid.toRows)
private def box27031_1_gram316_left : Option (Grid 12) := box27031_1_gram316_leftRows.map Grid.ofRows
private theorem box27031_1_gram316_left_eq : splitChild? row27031Orientation.signs box27031_1_gram316_run0 0 0 0 7 (180796002362036) false = box27031_1_gram316_left := by decide +kernel

private def box27031_1_gram316_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram316_run0 0 0 0 7 (180796002362036) true).map Grid.toRows)
private def box27031_1_gram316_right : Option (Grid 12) := box27031_1_gram316_rightRows.map Grid.ofRows
private theorem box27031_1_gram316_right_eq : splitChild? row27031Orientation.signs box27031_1_gram316_run0 0 0 0 7 (180796002362036) true = box27031_1_gram316_right := by decide +kernel

private def box27031_1_gram317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram316_left.bind (run row27031Orientation.signs 3 0x742042a0a270))).map Grid.toRows)
private def box27031_1_gram317_run0 : Option (Grid 12) := box27031_1_gram317_run0Rows.map Grid.ofRows
private theorem box27031_1_gram317_run0_eq : (box27031_1_gram316_left.bind (run row27031Orientation.signs 3 0x742042a0a270)) = box27031_1_gram317_run0 := by decide +kernel

private theorem box27031_1_gram317_run : box27031_1_gram316_left.bind (run row27031Orientation.signs 3 0x742042a0a270) = box27031_1_gram317_run0 :=
  box27031_1_gram317_run0_eq

def box27031_1_gram317 : Tree 12 := .close 3 0x742042a0a270
private theorem box27031_1_gram317_checked : box27031_1_gram317.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram316_left = true :=
  Tree.checkToFrom_close_eq box27031_1_gram317_run (by decide +kernel)

private def box27031_1_gram318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram316_right.bind (run row27031Orientation.signs 11 0x219792749174217442707140742042a0a27071307320))).map Grid.toRows)
private def box27031_1_gram318_run0 : Option (Grid 12) := box27031_1_gram318_run0Rows.map Grid.ofRows
private theorem box27031_1_gram318_run0_eq : (box27031_1_gram316_right.bind (run row27031Orientation.signs 11 0x219792749174217442707140742042a0a27071307320)) = box27031_1_gram318_run0 := by decide +kernel

private theorem box27031_1_gram318_run : box27031_1_gram316_right.bind (run row27031Orientation.signs 11 0x219792749174217442707140742042a0a27071307320) = box27031_1_gram318_run0 :=
  box27031_1_gram318_run0_eq

def box27031_1_gram318 : Tree 12 := .close 11 0x219792749174217442707140742042a0a27071307320
private theorem box27031_1_gram318_checked : box27031_1_gram318.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram316_right = true :=
  Tree.checkToFrom_close_eq box27031_1_gram318_run (by decide +kernel)

def box27031_1_gram316 : Tree 12 := .split 4 0x423032a0a270a430 0 7 (180796002362036) box27031_1_gram317 box27031_1_gram318
private theorem box27031_1_gram316_checked : box27031_1_gram316.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram314_right = true :=
  Tree.checkToFrom_split_eq box27031_1_gram316_run box27031_1_gram316_left_eq box27031_1_gram316_right_eq box27031_1_gram317_checked box27031_1_gram318_checked

def box27031_1_gram314 : Tree 12 := .split 1 0x4297 0 10 (-85053579284115) box27031_1_gram315 box27031_1_gram316
private theorem box27031_1_gram314_checked : box27031_1_gram314.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram306_right = true :=
  Tree.checkToFrom_split_eq box27031_1_gram314_run box27031_1_gram314_left_eq box27031_1_gram314_right_eq box27031_1_gram315_checked box27031_1_gram316_checked

def box27031_1_gram306 : Tree 12 := .split 1 0x7320 4 7 (-62142239410325) box27031_1_gram307 box27031_1_gram314
private theorem box27031_1_gram306_checked : box27031_1_gram306.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram296_right = true :=
  Tree.checkToFrom_split_eq box27031_1_gram306_run box27031_1_gram306_left_eq box27031_1_gram306_right_eq box27031_1_gram307_checked box27031_1_gram314_checked

def box27031_1_gram296 : Tree 12 := .split 2 0xa130a410 0 7 (157065249771694) box27031_1_gram297 box27031_1_gram306
private theorem box27031_1_gram296_checked : box27031_1_gram296.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram295_left = true :=
  Tree.checkToFrom_split_eq box27031_1_gram296_run box27031_1_gram296_left_eq box27031_1_gram296_right_eq box27031_1_gram297_checked box27031_1_gram306_checked

private def box27031_1_gram319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram295_right.bind (run row27031Orientation.signs 1 0xa410))).map Grid.toRows)
private def box27031_1_gram319_run0 : Option (Grid 12) := box27031_1_gram319_run0Rows.map Grid.ofRows
private theorem box27031_1_gram319_run0_eq : (box27031_1_gram295_right.bind (run row27031Orientation.signs 1 0xa410)) = box27031_1_gram319_run0 := by decide +kernel

private theorem box27031_1_gram319_run : box27031_1_gram295_right.bind (run row27031Orientation.signs 1 0xa410) = box27031_1_gram319_run0 :=
  box27031_1_gram319_run0_eq

private def box27031_1_gram319_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram319_run0 0 0 0 7 (157065249771694) false).map Grid.toRows)
private def box27031_1_gram319_left : Option (Grid 12) := box27031_1_gram319_leftRows.map Grid.ofRows
private theorem box27031_1_gram319_left_eq : splitChild? row27031Orientation.signs box27031_1_gram319_run0 0 0 0 7 (157065249771694) false = box27031_1_gram319_left := by decide +kernel

private def box27031_1_gram319_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram319_run0 0 0 0 7 (157065249771694) true).map Grid.toRows)
private def box27031_1_gram319_right : Option (Grid 12) := box27031_1_gram319_rightRows.map Grid.ofRows
private theorem box27031_1_gram319_right_eq : splitChild? row27031Orientation.signs box27031_1_gram319_run0 0 0 0 7 (157065249771694) true = box27031_1_gram319_right := by decide +kernel

private def box27031_1_gram320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram319_left.bind (run row27031Orientation.signs 3 0xa27073407120))).map Grid.toRows)
private def box27031_1_gram320_run0 : Option (Grid 12) := box27031_1_gram320_run0Rows.map Grid.ofRows
private theorem box27031_1_gram320_run0_eq : (box27031_1_gram319_left.bind (run row27031Orientation.signs 3 0xa27073407120)) = box27031_1_gram320_run0 := by decide +kernel

private theorem box27031_1_gram320_run : box27031_1_gram319_left.bind (run row27031Orientation.signs 3 0xa27073407120) = box27031_1_gram320_run0 :=
  box27031_1_gram320_run0_eq

private def box27031_1_gram320_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram320_run0 0 0 4 7 (-62142239410325) false).map Grid.toRows)
private def box27031_1_gram320_left : Option (Grid 12) := box27031_1_gram320_leftRows.map Grid.ofRows
private theorem box27031_1_gram320_left_eq : splitChild? row27031Orientation.signs box27031_1_gram320_run0 0 0 4 7 (-62142239410325) false = box27031_1_gram320_left := by decide +kernel

private def box27031_1_gram320_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram320_run0 0 0 4 7 (-62142239410325) true).map Grid.toRows)
private def box27031_1_gram320_right : Option (Grid 12) := box27031_1_gram320_rightRows.map Grid.ofRows
private theorem box27031_1_gram320_right_eq : splitChild? row27031Orientation.signs box27031_1_gram320_run0 0 0 4 7 (-62142239410325) true = box27031_1_gram320_right := by decide +kernel

private theorem box27031_1_gram321_run : box27031_1_gram320_left.bind (run row27031Orientation.signs 0 0x0) = box27031_1_gram320_left :=
  run_from_zero row27031Orientation.signs 0 box27031_1_gram320_left

private def box27031_1_gram321_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram320_left 0 0 0 10 (-37264309016809) false).map Grid.toRows)
private def box27031_1_gram321_left : Option (Grid 12) := box27031_1_gram321_leftRows.map Grid.ofRows
private theorem box27031_1_gram321_left_eq : splitChild? row27031Orientation.signs box27031_1_gram320_left 0 0 0 10 (-37264309016809) false = box27031_1_gram321_left := by decide +kernel

private def box27031_1_gram321_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram320_left 0 0 0 10 (-37264309016809) true).map Grid.toRows)
private def box27031_1_gram321_right : Option (Grid 12) := box27031_1_gram321_rightRows.map Grid.ofRows
private theorem box27031_1_gram321_right_eq : splitChild? row27031Orientation.signs box27031_1_gram320_left 0 0 0 10 (-37264309016809) true = box27031_1_gram321_right := by decide +kernel

private def box27031_1_gram322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram321_left.bind (run row27031Orientation.signs 3 0xa430a130a410))).map Grid.toRows)
private def box27031_1_gram322_run0 : Option (Grid 12) := box27031_1_gram322_run0Rows.map Grid.ofRows
private theorem box27031_1_gram322_run0_eq : (box27031_1_gram321_left.bind (run row27031Orientation.signs 3 0xa430a130a410)) = box27031_1_gram322_run0 := by decide +kernel

private theorem box27031_1_gram322_run : box27031_1_gram321_left.bind (run row27031Orientation.signs 3 0xa430a130a410) = box27031_1_gram322_run0 :=
  box27031_1_gram322_run0_eq

private def box27031_1_gram322_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram322_run0 0 0 0 7 (133334497181351) false).map Grid.toRows)
private def box27031_1_gram322_left : Option (Grid 12) := box27031_1_gram322_leftRows.map Grid.ofRows
private theorem box27031_1_gram322_left_eq : splitChild? row27031Orientation.signs box27031_1_gram322_run0 0 0 0 7 (133334497181351) false = box27031_1_gram322_left := by decide +kernel

private def box27031_1_gram322_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram322_run0 0 0 0 7 (133334497181351) true).map Grid.toRows)
private def box27031_1_gram322_right : Option (Grid 12) := box27031_1_gram322_rightRows.map Grid.ofRows
private theorem box27031_1_gram322_right_eq : splitChild? row27031Orientation.signs box27031_1_gram322_run0 0 0 0 7 (133334497181351) true = box27031_1_gram322_right := by decide +kernel

private def box27031_1_gram323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram322_left.bind (run row27031Orientation.signs 5 0x4297927442a0a470a270))).map Grid.toRows)
private def box27031_1_gram323_run0 : Option (Grid 12) := box27031_1_gram323_run0Rows.map Grid.ofRows
private theorem box27031_1_gram323_run0_eq : (box27031_1_gram322_left.bind (run row27031Orientation.signs 5 0x4297927442a0a470a270)) = box27031_1_gram323_run0 := by decide +kernel

private theorem box27031_1_gram323_run : box27031_1_gram322_left.bind (run row27031Orientation.signs 5 0x4297927442a0a470a270) = box27031_1_gram323_run0 :=
  box27031_1_gram323_run0_eq

def box27031_1_gram323 : Tree 12 := .close 5 0x4297927442a0a470a270
private theorem box27031_1_gram323_checked : box27031_1_gram323.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram322_left = true :=
  Tree.checkToFrom_close_eq box27031_1_gram323_run (by decide +kernel)

private def box27031_1_gram324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram322_right.bind (run row27031Orientation.signs 9 0x4297927442a0a470a471a270714071307320))).map Grid.toRows)
private def box27031_1_gram324_run0 : Option (Grid 12) := box27031_1_gram324_run0Rows.map Grid.ofRows
private theorem box27031_1_gram324_run0_eq : (box27031_1_gram322_right.bind (run row27031Orientation.signs 9 0x4297927442a0a470a471a270714071307320)) = box27031_1_gram324_run0 := by decide +kernel

private theorem box27031_1_gram324_run : box27031_1_gram322_right.bind (run row27031Orientation.signs 9 0x4297927442a0a470a471a270714071307320) = box27031_1_gram324_run0 :=
  box27031_1_gram324_run0_eq

def box27031_1_gram324 : Tree 12 := .close 9 0x4297927442a0a470a471a270714071307320
private theorem box27031_1_gram324_checked : box27031_1_gram324.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram322_right = true :=
  Tree.checkToFrom_close_eq box27031_1_gram324_run (by decide +kernel)

def box27031_1_gram322 : Tree 12 := .split 3 0xa430a130a410 0 7 (133334497181351) box27031_1_gram323 box27031_1_gram324
private theorem box27031_1_gram322_checked : box27031_1_gram322.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram321_left = true :=
  Tree.checkToFrom_split_eq box27031_1_gram322_run box27031_1_gram322_left_eq box27031_1_gram322_right_eq box27031_1_gram323_checked box27031_1_gram324_checked

private def box27031_1_gram325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram321_right.bind (run row27031Orientation.signs 1 0xa430))).map Grid.toRows)
private def box27031_1_gram325_run0 : Option (Grid 12) := box27031_1_gram325_run0Rows.map Grid.ofRows
private theorem box27031_1_gram325_run0_eq : (box27031_1_gram321_right.bind (run row27031Orientation.signs 1 0xa430)) = box27031_1_gram325_run0 := by decide +kernel

private theorem box27031_1_gram325_run : box27031_1_gram321_right.bind (run row27031Orientation.signs 1 0xa430) = box27031_1_gram325_run0 :=
  box27031_1_gram325_run0_eq

private def box27031_1_gram325_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram325_run0 0 0 0 7 (133334497181351) false).map Grid.toRows)
private def box27031_1_gram325_left : Option (Grid 12) := box27031_1_gram325_leftRows.map Grid.ofRows
private theorem box27031_1_gram325_left_eq : splitChild? row27031Orientation.signs box27031_1_gram325_run0 0 0 0 7 (133334497181351) false = box27031_1_gram325_left := by decide +kernel

private def box27031_1_gram325_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram325_run0 0 0 0 7 (133334497181351) true).map Grid.toRows)
private def box27031_1_gram325_right : Option (Grid 12) := box27031_1_gram325_rightRows.map Grid.ofRows
private theorem box27031_1_gram325_right_eq : splitChild? row27031Orientation.signs box27031_1_gram325_run0 0 0 0 7 (133334497181351) true = box27031_1_gram325_right := by decide +kernel

private def box27031_1_gram326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram325_left.bind (run row27031Orientation.signs 6 0x74204297927442a0a470a270))).map Grid.toRows)
private def box27031_1_gram326_run0 : Option (Grid 12) := box27031_1_gram326_run0Rows.map Grid.ofRows
private theorem box27031_1_gram326_run0_eq : (box27031_1_gram325_left.bind (run row27031Orientation.signs 6 0x74204297927442a0a470a270)) = box27031_1_gram326_run0 := by decide +kernel

private theorem box27031_1_gram326_run : box27031_1_gram325_left.bind (run row27031Orientation.signs 6 0x74204297927442a0a470a270) = box27031_1_gram326_run0 :=
  box27031_1_gram326_run0_eq

def box27031_1_gram326 : Tree 12 := .close 6 0x74204297927442a0a470a270
private theorem box27031_1_gram326_checked : box27031_1_gram326.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram325_left = true :=
  Tree.checkToFrom_close_eq box27031_1_gram326_run (by decide +kernel)

private def box27031_1_gram327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram325_right.bind (run row27031Orientation.signs 5 0x4297927442a0a470a270))).map Grid.toRows)
private def box27031_1_gram327_run0 : Option (Grid 12) := box27031_1_gram327_run0Rows.map Grid.ofRows
private theorem box27031_1_gram327_run0_eq : (box27031_1_gram325_right.bind (run row27031Orientation.signs 5 0x4297927442a0a470a270)) = box27031_1_gram327_run0 := by decide +kernel

private theorem box27031_1_gram327_run : box27031_1_gram325_right.bind (run row27031Orientation.signs 5 0x4297927442a0a470a270) = box27031_1_gram327_run0 :=
  box27031_1_gram327_run0_eq

def box27031_1_gram327 : Tree 12 := .close 5 0x4297927442a0a470a270
private theorem box27031_1_gram327_checked : box27031_1_gram327.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram325_right = true :=
  Tree.checkToFrom_close_eq box27031_1_gram327_run (by decide +kernel)

def box27031_1_gram325 : Tree 12 := .split 1 0xa430 0 7 (133334497181351) box27031_1_gram326 box27031_1_gram327
private theorem box27031_1_gram325_checked : box27031_1_gram325.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram321_right = true :=
  Tree.checkToFrom_split_eq box27031_1_gram325_run box27031_1_gram325_left_eq box27031_1_gram325_right_eq box27031_1_gram326_checked box27031_1_gram327_checked

def box27031_1_gram321 : Tree 12 := .split 0 0x0 0 10 (-37264309016809) box27031_1_gram322 box27031_1_gram325
private theorem box27031_1_gram321_checked : box27031_1_gram321.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram320_left = true :=
  Tree.checkToFrom_split_eq box27031_1_gram321_run box27031_1_gram321_left_eq box27031_1_gram321_right_eq box27031_1_gram322_checked box27031_1_gram325_checked

private def box27031_1_gram328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram320_right.bind (run row27031Orientation.signs 25 0x8074704287a187a074a0a480a1408043704284a042a0a4708043a471a13080a3a37073408471734171407130429773417140))).map Grid.toRows)
private def box27031_1_gram328_run0 : Option (Grid 12) := box27031_1_gram328_run0Rows.map Grid.ofRows
private theorem box27031_1_gram328_run0_eq : (box27031_1_gram320_right.bind (run row27031Orientation.signs 25 0x8074704287a187a074a0a480a1408043704284a042a0a4708043a471a13080a3a37073408471734171407130429773417140)) = box27031_1_gram328_run0 := by decide +kernel

private theorem box27031_1_gram328_run : box27031_1_gram320_right.bind (run row27031Orientation.signs 25 0x8074704287a187a074a0a480a1408043704284a042a0a4708043a471a13080a3a37073408471734171407130429773417140) = box27031_1_gram328_run0 :=
  box27031_1_gram328_run0_eq

def box27031_1_gram328 : Tree 12 := .close 25 0x8074704287a187a074a0a480a1408043704284a042a0a4708043a471a13080a3a37073408471734171407130429773417140
private theorem box27031_1_gram328_checked : box27031_1_gram328.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram320_right = true :=
  Tree.checkToFrom_close_eq box27031_1_gram328_run (by decide +kernel)

def box27031_1_gram320 : Tree 12 := .split 3 0xa27073407120 4 7 (-62142239410325) box27031_1_gram321 box27031_1_gram328
private theorem box27031_1_gram320_checked : box27031_1_gram320.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram319_left = true :=
  Tree.checkToFrom_split_eq box27031_1_gram320_run box27031_1_gram320_left_eq box27031_1_gram320_right_eq box27031_1_gram321_checked box27031_1_gram328_checked

private def box27031_1_gram329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram319_right.bind (run row27031Orientation.signs 1 0x7320))).map Grid.toRows)
private def box27031_1_gram329_run0 : Option (Grid 12) := box27031_1_gram329_run0Rows.map Grid.ofRows
private theorem box27031_1_gram329_run0_eq : (box27031_1_gram319_right.bind (run row27031Orientation.signs 1 0x7320)) = box27031_1_gram329_run0 := by decide +kernel

private theorem box27031_1_gram329_run : box27031_1_gram319_right.bind (run row27031Orientation.signs 1 0x7320) = box27031_1_gram329_run0 :=
  box27031_1_gram329_run0_eq

private def box27031_1_gram329_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram329_run0 0 0 4 7 (-62142239410325) false).map Grid.toRows)
private def box27031_1_gram329_left : Option (Grid 12) := box27031_1_gram329_leftRows.map Grid.ofRows
private theorem box27031_1_gram329_left_eq : splitChild? row27031Orientation.signs box27031_1_gram329_run0 0 0 4 7 (-62142239410325) false = box27031_1_gram329_left := by decide +kernel

private def box27031_1_gram329_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram329_run0 0 0 4 7 (-62142239410325) true).map Grid.toRows)
private def box27031_1_gram329_right : Option (Grid 12) := box27031_1_gram329_rightRows.map Grid.ofRows
private theorem box27031_1_gram329_right_eq : splitChild? row27031Orientation.signs box27031_1_gram329_run0 0 0 4 7 (-62142239410325) true = box27031_1_gram329_right := by decide +kernel

private def box27031_1_gram330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram329_left.bind (run row27031Orientation.signs 1 0x4297))).map Grid.toRows)
private def box27031_1_gram330_run0 : Option (Grid 12) := box27031_1_gram330_run0Rows.map Grid.ofRows
private theorem box27031_1_gram330_run0_eq : (box27031_1_gram329_left.bind (run row27031Orientation.signs 1 0x4297)) = box27031_1_gram330_run0 := by decide +kernel

private theorem box27031_1_gram330_run : box27031_1_gram329_left.bind (run row27031Orientation.signs 1 0x4297) = box27031_1_gram330_run0 :=
  box27031_1_gram330_run0_eq

private def box27031_1_gram330_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram330_run0 0 0 0 7 (180796002362036) false).map Grid.toRows)
private def box27031_1_gram330_left : Option (Grid 12) := box27031_1_gram330_leftRows.map Grid.ofRows
private theorem box27031_1_gram330_left_eq : splitChild? row27031Orientation.signs box27031_1_gram330_run0 0 0 0 7 (180796002362036) false = box27031_1_gram330_left := by decide +kernel

private def box27031_1_gram330_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram330_run0 0 0 0 7 (180796002362036) true).map Grid.toRows)
private def box27031_1_gram330_right : Option (Grid 12) := box27031_1_gram330_rightRows.map Grid.ofRows
private theorem box27031_1_gram330_right_eq : splitChild? row27031Orientation.signs box27031_1_gram330_run0 0 0 0 7 (180796002362036) true = box27031_1_gram330_right := by decide +kernel

private def box27031_1_gram331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram330_left.bind (run row27031Orientation.signs 7 0x7420429792744270423032707340))).map Grid.toRows)
private def box27031_1_gram331_run0 : Option (Grid 12) := box27031_1_gram331_run0Rows.map Grid.ofRows
private theorem box27031_1_gram331_run0_eq : (box27031_1_gram330_left.bind (run row27031Orientation.signs 7 0x7420429792744270423032707340)) = box27031_1_gram331_run0 := by decide +kernel

private theorem box27031_1_gram331_run : box27031_1_gram330_left.bind (run row27031Orientation.signs 7 0x7420429792744270423032707340) = box27031_1_gram331_run0 :=
  box27031_1_gram331_run0_eq

def box27031_1_gram331 : Tree 12 := .close 7 0x7420429792744270423032707340
private theorem box27031_1_gram331_checked : box27031_1_gram331.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram330_left = true :=
  Tree.checkToFrom_close_eq box27031_1_gram331_run (by decide +kernel)

private def box27031_1_gram332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram330_right.bind (run row27031Orientation.signs 23 0x429792a1a97142a0a470a270a13071302130917470a2a372a072a270327073407140a43070a2a072a27071307320))).map Grid.toRows)
private def box27031_1_gram332_run0 : Option (Grid 12) := box27031_1_gram332_run0Rows.map Grid.ofRows
private theorem box27031_1_gram332_run0_eq : (box27031_1_gram330_right.bind (run row27031Orientation.signs 23 0x429792a1a97142a0a470a270a13071302130917470a2a372a072a270327073407140a43070a2a072a27071307320)) = box27031_1_gram332_run0 := by decide +kernel

private theorem box27031_1_gram332_run : box27031_1_gram330_right.bind (run row27031Orientation.signs 23 0x429792a1a97142a0a470a270a13071302130917470a2a372a072a270327073407140a43070a2a072a27071307320) = box27031_1_gram332_run0 :=
  box27031_1_gram332_run0_eq

def box27031_1_gram332 : Tree 12 := .close 23 0x429792a1a97142a0a470a270a13071302130917470a2a372a072a270327073407140a43070a2a072a27071307320
private theorem box27031_1_gram332_checked : box27031_1_gram332.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram330_right = true :=
  Tree.checkToFrom_close_eq box27031_1_gram332_run (by decide +kernel)

def box27031_1_gram330 : Tree 12 := .split 1 0x4297 0 7 (180796002362036) box27031_1_gram331 box27031_1_gram332
private theorem box27031_1_gram330_checked : box27031_1_gram330.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram329_left = true :=
  Tree.checkToFrom_split_eq box27031_1_gram330_run box27031_1_gram330_left_eq box27031_1_gram330_right_eq box27031_1_gram331_checked box27031_1_gram332_checked

private def box27031_1_gram333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram329_right.bind (run row27031Orientation.signs 1 0x4297))).map Grid.toRows)
private def box27031_1_gram333_run0 : Option (Grid 12) := box27031_1_gram333_run0Rows.map Grid.ofRows
private theorem box27031_1_gram333_run0_eq : (box27031_1_gram329_right.bind (run row27031Orientation.signs 1 0x4297)) = box27031_1_gram333_run0 := by decide +kernel

private theorem box27031_1_gram333_run : box27031_1_gram329_right.bind (run row27031Orientation.signs 1 0x4297) = box27031_1_gram333_run0 :=
  box27031_1_gram333_run0_eq

private def box27031_1_gram333_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram333_run0 0 0 0 7 (180796002362036) false).map Grid.toRows)
private def box27031_1_gram333_left : Option (Grid 12) := box27031_1_gram333_leftRows.map Grid.ofRows
private theorem box27031_1_gram333_left_eq : splitChild? row27031Orientation.signs box27031_1_gram333_run0 0 0 0 7 (180796002362036) false = box27031_1_gram333_left := by decide +kernel

private def box27031_1_gram333_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram333_run0 0 0 0 7 (180796002362036) true).map Grid.toRows)
private def box27031_1_gram333_right : Option (Grid 12) := box27031_1_gram333_rightRows.map Grid.ofRows
private theorem box27031_1_gram333_right_eq : splitChild? row27031Orientation.signs box27031_1_gram333_run0 0 0 0 7 (180796002362036) true = box27031_1_gram333_right := by decide +kernel

private def box27031_1_gram334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram333_left.bind (run row27031Orientation.signs 8 0x70424270423032707340734171407130))).map Grid.toRows)
private def box27031_1_gram334_run0 : Option (Grid 12) := box27031_1_gram334_run0Rows.map Grid.ofRows
private theorem box27031_1_gram334_run0_eq : (box27031_1_gram333_left.bind (run row27031Orientation.signs 8 0x70424270423032707340734171407130)) = box27031_1_gram334_run0 := by decide +kernel

private theorem box27031_1_gram334_run : box27031_1_gram333_left.bind (run row27031Orientation.signs 8 0x70424270423032707340734171407130) = box27031_1_gram334_run0 :=
  box27031_1_gram334_run0_eq

def box27031_1_gram334 : Tree 12 := .close 8 0x70424270423032707340734171407130
private theorem box27031_1_gram334_checked : box27031_1_gram334.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram333_left = true :=
  Tree.checkToFrom_close_eq box27031_1_gram334_run (by decide +kernel)

private def box27031_1_gram335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram333_right.bind (run row27031Orientation.signs 10 0xa0727042a2704270423070a2a072a27032707320))).map Grid.toRows)
private def box27031_1_gram335_run0 : Option (Grid 12) := box27031_1_gram335_run0Rows.map Grid.ofRows
private theorem box27031_1_gram335_run0_eq : (box27031_1_gram333_right.bind (run row27031Orientation.signs 10 0xa0727042a2704270423070a2a072a27032707320)) = box27031_1_gram335_run0 := by decide +kernel

private theorem box27031_1_gram335_run : box27031_1_gram333_right.bind (run row27031Orientation.signs 10 0xa0727042a2704270423070a2a072a27032707320) = box27031_1_gram335_run0 :=
  box27031_1_gram335_run0_eq

def box27031_1_gram335 : Tree 12 := .close 10 0xa0727042a2704270423070a2a072a27032707320
private theorem box27031_1_gram335_checked : box27031_1_gram335.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram333_right = true :=
  Tree.checkToFrom_close_eq box27031_1_gram335_run (by decide +kernel)

def box27031_1_gram333 : Tree 12 := .split 1 0x4297 0 7 (180796002362036) box27031_1_gram334 box27031_1_gram335
private theorem box27031_1_gram333_checked : box27031_1_gram333.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram329_right = true :=
  Tree.checkToFrom_split_eq box27031_1_gram333_run box27031_1_gram333_left_eq box27031_1_gram333_right_eq box27031_1_gram334_checked box27031_1_gram335_checked

def box27031_1_gram329 : Tree 12 := .split 1 0x7320 4 7 (-62142239410325) box27031_1_gram330 box27031_1_gram333
private theorem box27031_1_gram329_checked : box27031_1_gram329.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram319_right = true :=
  Tree.checkToFrom_split_eq box27031_1_gram329_run box27031_1_gram329_left_eq box27031_1_gram329_right_eq box27031_1_gram330_checked box27031_1_gram333_checked

def box27031_1_gram319 : Tree 12 := .split 1 0xa410 0 7 (157065249771694) box27031_1_gram320 box27031_1_gram329
private theorem box27031_1_gram319_checked : box27031_1_gram319.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram295_right = true :=
  Tree.checkToFrom_split_eq box27031_1_gram319_run box27031_1_gram319_left_eq box27031_1_gram319_right_eq box27031_1_gram320_checked box27031_1_gram329_checked

def box27031_1_gram295 : Tree 12 := .split 0 0x0 0 10 (-61158944150462) box27031_1_gram296 box27031_1_gram319
theorem box27031_1_gram295_checked : box27031_1_gram295.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram223_right = true :=
  Tree.checkToFrom_split_eq box27031_1_gram295_run box27031_1_gram295_left_eq box27031_1_gram295_right_eq box27031_1_gram296_checked box27031_1_gram319_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
