module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box03.Bounds

/-! # Gram checks for row 27686 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_3_gram297_run : box27686_3_gram296_left.bind (run row27686Orientation.signs 0 0x0) = box27686_3_gram296_left :=
  run_from_zero row27686Orientation.signs 0 box27686_3_gram296_left

private def box27686_3_gram297_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram296_left 0 0 3 7 (59123870560233) false).map Grid.toRows)
private def box27686_3_gram297_left : Option (Grid 12) := box27686_3_gram297_leftRows.map Grid.ofRows
private theorem box27686_3_gram297_left_eq : splitChild? row27686Orientation.signs box27686_3_gram296_left 0 0 3 7 (59123870560233) false = box27686_3_gram297_left := by decide +kernel

private def box27686_3_gram297_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram296_left 0 0 3 7 (59123870560233) true).map Grid.toRows)
private def box27686_3_gram297_right : Option (Grid 12) := box27686_3_gram297_rightRows.map Grid.ofRows
private theorem box27686_3_gram297_right_eq : splitChild? row27686Orientation.signs box27686_3_gram296_left 0 0 3 7 (59123870560233) true = box27686_3_gram297_right := by decide +kernel

private theorem box27686_3_gram298_run : box27686_3_gram297_left.bind (run row27686Orientation.signs 0 0x0) = box27686_3_gram297_left :=
  run_from_zero row27686Orientation.signs 0 box27686_3_gram297_left

private def box27686_3_gram298_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram297_left 0 0 1 7 (-157199288622897) false).map Grid.toRows)
private def box27686_3_gram298_left : Option (Grid 12) := box27686_3_gram298_leftRows.map Grid.ofRows
private theorem box27686_3_gram298_left_eq : splitChild? row27686Orientation.signs box27686_3_gram297_left 0 0 1 7 (-157199288622897) false = box27686_3_gram298_left := by decide +kernel

private def box27686_3_gram298_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram297_left 0 0 1 7 (-157199288622897) true).map Grid.toRows)
private def box27686_3_gram298_right : Option (Grid 12) := box27686_3_gram298_rightRows.map Grid.ofRows
private theorem box27686_3_gram298_right_eq : splitChild? row27686Orientation.signs box27686_3_gram297_left 0 0 1 7 (-157199288622897) true = box27686_3_gram298_right := by decide +kernel

private def box27686_3_gram299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram298_left.bind (run row27686Orientation.signs 2 0x31203271))).map Grid.toRows)
private def box27686_3_gram299_run0 : Option (Grid 12) := box27686_3_gram299_run0Rows.map Grid.ofRows
private theorem box27686_3_gram299_run0_eq : (box27686_3_gram298_left.bind (run row27686Orientation.signs 2 0x31203271)) = box27686_3_gram299_run0 := by decide +kernel

private theorem box27686_3_gram299_run : box27686_3_gram298_left.bind (run row27686Orientation.signs 2 0x31203271) = box27686_3_gram299_run0 :=
  box27686_3_gram299_run0_eq

def box27686_3_gram299 : Tree 12 := .close 2 0x31203271
private theorem box27686_3_gram299_checked : box27686_3_gram299.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram298_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram299_run (by decide +kernel)

private theorem box27686_3_gram300_run : box27686_3_gram298_right.bind (run row27686Orientation.signs 0 0x0) = box27686_3_gram298_right :=
  run_from_zero row27686Orientation.signs 0 box27686_3_gram298_right

private def box27686_3_gram300_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram298_right 0 0 1 10 (62544355963930) false).map Grid.toRows)
private def box27686_3_gram300_left : Option (Grid 12) := box27686_3_gram300_leftRows.map Grid.ofRows
private theorem box27686_3_gram300_left_eq : splitChild? row27686Orientation.signs box27686_3_gram298_right 0 0 1 10 (62544355963930) false = box27686_3_gram300_left := by decide +kernel

private def box27686_3_gram300_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram298_right 0 0 1 10 (62544355963930) true).map Grid.toRows)
private def box27686_3_gram300_right : Option (Grid 12) := box27686_3_gram300_rightRows.map Grid.ofRows
private theorem box27686_3_gram300_right_eq : splitChild? row27686Orientation.signs box27686_3_gram298_right 0 0 1 10 (62544355963930) true = box27686_3_gram300_right := by decide +kernel

private theorem box27686_3_gram301_run : box27686_3_gram300_left.bind (run row27686Orientation.signs 0 0x0) = box27686_3_gram300_left :=
  run_from_zero row27686Orientation.signs 0 box27686_3_gram300_left

private def box27686_3_gram301_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram300_left 0 0 3 7 (34890056494875) false).map Grid.toRows)
private def box27686_3_gram301_left : Option (Grid 12) := box27686_3_gram301_leftRows.map Grid.ofRows
private theorem box27686_3_gram301_left_eq : splitChild? row27686Orientation.signs box27686_3_gram300_left 0 0 3 7 (34890056494875) false = box27686_3_gram301_left := by decide +kernel

private def box27686_3_gram301_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram300_left 0 0 3 7 (34890056494875) true).map Grid.toRows)
private def box27686_3_gram301_right : Option (Grid 12) := box27686_3_gram301_rightRows.map Grid.ofRows
private theorem box27686_3_gram301_right_eq : splitChild? row27686Orientation.signs box27686_3_gram300_left 0 0 3 7 (34890056494875) true = box27686_3_gram301_right := by decide +kernel

private theorem box27686_3_gram302_run : box27686_3_gram301_left.bind (run row27686Orientation.signs 0 0x0) = box27686_3_gram301_left :=
  run_from_zero row27686Orientation.signs 0 box27686_3_gram301_left

private def box27686_3_gram302_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram301_left 0 0 1 7 (-133535555458156) false).map Grid.toRows)
private def box27686_3_gram302_left : Option (Grid 12) := box27686_3_gram302_leftRows.map Grid.ofRows
private theorem box27686_3_gram302_left_eq : splitChild? row27686Orientation.signs box27686_3_gram301_left 0 0 1 7 (-133535555458156) false = box27686_3_gram302_left := by decide +kernel

private def box27686_3_gram302_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram301_left 0 0 1 7 (-133535555458156) true).map Grid.toRows)
private def box27686_3_gram302_right : Option (Grid 12) := box27686_3_gram302_rightRows.map Grid.ofRows
private theorem box27686_3_gram302_right_eq : splitChild? row27686Orientation.signs box27686_3_gram301_left 0 0 1 7 (-133535555458156) true = box27686_3_gram302_right := by decide +kernel

private def box27686_3_gram303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram302_left.bind (run row27686Orientation.signs 9 0x907397404031849343714370a47154717031))).map Grid.toRows)
private def box27686_3_gram303_run0 : Option (Grid 12) := box27686_3_gram303_run0Rows.map Grid.ofRows
private theorem box27686_3_gram303_run0_eq : (box27686_3_gram302_left.bind (run row27686Orientation.signs 9 0x907397404031849343714370a47154717031)) = box27686_3_gram303_run0 := by decide +kernel

private theorem box27686_3_gram303_run : box27686_3_gram302_left.bind (run row27686Orientation.signs 9 0x907397404031849343714370a47154717031) = box27686_3_gram303_run0 :=
  box27686_3_gram303_run0_eq

private def box27686_3_gram303_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram303_run0 0 0 1 10 (38880622799189) false).map Grid.toRows)
private def box27686_3_gram303_left : Option (Grid 12) := box27686_3_gram303_leftRows.map Grid.ofRows
private theorem box27686_3_gram303_left_eq : splitChild? row27686Orientation.signs box27686_3_gram303_run0 0 0 1 10 (38880622799189) false = box27686_3_gram303_left := by decide +kernel

private def box27686_3_gram303_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram303_run0 0 0 1 10 (38880622799189) true).map Grid.toRows)
private def box27686_3_gram303_right : Option (Grid 12) := box27686_3_gram303_rightRows.map Grid.ofRows
private theorem box27686_3_gram303_right_eq : splitChild? row27686Orientation.signs box27686_3_gram303_run0 0 0 1 10 (38880622799189) true = box27686_3_gram303_right := by decide +kernel

private def box27686_3_gram304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram303_left.bind (run row27686Orientation.signs 9 0x87a187418730809484a184a585a154a1a471))).map Grid.toRows)
private def box27686_3_gram304_run0 : Option (Grid 12) := box27686_3_gram304_run0Rows.map Grid.ofRows
private theorem box27686_3_gram304_run0_eq : (box27686_3_gram303_left.bind (run row27686Orientation.signs 9 0x87a187418730809484a184a585a154a1a471)) = box27686_3_gram304_run0 := by decide +kernel

private theorem box27686_3_gram304_run : box27686_3_gram303_left.bind (run row27686Orientation.signs 9 0x87a187418730809484a184a585a154a1a471) = box27686_3_gram304_run0 :=
  box27686_3_gram304_run0_eq

def box27686_3_gram304 : Tree 12 := .close 9 0x87a187418730809484a184a585a154a1a471
private theorem box27686_3_gram304_checked : box27686_3_gram304.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram303_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram304_run (by decide +kernel)

private def box27686_3_gram305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram303_right.bind (run row27686Orientation.signs 5 0x987387a1987187a3a341))).map Grid.toRows)
private def box27686_3_gram305_run0 : Option (Grid 12) := box27686_3_gram305_run0Rows.map Grid.ofRows
private theorem box27686_3_gram305_run0_eq : (box27686_3_gram303_right.bind (run row27686Orientation.signs 5 0x987387a1987187a3a341)) = box27686_3_gram305_run0 := by decide +kernel

private theorem box27686_3_gram305_run : box27686_3_gram303_right.bind (run row27686Orientation.signs 5 0x987387a1987187a3a341) = box27686_3_gram305_run0 :=
  box27686_3_gram305_run0_eq

def box27686_3_gram305 : Tree 12 := .close 5 0x987387a1987187a3a341
private theorem box27686_3_gram305_checked : box27686_3_gram305.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram303_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram305_run (by decide +kernel)

def box27686_3_gram303 : Tree 12 := .split 9 0x907397404031849343714370a47154717031 1 10 (38880622799189) box27686_3_gram304 box27686_3_gram305
private theorem box27686_3_gram303_checked : box27686_3_gram303.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram302_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram303_run box27686_3_gram303_left_eq box27686_3_gram303_right_eq box27686_3_gram304_checked box27686_3_gram305_checked

private def box27686_3_gram306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram302_right.bind (run row27686Orientation.signs 4 0x9173a47197417031))).map Grid.toRows)
private def box27686_3_gram306_run0 : Option (Grid 12) := box27686_3_gram306_run0Rows.map Grid.ofRows
private theorem box27686_3_gram306_run0_eq : (box27686_3_gram302_right.bind (run row27686Orientation.signs 4 0x9173a47197417031)) = box27686_3_gram306_run0 := by decide +kernel

private theorem box27686_3_gram306_run : box27686_3_gram302_right.bind (run row27686Orientation.signs 4 0x9173a47197417031) = box27686_3_gram306_run0 :=
  box27686_3_gram306_run0_eq

private def box27686_3_gram306_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram306_run0 0 0 1 10 (38880622799189) false).map Grid.toRows)
private def box27686_3_gram306_left : Option (Grid 12) := box27686_3_gram306_leftRows.map Grid.ofRows
private theorem box27686_3_gram306_left_eq : splitChild? row27686Orientation.signs box27686_3_gram306_run0 0 0 1 10 (38880622799189) false = box27686_3_gram306_left := by decide +kernel

private def box27686_3_gram306_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram306_run0 0 0 1 10 (38880622799189) true).map Grid.toRows)
private def box27686_3_gram306_right : Option (Grid 12) := box27686_3_gram306_rightRows.map Grid.ofRows
private theorem box27686_3_gram306_right_eq : splitChild? row27686Orientation.signs box27686_3_gram306_run0 0 0 1 10 (38880622799189) true = box27686_3_gram306_right := by decide +kernel

private def box27686_3_gram307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram306_left.bind (run row27686Orientation.signs 1 0xa341))).map Grid.toRows)
private def box27686_3_gram307_run0 : Option (Grid 12) := box27686_3_gram307_run0Rows.map Grid.ofRows
private theorem box27686_3_gram307_run0_eq : (box27686_3_gram306_left.bind (run row27686Orientation.signs 1 0xa341)) = box27686_3_gram307_run0 := by decide +kernel

private theorem box27686_3_gram307_run : box27686_3_gram306_left.bind (run row27686Orientation.signs 1 0xa341) = box27686_3_gram307_run0 :=
  box27686_3_gram307_run0_eq

private def box27686_3_gram307_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram307_run0 0 0 3 7 (22773149462196) false).map Grid.toRows)
private def box27686_3_gram307_left : Option (Grid 12) := box27686_3_gram307_leftRows.map Grid.ofRows
private theorem box27686_3_gram307_left_eq : splitChild? row27686Orientation.signs box27686_3_gram307_run0 0 0 3 7 (22773149462196) false = box27686_3_gram307_left := by decide +kernel

private def box27686_3_gram307_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram307_run0 0 0 3 7 (22773149462196) true).map Grid.toRows)
private def box27686_3_gram307_right : Option (Grid 12) := box27686_3_gram307_rightRows.map Grid.ofRows
private theorem box27686_3_gram307_right_eq : splitChild? row27686Orientation.signs box27686_3_gram307_run0 0 0 3 7 (22773149462196) true = box27686_3_gram307_right := by decide +kernel

private def box27686_3_gram308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram307_left.bind (run row27686Orientation.signs 9 0x987387a19871974087a3a341437143707031))).map Grid.toRows)
private def box27686_3_gram308_run0 : Option (Grid 12) := box27686_3_gram308_run0Rows.map Grid.ofRows
private theorem box27686_3_gram308_run0_eq : (box27686_3_gram307_left.bind (run row27686Orientation.signs 9 0x987387a19871974087a3a341437143707031)) = box27686_3_gram308_run0 := by decide +kernel

private theorem box27686_3_gram308_run : box27686_3_gram307_left.bind (run row27686Orientation.signs 9 0x987387a19871974087a3a341437143707031) = box27686_3_gram308_run0 :=
  box27686_3_gram308_run0_eq

def box27686_3_gram308 : Tree 12 := .close 9 0x987387a19871974087a3a341437143707031
private theorem box27686_3_gram308_checked : box27686_3_gram308.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram307_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram308_run (by decide +kernel)

private def box27686_3_gram309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram307_right.bind (run row27686Orientation.signs 7 0x90839873807387a1974087a3a371))).map Grid.toRows)
private def box27686_3_gram309_run0 : Option (Grid 12) := box27686_3_gram309_run0Rows.map Grid.ofRows
private theorem box27686_3_gram309_run0_eq : (box27686_3_gram307_right.bind (run row27686Orientation.signs 7 0x90839873807387a1974087a3a371)) = box27686_3_gram309_run0 := by decide +kernel

private theorem box27686_3_gram309_run : box27686_3_gram307_right.bind (run row27686Orientation.signs 7 0x90839873807387a1974087a3a371) = box27686_3_gram309_run0 :=
  box27686_3_gram309_run0_eq

def box27686_3_gram309 : Tree 12 := .close 7 0x90839873807387a1974087a3a371
private theorem box27686_3_gram309_checked : box27686_3_gram309.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram307_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram309_run (by decide +kernel)

def box27686_3_gram307 : Tree 12 := .split 1 0xa341 3 7 (22773149462196) box27686_3_gram308 box27686_3_gram309
private theorem box27686_3_gram307_checked : box27686_3_gram307.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram306_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram307_run box27686_3_gram307_left_eq box27686_3_gram307_right_eq box27686_3_gram308_checked box27686_3_gram309_checked

private def box27686_3_gram310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram306_right.bind (run row27686Orientation.signs 10 0x987387a19871974087a3a3414371435154a1a471))).map Grid.toRows)
private def box27686_3_gram310_run0 : Option (Grid 12) := box27686_3_gram310_run0Rows.map Grid.ofRows
private theorem box27686_3_gram310_run0_eq : (box27686_3_gram306_right.bind (run row27686Orientation.signs 10 0x987387a19871974087a3a3414371435154a1a471)) = box27686_3_gram310_run0 := by decide +kernel

private theorem box27686_3_gram310_run : box27686_3_gram306_right.bind (run row27686Orientation.signs 10 0x987387a19871974087a3a3414371435154a1a471) = box27686_3_gram310_run0 :=
  box27686_3_gram310_run0_eq

def box27686_3_gram310 : Tree 12 := .close 10 0x987387a19871974087a3a3414371435154a1a471
private theorem box27686_3_gram310_checked : box27686_3_gram310.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram306_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram310_run (by decide +kernel)

def box27686_3_gram306 : Tree 12 := .split 4 0x9173a47197417031 1 10 (38880622799189) box27686_3_gram307 box27686_3_gram310
private theorem box27686_3_gram306_checked : box27686_3_gram306.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram302_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram306_run box27686_3_gram306_left_eq box27686_3_gram306_right_eq box27686_3_gram307_checked box27686_3_gram310_checked

def box27686_3_gram302 : Tree 12 := .split 0 0x0 1 7 (-133535555458156) box27686_3_gram303 box27686_3_gram306
private theorem box27686_3_gram302_checked : box27686_3_gram302.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram301_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram302_run box27686_3_gram302_left_eq box27686_3_gram302_right_eq box27686_3_gram303_checked box27686_3_gram306_checked

private def box27686_3_gram311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram301_right.bind (run row27686Orientation.signs 7 0x3210213032109741213091733271))).map Grid.toRows)
private def box27686_3_gram311_run0 : Option (Grid 12) := box27686_3_gram311_run0Rows.map Grid.ofRows
private theorem box27686_3_gram311_run0_eq : (box27686_3_gram301_right.bind (run row27686Orientation.signs 7 0x3210213032109741213091733271)) = box27686_3_gram311_run0 := by decide +kernel

private theorem box27686_3_gram311_run : box27686_3_gram301_right.bind (run row27686Orientation.signs 7 0x3210213032109741213091733271) = box27686_3_gram311_run0 :=
  box27686_3_gram311_run0_eq

private def box27686_3_gram311_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram311_run0 0 0 1 7 (-133535555458156) false).map Grid.toRows)
private def box27686_3_gram311_left : Option (Grid 12) := box27686_3_gram311_leftRows.map Grid.ofRows
private theorem box27686_3_gram311_left_eq : splitChild? row27686Orientation.signs box27686_3_gram311_run0 0 0 1 7 (-133535555458156) false = box27686_3_gram311_left := by decide +kernel

private def box27686_3_gram311_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram311_run0 0 0 1 7 (-133535555458156) true).map Grid.toRows)
private def box27686_3_gram311_right : Option (Grid 12) := box27686_3_gram311_rightRows.map Grid.ofRows
private theorem box27686_3_gram311_right_eq : splitChild? row27686Orientation.signs box27686_3_gram311_run0 0 0 1 7 (-133535555458156) true = box27686_3_gram311_right := by decide +kernel

private def box27686_3_gram312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram311_left.bind (run row27686Orientation.signs 12 0x73a88793a372a27187909870974032102173807332717031))).map Grid.toRows)
private def box27686_3_gram312_run0 : Option (Grid 12) := box27686_3_gram312_run0Rows.map Grid.ofRows
private theorem box27686_3_gram312_run0_eq : (box27686_3_gram311_left.bind (run row27686Orientation.signs 12 0x73a88793a372a27187909870974032102173807332717031)) = box27686_3_gram312_run0 := by decide +kernel

private theorem box27686_3_gram312_run : box27686_3_gram311_left.bind (run row27686Orientation.signs 12 0x73a88793a372a27187909870974032102173807332717031) = box27686_3_gram312_run0 :=
  box27686_3_gram312_run0_eq

def box27686_3_gram312 : Tree 12 := .close 12 0x73a88793a372a27187909870974032102173807332717031
private theorem box27686_3_gram312_checked : box27686_3_gram312.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram311_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram312_run (by decide +kernel)

private def box27686_3_gram313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram311_right.bind (run row27686Orientation.signs 1 0x5471))).map Grid.toRows)
private def box27686_3_gram313_run0 : Option (Grid 12) := box27686_3_gram313_run0Rows.map Grid.ofRows
private theorem box27686_3_gram313_run0_eq : (box27686_3_gram311_right.bind (run row27686Orientation.signs 1 0x5471)) = box27686_3_gram313_run0 := by decide +kernel

private theorem box27686_3_gram313_run : box27686_3_gram311_right.bind (run row27686Orientation.signs 1 0x5471) = box27686_3_gram313_run0 :=
  box27686_3_gram313_run0_eq

private def box27686_3_gram313_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram313_run0 0 0 1 10 (38880622799189) false).map Grid.toRows)
private def box27686_3_gram313_left : Option (Grid 12) := box27686_3_gram313_leftRows.map Grid.ofRows
private theorem box27686_3_gram313_left_eq : splitChild? row27686Orientation.signs box27686_3_gram313_run0 0 0 1 10 (38880622799189) false = box27686_3_gram313_left := by decide +kernel

private def box27686_3_gram313_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram313_run0 0 0 1 10 (38880622799189) true).map Grid.toRows)
private def box27686_3_gram313_right : Option (Grid 12) := box27686_3_gram313_rightRows.map Grid.ofRows
private theorem box27686_3_gram313_right_eq : splitChild? row27686Orientation.signs box27686_3_gram313_run0 0 0 1 10 (38880622799189) true = box27686_3_gram313_right := by decide +kernel

private def box27686_3_gram314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram313_left.bind (run row27686Orientation.signs 4 0x85a175a154a1a471))).map Grid.toRows)
private def box27686_3_gram314_run0 : Option (Grid 12) := box27686_3_gram314_run0Rows.map Grid.ofRows
private theorem box27686_3_gram314_run0_eq : (box27686_3_gram313_left.bind (run row27686Orientation.signs 4 0x85a175a154a1a471)) = box27686_3_gram314_run0 := by decide +kernel

private theorem box27686_3_gram314_run : box27686_3_gram313_left.bind (run row27686Orientation.signs 4 0x85a175a154a1a471) = box27686_3_gram314_run0 :=
  box27686_3_gram314_run0_eq

private def box27686_3_gram314_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram314_run0 0 0 3 7 (47006963527554) false).map Grid.toRows)
private def box27686_3_gram314_left : Option (Grid 12) := box27686_3_gram314_leftRows.map Grid.ofRows
private theorem box27686_3_gram314_left_eq : splitChild? row27686Orientation.signs box27686_3_gram314_run0 0 0 3 7 (47006963527554) false = box27686_3_gram314_left := by decide +kernel

private def box27686_3_gram314_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram314_run0 0 0 3 7 (47006963527554) true).map Grid.toRows)
private def box27686_3_gram314_right : Option (Grid 12) := box27686_3_gram314_rightRows.map Grid.ofRows
private theorem box27686_3_gram314_right_eq : splitChild? row27686Orientation.signs box27686_3_gram314_run0 0 0 3 7 (47006963527554) true = box27686_3_gram314_right := by decide +kernel

private def box27686_3_gram315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram314_left.bind (run row27686Orientation.signs 9 0x90839873807387a1974087a3a371a3417031))).map Grid.toRows)
private def box27686_3_gram315_run0 : Option (Grid 12) := box27686_3_gram315_run0Rows.map Grid.ofRows
private theorem box27686_3_gram315_run0_eq : (box27686_3_gram314_left.bind (run row27686Orientation.signs 9 0x90839873807387a1974087a3a371a3417031)) = box27686_3_gram315_run0 := by decide +kernel

private theorem box27686_3_gram315_run : box27686_3_gram314_left.bind (run row27686Orientation.signs 9 0x90839873807387a1974087a3a371a3417031) = box27686_3_gram315_run0 :=
  box27686_3_gram315_run0_eq

def box27686_3_gram315 : Tree 12 := .close 9 0x90839873807387a1974087a3a371a3417031
private theorem box27686_3_gram315_checked : box27686_3_gram315.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram314_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram315_run (by decide +kernel)

private def box27686_3_gram316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram314_right.bind (run row27686Orientation.signs 22 0x8490984098308073873284a182a1a271a2512130321084a58493852121303210827352732173437132717031))).map Grid.toRows)
private def box27686_3_gram316_run0 : Option (Grid 12) := box27686_3_gram316_run0Rows.map Grid.ofRows
private theorem box27686_3_gram316_run0_eq : (box27686_3_gram314_right.bind (run row27686Orientation.signs 22 0x8490984098308073873284a182a1a271a2512130321084a58493852121303210827352732173437132717031)) = box27686_3_gram316_run0 := by decide +kernel

private theorem box27686_3_gram316_run : box27686_3_gram314_right.bind (run row27686Orientation.signs 22 0x8490984098308073873284a182a1a271a2512130321084a58493852121303210827352732173437132717031) = box27686_3_gram316_run0 :=
  box27686_3_gram316_run0_eq

def box27686_3_gram316 : Tree 12 := .close 22 0x8490984098308073873284a182a1a271a2512130321084a58493852121303210827352732173437132717031
private theorem box27686_3_gram316_checked : box27686_3_gram316.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram314_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram316_run (by decide +kernel)

def box27686_3_gram314 : Tree 12 := .split 4 0x85a175a154a1a471 3 7 (47006963527554) box27686_3_gram315 box27686_3_gram316
private theorem box27686_3_gram314_checked : box27686_3_gram314.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram313_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram314_run box27686_3_gram314_left_eq box27686_3_gram314_right_eq box27686_3_gram315_checked box27686_3_gram316_checked

private def box27686_3_gram317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram313_right.bind (run row27686Orientation.signs 4 0xa341435154a1a471))).map Grid.toRows)
private def box27686_3_gram317_run0 : Option (Grid 12) := box27686_3_gram317_run0Rows.map Grid.ofRows
private theorem box27686_3_gram317_run0_eq : (box27686_3_gram313_right.bind (run row27686Orientation.signs 4 0xa341435154a1a471)) = box27686_3_gram317_run0 := by decide +kernel

private theorem box27686_3_gram317_run : box27686_3_gram313_right.bind (run row27686Orientation.signs 4 0xa341435154a1a471) = box27686_3_gram317_run0 :=
  box27686_3_gram317_run0_eq

private def box27686_3_gram317_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram317_run0 0 0 3 7 (47006963527554) false).map Grid.toRows)
private def box27686_3_gram317_left : Option (Grid 12) := box27686_3_gram317_leftRows.map Grid.ofRows
private theorem box27686_3_gram317_left_eq : splitChild? row27686Orientation.signs box27686_3_gram317_run0 0 0 3 7 (47006963527554) false = box27686_3_gram317_left := by decide +kernel

private def box27686_3_gram317_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram317_run0 0 0 3 7 (47006963527554) true).map Grid.toRows)
private def box27686_3_gram317_right : Option (Grid 12) := box27686_3_gram317_rightRows.map Grid.ofRows
private theorem box27686_3_gram317_right_eq : splitChild? row27686Orientation.signs box27686_3_gram317_run0 0 0 3 7 (47006963527554) true = box27686_3_gram317_right := by decide +kernel

private def box27686_3_gram318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram317_left.bind (run row27686Orientation.signs 8 0x90839873807387a1974087a3a3717031))).map Grid.toRows)
private def box27686_3_gram318_run0 : Option (Grid 12) := box27686_3_gram318_run0Rows.map Grid.ofRows
private theorem box27686_3_gram318_run0_eq : (box27686_3_gram317_left.bind (run row27686Orientation.signs 8 0x90839873807387a1974087a3a3717031)) = box27686_3_gram318_run0 := by decide +kernel

private theorem box27686_3_gram318_run : box27686_3_gram317_left.bind (run row27686Orientation.signs 8 0x90839873807387a1974087a3a3717031) = box27686_3_gram318_run0 :=
  box27686_3_gram318_run0_eq

def box27686_3_gram318 : Tree 12 := .close 8 0x90839873807387a1974087a3a3717031
private theorem box27686_3_gram318_checked : box27686_3_gram318.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram317_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram318_run (by decide +kernel)

private def box27686_3_gram319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram317_right.bind (run row27686Orientation.signs 8 0x90839873807387a1974087a3a3717031))).map Grid.toRows)
private def box27686_3_gram319_run0 : Option (Grid 12) := box27686_3_gram319_run0Rows.map Grid.ofRows
private theorem box27686_3_gram319_run0_eq : (box27686_3_gram317_right.bind (run row27686Orientation.signs 8 0x90839873807387a1974087a3a3717031)) = box27686_3_gram319_run0 := by decide +kernel

private theorem box27686_3_gram319_run : box27686_3_gram317_right.bind (run row27686Orientation.signs 8 0x90839873807387a1974087a3a3717031) = box27686_3_gram319_run0 :=
  box27686_3_gram319_run0_eq

def box27686_3_gram319 : Tree 12 := .close 8 0x90839873807387a1974087a3a3717031
private theorem box27686_3_gram319_checked : box27686_3_gram319.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram317_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram319_run (by decide +kernel)

def box27686_3_gram317 : Tree 12 := .split 4 0xa341435154a1a471 3 7 (47006963527554) box27686_3_gram318 box27686_3_gram319
private theorem box27686_3_gram317_checked : box27686_3_gram317.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram313_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram317_run box27686_3_gram317_left_eq box27686_3_gram317_right_eq box27686_3_gram318_checked box27686_3_gram319_checked

def box27686_3_gram313 : Tree 12 := .split 1 0x5471 1 10 (38880622799189) box27686_3_gram314 box27686_3_gram317
private theorem box27686_3_gram313_checked : box27686_3_gram313.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram311_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram313_run box27686_3_gram313_left_eq box27686_3_gram313_right_eq box27686_3_gram314_checked box27686_3_gram317_checked

def box27686_3_gram311 : Tree 12 := .split 7 0x3210213032109741213091733271 1 7 (-133535555458156) box27686_3_gram312 box27686_3_gram313
private theorem box27686_3_gram311_checked : box27686_3_gram311.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram301_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram311_run box27686_3_gram311_left_eq box27686_3_gram311_right_eq box27686_3_gram312_checked box27686_3_gram313_checked

def box27686_3_gram301 : Tree 12 := .split 0 0x0 3 7 (34890056494875) box27686_3_gram302 box27686_3_gram311
private theorem box27686_3_gram301_checked : box27686_3_gram301.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram300_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram301_run box27686_3_gram301_left_eq box27686_3_gram301_right_eq box27686_3_gram302_checked box27686_3_gram311_checked

private def box27686_3_gram320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram300_right.bind (run row27686Orientation.signs 2 0xa941a471))).map Grid.toRows)
private def box27686_3_gram320_run0 : Option (Grid 12) := box27686_3_gram320_run0Rows.map Grid.ofRows
private theorem box27686_3_gram320_run0_eq : (box27686_3_gram300_right.bind (run row27686Orientation.signs 2 0xa941a471)) = box27686_3_gram320_run0 := by decide +kernel

private theorem box27686_3_gram320_run : box27686_3_gram300_right.bind (run row27686Orientation.signs 2 0xa941a471) = box27686_3_gram320_run0 :=
  box27686_3_gram320_run0_eq

private def box27686_3_gram320_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram320_run0 0 0 3 7 (34890056494875) false).map Grid.toRows)
private def box27686_3_gram320_left : Option (Grid 12) := box27686_3_gram320_leftRows.map Grid.ofRows
private theorem box27686_3_gram320_left_eq : splitChild? row27686Orientation.signs box27686_3_gram320_run0 0 0 3 7 (34890056494875) false = box27686_3_gram320_left := by decide +kernel

private def box27686_3_gram320_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram320_run0 0 0 3 7 (34890056494875) true).map Grid.toRows)
private def box27686_3_gram320_right : Option (Grid 12) := box27686_3_gram320_rightRows.map Grid.ofRows
private theorem box27686_3_gram320_right_eq : splitChild? row27686Orientation.signs box27686_3_gram320_run0 0 0 3 7 (34890056494875) true = box27686_3_gram320_right := by decide +kernel

private theorem box27686_3_gram321_run : box27686_3_gram320_left.bind (run row27686Orientation.signs 0 0x0) = box27686_3_gram320_left :=
  run_from_zero row27686Orientation.signs 0 box27686_3_gram320_left

private def box27686_3_gram321_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram320_left 0 0 1 7 (-133535555458156) false).map Grid.toRows)
private def box27686_3_gram321_left : Option (Grid 12) := box27686_3_gram321_leftRows.map Grid.ofRows
private theorem box27686_3_gram321_left_eq : splitChild? row27686Orientation.signs box27686_3_gram320_left 0 0 1 7 (-133535555458156) false = box27686_3_gram321_left := by decide +kernel

private def box27686_3_gram321_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram320_left 0 0 1 7 (-133535555458156) true).map Grid.toRows)
private def box27686_3_gram321_right : Option (Grid 12) := box27686_3_gram321_rightRows.map Grid.ofRows
private theorem box27686_3_gram321_right_eq : splitChild? row27686Orientation.signs box27686_3_gram320_left 0 0 1 7 (-133535555458156) true = box27686_3_gram321_right := by decide +kernel

private def box27686_3_gram322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram321_left.bind (run row27686Orientation.signs 10 0x97409073403197409073437143709740a4717031))).map Grid.toRows)
private def box27686_3_gram322_run0 : Option (Grid 12) := box27686_3_gram322_run0Rows.map Grid.ofRows
private theorem box27686_3_gram322_run0_eq : (box27686_3_gram321_left.bind (run row27686Orientation.signs 10 0x97409073403197409073437143709740a4717031)) = box27686_3_gram322_run0 := by decide +kernel

private theorem box27686_3_gram322_run : box27686_3_gram321_left.bind (run row27686Orientation.signs 10 0x97409073403197409073437143709740a4717031) = box27686_3_gram322_run0 :=
  box27686_3_gram322_run0_eq

private def box27686_3_gram322_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram322_run0 0 0 1 10 (86208089128671) false).map Grid.toRows)
private def box27686_3_gram322_left : Option (Grid 12) := box27686_3_gram322_leftRows.map Grid.ofRows
private theorem box27686_3_gram322_left_eq : splitChild? row27686Orientation.signs box27686_3_gram322_run0 0 0 1 10 (86208089128671) false = box27686_3_gram322_left := by decide +kernel

private def box27686_3_gram322_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram322_run0 0 0 1 10 (86208089128671) true).map Grid.toRows)
private def box27686_3_gram322_right : Option (Grid 12) := box27686_3_gram322_rightRows.map Grid.ofRows
private theorem box27686_3_gram322_right_eq : splitChild? row27686Orientation.signs box27686_3_gram322_run0 0 0 1 10 (86208089128671) true = box27686_3_gram322_right := by decide +kernel

private def box27686_3_gram323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram322_left.bind (run row27686Orientation.signs 5 0x987387a1987087a3a341))).map Grid.toRows)
private def box27686_3_gram323_run0 : Option (Grid 12) := box27686_3_gram323_run0Rows.map Grid.ofRows
private theorem box27686_3_gram323_run0_eq : (box27686_3_gram322_left.bind (run row27686Orientation.signs 5 0x987387a1987087a3a341)) = box27686_3_gram323_run0 := by decide +kernel

private theorem box27686_3_gram323_run : box27686_3_gram322_left.bind (run row27686Orientation.signs 5 0x987387a1987087a3a341) = box27686_3_gram323_run0 :=
  box27686_3_gram323_run0_eq

def box27686_3_gram323 : Tree 12 := .close 5 0x987387a1987087a3a341
private theorem box27686_3_gram323_checked : box27686_3_gram323.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram322_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram323_run (by decide +kernel)

private def box27686_3_gram324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram322_right.bind (run row27686Orientation.signs 14 0xa09790a4a094a9839870a9408073a05187a3a073507375a1a471a341))).map Grid.toRows)
private def box27686_3_gram324_run0 : Option (Grid 12) := box27686_3_gram324_run0Rows.map Grid.ofRows
private theorem box27686_3_gram324_run0_eq : (box27686_3_gram322_right.bind (run row27686Orientation.signs 14 0xa09790a4a094a9839870a9408073a05187a3a073507375a1a471a341)) = box27686_3_gram324_run0 := by decide +kernel

private theorem box27686_3_gram324_run : box27686_3_gram322_right.bind (run row27686Orientation.signs 14 0xa09790a4a094a9839870a9408073a05187a3a073507375a1a471a341) = box27686_3_gram324_run0 :=
  box27686_3_gram324_run0_eq

def box27686_3_gram324 : Tree 12 := .close 14 0xa09790a4a094a9839870a9408073a05187a3a073507375a1a471a341
private theorem box27686_3_gram324_checked : box27686_3_gram324.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram322_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram324_run (by decide +kernel)

def box27686_3_gram322 : Tree 12 := .split 10 0x97409073403197409073437143709740a4717031 1 10 (86208089128671) box27686_3_gram323 box27686_3_gram324
private theorem box27686_3_gram322_checked : box27686_3_gram322.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram321_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram322_run box27686_3_gram322_left_eq box27686_3_gram322_right_eq box27686_3_gram323_checked box27686_3_gram324_checked

private def box27686_3_gram325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram321_right.bind (run row27686Orientation.signs 9 0x9173974040314371435154a1a47197417031))).map Grid.toRows)
private def box27686_3_gram325_run0 : Option (Grid 12) := box27686_3_gram325_run0Rows.map Grid.ofRows
private theorem box27686_3_gram325_run0_eq : (box27686_3_gram321_right.bind (run row27686Orientation.signs 9 0x9173974040314371435154a1a47197417031)) = box27686_3_gram325_run0 := by decide +kernel

private theorem box27686_3_gram325_run : box27686_3_gram321_right.bind (run row27686Orientation.signs 9 0x9173974040314371435154a1a47197417031) = box27686_3_gram325_run0 :=
  box27686_3_gram325_run0_eq

private def box27686_3_gram325_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram325_run0 0 0 1 10 (86208089128671) false).map Grid.toRows)
private def box27686_3_gram325_left : Option (Grid 12) := box27686_3_gram325_leftRows.map Grid.ofRows
private theorem box27686_3_gram325_left_eq : splitChild? row27686Orientation.signs box27686_3_gram325_run0 0 0 1 10 (86208089128671) false = box27686_3_gram325_left := by decide +kernel

private def box27686_3_gram325_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram325_run0 0 0 1 10 (86208089128671) true).map Grid.toRows)
private def box27686_3_gram325_right : Option (Grid 12) := box27686_3_gram325_rightRows.map Grid.ofRows
private theorem box27686_3_gram325_right_eq : splitChild? row27686Orientation.signs box27686_3_gram325_run0 0 0 1 10 (86208089128671) true = box27686_3_gram325_right := by decide +kernel

private def box27686_3_gram326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram325_left.bind (run row27686Orientation.signs 6 0x90839873807387a187a3a341))).map Grid.toRows)
private def box27686_3_gram326_run0 : Option (Grid 12) := box27686_3_gram326_run0Rows.map Grid.ofRows
private theorem box27686_3_gram326_run0_eq : (box27686_3_gram325_left.bind (run row27686Orientation.signs 6 0x90839873807387a187a3a341)) = box27686_3_gram326_run0 := by decide +kernel

private theorem box27686_3_gram326_run : box27686_3_gram325_left.bind (run row27686Orientation.signs 6 0x90839873807387a187a3a341) = box27686_3_gram326_run0 :=
  box27686_3_gram326_run0_eq

def box27686_3_gram326 : Tree 12 := .close 6 0x90839873807387a187a3a341
private theorem box27686_3_gram326_checked : box27686_3_gram326.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram325_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram326_run (by decide +kernel)

private def box27686_3_gram327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram325_right.bind (run row27686Orientation.signs 13 0x90a8a983807387a19871a94087a3a051a341a041507375a1a471))).map Grid.toRows)
private def box27686_3_gram327_run0 : Option (Grid 12) := box27686_3_gram327_run0Rows.map Grid.ofRows
private theorem box27686_3_gram327_run0_eq : (box27686_3_gram325_right.bind (run row27686Orientation.signs 13 0x90a8a983807387a19871a94087a3a051a341a041507375a1a471)) = box27686_3_gram327_run0 := by decide +kernel

private theorem box27686_3_gram327_run : box27686_3_gram325_right.bind (run row27686Orientation.signs 13 0x90a8a983807387a19871a94087a3a051a341a041507375a1a471) = box27686_3_gram327_run0 :=
  box27686_3_gram327_run0_eq

def box27686_3_gram327 : Tree 12 := .close 13 0x90a8a983807387a19871a94087a3a051a341a041507375a1a471
private theorem box27686_3_gram327_checked : box27686_3_gram327.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram325_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram327_run (by decide +kernel)

def box27686_3_gram325 : Tree 12 := .split 9 0x9173974040314371435154a1a47197417031 1 10 (86208089128671) box27686_3_gram326 box27686_3_gram327
private theorem box27686_3_gram325_checked : box27686_3_gram325.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram321_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram325_run box27686_3_gram325_left_eq box27686_3_gram325_right_eq box27686_3_gram326_checked box27686_3_gram327_checked

def box27686_3_gram321 : Tree 12 := .split 0 0x0 1 7 (-133535555458156) box27686_3_gram322 box27686_3_gram325
private theorem box27686_3_gram321_checked : box27686_3_gram321.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram320_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram321_run box27686_3_gram321_left_eq box27686_3_gram321_right_eq box27686_3_gram322_checked box27686_3_gram325_checked

private def box27686_3_gram328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram320_right.bind (run row27686Orientation.signs 4 0x3210974121303271))).map Grid.toRows)
private def box27686_3_gram328_run0 : Option (Grid 12) := box27686_3_gram328_run0Rows.map Grid.ofRows
private theorem box27686_3_gram328_run0_eq : (box27686_3_gram320_right.bind (run row27686Orientation.signs 4 0x3210974121303271)) = box27686_3_gram328_run0 := by decide +kernel

private theorem box27686_3_gram328_run : box27686_3_gram320_right.bind (run row27686Orientation.signs 4 0x3210974121303271) = box27686_3_gram328_run0 :=
  box27686_3_gram328_run0_eq

private def box27686_3_gram328_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram328_run0 0 0 1 7 (-133535555458156) false).map Grid.toRows)
private def box27686_3_gram328_left : Option (Grid 12) := box27686_3_gram328_leftRows.map Grid.ofRows
private theorem box27686_3_gram328_left_eq : splitChild? row27686Orientation.signs box27686_3_gram328_run0 0 0 1 7 (-133535555458156) false = box27686_3_gram328_left := by decide +kernel

private def box27686_3_gram328_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram328_run0 0 0 1 7 (-133535555458156) true).map Grid.toRows)
private def box27686_3_gram328_right : Option (Grid 12) := box27686_3_gram328_rightRows.map Grid.ofRows
private theorem box27686_3_gram328_right_eq : splitChild? row27686Orientation.signs box27686_3_gram328_run0 0 0 1 7 (-133535555458156) true = box27686_3_gram328_right := by decide +kernel

private def box27686_3_gram329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram328_left.bind (run row27686Orientation.signs 32 0x10a550a4a094a0848493a983907380734372703243713271a34170314031a321732187a0a490987097402130321073a8a0978793a983a273a073907343727032a27142314031a3219870a9409740213032108793a27390735471a271a051a3419870437097402130321084a721738073507375a1a4714371327187317031))).map Grid.toRows)
private def box27686_3_gram329_run0 : Option (Grid 12) := box27686_3_gram329_run0Rows.map Grid.ofRows
private theorem box27686_3_gram329_run0_eq : (box27686_3_gram328_left.bind (run row27686Orientation.signs 32 0x10a550a4a094a0848493a983907380734372703243713271a34170314031a321732187a0a490987097402130321073a8a0978793a983a273a073907343727032a27142314031a3219870a9409740213032108793a27390735471a271a051a3419870437097402130321084a721738073507375a1a4714371327187317031)) = box27686_3_gram329_run0 := by decide +kernel

private def box27686_3_gram329_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram329_run0.bind (run row27686Orientation.signs 31 0x10a550a4a094a0848493a983907380734372703243713271a34170314031a321732187a0a490987097402130321073a8a0978793a983a273a07390734372))).map Grid.toRows)
private def box27686_3_gram329_run32 : Option (Grid 12) := box27686_3_gram329_run32Rows.map Grid.ofRows
private theorem box27686_3_gram329_run32_eq : (box27686_3_gram329_run0.bind (run row27686Orientation.signs 31 0x10a550a4a094a0848493a983907380734372703243713271a34170314031a321732187a0a490987097402130321073a8a0978793a983a273a07390734372)) = box27686_3_gram329_run32 := by decide +kernel

private theorem box27686_3_gram329_run : box27686_3_gram328_left.bind (run row27686Orientation.signs 63 0x10a550a4a094a0848493a983907380734372703243713271a34170314031a321732187a0a490987097402130321073a8a0978793a983a273a073907343727032a27142314031a3219870a9409740213032108793a27390735471a271a051a3419870437097402130321084a721738073507375a1a4714371327187317031) = box27686_3_gram329_run32 :=
  run_from_eq row27686Orientation.signs 32 31 0x10a550a4a094a0848493a983907380734372703243713271a34170314031a321732187a0a490987097402130321073a8a0978793a983a273a073907343727032a27142314031a3219870a9409740213032108793a27390735471a271a051a3419870437097402130321084a721738073507375a1a4714371327187317031 box27686_3_gram329_run0_eq (box27686_3_gram329_run32_eq)

def box27686_3_gram329 : Tree 12 := .close 63 0x10a550a4a094a0848493a983907380734372703243713271a34170314031a321732187a0a490987097402130321073a8a0978793a983a273a073907343727032a27142314031a3219870a9409740213032108793a27390735471a271a051a3419870437097402130321084a721738073507375a1a4714371327187317031
private theorem box27686_3_gram329_checked : box27686_3_gram329.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram328_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram329_run (by decide +kernel)

private def box27686_3_gram330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram328_right.bind (run row27686Orientation.signs 8 0x9740403143714351547175a1a4717031))).map Grid.toRows)
private def box27686_3_gram330_run0 : Option (Grid 12) := box27686_3_gram330_run0Rows.map Grid.ofRows
private theorem box27686_3_gram330_run0_eq : (box27686_3_gram328_right.bind (run row27686Orientation.signs 8 0x9740403143714351547175a1a4717031)) = box27686_3_gram330_run0 := by decide +kernel

private theorem box27686_3_gram330_run : box27686_3_gram328_right.bind (run row27686Orientation.signs 8 0x9740403143714351547175a1a4717031) = box27686_3_gram330_run0 :=
  box27686_3_gram330_run0_eq

private def box27686_3_gram330_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram330_run0 0 0 1 10 (86208089128671) false).map Grid.toRows)
private def box27686_3_gram330_left : Option (Grid 12) := box27686_3_gram330_leftRows.map Grid.ofRows
private theorem box27686_3_gram330_left_eq : splitChild? row27686Orientation.signs box27686_3_gram330_run0 0 0 1 10 (86208089128671) false = box27686_3_gram330_left := by decide +kernel

private def box27686_3_gram330_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram330_run0 0 0 1 10 (86208089128671) true).map Grid.toRows)
private def box27686_3_gram330_right : Option (Grid 12) := box27686_3_gram330_rightRows.map Grid.ofRows
private theorem box27686_3_gram330_right_eq : splitChild? row27686Orientation.signs box27686_3_gram330_run0 0 0 1 10 (86208089128671) true = box27686_3_gram330_right := by decide +kernel

private def box27686_3_gram331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram330_left.bind (run row27686Orientation.signs 6 0x90839873807387a187a3a341))).map Grid.toRows)
private def box27686_3_gram331_run0 : Option (Grid 12) := box27686_3_gram331_run0Rows.map Grid.ofRows
private theorem box27686_3_gram331_run0_eq : (box27686_3_gram330_left.bind (run row27686Orientation.signs 6 0x90839873807387a187a3a341)) = box27686_3_gram331_run0 := by decide +kernel

private theorem box27686_3_gram331_run : box27686_3_gram330_left.bind (run row27686Orientation.signs 6 0x90839873807387a187a3a341) = box27686_3_gram331_run0 :=
  box27686_3_gram331_run0_eq

def box27686_3_gram331 : Tree 12 := .close 6 0x90839873807387a187a3a341
private theorem box27686_3_gram331_checked : box27686_3_gram331.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram330_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram331_run (by decide +kernel)

private def box27686_3_gram332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram330_right.bind (run row27686Orientation.signs 21 0xa983a34198a0a490984084a58493a9838573879098708073a94087a3a073a051a341507375a154a1a471))).map Grid.toRows)
private def box27686_3_gram332_run0 : Option (Grid 12) := box27686_3_gram332_run0Rows.map Grid.ofRows
private theorem box27686_3_gram332_run0_eq : (box27686_3_gram330_right.bind (run row27686Orientation.signs 21 0xa983a34198a0a490984084a58493a9838573879098708073a94087a3a073a051a341507375a154a1a471)) = box27686_3_gram332_run0 := by decide +kernel

private theorem box27686_3_gram332_run : box27686_3_gram330_right.bind (run row27686Orientation.signs 21 0xa983a34198a0a490984084a58493a9838573879098708073a94087a3a073a051a341507375a154a1a471) = box27686_3_gram332_run0 :=
  box27686_3_gram332_run0_eq

def box27686_3_gram332 : Tree 12 := .close 21 0xa983a34198a0a490984084a58493a9838573879098708073a94087a3a073a051a341507375a154a1a471
private theorem box27686_3_gram332_checked : box27686_3_gram332.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram330_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram332_run (by decide +kernel)

def box27686_3_gram330 : Tree 12 := .split 8 0x9740403143714351547175a1a4717031 1 10 (86208089128671) box27686_3_gram331 box27686_3_gram332
private theorem box27686_3_gram330_checked : box27686_3_gram330.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram328_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram330_run box27686_3_gram330_left_eq box27686_3_gram330_right_eq box27686_3_gram331_checked box27686_3_gram332_checked

def box27686_3_gram328 : Tree 12 := .split 4 0x3210974121303271 1 7 (-133535555458156) box27686_3_gram329 box27686_3_gram330
private theorem box27686_3_gram328_checked : box27686_3_gram328.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram320_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram328_run box27686_3_gram328_left_eq box27686_3_gram328_right_eq box27686_3_gram329_checked box27686_3_gram330_checked

def box27686_3_gram320 : Tree 12 := .split 2 0xa941a471 3 7 (34890056494875) box27686_3_gram321 box27686_3_gram328
private theorem box27686_3_gram320_checked : box27686_3_gram320.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram300_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram320_run box27686_3_gram320_left_eq box27686_3_gram320_right_eq box27686_3_gram321_checked box27686_3_gram328_checked

def box27686_3_gram300 : Tree 12 := .split 0 0x0 1 10 (62544355963930) box27686_3_gram301 box27686_3_gram320
private theorem box27686_3_gram300_checked : box27686_3_gram300.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram298_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram300_run box27686_3_gram300_left_eq box27686_3_gram300_right_eq box27686_3_gram301_checked box27686_3_gram320_checked

def box27686_3_gram298 : Tree 12 := .split 0 0x0 1 7 (-157199288622897) box27686_3_gram299 box27686_3_gram300
private theorem box27686_3_gram298_checked : box27686_3_gram298.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram297_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram298_run box27686_3_gram298_left_eq box27686_3_gram298_right_eq box27686_3_gram299_checked box27686_3_gram300_checked

private def box27686_3_gram333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram297_right.bind (run row27686Orientation.signs 23 0x21308273917380737132873192317031732150213210713221303210213032102130321092308230213032719731))).map Grid.toRows)
private def box27686_3_gram333_run0 : Option (Grid 12) := box27686_3_gram333_run0Rows.map Grid.ofRows
private theorem box27686_3_gram333_run0_eq : (box27686_3_gram297_right.bind (run row27686Orientation.signs 23 0x21308273917380737132873192317031732150213210713221303210213032102130321092308230213032719731)) = box27686_3_gram333_run0 := by decide +kernel

private theorem box27686_3_gram333_run : box27686_3_gram297_right.bind (run row27686Orientation.signs 23 0x21308273917380737132873192317031732150213210713221303210213032102130321092308230213032719731) = box27686_3_gram333_run0 :=
  box27686_3_gram333_run0_eq

private def box27686_3_gram333_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram333_run0 0 0 1 10 (62544355963930) false).map Grid.toRows)
private def box27686_3_gram333_left : Option (Grid 12) := box27686_3_gram333_leftRows.map Grid.ofRows
private theorem box27686_3_gram333_left_eq : splitChild? row27686Orientation.signs box27686_3_gram333_run0 0 0 1 10 (62544355963930) false = box27686_3_gram333_left := by decide +kernel

private def box27686_3_gram333_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram333_run0 0 0 1 10 (62544355963930) true).map Grid.toRows)
private def box27686_3_gram333_right : Option (Grid 12) := box27686_3_gram333_rightRows.map Grid.ofRows
private theorem box27686_3_gram333_right_eq : splitChild? row27686Orientation.signs box27686_3_gram333_run0 0 0 1 10 (62544355963930) true = box27686_3_gram333_right := by decide +kernel

private def box27686_3_gram334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram333_left.bind (run row27686Orientation.signs 19 0x917497a391a3a98373a2a382a372a15252a1a281a941982182a7a28782a1a281a471a271a251))).map Grid.toRows)
private def box27686_3_gram334_run0 : Option (Grid 12) := box27686_3_gram334_run0Rows.map Grid.ofRows
private theorem box27686_3_gram334_run0_eq : (box27686_3_gram333_left.bind (run row27686Orientation.signs 19 0x917497a391a3a98373a2a382a372a15252a1a281a941982182a7a28782a1a281a471a271a251)) = box27686_3_gram334_run0 := by decide +kernel

private theorem box27686_3_gram334_run : box27686_3_gram333_left.bind (run row27686Orientation.signs 19 0x917497a391a3a98373a2a382a372a15252a1a281a941982182a7a28782a1a281a471a271a251) = box27686_3_gram334_run0 :=
  box27686_3_gram334_run0_eq

def box27686_3_gram334 : Tree 12 := .close 19 0x917497a391a3a98373a2a382a372a15252a1a281a941982182a7a28782a1a281a471a271a251
private theorem box27686_3_gram334_checked : box27686_3_gram334.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram333_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram334_run (by decide +kernel)

private def box27686_3_gram335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram333_right.bind (run row27686Orientation.signs 8 0xa2714351a27354a1a381a47143719830))).map Grid.toRows)
private def box27686_3_gram335_run0 : Option (Grid 12) := box27686_3_gram335_run0Rows.map Grid.ofRows
private theorem box27686_3_gram335_run0_eq : (box27686_3_gram333_right.bind (run row27686Orientation.signs 8 0xa2714351a27354a1a381a47143719830)) = box27686_3_gram335_run0 := by decide +kernel

private theorem box27686_3_gram335_run : box27686_3_gram333_right.bind (run row27686Orientation.signs 8 0xa2714351a27354a1a381a47143719830) = box27686_3_gram335_run0 :=
  box27686_3_gram335_run0_eq

private def box27686_3_gram335_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram335_run0 0 0 1 10 (86208089128671) false).map Grid.toRows)
private def box27686_3_gram335_left : Option (Grid 12) := box27686_3_gram335_leftRows.map Grid.ofRows
private theorem box27686_3_gram335_left_eq : splitChild? row27686Orientation.signs box27686_3_gram335_run0 0 0 1 10 (86208089128671) false = box27686_3_gram335_left := by decide +kernel

private def box27686_3_gram335_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram335_run0 0 0 1 10 (86208089128671) true).map Grid.toRows)
private def box27686_3_gram335_right : Option (Grid 12) := box27686_3_gram335_rightRows.map Grid.ofRows
private theorem box27686_3_gram335_right_eq : splitChild? row27686Orientation.signs box27686_3_gram335_run0 0 0 1 10 (86208089128671) true = box27686_3_gram335_right := by decide +kernel

private def box27686_3_gram336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram335_left.bind (run row27686Orientation.signs 32 0x817287a182a1874184a0a4908490984084a787a38493a98382738073a321a4909870974087a3a983a273a073a3414031a321a2734351a941a34154a1a281a471a051a321))).map Grid.toRows)
private def box27686_3_gram336_run0 : Option (Grid 12) := box27686_3_gram336_run0Rows.map Grid.ofRows
private theorem box27686_3_gram336_run0_eq : (box27686_3_gram335_left.bind (run row27686Orientation.signs 32 0x817287a182a1874184a0a4908490984084a787a38493a98382738073a321a4909870974087a3a983a273a073a3414031a321a2734351a941a34154a1a281a471a051a321)) = box27686_3_gram336_run0 := by decide +kernel

private def box27686_3_gram336_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram336_run0.bind (run row27686Orientation.signs 2 0x817287a1))).map Grid.toRows)
private def box27686_3_gram336_run32 : Option (Grid 12) := box27686_3_gram336_run32Rows.map Grid.ofRows
private theorem box27686_3_gram336_run32_eq : (box27686_3_gram336_run0.bind (run row27686Orientation.signs 2 0x817287a1)) = box27686_3_gram336_run32 := by decide +kernel

private theorem box27686_3_gram336_run : box27686_3_gram335_left.bind (run row27686Orientation.signs 34 0x817287a182a1874184a0a4908490984084a787a38493a98382738073a321a4909870974087a3a983a273a073a3414031a321a2734351a941a34154a1a281a471a051a321) = box27686_3_gram336_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x817287a182a1874184a0a4908490984084a787a38493a98382738073a321a4909870974087a3a983a273a073a3414031a321a2734351a941a34154a1a281a471a051a321 box27686_3_gram336_run0_eq (box27686_3_gram336_run32_eq)

def box27686_3_gram336 : Tree 12 := .close 34 0x817287a182a1874184a0a4908490984084a787a38493a98382738073a321a4909870974087a3a983a273a073a3414031a321a2734351a941a34154a1a281a471a051a321
private theorem box27686_3_gram336_checked : box27686_3_gram336.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram335_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram336_run (by decide +kernel)

private def box27686_3_gram337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram335_right.bind (run row27686Orientation.signs 20 0xa094a98398a09830a983a0738073a051a341a32187a0a273a073507375a1a471a051a941a341a321))).map Grid.toRows)
private def box27686_3_gram337_run0 : Option (Grid 12) := box27686_3_gram337_run0Rows.map Grid.ofRows
private theorem box27686_3_gram337_run0_eq : (box27686_3_gram335_right.bind (run row27686Orientation.signs 20 0xa094a98398a09830a983a0738073a051a341a32187a0a273a073507375a1a471a051a941a341a321)) = box27686_3_gram337_run0 := by decide +kernel

private theorem box27686_3_gram337_run : box27686_3_gram335_right.bind (run row27686Orientation.signs 20 0xa094a98398a09830a983a0738073a051a341a32187a0a273a073507375a1a471a051a941a341a321) = box27686_3_gram337_run0 :=
  box27686_3_gram337_run0_eq

def box27686_3_gram337 : Tree 12 := .close 20 0xa094a98398a09830a983a0738073a051a341a32187a0a273a073507375a1a471a051a941a341a321
private theorem box27686_3_gram337_checked : box27686_3_gram337.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram335_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram337_run (by decide +kernel)

def box27686_3_gram335 : Tree 12 := .split 8 0xa2714351a27354a1a381a47143719830 1 10 (86208089128671) box27686_3_gram336 box27686_3_gram337
private theorem box27686_3_gram335_checked : box27686_3_gram335.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram333_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram335_run box27686_3_gram335_left_eq box27686_3_gram335_right_eq box27686_3_gram336_checked box27686_3_gram337_checked

def box27686_3_gram333 : Tree 12 := .split 23 0x21308273917380737132873192317031732150213210713221303210213032102130321092308230213032719731 1 10 (62544355963930) box27686_3_gram334 box27686_3_gram335
private theorem box27686_3_gram333_checked : box27686_3_gram333.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram297_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram333_run box27686_3_gram333_left_eq box27686_3_gram333_right_eq box27686_3_gram334_checked box27686_3_gram335_checked

def box27686_3_gram297 : Tree 12 := .split 0 0x0 3 7 (59123870560233) box27686_3_gram298 box27686_3_gram333
theorem box27686_3_gram297_checked : box27686_3_gram297.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram296_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram297_run box27686_3_gram297_left_eq box27686_3_gram297_right_eq box27686_3_gram298_checked box27686_3_gram333_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
