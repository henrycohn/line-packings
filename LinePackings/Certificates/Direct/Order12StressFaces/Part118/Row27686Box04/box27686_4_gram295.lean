module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box04.Bounds

/-! # Gram checks for row 27686 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_4_gram295_run : box27686_4_gram294_left.bind (run row27686Orientation.signs 0 0x0) = box27686_4_gram294_left :=
  run_from_zero row27686Orientation.signs 0 box27686_4_gram294_left

private def box27686_4_gram295_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram294_left 0 0 3 7 (59469459804884) false).map Grid.toRows)
private def box27686_4_gram295_left : Option (Grid 12) := box27686_4_gram295_leftRows.map Grid.ofRows
private theorem box27686_4_gram295_left_eq : splitChild? row27686Orientation.signs box27686_4_gram294_left 0 0 3 7 (59469459804884) false = box27686_4_gram295_left := by decide +kernel

private def box27686_4_gram295_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram294_left 0 0 3 7 (59469459804884) true).map Grid.toRows)
private def box27686_4_gram295_right : Option (Grid 12) := box27686_4_gram295_rightRows.map Grid.ofRows
private theorem box27686_4_gram295_right_eq : splitChild? row27686Orientation.signs box27686_4_gram294_left 0 0 3 7 (59469459804884) true = box27686_4_gram295_right := by decide +kernel

private theorem box27686_4_gram296_run : box27686_4_gram295_left.bind (run row27686Orientation.signs 0 0x0) = box27686_4_gram295_left :=
  run_from_zero row27686Orientation.signs 0 box27686_4_gram295_left

private def box27686_4_gram296_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram295_left 0 0 1 7 (-157471987160356) false).map Grid.toRows)
private def box27686_4_gram296_left : Option (Grid 12) := box27686_4_gram296_leftRows.map Grid.ofRows
private theorem box27686_4_gram296_left_eq : splitChild? row27686Orientation.signs box27686_4_gram295_left 0 0 1 7 (-157471987160356) false = box27686_4_gram296_left := by decide +kernel

private def box27686_4_gram296_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram295_left 0 0 1 7 (-157471987160356) true).map Grid.toRows)
private def box27686_4_gram296_right : Option (Grid 12) := box27686_4_gram296_rightRows.map Grid.ofRows
private theorem box27686_4_gram296_right_eq : splitChild? row27686Orientation.signs box27686_4_gram295_left 0 0 1 7 (-157471987160356) true = box27686_4_gram296_right := by decide +kernel

private def box27686_4_gram297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram296_left.bind (run row27686Orientation.signs 2 0x31203271))).map Grid.toRows)
private def box27686_4_gram297_run0 : Option (Grid 12) := box27686_4_gram297_run0Rows.map Grid.ofRows
private theorem box27686_4_gram297_run0_eq : (box27686_4_gram296_left.bind (run row27686Orientation.signs 2 0x31203271)) = box27686_4_gram297_run0 := by decide +kernel

private theorem box27686_4_gram297_run : box27686_4_gram296_left.bind (run row27686Orientation.signs 2 0x31203271) = box27686_4_gram297_run0 :=
  box27686_4_gram297_run0_eq

def box27686_4_gram297 : Tree 12 := .close 2 0x31203271
private theorem box27686_4_gram297_checked : box27686_4_gram297.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram296_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram297_run (by decide +kernel)

private theorem box27686_4_gram298_run : box27686_4_gram296_right.bind (run row27686Orientation.signs 0 0x0) = box27686_4_gram296_right :=
  run_from_zero row27686Orientation.signs 0 box27686_4_gram296_right

private def box27686_4_gram298_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram296_right 0 0 1 10 (62993015669375) false).map Grid.toRows)
private def box27686_4_gram298_left : Option (Grid 12) := box27686_4_gram298_leftRows.map Grid.ofRows
private theorem box27686_4_gram298_left_eq : splitChild? row27686Orientation.signs box27686_4_gram296_right 0 0 1 10 (62993015669375) false = box27686_4_gram298_left := by decide +kernel

private def box27686_4_gram298_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram296_right 0 0 1 10 (62993015669375) true).map Grid.toRows)
private def box27686_4_gram298_right : Option (Grid 12) := box27686_4_gram298_rightRows.map Grid.ofRows
private theorem box27686_4_gram298_right_eq : splitChild? row27686Orientation.signs box27686_4_gram296_right 0 0 1 10 (62993015669375) true = box27686_4_gram298_right := by decide +kernel

private theorem box27686_4_gram299_run : box27686_4_gram298_left.bind (run row27686Orientation.signs 0 0x0) = box27686_4_gram298_left :=
  run_from_zero row27686Orientation.signs 0 box27686_4_gram298_left

private def box27686_4_gram299_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram298_left 0 0 3 7 (35262457621391) false).map Grid.toRows)
private def box27686_4_gram299_left : Option (Grid 12) := box27686_4_gram299_leftRows.map Grid.ofRows
private theorem box27686_4_gram299_left_eq : splitChild? row27686Orientation.signs box27686_4_gram298_left 0 0 3 7 (35262457621391) false = box27686_4_gram299_left := by decide +kernel

private def box27686_4_gram299_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram298_left 0 0 3 7 (35262457621391) true).map Grid.toRows)
private def box27686_4_gram299_right : Option (Grid 12) := box27686_4_gram299_rightRows.map Grid.ofRows
private theorem box27686_4_gram299_right_eq : splitChild? row27686Orientation.signs box27686_4_gram298_left 0 0 3 7 (35262457621391) true = box27686_4_gram299_right := by decide +kernel

private theorem box27686_4_gram300_run : box27686_4_gram299_left.bind (run row27686Orientation.signs 0 0x0) = box27686_4_gram299_left :=
  run_from_zero row27686Orientation.signs 0 box27686_4_gram299_left

private def box27686_4_gram300_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram299_left 0 0 1 7 (-133852244287611) false).map Grid.toRows)
private def box27686_4_gram300_left : Option (Grid 12) := box27686_4_gram300_leftRows.map Grid.ofRows
private theorem box27686_4_gram300_left_eq : splitChild? row27686Orientation.signs box27686_4_gram299_left 0 0 1 7 (-133852244287611) false = box27686_4_gram300_left := by decide +kernel

private def box27686_4_gram300_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram299_left 0 0 1 7 (-133852244287611) true).map Grid.toRows)
private def box27686_4_gram300_right : Option (Grid 12) := box27686_4_gram300_rightRows.map Grid.ofRows
private theorem box27686_4_gram300_right_eq : splitChild? row27686Orientation.signs box27686_4_gram299_left 0 0 1 7 (-133852244287611) true = box27686_4_gram300_right := by decide +kernel

private def box27686_4_gram301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram300_left.bind (run row27686Orientation.signs 8 0x84939073437143709740a47154717031))).map Grid.toRows)
private def box27686_4_gram301_run0 : Option (Grid 12) := box27686_4_gram301_run0Rows.map Grid.ofRows
private theorem box27686_4_gram301_run0_eq : (box27686_4_gram300_left.bind (run row27686Orientation.signs 8 0x84939073437143709740a47154717031)) = box27686_4_gram301_run0 := by decide +kernel

private theorem box27686_4_gram301_run : box27686_4_gram300_left.bind (run row27686Orientation.signs 8 0x84939073437143709740a47154717031) = box27686_4_gram301_run0 :=
  box27686_4_gram301_run0_eq

private def box27686_4_gram301_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram301_run0 0 0 1 10 (39373272796630) false).map Grid.toRows)
private def box27686_4_gram301_left : Option (Grid 12) := box27686_4_gram301_leftRows.map Grid.ofRows
private theorem box27686_4_gram301_left_eq : splitChild? row27686Orientation.signs box27686_4_gram301_run0 0 0 1 10 (39373272796630) false = box27686_4_gram301_left := by decide +kernel

private def box27686_4_gram301_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram301_run0 0 0 1 10 (39373272796630) true).map Grid.toRows)
private def box27686_4_gram301_right : Option (Grid 12) := box27686_4_gram301_rightRows.map Grid.ofRows
private theorem box27686_4_gram301_right_eq : splitChild? row27686Orientation.signs box27686_4_gram301_run0 0 0 1 10 (39373272796630) true = box27686_4_gram301_right := by decide +kernel

private def box27686_4_gram302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram301_left.bind (run row27686Orientation.signs 9 0x807387a18741809484a184a585a154a1a471))).map Grid.toRows)
private def box27686_4_gram302_run0 : Option (Grid 12) := box27686_4_gram302_run0Rows.map Grid.ofRows
private theorem box27686_4_gram302_run0_eq : (box27686_4_gram301_left.bind (run row27686Orientation.signs 9 0x807387a18741809484a184a585a154a1a471)) = box27686_4_gram302_run0 := by decide +kernel

private theorem box27686_4_gram302_run : box27686_4_gram301_left.bind (run row27686Orientation.signs 9 0x807387a18741809484a184a585a154a1a471) = box27686_4_gram302_run0 :=
  box27686_4_gram302_run0_eq

def box27686_4_gram302 : Tree 12 := .close 9 0x807387a18741809484a184a585a154a1a471
private theorem box27686_4_gram302_checked : box27686_4_gram302.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram301_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram302_run (by decide +kernel)

private def box27686_4_gram303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram301_right.bind (run row27686Orientation.signs 5 0x987387a1987087a3a341))).map Grid.toRows)
private def box27686_4_gram303_run0 : Option (Grid 12) := box27686_4_gram303_run0Rows.map Grid.ofRows
private theorem box27686_4_gram303_run0_eq : (box27686_4_gram301_right.bind (run row27686Orientation.signs 5 0x987387a1987087a3a341)) = box27686_4_gram303_run0 := by decide +kernel

private theorem box27686_4_gram303_run : box27686_4_gram301_right.bind (run row27686Orientation.signs 5 0x987387a1987087a3a341) = box27686_4_gram303_run0 :=
  box27686_4_gram303_run0_eq

def box27686_4_gram303 : Tree 12 := .close 5 0x987387a1987087a3a341
private theorem box27686_4_gram303_checked : box27686_4_gram303.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram301_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram303_run (by decide +kernel)

def box27686_4_gram301 : Tree 12 := .split 8 0x84939073437143709740a47154717031 1 10 (39373272796630) box27686_4_gram302 box27686_4_gram303
private theorem box27686_4_gram301_checked : box27686_4_gram301.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram300_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram301_run box27686_4_gram301_left_eq box27686_4_gram301_right_eq box27686_4_gram302_checked box27686_4_gram303_checked

private def box27686_4_gram304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram300_right.bind (run row27686Orientation.signs 4 0x9173a47197417031))).map Grid.toRows)
private def box27686_4_gram304_run0 : Option (Grid 12) := box27686_4_gram304_run0Rows.map Grid.ofRows
private theorem box27686_4_gram304_run0_eq : (box27686_4_gram300_right.bind (run row27686Orientation.signs 4 0x9173a47197417031)) = box27686_4_gram304_run0 := by decide +kernel

private theorem box27686_4_gram304_run : box27686_4_gram300_right.bind (run row27686Orientation.signs 4 0x9173a47197417031) = box27686_4_gram304_run0 :=
  box27686_4_gram304_run0_eq

private def box27686_4_gram304_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram304_run0 0 0 1 10 (39373272796630) false).map Grid.toRows)
private def box27686_4_gram304_left : Option (Grid 12) := box27686_4_gram304_leftRows.map Grid.ofRows
private theorem box27686_4_gram304_left_eq : splitChild? row27686Orientation.signs box27686_4_gram304_run0 0 0 1 10 (39373272796630) false = box27686_4_gram304_left := by decide +kernel

private def box27686_4_gram304_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram304_run0 0 0 1 10 (39373272796630) true).map Grid.toRows)
private def box27686_4_gram304_right : Option (Grid 12) := box27686_4_gram304_rightRows.map Grid.ofRows
private theorem box27686_4_gram304_right_eq : splitChild? row27686Orientation.signs box27686_4_gram304_run0 0 0 1 10 (39373272796630) true = box27686_4_gram304_right := by decide +kernel

private def box27686_4_gram305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram304_left.bind (run row27686Orientation.signs 1 0xa341))).map Grid.toRows)
private def box27686_4_gram305_run0 : Option (Grid 12) := box27686_4_gram305_run0Rows.map Grid.ofRows
private theorem box27686_4_gram305_run0_eq : (box27686_4_gram304_left.bind (run row27686Orientation.signs 1 0xa341)) = box27686_4_gram305_run0 := by decide +kernel

private theorem box27686_4_gram305_run : box27686_4_gram304_left.bind (run row27686Orientation.signs 1 0xa341) = box27686_4_gram305_run0 :=
  box27686_4_gram305_run0_eq

private def box27686_4_gram305_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram305_run0 0 0 3 7 (23158956529644) false).map Grid.toRows)
private def box27686_4_gram305_left : Option (Grid 12) := box27686_4_gram305_leftRows.map Grid.ofRows
private theorem box27686_4_gram305_left_eq : splitChild? row27686Orientation.signs box27686_4_gram305_run0 0 0 3 7 (23158956529644) false = box27686_4_gram305_left := by decide +kernel

private def box27686_4_gram305_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram305_run0 0 0 3 7 (23158956529644) true).map Grid.toRows)
private def box27686_4_gram305_right : Option (Grid 12) := box27686_4_gram305_rightRows.map Grid.ofRows
private theorem box27686_4_gram305_right_eq : splitChild? row27686Orientation.signs box27686_4_gram305_run0 0 0 3 7 (23158956529644) true = box27686_4_gram305_right := by decide +kernel

private def box27686_4_gram306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram305_left.bind (run row27686Orientation.signs 9 0x987387a19871974087a3a341437143707031))).map Grid.toRows)
private def box27686_4_gram306_run0 : Option (Grid 12) := box27686_4_gram306_run0Rows.map Grid.ofRows
private theorem box27686_4_gram306_run0_eq : (box27686_4_gram305_left.bind (run row27686Orientation.signs 9 0x987387a19871974087a3a341437143707031)) = box27686_4_gram306_run0 := by decide +kernel

private theorem box27686_4_gram306_run : box27686_4_gram305_left.bind (run row27686Orientation.signs 9 0x987387a19871974087a3a341437143707031) = box27686_4_gram306_run0 :=
  box27686_4_gram306_run0_eq

def box27686_4_gram306 : Tree 12 := .close 9 0x987387a19871974087a3a341437143707031
private theorem box27686_4_gram306_checked : box27686_4_gram306.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram305_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram306_run (by decide +kernel)

private def box27686_4_gram307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram305_right.bind (run row27686Orientation.signs 7 0x90839873807387a1974087a3a371))).map Grid.toRows)
private def box27686_4_gram307_run0 : Option (Grid 12) := box27686_4_gram307_run0Rows.map Grid.ofRows
private theorem box27686_4_gram307_run0_eq : (box27686_4_gram305_right.bind (run row27686Orientation.signs 7 0x90839873807387a1974087a3a371)) = box27686_4_gram307_run0 := by decide +kernel

private theorem box27686_4_gram307_run : box27686_4_gram305_right.bind (run row27686Orientation.signs 7 0x90839873807387a1974087a3a371) = box27686_4_gram307_run0 :=
  box27686_4_gram307_run0_eq

def box27686_4_gram307 : Tree 12 := .close 7 0x90839873807387a1974087a3a371
private theorem box27686_4_gram307_checked : box27686_4_gram307.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram305_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram307_run (by decide +kernel)

def box27686_4_gram305 : Tree 12 := .split 1 0xa341 3 7 (23158956529644) box27686_4_gram306 box27686_4_gram307
private theorem box27686_4_gram305_checked : box27686_4_gram305.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram304_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram305_run box27686_4_gram305_left_eq box27686_4_gram305_right_eq box27686_4_gram306_checked box27686_4_gram307_checked

private def box27686_4_gram308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram304_right.bind (run row27686Orientation.signs 10 0x987387a19871974087a3a3414371435154a1a471))).map Grid.toRows)
private def box27686_4_gram308_run0 : Option (Grid 12) := box27686_4_gram308_run0Rows.map Grid.ofRows
private theorem box27686_4_gram308_run0_eq : (box27686_4_gram304_right.bind (run row27686Orientation.signs 10 0x987387a19871974087a3a3414371435154a1a471)) = box27686_4_gram308_run0 := by decide +kernel

private theorem box27686_4_gram308_run : box27686_4_gram304_right.bind (run row27686Orientation.signs 10 0x987387a19871974087a3a3414371435154a1a471) = box27686_4_gram308_run0 :=
  box27686_4_gram308_run0_eq

def box27686_4_gram308 : Tree 12 := .close 10 0x987387a19871974087a3a3414371435154a1a471
private theorem box27686_4_gram308_checked : box27686_4_gram308.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram304_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram308_run (by decide +kernel)

def box27686_4_gram304 : Tree 12 := .split 4 0x9173a47197417031 1 10 (39373272796630) box27686_4_gram305 box27686_4_gram308
private theorem box27686_4_gram304_checked : box27686_4_gram304.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram300_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram304_run box27686_4_gram304_left_eq box27686_4_gram304_right_eq box27686_4_gram305_checked box27686_4_gram308_checked

def box27686_4_gram300 : Tree 12 := .split 0 0x0 1 7 (-133852244287611) box27686_4_gram301 box27686_4_gram304
private theorem box27686_4_gram300_checked : box27686_4_gram300.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram299_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram300_run box27686_4_gram300_left_eq box27686_4_gram300_right_eq box27686_4_gram301_checked box27686_4_gram304_checked

private def box27686_4_gram309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram299_right.bind (run row27686Orientation.signs 7 0x3210974121303210917321733271))).map Grid.toRows)
private def box27686_4_gram309_run0 : Option (Grid 12) := box27686_4_gram309_run0Rows.map Grid.ofRows
private theorem box27686_4_gram309_run0_eq : (box27686_4_gram299_right.bind (run row27686Orientation.signs 7 0x3210974121303210917321733271)) = box27686_4_gram309_run0 := by decide +kernel

private theorem box27686_4_gram309_run : box27686_4_gram299_right.bind (run row27686Orientation.signs 7 0x3210974121303210917321733271) = box27686_4_gram309_run0 :=
  box27686_4_gram309_run0_eq

private def box27686_4_gram309_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram309_run0 0 0 1 7 (-133852244287611) false).map Grid.toRows)
private def box27686_4_gram309_left : Option (Grid 12) := box27686_4_gram309_leftRows.map Grid.ofRows
private theorem box27686_4_gram309_left_eq : splitChild? row27686Orientation.signs box27686_4_gram309_run0 0 0 1 7 (-133852244287611) false = box27686_4_gram309_left := by decide +kernel

private def box27686_4_gram309_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram309_run0 0 0 1 7 (-133852244287611) true).map Grid.toRows)
private def box27686_4_gram309_right : Option (Grid 12) := box27686_4_gram309_rightRows.map Grid.ofRows
private theorem box27686_4_gram309_right_eq : splitChild? row27686Orientation.signs box27686_4_gram309_run0 0 0 1 7 (-133852244287611) true = box27686_4_gram309_right := by decide +kernel

private def box27686_4_gram310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram309_left.bind (run row27686Orientation.signs 12 0x73a88793a372a27187909870974032102173807332717031))).map Grid.toRows)
private def box27686_4_gram310_run0 : Option (Grid 12) := box27686_4_gram310_run0Rows.map Grid.ofRows
private theorem box27686_4_gram310_run0_eq : (box27686_4_gram309_left.bind (run row27686Orientation.signs 12 0x73a88793a372a27187909870974032102173807332717031)) = box27686_4_gram310_run0 := by decide +kernel

private theorem box27686_4_gram310_run : box27686_4_gram309_left.bind (run row27686Orientation.signs 12 0x73a88793a372a27187909870974032102173807332717031) = box27686_4_gram310_run0 :=
  box27686_4_gram310_run0_eq

def box27686_4_gram310 : Tree 12 := .close 12 0x73a88793a372a27187909870974032102173807332717031
private theorem box27686_4_gram310_checked : box27686_4_gram310.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram309_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram310_run (by decide +kernel)

private theorem box27686_4_gram311_run : box27686_4_gram309_right.bind (run row27686Orientation.signs 0 0x0) = box27686_4_gram309_right :=
  run_from_zero row27686Orientation.signs 0 box27686_4_gram309_right

private def box27686_4_gram311_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram309_right 0 0 1 10 (39373272796630) false).map Grid.toRows)
private def box27686_4_gram311_left : Option (Grid 12) := box27686_4_gram311_leftRows.map Grid.ofRows
private theorem box27686_4_gram311_left_eq : splitChild? row27686Orientation.signs box27686_4_gram309_right 0 0 1 10 (39373272796630) false = box27686_4_gram311_left := by decide +kernel

private def box27686_4_gram311_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram309_right 0 0 1 10 (39373272796630) true).map Grid.toRows)
private def box27686_4_gram311_right : Option (Grid 12) := box27686_4_gram311_rightRows.map Grid.ofRows
private theorem box27686_4_gram311_right_eq : splitChild? row27686Orientation.signs box27686_4_gram309_right 0 0 1 10 (39373272796630) true = box27686_4_gram311_right := by decide +kernel

private def box27686_4_gram312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram311_left.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
private def box27686_4_gram312_run0 : Option (Grid 12) := box27686_4_gram312_run0Rows.map Grid.ofRows
private theorem box27686_4_gram312_run0_eq : (box27686_4_gram311_left.bind (run row27686Orientation.signs 1 0xa471)) = box27686_4_gram312_run0 := by decide +kernel

private theorem box27686_4_gram312_run : box27686_4_gram311_left.bind (run row27686Orientation.signs 1 0xa471) = box27686_4_gram312_run0 :=
  box27686_4_gram312_run0_eq

private def box27686_4_gram312_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram312_run0 0 0 3 7 (47365958713137) false).map Grid.toRows)
private def box27686_4_gram312_left : Option (Grid 12) := box27686_4_gram312_leftRows.map Grid.ofRows
private theorem box27686_4_gram312_left_eq : splitChild? row27686Orientation.signs box27686_4_gram312_run0 0 0 3 7 (47365958713137) false = box27686_4_gram312_left := by decide +kernel

private def box27686_4_gram312_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram312_run0 0 0 3 7 (47365958713137) true).map Grid.toRows)
private def box27686_4_gram312_right : Option (Grid 12) := box27686_4_gram312_rightRows.map Grid.ofRows
private theorem box27686_4_gram312_right_eq : splitChild? row27686Orientation.signs box27686_4_gram312_run0 0 0 3 7 (47365958713137) true = box27686_4_gram312_right := by decide +kernel

private def box27686_4_gram313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram312_left.bind (run row27686Orientation.signs 9 0x90839873807387a1974087a3a371a3417031))).map Grid.toRows)
private def box27686_4_gram313_run0 : Option (Grid 12) := box27686_4_gram313_run0Rows.map Grid.ofRows
private theorem box27686_4_gram313_run0_eq : (box27686_4_gram312_left.bind (run row27686Orientation.signs 9 0x90839873807387a1974087a3a371a3417031)) = box27686_4_gram313_run0 := by decide +kernel

private theorem box27686_4_gram313_run : box27686_4_gram312_left.bind (run row27686Orientation.signs 9 0x90839873807387a1974087a3a371a3417031) = box27686_4_gram313_run0 :=
  box27686_4_gram313_run0_eq

def box27686_4_gram313 : Tree 12 := .close 9 0x90839873807387a1974087a3a371a3417031
private theorem box27686_4_gram313_checked : box27686_4_gram313.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram312_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram313_run (by decide +kernel)

private def box27686_4_gram314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram312_right.bind (run row27686Orientation.signs 16 0x987387a198718721879082a1a271a25197402130321082732173807332717031))).map Grid.toRows)
private def box27686_4_gram314_run0 : Option (Grid 12) := box27686_4_gram314_run0Rows.map Grid.ofRows
private theorem box27686_4_gram314_run0_eq : (box27686_4_gram312_right.bind (run row27686Orientation.signs 16 0x987387a198718721879082a1a271a25197402130321082732173807332717031)) = box27686_4_gram314_run0 := by decide +kernel

private theorem box27686_4_gram314_run : box27686_4_gram312_right.bind (run row27686Orientation.signs 16 0x987387a198718721879082a1a271a25197402130321082732173807332717031) = box27686_4_gram314_run0 :=
  box27686_4_gram314_run0_eq

def box27686_4_gram314 : Tree 12 := .close 16 0x987387a198718721879082a1a271a25197402130321082732173807332717031
private theorem box27686_4_gram314_checked : box27686_4_gram314.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram312_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram314_run (by decide +kernel)

def box27686_4_gram312 : Tree 12 := .split 1 0xa471 3 7 (47365958713137) box27686_4_gram313 box27686_4_gram314
private theorem box27686_4_gram312_checked : box27686_4_gram312.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram311_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram312_run box27686_4_gram312_left_eq box27686_4_gram312_right_eq box27686_4_gram313_checked box27686_4_gram314_checked

private def box27686_4_gram315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram311_right.bind (run row27686Orientation.signs 4 0xa341435154a1a471))).map Grid.toRows)
private def box27686_4_gram315_run0 : Option (Grid 12) := box27686_4_gram315_run0Rows.map Grid.ofRows
private theorem box27686_4_gram315_run0_eq : (box27686_4_gram311_right.bind (run row27686Orientation.signs 4 0xa341435154a1a471)) = box27686_4_gram315_run0 := by decide +kernel

private theorem box27686_4_gram315_run : box27686_4_gram311_right.bind (run row27686Orientation.signs 4 0xa341435154a1a471) = box27686_4_gram315_run0 :=
  box27686_4_gram315_run0_eq

private def box27686_4_gram315_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram315_run0 0 0 3 7 (47365958713137) false).map Grid.toRows)
private def box27686_4_gram315_left : Option (Grid 12) := box27686_4_gram315_leftRows.map Grid.ofRows
private theorem box27686_4_gram315_left_eq : splitChild? row27686Orientation.signs box27686_4_gram315_run0 0 0 3 7 (47365958713137) false = box27686_4_gram315_left := by decide +kernel

private def box27686_4_gram315_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram315_run0 0 0 3 7 (47365958713137) true).map Grid.toRows)
private def box27686_4_gram315_right : Option (Grid 12) := box27686_4_gram315_rightRows.map Grid.ofRows
private theorem box27686_4_gram315_right_eq : splitChild? row27686Orientation.signs box27686_4_gram315_run0 0 0 3 7 (47365958713137) true = box27686_4_gram315_right := by decide +kernel

private def box27686_4_gram316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram315_left.bind (run row27686Orientation.signs 8 0x90839873807387a1974087a3a3717031))).map Grid.toRows)
private def box27686_4_gram316_run0 : Option (Grid 12) := box27686_4_gram316_run0Rows.map Grid.ofRows
private theorem box27686_4_gram316_run0_eq : (box27686_4_gram315_left.bind (run row27686Orientation.signs 8 0x90839873807387a1974087a3a3717031)) = box27686_4_gram316_run0 := by decide +kernel

private theorem box27686_4_gram316_run : box27686_4_gram315_left.bind (run row27686Orientation.signs 8 0x90839873807387a1974087a3a3717031) = box27686_4_gram316_run0 :=
  box27686_4_gram316_run0_eq

def box27686_4_gram316 : Tree 12 := .close 8 0x90839873807387a1974087a3a3717031
private theorem box27686_4_gram316_checked : box27686_4_gram316.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram315_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram316_run (by decide +kernel)

private def box27686_4_gram317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram315_right.bind (run row27686Orientation.signs 15 0x70a8a09880a7a094a983879098708073a941974087a3a083a073a3717031))).map Grid.toRows)
private def box27686_4_gram317_run0 : Option (Grid 12) := box27686_4_gram317_run0Rows.map Grid.ofRows
private theorem box27686_4_gram317_run0_eq : (box27686_4_gram315_right.bind (run row27686Orientation.signs 15 0x70a8a09880a7a094a983879098708073a941974087a3a083a073a3717031)) = box27686_4_gram317_run0 := by decide +kernel

private theorem box27686_4_gram317_run : box27686_4_gram315_right.bind (run row27686Orientation.signs 15 0x70a8a09880a7a094a983879098708073a941974087a3a083a073a3717031) = box27686_4_gram317_run0 :=
  box27686_4_gram317_run0_eq

def box27686_4_gram317 : Tree 12 := .close 15 0x70a8a09880a7a094a983879098708073a941974087a3a083a073a3717031
private theorem box27686_4_gram317_checked : box27686_4_gram317.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram315_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram317_run (by decide +kernel)

def box27686_4_gram315 : Tree 12 := .split 4 0xa341435154a1a471 3 7 (47365958713137) box27686_4_gram316 box27686_4_gram317
private theorem box27686_4_gram315_checked : box27686_4_gram315.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram311_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram315_run box27686_4_gram315_left_eq box27686_4_gram315_right_eq box27686_4_gram316_checked box27686_4_gram317_checked

def box27686_4_gram311 : Tree 12 := .split 0 0x0 1 10 (39373272796630) box27686_4_gram312 box27686_4_gram315
private theorem box27686_4_gram311_checked : box27686_4_gram311.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram309_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram311_run box27686_4_gram311_left_eq box27686_4_gram311_right_eq box27686_4_gram312_checked box27686_4_gram315_checked

def box27686_4_gram309 : Tree 12 := .split 7 0x3210974121303210917321733271 1 7 (-133852244287611) box27686_4_gram310 box27686_4_gram311
private theorem box27686_4_gram309_checked : box27686_4_gram309.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram299_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram309_run box27686_4_gram309_left_eq box27686_4_gram309_right_eq box27686_4_gram310_checked box27686_4_gram311_checked

def box27686_4_gram299 : Tree 12 := .split 0 0x0 3 7 (35262457621391) box27686_4_gram300 box27686_4_gram309
private theorem box27686_4_gram299_checked : box27686_4_gram299.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram298_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram299_run box27686_4_gram299_left_eq box27686_4_gram299_right_eq box27686_4_gram300_checked box27686_4_gram309_checked

private def box27686_4_gram318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram298_right.bind (run row27686Orientation.signs 2 0xa941a471))).map Grid.toRows)
private def box27686_4_gram318_run0 : Option (Grid 12) := box27686_4_gram318_run0Rows.map Grid.ofRows
private theorem box27686_4_gram318_run0_eq : (box27686_4_gram298_right.bind (run row27686Orientation.signs 2 0xa941a471)) = box27686_4_gram318_run0 := by decide +kernel

private theorem box27686_4_gram318_run : box27686_4_gram298_right.bind (run row27686Orientation.signs 2 0xa941a471) = box27686_4_gram318_run0 :=
  box27686_4_gram318_run0_eq

private def box27686_4_gram318_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram318_run0 0 0 3 7 (35262457621391) false).map Grid.toRows)
private def box27686_4_gram318_left : Option (Grid 12) := box27686_4_gram318_leftRows.map Grid.ofRows
private theorem box27686_4_gram318_left_eq : splitChild? row27686Orientation.signs box27686_4_gram318_run0 0 0 3 7 (35262457621391) false = box27686_4_gram318_left := by decide +kernel

private def box27686_4_gram318_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram318_run0 0 0 3 7 (35262457621391) true).map Grid.toRows)
private def box27686_4_gram318_right : Option (Grid 12) := box27686_4_gram318_rightRows.map Grid.ofRows
private theorem box27686_4_gram318_right_eq : splitChild? row27686Orientation.signs box27686_4_gram318_run0 0 0 3 7 (35262457621391) true = box27686_4_gram318_right := by decide +kernel

private theorem box27686_4_gram319_run : box27686_4_gram318_left.bind (run row27686Orientation.signs 0 0x0) = box27686_4_gram318_left :=
  run_from_zero row27686Orientation.signs 0 box27686_4_gram318_left

private def box27686_4_gram319_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram318_left 0 0 1 7 (-133852244287611) false).map Grid.toRows)
private def box27686_4_gram319_left : Option (Grid 12) := box27686_4_gram319_leftRows.map Grid.ofRows
private theorem box27686_4_gram319_left_eq : splitChild? row27686Orientation.signs box27686_4_gram318_left 0 0 1 7 (-133852244287611) false = box27686_4_gram319_left := by decide +kernel

private def box27686_4_gram319_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram318_left 0 0 1 7 (-133852244287611) true).map Grid.toRows)
private def box27686_4_gram319_right : Option (Grid 12) := box27686_4_gram319_rightRows.map Grid.ofRows
private theorem box27686_4_gram319_right_eq : splitChild? row27686Orientation.signs box27686_4_gram318_left 0 0 1 7 (-133852244287611) true = box27686_4_gram319_right := by decide +kernel

private def box27686_4_gram320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram319_left.bind (run row27686Orientation.signs 12 0x97409073974090734031974043714370507375a1a4717031))).map Grid.toRows)
private def box27686_4_gram320_run0 : Option (Grid 12) := box27686_4_gram320_run0Rows.map Grid.ofRows
private theorem box27686_4_gram320_run0_eq : (box27686_4_gram319_left.bind (run row27686Orientation.signs 12 0x97409073974090734031974043714370507375a1a4717031)) = box27686_4_gram320_run0 := by decide +kernel

private theorem box27686_4_gram320_run : box27686_4_gram319_left.bind (run row27686Orientation.signs 12 0x97409073974090734031974043714370507375a1a4717031) = box27686_4_gram320_run0 :=
  box27686_4_gram320_run0_eq

private def box27686_4_gram320_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram320_run0 0 0 1 10 (86612758542120) false).map Grid.toRows)
private def box27686_4_gram320_left : Option (Grid 12) := box27686_4_gram320_leftRows.map Grid.ofRows
private theorem box27686_4_gram320_left_eq : splitChild? row27686Orientation.signs box27686_4_gram320_run0 0 0 1 10 (86612758542120) false = box27686_4_gram320_left := by decide +kernel

private def box27686_4_gram320_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram320_run0 0 0 1 10 (86612758542120) true).map Grid.toRows)
private def box27686_4_gram320_right : Option (Grid 12) := box27686_4_gram320_rightRows.map Grid.ofRows
private theorem box27686_4_gram320_right_eq : splitChild? row27686Orientation.signs box27686_4_gram320_run0 0 0 1 10 (86612758542120) true = box27686_4_gram320_right := by decide +kernel

private def box27686_4_gram321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram320_left.bind (run row27686Orientation.signs 5 0x987387a1987087a3a341))).map Grid.toRows)
private def box27686_4_gram321_run0 : Option (Grid 12) := box27686_4_gram321_run0Rows.map Grid.ofRows
private theorem box27686_4_gram321_run0_eq : (box27686_4_gram320_left.bind (run row27686Orientation.signs 5 0x987387a1987087a3a341)) = box27686_4_gram321_run0 := by decide +kernel

private theorem box27686_4_gram321_run : box27686_4_gram320_left.bind (run row27686Orientation.signs 5 0x987387a1987087a3a341) = box27686_4_gram321_run0 :=
  box27686_4_gram321_run0_eq

def box27686_4_gram321 : Tree 12 := .close 5 0x987387a1987087a3a341
private theorem box27686_4_gram321_checked : box27686_4_gram321.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram320_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram321_run (by decide +kernel)

private def box27686_4_gram322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram320_right.bind (run row27686Orientation.signs 21 0xa083a341a490431080a940a9a097a983987080a98073a051a94087a3a983a073507375a1a471a051a341))).map Grid.toRows)
private def box27686_4_gram322_run0 : Option (Grid 12) := box27686_4_gram322_run0Rows.map Grid.ofRows
private theorem box27686_4_gram322_run0_eq : (box27686_4_gram320_right.bind (run row27686Orientation.signs 21 0xa083a341a490431080a940a9a097a983987080a98073a051a94087a3a983a073507375a1a471a051a341)) = box27686_4_gram322_run0 := by decide +kernel

private theorem box27686_4_gram322_run : box27686_4_gram320_right.bind (run row27686Orientation.signs 21 0xa083a341a490431080a940a9a097a983987080a98073a051a94087a3a983a073507375a1a471a051a341) = box27686_4_gram322_run0 :=
  box27686_4_gram322_run0_eq

def box27686_4_gram322 : Tree 12 := .close 21 0xa083a341a490431080a940a9a097a983987080a98073a051a94087a3a983a073507375a1a471a051a341
private theorem box27686_4_gram322_checked : box27686_4_gram322.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram320_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram322_run (by decide +kernel)

def box27686_4_gram320 : Tree 12 := .split 12 0x97409073974090734031974043714370507375a1a4717031 1 10 (86612758542120) box27686_4_gram321 box27686_4_gram322
private theorem box27686_4_gram320_checked : box27686_4_gram320.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram319_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram320_run box27686_4_gram320_left_eq box27686_4_gram320_right_eq box27686_4_gram321_checked box27686_4_gram322_checked

private def box27686_4_gram323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram319_right.bind (run row27686Orientation.signs 8 0x917397404371435154a1a47197417031))).map Grid.toRows)
private def box27686_4_gram323_run0 : Option (Grid 12) := box27686_4_gram323_run0Rows.map Grid.ofRows
private theorem box27686_4_gram323_run0_eq : (box27686_4_gram319_right.bind (run row27686Orientation.signs 8 0x917397404371435154a1a47197417031)) = box27686_4_gram323_run0 := by decide +kernel

private theorem box27686_4_gram323_run : box27686_4_gram319_right.bind (run row27686Orientation.signs 8 0x917397404371435154a1a47197417031) = box27686_4_gram323_run0 :=
  box27686_4_gram323_run0_eq

private def box27686_4_gram323_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram323_run0 0 0 1 10 (86612758542120) false).map Grid.toRows)
private def box27686_4_gram323_left : Option (Grid 12) := box27686_4_gram323_leftRows.map Grid.ofRows
private theorem box27686_4_gram323_left_eq : splitChild? row27686Orientation.signs box27686_4_gram323_run0 0 0 1 10 (86612758542120) false = box27686_4_gram323_left := by decide +kernel

private def box27686_4_gram323_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram323_run0 0 0 1 10 (86612758542120) true).map Grid.toRows)
private def box27686_4_gram323_right : Option (Grid 12) := box27686_4_gram323_rightRows.map Grid.ofRows
private theorem box27686_4_gram323_right_eq : splitChild? row27686Orientation.signs box27686_4_gram323_run0 0 0 1 10 (86612758542120) true = box27686_4_gram323_right := by decide +kernel

private def box27686_4_gram324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram323_left.bind (run row27686Orientation.signs 6 0x90839873807387a187a3a341))).map Grid.toRows)
private def box27686_4_gram324_run0 : Option (Grid 12) := box27686_4_gram324_run0Rows.map Grid.ofRows
private theorem box27686_4_gram324_run0_eq : (box27686_4_gram323_left.bind (run row27686Orientation.signs 6 0x90839873807387a187a3a341)) = box27686_4_gram324_run0 := by decide +kernel

private theorem box27686_4_gram324_run : box27686_4_gram323_left.bind (run row27686Orientation.signs 6 0x90839873807387a187a3a341) = box27686_4_gram324_run0 :=
  box27686_4_gram324_run0_eq

def box27686_4_gram324 : Tree 12 := .close 6 0x90839873807387a187a3a341
private theorem box27686_4_gram324_checked : box27686_4_gram324.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram323_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram324_run (by decide +kernel)

private def box27686_4_gram325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram323_right.bind (run row27686Orientation.signs 16 0x931090a89174a9839783807387a19871a94087a3a051a341a041507375a1a471))).map Grid.toRows)
private def box27686_4_gram325_run0 : Option (Grid 12) := box27686_4_gram325_run0Rows.map Grid.ofRows
private theorem box27686_4_gram325_run0_eq : (box27686_4_gram323_right.bind (run row27686Orientation.signs 16 0x931090a89174a9839783807387a19871a94087a3a051a341a041507375a1a471)) = box27686_4_gram325_run0 := by decide +kernel

private theorem box27686_4_gram325_run : box27686_4_gram323_right.bind (run row27686Orientation.signs 16 0x931090a89174a9839783807387a19871a94087a3a051a341a041507375a1a471) = box27686_4_gram325_run0 :=
  box27686_4_gram325_run0_eq

def box27686_4_gram325 : Tree 12 := .close 16 0x931090a89174a9839783807387a19871a94087a3a051a341a041507375a1a471
private theorem box27686_4_gram325_checked : box27686_4_gram325.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram323_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram325_run (by decide +kernel)

def box27686_4_gram323 : Tree 12 := .split 8 0x917397404371435154a1a47197417031 1 10 (86612758542120) box27686_4_gram324 box27686_4_gram325
private theorem box27686_4_gram323_checked : box27686_4_gram323.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram319_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram323_run box27686_4_gram323_left_eq box27686_4_gram323_right_eq box27686_4_gram324_checked box27686_4_gram325_checked

def box27686_4_gram319 : Tree 12 := .split 0 0x0 1 7 (-133852244287611) box27686_4_gram320 box27686_4_gram323
private theorem box27686_4_gram319_checked : box27686_4_gram319.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram318_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram319_run box27686_4_gram319_left_eq box27686_4_gram319_right_eq box27686_4_gram320_checked box27686_4_gram323_checked

private def box27686_4_gram326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram318_right.bind (run row27686Orientation.signs 4 0x3210213097413271))).map Grid.toRows)
private def box27686_4_gram326_run0 : Option (Grid 12) := box27686_4_gram326_run0Rows.map Grid.ofRows
private theorem box27686_4_gram326_run0_eq : (box27686_4_gram318_right.bind (run row27686Orientation.signs 4 0x3210213097413271)) = box27686_4_gram326_run0 := by decide +kernel

private theorem box27686_4_gram326_run : box27686_4_gram318_right.bind (run row27686Orientation.signs 4 0x3210213097413271) = box27686_4_gram326_run0 :=
  box27686_4_gram326_run0_eq

private def box27686_4_gram326_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram326_run0 0 0 1 7 (-133852244287611) false).map Grid.toRows)
private def box27686_4_gram326_left : Option (Grid 12) := box27686_4_gram326_leftRows.map Grid.ofRows
private theorem box27686_4_gram326_left_eq : splitChild? row27686Orientation.signs box27686_4_gram326_run0 0 0 1 7 (-133852244287611) false = box27686_4_gram326_left := by decide +kernel

private def box27686_4_gram326_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram326_run0 0 0 1 7 (-133852244287611) true).map Grid.toRows)
private def box27686_4_gram326_right : Option (Grid 12) := box27686_4_gram326_rightRows.map Grid.ofRows
private theorem box27686_4_gram326_right_eq : splitChild? row27686Orientation.signs box27686_4_gram326_run0 0 0 1 7 (-133852244287611) true = box27686_4_gram326_right := by decide +kernel

private def box27686_4_gram327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram326_left.bind (run row27686Orientation.signs 27 0x327173a88793a321732198709740213032108793a2739073a271a34140319870437097402130321021738073a4714371327187317031))).map Grid.toRows)
private def box27686_4_gram327_run0 : Option (Grid 12) := box27686_4_gram327_run0Rows.map Grid.ofRows
private theorem box27686_4_gram327_run0_eq : (box27686_4_gram326_left.bind (run row27686Orientation.signs 27 0x327173a88793a321732198709740213032108793a2739073a271a34140319870437097402130321021738073a4714371327187317031)) = box27686_4_gram327_run0 := by decide +kernel

private theorem box27686_4_gram327_run : box27686_4_gram326_left.bind (run row27686Orientation.signs 27 0x327173a88793a321732198709740213032108793a2739073a271a34140319870437097402130321021738073a4714371327187317031) = box27686_4_gram327_run0 :=
  box27686_4_gram327_run0_eq

def box27686_4_gram327 : Tree 12 := .close 27 0x327173a88793a321732198709740213032108793a2739073a271a34140319870437097402130321021738073a4714371327187317031
private theorem box27686_4_gram327_checked : box27686_4_gram327.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram326_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram327_run (by decide +kernel)

private def box27686_4_gram328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram326_right.bind (run row27686Orientation.signs 8 0x9740403143714351547175a1a4717031))).map Grid.toRows)
private def box27686_4_gram328_run0 : Option (Grid 12) := box27686_4_gram328_run0Rows.map Grid.ofRows
private theorem box27686_4_gram328_run0_eq : (box27686_4_gram326_right.bind (run row27686Orientation.signs 8 0x9740403143714351547175a1a4717031)) = box27686_4_gram328_run0 := by decide +kernel

private theorem box27686_4_gram328_run : box27686_4_gram326_right.bind (run row27686Orientation.signs 8 0x9740403143714351547175a1a4717031) = box27686_4_gram328_run0 :=
  box27686_4_gram328_run0_eq

private def box27686_4_gram328_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram328_run0 0 0 1 10 (86612758542120) false).map Grid.toRows)
private def box27686_4_gram328_left : Option (Grid 12) := box27686_4_gram328_leftRows.map Grid.ofRows
private theorem box27686_4_gram328_left_eq : splitChild? row27686Orientation.signs box27686_4_gram328_run0 0 0 1 10 (86612758542120) false = box27686_4_gram328_left := by decide +kernel

private def box27686_4_gram328_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram328_run0 0 0 1 10 (86612758542120) true).map Grid.toRows)
private def box27686_4_gram328_right : Option (Grid 12) := box27686_4_gram328_rightRows.map Grid.ofRows
private theorem box27686_4_gram328_right_eq : splitChild? row27686Orientation.signs box27686_4_gram328_run0 0 0 1 10 (86612758542120) true = box27686_4_gram328_right := by decide +kernel

private def box27686_4_gram329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram328_left.bind (run row27686Orientation.signs 6 0x90839873807387a187a3a341))).map Grid.toRows)
private def box27686_4_gram329_run0 : Option (Grid 12) := box27686_4_gram329_run0Rows.map Grid.ofRows
private theorem box27686_4_gram329_run0_eq : (box27686_4_gram328_left.bind (run row27686Orientation.signs 6 0x90839873807387a187a3a341)) = box27686_4_gram329_run0 := by decide +kernel

private theorem box27686_4_gram329_run : box27686_4_gram328_left.bind (run row27686Orientation.signs 6 0x90839873807387a187a3a341) = box27686_4_gram329_run0 :=
  box27686_4_gram329_run0_eq

def box27686_4_gram329 : Tree 12 := .close 6 0x90839873807387a187a3a341
private theorem box27686_4_gram329_checked : box27686_4_gram329.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram328_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram329_run (by decide +kernel)

private def box27686_4_gram330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram328_right.bind (run row27686Orientation.signs 6 0x87a3a051a341507375a1a471))).map Grid.toRows)
private def box27686_4_gram330_run0 : Option (Grid 12) := box27686_4_gram330_run0Rows.map Grid.ofRows
private theorem box27686_4_gram330_run0_eq : (box27686_4_gram328_right.bind (run row27686Orientation.signs 6 0x87a3a051a341507375a1a471)) = box27686_4_gram330_run0 := by decide +kernel

private theorem box27686_4_gram330_run : box27686_4_gram328_right.bind (run row27686Orientation.signs 6 0x87a3a051a341507375a1a471) = box27686_4_gram330_run0 :=
  box27686_4_gram330_run0_eq

private def box27686_4_gram330_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram330_run0 0 0 3 7 (47365958713137) false).map Grid.toRows)
private def box27686_4_gram330_left : Option (Grid 12) := box27686_4_gram330_leftRows.map Grid.ofRows
private theorem box27686_4_gram330_left_eq : splitChild? row27686Orientation.signs box27686_4_gram330_run0 0 0 3 7 (47365958713137) false = box27686_4_gram330_left := by decide +kernel

private def box27686_4_gram330_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram330_run0 0 0 3 7 (47365958713137) true).map Grid.toRows)
private def box27686_4_gram330_right : Option (Grid 12) := box27686_4_gram330_rightRows.map Grid.ofRows
private theorem box27686_4_gram330_right_eq : splitChild? row27686Orientation.signs box27686_4_gram330_run0 0 0 3 7 (47365958713137) true = box27686_4_gram330_right := by decide +kernel

private def box27686_4_gram331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram330_left.bind (run row27686Orientation.signs 6 0x987387a1987087a38073a371))).map Grid.toRows)
private def box27686_4_gram331_run0 : Option (Grid 12) := box27686_4_gram331_run0Rows.map Grid.ofRows
private theorem box27686_4_gram331_run0_eq : (box27686_4_gram330_left.bind (run row27686Orientation.signs 6 0x987387a1987087a38073a371)) = box27686_4_gram331_run0 := by decide +kernel

private theorem box27686_4_gram331_run : box27686_4_gram330_left.bind (run row27686Orientation.signs 6 0x987387a1987087a38073a371) = box27686_4_gram331_run0 :=
  box27686_4_gram331_run0_eq

def box27686_4_gram331 : Tree 12 := .close 6 0x987387a1987087a38073a371
private theorem box27686_4_gram331_checked : box27686_4_gram331.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram330_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram331_run (by decide +kernel)

private def box27686_4_gram332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram330_right.bind (run row27686Orientation.signs 9 0x987387a1987187a09173a073807387317031))).map Grid.toRows)
private def box27686_4_gram332_run0 : Option (Grid 12) := box27686_4_gram332_run0Rows.map Grid.ofRows
private theorem box27686_4_gram332_run0_eq : (box27686_4_gram330_right.bind (run row27686Orientation.signs 9 0x987387a1987187a09173a073807387317031)) = box27686_4_gram332_run0 := by decide +kernel

private theorem box27686_4_gram332_run : box27686_4_gram330_right.bind (run row27686Orientation.signs 9 0x987387a1987187a09173a073807387317031) = box27686_4_gram332_run0 :=
  box27686_4_gram332_run0_eq

def box27686_4_gram332 : Tree 12 := .close 9 0x987387a1987187a09173a073807387317031
private theorem box27686_4_gram332_checked : box27686_4_gram332.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram330_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram332_run (by decide +kernel)

def box27686_4_gram330 : Tree 12 := .split 6 0x87a3a051a341507375a1a471 3 7 (47365958713137) box27686_4_gram331 box27686_4_gram332
private theorem box27686_4_gram330_checked : box27686_4_gram330.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram328_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram330_run box27686_4_gram330_left_eq box27686_4_gram330_right_eq box27686_4_gram331_checked box27686_4_gram332_checked

def box27686_4_gram328 : Tree 12 := .split 8 0x9740403143714351547175a1a4717031 1 10 (86612758542120) box27686_4_gram329 box27686_4_gram330
private theorem box27686_4_gram328_checked : box27686_4_gram328.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram326_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram328_run box27686_4_gram328_left_eq box27686_4_gram328_right_eq box27686_4_gram329_checked box27686_4_gram330_checked

def box27686_4_gram326 : Tree 12 := .split 4 0x3210213097413271 1 7 (-133852244287611) box27686_4_gram327 box27686_4_gram328
private theorem box27686_4_gram326_checked : box27686_4_gram326.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram318_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram326_run box27686_4_gram326_left_eq box27686_4_gram326_right_eq box27686_4_gram327_checked box27686_4_gram328_checked

def box27686_4_gram318 : Tree 12 := .split 2 0xa941a471 3 7 (35262457621391) box27686_4_gram319 box27686_4_gram326
private theorem box27686_4_gram318_checked : box27686_4_gram318.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram298_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram318_run box27686_4_gram318_left_eq box27686_4_gram318_right_eq box27686_4_gram319_checked box27686_4_gram326_checked

def box27686_4_gram298 : Tree 12 := .split 0 0x0 1 10 (62993015669375) box27686_4_gram299 box27686_4_gram318
private theorem box27686_4_gram298_checked : box27686_4_gram298.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram296_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram298_run box27686_4_gram298_left_eq box27686_4_gram298_right_eq box27686_4_gram299_checked box27686_4_gram318_checked

def box27686_4_gram296 : Tree 12 := .split 0 0x0 1 7 (-157471987160356) box27686_4_gram297 box27686_4_gram298
private theorem box27686_4_gram296_checked : box27686_4_gram296.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram295_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram296_run box27686_4_gram296_left_eq box27686_4_gram296_right_eq box27686_4_gram297_checked box27686_4_gram298_checked

private def box27686_4_gram333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram295_right.bind (run row27686Orientation.signs 22 0x50213210a2738273807371328731923170317321213032109173713221303210213032109230823021303271))).map Grid.toRows)
private def box27686_4_gram333_run0 : Option (Grid 12) := box27686_4_gram333_run0Rows.map Grid.ofRows
private theorem box27686_4_gram333_run0_eq : (box27686_4_gram295_right.bind (run row27686Orientation.signs 22 0x50213210a2738273807371328731923170317321213032109173713221303210213032109230823021303271)) = box27686_4_gram333_run0 := by decide +kernel

private theorem box27686_4_gram333_run : box27686_4_gram295_right.bind (run row27686Orientation.signs 22 0x50213210a2738273807371328731923170317321213032109173713221303210213032109230823021303271) = box27686_4_gram333_run0 :=
  box27686_4_gram333_run0_eq

private def box27686_4_gram333_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram333_run0 0 0 1 10 (62993015669375) false).map Grid.toRows)
private def box27686_4_gram333_left : Option (Grid 12) := box27686_4_gram333_leftRows.map Grid.ofRows
private theorem box27686_4_gram333_left_eq : splitChild? row27686Orientation.signs box27686_4_gram333_run0 0 0 1 10 (62993015669375) false = box27686_4_gram333_left := by decide +kernel

private def box27686_4_gram333_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram333_run0 0 0 1 10 (62993015669375) true).map Grid.toRows)
private def box27686_4_gram333_right : Option (Grid 12) := box27686_4_gram333_rightRows.map Grid.ofRows
private theorem box27686_4_gram333_right_eq : splitChild? row27686Orientation.signs box27686_4_gram333_run0 0 0 1 10 (62993015669375) true = box27686_4_gram333_right := by decide +kernel

private def box27686_4_gram334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram333_left.bind (run row27686Orientation.signs 9 0x738287a1872173a882a7a37282a1a281a271))).map Grid.toRows)
private def box27686_4_gram334_run0 : Option (Grid 12) := box27686_4_gram334_run0Rows.map Grid.ofRows
private theorem box27686_4_gram334_run0_eq : (box27686_4_gram333_left.bind (run row27686Orientation.signs 9 0x738287a1872173a882a7a37282a1a281a271)) = box27686_4_gram334_run0 := by decide +kernel

private theorem box27686_4_gram334_run : box27686_4_gram333_left.bind (run row27686Orientation.signs 9 0x738287a1872173a882a7a37282a1a281a271) = box27686_4_gram334_run0 :=
  box27686_4_gram334_run0_eq

def box27686_4_gram334 : Tree 12 := .close 9 0x738287a1872173a882a7a37282a1a281a271
private theorem box27686_4_gram334_checked : box27686_4_gram334.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram333_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram334_run (by decide +kernel)

private def box27686_4_gram335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram333_right.bind (run row27686Orientation.signs 2 0xa4714371))).map Grid.toRows)
private def box27686_4_gram335_run0 : Option (Grid 12) := box27686_4_gram335_run0Rows.map Grid.ofRows
private theorem box27686_4_gram335_run0_eq : (box27686_4_gram333_right.bind (run row27686Orientation.signs 2 0xa4714371)) = box27686_4_gram335_run0 := by decide +kernel

private theorem box27686_4_gram335_run : box27686_4_gram333_right.bind (run row27686Orientation.signs 2 0xa4714371) = box27686_4_gram335_run0 :=
  box27686_4_gram335_run0_eq

private def box27686_4_gram335_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram335_run0 0 0 1 10 (86612758542120) false).map Grid.toRows)
private def box27686_4_gram335_left : Option (Grid 12) := box27686_4_gram335_leftRows.map Grid.ofRows
private theorem box27686_4_gram335_left_eq : splitChild? row27686Orientation.signs box27686_4_gram335_run0 0 0 1 10 (86612758542120) false = box27686_4_gram335_left := by decide +kernel

private def box27686_4_gram335_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram335_run0 0 0 1 10 (86612758542120) true).map Grid.toRows)
private def box27686_4_gram335_right : Option (Grid 12) := box27686_4_gram335_rightRows.map Grid.ofRows
private theorem box27686_4_gram335_right_eq : splitChild? row27686Orientation.signs box27686_4_gram335_run0 0 0 1 10 (86612758542120) true = box27686_4_gram335_right := by decide +kernel

private def box27686_4_gram336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram335_left.bind (run row27686Orientation.signs 12 0x81748493847287a142a143519821872154a182a1a281a271))).map Grid.toRows)
private def box27686_4_gram336_run0 : Option (Grid 12) := box27686_4_gram336_run0Rows.map Grid.ofRows
private theorem box27686_4_gram336_run0_eq : (box27686_4_gram335_left.bind (run row27686Orientation.signs 12 0x81748493847287a142a143519821872154a182a1a281a271)) = box27686_4_gram336_run0 := by decide +kernel

private theorem box27686_4_gram336_run : box27686_4_gram335_left.bind (run row27686Orientation.signs 12 0x81748493847287a142a143519821872154a182a1a281a271) = box27686_4_gram336_run0 :=
  box27686_4_gram336_run0_eq

def box27686_4_gram336 : Tree 12 := .close 12 0x81748493847287a142a143519821872154a182a1a281a271
private theorem box27686_4_gram336_checked : box27686_4_gram336.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram335_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram336_run (by decide +kernel)

private def box27686_4_gram337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram335_right.bind (run row27686Orientation.signs 22 0x9074978387a1403198a087a09830a98380734351a051a32187a0a073507375a154a1a471a271a051a941a341))).map Grid.toRows)
private def box27686_4_gram337_run0 : Option (Grid 12) := box27686_4_gram337_run0Rows.map Grid.ofRows
private theorem box27686_4_gram337_run0_eq : (box27686_4_gram335_right.bind (run row27686Orientation.signs 22 0x9074978387a1403198a087a09830a98380734351a051a32187a0a073507375a154a1a471a271a051a941a341)) = box27686_4_gram337_run0 := by decide +kernel

private theorem box27686_4_gram337_run : box27686_4_gram335_right.bind (run row27686Orientation.signs 22 0x9074978387a1403198a087a09830a98380734351a051a32187a0a073507375a154a1a471a271a051a941a341) = box27686_4_gram337_run0 :=
  box27686_4_gram337_run0_eq

def box27686_4_gram337 : Tree 12 := .close 22 0x9074978387a1403198a087a09830a98380734351a051a32187a0a073507375a154a1a471a271a051a941a341
private theorem box27686_4_gram337_checked : box27686_4_gram337.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram335_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram337_run (by decide +kernel)

def box27686_4_gram335 : Tree 12 := .split 2 0xa4714371 1 10 (86612758542120) box27686_4_gram336 box27686_4_gram337
private theorem box27686_4_gram335_checked : box27686_4_gram335.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram333_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram335_run box27686_4_gram335_left_eq box27686_4_gram335_right_eq box27686_4_gram336_checked box27686_4_gram337_checked

def box27686_4_gram333 : Tree 12 := .split 22 0x50213210a2738273807371328731923170317321213032109173713221303210213032109230823021303271 1 10 (62993015669375) box27686_4_gram334 box27686_4_gram335
private theorem box27686_4_gram333_checked : box27686_4_gram333.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram295_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram333_run box27686_4_gram333_left_eq box27686_4_gram333_right_eq box27686_4_gram334_checked box27686_4_gram335_checked

def box27686_4_gram295 : Tree 12 := .split 0 0x0 3 7 (59469459804884) box27686_4_gram296 box27686_4_gram333
theorem box27686_4_gram295_checked : box27686_4_gram295.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram294_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram295_run box27686_4_gram295_left_eq box27686_4_gram295_right_eq box27686_4_gram296_checked box27686_4_gram333_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
