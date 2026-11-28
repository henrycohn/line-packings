module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box29.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box29.Bounds

/-! # Gram checks for row 27686 on coherence interval 29

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_29_gram293_run : box27686_29_gram292_left.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram292_left :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram292_left

private def box27686_29_gram293_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram292_left 0 0 3 7 (-49098877097051) false).map Grid.toRows)
private def box27686_29_gram293_left : Option (Grid 12) := box27686_29_gram293_leftRows.map Grid.ofRows
private theorem box27686_29_gram293_left_eq : splitChild? row27686Orientation.signs box27686_29_gram292_left 0 0 3 7 (-49098877097051) false = box27686_29_gram293_left := by decide +kernel

private def box27686_29_gram293_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram292_left 0 0 3 7 (-49098877097051) true).map Grid.toRows)
private def box27686_29_gram293_right : Option (Grid 12) := box27686_29_gram293_rightRows.map Grid.ofRows
private theorem box27686_29_gram293_right_eq : splitChild? row27686Orientation.signs box27686_29_gram292_left 0 0 3 7 (-49098877097051) true = box27686_29_gram293_right := by decide +kernel

private theorem box27686_29_gram294_run : box27686_29_gram293_left.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram293_left :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram293_left

private def box27686_29_gram294_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram293_left 0 0 1 7 (-96827986068340) false).map Grid.toRows)
private def box27686_29_gram294_left : Option (Grid 12) := box27686_29_gram294_leftRows.map Grid.ofRows
private theorem box27686_29_gram294_left_eq : splitChild? row27686Orientation.signs box27686_29_gram293_left 0 0 1 7 (-96827986068340) false = box27686_29_gram294_left := by decide +kernel

private def box27686_29_gram294_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram293_left 0 0 1 7 (-96827986068340) true).map Grid.toRows)
private def box27686_29_gram294_right : Option (Grid 12) := box27686_29_gram294_rightRows.map Grid.ofRows
private theorem box27686_29_gram294_right_eq : splitChild? row27686Orientation.signs box27686_29_gram293_left 0 0 1 7 (-96827986068340) true = box27686_29_gram294_right := by decide +kernel

private def box27686_29_gram295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram294_left.bind (run row27686Orientation.signs 4 0x7341439191749731))).map Grid.toRows)
private def box27686_29_gram295_run0 : Option (Grid 12) := box27686_29_gram295_run0Rows.map Grid.ofRows
private theorem box27686_29_gram295_run0_eq : (box27686_29_gram294_left.bind (run row27686Orientation.signs 4 0x7341439191749731)) = box27686_29_gram295_run0 := by decide +kernel

private theorem box27686_29_gram295_run : box27686_29_gram294_left.bind (run row27686Orientation.signs 4 0x7341439191749731) = box27686_29_gram295_run0 :=
  box27686_29_gram295_run0_eq

def box27686_29_gram295 : Tree 12 := .close 4 0x7341439191749731
private theorem box27686_29_gram295_checked : box27686_29_gram295.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram294_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram295_run (by decide +kernel)

private def box27686_29_gram296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram294_right.bind (run row27686Orientation.signs 6 0x714343717341439191749731))).map Grid.toRows)
private def box27686_29_gram296_run0 : Option (Grid 12) := box27686_29_gram296_run0Rows.map Grid.ofRows
private theorem box27686_29_gram296_run0_eq : (box27686_29_gram294_right.bind (run row27686Orientation.signs 6 0x714343717341439191749731)) = box27686_29_gram296_run0 := by decide +kernel

private theorem box27686_29_gram296_run : box27686_29_gram294_right.bind (run row27686Orientation.signs 6 0x714343717341439191749731) = box27686_29_gram296_run0 :=
  box27686_29_gram296_run0_eq

def box27686_29_gram296 : Tree 12 := .close 6 0x714343717341439191749731
private theorem box27686_29_gram296_checked : box27686_29_gram296.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram294_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram296_run (by decide +kernel)

def box27686_29_gram294 : Tree 12 := .split 0 0x0 1 7 (-96827986068340) box27686_29_gram295 box27686_29_gram296
private theorem box27686_29_gram294_checked : box27686_29_gram294.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram293_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram294_run box27686_29_gram294_left_eq box27686_29_gram294_right_eq box27686_29_gram295_checked box27686_29_gram296_checked

private theorem box27686_29_gram297_run : box27686_29_gram293_right.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram293_right :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram293_right

private def box27686_29_gram297_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram293_right 0 0 1 7 (-96827986068340) false).map Grid.toRows)
private def box27686_29_gram297_left : Option (Grid 12) := box27686_29_gram297_leftRows.map Grid.ofRows
private theorem box27686_29_gram297_left_eq : splitChild? row27686Orientation.signs box27686_29_gram293_right 0 0 1 7 (-96827986068340) false = box27686_29_gram297_left := by decide +kernel

private def box27686_29_gram297_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram293_right 0 0 1 7 (-96827986068340) true).map Grid.toRows)
private def box27686_29_gram297_right : Option (Grid 12) := box27686_29_gram297_rightRows.map Grid.ofRows
private theorem box27686_29_gram297_right_eq : splitChild? row27686Orientation.signs box27686_29_gram293_right 0 0 1 7 (-96827986068340) true = box27686_29_gram297_right := by decide +kernel

private def box27686_29_gram298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram297_left.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_29_gram298_run0 : Option (Grid 12) := box27686_29_gram298_run0Rows.map Grid.ofRows
private theorem box27686_29_gram298_run0_eq : (box27686_29_gram297_left.bind (run row27686Orientation.signs 1 0x7031)) = box27686_29_gram298_run0 := by decide +kernel

private theorem box27686_29_gram298_run : box27686_29_gram297_left.bind (run row27686Orientation.signs 1 0x7031) = box27686_29_gram298_run0 :=
  box27686_29_gram298_run0_eq

private def box27686_29_gram298_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram298_run0 0 0 1 10 (51827411798673) false).map Grid.toRows)
private def box27686_29_gram298_left : Option (Grid 12) := box27686_29_gram298_leftRows.map Grid.ofRows
private theorem box27686_29_gram298_left_eq : splitChild? row27686Orientation.signs box27686_29_gram298_run0 0 0 1 10 (51827411798673) false = box27686_29_gram298_left := by decide +kernel

private def box27686_29_gram298_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram298_run0 0 0 1 10 (51827411798673) true).map Grid.toRows)
private def box27686_29_gram298_right : Option (Grid 12) := box27686_29_gram298_rightRows.map Grid.ofRows
private theorem box27686_29_gram298_right_eq : splitChild? row27686Orientation.signs box27686_29_gram298_run0 0 0 1 10 (51827411798673) true = box27686_29_gram298_right := by decide +kernel

private def box27686_29_gram299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram298_left.bind (run row27686Orientation.signs 13 0x81748493981091434371438184a78173807387a187a3a471a371))).map Grid.toRows)
private def box27686_29_gram299_run0 : Option (Grid 12) := box27686_29_gram299_run0Rows.map Grid.ofRows
private theorem box27686_29_gram299_run0_eq : (box27686_29_gram298_left.bind (run row27686Orientation.signs 13 0x81748493981091434371438184a78173807387a187a3a471a371)) = box27686_29_gram299_run0 := by decide +kernel

private theorem box27686_29_gram299_run : box27686_29_gram298_left.bind (run row27686Orientation.signs 13 0x81748493981091434371438184a78173807387a187a3a471a371) = box27686_29_gram299_run0 :=
  box27686_29_gram299_run0_eq

def box27686_29_gram299 : Tree 12 := .close 13 0x81748493981091434371438184a78173807387a187a3a471a371
private theorem box27686_29_gram299_checked : box27686_29_gram299.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram298_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram299_run (by decide +kernel)

private def box27686_29_gram300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram298_right.bind (run row27686Orientation.signs 18 0x9831917481748493978387a1987197418173914387a14371437587a375a154a1a471a371))).map Grid.toRows)
private def box27686_29_gram300_run0 : Option (Grid 12) := box27686_29_gram300_run0Rows.map Grid.ofRows
private theorem box27686_29_gram300_run0_eq : (box27686_29_gram298_right.bind (run row27686Orientation.signs 18 0x9831917481748493978387a1987197418173914387a14371437587a375a154a1a471a371)) = box27686_29_gram300_run0 := by decide +kernel

private theorem box27686_29_gram300_run : box27686_29_gram298_right.bind (run row27686Orientation.signs 18 0x9831917481748493978387a1987197418173914387a14371437587a375a154a1a471a371) = box27686_29_gram300_run0 :=
  box27686_29_gram300_run0_eq

def box27686_29_gram300 : Tree 12 := .close 18 0x9831917481748493978387a1987197418173914387a14371437587a375a154a1a471a371
private theorem box27686_29_gram300_checked : box27686_29_gram300.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram298_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram300_run (by decide +kernel)

def box27686_29_gram298 : Tree 12 := .split 1 0x7031 1 10 (51827411798673) box27686_29_gram299 box27686_29_gram300
private theorem box27686_29_gram298_checked : box27686_29_gram298.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram297_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram298_run box27686_29_gram298_left_eq box27686_29_gram298_right_eq box27686_29_gram299_checked box27686_29_gram300_checked

private def box27686_29_gram301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram297_right.bind (run row27686Orientation.signs 13 0x817387a1817387a1817387a184a7817387a187a3a471a3717031))).map Grid.toRows)
private def box27686_29_gram301_run0 : Option (Grid 12) := box27686_29_gram301_run0Rows.map Grid.ofRows
private theorem box27686_29_gram301_run0_eq : (box27686_29_gram297_right.bind (run row27686Orientation.signs 13 0x817387a1817387a1817387a184a7817387a187a3a471a3717031)) = box27686_29_gram301_run0 := by decide +kernel

private theorem box27686_29_gram301_run : box27686_29_gram297_right.bind (run row27686Orientation.signs 13 0x817387a1817387a1817387a184a7817387a187a3a471a3717031) = box27686_29_gram301_run0 :=
  box27686_29_gram301_run0_eq

private def box27686_29_gram301_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram301_run0 0 0 1 10 (51827411798673) false).map Grid.toRows)
private def box27686_29_gram301_left : Option (Grid 12) := box27686_29_gram301_leftRows.map Grid.ofRows
private theorem box27686_29_gram301_left_eq : splitChild? row27686Orientation.signs box27686_29_gram301_run0 0 0 1 10 (51827411798673) false = box27686_29_gram301_left := by decide +kernel

private def box27686_29_gram301_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram301_run0 0 0 1 10 (51827411798673) true).map Grid.toRows)
private def box27686_29_gram301_right : Option (Grid 12) := box27686_29_gram301_rightRows.map Grid.ofRows
private theorem box27686_29_gram301_right_eq : splitChild? row27686Orientation.signs box27686_29_gram301_run0 0 0 1 10 (51827411798673) true = box27686_29_gram301_right := by decide +kernel

private def box27686_29_gram302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram301_left.bind (run row27686Orientation.signs 15 0xa871874171848174849387a19840981081738073914343714381847187a1))).map Grid.toRows)
private def box27686_29_gram302_run0 : Option (Grid 12) := box27686_29_gram302_run0Rows.map Grid.ofRows
private theorem box27686_29_gram302_run0_eq : (box27686_29_gram301_left.bind (run row27686Orientation.signs 15 0xa871874171848174849387a19840981081738073914343714381847187a1)) = box27686_29_gram302_run0 := by decide +kernel

private theorem box27686_29_gram302_run : box27686_29_gram301_left.bind (run row27686Orientation.signs 15 0xa871874171848174849387a19840981081738073914343714381847187a1) = box27686_29_gram302_run0 :=
  box27686_29_gram302_run0_eq

def box27686_29_gram302 : Tree 12 := .close 15 0xa871874171848174849387a19840981081738073914343714381847187a1
private theorem box27686_29_gram302_checked : box27686_29_gram302.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram301_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram302_run (by decide +kernel)

private def box27686_29_gram303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram301_right.bind (run row27686Orientation.signs 27 0x71a881a771848174849387a14371874171848174849387a184719840981081738073914387a1847143714375817387a175a154a1a471))).map Grid.toRows)
private def box27686_29_gram303_run0 : Option (Grid 12) := box27686_29_gram303_run0Rows.map Grid.ofRows
private theorem box27686_29_gram303_run0_eq : (box27686_29_gram301_right.bind (run row27686Orientation.signs 27 0x71a881a771848174849387a14371874171848174849387a184719840981081738073914387a1847143714375817387a175a154a1a471)) = box27686_29_gram303_run0 := by decide +kernel

private theorem box27686_29_gram303_run : box27686_29_gram301_right.bind (run row27686Orientation.signs 27 0x71a881a771848174849387a14371874171848174849387a184719840981081738073914387a1847143714375817387a175a154a1a471) = box27686_29_gram303_run0 :=
  box27686_29_gram303_run0_eq

def box27686_29_gram303 : Tree 12 := .close 27 0x71a881a771848174849387a14371874171848174849387a184719840981081738073914387a1847143714375817387a175a154a1a471
private theorem box27686_29_gram303_checked : box27686_29_gram303.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram301_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram303_run (by decide +kernel)

def box27686_29_gram301 : Tree 12 := .split 13 0x817387a1817387a1817387a184a7817387a187a3a471a3717031 1 10 (51827411798673) box27686_29_gram302 box27686_29_gram303
private theorem box27686_29_gram301_checked : box27686_29_gram301.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram297_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram301_run box27686_29_gram301_left_eq box27686_29_gram301_right_eq box27686_29_gram302_checked box27686_29_gram303_checked

def box27686_29_gram297 : Tree 12 := .split 0 0x0 1 7 (-96827986068340) box27686_29_gram298 box27686_29_gram301
private theorem box27686_29_gram297_checked : box27686_29_gram297.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram293_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram297_run box27686_29_gram297_left_eq box27686_29_gram297_right_eq box27686_29_gram298_checked box27686_29_gram301_checked

def box27686_29_gram293 : Tree 12 := .split 0 0x0 3 7 (-49098877097051) box27686_29_gram294 box27686_29_gram297
theorem box27686_29_gram293_checked : box27686_29_gram293.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram292_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram293_run box27686_29_gram293_left_eq box27686_29_gram293_right_eq box27686_29_gram294_checked box27686_29_gram297_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
