module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box30.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box30.Bounds

/-! # Gram checks for row 27686 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_30_gram293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram292_left.bind (run row27686Orientation.signs 1 0x75a3))).map Grid.toRows)
private def box27686_30_gram293_run0 : Option (Grid 12) := box27686_30_gram293_run0Rows.map Grid.ofRows
private theorem box27686_30_gram293_run0_eq : (box27686_30_gram292_left.bind (run row27686Orientation.signs 1 0x75a3)) = box27686_30_gram293_run0 := by decide +kernel

private theorem box27686_30_gram293_run : box27686_30_gram292_left.bind (run row27686Orientation.signs 1 0x75a3) = box27686_30_gram293_run0 :=
  box27686_30_gram293_run0_eq

private def box27686_30_gram293_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram293_run0 0 0 1 10 (97240534856990) false).map Grid.toRows)
private def box27686_30_gram293_left : Option (Grid 12) := box27686_30_gram293_leftRows.map Grid.ofRows
private theorem box27686_30_gram293_left_eq : splitChild? row27686Orientation.signs box27686_30_gram293_run0 0 0 1 10 (97240534856990) false = box27686_30_gram293_left := by decide +kernel

private def box27686_30_gram293_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram293_run0 0 0 1 10 (97240534856990) true).map Grid.toRows)
private def box27686_30_gram293_right : Option (Grid 12) := box27686_30_gram293_rightRows.map Grid.ofRows
private theorem box27686_30_gram293_right_eq : splitChild? row27686Orientation.signs box27686_30_gram293_run0 0 0 1 10 (97240534856990) true = box27686_30_gram293_right := by decide +kernel

private def box27686_30_gram294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram293_left.bind (run row27686Orientation.signs 5 0x4375537175a154a1a471))).map Grid.toRows)
private def box27686_30_gram294_run0 : Option (Grid 12) := box27686_30_gram294_run0Rows.map Grid.ofRows
private theorem box27686_30_gram294_run0_eq : (box27686_30_gram293_left.bind (run row27686Orientation.signs 5 0x4375537175a154a1a471)) = box27686_30_gram294_run0 := by decide +kernel

private theorem box27686_30_gram294_run : box27686_30_gram293_left.bind (run row27686Orientation.signs 5 0x4375537175a154a1a471) = box27686_30_gram294_run0 :=
  box27686_30_gram294_run0_eq

private def box27686_30_gram294_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram294_run0 0 0 1 7 (-97240534856991) false).map Grid.toRows)
private def box27686_30_gram294_left : Option (Grid 12) := box27686_30_gram294_leftRows.map Grid.ofRows
private theorem box27686_30_gram294_left_eq : splitChild? row27686Orientation.signs box27686_30_gram294_run0 0 0 1 7 (-97240534856991) false = box27686_30_gram294_left := by decide +kernel

private def box27686_30_gram294_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram294_run0 0 0 1 7 (-97240534856991) true).map Grid.toRows)
private def box27686_30_gram294_right : Option (Grid 12) := box27686_30_gram294_rightRows.map Grid.ofRows
private theorem box27686_30_gram294_right_eq : splitChild? row27686Orientation.signs box27686_30_gram294_run0 0 0 1 7 (-97240534856991) true = box27686_30_gram294_right := by decide +kernel

private def box27686_30_gram295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram294_left.bind (run row27686Orientation.signs 1 0x7341))).map Grid.toRows)
private def box27686_30_gram295_run0 : Option (Grid 12) := box27686_30_gram295_run0Rows.map Grid.ofRows
private theorem box27686_30_gram295_run0_eq : (box27686_30_gram294_left.bind (run row27686Orientation.signs 1 0x7341)) = box27686_30_gram295_run0 := by decide +kernel

private theorem box27686_30_gram295_run : box27686_30_gram294_left.bind (run row27686Orientation.signs 1 0x7341) = box27686_30_gram295_run0 :=
  box27686_30_gram295_run0_eq

def box27686_30_gram295 : Tree 12 := .close 1 0x7341
private theorem box27686_30_gram295_checked : box27686_30_gram295.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram294_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram295_run (by decide +kernel)

private def box27686_30_gram296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram294_right.bind (run row27686Orientation.signs 3 0x714343717341))).map Grid.toRows)
private def box27686_30_gram296_run0 : Option (Grid 12) := box27686_30_gram296_run0Rows.map Grid.ofRows
private theorem box27686_30_gram296_run0_eq : (box27686_30_gram294_right.bind (run row27686Orientation.signs 3 0x714343717341)) = box27686_30_gram296_run0 := by decide +kernel

private theorem box27686_30_gram296_run : box27686_30_gram294_right.bind (run row27686Orientation.signs 3 0x714343717341) = box27686_30_gram296_run0 :=
  box27686_30_gram296_run0_eq

def box27686_30_gram296 : Tree 12 := .close 3 0x714343717341
private theorem box27686_30_gram296_checked : box27686_30_gram296.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram294_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram296_run (by decide +kernel)

def box27686_30_gram294 : Tree 12 := .split 5 0x4375537175a154a1a471 1 7 (-97240534856991) box27686_30_gram295 box27686_30_gram296
private theorem box27686_30_gram294_checked : box27686_30_gram294.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram293_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram294_run box27686_30_gram294_left_eq box27686_30_gram294_right_eq box27686_30_gram295_checked box27686_30_gram296_checked

private def box27686_30_gram297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram293_right.bind (run row27686Orientation.signs 9 0x31747143437171434371437575a154a1a471))).map Grid.toRows)
private def box27686_30_gram297_run0 : Option (Grid 12) := box27686_30_gram297_run0Rows.map Grid.ofRows
private theorem box27686_30_gram297_run0_eq : (box27686_30_gram293_right.bind (run row27686Orientation.signs 9 0x31747143437171434371437575a154a1a471)) = box27686_30_gram297_run0 := by decide +kernel

private theorem box27686_30_gram297_run : box27686_30_gram293_right.bind (run row27686Orientation.signs 9 0x31747143437171434371437575a154a1a471) = box27686_30_gram297_run0 :=
  box27686_30_gram297_run0_eq

def box27686_30_gram297 : Tree 12 := .close 9 0x31747143437171434371437575a154a1a471
private theorem box27686_30_gram297_checked : box27686_30_gram297.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram293_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram297_run (by decide +kernel)

def box27686_30_gram293 : Tree 12 := .split 1 0x75a3 1 10 (97240534856990) box27686_30_gram294 box27686_30_gram297
theorem box27686_30_gram293_checked : box27686_30_gram293.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram292_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram293_run box27686_30_gram293_left_eq box27686_30_gram293_right_eq box27686_30_gram294_checked box27686_30_gram297_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
