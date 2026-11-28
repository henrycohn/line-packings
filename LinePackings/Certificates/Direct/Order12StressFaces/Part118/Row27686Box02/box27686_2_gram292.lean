module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box02.Bounds

/-! # Gram checks for row 27686 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_2_gram292_run : box27686_2_gram250_right.bind (run row27686Orientation.signs 0 0x0) = box27686_2_gram250_right :=
  run_from_zero row27686Orientation.signs 0 box27686_2_gram250_right

private def box27686_2_gram292_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram250_right 0 0 3 7 (58779072844155) false).map Grid.toRows)
private def box27686_2_gram292_left : Option (Grid 12) := box27686_2_gram292_leftRows.map Grid.ofRows
private theorem box27686_2_gram292_left_eq : splitChild? row27686Orientation.signs box27686_2_gram250_right 0 0 3 7 (58779072844155) false = box27686_2_gram292_left := by decide +kernel

private def box27686_2_gram292_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram250_right 0 0 3 7 (58779072844155) true).map Grid.toRows)
private def box27686_2_gram292_right : Option (Grid 12) := box27686_2_gram292_rightRows.map Grid.ofRows
private theorem box27686_2_gram292_right_eq : splitChild? row27686Orientation.signs box27686_2_gram250_right 0 0 3 7 (58779072844155) true = box27686_2_gram292_right := by decide +kernel

private theorem box27686_2_gram293_run : box27686_2_gram292_left.bind (run row27686Orientation.signs 0 0x0) = box27686_2_gram292_left :=
  run_from_zero row27686Orientation.signs 0 box27686_2_gram292_left

private def box27686_2_gram293_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram292_left 0 0 1 7 (-156926711306594) false).map Grid.toRows)
private def box27686_2_gram293_left : Option (Grid 12) := box27686_2_gram293_leftRows.map Grid.ofRows
private theorem box27686_2_gram293_left_eq : splitChild? row27686Orientation.signs box27686_2_gram292_left 0 0 1 7 (-156926711306594) false = box27686_2_gram293_left := by decide +kernel

private def box27686_2_gram293_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram292_left 0 0 1 7 (-156926711306594) true).map Grid.toRows)
private def box27686_2_gram293_right : Option (Grid 12) := box27686_2_gram293_rightRows.map Grid.ofRows
private theorem box27686_2_gram293_right_eq : splitChild? row27686Orientation.signs box27686_2_gram292_left 0 0 1 7 (-156926711306594) true = box27686_2_gram293_right := by decide +kernel

private def box27686_2_gram294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram293_left.bind (run row27686Orientation.signs 2 0x31203271))).map Grid.toRows)
private def box27686_2_gram294_run0 : Option (Grid 12) := box27686_2_gram294_run0Rows.map Grid.ofRows
private theorem box27686_2_gram294_run0_eq : (box27686_2_gram293_left.bind (run row27686Orientation.signs 2 0x31203271)) = box27686_2_gram294_run0 := by decide +kernel

private theorem box27686_2_gram294_run : box27686_2_gram293_left.bind (run row27686Orientation.signs 2 0x31203271) = box27686_2_gram294_run0 :=
  box27686_2_gram294_run0_eq

def box27686_2_gram294 : Tree 12 := .close 2 0x31203271
private theorem box27686_2_gram294_checked : box27686_2_gram294.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram293_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram294_run (by decide +kernel)

private theorem box27686_2_gram295_run : box27686_2_gram293_right.bind (run row27686Orientation.signs 0 0x0) = box27686_2_gram293_right :=
  run_from_zero row27686Orientation.signs 0 box27686_2_gram293_right

private def box27686_2_gram295_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram293_right 0 0 1 10 (156926711306594) false).map Grid.toRows)
private def box27686_2_gram295_left : Option (Grid 12) := box27686_2_gram295_leftRows.map Grid.ofRows
private theorem box27686_2_gram295_left_eq : splitChild? row27686Orientation.signs box27686_2_gram293_right 0 0 1 10 (156926711306594) false = box27686_2_gram295_left := by decide +kernel

private def box27686_2_gram295_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram293_right 0 0 1 10 (156926711306594) true).map Grid.toRows)
private def box27686_2_gram295_right : Option (Grid 12) := box27686_2_gram295_rightRows.map Grid.ofRows
private theorem box27686_2_gram295_right_eq : splitChild? row27686Orientation.signs box27686_2_gram293_right 0 0 1 10 (156926711306594) true = box27686_2_gram295_right := by decide +kernel

private def box27686_2_gram296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram295_left.bind (run row27686Orientation.signs 4 0x4351a94154a1a471))).map Grid.toRows)
private def box27686_2_gram296_run0 : Option (Grid 12) := box27686_2_gram296_run0Rows.map Grid.ofRows
private theorem box27686_2_gram296_run0_eq : (box27686_2_gram295_left.bind (run row27686Orientation.signs 4 0x4351a94154a1a471)) = box27686_2_gram296_run0 := by decide +kernel

private theorem box27686_2_gram296_run : box27686_2_gram295_left.bind (run row27686Orientation.signs 4 0x4351a94154a1a471) = box27686_2_gram296_run0 :=
  box27686_2_gram296_run0_eq

private def box27686_2_gram296_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram296_run0 0 0 3 7 (34518578818362) false).map Grid.toRows)
private def box27686_2_gram296_left : Option (Grid 12) := box27686_2_gram296_leftRows.map Grid.ofRows
private theorem box27686_2_gram296_left_eq : splitChild? row27686Orientation.signs box27686_2_gram296_run0 0 0 3 7 (34518578818362) false = box27686_2_gram296_left := by decide +kernel

private def box27686_2_gram296_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram296_run0 0 0 3 7 (34518578818362) true).map Grid.toRows)
private def box27686_2_gram296_right : Option (Grid 12) := box27686_2_gram296_rightRows.map Grid.ofRows
private theorem box27686_2_gram296_right_eq : splitChild? row27686Orientation.signs box27686_2_gram296_run0 0 0 3 7 (34518578818362) true = box27686_2_gram296_right := by decide +kernel

private theorem box27686_2_gram297_run : box27686_2_gram296_left.bind (run row27686Orientation.signs 0 0x0) = box27686_2_gram296_left :=
  run_from_zero row27686Orientation.signs 0 box27686_2_gram296_left

private def box27686_2_gram297_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram296_left 0 0 1 7 (-133219048460435) false).map Grid.toRows)
private def box27686_2_gram297_left : Option (Grid 12) := box27686_2_gram297_leftRows.map Grid.ofRows
private theorem box27686_2_gram297_left_eq : splitChild? row27686Orientation.signs box27686_2_gram296_left 0 0 1 7 (-133219048460435) false = box27686_2_gram297_left := by decide +kernel

private def box27686_2_gram297_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram296_left 0 0 1 7 (-133219048460435) true).map Grid.toRows)
private def box27686_2_gram297_right : Option (Grid 12) := box27686_2_gram297_rightRows.map Grid.ofRows
private theorem box27686_2_gram297_right_eq : splitChild? row27686Orientation.signs box27686_2_gram296_left 0 0 1 7 (-133219048460435) true = box27686_2_gram297_right := by decide +kernel

private def box27686_2_gram298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram297_left.bind (run row27686Orientation.signs 11 0x9740907340319740437143759574507375a175317031))).map Grid.toRows)
private def box27686_2_gram298_run0 : Option (Grid 12) := box27686_2_gram298_run0Rows.map Grid.ofRows
private theorem box27686_2_gram298_run0_eq : (box27686_2_gram297_left.bind (run row27686Orientation.signs 11 0x9740907340319740437143759574507375a175317031)) = box27686_2_gram298_run0 := by decide +kernel

private theorem box27686_2_gram298_run : box27686_2_gram297_left.bind (run row27686Orientation.signs 11 0x9740907340319740437143759574507375a175317031) = box27686_2_gram298_run0 :=
  box27686_2_gram298_run0_eq

private def box27686_2_gram298_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram298_run0 0 0 1 10 (133219048460435) false).map Grid.toRows)
private def box27686_2_gram298_left : Option (Grid 12) := box27686_2_gram298_leftRows.map Grid.ofRows
private theorem box27686_2_gram298_left_eq : splitChild? row27686Orientation.signs box27686_2_gram298_run0 0 0 1 10 (133219048460435) false = box27686_2_gram298_left := by decide +kernel

private def box27686_2_gram298_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram298_run0 0 0 1 10 (133219048460435) true).map Grid.toRows)
private def box27686_2_gram298_right : Option (Grid 12) := box27686_2_gram298_rightRows.map Grid.ofRows
private theorem box27686_2_gram298_right_eq : splitChild? row27686Orientation.signs box27686_2_gram298_run0 0 0 1 10 (133219048460435) true = box27686_2_gram298_right := by decide +kernel

private def box27686_2_gram299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram298_left.bind (run row27686Orientation.signs 32 0xa094a983a073a341a490984080a984a787938493a9838073a490987087a3a98380734351a341a490a94087a3a98398535471a041a370957375a1a471a051a341))).map Grid.toRows)
private def box27686_2_gram299_run0 : Option (Grid 12) := box27686_2_gram299_run0Rows.map Grid.ofRows
private theorem box27686_2_gram299_run0_eq : (box27686_2_gram298_left.bind (run row27686Orientation.signs 32 0xa094a983a073a341a490984080a984a787938493a9838073a490987087a3a98380734351a341a490a94087a3a98398535471a041a370957375a1a471a051a341)) = box27686_2_gram299_run0 := by decide +kernel

private theorem box27686_2_gram299_run : box27686_2_gram298_left.bind (run row27686Orientation.signs 32 0xa094a983a073a341a490984080a984a787938493a9838073a490987087a3a98380734351a341a490a94087a3a98398535471a041a370957375a1a471a051a341) = box27686_2_gram299_run0 :=
  box27686_2_gram299_run0_eq

def box27686_2_gram299 : Tree 12 := .close 32 0xa094a983a073a341a490984080a984a787938493a9838073a490987087a3a98380734351a341a490a94087a3a98398535471a041a370957375a1a471a051a341
private theorem box27686_2_gram299_checked : box27686_2_gram299.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram298_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram299_run (by decide +kernel)

private def box27686_2_gram300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram298_right.bind (run row27686Orientation.signs 14 0xa983a341a4909870a94087a380a3a983a073a37575a1a471a051a341))).map Grid.toRows)
private def box27686_2_gram300_run0 : Option (Grid 12) := box27686_2_gram300_run0Rows.map Grid.ofRows
private theorem box27686_2_gram300_run0_eq : (box27686_2_gram298_right.bind (run row27686Orientation.signs 14 0xa983a341a4909870a94087a380a3a983a073a37575a1a471a051a341)) = box27686_2_gram300_run0 := by decide +kernel

private theorem box27686_2_gram300_run : box27686_2_gram298_right.bind (run row27686Orientation.signs 14 0xa983a341a4909870a94087a380a3a983a073a37575a1a471a051a341) = box27686_2_gram300_run0 :=
  box27686_2_gram300_run0_eq

def box27686_2_gram300 : Tree 12 := .close 14 0xa983a341a4909870a94087a380a3a983a073a37575a1a471a051a341
private theorem box27686_2_gram300_checked : box27686_2_gram300.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram298_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram300_run (by decide +kernel)

def box27686_2_gram298 : Tree 12 := .split 11 0x9740907340319740437143759574507375a175317031 1 10 (133219048460435) box27686_2_gram299 box27686_2_gram300
private theorem box27686_2_gram298_checked : box27686_2_gram298.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram297_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram298_run box27686_2_gram298_left_eq box27686_2_gram298_right_eq box27686_2_gram299_checked box27686_2_gram300_checked

private def box27686_2_gram301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram297_right.bind (run row27686Orientation.signs 7 0x97404031507375a1437197417031))).map Grid.toRows)
private def box27686_2_gram301_run0 : Option (Grid 12) := box27686_2_gram301_run0Rows.map Grid.ofRows
private theorem box27686_2_gram301_run0_eq : (box27686_2_gram297_right.bind (run row27686Orientation.signs 7 0x97404031507375a1437197417031)) = box27686_2_gram301_run0 := by decide +kernel

private theorem box27686_2_gram301_run : box27686_2_gram297_right.bind (run row27686Orientation.signs 7 0x97404031507375a1437197417031) = box27686_2_gram301_run0 :=
  box27686_2_gram301_run0_eq

private def box27686_2_gram301_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram301_run0 0 0 1 10 (133219048460435) false).map Grid.toRows)
private def box27686_2_gram301_left : Option (Grid 12) := box27686_2_gram301_leftRows.map Grid.ofRows
private theorem box27686_2_gram301_left_eq : splitChild? row27686Orientation.signs box27686_2_gram301_run0 0 0 1 10 (133219048460435) false = box27686_2_gram301_left := by decide +kernel

private def box27686_2_gram301_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram301_run0 0 0 1 10 (133219048460435) true).map Grid.toRows)
private def box27686_2_gram301_right : Option (Grid 12) := box27686_2_gram301_rightRows.map Grid.ofRows
private theorem box27686_2_gram301_right_eq : splitChild? row27686Orientation.signs box27686_2_gram301_run0 0 0 1 10 (133219048460435) true = box27686_2_gram301_right := by decide +kernel

private def box27686_2_gram302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram301_left.bind (run row27686Orientation.signs 5 0xa34175a154a1a471a051))).map Grid.toRows)
private def box27686_2_gram302_run0 : Option (Grid 12) := box27686_2_gram302_run0Rows.map Grid.ofRows
private theorem box27686_2_gram302_run0_eq : (box27686_2_gram301_left.bind (run row27686Orientation.signs 5 0xa34175a154a1a471a051)) = box27686_2_gram302_run0 := by decide +kernel

private theorem box27686_2_gram302_run : box27686_2_gram301_left.bind (run row27686Orientation.signs 5 0xa34175a154a1a471a051) = box27686_2_gram302_run0 :=
  box27686_2_gram302_run0_eq

private def box27686_2_gram302_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram302_run0 0 0 3 7 (22388331805466) false).map Grid.toRows)
private def box27686_2_gram302_left : Option (Grid 12) := box27686_2_gram302_leftRows.map Grid.ofRows
private theorem box27686_2_gram302_left_eq : splitChild? row27686Orientation.signs box27686_2_gram302_run0 0 0 3 7 (22388331805466) false = box27686_2_gram302_left := by decide +kernel

private def box27686_2_gram302_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram302_run0 0 0 3 7 (22388331805466) true).map Grid.toRows)
private def box27686_2_gram302_right : Option (Grid 12) := box27686_2_gram302_rightRows.map Grid.ofRows
private theorem box27686_2_gram302_right_eq : splitChild? row27686Orientation.signs box27686_2_gram302_run0 0 0 3 7 (22388331805466) true = box27686_2_gram302_right := by decide +kernel

private def box27686_2_gram303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram302_left.bind (run row27686Orientation.signs 32 0x30a880a7a097a38790a4a09497a387a38793a983a07390738073a341a490a940984084a787a387938493a983a073a341a490a9409840974084a58493a98385739073807398714031974087a39173a0739073a37143717031))).map Grid.toRows)
private def box27686_2_gram303_run0 : Option (Grid 12) := box27686_2_gram303_run0Rows.map Grid.ofRows
private theorem box27686_2_gram303_run0_eq : (box27686_2_gram302_left.bind (run row27686Orientation.signs 32 0x30a880a7a097a38790a4a09497a387a38793a983a07390738073a341a490a940984084a787a387938493a983a073a341a490a9409840974084a58493a98385739073807398714031974087a39173a0739073a37143717031)) = box27686_2_gram303_run0 := by decide +kernel

private def box27686_2_gram303_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram303_run0.bind (run row27686Orientation.signs 12 0x30a880a7a097a38790a4a09497a387a38793a983a0739073))).map Grid.toRows)
private def box27686_2_gram303_run32 : Option (Grid 12) := box27686_2_gram303_run32Rows.map Grid.ofRows
private theorem box27686_2_gram303_run32_eq : (box27686_2_gram303_run0.bind (run row27686Orientation.signs 12 0x30a880a7a097a38790a4a09497a387a38793a983a0739073)) = box27686_2_gram303_run32 := by decide +kernel

private theorem box27686_2_gram303_run : box27686_2_gram302_left.bind (run row27686Orientation.signs 44 0x30a880a7a097a38790a4a09497a387a38793a983a07390738073a341a490a940984084a787a387938493a983a073a341a490a9409840974084a58493a98385739073807398714031974087a39173a0739073a37143717031) = box27686_2_gram303_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x30a880a7a097a38790a4a09497a387a38793a983a07390738073a341a490a940984084a787a387938493a983a073a341a490a9409840974084a58493a98385739073807398714031974087a39173a0739073a37143717031 box27686_2_gram303_run0_eq (box27686_2_gram303_run32_eq)

def box27686_2_gram303 : Tree 12 := .close 44 0x30a880a7a097a38790a4a09497a387a38793a983a07390738073a341a490a940984084a787a387938493a983a073a341a490a9409840974084a58493a98385739073807398714031974087a39173a0739073a37143717031
private theorem box27686_2_gram303_checked : box27686_2_gram303.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram302_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram303_run (by decide +kernel)

private def box27686_2_gram304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram302_right.bind (run row27686Orientation.signs 21 0xa094a983a0739871a341a490974087a3a9839173a07390739871a3414031a940974087a3917343717031))).map Grid.toRows)
private def box27686_2_gram304_run0 : Option (Grid 12) := box27686_2_gram304_run0Rows.map Grid.ofRows
private theorem box27686_2_gram304_run0_eq : (box27686_2_gram302_right.bind (run row27686Orientation.signs 21 0xa094a983a0739871a341a490974087a3a9839173a07390739871a3414031a940974087a3917343717031)) = box27686_2_gram304_run0 := by decide +kernel

private theorem box27686_2_gram304_run : box27686_2_gram302_right.bind (run row27686Orientation.signs 21 0xa094a983a0739871a341a490974087a3a9839173a07390739871a3414031a940974087a3917343717031) = box27686_2_gram304_run0 :=
  box27686_2_gram304_run0_eq

def box27686_2_gram304 : Tree 12 := .close 21 0xa094a983a0739871a341a490974087a3a9839173a07390739871a3414031a940974087a3917343717031
private theorem box27686_2_gram304_checked : box27686_2_gram304.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram302_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram304_run (by decide +kernel)

def box27686_2_gram302 : Tree 12 := .split 5 0xa34175a154a1a471a051 3 7 (22388331805466) box27686_2_gram303 box27686_2_gram304
private theorem box27686_2_gram302_checked : box27686_2_gram302.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram301_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram302_run box27686_2_gram302_left_eq box27686_2_gram302_right_eq box27686_2_gram303_checked box27686_2_gram304_checked

private def box27686_2_gram305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram301_right.bind (run row27686Orientation.signs 3 0xa341a471a051))).map Grid.toRows)
private def box27686_2_gram305_run0 : Option (Grid 12) := box27686_2_gram305_run0Rows.map Grid.ofRows
private theorem box27686_2_gram305_run0_eq : (box27686_2_gram301_right.bind (run row27686Orientation.signs 3 0xa341a471a051)) = box27686_2_gram305_run0 := by decide +kernel

private theorem box27686_2_gram305_run : box27686_2_gram301_right.bind (run row27686Orientation.signs 3 0xa341a471a051) = box27686_2_gram305_run0 :=
  box27686_2_gram305_run0_eq

private def box27686_2_gram305_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram305_run0 0 0 3 7 (22388331805466) false).map Grid.toRows)
private def box27686_2_gram305_left : Option (Grid 12) := box27686_2_gram305_leftRows.map Grid.ofRows
private theorem box27686_2_gram305_left_eq : splitChild? row27686Orientation.signs box27686_2_gram305_run0 0 0 3 7 (22388331805466) false = box27686_2_gram305_left := by decide +kernel

private def box27686_2_gram305_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram305_run0 0 0 3 7 (22388331805466) true).map Grid.toRows)
private def box27686_2_gram305_right : Option (Grid 12) := box27686_2_gram305_rightRows.map Grid.ofRows
private theorem box27686_2_gram305_right_eq : splitChild? row27686Orientation.signs box27686_2_gram305_run0 0 0 3 7 (22388331805466) true = box27686_2_gram305_right := by decide +kernel

private def box27686_2_gram306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram305_left.bind (run row27686Orientation.signs 4 0x974087a391737031))).map Grid.toRows)
private def box27686_2_gram306_run0 : Option (Grid 12) := box27686_2_gram306_run0Rows.map Grid.ofRows
private theorem box27686_2_gram306_run0_eq : (box27686_2_gram305_left.bind (run row27686Orientation.signs 4 0x974087a391737031)) = box27686_2_gram306_run0 := by decide +kernel

private theorem box27686_2_gram306_run : box27686_2_gram305_left.bind (run row27686Orientation.signs 4 0x974087a391737031) = box27686_2_gram306_run0 :=
  box27686_2_gram306_run0_eq

private def box27686_2_gram306_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram306_run0 0 0 1 7 (-121365217037356) false).map Grid.toRows)
private def box27686_2_gram306_left : Option (Grid 12) := box27686_2_gram306_leftRows.map Grid.ofRows
private theorem box27686_2_gram306_left_eq : splitChild? row27686Orientation.signs box27686_2_gram306_run0 0 0 1 7 (-121365217037356) false = box27686_2_gram306_left := by decide +kernel

private def box27686_2_gram306_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram306_run0 0 0 1 7 (-121365217037356) true).map Grid.toRows)
private def box27686_2_gram306_right : Option (Grid 12) := box27686_2_gram306_rightRows.map Grid.ofRows
private theorem box27686_2_gram306_right_eq : splitChild? row27686Orientation.signs box27686_2_gram306_run0 0 0 1 7 (-121365217037356) true = box27686_2_gram306_right := by decide +kernel

private def box27686_2_gram307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram306_left.bind (run row27686Orientation.signs 19 0xa094a983a073a341403198a0a490a9409810a983a0739073807391439871a471a37143717031))).map Grid.toRows)
private def box27686_2_gram307_run0 : Option (Grid 12) := box27686_2_gram307_run0Rows.map Grid.ofRows
private theorem box27686_2_gram307_run0_eq : (box27686_2_gram306_left.bind (run row27686Orientation.signs 19 0xa094a983a073a341403198a0a490a9409810a983a0739073807391439871a471a37143717031)) = box27686_2_gram307_run0 := by decide +kernel

private theorem box27686_2_gram307_run : box27686_2_gram306_left.bind (run row27686Orientation.signs 19 0xa094a983a073a341403198a0a490a9409810a983a0739073807391439871a471a37143717031) = box27686_2_gram307_run0 :=
  box27686_2_gram307_run0_eq

def box27686_2_gram307 : Tree 12 := .close 19 0xa094a983a073a341403198a0a490a9409810a983a0739073807391439871a471a37143717031
private theorem box27686_2_gram307_checked : box27686_2_gram307.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram306_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram307_run (by decide +kernel)

private def box27686_2_gram308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram306_right.bind (run row27686Orientation.signs 28 0x52b6b2a3b573a273a341a490b3a9b398a983b783987352733270a940984084a7b79487a387938493a0739073807375a19871a471a3717031))).map Grid.toRows)
private def box27686_2_gram308_run0 : Option (Grid 12) := box27686_2_gram308_run0Rows.map Grid.ofRows
private theorem box27686_2_gram308_run0_eq : (box27686_2_gram306_right.bind (run row27686Orientation.signs 28 0x52b6b2a3b573a273a341a490b3a9b398a983b783987352733270a940984084a7b79487a387938493a0739073807375a19871a471a3717031)) = box27686_2_gram308_run0 := by decide +kernel

private theorem box27686_2_gram308_run : box27686_2_gram306_right.bind (run row27686Orientation.signs 28 0x52b6b2a3b573a273a341a490b3a9b398a983b783987352733270a940984084a7b79487a387938493a0739073807375a19871a471a3717031) = box27686_2_gram308_run0 :=
  box27686_2_gram308_run0_eq

def box27686_2_gram308 : Tree 12 := .close 28 0x52b6b2a3b573a273a341a490b3a9b398a983b783987352733270a940984084a7b79487a387938493a0739073807375a19871a471a3717031
private theorem box27686_2_gram308_checked : box27686_2_gram308.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram306_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram308_run (by decide +kernel)

def box27686_2_gram306 : Tree 12 := .split 4 0x974087a391737031 1 7 (-121365217037356) box27686_2_gram307 box27686_2_gram308
private theorem box27686_2_gram306_checked : box27686_2_gram306.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram305_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram306_run box27686_2_gram306_left_eq box27686_2_gram306_right_eq box27686_2_gram307_checked box27686_2_gram308_checked

private def box27686_2_gram309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram305_right.bind (run row27686Orientation.signs 16 0x8793984084a78793849398718790917390738073974087a3a341403143717031))).map Grid.toRows)
private def box27686_2_gram309_run0 : Option (Grid 12) := box27686_2_gram309_run0Rows.map Grid.ofRows
private theorem box27686_2_gram309_run0_eq : (box27686_2_gram305_right.bind (run row27686Orientation.signs 16 0x8793984084a78793849398718790917390738073974087a3a341403143717031)) = box27686_2_gram309_run0 := by decide +kernel

private theorem box27686_2_gram309_run : box27686_2_gram305_right.bind (run row27686Orientation.signs 16 0x8793984084a78793849398718790917390738073974087a3a341403143717031) = box27686_2_gram309_run0 :=
  box27686_2_gram309_run0_eq

private def box27686_2_gram309_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram309_run0 0 0 1 7 (-121365217037356) false).map Grid.toRows)
private def box27686_2_gram309_left : Option (Grid 12) := box27686_2_gram309_leftRows.map Grid.ofRows
private theorem box27686_2_gram309_left_eq : splitChild? row27686Orientation.signs box27686_2_gram309_run0 0 0 1 7 (-121365217037356) false = box27686_2_gram309_left := by decide +kernel

private def box27686_2_gram309_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram309_run0 0 0 1 7 (-121365217037356) true).map Grid.toRows)
private def box27686_2_gram309_right : Option (Grid 12) := box27686_2_gram309_rightRows.map Grid.ofRows
private theorem box27686_2_gram309_right_eq : splitChild? row27686Orientation.signs box27686_2_gram309_run0 0 0 1 7 (-121365217037356) true = box27686_2_gram309_right := by decide +kernel

private def box27686_2_gram310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram309_left.bind (run row27686Orientation.signs 4 0x73a8a37575a17531))).map Grid.toRows)
private def box27686_2_gram310_run0 : Option (Grid 12) := box27686_2_gram310_run0Rows.map Grid.ofRows
private theorem box27686_2_gram310_run0_eq : (box27686_2_gram309_left.bind (run row27686Orientation.signs 4 0x73a8a37575a17531)) = box27686_2_gram310_run0 := by decide +kernel

private theorem box27686_2_gram310_run : box27686_2_gram309_left.bind (run row27686Orientation.signs 4 0x73a8a37575a17531) = box27686_2_gram310_run0 :=
  box27686_2_gram310_run0_eq

def box27686_2_gram310 : Tree 12 := .close 4 0x73a8a37575a17531
private theorem box27686_2_gram310_checked : box27686_2_gram310.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram309_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram310_run (by decide +kernel)

private def box27686_2_gram311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram309_right.bind (run row27686Orientation.signs 9 0xa094a983a341a490a983a073a471a3714371))).map Grid.toRows)
private def box27686_2_gram311_run0 : Option (Grid 12) := box27686_2_gram311_run0Rows.map Grid.ofRows
private theorem box27686_2_gram311_run0_eq : (box27686_2_gram309_right.bind (run row27686Orientation.signs 9 0xa094a983a341a490a983a073a471a3714371)) = box27686_2_gram311_run0 := by decide +kernel

private theorem box27686_2_gram311_run : box27686_2_gram309_right.bind (run row27686Orientation.signs 9 0xa094a983a341a490a983a073a471a3714371) = box27686_2_gram311_run0 :=
  box27686_2_gram311_run0_eq

def box27686_2_gram311 : Tree 12 := .close 9 0xa094a983a341a490a983a073a471a3714371
private theorem box27686_2_gram311_checked : box27686_2_gram311.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram309_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram311_run (by decide +kernel)

def box27686_2_gram309 : Tree 12 := .split 16 0x8793984084a78793849398718790917390738073974087a3a341403143717031 1 7 (-121365217037356) box27686_2_gram310 box27686_2_gram311
private theorem box27686_2_gram309_checked : box27686_2_gram309.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram305_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram309_run box27686_2_gram309_left_eq box27686_2_gram309_right_eq box27686_2_gram310_checked box27686_2_gram311_checked

def box27686_2_gram305 : Tree 12 := .split 3 0xa341a471a051 3 7 (22388331805466) box27686_2_gram306 box27686_2_gram309
private theorem box27686_2_gram305_checked : box27686_2_gram305.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram301_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram305_run box27686_2_gram305_left_eq box27686_2_gram305_right_eq box27686_2_gram306_checked box27686_2_gram309_checked

def box27686_2_gram301 : Tree 12 := .split 7 0x97404031507375a1437197417031 1 10 (133219048460435) box27686_2_gram302 box27686_2_gram305
private theorem box27686_2_gram301_checked : box27686_2_gram301.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram297_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram301_run box27686_2_gram301_left_eq box27686_2_gram301_right_eq box27686_2_gram302_checked box27686_2_gram305_checked

def box27686_2_gram297 : Tree 12 := .split 0 0x0 1 7 (-133219048460435) box27686_2_gram298 box27686_2_gram301
private theorem box27686_2_gram297_checked : box27686_2_gram297.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram296_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram297_run box27686_2_gram297_left_eq box27686_2_gram297_right_eq box27686_2_gram298_checked box27686_2_gram301_checked

private def box27686_2_gram312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram296_right.bind (run row27686Orientation.signs 2 0x97417531))).map Grid.toRows)
private def box27686_2_gram312_run0 : Option (Grid 12) := box27686_2_gram312_run0Rows.map Grid.ofRows
private theorem box27686_2_gram312_run0_eq : (box27686_2_gram296_right.bind (run row27686Orientation.signs 2 0x97417531)) = box27686_2_gram312_run0 := by decide +kernel

private theorem box27686_2_gram312_run : box27686_2_gram296_right.bind (run row27686Orientation.signs 2 0x97417531) = box27686_2_gram312_run0 :=
  box27686_2_gram312_run0_eq

private def box27686_2_gram312_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram312_run0 0 0 1 7 (-133219048460435) false).map Grid.toRows)
private def box27686_2_gram312_left : Option (Grid 12) := box27686_2_gram312_leftRows.map Grid.ofRows
private theorem box27686_2_gram312_left_eq : splitChild? row27686Orientation.signs box27686_2_gram312_run0 0 0 1 7 (-133219048460435) false = box27686_2_gram312_left := by decide +kernel

private def box27686_2_gram312_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram312_run0 0 0 1 7 (-133219048460435) true).map Grid.toRows)
private def box27686_2_gram312_right : Option (Grid 12) := box27686_2_gram312_rightRows.map Grid.ofRows
private theorem box27686_2_gram312_right_eq : splitChild? row27686Orientation.signs box27686_2_gram312_run0 0 0 1 7 (-133219048460435) true = box27686_2_gram312_right := by decide +kernel

private def box27686_2_gram313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram312_left.bind (run row27686Orientation.signs 5 0xa751753171a575a17531))).map Grid.toRows)
private def box27686_2_gram313_run0 : Option (Grid 12) := box27686_2_gram313_run0Rows.map Grid.ofRows
private theorem box27686_2_gram313_run0_eq : (box27686_2_gram312_left.bind (run row27686Orientation.signs 5 0xa751753171a575a17531)) = box27686_2_gram313_run0 := by decide +kernel

private theorem box27686_2_gram313_run : box27686_2_gram312_left.bind (run row27686Orientation.signs 5 0xa751753171a575a17531) = box27686_2_gram313_run0 :=
  box27686_2_gram313_run0_eq

def box27686_2_gram313 : Tree 12 := .close 5 0xa751753171a575a17531
private theorem box27686_2_gram313_checked : box27686_2_gram313.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram312_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram313_run (by decide +kernel)

private def box27686_2_gram314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram312_right.bind (run row27686Orientation.signs 4 0x507375a143717031))).map Grid.toRows)
private def box27686_2_gram314_run0 : Option (Grid 12) := box27686_2_gram314_run0Rows.map Grid.ofRows
private theorem box27686_2_gram314_run0_eq : (box27686_2_gram312_right.bind (run row27686Orientation.signs 4 0x507375a143717031)) = box27686_2_gram314_run0 := by decide +kernel

private theorem box27686_2_gram314_run : box27686_2_gram312_right.bind (run row27686Orientation.signs 4 0x507375a143717031) = box27686_2_gram314_run0 :=
  box27686_2_gram314_run0_eq

private def box27686_2_gram314_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram314_run0 0 0 1 10 (133219048460435) false).map Grid.toRows)
private def box27686_2_gram314_left : Option (Grid 12) := box27686_2_gram314_leftRows.map Grid.ofRows
private theorem box27686_2_gram314_left_eq : splitChild? row27686Orientation.signs box27686_2_gram314_run0 0 0 1 10 (133219048460435) false = box27686_2_gram314_left := by decide +kernel

private def box27686_2_gram314_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram314_run0 0 0 1 10 (133219048460435) true).map Grid.toRows)
private def box27686_2_gram314_right : Option (Grid 12) := box27686_2_gram314_rightRows.map Grid.ofRows
private theorem box27686_2_gram314_right_eq : splitChild? row27686Orientation.signs box27686_2_gram314_run0 0 0 1 10 (133219048460435) true = box27686_2_gram314_right := by decide +kernel

private def box27686_2_gram315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram314_left.bind (run row27686Orientation.signs 9 0x974087a3a3414031435175a154a1a471a051))).map Grid.toRows)
private def box27686_2_gram315_run0 : Option (Grid 12) := box27686_2_gram315_run0Rows.map Grid.ofRows
private theorem box27686_2_gram315_run0_eq : (box27686_2_gram314_left.bind (run row27686Orientation.signs 9 0x974087a3a3414031435175a154a1a471a051)) = box27686_2_gram315_run0 := by decide +kernel

private theorem box27686_2_gram315_run : box27686_2_gram314_left.bind (run row27686Orientation.signs 9 0x974087a3a3414031435175a154a1a471a051) = box27686_2_gram315_run0 :=
  box27686_2_gram315_run0_eq

private def box27686_2_gram315_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram315_run0 0 0 3 7 (46648825831258) false).map Grid.toRows)
private def box27686_2_gram315_left : Option (Grid 12) := box27686_2_gram315_leftRows.map Grid.ofRows
private theorem box27686_2_gram315_left_eq : splitChild? row27686Orientation.signs box27686_2_gram315_run0 0 0 3 7 (46648825831258) false = box27686_2_gram315_left := by decide +kernel

private def box27686_2_gram315_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram315_run0 0 0 3 7 (46648825831258) true).map Grid.toRows)
private def box27686_2_gram315_right : Option (Grid 12) := box27686_2_gram315_rightRows.map Grid.ofRows
private theorem box27686_2_gram315_right_eq : splitChild? row27686Orientation.signs box27686_2_gram315_run0 0 0 3 7 (46648825831258) true = box27686_2_gram315_right := by decide +kernel

private def box27686_2_gram316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram315_left.bind (run row27686Orientation.signs 16 0xa983a34198a0a4909870a94087a3a983a07390738073a341974087a343717031))).map Grid.toRows)
private def box27686_2_gram316_run0 : Option (Grid 12) := box27686_2_gram316_run0Rows.map Grid.ofRows
private theorem box27686_2_gram316_run0_eq : (box27686_2_gram315_left.bind (run row27686Orientation.signs 16 0xa983a34198a0a4909870a94087a3a983a07390738073a341974087a343717031)) = box27686_2_gram316_run0 := by decide +kernel

private theorem box27686_2_gram316_run : box27686_2_gram315_left.bind (run row27686Orientation.signs 16 0xa983a34198a0a4909870a94087a3a983a07390738073a341974087a343717031) = box27686_2_gram316_run0 :=
  box27686_2_gram316_run0_eq

def box27686_2_gram316 : Tree 12 := .close 16 0xa983a34198a0a4909870a94087a3a983a07390738073a341974087a343717031
private theorem box27686_2_gram316_checked : box27686_2_gram316.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram315_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram316_run (by decide +kernel)

private def box27686_2_gram317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram315_right.bind (run row27686Orientation.signs 17 0xa983a3419870a9409740a37587a3a07390738073537143717051873175317031a370))).map Grid.toRows)
private def box27686_2_gram317_run0 : Option (Grid 12) := box27686_2_gram317_run0Rows.map Grid.ofRows
private theorem box27686_2_gram317_run0_eq : (box27686_2_gram315_right.bind (run row27686Orientation.signs 17 0xa983a3419870a9409740a37587a3a07390738073537143717051873175317031a370)) = box27686_2_gram317_run0 := by decide +kernel

private theorem box27686_2_gram317_run : box27686_2_gram315_right.bind (run row27686Orientation.signs 17 0xa983a3419870a9409740a37587a3a07390738073537143717051873175317031a370) = box27686_2_gram317_run0 :=
  box27686_2_gram317_run0_eq

def box27686_2_gram317 : Tree 12 := .close 17 0xa983a3419870a9409740a37587a3a07390738073537143717051873175317031a370
private theorem box27686_2_gram317_checked : box27686_2_gram317.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram315_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram317_run (by decide +kernel)

def box27686_2_gram315 : Tree 12 := .split 9 0x974087a3a3414031435175a154a1a471a051 3 7 (46648825831258) box27686_2_gram316 box27686_2_gram317
private theorem box27686_2_gram315_checked : box27686_2_gram315.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram314_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram315_run box27686_2_gram315_left_eq box27686_2_gram315_right_eq box27686_2_gram316_checked box27686_2_gram317_checked

private def box27686_2_gram318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram314_right.bind (run row27686Orientation.signs 23 0xa983a34198a0a490a940984084a7a37587a375a380a38493a983a0735371a3414031a375437575a154a1a471a051))).map Grid.toRows)
private def box27686_2_gram318_run0 : Option (Grid 12) := box27686_2_gram318_run0Rows.map Grid.ofRows
private theorem box27686_2_gram318_run0_eq : (box27686_2_gram314_right.bind (run row27686Orientation.signs 23 0xa983a34198a0a490a940984084a7a37587a375a380a38493a983a0735371a3414031a375437575a154a1a471a051)) = box27686_2_gram318_run0 := by decide +kernel

private theorem box27686_2_gram318_run : box27686_2_gram314_right.bind (run row27686Orientation.signs 23 0xa983a34198a0a490a940984084a7a37587a375a380a38493a983a0735371a3414031a375437575a154a1a471a051) = box27686_2_gram318_run0 :=
  box27686_2_gram318_run0_eq

def box27686_2_gram318 : Tree 12 := .close 23 0xa983a34198a0a490a940984084a7a37587a375a380a38493a983a0735371a3414031a375437575a154a1a471a051
private theorem box27686_2_gram318_checked : box27686_2_gram318.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram314_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram318_run (by decide +kernel)

def box27686_2_gram314 : Tree 12 := .split 4 0x507375a143717031 1 10 (133219048460435) box27686_2_gram315 box27686_2_gram318
private theorem box27686_2_gram314_checked : box27686_2_gram314.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram312_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram314_run box27686_2_gram314_left_eq box27686_2_gram314_right_eq box27686_2_gram315_checked box27686_2_gram318_checked

def box27686_2_gram312 : Tree 12 := .split 2 0x97417531 1 7 (-133219048460435) box27686_2_gram313 box27686_2_gram314
private theorem box27686_2_gram312_checked : box27686_2_gram312.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram296_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram312_run box27686_2_gram312_left_eq box27686_2_gram312_right_eq box27686_2_gram313_checked box27686_2_gram314_checked

def box27686_2_gram296 : Tree 12 := .split 4 0x4351a94154a1a471 3 7 (34518578818362) box27686_2_gram297 box27686_2_gram312
private theorem box27686_2_gram296_checked : box27686_2_gram296.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram295_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram296_run box27686_2_gram296_left_eq box27686_2_gram296_right_eq box27686_2_gram297_checked box27686_2_gram312_checked

private def box27686_2_gram319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram295_right.bind (run row27686Orientation.signs 3 0x75a3a351a931))).map Grid.toRows)
private def box27686_2_gram319_run0 : Option (Grid 12) := box27686_2_gram319_run0Rows.map Grid.ofRows
private theorem box27686_2_gram319_run0_eq : (box27686_2_gram295_right.bind (run row27686Orientation.signs 3 0x75a3a351a931)) = box27686_2_gram319_run0 := by decide +kernel

private theorem box27686_2_gram319_run : box27686_2_gram295_right.bind (run row27686Orientation.signs 3 0x75a3a351a931) = box27686_2_gram319_run0 :=
  box27686_2_gram319_run0_eq

private def box27686_2_gram319_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram319_run0 0 0 1 7 (-133219048460435) false).map Grid.toRows)
private def box27686_2_gram319_left : Option (Grid 12) := box27686_2_gram319_leftRows.map Grid.ofRows
private theorem box27686_2_gram319_left_eq : splitChild? row27686Orientation.signs box27686_2_gram319_run0 0 0 1 7 (-133219048460435) false = box27686_2_gram319_left := by decide +kernel

private def box27686_2_gram319_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram319_run0 0 0 1 7 (-133219048460435) true).map Grid.toRows)
private def box27686_2_gram319_right : Option (Grid 12) := box27686_2_gram319_rightRows.map Grid.ofRows
private theorem box27686_2_gram319_right_eq : splitChild? row27686Orientation.signs box27686_2_gram319_run0 0 0 1 7 (-133219048460435) true = box27686_2_gram319_right := by decide +kernel

private def box27686_2_gram320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram319_left.bind (run row27686Orientation.signs 5 0xa1757153537173517531))).map Grid.toRows)
private def box27686_2_gram320_run0 : Option (Grid 12) := box27686_2_gram320_run0Rows.map Grid.ofRows
private theorem box27686_2_gram320_run0_eq : (box27686_2_gram319_left.bind (run row27686Orientation.signs 5 0xa1757153537173517531)) = box27686_2_gram320_run0 := by decide +kernel

private theorem box27686_2_gram320_run : box27686_2_gram319_left.bind (run row27686Orientation.signs 5 0xa1757153537173517531) = box27686_2_gram320_run0 :=
  box27686_2_gram320_run0_eq

def box27686_2_gram320 : Tree 12 := .close 5 0xa1757153537173517531
private theorem box27686_2_gram320_checked : box27686_2_gram320.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram319_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram320_run (by decide +kernel)

private def box27686_2_gram321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram319_right.bind (run row27686Orientation.signs 12 0x537175a3a35121735371735175a3a3515073537197417031))).map Grid.toRows)
private def box27686_2_gram321_run0 : Option (Grid 12) := box27686_2_gram321_run0Rows.map Grid.ofRows
private theorem box27686_2_gram321_run0_eq : (box27686_2_gram319_right.bind (run row27686Orientation.signs 12 0x537175a3a35121735371735175a3a3515073537197417031)) = box27686_2_gram321_run0 := by decide +kernel

private theorem box27686_2_gram321_run : box27686_2_gram319_right.bind (run row27686Orientation.signs 12 0x537175a3a35121735371735175a3a3515073537197417031) = box27686_2_gram321_run0 :=
  box27686_2_gram321_run0_eq

private def box27686_2_gram321_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram321_run0 0 0 1 10 (180634374152753) false).map Grid.toRows)
private def box27686_2_gram321_left : Option (Grid 12) := box27686_2_gram321_leftRows.map Grid.ofRows
private theorem box27686_2_gram321_left_eq : splitChild? row27686Orientation.signs box27686_2_gram321_run0 0 0 1 10 (180634374152753) false = box27686_2_gram321_left := by decide +kernel

private def box27686_2_gram321_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram321_run0 0 0 1 10 (180634374152753) true).map Grid.toRows)
private def box27686_2_gram321_right : Option (Grid 12) := box27686_2_gram321_rightRows.map Grid.ofRows
private theorem box27686_2_gram321_right_eq : splitChild? row27686Orientation.signs box27686_2_gram321_run0 0 0 1 10 (180634374152753) true = box27686_2_gram321_right := by decide +kernel

private def box27686_2_gram322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram321_left.bind (run row27686Orientation.signs 2 0xa051a471))).map Grid.toRows)
private def box27686_2_gram322_run0 : Option (Grid 12) := box27686_2_gram322_run0Rows.map Grid.ofRows
private theorem box27686_2_gram322_run0_eq : (box27686_2_gram321_left.bind (run row27686Orientation.signs 2 0xa051a471)) = box27686_2_gram322_run0 := by decide +kernel

private theorem box27686_2_gram322_run : box27686_2_gram321_left.bind (run row27686Orientation.signs 2 0xa051a471) = box27686_2_gram322_run0 :=
  box27686_2_gram322_run0_eq

private def box27686_2_gram322_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram322_run0 0 0 3 7 (29039105743161) false).map Grid.toRows)
private def box27686_2_gram322_left : Option (Grid 12) := box27686_2_gram322_leftRows.map Grid.ofRows
private theorem box27686_2_gram322_left_eq : splitChild? row27686Orientation.signs box27686_2_gram322_run0 0 0 3 7 (29039105743161) false = box27686_2_gram322_left := by decide +kernel

private def box27686_2_gram322_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram322_run0 0 0 3 7 (29039105743161) true).map Grid.toRows)
private def box27686_2_gram322_right : Option (Grid 12) := box27686_2_gram322_rightRows.map Grid.ofRows
private theorem box27686_2_gram322_right_eq : splitChild? row27686Orientation.signs box27686_2_gram322_run0 0 0 3 7 (29039105743161) true = box27686_2_gram322_right := by decide +kernel

private def box27686_2_gram323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram322_left.bind (run row27686Orientation.signs 20 0x984084a7879384938073984084a7879384939740437598a387a380a35471a351a05170315031a940))).map Grid.toRows)
private def box27686_2_gram323_run0 : Option (Grid 12) := box27686_2_gram323_run0Rows.map Grid.ofRows
private theorem box27686_2_gram323_run0_eq : (box27686_2_gram322_left.bind (run row27686Orientation.signs 20 0x984084a7879384938073984084a7879384939740437598a387a380a35471a351a05170315031a940)) = box27686_2_gram323_run0 := by decide +kernel

private theorem box27686_2_gram323_run : box27686_2_gram322_left.bind (run row27686Orientation.signs 20 0x984084a7879384938073984084a7879384939740437598a387a380a35471a351a05170315031a940) = box27686_2_gram323_run0 :=
  box27686_2_gram323_run0_eq

private def box27686_2_gram323_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram323_run0 0 0 1 7 (-121365217037356) false).map Grid.toRows)
private def box27686_2_gram323_left : Option (Grid 12) := box27686_2_gram323_leftRows.map Grid.ofRows
private theorem box27686_2_gram323_left_eq : splitChild? row27686Orientation.signs box27686_2_gram323_run0 0 0 1 7 (-121365217037356) false = box27686_2_gram323_left := by decide +kernel

private def box27686_2_gram323_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram323_run0 0 0 1 7 (-121365217037356) true).map Grid.toRows)
private def box27686_2_gram323_right : Option (Grid 12) := box27686_2_gram323_rightRows.map Grid.ofRows
private theorem box27686_2_gram323_right_eq : splitChild? row27686Orientation.signs box27686_2_gram323_run0 0 0 1 7 (-121365217037356) true = box27686_2_gram323_right := by decide +kernel

private def box27686_2_gram324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram323_left.bind (run row27686Orientation.signs 10 0x907497a3a983a3514031a3755371437175317031))).map Grid.toRows)
private def box27686_2_gram324_run0 : Option (Grid 12) := box27686_2_gram324_run0Rows.map Grid.ofRows
private theorem box27686_2_gram324_run0_eq : (box27686_2_gram323_left.bind (run row27686Orientation.signs 10 0x907497a3a983a3514031a3755371437175317031)) = box27686_2_gram324_run0 := by decide +kernel

private theorem box27686_2_gram324_run : box27686_2_gram323_left.bind (run row27686Orientation.signs 10 0x907497a3a983a3514031a3755371437175317031) = box27686_2_gram324_run0 :=
  box27686_2_gram324_run0_eq

def box27686_2_gram324 : Tree 12 := .close 10 0x907497a3a983a3514031a3755371437175317031
private theorem box27686_2_gram324_checked : box27686_2_gram324.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram323_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram324_run (by decide +kernel)

private def box27686_2_gram325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram323_right.bind (run row27686Orientation.signs 20 0xb783b7a8b39887939873974087a387939073a3519740537175a35371a34140313270a47143717031))).map Grid.toRows)
private def box27686_2_gram325_run0 : Option (Grid 12) := box27686_2_gram325_run0Rows.map Grid.ofRows
private theorem box27686_2_gram325_run0_eq : (box27686_2_gram323_right.bind (run row27686Orientation.signs 20 0xb783b7a8b39887939873974087a387939073a3519740537175a35371a34140313270a47143717031)) = box27686_2_gram325_run0 := by decide +kernel

private theorem box27686_2_gram325_run : box27686_2_gram323_right.bind (run row27686Orientation.signs 20 0xb783b7a8b39887939873974087a387939073a3519740537175a35371a34140313270a47143717031) = box27686_2_gram325_run0 :=
  box27686_2_gram325_run0_eq

private def box27686_2_gram325_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram325_run0 0 0 1 10 (168780542729673) false).map Grid.toRows)
private def box27686_2_gram325_left : Option (Grid 12) := box27686_2_gram325_leftRows.map Grid.ofRows
private theorem box27686_2_gram325_left_eq : splitChild? row27686Orientation.signs box27686_2_gram325_run0 0 0 1 10 (168780542729673) false = box27686_2_gram325_left := by decide +kernel

private def box27686_2_gram325_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram325_run0 0 0 1 10 (168780542729673) true).map Grid.toRows)
private def box27686_2_gram325_right : Option (Grid 12) := box27686_2_gram325_rightRows.map Grid.ofRows
private theorem box27686_2_gram325_right_eq : splitChild? row27686Orientation.signs box27686_2_gram325_run0 0 0 1 10 (168780542729673) true = box27686_2_gram325_right := by decide +kernel

private def box27686_2_gram326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram325_left.bind (run row27686Orientation.signs 25 0xb753b732b3a9a9b8b7a8b398b265b2a39873a2735273ba32a34132a0a940b26587a3b573a273527375a1a471a051a3415031))).map Grid.toRows)
private def box27686_2_gram326_run0 : Option (Grid 12) := box27686_2_gram326_run0Rows.map Grid.ofRows
private theorem box27686_2_gram326_run0_eq : (box27686_2_gram325_left.bind (run row27686Orientation.signs 25 0xb753b732b3a9a9b8b7a8b398b265b2a39873a2735273ba32a34132a0a940b26587a3b573a273527375a1a471a051a3415031)) = box27686_2_gram326_run0 := by decide +kernel

private theorem box27686_2_gram326_run : box27686_2_gram325_left.bind (run row27686Orientation.signs 25 0xb753b732b3a9a9b8b7a8b398b265b2a39873a2735273ba32a34132a0a940b26587a3b573a273527375a1a471a051a3415031) = box27686_2_gram326_run0 :=
  box27686_2_gram326_run0_eq

def box27686_2_gram326 : Tree 12 := .close 25 0xb753b732b3a9a9b8b7a8b398b265b2a39873a2735273ba32a34132a0a940b26587a3b573a273527375a1a471a051a3415031
private theorem box27686_2_gram326_checked : box27686_2_gram326.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram325_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram326_run (by decide +kernel)

private def box27686_2_gram327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram325_right.bind (run row27686Orientation.signs 16 0x52b6b2a3b573a2735273ba3232a0b7a8b26587a375a3b573a2735273a351a051))).map Grid.toRows)
private def box27686_2_gram327_run0 : Option (Grid 12) := box27686_2_gram327_run0Rows.map Grid.ofRows
private theorem box27686_2_gram327_run0_eq : (box27686_2_gram325_right.bind (run row27686Orientation.signs 16 0x52b6b2a3b573a2735273ba3232a0b7a8b26587a375a3b573a2735273a351a051)) = box27686_2_gram327_run0 := by decide +kernel

private theorem box27686_2_gram327_run : box27686_2_gram325_right.bind (run row27686Orientation.signs 16 0x52b6b2a3b573a2735273ba3232a0b7a8b26587a375a3b573a2735273a351a051) = box27686_2_gram327_run0 :=
  box27686_2_gram327_run0_eq

def box27686_2_gram327 : Tree 12 := .close 16 0x52b6b2a3b573a2735273ba3232a0b7a8b26587a375a3b573a2735273a351a051
private theorem box27686_2_gram327_checked : box27686_2_gram327.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram325_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram327_run (by decide +kernel)

def box27686_2_gram325 : Tree 12 := .split 20 0xb783b7a8b39887939873974087a387939073a3519740537175a35371a34140313270a47143717031 1 10 (168780542729673) box27686_2_gram326 box27686_2_gram327
private theorem box27686_2_gram325_checked : box27686_2_gram325.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram323_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram325_run box27686_2_gram325_left_eq box27686_2_gram325_right_eq box27686_2_gram326_checked box27686_2_gram327_checked

def box27686_2_gram323 : Tree 12 := .split 20 0x984084a7879384938073984084a7879384939740437598a387a380a35471a351a05170315031a940 1 7 (-121365217037356) box27686_2_gram324 box27686_2_gram325
private theorem box27686_2_gram323_checked : box27686_2_gram323.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram322_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram323_run box27686_2_gram323_left_eq box27686_2_gram323_right_eq box27686_2_gram324_checked box27686_2_gram325_checked

private def box27686_2_gram328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram322_right.bind (run row27686Orientation.signs 11 0xa5735371a3517351753171a5a17575a35371a3517531))).map Grid.toRows)
private def box27686_2_gram328_run0 : Option (Grid 12) := box27686_2_gram328_run0Rows.map Grid.ofRows
private theorem box27686_2_gram328_run0_eq : (box27686_2_gram322_right.bind (run row27686Orientation.signs 11 0xa5735371a3517351753171a5a17575a35371a3517531)) = box27686_2_gram328_run0 := by decide +kernel

private theorem box27686_2_gram328_run : box27686_2_gram322_right.bind (run row27686Orientation.signs 11 0xa5735371a3517351753171a5a17575a35371a3517531) = box27686_2_gram328_run0 :=
  box27686_2_gram328_run0_eq

def box27686_2_gram328 : Tree 12 := .close 11 0xa5735371a3517351753171a5a17575a35371a3517531
private theorem box27686_2_gram328_checked : box27686_2_gram328.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram322_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram328_run (by decide +kernel)

def box27686_2_gram322 : Tree 12 := .split 2 0xa051a471 3 7 (29039105743161) box27686_2_gram323 box27686_2_gram328
private theorem box27686_2_gram322_checked : box27686_2_gram322.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram321_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram322_run box27686_2_gram322_left_eq box27686_2_gram322_right_eq box27686_2_gram323_checked box27686_2_gram328_checked

private def box27686_2_gram329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram321_right.bind (run row27686Orientation.signs 32 0x52b6b2a3ba93ba83a983a973b573a2735273b7815371a3517351874132a09740b7a8b3a8b39875a381a390a38493b193ba839873a2739173715391435371a3517351a051a0317031403132a09740b3a84375705498a397a387a375a390a3a2735073a1537153547153717351a0317031403132a0a94043a7437575a3a983a273a4715471a451a3517351a051a0313210))).map Grid.toRows)
private def box27686_2_gram329_run0 : Option (Grid 12) := box27686_2_gram329_run0Rows.map Grid.ofRows
private theorem box27686_2_gram329_run0_eq : (box27686_2_gram321_right.bind (run row27686Orientation.signs 32 0x52b6b2a3ba93ba83a983a973b573a2735273b7815371a3517351874132a09740b7a8b3a8b39875a381a390a38493b193ba839873a2739173715391435371a3517351a051a0317031403132a09740b3a84375705498a397a387a375a390a3a2735073a1537153547153717351a0317031403132a0a94043a7437575a3a983a273a4715471a451a3517351a051a0313210)) = box27686_2_gram329_run0 := by decide +kernel

private def box27686_2_gram329_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram329_run0.bind (run row27686Orientation.signs 32 0x52b6b2a3ba93ba83a983a973b573a2735273b7815371a3517351874132a09740b7a8b3a8b39875a381a390a38493b193ba839873a2739173715391435371a3517351a051a0317031403132a09740b3a8))).map Grid.toRows)
private def box27686_2_gram329_run32 : Option (Grid 12) := box27686_2_gram329_run32Rows.map Grid.ofRows
private theorem box27686_2_gram329_run32_eq : (box27686_2_gram329_run0.bind (run row27686Orientation.signs 32 0x52b6b2a3ba93ba83a983a973b573a2735273b7815371a3517351874132a09740b7a8b3a8b39875a381a390a38493b193ba839873a2739173715391435371a3517351a051a0317031403132a09740b3a8)) = box27686_2_gram329_run32 := by decide +kernel

private def box27686_2_gram329_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram329_run32.bind (run row27686Orientation.signs 8 0x52b6b2a3ba93ba83a983a973b573a273))).map Grid.toRows)
private def box27686_2_gram329_run64 : Option (Grid 12) := box27686_2_gram329_run64Rows.map Grid.ofRows
private theorem box27686_2_gram329_run64_eq : (box27686_2_gram329_run32.bind (run row27686Orientation.signs 8 0x52b6b2a3ba93ba83a983a973b573a273)) = box27686_2_gram329_run64 := by decide +kernel

private theorem box27686_2_gram329_run : box27686_2_gram321_right.bind (run row27686Orientation.signs 72 0x52b6b2a3ba93ba83a983a973b573a2735273b7815371a3517351874132a09740b7a8b3a8b39875a381a390a38493b193ba839873a2739173715391435371a3517351a051a0317031403132a09740b3a84375705498a397a387a375a390a3a2735073a1537153547153717351a0317031403132a0a94043a7437575a3a983a273a4715471a451a3517351a051a0313210) = box27686_2_gram329_run64 :=
  run_from_eq row27686Orientation.signs 32 40 0x52b6b2a3ba93ba83a983a973b573a2735273b7815371a3517351874132a09740b7a8b3a8b39875a381a390a38493b193ba839873a2739173715391435371a3517351a051a0317031403132a09740b3a84375705498a397a387a375a390a3a2735073a1537153547153717351a0317031403132a0a94043a7437575a3a983a273a4715471a451a3517351a051a0313210 box27686_2_gram329_run0_eq (run_from_eq row27686Orientation.signs 32 8 0x52b6b2a3ba93ba83a983a973b573a2735273b7815371a3517351874132a09740b7a8b3a8b39875a381a390a38493b193ba839873a2739173715391435371a3517351a051a0317031403132a09740b3a8 box27686_2_gram329_run32_eq (box27686_2_gram329_run64_eq))

def box27686_2_gram329 : Tree 12 := .close 72 0x52b6b2a3ba93ba83a983a973b573a2735273b7815371a3517351874132a09740b7a8b3a8b39875a381a390a38493b193ba839873a2739173715391435371a3517351a051a0317031403132a09740b3a84375705498a397a387a375a390a3a2735073a1537153547153717351a0317031403132a0a94043a7437575a3a983a273a4715471a451a3517351a051a0313210
private theorem box27686_2_gram329_checked : box27686_2_gram329.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram321_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram329_run (by decide +kernel)

def box27686_2_gram321 : Tree 12 := .split 12 0x537175a3a35121735371735175a3a3515073537197417031 1 10 (180634374152753) box27686_2_gram322 box27686_2_gram329
private theorem box27686_2_gram321_checked : box27686_2_gram321.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram319_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram321_run box27686_2_gram321_left_eq box27686_2_gram321_right_eq box27686_2_gram322_checked box27686_2_gram329_checked

def box27686_2_gram319 : Tree 12 := .split 3 0x75a3a351a931 1 7 (-133219048460435) box27686_2_gram320 box27686_2_gram321
private theorem box27686_2_gram319_checked : box27686_2_gram319.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram295_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram319_run box27686_2_gram319_left_eq box27686_2_gram319_right_eq box27686_2_gram320_checked box27686_2_gram321_checked

def box27686_2_gram295 : Tree 12 := .split 0 0x0 1 10 (156926711306594) box27686_2_gram296 box27686_2_gram319
private theorem box27686_2_gram295_checked : box27686_2_gram295.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram293_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram295_run box27686_2_gram295_left_eq box27686_2_gram295_right_eq box27686_2_gram296_checked box27686_2_gram319_checked

def box27686_2_gram293 : Tree 12 := .split 0 0x0 1 7 (-156926711306594) box27686_2_gram294 box27686_2_gram295
private theorem box27686_2_gram293_checked : box27686_2_gram293.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram292_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram293_run box27686_2_gram293_left_eq box27686_2_gram293_right_eq box27686_2_gram294_checked box27686_2_gram295_checked

private def box27686_2_gram330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram292_right.bind (run row27686Orientation.signs 9 0x7321321071a532717531213071a532717531))).map Grid.toRows)
private def box27686_2_gram330_run0 : Option (Grid 12) := box27686_2_gram330_run0Rows.map Grid.ofRows
private theorem box27686_2_gram330_run0_eq : (box27686_2_gram292_right.bind (run row27686Orientation.signs 9 0x7321321071a532717531213071a532717531)) = box27686_2_gram330_run0 := by decide +kernel

private theorem box27686_2_gram330_run : box27686_2_gram292_right.bind (run row27686Orientation.signs 9 0x7321321071a532717531213071a532717531) = box27686_2_gram330_run0 :=
  box27686_2_gram330_run0_eq

def box27686_2_gram330 : Tree 12 := .close 9 0x7321321071a532717531213071a532717531
private theorem box27686_2_gram330_checked : box27686_2_gram330.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram292_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram330_run (by decide +kernel)

def box27686_2_gram292 : Tree 12 := .split 0 0x0 3 7 (58779072844155) box27686_2_gram293 box27686_2_gram330
theorem box27686_2_gram292_checked : box27686_2_gram292.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram250_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram292_run box27686_2_gram292_left_eq box27686_2_gram292_right_eq box27686_2_gram293_checked box27686_2_gram330_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
