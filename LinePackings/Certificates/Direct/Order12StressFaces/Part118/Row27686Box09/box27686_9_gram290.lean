module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box09.Bounds

/-! # Gram checks for row 27686 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_9_gram290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram289_left.bind (run row27686Orientation.signs 6 0x91409230a931403191434371))).map Grid.toRows)
private def box27686_9_gram290_run0 : Option (Grid 12) := box27686_9_gram290_run0Rows.map Grid.ofRows
private theorem box27686_9_gram290_run0_eq : (box27686_9_gram289_left.bind (run row27686Orientation.signs 6 0x91409230a931403191434371)) = box27686_9_gram290_run0 := by decide +kernel

private theorem box27686_9_gram290_run : box27686_9_gram289_left.bind (run row27686Orientation.signs 6 0x91409230a931403191434371) = box27686_9_gram290_run0 :=
  box27686_9_gram290_run0_eq

private def box27686_9_gram290_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram290_run0 0 0 1 10 (135438415910916) false).map Grid.toRows)
private def box27686_9_gram290_left : Option (Grid 12) := box27686_9_gram290_leftRows.map Grid.ofRows
private theorem box27686_9_gram290_left_eq : splitChild? row27686Orientation.signs box27686_9_gram290_run0 0 0 1 10 (135438415910916) false = box27686_9_gram290_left := by decide +kernel

private def box27686_9_gram290_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram290_run0 0 0 1 10 (135438415910916) true).map Grid.toRows)
private def box27686_9_gram290_right : Option (Grid 12) := box27686_9_gram290_rightRows.map Grid.ofRows
private theorem box27686_9_gram290_right_eq : splitChild? row27686Orientation.signs box27686_9_gram290_run0 0 0 1 10 (135438415910916) true = box27686_9_gram290_right := by decide +kernel

private theorem box27686_9_gram291_run : box27686_9_gram290_left.bind (run row27686Orientation.signs 0 0x0) = box27686_9_gram290_left :=
  run_from_zero row27686Orientation.signs 0 box27686_9_gram290_left

private def box27686_9_gram291_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram290_left 0 0 3 7 (1031904567684) false).map Grid.toRows)
private def box27686_9_gram291_left : Option (Grid 12) := box27686_9_gram291_leftRows.map Grid.ofRows
private theorem box27686_9_gram291_left_eq : splitChild? row27686Orientation.signs box27686_9_gram290_left 0 0 3 7 (1031904567684) false = box27686_9_gram291_left := by decide +kernel

private def box27686_9_gram291_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram290_left 0 0 3 7 (1031904567684) true).map Grid.toRows)
private def box27686_9_gram291_right : Option (Grid 12) := box27686_9_gram291_rightRows.map Grid.ofRows
private theorem box27686_9_gram291_right_eq : splitChild? row27686Orientation.signs box27686_9_gram290_left 0 0 3 7 (1031904567684) true = box27686_9_gram291_right := by decide +kernel

private theorem box27686_9_gram292_run : box27686_9_gram291_left.bind (run row27686Orientation.signs 0 0x0) = box27686_9_gram291_left :=
  run_from_zero row27686Orientation.signs 0 box27686_9_gram291_left

private def box27686_9_gram292_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram291_left 0 0 1 7 (-100340092529788) false).map Grid.toRows)
private def box27686_9_gram292_left : Option (Grid 12) := box27686_9_gram292_leftRows.map Grid.ofRows
private theorem box27686_9_gram292_left_eq : splitChild? row27686Orientation.signs box27686_9_gram291_left 0 0 1 7 (-100340092529788) false = box27686_9_gram292_left := by decide +kernel

private def box27686_9_gram292_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram291_left 0 0 1 7 (-100340092529788) true).map Grid.toRows)
private def box27686_9_gram292_right : Option (Grid 12) := box27686_9_gram292_rightRows.map Grid.ofRows
private theorem box27686_9_gram292_right_eq : splitChild? row27686Orientation.signs box27686_9_gram291_left 0 0 1 7 (-100340092529788) true = box27686_9_gram292_right := by decide +kernel

private def box27686_9_gram293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram292_left.bind (run row27686Orientation.signs 19 0xa094a0848493a9839873807380919871a0414031974087a3a0739143a471a371437197417031))).map Grid.toRows)
private def box27686_9_gram293_run0 : Option (Grid 12) := box27686_9_gram293_run0Rows.map Grid.ofRows
private theorem box27686_9_gram293_run0_eq : (box27686_9_gram292_left.bind (run row27686Orientation.signs 19 0xa094a0848493a9839873807380919871a0414031974087a3a0739143a471a371437197417031)) = box27686_9_gram293_run0 := by decide +kernel

private theorem box27686_9_gram293_run : box27686_9_gram292_left.bind (run row27686Orientation.signs 19 0xa094a0848493a9839873807380919871a0414031974087a3a0739143a471a371437197417031) = box27686_9_gram293_run0 :=
  box27686_9_gram293_run0_eq

def box27686_9_gram293 : Tree 12 := .close 19 0xa094a0848493a9839873807380919871a0414031974087a3a0739143a471a371437197417031
private theorem box27686_9_gram293_checked : box27686_9_gram293.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram292_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram293_run (by decide +kernel)

private def box27686_9_gram294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram292_right.bind (run row27686Orientation.signs 25 0x52b6b265b2a3b573a2735273ba81b7815371b198b193b398b794917487939783987398713270974087a375a1a37197417031))).map Grid.toRows)
private def box27686_9_gram294_run0 : Option (Grid 12) := box27686_9_gram294_run0Rows.map Grid.ofRows
private theorem box27686_9_gram294_run0_eq : (box27686_9_gram292_right.bind (run row27686Orientation.signs 25 0x52b6b265b2a3b573a2735273ba81b7815371b198b193b398b794917487939783987398713270974087a375a1a37197417031)) = box27686_9_gram294_run0 := by decide +kernel

private theorem box27686_9_gram294_run : box27686_9_gram292_right.bind (run row27686Orientation.signs 25 0x52b6b265b2a3b573a2735273ba81b7815371b198b193b398b794917487939783987398713270974087a375a1a37197417031) = box27686_9_gram294_run0 :=
  box27686_9_gram294_run0_eq

def box27686_9_gram294 : Tree 12 := .close 25 0x52b6b265b2a3b573a2735273ba81b7815371b198b193b398b794917487939783987398713270974087a375a1a37197417031
private theorem box27686_9_gram294_checked : box27686_9_gram294.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram292_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram294_run (by decide +kernel)

def box27686_9_gram292 : Tree 12 := .split 0 0x0 1 7 (-100340092529788) box27686_9_gram293 box27686_9_gram294
private theorem box27686_9_gram292_checked : box27686_9_gram292.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram291_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram292_run box27686_9_gram292_left_eq box27686_9_gram292_right_eq box27686_9_gram293_checked box27686_9_gram294_checked

private theorem box27686_9_gram295_run : box27686_9_gram291_right.bind (run row27686Orientation.signs 0 0x0) = box27686_9_gram291_right :=
  run_from_zero row27686Orientation.signs 0 box27686_9_gram291_right

private def box27686_9_gram295_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram291_right 0 0 1 7 (-100340092529788) false).map Grid.toRows)
private def box27686_9_gram295_left : Option (Grid 12) := box27686_9_gram295_leftRows.map Grid.ofRows
private theorem box27686_9_gram295_left_eq : splitChild? row27686Orientation.signs box27686_9_gram291_right 0 0 1 7 (-100340092529788) false = box27686_9_gram295_left := by decide +kernel

private def box27686_9_gram295_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram291_right 0 0 1 7 (-100340092529788) true).map Grid.toRows)
private def box27686_9_gram295_right : Option (Grid 12) := box27686_9_gram295_rightRows.map Grid.ofRows
private theorem box27686_9_gram295_right_eq : splitChild? row27686Orientation.signs box27686_9_gram291_right 0 0 1 7 (-100340092529788) true = box27686_9_gram295_right := by decide +kernel

private def box27686_9_gram296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram295_left.bind (run row27686Orientation.signs 16 0x80a4a0948493a9839873807398714031974087a3a073a471a371437197417031))).map Grid.toRows)
private def box27686_9_gram296_run0 : Option (Grid 12) := box27686_9_gram296_run0Rows.map Grid.ofRows
private theorem box27686_9_gram296_run0_eq : (box27686_9_gram295_left.bind (run row27686Orientation.signs 16 0x80a4a0948493a9839873807398714031974087a3a073a471a371437197417031)) = box27686_9_gram296_run0 := by decide +kernel

private theorem box27686_9_gram296_run : box27686_9_gram295_left.bind (run row27686Orientation.signs 16 0x80a4a0948493a9839873807398714031974087a3a073a471a371437197417031) = box27686_9_gram296_run0 :=
  box27686_9_gram296_run0_eq

def box27686_9_gram296 : Tree 12 := .close 16 0x80a4a0948493a9839873807398714031974087a3a073a471a371437197417031
private theorem box27686_9_gram296_checked : box27686_9_gram296.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram295_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram296_run (by decide +kernel)

private def box27686_9_gram297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram295_right.bind (run row27686Orientation.signs 32 0xa980a94040a940a890a480a4a094a084a983a073807387a180918471a341a490a940a09491748493a983978390838173a07380918741a341a490a940984091748493a9839783817380739871847197314031843087a380a3a0739143a471a37143717031))).map Grid.toRows)
private def box27686_9_gram297_run0 : Option (Grid 12) := box27686_9_gram297_run0Rows.map Grid.ofRows
private theorem box27686_9_gram297_run0_eq : (box27686_9_gram295_right.bind (run row27686Orientation.signs 32 0xa980a94040a940a890a480a4a094a084a983a073807387a180918471a341a490a940a09491748493a983978390838173a07380918741a341a490a940984091748493a9839783817380739871847197314031843087a380a3a0739143a471a37143717031)) = box27686_9_gram297_run0 := by decide +kernel

private def box27686_9_gram297_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram297_run0.bind (run row27686Orientation.signs 18 0xa980a94040a940a890a480a4a094a084a983a073807387a180918471a341a490a940a094))).map Grid.toRows)
private def box27686_9_gram297_run32 : Option (Grid 12) := box27686_9_gram297_run32Rows.map Grid.ofRows
private theorem box27686_9_gram297_run32_eq : (box27686_9_gram297_run0.bind (run row27686Orientation.signs 18 0xa980a94040a940a890a480a4a094a084a983a073807387a180918471a341a490a940a094)) = box27686_9_gram297_run32 := by decide +kernel

private theorem box27686_9_gram297_run : box27686_9_gram295_right.bind (run row27686Orientation.signs 50 0xa980a94040a940a890a480a4a094a084a983a073807387a180918471a341a490a940a09491748493a983978390838173a07380918741a341a490a940984091748493a9839783817380739871847197314031843087a380a3a0739143a471a37143717031) = box27686_9_gram297_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0xa980a94040a940a890a480a4a094a084a983a073807387a180918471a341a490a940a09491748493a983978390838173a07380918741a341a490a940984091748493a9839783817380739871847197314031843087a380a3a0739143a471a37143717031 box27686_9_gram297_run0_eq (box27686_9_gram297_run32_eq)

def box27686_9_gram297 : Tree 12 := .close 50 0xa980a94040a940a890a480a4a094a084a983a073807387a180918471a341a490a940a09491748493a983978390838173a07380918741a341a490a940984091748493a9839783817380739871847197314031843087a380a3a0739143a471a37143717031
private theorem box27686_9_gram297_checked : box27686_9_gram297.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram295_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram297_run (by decide +kernel)

def box27686_9_gram295 : Tree 12 := .split 0 0x0 1 7 (-100340092529788) box27686_9_gram296 box27686_9_gram297
private theorem box27686_9_gram295_checked : box27686_9_gram295.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram291_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram295_run box27686_9_gram295_left_eq box27686_9_gram295_right_eq box27686_9_gram296_checked box27686_9_gram297_checked

def box27686_9_gram291 : Tree 12 := .split 0 0x0 3 7 (1031904567684) box27686_9_gram292 box27686_9_gram295
private theorem box27686_9_gram291_checked : box27686_9_gram291.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram290_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram291_run box27686_9_gram291_left_eq box27686_9_gram291_right_eq box27686_9_gram292_checked box27686_9_gram295_checked

private def box27686_9_gram298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram290_right.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box27686_9_gram298_run0 : Option (Grid 12) := box27686_9_gram298_run0Rows.map Grid.ofRows
private theorem box27686_9_gram298_run0_eq : (box27686_9_gram290_right.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_9_gram298_run0 := by decide +kernel

private theorem box27686_9_gram298_run : box27686_9_gram290_right.bind (run row27686Orientation.signs 1 0x75a1) = box27686_9_gram298_run0 :=
  box27686_9_gram298_run0_eq

private def box27686_9_gram298_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram298_run0 0 0 3 7 (1031904567684) false).map Grid.toRows)
private def box27686_9_gram298_left : Option (Grid 12) := box27686_9_gram298_leftRows.map Grid.ofRows
private theorem box27686_9_gram298_left_eq : splitChild? row27686Orientation.signs box27686_9_gram298_run0 0 0 3 7 (1031904567684) false = box27686_9_gram298_left := by decide +kernel

private def box27686_9_gram298_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram298_run0 0 0 3 7 (1031904567684) true).map Grid.toRows)
private def box27686_9_gram298_right : Option (Grid 12) := box27686_9_gram298_rightRows.map Grid.ofRows
private theorem box27686_9_gram298_right_eq : splitChild? row27686Orientation.signs box27686_9_gram298_run0 0 0 3 7 (1031904567684) true = box27686_9_gram298_right := by decide +kernel

private def box27686_9_gram299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram298_left.bind (run row27686Orientation.signs 5 0x98313270914343717031))).map Grid.toRows)
private def box27686_9_gram299_run0 : Option (Grid 12) := box27686_9_gram299_run0Rows.map Grid.ofRows
private theorem box27686_9_gram299_run0_eq : (box27686_9_gram298_left.bind (run row27686Orientation.signs 5 0x98313270914343717031)) = box27686_9_gram299_run0 := by decide +kernel

private theorem box27686_9_gram299_run : box27686_9_gram298_left.bind (run row27686Orientation.signs 5 0x98313270914343717031) = box27686_9_gram299_run0 :=
  box27686_9_gram299_run0_eq

private def box27686_9_gram299_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram299_run0 0 0 1 10 (147137857037959) false).map Grid.toRows)
private def box27686_9_gram299_left : Option (Grid 12) := box27686_9_gram299_leftRows.map Grid.ofRows
private theorem box27686_9_gram299_left_eq : splitChild? row27686Orientation.signs box27686_9_gram299_run0 0 0 1 10 (147137857037959) false = box27686_9_gram299_left := by decide +kernel

private def box27686_9_gram299_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram299_run0 0 0 1 10 (147137857037959) true).map Grid.toRows)
private def box27686_9_gram299_right : Option (Grid 12) := box27686_9_gram299_rightRows.map Grid.ofRows
private theorem box27686_9_gram299_right_eq : splitChild? row27686Orientation.signs box27686_9_gram299_run0 0 0 1 10 (147137857037959) true = box27686_9_gram299_right := by decide +kernel

private theorem box27686_9_gram300_run : box27686_9_gram299_left.bind (run row27686Orientation.signs 0 0x0) = box27686_9_gram299_left :=
  run_from_zero row27686Orientation.signs 0 box27686_9_gram299_left

private def box27686_9_gram300_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram299_left 0 0 1 7 (-100340092529788) false).map Grid.toRows)
private def box27686_9_gram300_left : Option (Grid 12) := box27686_9_gram300_leftRows.map Grid.ofRows
private theorem box27686_9_gram300_left_eq : splitChild? row27686Orientation.signs box27686_9_gram299_left 0 0 1 7 (-100340092529788) false = box27686_9_gram300_left := by decide +kernel

private def box27686_9_gram300_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram299_left 0 0 1 7 (-100340092529788) true).map Grid.toRows)
private def box27686_9_gram300_right : Option (Grid 12) := box27686_9_gram300_rightRows.map Grid.ofRows
private theorem box27686_9_gram300_right_eq : splitChild? row27686Orientation.signs box27686_9_gram299_left 0 0 1 7 (-100340092529788) true = box27686_9_gram300_right := by decide +kernel

private def box27686_9_gram301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram300_left.bind (run row27686Orientation.signs 24 0x52b6b2a3b573a2735273b781b398b794b19487939783987332709740981087a380a3a073914375a1a371437197417031))).map Grid.toRows)
private def box27686_9_gram301_run0 : Option (Grid 12) := box27686_9_gram301_run0Rows.map Grid.ofRows
private theorem box27686_9_gram301_run0_eq : (box27686_9_gram300_left.bind (run row27686Orientation.signs 24 0x52b6b2a3b573a2735273b781b398b794b19487939783987332709740981087a380a3a073914375a1a371437197417031)) = box27686_9_gram301_run0 := by decide +kernel

private theorem box27686_9_gram301_run : box27686_9_gram300_left.bind (run row27686Orientation.signs 24 0x52b6b2a3b573a2735273b781b398b794b19487939783987332709740981087a380a3a073914375a1a371437197417031) = box27686_9_gram301_run0 :=
  box27686_9_gram301_run0_eq

def box27686_9_gram301 : Tree 12 := .close 24 0x52b6b2a3b573a2735273b781b398b794b19487939783987332709740981087a380a3a073914375a1a371437197417031
private theorem box27686_9_gram301_checked : box27686_9_gram301.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram300_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram301_run (by decide +kernel)

private def box27686_9_gram302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram300_right.bind (run row27686Orientation.signs 32 0x52b6b2a3b5735273b79292a0b3a9b39875a39873a9409740b79497a387a392a390a3a9839873a2739871a341a04140313270a940974087a3a073a471a3715371437197417031))).map Grid.toRows)
private def box27686_9_gram302_run0 : Option (Grid 12) := box27686_9_gram302_run0Rows.map Grid.ofRows
private theorem box27686_9_gram302_run0_eq : (box27686_9_gram300_right.bind (run row27686Orientation.signs 32 0x52b6b2a3b5735273b79292a0b3a9b39875a39873a9409740b79497a387a392a390a3a9839873a2739871a341a04140313270a940974087a3a073a471a3715371437197417031)) = box27686_9_gram302_run0 := by decide +kernel

private def box27686_9_gram302_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram302_run0.bind (run row27686Orientation.signs 3 0x52b6b2a3b573))).map Grid.toRows)
private def box27686_9_gram302_run32 : Option (Grid 12) := box27686_9_gram302_run32Rows.map Grid.ofRows
private theorem box27686_9_gram302_run32_eq : (box27686_9_gram302_run0.bind (run row27686Orientation.signs 3 0x52b6b2a3b573)) = box27686_9_gram302_run32 := by decide +kernel

private theorem box27686_9_gram302_run : box27686_9_gram300_right.bind (run row27686Orientation.signs 35 0x52b6b2a3b5735273b79292a0b3a9b39875a39873a9409740b79497a387a392a390a3a9839873a2739871a341a04140313270a940974087a3a073a471a3715371437197417031) = box27686_9_gram302_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x52b6b2a3b5735273b79292a0b3a9b39875a39873a9409740b79497a387a392a390a3a9839873a2739871a341a04140313270a940974087a3a073a471a3715371437197417031 box27686_9_gram302_run0_eq (box27686_9_gram302_run32_eq)

def box27686_9_gram302 : Tree 12 := .close 35 0x52b6b2a3b5735273b79292a0b3a9b39875a39873a9409740b79497a387a392a390a3a9839873a2739871a341a04140313270a940974087a3a073a471a3715371437197417031
private theorem box27686_9_gram302_checked : box27686_9_gram302.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram300_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram302_run (by decide +kernel)

def box27686_9_gram300 : Tree 12 := .split 0 0x0 1 7 (-100340092529788) box27686_9_gram301 box27686_9_gram302
private theorem box27686_9_gram300_checked : box27686_9_gram300.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram299_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram300_run box27686_9_gram300_left_eq box27686_9_gram300_right_eq box27686_9_gram301_checked box27686_9_gram302_checked

private def box27686_9_gram303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram299_right.bind (run row27686Orientation.signs 10 0x98408493847184a787a380a3a341a04187a1a471))).map Grid.toRows)
private def box27686_9_gram303_run0 : Option (Grid 12) := box27686_9_gram303_run0Rows.map Grid.ofRows
private theorem box27686_9_gram303_run0_eq : (box27686_9_gram299_right.bind (run row27686Orientation.signs 10 0x98408493847184a787a380a3a341a04187a1a471)) = box27686_9_gram303_run0 := by decide +kernel

private theorem box27686_9_gram303_run : box27686_9_gram299_right.bind (run row27686Orientation.signs 10 0x98408493847184a787a380a3a341a04187a1a471) = box27686_9_gram303_run0 :=
  box27686_9_gram303_run0_eq

private def box27686_9_gram303_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram303_run0 0 0 1 7 (-100340092529788) false).map Grid.toRows)
private def box27686_9_gram303_left : Option (Grid 12) := box27686_9_gram303_leftRows.map Grid.ofRows
private theorem box27686_9_gram303_left_eq : splitChild? row27686Orientation.signs box27686_9_gram303_run0 0 0 1 7 (-100340092529788) false = box27686_9_gram303_left := by decide +kernel

private def box27686_9_gram303_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram303_run0 0 0 1 7 (-100340092529788) true).map Grid.toRows)
private def box27686_9_gram303_right : Option (Grid 12) := box27686_9_gram303_rightRows.map Grid.ofRows
private theorem box27686_9_gram303_right_eq : splitChild? row27686Orientation.signs box27686_9_gram303_run0 0 0 1 7 (-100340092529788) true = box27686_9_gram303_right := by decide +kernel

private def box27686_9_gram304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram303_left.bind (run row27686Orientation.signs 32 0xb253b562b3a9a9b8b2a852b6b265b573ba32b781a940b7a8b198b265b1939083b573ba3280915371a051b398b375b265b7839873b5738273527391739740b398b79487a375a38793b78397839873a2738073507353718741a341a041403132709840974087a3849375a1a471a371437197417031))).map Grid.toRows)
private def box27686_9_gram304_run0 : Option (Grid 12) := box27686_9_gram304_run0Rows.map Grid.ofRows
private theorem box27686_9_gram304_run0_eq : (box27686_9_gram303_left.bind (run row27686Orientation.signs 32 0xb253b562b3a9a9b8b2a852b6b265b573ba32b781a940b7a8b198b265b1939083b573ba3280915371a051b398b375b265b7839873b5738273527391739740b398b79487a375a38793b78397839873a2738073507353718741a341a041403132709840974087a3849375a1a471a371437197417031)) = box27686_9_gram304_run0 := by decide +kernel

private def box27686_9_gram304_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram304_run0.bind (run row27686Orientation.signs 26 0xb253b562b3a9a9b8b2a852b6b265b573ba32b781a940b7a8b198b265b1939083b573ba3280915371a051b398b375b265b7839873))).map Grid.toRows)
private def box27686_9_gram304_run32 : Option (Grid 12) := box27686_9_gram304_run32Rows.map Grid.ofRows
private theorem box27686_9_gram304_run32_eq : (box27686_9_gram304_run0.bind (run row27686Orientation.signs 26 0xb253b562b3a9a9b8b2a852b6b265b573ba32b781a940b7a8b198b265b1939083b573ba3280915371a051b398b375b265b7839873)) = box27686_9_gram304_run32 := by decide +kernel

private theorem box27686_9_gram304_run : box27686_9_gram303_left.bind (run row27686Orientation.signs 58 0xb253b562b3a9a9b8b2a852b6b265b573ba32b781a940b7a8b198b265b1939083b573ba3280915371a051b398b375b265b7839873b5738273527391739740b398b79487a375a38793b78397839873a2738073507353718741a341a041403132709840974087a3849375a1a471a371437197417031) = box27686_9_gram304_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0xb253b562b3a9a9b8b2a852b6b265b573ba32b781a940b7a8b198b265b1939083b573ba3280915371a051b398b375b265b7839873b5738273527391739740b398b79487a375a38793b78397839873a2738073507353718741a341a041403132709840974087a3849375a1a471a371437197417031 box27686_9_gram304_run0_eq (box27686_9_gram304_run32_eq)

def box27686_9_gram304 : Tree 12 := .close 58 0xb253b562b3a9a9b8b2a852b6b265b573ba32b781a940b7a8b198b265b1939083b573ba3280915371a051b398b375b265b7839873b5738273527391739740b398b79487a375a38793b78397839873a2738073507353718741a341a041403132709840974087a3849375a1a471a371437197417031
private theorem box27686_9_gram304_checked : box27686_9_gram304.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram303_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram304_run (by decide +kernel)

private def box27686_9_gram305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram303_right.bind (run row27686Orientation.signs 32 0x70627691609196b861a5a651a621862186b996b861a5a6218621961061a5a6759783987382739173a653635260525371503197409140632087a375a38793a2735273217360525371a3415031403132709840974075a384935273507375a1a4715371437197417031))).map Grid.toRows)
private def box27686_9_gram305_run0 : Option (Grid 12) := box27686_9_gram305_run0Rows.map Grid.ofRows
private theorem box27686_9_gram305_run0_eq : (box27686_9_gram303_right.bind (run row27686Orientation.signs 32 0x70627691609196b861a5a651a621862186b996b861a5a6218621961061a5a6759783987382739173a653635260525371503197409140632087a375a38793a2735273217360525371a3415031403132709840974075a384935273507375a1a4715371437197417031)) = box27686_9_gram305_run0 := by decide +kernel

private def box27686_9_gram305_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram305_run0.bind (run row27686Orientation.signs 20 0x70627691609196b861a5a651a621862186b996b861a5a6218621961061a5a6759783987382739173))).map Grid.toRows)
private def box27686_9_gram305_run32 : Option (Grid 12) := box27686_9_gram305_run32Rows.map Grid.ofRows
private theorem box27686_9_gram305_run32_eq : (box27686_9_gram305_run0.bind (run row27686Orientation.signs 20 0x70627691609196b861a5a651a621862186b996b861a5a6218621961061a5a6759783987382739173)) = box27686_9_gram305_run32 := by decide +kernel

private theorem box27686_9_gram305_run : box27686_9_gram303_right.bind (run row27686Orientation.signs 52 0x70627691609196b861a5a651a621862186b996b861a5a6218621961061a5a6759783987382739173a653635260525371503197409140632087a375a38793a2735273217360525371a3415031403132709840974075a384935273507375a1a4715371437197417031) = box27686_9_gram305_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x70627691609196b861a5a651a621862186b996b861a5a6218621961061a5a6759783987382739173a653635260525371503197409140632087a375a38793a2735273217360525371a3415031403132709840974075a384935273507375a1a4715371437197417031 box27686_9_gram305_run0_eq (box27686_9_gram305_run32_eq)

def box27686_9_gram305 : Tree 12 := .close 52 0x70627691609196b861a5a651a621862186b996b861a5a6218621961061a5a6759783987382739173a653635260525371503197409140632087a375a38793a2735273217360525371a3415031403132709840974075a384935273507375a1a4715371437197417031
private theorem box27686_9_gram305_checked : box27686_9_gram305.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram303_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram305_run (by decide +kernel)

def box27686_9_gram303 : Tree 12 := .split 10 0x98408493847184a787a380a3a341a04187a1a471 1 7 (-100340092529788) box27686_9_gram304 box27686_9_gram305
private theorem box27686_9_gram303_checked : box27686_9_gram303.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram299_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram303_run box27686_9_gram303_left_eq box27686_9_gram303_right_eq box27686_9_gram304_checked box27686_9_gram305_checked

def box27686_9_gram299 : Tree 12 := .split 5 0x98313270914343717031 1 10 (147137857037959) box27686_9_gram300 box27686_9_gram303
private theorem box27686_9_gram299_checked : box27686_9_gram299.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram298_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram299_run box27686_9_gram299_left_eq box27686_9_gram299_right_eq box27686_9_gram300_checked box27686_9_gram303_checked

private def box27686_9_gram306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram298_right.bind (run row27686Orientation.signs 2 0x50737031))).map Grid.toRows)
private def box27686_9_gram306_run0 : Option (Grid 12) := box27686_9_gram306_run0Rows.map Grid.ofRows
private theorem box27686_9_gram306_run0_eq : (box27686_9_gram298_right.bind (run row27686Orientation.signs 2 0x50737031)) = box27686_9_gram306_run0 := by decide +kernel

private theorem box27686_9_gram306_run : box27686_9_gram298_right.bind (run row27686Orientation.signs 2 0x50737031) = box27686_9_gram306_run0 :=
  box27686_9_gram306_run0_eq

private def box27686_9_gram306_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram306_run0 0 0 1 10 (147137857037959) false).map Grid.toRows)
private def box27686_9_gram306_left : Option (Grid 12) := box27686_9_gram306_leftRows.map Grid.ofRows
private theorem box27686_9_gram306_left_eq : splitChild? row27686Orientation.signs box27686_9_gram306_run0 0 0 1 10 (147137857037959) false = box27686_9_gram306_left := by decide +kernel

private def box27686_9_gram306_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram306_run0 0 0 1 10 (147137857037959) true).map Grid.toRows)
private def box27686_9_gram306_right : Option (Grid 12) := box27686_9_gram306_rightRows.map Grid.ofRows
private theorem box27686_9_gram306_right_eq : splitChild? row27686Orientation.signs box27686_9_gram306_run0 0 0 1 10 (147137857037959) true = box27686_9_gram306_right := by decide +kernel

private def box27686_9_gram307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram306_left.bind (run row27686Orientation.signs 4 0xa940a041a471a051))).map Grid.toRows)
private def box27686_9_gram307_run0 : Option (Grid 12) := box27686_9_gram307_run0Rows.map Grid.ofRows
private theorem box27686_9_gram307_run0_eq : (box27686_9_gram306_left.bind (run row27686Orientation.signs 4 0xa940a041a471a051)) = box27686_9_gram307_run0 := by decide +kernel

private theorem box27686_9_gram307_run : box27686_9_gram306_left.bind (run row27686Orientation.signs 4 0xa940a041a471a051) = box27686_9_gram307_run0 :=
  box27686_9_gram307_run0_eq

private def box27686_9_gram307_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram307_run0 0 0 1 7 (-100340092529788) false).map Grid.toRows)
private def box27686_9_gram307_left : Option (Grid 12) := box27686_9_gram307_leftRows.map Grid.ofRows
private theorem box27686_9_gram307_left_eq : splitChild? row27686Orientation.signs box27686_9_gram307_run0 0 0 1 7 (-100340092529788) false = box27686_9_gram307_left := by decide +kernel

private def box27686_9_gram307_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram307_run0 0 0 1 7 (-100340092529788) true).map Grid.toRows)
private def box27686_9_gram307_right : Option (Grid 12) := box27686_9_gram307_rightRows.map Grid.ofRows
private theorem box27686_9_gram307_right_eq : splitChild? row27686Orientation.signs box27686_9_gram307_run0 0 0 1 7 (-100340092529788) true = box27686_9_gram307_right := by decide +kernel

private def box27686_9_gram308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram307_left.bind (run row27686Orientation.signs 19 0x40a940a8a094a0848493a983987380739871a341a0414031974097a387a3a471a37143717031))).map Grid.toRows)
private def box27686_9_gram308_run0 : Option (Grid 12) := box27686_9_gram308_run0Rows.map Grid.ofRows
private theorem box27686_9_gram308_run0_eq : (box27686_9_gram307_left.bind (run row27686Orientation.signs 19 0x40a940a8a094a0848493a983987380739871a341a0414031974097a387a3a471a37143717031)) = box27686_9_gram308_run0 := by decide +kernel

private theorem box27686_9_gram308_run : box27686_9_gram307_left.bind (run row27686Orientation.signs 19 0x40a940a8a094a0848493a983987380739871a341a0414031974097a387a3a471a37143717031) = box27686_9_gram308_run0 :=
  box27686_9_gram308_run0_eq

def box27686_9_gram308 : Tree 12 := .close 19 0x40a940a8a094a0848493a983987380739871a341a0414031974097a387a3a471a37143717031
private theorem box27686_9_gram308_checked : box27686_9_gram308.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram307_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram308_run (by decide +kernel)

private def box27686_9_gram309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram307_right.bind (run row27686Orientation.signs 32 0x21b6b1a561a5b2a3b573a273b792ba32a341a62192a0a490b3a9b198b265b794917490a3b19397839873b5738173b7926152a0518741503192a0a9409740b398b794917497a387a392a390a38493a9839873a2735273217398715371a341a04140313270974097a387a375a1a471a37143717031))).map Grid.toRows)
private def box27686_9_gram309_run0 : Option (Grid 12) := box27686_9_gram309_run0Rows.map Grid.ofRows
private theorem box27686_9_gram309_run0_eq : (box27686_9_gram307_right.bind (run row27686Orientation.signs 32 0x21b6b1a561a5b2a3b573a273b792ba32a341a62192a0a490b3a9b198b265b794917490a3b19397839873b5738173b7926152a0518741503192a0a9409740b398b794917497a387a392a390a38493a9839873a2735273217398715371a341a04140313270974097a387a375a1a471a37143717031)) = box27686_9_gram309_run0 := by decide +kernel

private def box27686_9_gram309_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram309_run0.bind (run row27686Orientation.signs 26 0x21b6b1a561a5b2a3b573a273b792ba32a341a62192a0a490b3a9b198b265b794917490a3b19397839873b5738173b7926152a051))).map Grid.toRows)
private def box27686_9_gram309_run32 : Option (Grid 12) := box27686_9_gram309_run32Rows.map Grid.ofRows
private theorem box27686_9_gram309_run32_eq : (box27686_9_gram309_run0.bind (run row27686Orientation.signs 26 0x21b6b1a561a5b2a3b573a273b792ba32a341a62192a0a490b3a9b198b265b794917490a3b19397839873b5738173b7926152a051)) = box27686_9_gram309_run32 := by decide +kernel

private theorem box27686_9_gram309_run : box27686_9_gram307_right.bind (run row27686Orientation.signs 58 0x21b6b1a561a5b2a3b573a273b792ba32a341a62192a0a490b3a9b198b265b794917490a3b19397839873b5738173b7926152a0518741503192a0a9409740b398b794917497a387a392a390a38493a9839873a2735273217398715371a341a04140313270974097a387a375a1a471a37143717031) = box27686_9_gram309_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0x21b6b1a561a5b2a3b573a273b792ba32a341a62192a0a490b3a9b198b265b794917490a3b19397839873b5738173b7926152a0518741503192a0a9409740b398b794917497a387a392a390a38493a9839873a2735273217398715371a341a04140313270974097a387a375a1a471a37143717031 box27686_9_gram309_run0_eq (box27686_9_gram309_run32_eq)

def box27686_9_gram309 : Tree 12 := .close 58 0x21b6b1a561a5b2a3b573a273b792ba32a341a62192a0a490b3a9b198b265b794917490a3b19397839873b5738173b7926152a0518741503192a0a9409740b398b794917497a387a392a390a38493a9839873a2735273217398715371a341a04140313270974097a387a375a1a471a37143717031
private theorem box27686_9_gram309_checked : box27686_9_gram309.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram307_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram309_run (by decide +kernel)

def box27686_9_gram307 : Tree 12 := .split 4 0xa940a041a471a051 1 7 (-100340092529788) box27686_9_gram308 box27686_9_gram309
private theorem box27686_9_gram307_checked : box27686_9_gram307.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram306_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram307_run box27686_9_gram307_left_eq box27686_9_gram307_right_eq box27686_9_gram308_checked box27686_9_gram309_checked

private def box27686_9_gram310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram306_right.bind (run row27686Orientation.signs 8 0x84a798a387a3a341a94087a1a471a051))).map Grid.toRows)
private def box27686_9_gram310_run0 : Option (Grid 12) := box27686_9_gram310_run0Rows.map Grid.ofRows
private theorem box27686_9_gram310_run0_eq : (box27686_9_gram306_right.bind (run row27686Orientation.signs 8 0x84a798a387a3a341a94087a1a471a051)) = box27686_9_gram310_run0 := by decide +kernel

private theorem box27686_9_gram310_run : box27686_9_gram306_right.bind (run row27686Orientation.signs 8 0x84a798a387a3a341a94087a1a471a051) = box27686_9_gram310_run0 :=
  box27686_9_gram310_run0_eq

private def box27686_9_gram310_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram310_run0 0 0 1 7 (-100340092529788) false).map Grid.toRows)
private def box27686_9_gram310_left : Option (Grid 12) := box27686_9_gram310_leftRows.map Grid.ofRows
private theorem box27686_9_gram310_left_eq : splitChild? row27686Orientation.signs box27686_9_gram310_run0 0 0 1 7 (-100340092529788) false = box27686_9_gram310_left := by decide +kernel

private def box27686_9_gram310_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram310_run0 0 0 1 7 (-100340092529788) true).map Grid.toRows)
private def box27686_9_gram310_right : Option (Grid 12) := box27686_9_gram310_rightRows.map Grid.ofRows
private theorem box27686_9_gram310_right_eq : splitChild? row27686Orientation.signs box27686_9_gram310_run0 0 0 1 7 (-100340092529788) true = box27686_9_gram310_right := by decide +kernel

private def box27686_9_gram311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram310_left.bind (run row27686Orientation.signs 32 0xb253b562b532b3a9a9b8b2a8b375b265b5738273b792ba3292a0b7a8b398b375b26587939873b573a9409740b7a8ba32b265b783b573b398b7948793b783978398739073a05150319740b39887a392a390a38793a98397839873a27352735371a341a04140313270a9409840974087a38493807375a1a4718471a371437197417031))).map Grid.toRows)
private def box27686_9_gram311_run0 : Option (Grid 12) := box27686_9_gram311_run0Rows.map Grid.ofRows
private theorem box27686_9_gram311_run0_eq : (box27686_9_gram310_left.bind (run row27686Orientation.signs 32 0xb253b562b532b3a9a9b8b2a8b375b265b5738273b792ba3292a0b7a8b398b375b26587939873b573a9409740b7a8ba32b265b783b573b398b7948793b783978398739073a05150319740b39887a392a390a38793a98397839873a27352735371a341a04140313270a9409840974087a38493807375a1a4718471a371437197417031)) = box27686_9_gram311_run0 := by decide +kernel

private def box27686_9_gram311_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram311_run0.bind (run row27686Orientation.signs 32 0xb253b562b532b3a9a9b8b2a8b375b265b5738273b792ba3292a0b7a8b398b375b26587939873b573a9409740b7a8ba32b265b783b573b398b7948793b78397839873))).map Grid.toRows)
private def box27686_9_gram311_run32 : Option (Grid 12) := box27686_9_gram311_run32Rows.map Grid.ofRows
private theorem box27686_9_gram311_run32_eq : (box27686_9_gram311_run0.bind (run row27686Orientation.signs 32 0xb253b562b532b3a9a9b8b2a8b375b265b5738273b792ba3292a0b7a8b398b375b26587939873b573a9409740b7a8ba32b265b783b573b398b7948793b78397839873)) = box27686_9_gram311_run32 := by decide +kernel

private def box27686_9_gram311_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram311_run32.bind (run row27686Orientation.signs 1 0xb253))).map Grid.toRows)
private def box27686_9_gram311_run64 : Option (Grid 12) := box27686_9_gram311_run64Rows.map Grid.ofRows
private theorem box27686_9_gram311_run64_eq : (box27686_9_gram311_run32.bind (run row27686Orientation.signs 1 0xb253)) = box27686_9_gram311_run64 := by decide +kernel

private theorem box27686_9_gram311_run : box27686_9_gram310_left.bind (run row27686Orientation.signs 65 0xb253b562b532b3a9a9b8b2a8b375b265b5738273b792ba3292a0b7a8b398b375b26587939873b573a9409740b7a8ba32b265b783b573b398b7948793b783978398739073a05150319740b39887a392a390a38793a98397839873a27352735371a341a04140313270a9409840974087a38493807375a1a4718471a371437197417031) = box27686_9_gram311_run64 :=
  run_from_eq row27686Orientation.signs 32 33 0xb253b562b532b3a9a9b8b2a8b375b265b5738273b792ba3292a0b7a8b398b375b26587939873b573a9409740b7a8ba32b265b783b573b398b7948793b783978398739073a05150319740b39887a392a390a38793a98397839873a27352735371a341a04140313270a9409840974087a38493807375a1a4718471a371437197417031 box27686_9_gram311_run0_eq (run_from_eq row27686Orientation.signs 32 1 0xb253b562b532b3a9a9b8b2a8b375b265b5738273b792ba3292a0b7a8b398b375b26587939873b573a9409740b7a8ba32b265b783b573b398b7948793b78397839873 box27686_9_gram311_run32_eq (box27686_9_gram311_run64_eq))

def box27686_9_gram311 : Tree 12 := .close 65 0xb253b562b532b3a9a9b8b2a8b375b265b5738273b792ba3292a0b7a8b398b375b26587939873b573a9409740b7a8ba32b265b783b573b398b7948793b783978398739073a05150319740b39887a392a390a38793a98397839873a27352735371a341a04140313270a9409840974087a38493807375a1a4718471a371437197417031
private theorem box27686_9_gram311_checked : box27686_9_gram311.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram310_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram311_run (by decide +kernel)

private def box27686_9_gram312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram310_right.bind (run row27686Orientation.signs 32 0x76a3a693769396836372769186b996b861a59671a651a621862161a5827376a2a621a94061a5879397839873a6219740914087a3a2732173a341a04140313270984061a597a3849380739143a4718471637143717031))).map Grid.toRows)
private def box27686_9_gram312_run0 : Option (Grid 12) := box27686_9_gram312_run0Rows.map Grid.ofRows
private theorem box27686_9_gram312_run0_eq : (box27686_9_gram310_right.bind (run row27686Orientation.signs 32 0x76a3a693769396836372769186b996b861a59671a651a621862161a5827376a2a621a94061a5879397839873a6219740914087a3a2732173a341a04140313270984061a597a3849380739143a4718471637143717031)) = box27686_9_gram312_run0 := by decide +kernel

private def box27686_9_gram312_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram312_run0.bind (run row27686Orientation.signs 11 0x76a3a693769396836372769186b996b861a59671a651))).map Grid.toRows)
private def box27686_9_gram312_run32 : Option (Grid 12) := box27686_9_gram312_run32Rows.map Grid.ofRows
private theorem box27686_9_gram312_run32_eq : (box27686_9_gram312_run0.bind (run row27686Orientation.signs 11 0x76a3a693769396836372769186b996b861a59671a651)) = box27686_9_gram312_run32 := by decide +kernel

private theorem box27686_9_gram312_run : box27686_9_gram310_right.bind (run row27686Orientation.signs 43 0x76a3a693769396836372769186b996b861a59671a651a621862161a5827376a2a621a94061a5879397839873a6219740914087a3a2732173a341a04140313270984061a597a3849380739143a4718471637143717031) = box27686_9_gram312_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x76a3a693769396836372769186b996b861a59671a651a621862161a5827376a2a621a94061a5879397839873a6219740914087a3a2732173a341a04140313270984061a597a3849380739143a4718471637143717031 box27686_9_gram312_run0_eq (box27686_9_gram312_run32_eq)

def box27686_9_gram312 : Tree 12 := .close 43 0x76a3a693769396836372769186b996b861a59671a651a621862161a5827376a2a621a94061a5879397839873a6219740914087a3a2732173a341a04140313270984061a597a3849380739143a4718471637143717031
private theorem box27686_9_gram312_checked : box27686_9_gram312.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram310_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram312_run (by decide +kernel)

def box27686_9_gram310 : Tree 12 := .split 8 0x84a798a387a3a341a94087a1a471a051 1 7 (-100340092529788) box27686_9_gram311 box27686_9_gram312
private theorem box27686_9_gram310_checked : box27686_9_gram310.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram306_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram310_run box27686_9_gram310_left_eq box27686_9_gram310_right_eq box27686_9_gram311_checked box27686_9_gram312_checked

def box27686_9_gram306 : Tree 12 := .split 2 0x50737031 1 10 (147137857037959) box27686_9_gram307 box27686_9_gram310
private theorem box27686_9_gram306_checked : box27686_9_gram306.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram298_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram306_run box27686_9_gram306_left_eq box27686_9_gram306_right_eq box27686_9_gram307_checked box27686_9_gram310_checked

def box27686_9_gram298 : Tree 12 := .split 1 0x75a1 3 7 (1031904567684) box27686_9_gram299 box27686_9_gram306
private theorem box27686_9_gram298_checked : box27686_9_gram298.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram290_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram298_run box27686_9_gram298_left_eq box27686_9_gram298_right_eq box27686_9_gram299_checked box27686_9_gram306_checked

def box27686_9_gram290 : Tree 12 := .split 6 0x91409230a931403191434371 1 10 (135438415910916) box27686_9_gram291 box27686_9_gram298
theorem box27686_9_gram290_checked : box27686_9_gram290.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram289_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram290_run box27686_9_gram290_left_eq box27686_9_gram290_right_eq box27686_9_gram291_checked box27686_9_gram298_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
