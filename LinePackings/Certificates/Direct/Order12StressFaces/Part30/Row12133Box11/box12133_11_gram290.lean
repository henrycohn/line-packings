module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box11.Bounds

/-! # Gram checks for row 12133 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12133_11_gram290_run : box12133_11_gram246_right.bind (run row12133Orientation.signs 0 0x0) = box12133_11_gram246_right :=
  run_from_zero row12133Orientation.signs 0 box12133_11_gram246_right

private def box12133_11_gram290_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram246_right 0 0 4 8 (101517968705586) false).map Grid.toRows)
private def box12133_11_gram290_left : Option (Grid 12) := box12133_11_gram290_leftRows.map Grid.ofRows
private theorem box12133_11_gram290_left_eq : splitChild? row12133Orientation.signs box12133_11_gram246_right 0 0 4 8 (101517968705586) false = box12133_11_gram290_left := by decide +kernel

private def box12133_11_gram290_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram246_right 0 0 4 8 (101517968705586) true).map Grid.toRows)
private def box12133_11_gram290_right : Option (Grid 12) := box12133_11_gram290_rightRows.map Grid.ofRows
private theorem box12133_11_gram290_right_eq : splitChild? row12133Orientation.signs box12133_11_gram246_right 0 0 4 8 (101517968705586) true = box12133_11_gram290_right := by decide +kernel

private def box12133_11_gram291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram290_left.bind (run row12133Orientation.signs 2 0xb4989184))).map Grid.toRows)
private def box12133_11_gram291_run0 : Option (Grid 12) := box12133_11_gram291_run0Rows.map Grid.ofRows
private theorem box12133_11_gram291_run0_eq : (box12133_11_gram290_left.bind (run row12133Orientation.signs 2 0xb4989184)) = box12133_11_gram291_run0 := by decide +kernel

private theorem box12133_11_gram291_run : box12133_11_gram290_left.bind (run row12133Orientation.signs 2 0xb4989184) = box12133_11_gram291_run0 :=
  box12133_11_gram291_run0_eq

private def box12133_11_gram291_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram291_run0 0 0 1 10 (162539828117554) false).map Grid.toRows)
private def box12133_11_gram291_left : Option (Grid 12) := box12133_11_gram291_leftRows.map Grid.ofRows
private theorem box12133_11_gram291_left_eq : splitChild? row12133Orientation.signs box12133_11_gram291_run0 0 0 1 10 (162539828117554) false = box12133_11_gram291_left := by decide +kernel

private def box12133_11_gram291_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram291_run0 0 0 1 10 (162539828117554) true).map Grid.toRows)
private def box12133_11_gram291_right : Option (Grid 12) := box12133_11_gram291_rightRows.map Grid.ofRows
private theorem box12133_11_gram291_right_eq : splitChild? row12133Orientation.signs box12133_11_gram291_run0 0 0 1 10 (162539828117554) true = box12133_11_gram291_right := by decide +kernel

private theorem box12133_11_gram292_run : box12133_11_gram291_left.bind (run row12133Orientation.signs 0 0x0) = box12133_11_gram291_left :=
  run_from_zero row12133Orientation.signs 0 box12133_11_gram291_left

private def box12133_11_gram292_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram291_left 0 0 1 8 (163571857746970) false).map Grid.toRows)
private def box12133_11_gram292_left : Option (Grid 12) := box12133_11_gram292_leftRows.map Grid.ofRows
private theorem box12133_11_gram292_left_eq : splitChild? row12133Orientation.signs box12133_11_gram291_left 0 0 1 8 (163571857746970) false = box12133_11_gram292_left := by decide +kernel

private def box12133_11_gram292_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram291_left 0 0 1 8 (163571857746970) true).map Grid.toRows)
private def box12133_11_gram292_right : Option (Grid 12) := box12133_11_gram292_rightRows.map Grid.ofRows
private theorem box12133_11_gram292_right_eq : splitChild? row12133Orientation.signs box12133_11_gram291_left 0 0 1 8 (163571857746970) true = box12133_11_gram292_right := by decide +kernel

private def box12133_11_gram293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram292_left.bind (run row12133Orientation.signs 1 0x8031))).map Grid.toRows)
private def box12133_11_gram293_run0 : Option (Grid 12) := box12133_11_gram293_run0Rows.map Grid.ofRows
private theorem box12133_11_gram293_run0_eq : (box12133_11_gram292_left.bind (run row12133Orientation.signs 1 0x8031)) = box12133_11_gram293_run0 := by decide +kernel

private theorem box12133_11_gram293_run : box12133_11_gram292_left.bind (run row12133Orientation.signs 1 0x8031) = box12133_11_gram293_run0 :=
  box12133_11_gram293_run0_eq

private def box12133_11_gram293_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram293_run0 0 0 4 8 (63506969555342) false).map Grid.toRows)
private def box12133_11_gram293_left : Option (Grid 12) := box12133_11_gram293_leftRows.map Grid.ofRows
private theorem box12133_11_gram293_left_eq : splitChild? row12133Orientation.signs box12133_11_gram293_run0 0 0 4 8 (63506969555342) false = box12133_11_gram293_left := by decide +kernel

private def box12133_11_gram293_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram293_run0 0 0 4 8 (63506969555342) true).map Grid.toRows)
private def box12133_11_gram293_right : Option (Grid 12) := box12133_11_gram293_rightRows.map Grid.ofRows
private theorem box12133_11_gram293_right_eq : splitChild? row12133Orientation.signs box12133_11_gram293_run0 0 0 4 8 (63506969555342) true = box12133_11_gram293_right := by decide +kernel

private def box12133_11_gram294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram293_left.bind (run row12133Orientation.signs 3 0x903193819184))).map Grid.toRows)
private def box12133_11_gram294_run0 : Option (Grid 12) := box12133_11_gram294_run0Rows.map Grid.ofRows
private theorem box12133_11_gram294_run0_eq : (box12133_11_gram293_left.bind (run row12133Orientation.signs 3 0x903193819184)) = box12133_11_gram294_run0 := by decide +kernel

private theorem box12133_11_gram294_run : box12133_11_gram293_left.bind (run row12133Orientation.signs 3 0x903193819184) = box12133_11_gram294_run0 :=
  box12133_11_gram294_run0_eq

private def box12133_11_gram294_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram294_run0 0 0 1 10 (139699185165478) false).map Grid.toRows)
private def box12133_11_gram294_left : Option (Grid 12) := box12133_11_gram294_leftRows.map Grid.ofRows
private theorem box12133_11_gram294_left_eq : splitChild? row12133Orientation.signs box12133_11_gram294_run0 0 0 1 10 (139699185165478) false = box12133_11_gram294_left := by decide +kernel

private def box12133_11_gram294_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram294_run0 0 0 1 10 (139699185165478) true).map Grid.toRows)
private def box12133_11_gram294_right : Option (Grid 12) := box12133_11_gram294_rightRows.map Grid.ofRows
private theorem box12133_11_gram294_right_eq : splitChild? row12133Orientation.signs box12133_11_gram294_run0 0 0 1 10 (139699185165478) true = box12133_11_gram294_right := by decide +kernel

private theorem box12133_11_gram295_run : box12133_11_gram294_left.bind (run row12133Orientation.signs 0 0x0) = box12133_11_gram294_left :=
  run_from_zero row12133Orientation.signs 0 box12133_11_gram294_left

private def box12133_11_gram295_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram294_left 0 0 1 8 (141247229609602) false).map Grid.toRows)
private def box12133_11_gram295_left : Option (Grid 12) := box12133_11_gram295_leftRows.map Grid.ofRows
private theorem box12133_11_gram295_left_eq : splitChild? row12133Orientation.signs box12133_11_gram294_left 0 0 1 8 (141247229609602) false = box12133_11_gram295_left := by decide +kernel

private def box12133_11_gram295_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram294_left 0 0 1 8 (141247229609602) true).map Grid.toRows)
private def box12133_11_gram295_right : Option (Grid 12) := box12133_11_gram295_rightRows.map Grid.ofRows
private theorem box12133_11_gram295_right_eq : splitChild? row12133Orientation.signs box12133_11_gram294_left 0 0 1 8 (141247229609602) true = box12133_11_gram295_right := by decide +kernel

private def box12133_11_gram296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram295_left.bind (run row12133Orientation.signs 4 0xb580b09890818031))).map Grid.toRows)
private def box12133_11_gram296_run0 : Option (Grid 12) := box12133_11_gram296_run0Rows.map Grid.ofRows
private theorem box12133_11_gram296_run0_eq : (box12133_11_gram295_left.bind (run row12133Orientation.signs 4 0xb580b09890818031)) = box12133_11_gram296_run0 := by decide +kernel

private theorem box12133_11_gram296_run : box12133_11_gram295_left.bind (run row12133Orientation.signs 4 0xb580b09890818031) = box12133_11_gram296_run0 :=
  box12133_11_gram296_run0_eq

private def box12133_11_gram296_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram296_run0 0 0 4 8 (44501469980220) false).map Grid.toRows)
private def box12133_11_gram296_left : Option (Grid 12) := box12133_11_gram296_leftRows.map Grid.ofRows
private theorem box12133_11_gram296_left_eq : splitChild? row12133Orientation.signs box12133_11_gram296_run0 0 0 4 8 (44501469980220) false = box12133_11_gram296_left := by decide +kernel

private def box12133_11_gram296_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram296_run0 0 0 4 8 (44501469980220) true).map Grid.toRows)
private def box12133_11_gram296_right : Option (Grid 12) := box12133_11_gram296_rightRows.map Grid.ofRows
private theorem box12133_11_gram296_right_eq : splitChild? row12133Orientation.signs box12133_11_gram296_run0 0 0 4 8 (44501469980220) true = box12133_11_gram296_right := by decide +kernel

private def box12133_11_gram297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram296_left.bind (run row12133Orientation.signs 7 0x805151a951a4a94154b8b4989184))).map Grid.toRows)
private def box12133_11_gram297_run0 : Option (Grid 12) := box12133_11_gram297_run0Rows.map Grid.ofRows
private theorem box12133_11_gram297_run0_eq : (box12133_11_gram296_left.bind (run row12133Orientation.signs 7 0x805151a951a4a94154b8b4989184)) = box12133_11_gram297_run0 := by decide +kernel

private theorem box12133_11_gram297_run : box12133_11_gram296_left.bind (run row12133Orientation.signs 7 0x805151a951a4a94154b8b4989184) = box12133_11_gram297_run0 :=
  box12133_11_gram297_run0_eq

def box12133_11_gram297 : Tree 12 := .close 7 0x805151a951a4a94154b8b4989184
private theorem box12133_11_gram297_checked : box12133_11_gram297.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram296_left = true :=
  Tree.checkToFrom_close_eq box12133_11_gram297_run (by decide +kernel)

private def box12133_11_gram298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram296_right.bind (run row12133Orientation.signs 4 0x108551a454b8b498))).map Grid.toRows)
private def box12133_11_gram298_run0 : Option (Grid 12) := box12133_11_gram298_run0Rows.map Grid.ofRows
private theorem box12133_11_gram298_run0_eq : (box12133_11_gram296_right.bind (run row12133Orientation.signs 4 0x108551a454b8b498)) = box12133_11_gram298_run0 := by decide +kernel

private theorem box12133_11_gram298_run : box12133_11_gram296_right.bind (run row12133Orientation.signs 4 0x108551a454b8b498) = box12133_11_gram298_run0 :=
  box12133_11_gram298_run0_eq

def box12133_11_gram298 : Tree 12 := .close 4 0x108551a454b8b498
private theorem box12133_11_gram298_checked : box12133_11_gram298.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram296_right = true :=
  Tree.checkToFrom_close_eq box12133_11_gram298_run (by decide +kernel)

def box12133_11_gram296 : Tree 12 := .split 4 0xb580b09890818031 4 8 (44501469980220) box12133_11_gram297 box12133_11_gram298
private theorem box12133_11_gram296_checked : box12133_11_gram296.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram295_left = true :=
  Tree.checkToFrom_split_eq box12133_11_gram296_run box12133_11_gram296_left_eq box12133_11_gram296_right_eq box12133_11_gram297_checked box12133_11_gram298_checked

private def box12133_11_gram299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram295_right.bind (run row12133Orientation.signs 19 0x108551a454b8b58151a454b8b493b580b398b09893819031b198519893849184438190818031))).map Grid.toRows)
private def box12133_11_gram299_run0 : Option (Grid 12) := box12133_11_gram299_run0Rows.map Grid.ofRows
private theorem box12133_11_gram299_run0_eq : (box12133_11_gram295_right.bind (run row12133Orientation.signs 19 0x108551a454b8b58151a454b8b493b580b398b09893819031b198519893849184438190818031)) = box12133_11_gram299_run0 := by decide +kernel

private theorem box12133_11_gram299_run : box12133_11_gram295_right.bind (run row12133Orientation.signs 19 0x108551a454b8b58151a454b8b493b580b398b09893819031b198519893849184438190818031) = box12133_11_gram299_run0 :=
  box12133_11_gram299_run0_eq

def box12133_11_gram299 : Tree 12 := .close 19 0x108551a454b8b58151a454b8b493b580b398b09893819031b198519893849184438190818031
private theorem box12133_11_gram299_checked : box12133_11_gram299.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram295_right = true :=
  Tree.checkToFrom_close_eq box12133_11_gram299_run (by decide +kernel)

def box12133_11_gram295 : Tree 12 := .split 0 0x0 1 8 (141247229609602) box12133_11_gram296 box12133_11_gram299
private theorem box12133_11_gram295_checked : box12133_11_gram295.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram294_left = true :=
  Tree.checkToFrom_split_eq box12133_11_gram295_run box12133_11_gram295_left_eq box12133_11_gram295_right_eq box12133_11_gram296_checked box12133_11_gram299_checked

private def box12133_11_gram300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram294_right.bind (run row12133Orientation.signs 5 0x54a1a941519891a451a4))).map Grid.toRows)
private def box12133_11_gram300_run0 : Option (Grid 12) := box12133_11_gram300_run0Rows.map Grid.ofRows
private theorem box12133_11_gram300_run0_eq : (box12133_11_gram294_right.bind (run row12133Orientation.signs 5 0x54a1a941519891a451a4)) = box12133_11_gram300_run0 := by decide +kernel

private theorem box12133_11_gram300_run : box12133_11_gram294_right.bind (run row12133Orientation.signs 5 0x54a1a941519891a451a4) = box12133_11_gram300_run0 :=
  box12133_11_gram300_run0_eq

private def box12133_11_gram300_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram300_run0 0 0 1 8 (139804183639378) false).map Grid.toRows)
private def box12133_11_gram300_left : Option (Grid 12) := box12133_11_gram300_leftRows.map Grid.ofRows
private theorem box12133_11_gram300_left_eq : splitChild? row12133Orientation.signs box12133_11_gram300_run0 0 0 1 8 (139804183639378) false = box12133_11_gram300_left := by decide +kernel

private def box12133_11_gram300_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram300_run0 0 0 1 8 (139804183639378) true).map Grid.toRows)
private def box12133_11_gram300_right : Option (Grid 12) := box12133_11_gram300_rightRows.map Grid.ofRows
private theorem box12133_11_gram300_right_eq : splitChild? row12133Orientation.signs box12133_11_gram300_run0 0 0 1 8 (139804183639378) true = box12133_11_gram300_right := by decide +kernel

private def box12133_11_gram301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram300_left.bind (run row12133Orientation.signs 13 0xa15454835183531053a9539850989384a3919381438190818031))).map Grid.toRows)
private def box12133_11_gram301_run0 : Option (Grid 12) := box12133_11_gram301_run0Rows.map Grid.ofRows
private theorem box12133_11_gram301_run0_eq : (box12133_11_gram300_left.bind (run row12133Orientation.signs 13 0xa15454835183531053a9539850989384a3919381438190818031)) = box12133_11_gram301_run0 := by decide +kernel

private theorem box12133_11_gram301_run : box12133_11_gram300_left.bind (run row12133Orientation.signs 13 0xa15454835183531053a9539850989384a3919381438190818031) = box12133_11_gram301_run0 :=
  box12133_11_gram301_run0_eq

def box12133_11_gram301 : Tree 12 := .close 13 0xa15454835183531053a9539850989384a3919381438190818031
private theorem box12133_11_gram301_checked : box12133_11_gram301.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram300_left = true :=
  Tree.checkToFrom_close_eq box12133_11_gram301_run (by decide +kernel)

private def box12133_11_gram302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram300_right.bind (run row12133Orientation.signs 3 0xa95151a95198))).map Grid.toRows)
private def box12133_11_gram302_run0 : Option (Grid 12) := box12133_11_gram302_run0Rows.map Grid.ofRows
private theorem box12133_11_gram302_run0_eq : (box12133_11_gram300_right.bind (run row12133Orientation.signs 3 0xa95151a95198)) = box12133_11_gram302_run0 := by decide +kernel

private theorem box12133_11_gram302_run : box12133_11_gram300_right.bind (run row12133Orientation.signs 3 0xa95151a95198) = box12133_11_gram302_run0 :=
  box12133_11_gram302_run0_eq

def box12133_11_gram302 : Tree 12 := .close 3 0xa95151a95198
private theorem box12133_11_gram302_checked : box12133_11_gram302.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram300_right = true :=
  Tree.checkToFrom_close_eq box12133_11_gram302_run (by decide +kernel)

def box12133_11_gram300 : Tree 12 := .split 5 0x54a1a941519891a451a4 1 8 (139804183639378) box12133_11_gram301 box12133_11_gram302
private theorem box12133_11_gram300_checked : box12133_11_gram300.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram294_right = true :=
  Tree.checkToFrom_split_eq box12133_11_gram300_run box12133_11_gram300_left_eq box12133_11_gram300_right_eq box12133_11_gram301_checked box12133_11_gram302_checked

def box12133_11_gram294 : Tree 12 := .split 3 0x903193819184 1 10 (139699185165478) box12133_11_gram295 box12133_11_gram300
private theorem box12133_11_gram294_checked : box12133_11_gram294.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram293_left = true :=
  Tree.checkToFrom_split_eq box12133_11_gram294_run box12133_11_gram294_left_eq box12133_11_gram294_right_eq box12133_11_gram295_checked box12133_11_gram300_checked

private def box12133_11_gram303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram293_right.bind (run row12133Orientation.signs 4 0xb580b084b4984081))).map Grid.toRows)
private def box12133_11_gram303_run0 : Option (Grid 12) := box12133_11_gram303_run0Rows.map Grid.ofRows
private theorem box12133_11_gram303_run0_eq : (box12133_11_gram293_right.bind (run row12133Orientation.signs 4 0xb580b084b4984081)) = box12133_11_gram303_run0 := by decide +kernel

private theorem box12133_11_gram303_run : box12133_11_gram293_right.bind (run row12133Orientation.signs 4 0xb580b084b4984081) = box12133_11_gram303_run0 :=
  box12133_11_gram303_run0_eq

private def box12133_11_gram303_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram303_run0 0 0 1 10 (139699185165478) false).map Grid.toRows)
private def box12133_11_gram303_left : Option (Grid 12) := box12133_11_gram303_leftRows.map Grid.ofRows
private theorem box12133_11_gram303_left_eq : splitChild? row12133Orientation.signs box12133_11_gram303_run0 0 0 1 10 (139699185165478) false = box12133_11_gram303_left := by decide +kernel

private def box12133_11_gram303_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram303_run0 0 0 1 10 (139699185165478) true).map Grid.toRows)
private def box12133_11_gram303_right : Option (Grid 12) := box12133_11_gram303_rightRows.map Grid.ofRows
private theorem box12133_11_gram303_right_eq : splitChild? row12133Orientation.signs box12133_11_gram303_run0 0 0 1 10 (139699185165478) true = box12133_11_gram303_right := by decide +kernel

private def box12133_11_gram304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram303_left.bind (run row12133Orientation.signs 1 0xba84))).map Grid.toRows)
private def box12133_11_gram304_run0 : Option (Grid 12) := box12133_11_gram304_run0Rows.map Grid.ofRows
private theorem box12133_11_gram304_run0_eq : (box12133_11_gram303_left.bind (run row12133Orientation.signs 1 0xba84)) = box12133_11_gram304_run0 := by decide +kernel

private theorem box12133_11_gram304_run : box12133_11_gram303_left.bind (run row12133Orientation.signs 1 0xba84) = box12133_11_gram304_run0 :=
  box12133_11_gram304_run0_eq

private def box12133_11_gram304_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram304_run0 0 0 1 8 (141247229609602) false).map Grid.toRows)
private def box12133_11_gram304_left : Option (Grid 12) := box12133_11_gram304_leftRows.map Grid.ofRows
private theorem box12133_11_gram304_left_eq : splitChild? row12133Orientation.signs box12133_11_gram304_run0 0 0 1 8 (141247229609602) false = box12133_11_gram304_left := by decide +kernel

private def box12133_11_gram304_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram304_run0 0 0 1 8 (141247229609602) true).map Grid.toRows)
private def box12133_11_gram304_right : Option (Grid 12) := box12133_11_gram304_rightRows.map Grid.ofRows
private theorem box12133_11_gram304_right_eq : splitChild? row12133Orientation.signs box12133_11_gram304_run0 0 0 1 8 (141247229609602) true = box12133_11_gram304_right := by decide +kernel

private def box12133_11_gram305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram304_left.bind (run row12133Orientation.signs 23 0xa072a2b172b1b2a1a251ba41b73151b8ba85b1a451a4a8b154b8ba85b1a4b580b198ba859184b0844081a8418031))).map Grid.toRows)
private def box12133_11_gram305_run0 : Option (Grid 12) := box12133_11_gram305_run0Rows.map Grid.ofRows
private theorem box12133_11_gram305_run0_eq : (box12133_11_gram304_left.bind (run row12133Orientation.signs 23 0xa072a2b172b1b2a1a251ba41b73151b8ba85b1a451a4a8b154b8ba85b1a4b580b198ba859184b0844081a8418031)) = box12133_11_gram305_run0 := by decide +kernel

private theorem box12133_11_gram305_run : box12133_11_gram304_left.bind (run row12133Orientation.signs 23 0xa072a2b172b1b2a1a251ba41b73151b8ba85b1a451a4a8b154b8ba85b1a4b580b198ba859184b0844081a8418031) = box12133_11_gram305_run0 :=
  box12133_11_gram305_run0_eq

def box12133_11_gram305 : Tree 12 := .close 23 0xa072a2b172b1b2a1a251ba41b73151b8ba85b1a451a4a8b154b8ba85b1a4b580b198ba859184b0844081a8418031
private theorem box12133_11_gram305_checked : box12133_11_gram305.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram304_left = true :=
  Tree.checkToFrom_close_eq box12133_11_gram305_run (by decide +kernel)

private def box12133_11_gram306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram304_right.bind (run row12133Orientation.signs 17 0xb89484b1b4a1ba41ba85b1a4a8b1b581ba85b1a4b580b198ba859184b084a8418031))).map Grid.toRows)
private def box12133_11_gram306_run0 : Option (Grid 12) := box12133_11_gram306_run0Rows.map Grid.ofRows
private theorem box12133_11_gram306_run0_eq : (box12133_11_gram304_right.bind (run row12133Orientation.signs 17 0xb89484b1b4a1ba41ba85b1a4a8b1b581ba85b1a4b580b198ba859184b084a8418031)) = box12133_11_gram306_run0 := by decide +kernel

private theorem box12133_11_gram306_run : box12133_11_gram304_right.bind (run row12133Orientation.signs 17 0xb89484b1b4a1ba41ba85b1a4a8b1b581ba85b1a4b580b198ba859184b084a8418031) = box12133_11_gram306_run0 :=
  box12133_11_gram306_run0_eq

def box12133_11_gram306 : Tree 12 := .close 17 0xb89484b1b4a1ba41ba85b1a4a8b1b581ba85b1a4b580b198ba859184b084a8418031
private theorem box12133_11_gram306_checked : box12133_11_gram306.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram304_right = true :=
  Tree.checkToFrom_close_eq box12133_11_gram306_run (by decide +kernel)

def box12133_11_gram304 : Tree 12 := .split 1 0xba84 1 8 (141247229609602) box12133_11_gram305 box12133_11_gram306
private theorem box12133_11_gram304_checked : box12133_11_gram304.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram303_left = true :=
  Tree.checkToFrom_split_eq box12133_11_gram304_run box12133_11_gram304_left_eq box12133_11_gram304_right_eq box12133_11_gram305_checked box12133_11_gram306_checked

private def box12133_11_gram307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram303_right.bind (run row12133Orientation.signs 17 0x1085519454a1918551a454b8b581b1a4ba85b581b1a45198ba8591a451a4ba84a841))).map Grid.toRows)
private def box12133_11_gram307_run0 : Option (Grid 12) := box12133_11_gram307_run0Rows.map Grid.ofRows
private theorem box12133_11_gram307_run0_eq : (box12133_11_gram303_right.bind (run row12133Orientation.signs 17 0x1085519454a1918551a454b8b581b1a4ba85b581b1a45198ba8591a451a4ba84a841)) = box12133_11_gram307_run0 := by decide +kernel

private theorem box12133_11_gram307_run : box12133_11_gram303_right.bind (run row12133Orientation.signs 17 0x1085519454a1918551a454b8b581b1a4ba85b581b1a45198ba8591a451a4ba84a841) = box12133_11_gram307_run0 :=
  box12133_11_gram307_run0_eq

def box12133_11_gram307 : Tree 12 := .close 17 0x1085519454a1918551a454b8b581b1a4ba85b581b1a45198ba8591a451a4ba84a841
private theorem box12133_11_gram307_checked : box12133_11_gram307.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram303_right = true :=
  Tree.checkToFrom_close_eq box12133_11_gram307_run (by decide +kernel)

def box12133_11_gram303 : Tree 12 := .split 4 0xb580b084b4984081 1 10 (139699185165478) box12133_11_gram304 box12133_11_gram307
private theorem box12133_11_gram303_checked : box12133_11_gram303.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram293_right = true :=
  Tree.checkToFrom_split_eq box12133_11_gram303_run box12133_11_gram303_left_eq box12133_11_gram303_right_eq box12133_11_gram304_checked box12133_11_gram307_checked

def box12133_11_gram293 : Tree 12 := .split 1 0x8031 4 8 (63506969555342) box12133_11_gram294 box12133_11_gram303
private theorem box12133_11_gram293_checked : box12133_11_gram293.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram292_left = true :=
  Tree.checkToFrom_split_eq box12133_11_gram293_run box12133_11_gram293_left_eq box12133_11_gram293_right_eq box12133_11_gram294_checked box12133_11_gram303_checked

private def box12133_11_gram308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram292_right.bind (run row12133Orientation.signs 3 0xa94191848431))).map Grid.toRows)
private def box12133_11_gram308_run0 : Option (Grid 12) := box12133_11_gram308_run0Rows.map Grid.ofRows
private theorem box12133_11_gram308_run0_eq : (box12133_11_gram292_right.bind (run row12133Orientation.signs 3 0xa94191848431)) = box12133_11_gram308_run0 := by decide +kernel

private theorem box12133_11_gram308_run : box12133_11_gram292_right.bind (run row12133Orientation.signs 3 0xa94191848431) = box12133_11_gram308_run0 :=
  box12133_11_gram308_run0_eq

private def box12133_11_gram308_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram308_run0 0 0 4 8 (67061368043269) false).map Grid.toRows)
private def box12133_11_gram308_left : Option (Grid 12) := box12133_11_gram308_leftRows.map Grid.ofRows
private theorem box12133_11_gram308_left_eq : splitChild? row12133Orientation.signs box12133_11_gram308_run0 0 0 4 8 (67061368043269) false = box12133_11_gram308_left := by decide +kernel

private def box12133_11_gram308_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram308_run0 0 0 4 8 (67061368043269) true).map Grid.toRows)
private def box12133_11_gram308_right : Option (Grid 12) := box12133_11_gram308_rightRows.map Grid.ofRows
private theorem box12133_11_gram308_right_eq : splitChild? row12133Orientation.signs box12133_11_gram308_run0 0 0 4 8 (67061368043269) true = box12133_11_gram308_right := by decide +kernel

private def box12133_11_gram309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram308_left.bind (run row12133Orientation.signs 10 0x51a9918551a4549151a95198a194a941a1949184))).map Grid.toRows)
private def box12133_11_gram309_run0 : Option (Grid 12) := box12133_11_gram309_run0Rows.map Grid.ofRows
private theorem box12133_11_gram309_run0_eq : (box12133_11_gram308_left.bind (run row12133Orientation.signs 10 0x51a9918551a4549151a95198a194a941a1949184)) = box12133_11_gram309_run0 := by decide +kernel

private theorem box12133_11_gram309_run : box12133_11_gram308_left.bind (run row12133Orientation.signs 10 0x51a9918551a4549151a95198a194a941a1949184) = box12133_11_gram309_run0 :=
  box12133_11_gram309_run0_eq

def box12133_11_gram309 : Tree 12 := .close 10 0x51a9918551a4549151a95198a194a941a1949184
private theorem box12133_11_gram309_checked : box12133_11_gram309.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram308_left = true :=
  Tree.checkToFrom_close_eq box12133_11_gram309_run (by decide +kernel)

private def box12133_11_gram310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram308_right.bind (run row12133Orientation.signs 7 0xb580ba94b184b0844031b4984381))).map Grid.toRows)
private def box12133_11_gram310_run0 : Option (Grid 12) := box12133_11_gram310_run0Rows.map Grid.ofRows
private theorem box12133_11_gram310_run0_eq : (box12133_11_gram308_right.bind (run row12133Orientation.signs 7 0xb580ba94b184b0844031b4984381)) = box12133_11_gram310_run0 := by decide +kernel

private theorem box12133_11_gram310_run : box12133_11_gram308_right.bind (run row12133Orientation.signs 7 0xb580ba94b184b0844031b4984381) = box12133_11_gram310_run0 :=
  box12133_11_gram310_run0_eq

private def box12133_11_gram310_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram310_run0 0 0 1 10 (139699185165478) false).map Grid.toRows)
private def box12133_11_gram310_left : Option (Grid 12) := box12133_11_gram310_leftRows.map Grid.ofRows
private theorem box12133_11_gram310_left_eq : splitChild? row12133Orientation.signs box12133_11_gram310_run0 0 0 1 10 (139699185165478) false = box12133_11_gram310_left := by decide +kernel

private def box12133_11_gram310_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram310_run0 0 0 1 10 (139699185165478) true).map Grid.toRows)
private def box12133_11_gram310_right : Option (Grid 12) := box12133_11_gram310_rightRows.map Grid.ofRows
private theorem box12133_11_gram310_right_eq : splitChild? row12133Orientation.signs box12133_11_gram310_run0 0 0 1 10 (139699185165478) true = box12133_11_gram310_right := by decide +kernel

private theorem box12133_11_gram311_run : box12133_11_gram310_left.bind (run row12133Orientation.signs 0 0x0) = box12133_11_gram310_left :=
  run_from_zero row12133Orientation.signs 0 box12133_11_gram310_left

private def box12133_11_gram311_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram310_left 0 0 1 8 (185896485884338) false).map Grid.toRows)
private def box12133_11_gram311_left : Option (Grid 12) := box12133_11_gram311_leftRows.map Grid.ofRows
private theorem box12133_11_gram311_left_eq : splitChild? row12133Orientation.signs box12133_11_gram310_left 0 0 1 8 (185896485884338) false = box12133_11_gram311_left := by decide +kernel

private def box12133_11_gram311_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram310_left 0 0 1 8 (185896485884338) true).map Grid.toRows)
private def box12133_11_gram311_right : Option (Grid 12) := box12133_11_gram311_rightRows.map Grid.ofRows
private theorem box12133_11_gram311_right_eq : splitChild? row12133Orientation.signs box12133_11_gram310_left 0 0 1 8 (185896485884338) true = box12133_11_gram311_right := by decide +kernel

private def box12133_11_gram312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram311_left.bind (run row12133Orientation.signs 9 0xba85a8b4a8b1b581ba41b1a4b198ba85a841))).map Grid.toRows)
private def box12133_11_gram312_run0 : Option (Grid 12) := box12133_11_gram312_run0Rows.map Grid.ofRows
private theorem box12133_11_gram312_run0_eq : (box12133_11_gram311_left.bind (run row12133Orientation.signs 9 0xba85a8b4a8b1b581ba41b1a4b198ba85a841)) = box12133_11_gram312_run0 := by decide +kernel

private theorem box12133_11_gram312_run : box12133_11_gram311_left.bind (run row12133Orientation.signs 9 0xba85a8b4a8b1b581ba41b1a4b198ba85a841) = box12133_11_gram312_run0 :=
  box12133_11_gram312_run0_eq

def box12133_11_gram312 : Tree 12 := .close 9 0xba85a8b4a8b1b581ba41b1a4b198ba85a841
private theorem box12133_11_gram312_checked : box12133_11_gram312.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram311_left = true :=
  Tree.checkToFrom_close_eq box12133_11_gram312_run (by decide +kernel)

private def box12133_11_gram313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram311_right.bind (run row12133Orientation.signs 12 0xb1a5a1b4b1a451a4519454b154a1ba71ba41b19851989184))).map Grid.toRows)
private def box12133_11_gram313_run0 : Option (Grid 12) := box12133_11_gram313_run0Rows.map Grid.ofRows
private theorem box12133_11_gram313_run0_eq : (box12133_11_gram311_right.bind (run row12133Orientation.signs 12 0xb1a5a1b4b1a451a4519454b154a1ba71ba41b19851989184)) = box12133_11_gram313_run0 := by decide +kernel

private theorem box12133_11_gram313_run : box12133_11_gram311_right.bind (run row12133Orientation.signs 12 0xb1a5a1b4b1a451a4519454b154a1ba71ba41b19851989184) = box12133_11_gram313_run0 :=
  box12133_11_gram313_run0_eq

def box12133_11_gram313 : Tree 12 := .close 12 0xb1a5a1b4b1a451a4519454b154a1ba71ba41b19851989184
private theorem box12133_11_gram313_checked : box12133_11_gram313.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram311_right = true :=
  Tree.checkToFrom_close_eq box12133_11_gram313_run (by decide +kernel)

def box12133_11_gram311 : Tree 12 := .split 0 0x0 1 8 (185896485884338) box12133_11_gram312 box12133_11_gram313
private theorem box12133_11_gram311_checked : box12133_11_gram311.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram310_left = true :=
  Tree.checkToFrom_split_eq box12133_11_gram311_run box12133_11_gram311_left_eq box12133_11_gram311_right_eq box12133_11_gram312_checked box12133_11_gram313_checked

private def box12133_11_gram314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram310_right.bind (run row12133Orientation.signs 4 0xb19881b4b1a4ba71))).map Grid.toRows)
private def box12133_11_gram314_run0 : Option (Grid 12) := box12133_11_gram314_run0Rows.map Grid.ofRows
private theorem box12133_11_gram314_run0_eq : (box12133_11_gram310_right.bind (run row12133Orientation.signs 4 0xb19881b4b1a4ba71)) = box12133_11_gram314_run0 := by decide +kernel

private theorem box12133_11_gram314_run : box12133_11_gram310_right.bind (run row12133Orientation.signs 4 0xb19881b4b1a4ba71) = box12133_11_gram314_run0 :=
  box12133_11_gram314_run0_eq

def box12133_11_gram314 : Tree 12 := .close 4 0xb19881b4b1a4ba71
private theorem box12133_11_gram314_checked : box12133_11_gram314.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram310_right = true :=
  Tree.checkToFrom_close_eq box12133_11_gram314_run (by decide +kernel)

def box12133_11_gram310 : Tree 12 := .split 7 0xb580ba94b184b0844031b4984381 1 10 (139699185165478) box12133_11_gram311 box12133_11_gram314
private theorem box12133_11_gram310_checked : box12133_11_gram310.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram308_right = true :=
  Tree.checkToFrom_split_eq box12133_11_gram310_run box12133_11_gram310_left_eq box12133_11_gram310_right_eq box12133_11_gram311_checked box12133_11_gram314_checked

def box12133_11_gram308 : Tree 12 := .split 3 0xa94191848431 4 8 (67061368043269) box12133_11_gram309 box12133_11_gram310
private theorem box12133_11_gram308_checked : box12133_11_gram308.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram292_right = true :=
  Tree.checkToFrom_split_eq box12133_11_gram308_run box12133_11_gram308_left_eq box12133_11_gram308_right_eq box12133_11_gram309_checked box12133_11_gram310_checked

def box12133_11_gram292 : Tree 12 := .split 0 0x0 1 8 (163571857746970) box12133_11_gram293 box12133_11_gram308
private theorem box12133_11_gram292_checked : box12133_11_gram292.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram291_left = true :=
  Tree.checkToFrom_split_eq box12133_11_gram292_run box12133_11_gram292_left_eq box12133_11_gram292_right_eq box12133_11_gram293_checked box12133_11_gram308_checked

private def box12133_11_gram315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram291_right.bind (run row12133Orientation.signs 2 0x91a4a941))).map Grid.toRows)
private def box12133_11_gram315_run0 : Option (Grid 12) := box12133_11_gram315_run0Rows.map Grid.ofRows
private theorem box12133_11_gram315_run0_eq : (box12133_11_gram291_right.bind (run row12133Orientation.signs 2 0x91a4a941)) = box12133_11_gram315_run0 := by decide +kernel

private theorem box12133_11_gram315_run : box12133_11_gram291_right.bind (run row12133Orientation.signs 2 0x91a4a941) = box12133_11_gram315_run0 :=
  box12133_11_gram315_run0_eq

private def box12133_11_gram315_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram315_run0 0 0 4 8 (63506969555342) false).map Grid.toRows)
private def box12133_11_gram315_left : Option (Grid 12) := box12133_11_gram315_leftRows.map Grid.ofRows
private theorem box12133_11_gram315_left_eq : splitChild? row12133Orientation.signs box12133_11_gram315_run0 0 0 4 8 (63506969555342) false = box12133_11_gram315_left := by decide +kernel

private def box12133_11_gram315_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram315_run0 0 0 4 8 (63506969555342) true).map Grid.toRows)
private def box12133_11_gram315_right : Option (Grid 12) := box12133_11_gram315_rightRows.map Grid.ofRows
private theorem box12133_11_gram315_right_eq : splitChild? row12133Orientation.signs box12133_11_gram315_run0 0 0 4 8 (63506969555342) true = box12133_11_gram315_right := by decide +kernel

private def box12133_11_gram316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram315_left.bind (run row12133Orientation.signs 10 0xba93a391ba819381ba71a941b198a19481949184))).map Grid.toRows)
private def box12133_11_gram316_run0 : Option (Grid 12) := box12133_11_gram316_run0Rows.map Grid.ofRows
private theorem box12133_11_gram316_run0_eq : (box12133_11_gram315_left.bind (run row12133Orientation.signs 10 0xba93a391ba819381ba71a941b198a19481949184)) = box12133_11_gram316_run0 := by decide +kernel

private theorem box12133_11_gram316_run : box12133_11_gram315_left.bind (run row12133Orientation.signs 10 0xba93a391ba819381ba71a941b198a19481949184) = box12133_11_gram316_run0 :=
  box12133_11_gram316_run0_eq

def box12133_11_gram316 : Tree 12 := .close 10 0xba93a391ba819381ba71a941b198a19481949184
private theorem box12133_11_gram316_checked : box12133_11_gram316.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram315_left = true :=
  Tree.checkToFrom_close_eq box12133_11_gram316_run (by decide +kernel)

private def box12133_11_gram317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram315_right.bind (run row12133Orientation.signs 12 0x51a454b8b5815198b1a451a4ba94ba71a941b498b1849184))).map Grid.toRows)
private def box12133_11_gram317_run0 : Option (Grid 12) := box12133_11_gram317_run0Rows.map Grid.ofRows
private theorem box12133_11_gram317_run0_eq : (box12133_11_gram315_right.bind (run row12133Orientation.signs 12 0x51a454b8b5815198b1a451a4ba94ba71a941b498b1849184)) = box12133_11_gram317_run0 := by decide +kernel

private theorem box12133_11_gram317_run : box12133_11_gram315_right.bind (run row12133Orientation.signs 12 0x51a454b8b5815198b1a451a4ba94ba71a941b498b1849184) = box12133_11_gram317_run0 :=
  box12133_11_gram317_run0_eq

def box12133_11_gram317 : Tree 12 := .close 12 0x51a454b8b5815198b1a451a4ba94ba71a941b498b1849184
private theorem box12133_11_gram317_checked : box12133_11_gram317.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram315_right = true :=
  Tree.checkToFrom_close_eq box12133_11_gram317_run (by decide +kernel)

def box12133_11_gram315 : Tree 12 := .split 2 0x91a4a941 4 8 (63506969555342) box12133_11_gram316 box12133_11_gram317
private theorem box12133_11_gram315_checked : box12133_11_gram315.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram291_right = true :=
  Tree.checkToFrom_split_eq box12133_11_gram315_run box12133_11_gram315_left_eq box12133_11_gram315_right_eq box12133_11_gram316_checked box12133_11_gram317_checked

def box12133_11_gram291 : Tree 12 := .split 2 0xb4989184 1 10 (162539828117554) box12133_11_gram292 box12133_11_gram315
private theorem box12133_11_gram291_checked : box12133_11_gram291.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram290_left = true :=
  Tree.checkToFrom_split_eq box12133_11_gram291_run box12133_11_gram291_left_eq box12133_11_gram291_right_eq box12133_11_gram292_checked box12133_11_gram315_checked

private def box12133_11_gram318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram290_right.bind (run row12133Orientation.signs 10 0x84b9b49884b9b49884b9b49884b9b49884b9b498))).map Grid.toRows)
private def box12133_11_gram318_run0 : Option (Grid 12) := box12133_11_gram318_run0Rows.map Grid.ofRows
private theorem box12133_11_gram318_run0_eq : (box12133_11_gram290_right.bind (run row12133Orientation.signs 10 0x84b9b49884b9b49884b9b49884b9b49884b9b498)) = box12133_11_gram318_run0 := by decide +kernel

private theorem box12133_11_gram318_run : box12133_11_gram290_right.bind (run row12133Orientation.signs 10 0x84b9b49884b9b49884b9b49884b9b49884b9b498) = box12133_11_gram318_run0 :=
  box12133_11_gram318_run0_eq

def box12133_11_gram318 : Tree 12 := .close 10 0x84b9b49884b9b49884b9b49884b9b49884b9b498
private theorem box12133_11_gram318_checked : box12133_11_gram318.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram290_right = true :=
  Tree.checkToFrom_close_eq box12133_11_gram318_run (by decide +kernel)

def box12133_11_gram290 : Tree 12 := .split 0 0x0 4 8 (101517968705586) box12133_11_gram291 box12133_11_gram318
theorem box12133_11_gram290_checked : box12133_11_gram290.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram246_right = true :=
  Tree.checkToFrom_split_eq box12133_11_gram290_run box12133_11_gram290_left_eq box12133_11_gram290_right_eq box12133_11_gram291_checked box12133_11_gram318_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
