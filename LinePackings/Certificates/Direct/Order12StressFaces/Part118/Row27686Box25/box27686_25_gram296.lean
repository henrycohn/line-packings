module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box25.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box25.Bounds

/-! # Gram checks for row 27686 on coherence interval 25

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_25_gram296_run : box27686_25_gram295_left.bind (run row27686Orientation.signs 0 0x0) = box27686_25_gram295_left :=
  run_from_zero row27686Orientation.signs 0 box27686_25_gram295_left

private def box27686_25_gram296_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram295_left 0 0 1 10 (72498875745468) false).map Grid.toRows)
private def box27686_25_gram296_left : Option (Grid 12) := box27686_25_gram296_leftRows.map Grid.ofRows
private theorem box27686_25_gram296_left_eq : splitChild? row27686Orientation.signs box27686_25_gram295_left 0 0 1 10 (72498875745468) false = box27686_25_gram296_left := by decide +kernel

private def box27686_25_gram296_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram295_left 0 0 1 10 (72498875745468) true).map Grid.toRows)
private def box27686_25_gram296_right : Option (Grid 12) := box27686_25_gram296_rightRows.map Grid.ofRows
private theorem box27686_25_gram296_right_eq : splitChild? row27686Orientation.signs box27686_25_gram295_left 0 0 1 10 (72498875745468) true = box27686_25_gram296_right := by decide +kernel

private theorem box27686_25_gram297_run : box27686_25_gram296_left.bind (run row27686Orientation.signs 0 0x0) = box27686_25_gram296_left :=
  run_from_zero row27686Orientation.signs 0 box27686_25_gram296_left

private def box27686_25_gram297_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram296_left 0 0 3 7 (-51155392891709) false).map Grid.toRows)
private def box27686_25_gram297_left : Option (Grid 12) := box27686_25_gram297_leftRows.map Grid.ofRows
private theorem box27686_25_gram297_left_eq : splitChild? row27686Orientation.signs box27686_25_gram296_left 0 0 3 7 (-51155392891709) false = box27686_25_gram297_left := by decide +kernel

private def box27686_25_gram297_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram296_left 0 0 3 7 (-51155392891709) true).map Grid.toRows)
private def box27686_25_gram297_right : Option (Grid 12) := box27686_25_gram297_rightRows.map Grid.ofRows
private theorem box27686_25_gram297_right_eq : splitChild? row27686Orientation.signs box27686_25_gram296_left 0 0 3 7 (-51155392891709) true = box27686_25_gram297_right := by decide +kernel

private def box27686_25_gram298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram297_left.bind (run row27686Orientation.signs 3 0x439191749731))).map Grid.toRows)
private def box27686_25_gram298_run0 : Option (Grid 12) := box27686_25_gram298_run0Rows.map Grid.ofRows
private theorem box27686_25_gram298_run0_eq : (box27686_25_gram297_left.bind (run row27686Orientation.signs 3 0x439191749731)) = box27686_25_gram298_run0 := by decide +kernel

private theorem box27686_25_gram298_run : box27686_25_gram297_left.bind (run row27686Orientation.signs 3 0x439191749731) = box27686_25_gram298_run0 :=
  box27686_25_gram298_run0_eq

private def box27686_25_gram298_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram298_run0 0 0 1 7 (-95180821442664) false).map Grid.toRows)
private def box27686_25_gram298_left : Option (Grid 12) := box27686_25_gram298_leftRows.map Grid.ofRows
private theorem box27686_25_gram298_left_eq : splitChild? row27686Orientation.signs box27686_25_gram298_run0 0 0 1 7 (-95180821442664) false = box27686_25_gram298_left := by decide +kernel

private def box27686_25_gram298_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram298_run0 0 0 1 7 (-95180821442664) true).map Grid.toRows)
private def box27686_25_gram298_right : Option (Grid 12) := box27686_25_gram298_rightRows.map Grid.ofRows
private theorem box27686_25_gram298_right_eq : splitChild? row27686Orientation.signs box27686_25_gram298_run0 0 0 1 7 (-95180821442664) true = box27686_25_gram298_right := by decide +kernel

private def box27686_25_gram299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram298_left.bind (run row27686Orientation.signs 6 0x7143437143a7a471a3717341))).map Grid.toRows)
private def box27686_25_gram299_run0 : Option (Grid 12) := box27686_25_gram299_run0Rows.map Grid.ofRows
private theorem box27686_25_gram299_run0_eq : (box27686_25_gram298_left.bind (run row27686Orientation.signs 6 0x7143437143a7a471a3717341)) = box27686_25_gram299_run0 := by decide +kernel

private theorem box27686_25_gram299_run : box27686_25_gram298_left.bind (run row27686Orientation.signs 6 0x7143437143a7a471a3717341) = box27686_25_gram299_run0 :=
  box27686_25_gram299_run0_eq

def box27686_25_gram299 : Tree 12 := .close 6 0x7143437143a7a471a3717341
private theorem box27686_25_gram299_checked : box27686_25_gram299.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram298_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram299_run (by decide +kernel)

private def box27686_25_gram300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram298_right.bind (run row27686Orientation.signs 4 0x7341439191749731))).map Grid.toRows)
private def box27686_25_gram300_run0 : Option (Grid 12) := box27686_25_gram300_run0Rows.map Grid.ofRows
private theorem box27686_25_gram300_run0_eq : (box27686_25_gram298_right.bind (run row27686Orientation.signs 4 0x7341439191749731)) = box27686_25_gram300_run0 := by decide +kernel

private theorem box27686_25_gram300_run : box27686_25_gram298_right.bind (run row27686Orientation.signs 4 0x7341439191749731) = box27686_25_gram300_run0 :=
  box27686_25_gram300_run0_eq

def box27686_25_gram300 : Tree 12 := .close 4 0x7341439191749731
private theorem box27686_25_gram300_checked : box27686_25_gram300.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram298_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram300_run (by decide +kernel)

def box27686_25_gram298 : Tree 12 := .split 3 0x439191749731 1 7 (-95180821442664) box27686_25_gram299 box27686_25_gram300
private theorem box27686_25_gram298_checked : box27686_25_gram298.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram297_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram298_run box27686_25_gram298_left_eq box27686_25_gram298_right_eq box27686_25_gram299_checked box27686_25_gram300_checked

private theorem box27686_25_gram301_run : box27686_25_gram297_right.bind (run row27686Orientation.signs 0 0x0) = box27686_25_gram297_right :=
  run_from_zero row27686Orientation.signs 0 box27686_25_gram297_right

private def box27686_25_gram301_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram297_right 0 0 1 7 (-95180821442664) false).map Grid.toRows)
private def box27686_25_gram301_left : Option (Grid 12) := box27686_25_gram301_leftRows.map Grid.ofRows
private theorem box27686_25_gram301_left_eq : splitChild? row27686Orientation.signs box27686_25_gram297_right 0 0 1 7 (-95180821442664) false = box27686_25_gram301_left := by decide +kernel

private def box27686_25_gram301_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram297_right 0 0 1 7 (-95180821442664) true).map Grid.toRows)
private def box27686_25_gram301_right : Option (Grid 12) := box27686_25_gram301_rightRows.map Grid.ofRows
private theorem box27686_25_gram301_right_eq : splitChild? row27686Orientation.signs box27686_25_gram297_right 0 0 1 7 (-95180821442664) true = box27686_25_gram301_right := by decide +kernel

private def box27686_25_gram302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram301_left.bind (run row27686Orientation.signs 3 0x87a3a3717031))).map Grid.toRows)
private def box27686_25_gram302_run0 : Option (Grid 12) := box27686_25_gram302_run0Rows.map Grid.ofRows
private theorem box27686_25_gram302_run0_eq : (box27686_25_gram301_left.bind (run row27686Orientation.signs 3 0x87a3a3717031)) = box27686_25_gram302_run0 := by decide +kernel

private theorem box27686_25_gram302_run : box27686_25_gram301_left.bind (run row27686Orientation.signs 3 0x87a3a3717031) = box27686_25_gram302_run0 :=
  box27686_25_gram302_run0_eq

private def box27686_25_gram302_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram302_run0 0 0 1 10 (49816930048273) false).map Grid.toRows)
private def box27686_25_gram302_left : Option (Grid 12) := box27686_25_gram302_leftRows.map Grid.ofRows
private theorem box27686_25_gram302_left_eq : splitChild? row27686Orientation.signs box27686_25_gram302_run0 0 0 1 10 (49816930048273) false = box27686_25_gram302_left := by decide +kernel

private def box27686_25_gram302_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram302_run0 0 0 1 10 (49816930048273) true).map Grid.toRows)
private def box27686_25_gram302_right : Option (Grid 12) := box27686_25_gram302_rightRows.map Grid.ofRows
private theorem box27686_25_gram302_right_eq : splitChild? row27686Orientation.signs box27686_25_gram302_run0 0 0 1 10 (49816930048273) true = box27686_25_gram302_right := by decide +kernel

private def box27686_25_gram303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram302_left.bind (run row27686Orientation.signs 20 0x9074978390838073984387a1809197419810817380739143437173414381847184a7817387a1a471))).map Grid.toRows)
private def box27686_25_gram303_run0 : Option (Grid 12) := box27686_25_gram303_run0Rows.map Grid.ofRows
private theorem box27686_25_gram303_run0_eq : (box27686_25_gram302_left.bind (run row27686Orientation.signs 20 0x9074978390838073984387a1809197419810817380739143437173414381847184a7817387a1a471)) = box27686_25_gram303_run0 := by decide +kernel

private theorem box27686_25_gram303_run : box27686_25_gram302_left.bind (run row27686Orientation.signs 20 0x9074978390838073984387a1809197419810817380739143437173414381847184a7817387a1a471) = box27686_25_gram303_run0 :=
  box27686_25_gram303_run0_eq

def box27686_25_gram303 : Tree 12 := .close 20 0x9074978390838073984387a1809197419810817380739143437173414381847184a7817387a1a471
private theorem box27686_25_gram303_checked : box27686_25_gram303.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram302_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram303_run (by decide +kernel)

private def box27686_25_gram304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram302_right.bind (run row27686Orientation.signs 13 0x8174849398108073914387a14371437587a375a154a1a471a371))).map Grid.toRows)
private def box27686_25_gram304_run0 : Option (Grid 12) := box27686_25_gram304_run0Rows.map Grid.ofRows
private theorem box27686_25_gram304_run0_eq : (box27686_25_gram302_right.bind (run row27686Orientation.signs 13 0x8174849398108073914387a14371437587a375a154a1a471a371)) = box27686_25_gram304_run0 := by decide +kernel

private theorem box27686_25_gram304_run : box27686_25_gram302_right.bind (run row27686Orientation.signs 13 0x8174849398108073914387a14371437587a375a154a1a471a371) = box27686_25_gram304_run0 :=
  box27686_25_gram304_run0_eq

def box27686_25_gram304 : Tree 12 := .close 13 0x8174849398108073914387a14371437587a375a154a1a471a371
private theorem box27686_25_gram304_checked : box27686_25_gram304.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram302_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram304_run (by decide +kernel)

def box27686_25_gram302 : Tree 12 := .split 3 0x87a3a3717031 1 10 (49816930048273) box27686_25_gram303 box27686_25_gram304
private theorem box27686_25_gram302_checked : box27686_25_gram302.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram301_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram302_run box27686_25_gram302_left_eq box27686_25_gram302_right_eq box27686_25_gram303_checked box27686_25_gram304_checked

private def box27686_25_gram305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram301_right.bind (run row27686Orientation.signs 8 0x817384a787a1917487a3a471a3719731))).map Grid.toRows)
private def box27686_25_gram305_run0 : Option (Grid 12) := box27686_25_gram305_run0Rows.map Grid.ofRows
private theorem box27686_25_gram305_run0_eq : (box27686_25_gram301_right.bind (run row27686Orientation.signs 8 0x817384a787a1917487a3a471a3719731)) = box27686_25_gram305_run0 := by decide +kernel

private theorem box27686_25_gram305_run : box27686_25_gram301_right.bind (run row27686Orientation.signs 8 0x817384a787a1917487a3a471a3719731) = box27686_25_gram305_run0 :=
  box27686_25_gram305_run0_eq

private def box27686_25_gram305_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram305_run0 0 0 1 10 (49816930048273) false).map Grid.toRows)
private def box27686_25_gram305_left : Option (Grid 12) := box27686_25_gram305_leftRows.map Grid.ofRows
private theorem box27686_25_gram305_left_eq : splitChild? row27686Orientation.signs box27686_25_gram305_run0 0 0 1 10 (49816930048273) false = box27686_25_gram305_left := by decide +kernel

private def box27686_25_gram305_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram305_run0 0 0 1 10 (49816930048273) true).map Grid.toRows)
private def box27686_25_gram305_right : Option (Grid 12) := box27686_25_gram305_rightRows.map Grid.ofRows
private theorem box27686_25_gram305_right_eq : splitChild? row27686Orientation.signs box27686_25_gram305_run0 0 0 1 10 (49816930048273) true = box27686_25_gram305_right := by decide +kernel

private def box27686_25_gram306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram305_left.bind (run row27686Orientation.signs 17 0x8174849387a1437198408094849343a1438184719831a38781738073703287a1a471))).map Grid.toRows)
private def box27686_25_gram306_run0 : Option (Grid 12) := box27686_25_gram306_run0Rows.map Grid.ofRows
private theorem box27686_25_gram306_run0_eq : (box27686_25_gram305_left.bind (run row27686Orientation.signs 17 0x8174849387a1437198408094849343a1438184719831a38781738073703287a1a471)) = box27686_25_gram306_run0 := by decide +kernel

private theorem box27686_25_gram306_run : box27686_25_gram305_left.bind (run row27686Orientation.signs 17 0x8174849387a1437198408094849343a1438184719831a38781738073703287a1a471) = box27686_25_gram306_run0 :=
  box27686_25_gram306_run0_eq

def box27686_25_gram306 : Tree 12 := .close 17 0x8174849387a1437198408094849343a1438184719831a38781738073703287a1a471
private theorem box27686_25_gram306_checked : box27686_25_gram306.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram305_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram306_run (by decide +kernel)

private def box27686_25_gram307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram305_right.bind (run row27686Orientation.signs 29 0xa8718741718481748493984387a18471984084938173807398539543703287a185a18571847153714371954173414375817387a175a154a1a471))).map Grid.toRows)
private def box27686_25_gram307_run0 : Option (Grid 12) := box27686_25_gram307_run0Rows.map Grid.ofRows
private theorem box27686_25_gram307_run0_eq : (box27686_25_gram305_right.bind (run row27686Orientation.signs 29 0xa8718741718481748493984387a18471984084938173807398539543703287a185a18571847153714371954173414375817387a175a154a1a471)) = box27686_25_gram307_run0 := by decide +kernel

private theorem box27686_25_gram307_run : box27686_25_gram305_right.bind (run row27686Orientation.signs 29 0xa8718741718481748493984387a18471984084938173807398539543703287a185a18571847153714371954173414375817387a175a154a1a471) = box27686_25_gram307_run0 :=
  box27686_25_gram307_run0_eq

def box27686_25_gram307 : Tree 12 := .close 29 0xa8718741718481748493984387a18471984084938173807398539543703287a185a18571847153714371954173414375817387a175a154a1a471
private theorem box27686_25_gram307_checked : box27686_25_gram307.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram305_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram307_run (by decide +kernel)

def box27686_25_gram305 : Tree 12 := .split 8 0x817384a787a1917487a3a471a3719731 1 10 (49816930048273) box27686_25_gram306 box27686_25_gram307
private theorem box27686_25_gram305_checked : box27686_25_gram305.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram301_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram305_run box27686_25_gram305_left_eq box27686_25_gram305_right_eq box27686_25_gram306_checked box27686_25_gram307_checked

def box27686_25_gram301 : Tree 12 := .split 0 0x0 1 7 (-95180821442664) box27686_25_gram302 box27686_25_gram305
private theorem box27686_25_gram301_checked : box27686_25_gram301.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram297_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram301_run box27686_25_gram301_left_eq box27686_25_gram301_right_eq box27686_25_gram302_checked box27686_25_gram305_checked

def box27686_25_gram297 : Tree 12 := .split 0 0x0 3 7 (-51155392891709) box27686_25_gram298 box27686_25_gram301
private theorem box27686_25_gram297_checked : box27686_25_gram297.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram296_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram297_run box27686_25_gram297_left_eq box27686_25_gram297_right_eq box27686_25_gram298_checked box27686_25_gram301_checked

private theorem box27686_25_gram308_run : box27686_25_gram296_right.bind (run row27686Orientation.signs 0 0x0) = box27686_25_gram296_right :=
  run_from_zero row27686Orientation.signs 0 box27686_25_gram296_right

private def box27686_25_gram308_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram296_right 0 0 3 7 (-51155392891709) false).map Grid.toRows)
private def box27686_25_gram308_left : Option (Grid 12) := box27686_25_gram308_leftRows.map Grid.ofRows
private theorem box27686_25_gram308_left_eq : splitChild? row27686Orientation.signs box27686_25_gram296_right 0 0 3 7 (-51155392891709) false = box27686_25_gram308_left := by decide +kernel

private def box27686_25_gram308_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram296_right 0 0 3 7 (-51155392891709) true).map Grid.toRows)
private def box27686_25_gram308_right : Option (Grid 12) := box27686_25_gram308_rightRows.map Grid.ofRows
private theorem box27686_25_gram308_right_eq : splitChild? row27686Orientation.signs box27686_25_gram296_right 0 0 3 7 (-51155392891709) true = box27686_25_gram308_right := by decide +kernel

private theorem box27686_25_gram309_run : box27686_25_gram308_left.bind (run row27686Orientation.signs 0 0x0) = box27686_25_gram308_left :=
  run_from_zero row27686Orientation.signs 0 box27686_25_gram308_left

private def box27686_25_gram309_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram308_left 0 0 1 10 (95180821442663) false).map Grid.toRows)
private def box27686_25_gram309_left : Option (Grid 12) := box27686_25_gram309_leftRows.map Grid.ofRows
private theorem box27686_25_gram309_left_eq : splitChild? row27686Orientation.signs box27686_25_gram308_left 0 0 1 10 (95180821442663) false = box27686_25_gram309_left := by decide +kernel

private def box27686_25_gram309_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram308_left 0 0 1 10 (95180821442663) true).map Grid.toRows)
private def box27686_25_gram309_right : Option (Grid 12) := box27686_25_gram309_rightRows.map Grid.ofRows
private theorem box27686_25_gram309_right_eq : splitChild? row27686Orientation.signs box27686_25_gram308_left 0 0 1 10 (95180821442663) true = box27686_25_gram309_right := by decide +kernel

private def box27686_25_gram310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram309_left.bind (run row27686Orientation.signs 4 0x437575a154a1a471))).map Grid.toRows)
private def box27686_25_gram310_run0 : Option (Grid 12) := box27686_25_gram310_run0Rows.map Grid.ofRows
private theorem box27686_25_gram310_run0_eq : (box27686_25_gram309_left.bind (run row27686Orientation.signs 4 0x437575a154a1a471)) = box27686_25_gram310_run0 := by decide +kernel

private theorem box27686_25_gram310_run : box27686_25_gram309_left.bind (run row27686Orientation.signs 4 0x437575a154a1a471) = box27686_25_gram310_run0 :=
  box27686_25_gram310_run0_eq

private def box27686_25_gram310_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram310_run0 0 0 1 7 (-95180821442664) false).map Grid.toRows)
private def box27686_25_gram310_left : Option (Grid 12) := box27686_25_gram310_leftRows.map Grid.ofRows
private theorem box27686_25_gram310_left_eq : splitChild? row27686Orientation.signs box27686_25_gram310_run0 0 0 1 7 (-95180821442664) false = box27686_25_gram310_left := by decide +kernel

private def box27686_25_gram310_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram310_run0 0 0 1 7 (-95180821442664) true).map Grid.toRows)
private def box27686_25_gram310_right : Option (Grid 12) := box27686_25_gram310_rightRows.map Grid.ofRows
private theorem box27686_25_gram310_right_eq : splitChild? row27686Orientation.signs box27686_25_gram310_run0 0 0 1 7 (-95180821442664) true = box27686_25_gram310_right := by decide +kernel

private def box27686_25_gram311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram310_left.bind (run row27686Orientation.signs 1 0x7341))).map Grid.toRows)
private def box27686_25_gram311_run0 : Option (Grid 12) := box27686_25_gram311_run0Rows.map Grid.ofRows
private theorem box27686_25_gram311_run0_eq : (box27686_25_gram310_left.bind (run row27686Orientation.signs 1 0x7341)) = box27686_25_gram311_run0 := by decide +kernel

private theorem box27686_25_gram311_run : box27686_25_gram310_left.bind (run row27686Orientation.signs 1 0x7341) = box27686_25_gram311_run0 :=
  box27686_25_gram311_run0_eq

def box27686_25_gram311 : Tree 12 := .close 1 0x7341
private theorem box27686_25_gram311_checked : box27686_25_gram311.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram310_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram311_run (by decide +kernel)

private def box27686_25_gram312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram310_right.bind (run row27686Orientation.signs 1 0x7341))).map Grid.toRows)
private def box27686_25_gram312_run0 : Option (Grid 12) := box27686_25_gram312_run0Rows.map Grid.ofRows
private theorem box27686_25_gram312_run0_eq : (box27686_25_gram310_right.bind (run row27686Orientation.signs 1 0x7341)) = box27686_25_gram312_run0 := by decide +kernel

private theorem box27686_25_gram312_run : box27686_25_gram310_right.bind (run row27686Orientation.signs 1 0x7341) = box27686_25_gram312_run0 :=
  box27686_25_gram312_run0_eq

def box27686_25_gram312 : Tree 12 := .close 1 0x7341
private theorem box27686_25_gram312_checked : box27686_25_gram312.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram310_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram312_run (by decide +kernel)

def box27686_25_gram310 : Tree 12 := .split 4 0x437575a154a1a471 1 7 (-95180821442664) box27686_25_gram311 box27686_25_gram312
private theorem box27686_25_gram310_checked : box27686_25_gram310.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram309_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram310_run box27686_25_gram310_left_eq box27686_25_gram310_right_eq box27686_25_gram311_checked box27686_25_gram312_checked

private def box27686_25_gram313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram309_right.bind (run row27686Orientation.signs 8 0x3174714343717341437575a154a1a471))).map Grid.toRows)
private def box27686_25_gram313_run0 : Option (Grid 12) := box27686_25_gram313_run0Rows.map Grid.ofRows
private theorem box27686_25_gram313_run0_eq : (box27686_25_gram309_right.bind (run row27686Orientation.signs 8 0x3174714343717341437575a154a1a471)) = box27686_25_gram313_run0 := by decide +kernel

private theorem box27686_25_gram313_run : box27686_25_gram309_right.bind (run row27686Orientation.signs 8 0x3174714343717341437575a154a1a471) = box27686_25_gram313_run0 :=
  box27686_25_gram313_run0_eq

def box27686_25_gram313 : Tree 12 := .close 8 0x3174714343717341437575a154a1a471
private theorem box27686_25_gram313_checked : box27686_25_gram313.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram309_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram313_run (by decide +kernel)

def box27686_25_gram309 : Tree 12 := .split 0 0x0 1 10 (95180821442663) box27686_25_gram310 box27686_25_gram313
private theorem box27686_25_gram309_checked : box27686_25_gram309.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram308_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram309_run box27686_25_gram309_left_eq box27686_25_gram309_right_eq box27686_25_gram310_checked box27686_25_gram313_checked

private theorem box27686_25_gram314_run : box27686_25_gram308_right.bind (run row27686Orientation.signs 0 0x0) = box27686_25_gram308_right :=
  run_from_zero row27686Orientation.signs 0 box27686_25_gram308_right

private def box27686_25_gram314_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram308_right 0 0 1 10 (95180821442663) false).map Grid.toRows)
private def box27686_25_gram314_left : Option (Grid 12) := box27686_25_gram314_leftRows.map Grid.ofRows
private theorem box27686_25_gram314_left_eq : splitChild? row27686Orientation.signs box27686_25_gram308_right 0 0 1 10 (95180821442663) false = box27686_25_gram314_left := by decide +kernel

private def box27686_25_gram314_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram308_right 0 0 1 10 (95180821442663) true).map Grid.toRows)
private def box27686_25_gram314_right : Option (Grid 12) := box27686_25_gram314_rightRows.map Grid.ofRows
private theorem box27686_25_gram314_right_eq : splitChild? row27686Orientation.signs box27686_25_gram308_right 0 0 1 10 (95180821442663) true = box27686_25_gram314_right := by decide +kernel

private def box27686_25_gram315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram314_left.bind (run row27686Orientation.signs 6 0x437587a375a154a1a471a371))).map Grid.toRows)
private def box27686_25_gram315_run0 : Option (Grid 12) := box27686_25_gram315_run0Rows.map Grid.ofRows
private theorem box27686_25_gram315_run0_eq : (box27686_25_gram314_left.bind (run row27686Orientation.signs 6 0x437587a375a154a1a471a371)) = box27686_25_gram315_run0 := by decide +kernel

private theorem box27686_25_gram315_run : box27686_25_gram314_left.bind (run row27686Orientation.signs 6 0x437587a375a154a1a471a371) = box27686_25_gram315_run0 :=
  box27686_25_gram315_run0_eq

private def box27686_25_gram315_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram315_run0 0 0 1 7 (-95180821442664) false).map Grid.toRows)
private def box27686_25_gram315_left : Option (Grid 12) := box27686_25_gram315_leftRows.map Grid.ofRows
private theorem box27686_25_gram315_left_eq : splitChild? row27686Orientation.signs box27686_25_gram315_run0 0 0 1 7 (-95180821442664) false = box27686_25_gram315_left := by decide +kernel

private def box27686_25_gram315_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram315_run0 0 0 1 7 (-95180821442664) true).map Grid.toRows)
private def box27686_25_gram315_right : Option (Grid 12) := box27686_25_gram315_rightRows.map Grid.ofRows
private theorem box27686_25_gram315_right_eq : splitChild? row27686Orientation.signs box27686_25_gram315_run0 0 0 1 7 (-95180821442664) true = box27686_25_gram315_right := by decide +kernel

private def box27686_25_gram316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram315_left.bind (run row27686Orientation.signs 22 0xa841a1848174849387a184a1a48198718471974191408493817387a173419831403187a39143a471a3714371))).map Grid.toRows)
private def box27686_25_gram316_run0 : Option (Grid 12) := box27686_25_gram316_run0Rows.map Grid.ofRows
private theorem box27686_25_gram316_run0_eq : (box27686_25_gram315_left.bind (run row27686Orientation.signs 22 0xa841a1848174849387a184a1a48198718471974191408493817387a173419831403187a39143a471a3714371)) = box27686_25_gram316_run0 := by decide +kernel

private theorem box27686_25_gram316_run : box27686_25_gram315_left.bind (run row27686Orientation.signs 22 0xa841a1848174849387a184a1a48198718471974191408493817387a173419831403187a39143a471a3714371) = box27686_25_gram316_run0 :=
  box27686_25_gram316_run0_eq

def box27686_25_gram316 : Tree 12 := .close 22 0xa841a1848174849387a184a1a48198718471974191408493817387a173419831403187a39143a471a3714371
private theorem box27686_25_gram316_checked : box27686_25_gram316.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram315_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram316_run (by decide +kernel)

private def box27686_25_gram317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram315_right.bind (run row27686Orientation.signs 32 0x8173217387a184718741213032108173217387a184718741213032108173217387a184718741213032108173217387a1817387a184718741213032108173217387a1847187412130321084938173217387a18471984021303210849381732173807387a1987184719741403132702130847381739143703287a14371734132704375817387a1547153717031))).map Grid.toRows)
private def box27686_25_gram317_run0 : Option (Grid 12) := box27686_25_gram317_run0Rows.map Grid.ofRows
private theorem box27686_25_gram317_run0_eq : (box27686_25_gram315_right.bind (run row27686Orientation.signs 32 0x8173217387a184718741213032108173217387a184718741213032108173217387a184718741213032108173217387a1817387a184718741213032108173217387a1847187412130321084938173217387a18471984021303210849381732173807387a1987184719741403132702130847381739143703287a14371734132704375817387a1547153717031)) = box27686_25_gram317_run0 := by decide +kernel

private def box27686_25_gram317_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram317_run0.bind (run row27686Orientation.signs 32 0x8173217387a184718741213032108173217387a184718741213032108173217387a184718741213032108173217387a1817387a184718741213032108173217387a184718741213032108493))).map Grid.toRows)
private def box27686_25_gram317_run32 : Option (Grid 12) := box27686_25_gram317_run32Rows.map Grid.ofRows
private theorem box27686_25_gram317_run32_eq : (box27686_25_gram317_run0.bind (run row27686Orientation.signs 32 0x8173217387a184718741213032108173217387a184718741213032108173217387a184718741213032108173217387a1817387a184718741213032108173217387a184718741213032108493)) = box27686_25_gram317_run32 := by decide +kernel

private def box27686_25_gram317_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram317_run32.bind (run row27686Orientation.signs 6 0x8173217387a1847187412130))).map Grid.toRows)
private def box27686_25_gram317_run64 : Option (Grid 12) := box27686_25_gram317_run64Rows.map Grid.ofRows
private theorem box27686_25_gram317_run64_eq : (box27686_25_gram317_run32.bind (run row27686Orientation.signs 6 0x8173217387a1847187412130)) = box27686_25_gram317_run64 := by decide +kernel

private theorem box27686_25_gram317_run : box27686_25_gram315_right.bind (run row27686Orientation.signs 70 0x8173217387a184718741213032108173217387a184718741213032108173217387a184718741213032108173217387a1817387a184718741213032108173217387a1847187412130321084938173217387a18471984021303210849381732173807387a1987184719741403132702130847381739143703287a14371734132704375817387a1547153717031) = box27686_25_gram317_run64 :=
  run_from_eq row27686Orientation.signs 32 38 0x8173217387a184718741213032108173217387a184718741213032108173217387a184718741213032108173217387a1817387a184718741213032108173217387a1847187412130321084938173217387a18471984021303210849381732173807387a1987184719741403132702130847381739143703287a14371734132704375817387a1547153717031 box27686_25_gram317_run0_eq (run_from_eq row27686Orientation.signs 32 6 0x8173217387a184718741213032108173217387a184718741213032108173217387a184718741213032108173217387a1817387a184718741213032108173217387a184718741213032108493 box27686_25_gram317_run32_eq (box27686_25_gram317_run64_eq))

private def box27686_25_gram317_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram317_run64 0 0 1 7 (-83839848594067) false).map Grid.toRows)
private def box27686_25_gram317_left : Option (Grid 12) := box27686_25_gram317_leftRows.map Grid.ofRows
private theorem box27686_25_gram317_left_eq : splitChild? row27686Orientation.signs box27686_25_gram317_run64 0 0 1 7 (-83839848594067) false = box27686_25_gram317_left := by decide +kernel

private def box27686_25_gram317_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram317_run64 0 0 1 7 (-83839848594067) true).map Grid.toRows)
private def box27686_25_gram317_right : Option (Grid 12) := box27686_25_gram317_rightRows.map Grid.ofRows
private theorem box27686_25_gram317_right_eq : splitChild? row27686Orientation.signs box27686_25_gram317_run64 0 0 1 7 (-83839848594067) true = box27686_25_gram317_right := by decide +kernel

private def box27686_25_gram318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram317_left.bind (run row27686Orientation.signs 6 0xa184817487a1a481a4718471))).map Grid.toRows)
private def box27686_25_gram318_run0 : Option (Grid 12) := box27686_25_gram318_run0Rows.map Grid.ofRows
private theorem box27686_25_gram318_run0_eq : (box27686_25_gram317_left.bind (run row27686Orientation.signs 6 0xa184817487a1a481a4718471)) = box27686_25_gram318_run0 := by decide +kernel

private theorem box27686_25_gram318_run : box27686_25_gram317_left.bind (run row27686Orientation.signs 6 0xa184817487a1a481a4718471) = box27686_25_gram318_run0 :=
  box27686_25_gram318_run0_eq

def box27686_25_gram318 : Tree 12 := .close 6 0xa184817487a1a481a4718471
private theorem box27686_25_gram318_checked : box27686_25_gram318.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram317_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram318_run (by decide +kernel)

private def box27686_25_gram319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram317_right.bind (run row27686Orientation.signs 32 0x7052753275a1734150212130321071a8a18752b67094b284718481749783b57382735273217387a1b781b481428184718741504121303210b398b19842a7a487b387b794b1849174b19397839873a27382738173217387a1a48184715471537197418741914021303210b3989174849397839083817321738073984387a175a18471a371437187417341703121303210))).map Grid.toRows)
private def box27686_25_gram319_run0 : Option (Grid 12) := box27686_25_gram319_run0Rows.map Grid.ofRows
private theorem box27686_25_gram319_run0_eq : (box27686_25_gram317_right.bind (run row27686Orientation.signs 32 0x7052753275a1734150212130321071a8a18752b67094b284718481749783b57382735273217387a1b781b481428184718741504121303210b398b19842a7a487b387b794b1849174b19397839873a27382738173217387a1a48184715471537197418741914021303210b3989174849397839083817321738073984387a175a18471a371437187417341703121303210)) = box27686_25_gram319_run0 := by decide +kernel

private def box27686_25_gram319_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram319_run0.bind (run row27686Orientation.signs 32 0x7052753275a1734150212130321071a8a18752b67094b284718481749783b57382735273217387a1b781b481428184718741504121303210b398b19842a7a487b387b794b1849174b19397839873a273))).map Grid.toRows)
private def box27686_25_gram319_run32 : Option (Grid 12) := box27686_25_gram319_run32Rows.map Grid.ofRows
private theorem box27686_25_gram319_run32_eq : (box27686_25_gram319_run0.bind (run row27686Orientation.signs 32 0x7052753275a1734150212130321071a8a18752b67094b284718481749783b57382735273217387a1b781b481428184718741504121303210b398b19842a7a487b387b794b1849174b19397839873a273)) = box27686_25_gram319_run32 := by decide +kernel

private def box27686_25_gram319_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram319_run32.bind (run row27686Orientation.signs 8 0x7052753275a1734150212130321071a8))).map Grid.toRows)
private def box27686_25_gram319_run64 : Option (Grid 12) := box27686_25_gram319_run64Rows.map Grid.ofRows
private theorem box27686_25_gram319_run64_eq : (box27686_25_gram319_run32.bind (run row27686Orientation.signs 8 0x7052753275a1734150212130321071a8)) = box27686_25_gram319_run64 := by decide +kernel

private theorem box27686_25_gram319_run : box27686_25_gram317_right.bind (run row27686Orientation.signs 72 0x7052753275a1734150212130321071a8a18752b67094b284718481749783b57382735273217387a1b781b481428184718741504121303210b398b19842a7a487b387b794b1849174b19397839873a27382738173217387a1a48184715471537197418741914021303210b3989174849397839083817321738073984387a175a18471a371437187417341703121303210) = box27686_25_gram319_run64 :=
  run_from_eq row27686Orientation.signs 32 40 0x7052753275a1734150212130321071a8a18752b67094b284718481749783b57382735273217387a1b781b481428184718741504121303210b398b19842a7a487b387b794b1849174b19397839873a27382738173217387a1a48184715471537197418741914021303210b3989174849397839083817321738073984387a175a18471a371437187417341703121303210 box27686_25_gram319_run0_eq (run_from_eq row27686Orientation.signs 32 8 0x7052753275a1734150212130321071a8a18752b67094b284718481749783b57382735273217387a1b781b481428184718741504121303210b398b19842a7a487b387b794b1849174b19397839873a273 box27686_25_gram319_run32_eq (box27686_25_gram319_run64_eq))

def box27686_25_gram319 : Tree 12 := .close 72 0x7052753275a1734150212130321071a8a18752b67094b284718481749783b57382735273217387a1b781b481428184718741504121303210b398b19842a7a487b387b794b1849174b19397839873a27382738173217387a1a48184715471537197418741914021303210b3989174849397839083817321738073984387a175a18471a371437187417341703121303210
private theorem box27686_25_gram319_checked : box27686_25_gram319.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram317_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram319_run (by decide +kernel)

def box27686_25_gram317 : Tree 12 := .split 70 0x8173217387a184718741213032108173217387a184718741213032108173217387a184718741213032108173217387a1817387a184718741213032108173217387a1847187412130321084938173217387a18471984021303210849381732173807387a1987184719741403132702130847381739143703287a14371734132704375817387a1547153717031 1 7 (-83839848594067) box27686_25_gram318 box27686_25_gram319
private theorem box27686_25_gram317_checked : box27686_25_gram317.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram315_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram317_run box27686_25_gram317_left_eq box27686_25_gram317_right_eq box27686_25_gram318_checked box27686_25_gram319_checked

def box27686_25_gram315 : Tree 12 := .split 6 0x437587a375a154a1a471a371 1 7 (-95180821442664) box27686_25_gram316 box27686_25_gram317
private theorem box27686_25_gram315_checked : box27686_25_gram315.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram314_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram315_run box27686_25_gram315_left_eq box27686_25_gram315_right_eq box27686_25_gram316_checked box27686_25_gram317_checked

private def box27686_25_gram320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram314_right.bind (run row27686Orientation.signs 5 0x9541437575a154a1a471))).map Grid.toRows)
private def box27686_25_gram320_run0 : Option (Grid 12) := box27686_25_gram320_run0Rows.map Grid.ofRows
private theorem box27686_25_gram320_run0_eq : (box27686_25_gram314_right.bind (run row27686Orientation.signs 5 0x9541437575a154a1a471)) = box27686_25_gram320_run0 := by decide +kernel

private theorem box27686_25_gram320_run : box27686_25_gram314_right.bind (run row27686Orientation.signs 5 0x9541437575a154a1a471) = box27686_25_gram320_run0 :=
  box27686_25_gram320_run0_eq

private def box27686_25_gram320_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram320_run0 0 0 1 7 (-95180821442664) false).map Grid.toRows)
private def box27686_25_gram320_left : Option (Grid 12) := box27686_25_gram320_leftRows.map Grid.ofRows
private theorem box27686_25_gram320_left_eq : splitChild? row27686Orientation.signs box27686_25_gram320_run0 0 0 1 7 (-95180821442664) false = box27686_25_gram320_left := by decide +kernel

private def box27686_25_gram320_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram320_run0 0 0 1 7 (-95180821442664) true).map Grid.toRows)
private def box27686_25_gram320_right : Option (Grid 12) := box27686_25_gram320_rightRows.map Grid.ofRows
private theorem box27686_25_gram320_right_eq : splitChild? row27686Orientation.signs box27686_25_gram320_run0 0 0 1 7 (-95180821442664) true = box27686_25_gram320_right := by decide +kernel

private def box27686_25_gram321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram320_left.bind (run row27686Orientation.signs 15 0x87938493983191739740914087a39741a341703140319143a47143717341))).map Grid.toRows)
private def box27686_25_gram321_run0 : Option (Grid 12) := box27686_25_gram321_run0Rows.map Grid.ofRows
private theorem box27686_25_gram321_run0_eq : (box27686_25_gram320_left.bind (run row27686Orientation.signs 15 0x87938493983191739740914087a39741a341703140319143a47143717341)) = box27686_25_gram321_run0 := by decide +kernel

private theorem box27686_25_gram321_run : box27686_25_gram320_left.bind (run row27686Orientation.signs 15 0x87938493983191739740914087a39741a341703140319143a47143717341) = box27686_25_gram321_run0 :=
  box27686_25_gram321_run0_eq

private def box27686_25_gram321_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram321_run0 0 0 1 10 (106521794291261) false).map Grid.toRows)
private def box27686_25_gram321_left : Option (Grid 12) := box27686_25_gram321_leftRows.map Grid.ofRows
private theorem box27686_25_gram321_left_eq : splitChild? row27686Orientation.signs box27686_25_gram321_run0 0 0 1 10 (106521794291261) false = box27686_25_gram321_left := by decide +kernel

private def box27686_25_gram321_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram321_run0 0 0 1 10 (106521794291261) true).map Grid.toRows)
private def box27686_25_gram321_right : Option (Grid 12) := box27686_25_gram321_rightRows.map Grid.ofRows
private theorem box27686_25_gram321_right_eq : splitChild? row27686Orientation.signs box27686_25_gram321_run0 0 0 1 10 (106521794291261) true = box27686_25_gram321_right := by decide +kernel

private def box27686_25_gram322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram321_left.bind (run row27686Orientation.signs 14 0x81a77184817487a187418174849387a184a198718471817387a1a471))).map Grid.toRows)
private def box27686_25_gram322_run0 : Option (Grid 12) := box27686_25_gram322_run0Rows.map Grid.ofRows
private theorem box27686_25_gram322_run0_eq : (box27686_25_gram321_left.bind (run row27686Orientation.signs 14 0x81a77184817487a187418174849387a184a198718471817387a1a471)) = box27686_25_gram322_run0 := by decide +kernel

private theorem box27686_25_gram322_run : box27686_25_gram321_left.bind (run row27686Orientation.signs 14 0x81a77184817487a187418174849387a184a198718471817387a1a471) = box27686_25_gram322_run0 :=
  box27686_25_gram322_run0_eq

def box27686_25_gram322 : Tree 12 := .close 14 0x81a77184817487a187418174849387a184a198718471817387a1a471
private theorem box27686_25_gram322_checked : box27686_25_gram322.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram321_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram322_run (by decide +kernel)

private def box27686_25_gram323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram321_right.bind (run row27686Orientation.signs 7 0x8793a9839871a341a041a07387a1))).map Grid.toRows)
private def box27686_25_gram323_run0 : Option (Grid 12) := box27686_25_gram323_run0Rows.map Grid.ofRows
private theorem box27686_25_gram323_run0_eq : (box27686_25_gram321_right.bind (run row27686Orientation.signs 7 0x8793a9839871a341a041a07387a1)) = box27686_25_gram323_run0 := by decide +kernel

private theorem box27686_25_gram323_run : box27686_25_gram321_right.bind (run row27686Orientation.signs 7 0x8793a9839871a341a041a07387a1) = box27686_25_gram323_run0 :=
  box27686_25_gram323_run0_eq

private def box27686_25_gram323_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram323_run0 0 0 1 7 (-106521794291262) false).map Grid.toRows)
private def box27686_25_gram323_left : Option (Grid 12) := box27686_25_gram323_leftRows.map Grid.ofRows
private theorem box27686_25_gram323_left_eq : splitChild? row27686Orientation.signs box27686_25_gram323_run0 0 0 1 7 (-106521794291262) false = box27686_25_gram323_left := by decide +kernel

private def box27686_25_gram323_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram323_run0 0 0 1 7 (-106521794291262) true).map Grid.toRows)
private def box27686_25_gram323_right : Option (Grid 12) := box27686_25_gram323_rightRows.map Grid.ofRows
private theorem box27686_25_gram323_right_eq : splitChild? row27686Orientation.signs box27686_25_gram323_run0 0 0 1 7 (-106521794291262) true = box27686_25_gram323_right := by decide +kernel

private def box27686_25_gram324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram323_left.bind (run row27686Orientation.signs 12 0xa094a08480a38493a983987397a18091a471a37143717341))).map Grid.toRows)
private def box27686_25_gram324_run0 : Option (Grid 12) := box27686_25_gram324_run0Rows.map Grid.ofRows
private theorem box27686_25_gram324_run0_eq : (box27686_25_gram323_left.bind (run row27686Orientation.signs 12 0xa094a08480a38493a983987397a18091a471a37143717341)) = box27686_25_gram324_run0 := by decide +kernel

private theorem box27686_25_gram324_run : box27686_25_gram323_left.bind (run row27686Orientation.signs 12 0xa094a08480a38493a983987397a18091a471a37143717341) = box27686_25_gram324_run0 :=
  box27686_25_gram324_run0_eq

def box27686_25_gram324 : Tree 12 := .close 12 0xa094a08480a38493a983987397a18091a471a37143717341
private theorem box27686_25_gram324_checked : box27686_25_gram324.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram323_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram324_run (by decide +kernel)

private def box27686_25_gram325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram323_right.bind (run row27686Orientation.signs 22 0xa0848074a083807387a184a1a481a341703180a4a094817487a38493a983987397a18091a471a37143717341))).map Grid.toRows)
private def box27686_25_gram325_run0 : Option (Grid 12) := box27686_25_gram325_run0Rows.map Grid.ofRows
private theorem box27686_25_gram325_run0_eq : (box27686_25_gram323_right.bind (run row27686Orientation.signs 22 0xa0848074a083807387a184a1a481a341703180a4a094817487a38493a983987397a18091a471a37143717341)) = box27686_25_gram325_run0 := by decide +kernel

private theorem box27686_25_gram325_run : box27686_25_gram323_right.bind (run row27686Orientation.signs 22 0xa0848074a083807387a184a1a481a341703180a4a094817487a38493a983987397a18091a471a37143717341) = box27686_25_gram325_run0 :=
  box27686_25_gram325_run0_eq

def box27686_25_gram325 : Tree 12 := .close 22 0xa0848074a083807387a184a1a481a341703180a4a094817487a38493a983987397a18091a471a37143717341
private theorem box27686_25_gram325_checked : box27686_25_gram325.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram323_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram325_run (by decide +kernel)

def box27686_25_gram323 : Tree 12 := .split 7 0x8793a9839871a341a041a07387a1 1 7 (-106521794291262) box27686_25_gram324 box27686_25_gram325
private theorem box27686_25_gram323_checked : box27686_25_gram323.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram321_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram323_run box27686_25_gram323_left_eq box27686_25_gram323_right_eq box27686_25_gram324_checked box27686_25_gram325_checked

def box27686_25_gram321 : Tree 12 := .split 15 0x87938493983191739740914087a39741a341703140319143a47143717341 1 10 (106521794291261) box27686_25_gram322 box27686_25_gram323
private theorem box27686_25_gram321_checked : box27686_25_gram321.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram320_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram321_run box27686_25_gram321_left_eq box27686_25_gram321_right_eq box27686_25_gram322_checked box27686_25_gram323_checked

private def box27686_25_gram326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram320_right.bind (run row27686Orientation.signs 9 0x91404031327087a39143a371437173417031))).map Grid.toRows)
private def box27686_25_gram326_run0 : Option (Grid 12) := box27686_25_gram326_run0Rows.map Grid.ofRows
private theorem box27686_25_gram326_run0_eq : (box27686_25_gram320_right.bind (run row27686Orientation.signs 9 0x91404031327087a39143a371437173417031)) = box27686_25_gram326_run0 := by decide +kernel

private theorem box27686_25_gram326_run : box27686_25_gram320_right.bind (run row27686Orientation.signs 9 0x91404031327087a39143a371437173417031) = box27686_25_gram326_run0 :=
  box27686_25_gram326_run0_eq

private def box27686_25_gram326_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram326_run0 0 0 1 10 (106521794291261) false).map Grid.toRows)
private def box27686_25_gram326_left : Option (Grid 12) := box27686_25_gram326_leftRows.map Grid.ofRows
private theorem box27686_25_gram326_left_eq : splitChild? row27686Orientation.signs box27686_25_gram326_run0 0 0 1 10 (106521794291261) false = box27686_25_gram326_left := by decide +kernel

private def box27686_25_gram326_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram326_run0 0 0 1 10 (106521794291261) true).map Grid.toRows)
private def box27686_25_gram326_right : Option (Grid 12) := box27686_25_gram326_rightRows.map Grid.ofRows
private theorem box27686_25_gram326_right_eq : splitChild? row27686Orientation.signs box27686_25_gram326_run0 0 0 1 10 (106521794291261) true = box27686_25_gram326_right := by decide +kernel

private def box27686_25_gram327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram326_left.bind (run row27686Orientation.signs 27 0x849321732130321021732130321021732130321021732130321021732130321021739853954385a185715371213087a175a154a1a471))).map Grid.toRows)
private def box27686_25_gram327_run0 : Option (Grid 12) := box27686_25_gram327_run0Rows.map Grid.ofRows
private theorem box27686_25_gram327_run0_eq : (box27686_25_gram326_left.bind (run row27686Orientation.signs 27 0x849321732130321021732130321021732130321021732130321021732130321021739853954385a185715371213087a175a154a1a471)) = box27686_25_gram327_run0 := by decide +kernel

private theorem box27686_25_gram327_run : box27686_25_gram326_left.bind (run row27686Orientation.signs 27 0x849321732130321021732130321021732130321021732130321021732130321021739853954385a185715371213087a175a154a1a471) = box27686_25_gram327_run0 :=
  box27686_25_gram327_run0_eq

private def box27686_25_gram327_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram327_run0 0 0 1 7 (-83839848594067) false).map Grid.toRows)
private def box27686_25_gram327_left : Option (Grid 12) := box27686_25_gram327_leftRows.map Grid.ofRows
private theorem box27686_25_gram327_left_eq : splitChild? row27686Orientation.signs box27686_25_gram327_run0 0 0 1 7 (-83839848594067) false = box27686_25_gram327_left := by decide +kernel

private def box27686_25_gram327_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram327_run0 0 0 1 7 (-83839848594067) true).map Grid.toRows)
private def box27686_25_gram327_right : Option (Grid 12) := box27686_25_gram327_rightRows.map Grid.ofRows
private theorem box27686_25_gram327_right_eq : splitChild? row27686Orientation.signs box27686_25_gram327_run0 0 0 1 7 (-83839848594067) true = box27686_25_gram327_right := by decide +kernel

private def box27686_25_gram328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram327_left.bind (run row27686Orientation.signs 29 0x40a880a4a094a983807387a184a1a481a341a041804170314031817487a384939873a0739853954387a154a1a4718471a3715371437197417341))).map Grid.toRows)
private def box27686_25_gram328_run0 : Option (Grid 12) := box27686_25_gram328_run0Rows.map Grid.ofRows
private theorem box27686_25_gram328_run0_eq : (box27686_25_gram327_left.bind (run row27686Orientation.signs 29 0x40a880a4a094a983807387a184a1a481a341a041804170314031817487a384939873a0739853954387a154a1a4718471a3715371437197417341)) = box27686_25_gram328_run0 := by decide +kernel

private theorem box27686_25_gram328_run : box27686_25_gram327_left.bind (run row27686Orientation.signs 29 0x40a880a4a094a983807387a184a1a481a341a041804170314031817487a384939873a0739853954387a154a1a4718471a3715371437197417341) = box27686_25_gram328_run0 :=
  box27686_25_gram328_run0_eq

def box27686_25_gram328 : Tree 12 := .close 29 0x40a880a4a094a983807387a184a1a481a341a041804170314031817487a384939873a0739853954387a154a1a4718471a3715371437197417341
private theorem box27686_25_gram328_checked : box27686_25_gram328.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram327_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram328_run (by decide +kernel)

private def box27686_25_gram329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram327_right.bind (run row27686Orientation.signs 32 0x7693968376837692635287a186219740321086b963b996b8b39898a396a392a39283908398735273817321738073a6536352703287a196a1974187418041a6218621632191402130321061a59083a27382735273817321738073a653635287a184a18741a9402130632032108493a983987352738173217360528471537197418741a04150417031403198402130321087a380a38493527381732173a07398539543914375a184a154a1a4718471a37153714371734121303210))).map Grid.toRows)
private def box27686_25_gram329_run0 : Option (Grid 12) := box27686_25_gram329_run0Rows.map Grid.ofRows
private theorem box27686_25_gram329_run0_eq : (box27686_25_gram327_right.bind (run row27686Orientation.signs 32 0x7693968376837692635287a186219740321086b963b996b8b39898a396a392a39283908398735273817321738073a6536352703287a196a1974187418041a6218621632191402130321061a59083a27382735273817321738073a653635287a184a18741a9402130632032108493a983987352738173217360528471537197418741a04150417031403198402130321087a380a38493527381732173a07398539543914375a184a154a1a4718471a37153714371734121303210)) = box27686_25_gram329_run0 := by decide +kernel

private def box27686_25_gram329_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram329_run0.bind (run row27686Orientation.signs 32 0x7693968376837692635287a186219740321086b963b996b8b39898a396a392a39283908398735273817321738073a6536352703287a196a1974187418041a6218621632191402130321061a59083a27382735273817321738073a653635287a184a18741a9402130632032108493a98398735273817321736052))).map Grid.toRows)
private def box27686_25_gram329_run32 : Option (Grid 12) := box27686_25_gram329_run32Rows.map Grid.ofRows
private theorem box27686_25_gram329_run32_eq : (box27686_25_gram329_run0.bind (run row27686Orientation.signs 32 0x7693968376837692635287a186219740321086b963b996b8b39898a396a392a39283908398735273817321738073a6536352703287a196a1974187418041a6218621632191402130321061a59083a27382735273817321738073a653635287a184a18741a9402130632032108493a98398735273817321736052)) = box27686_25_gram329_run32 := by decide +kernel

private def box27686_25_gram329_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram329_run32.bind (run row27686Orientation.signs 29 0x7693968376837692635287a186219740321086b963b996b8b39898a396a392a39283908398735273817321738073a6536352703287a196a19741))).map Grid.toRows)
private def box27686_25_gram329_run64 : Option (Grid 12) := box27686_25_gram329_run64Rows.map Grid.ofRows
private theorem box27686_25_gram329_run64_eq : (box27686_25_gram329_run32.bind (run row27686Orientation.signs 29 0x7693968376837692635287a186219740321086b963b996b8b39898a396a392a39283908398735273817321738073a6536352703287a196a19741)) = box27686_25_gram329_run64 := by decide +kernel

private theorem box27686_25_gram329_run : box27686_25_gram327_right.bind (run row27686Orientation.signs 93 0x7693968376837692635287a186219740321086b963b996b8b39898a396a392a39283908398735273817321738073a6536352703287a196a1974187418041a6218621632191402130321061a59083a27382735273817321738073a653635287a184a18741a9402130632032108493a983987352738173217360528471537197418741a04150417031403198402130321087a380a38493527381732173a07398539543914375a184a154a1a4718471a37153714371734121303210) = box27686_25_gram329_run64 :=
  run_from_eq row27686Orientation.signs 32 61 0x7693968376837692635287a186219740321086b963b996b8b39898a396a392a39283908398735273817321738073a6536352703287a196a1974187418041a6218621632191402130321061a59083a27382735273817321738073a653635287a184a18741a9402130632032108493a983987352738173217360528471537197418741a04150417031403198402130321087a380a38493527381732173a07398539543914375a184a154a1a4718471a37153714371734121303210 box27686_25_gram329_run0_eq (run_from_eq row27686Orientation.signs 32 29 0x7693968376837692635287a186219740321086b963b996b8b39898a396a392a39283908398735273817321738073a6536352703287a196a1974187418041a6218621632191402130321061a59083a27382735273817321738073a653635287a184a18741a9402130632032108493a98398735273817321736052 box27686_25_gram329_run32_eq (box27686_25_gram329_run64_eq))

def box27686_25_gram329 : Tree 12 := .close 93 0x7693968376837692635287a186219740321086b963b996b8b39898a396a392a39283908398735273817321738073a6536352703287a196a1974187418041a6218621632191402130321061a59083a27382735273817321738073a653635287a184a18741a9402130632032108493a983987352738173217360528471537197418741a04150417031403198402130321087a380a38493527381732173a07398539543914375a184a154a1a4718471a37153714371734121303210
private theorem box27686_25_gram329_checked : box27686_25_gram329.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram327_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram329_run (by decide +kernel)

def box27686_25_gram327 : Tree 12 := .split 27 0x849321732130321021732130321021732130321021732130321021732130321021739853954385a185715371213087a175a154a1a471 1 7 (-83839848594067) box27686_25_gram328 box27686_25_gram329
private theorem box27686_25_gram327_checked : box27686_25_gram327.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram326_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram327_run box27686_25_gram327_left_eq box27686_25_gram327_right_eq box27686_25_gram328_checked box27686_25_gram329_checked

private def box27686_25_gram330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram326_right.bind (run row27686Orientation.signs 23 0x21732130321021732130321021732130321021733210217321303210217332102173213032102173321021732130))).map Grid.toRows)
private def box27686_25_gram330_run0 : Option (Grid 12) := box27686_25_gram330_run0Rows.map Grid.ofRows
private theorem box27686_25_gram330_run0_eq : (box27686_25_gram326_right.bind (run row27686Orientation.signs 23 0x21732130321021732130321021732130321021733210217321303210217332102173213032102173321021732130)) = box27686_25_gram330_run0 := by decide +kernel

private theorem box27686_25_gram330_run : box27686_25_gram326_right.bind (run row27686Orientation.signs 23 0x21732130321021732130321021732130321021733210217321303210217332102173213032102173321021732130) = box27686_25_gram330_run0 :=
  box27686_25_gram330_run0_eq

private def box27686_25_gram330_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram330_run0 0 0 1 7 (-83839848594067) false).map Grid.toRows)
private def box27686_25_gram330_left : Option (Grid 12) := box27686_25_gram330_leftRows.map Grid.ofRows
private theorem box27686_25_gram330_left_eq : splitChild? row27686Orientation.signs box27686_25_gram330_run0 0 0 1 7 (-83839848594067) false = box27686_25_gram330_left := by decide +kernel

private def box27686_25_gram330_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram330_run0 0 0 1 7 (-83839848594067) true).map Grid.toRows)
private def box27686_25_gram330_right : Option (Grid 12) := box27686_25_gram330_rightRows.map Grid.ofRows
private theorem box27686_25_gram330_right_eq : splitChild? row27686Orientation.signs box27686_25_gram330_run0 0 0 1 7 (-83839848594067) true = box27686_25_gram330_right := by decide +kernel

private def box27686_25_gram331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram330_left.bind (run row27686Orientation.signs 32 0xb253b382b562b35282b1b281b571b7903210b198b1a5b265b065b0849783b4839873b5738273527381732173605287a1ba81b7818741804121303210b398b198b193b093987352739173817321738471874150415031974021303210b398b79487a38493978398738173217390439871847154715371a3417031403197402130321087a384932173904375a1a471a371437197417341703121303210))).map Grid.toRows)
private def box27686_25_gram331_run0 : Option (Grid 12) := box27686_25_gram331_run0Rows.map Grid.ofRows
private theorem box27686_25_gram331_run0_eq : (box27686_25_gram330_left.bind (run row27686Orientation.signs 32 0xb253b382b562b35282b1b281b571b7903210b198b1a5b265b065b0849783b4839873b5738273527381732173605287a1ba81b7818741804121303210b398b198b193b093987352739173817321738471874150415031974021303210b398b79487a38493978398738173217390439871847154715371a3417031403197402130321087a384932173904375a1a471a371437197417341703121303210)) = box27686_25_gram331_run0 := by decide +kernel

private def box27686_25_gram331_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram331_run0.bind (run row27686Orientation.signs 32 0xb253b382b562b35282b1b281b571b7903210b198b1a5b265b065b0849783b4839873b5738273527381732173605287a1ba81b7818741804121303210b398b198b193b093987352739173817321738471874150415031974021303210))).map Grid.toRows)
private def box27686_25_gram331_run32 : Option (Grid 12) := box27686_25_gram331_run32Rows.map Grid.ofRows
private theorem box27686_25_gram331_run32_eq : (box27686_25_gram331_run0.bind (run row27686Orientation.signs 32 0xb253b382b562b35282b1b281b571b7903210b198b1a5b265b065b0849783b4839873b5738273527381732173605287a1ba81b7818741804121303210b398b198b193b093987352739173817321738471874150415031974021303210)) = box27686_25_gram331_run32 := by decide +kernel

private def box27686_25_gram331_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram331_run32.bind (run row27686Orientation.signs 14 0xb253b382b562b35282b1b281b571b7903210b198b1a5b265b065b084))).map Grid.toRows)
private def box27686_25_gram331_run64 : Option (Grid 12) := box27686_25_gram331_run64Rows.map Grid.ofRows
private theorem box27686_25_gram331_run64_eq : (box27686_25_gram331_run32.bind (run row27686Orientation.signs 14 0xb253b382b562b35282b1b281b571b7903210b198b1a5b265b065b084)) = box27686_25_gram331_run64 := by decide +kernel

private theorem box27686_25_gram331_run : box27686_25_gram330_left.bind (run row27686Orientation.signs 78 0xb253b382b562b35282b1b281b571b7903210b198b1a5b265b065b0849783b4839873b5738273527381732173605287a1ba81b7818741804121303210b398b198b193b093987352739173817321738471874150415031974021303210b398b79487a38493978398738173217390439871847154715371a3417031403197402130321087a384932173904375a1a471a371437197417341703121303210) = box27686_25_gram331_run64 :=
  run_from_eq row27686Orientation.signs 32 46 0xb253b382b562b35282b1b281b571b7903210b198b1a5b265b065b0849783b4839873b5738273527381732173605287a1ba81b7818741804121303210b398b198b193b093987352739173817321738471874150415031974021303210b398b79487a38493978398738173217390439871847154715371a3417031403197402130321087a384932173904375a1a471a371437197417341703121303210 box27686_25_gram331_run0_eq (run_from_eq row27686Orientation.signs 32 14 0xb253b382b562b35282b1b281b571b7903210b198b1a5b265b065b0849783b4839873b5738273527381732173605287a1ba81b7818741804121303210b398b198b193b093987352739173817321738471874150415031974021303210 box27686_25_gram331_run32_eq (box27686_25_gram331_run64_eq))

def box27686_25_gram331 : Tree 12 := .close 78 0xb253b382b562b35282b1b281b571b7903210b198b1a5b265b065b0849783b4839873b5738273527381732173605287a1ba81b7818741804121303210b398b198b193b093987352739173817321738471874150415031974021303210b398b79487a38493978398738173217390439871847154715371a3417031403197402130321087a384932173904375a1a471a371437197417341703121303210
private theorem box27686_25_gram331_checked : box27686_25_gram331.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram330_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram331_run (by decide +kernel)

private def box27686_25_gram332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram330_right.bind (run row27686Orientation.signs 29 0x2173974197319140213063203210849352732173985395439043605254715371a0415041403132105273217375a154a18571a471537143717341))).map Grid.toRows)
private def box27686_25_gram332_run0 : Option (Grid 12) := box27686_25_gram332_run0Rows.map Grid.ofRows
private theorem box27686_25_gram332_run0_eq : (box27686_25_gram330_right.bind (run row27686Orientation.signs 29 0x2173974197319140213063203210849352732173985395439043605254715371a0415041403132105273217375a154a18571a471537143717341)) = box27686_25_gram332_run0 := by decide +kernel

private theorem box27686_25_gram332_run : box27686_25_gram330_right.bind (run row27686Orientation.signs 29 0x2173974197319140213063203210849352732173985395439043605254715371a0415041403132105273217375a154a18571a471537143717341) = box27686_25_gram332_run0 :=
  box27686_25_gram332_run0_eq

private def box27686_25_gram332_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram332_run0 0 0 3 7 (-34257650177678) false).map Grid.toRows)
private def box27686_25_gram332_left : Option (Grid 12) := box27686_25_gram332_leftRows.map Grid.ofRows
private theorem box27686_25_gram332_left_eq : splitChild? row27686Orientation.signs box27686_25_gram332_run0 0 0 3 7 (-34257650177678) false = box27686_25_gram332_left := by decide +kernel

private def box27686_25_gram332_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram332_run0 0 0 3 7 (-34257650177678) true).map Grid.toRows)
private def box27686_25_gram332_right : Option (Grid 12) := box27686_25_gram332_rightRows.map Grid.ofRows
private theorem box27686_25_gram332_right_eq : splitChild? row27686Orientation.signs box27686_25_gram332_run0 0 0 3 7 (-34257650177678) true = box27686_25_gram332_right := by decide +kernel

private def box27686_25_gram333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram332_left.bind (run row27686Orientation.signs 1 0x3174))).map Grid.toRows)
private def box27686_25_gram333_run0 : Option (Grid 12) := box27686_25_gram333_run0Rows.map Grid.ofRows
private theorem box27686_25_gram333_run0_eq : (box27686_25_gram332_left.bind (run row27686Orientation.signs 1 0x3174)) = box27686_25_gram333_run0 := by decide +kernel

private theorem box27686_25_gram333_run : box27686_25_gram332_left.bind (run row27686Orientation.signs 1 0x3174) = box27686_25_gram333_run0 :=
  box27686_25_gram333_run0_eq

def box27686_25_gram333 : Tree 12 := .close 1 0x3174
private theorem box27686_25_gram333_checked : box27686_25_gram333.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram332_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram333_run (by decide +kernel)

private def box27686_25_gram334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram332_right.bind (run row27686Orientation.signs 32 0x98b6968363528621321086b961a596a382a3a9839873a2738273527381732173a653635296a1a6216321a94098402130321061a587a380a3a983a27352732173a0738073a6536352a371703121303210))).map Grid.toRows)
private def box27686_25_gram334_run0 : Option (Grid 12) := box27686_25_gram334_run0Rows.map Grid.ofRows
private theorem box27686_25_gram334_run0_eq : (box27686_25_gram332_right.bind (run row27686Orientation.signs 32 0x98b6968363528621321086b961a596a382a3a9839873a2738273527381732173a653635296a1a6216321a94098402130321061a587a380a3a983a27352732173a0738073a6536352a371703121303210)) = box27686_25_gram334_run0 := by decide +kernel

private def box27686_25_gram334_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram334_run0.bind (run row27686Orientation.signs 8 0x98b6968363528621321086b961a596a3))).map Grid.toRows)
private def box27686_25_gram334_run32 : Option (Grid 12) := box27686_25_gram334_run32Rows.map Grid.ofRows
private theorem box27686_25_gram334_run32_eq : (box27686_25_gram334_run0.bind (run row27686Orientation.signs 8 0x98b6968363528621321086b961a596a3)) = box27686_25_gram334_run32 := by decide +kernel

private theorem box27686_25_gram334_run : box27686_25_gram332_right.bind (run row27686Orientation.signs 40 0x98b6968363528621321086b961a596a382a3a9839873a2738273527381732173a653635296a1a6216321a94098402130321061a587a380a3a983a27352732173a0738073a6536352a371703121303210) = box27686_25_gram334_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x98b6968363528621321086b961a596a382a3a9839873a2738273527381732173a653635296a1a6216321a94098402130321061a587a380a3a983a27352732173a0738073a6536352a371703121303210 box27686_25_gram334_run0_eq (box27686_25_gram334_run32_eq)

def box27686_25_gram334 : Tree 12 := .close 40 0x98b6968363528621321086b961a596a382a3a9839873a2738273527381732173a653635296a1a6216321a94098402130321061a587a380a3a983a27352732173a0738073a6536352a371703121303210
private theorem box27686_25_gram334_checked : box27686_25_gram334.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram332_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram334_run (by decide +kernel)

def box27686_25_gram332 : Tree 12 := .split 29 0x2173974197319140213063203210849352732173985395439043605254715371a0415041403132105273217375a154a18571a471537143717341 3 7 (-34257650177678) box27686_25_gram333 box27686_25_gram334
private theorem box27686_25_gram332_checked : box27686_25_gram332.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram330_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram332_run box27686_25_gram332_left_eq box27686_25_gram332_right_eq box27686_25_gram333_checked box27686_25_gram334_checked

def box27686_25_gram330 : Tree 12 := .split 23 0x21732130321021732130321021732130321021733210217321303210217332102173213032102173321021732130 1 7 (-83839848594067) box27686_25_gram331 box27686_25_gram332
private theorem box27686_25_gram330_checked : box27686_25_gram330.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram326_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram330_run box27686_25_gram330_left_eq box27686_25_gram330_right_eq box27686_25_gram331_checked box27686_25_gram332_checked

def box27686_25_gram326 : Tree 12 := .split 9 0x91404031327087a39143a371437173417031 1 10 (106521794291261) box27686_25_gram327 box27686_25_gram330
private theorem box27686_25_gram326_checked : box27686_25_gram326.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram320_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram326_run box27686_25_gram326_left_eq box27686_25_gram326_right_eq box27686_25_gram327_checked box27686_25_gram330_checked

def box27686_25_gram320 : Tree 12 := .split 5 0x9541437575a154a1a471 1 7 (-95180821442664) box27686_25_gram321 box27686_25_gram326
private theorem box27686_25_gram320_checked : box27686_25_gram320.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram314_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram320_run box27686_25_gram320_left_eq box27686_25_gram320_right_eq box27686_25_gram321_checked box27686_25_gram326_checked

def box27686_25_gram314 : Tree 12 := .split 0 0x0 1 10 (95180821442663) box27686_25_gram315 box27686_25_gram320
private theorem box27686_25_gram314_checked : box27686_25_gram314.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram308_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram314_run box27686_25_gram314_left_eq box27686_25_gram314_right_eq box27686_25_gram315_checked box27686_25_gram320_checked

def box27686_25_gram308 : Tree 12 := .split 0 0x0 3 7 (-51155392891709) box27686_25_gram309 box27686_25_gram314
private theorem box27686_25_gram308_checked : box27686_25_gram308.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram296_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram308_run box27686_25_gram308_left_eq box27686_25_gram308_right_eq box27686_25_gram309_checked box27686_25_gram314_checked

def box27686_25_gram296 : Tree 12 := .split 0 0x0 1 10 (72498875745468) box27686_25_gram297 box27686_25_gram308
theorem box27686_25_gram296_checked : box27686_25_gram296.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram295_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram296_run box27686_25_gram296_left_eq box27686_25_gram296_right_eq box27686_25_gram297_checked box27686_25_gram308_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
