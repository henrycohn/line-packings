module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box12.Bounds

/-! # Gram checks for row 27686 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_12_gram526_run : box27686_12_gram525_left.bind (run row27686Orientation.signs 0 0x0) = box27686_12_gram525_left :=
  run_from_zero row27686Orientation.signs 0 box27686_12_gram525_left

private def box27686_12_gram526_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram525_left 0 0 1 10 (66595385197877) false).map Grid.toRows)
private def box27686_12_gram526_left : Option (Grid 12) := box27686_12_gram526_leftRows.map Grid.ofRows
private theorem box27686_12_gram526_left_eq : splitChild? row27686Orientation.signs box27686_12_gram525_left 0 0 1 10 (66595385197877) false = box27686_12_gram526_left := by decide +kernel

private def box27686_12_gram526_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram525_left 0 0 1 10 (66595385197877) true).map Grid.toRows)
private def box27686_12_gram526_right : Option (Grid 12) := box27686_12_gram526_rightRows.map Grid.ofRows
private theorem box27686_12_gram526_right_eq : splitChild? row27686Orientation.signs box27686_12_gram525_left 0 0 1 10 (66595385197877) true = box27686_12_gram526_right := by decide +kernel

private theorem box27686_12_gram527_run : box27686_12_gram526_left.bind (run row27686Orientation.signs 0 0x0) = box27686_12_gram526_left :=
  run_from_zero row27686Orientation.signs 0 box27686_12_gram526_left

private def box27686_12_gram527_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram526_left 0 0 3 7 (38275011048465) false).map Grid.toRows)
private def box27686_12_gram527_left : Option (Grid 12) := box27686_12_gram527_leftRows.map Grid.ofRows
private theorem box27686_12_gram527_left_eq : splitChild? row27686Orientation.signs box27686_12_gram526_left 0 0 3 7 (38275011048465) false = box27686_12_gram527_left := by decide +kernel

private def box27686_12_gram527_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram526_left 0 0 3 7 (38275011048465) true).map Grid.toRows)
private def box27686_12_gram527_right : Option (Grid 12) := box27686_12_gram527_rightRows.map Grid.ofRows
private theorem box27686_12_gram527_right_eq : splitChild? row27686Orientation.signs box27686_12_gram526_left 0 0 3 7 (38275011048465) true = box27686_12_gram527_right := by decide +kernel

private theorem box27686_12_gram528_run : box27686_12_gram527_left.bind (run row27686Orientation.signs 0 0x0) = box27686_12_gram527_left :=
  run_from_zero row27686Orientation.signs 0 box27686_12_gram527_left

private def box27686_12_gram528_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram527_left 0 0 1 7 (-89861023753828) false).map Grid.toRows)
private def box27686_12_gram528_left : Option (Grid 12) := box27686_12_gram528_leftRows.map Grid.ofRows
private theorem box27686_12_gram528_left_eq : splitChild? row27686Orientation.signs box27686_12_gram527_left 0 0 1 7 (-89861023753828) false = box27686_12_gram528_left := by decide +kernel

private def box27686_12_gram528_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram527_left 0 0 1 7 (-89861023753828) true).map Grid.toRows)
private def box27686_12_gram528_right : Option (Grid 12) := box27686_12_gram528_rightRows.map Grid.ofRows
private theorem box27686_12_gram528_right_eq : splitChild? row27686Orientation.signs box27686_12_gram527_left 0 0 1 7 (-89861023753828) true = box27686_12_gram528_right := by decide +kernel

private def box27686_12_gram529_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram528_left.bind (run row27686Orientation.signs 1 0x8471))).map Grid.toRows)
private def box27686_12_gram529_run0 : Option (Grid 12) := box27686_12_gram529_run0Rows.map Grid.ofRows
private theorem box27686_12_gram529_run0_eq : (box27686_12_gram528_left.bind (run row27686Orientation.signs 1 0x8471)) = box27686_12_gram529_run0 := by decide +kernel

private theorem box27686_12_gram529_run : box27686_12_gram528_left.bind (run row27686Orientation.signs 1 0x8471) = box27686_12_gram529_run0 :=
  box27686_12_gram529_run0_eq

private def box27686_12_gram529_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram529_run0 0 0 1 10 (43329746641927) false).map Grid.toRows)
private def box27686_12_gram529_left : Option (Grid 12) := box27686_12_gram529_leftRows.map Grid.ofRows
private theorem box27686_12_gram529_left_eq : splitChild? row27686Orientation.signs box27686_12_gram529_run0 0 0 1 10 (43329746641927) false = box27686_12_gram529_left := by decide +kernel

private def box27686_12_gram529_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram529_run0 0 0 1 10 (43329746641927) true).map Grid.toRows)
private def box27686_12_gram529_right : Option (Grid 12) := box27686_12_gram529_rightRows.map Grid.ofRows
private theorem box27686_12_gram529_right_eq : splitChild? row27686Orientation.signs box27686_12_gram529_run0 0 0 1 10 (43329746641927) true = box27686_12_gram529_right := by decide +kernel

private def box27686_12_gram530_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram529_left.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
private def box27686_12_gram530_run0 : Option (Grid 12) := box27686_12_gram530_run0Rows.map Grid.ofRows
private theorem box27686_12_gram530_run0_eq : (box27686_12_gram529_left.bind (run row27686Orientation.signs 1 0xa471)) = box27686_12_gram530_run0 := by decide +kernel

private theorem box27686_12_gram530_run : box27686_12_gram529_left.bind (run row27686Orientation.signs 1 0xa471) = box27686_12_gram530_run0 :=
  box27686_12_gram530_run0_eq

private def box27686_12_gram530_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram530_run0 0 0 3 7 (26281139228100) false).map Grid.toRows)
private def box27686_12_gram530_left : Option (Grid 12) := box27686_12_gram530_leftRows.map Grid.ofRows
private theorem box27686_12_gram530_left_eq : splitChild? row27686Orientation.signs box27686_12_gram530_run0 0 0 3 7 (26281139228100) false = box27686_12_gram530_left := by decide +kernel

private def box27686_12_gram530_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram530_run0 0 0 3 7 (26281139228100) true).map Grid.toRows)
private def box27686_12_gram530_right : Option (Grid 12) := box27686_12_gram530_rightRows.map Grid.ofRows
private theorem box27686_12_gram530_right_eq : splitChild? row27686Orientation.signs box27686_12_gram530_run0 0 0 3 7 (26281139228100) true = box27686_12_gram530_right := by decide +kernel

private def box27686_12_gram531_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram530_left.bind (run row27686Orientation.signs 10 0x874184909840983084a7807387a187a3a3717031))).map Grid.toRows)
private def box27686_12_gram531_run0 : Option (Grid 12) := box27686_12_gram531_run0Rows.map Grid.ofRows
private theorem box27686_12_gram531_run0_eq : (box27686_12_gram530_left.bind (run row27686Orientation.signs 10 0x874184909840983084a7807387a187a3a3717031)) = box27686_12_gram531_run0 := by decide +kernel

private theorem box27686_12_gram531_run : box27686_12_gram530_left.bind (run row27686Orientation.signs 10 0x874184909840983084a7807387a187a3a3717031) = box27686_12_gram531_run0 :=
  box27686_12_gram531_run0_eq

def box27686_12_gram531 : Tree 12 := .close 10 0x874184909840983084a7807387a187a3a3717031
private theorem box27686_12_gram531_checked : box27686_12_gram531.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram530_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram531_run (by decide +kernel)

private def box27686_12_gram532_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram530_right.bind (run row27686Orientation.signs 9 0x87418490984084a7807387a187a3a3717031))).map Grid.toRows)
private def box27686_12_gram532_run0 : Option (Grid 12) := box27686_12_gram532_run0Rows.map Grid.ofRows
private theorem box27686_12_gram532_run0_eq : (box27686_12_gram530_right.bind (run row27686Orientation.signs 9 0x87418490984084a7807387a187a3a3717031)) = box27686_12_gram532_run0 := by decide +kernel

private theorem box27686_12_gram532_run : box27686_12_gram530_right.bind (run row27686Orientation.signs 9 0x87418490984084a7807387a187a3a3717031) = box27686_12_gram532_run0 :=
  box27686_12_gram532_run0_eq

def box27686_12_gram532 : Tree 12 := .close 9 0x87418490984084a7807387a187a3a3717031
private theorem box27686_12_gram532_checked : box27686_12_gram532.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram530_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram532_run (by decide +kernel)

def box27686_12_gram530 : Tree 12 := .split 1 0xa471 3 7 (26281139228100) box27686_12_gram531 box27686_12_gram532
private theorem box27686_12_gram530_checked : box27686_12_gram530.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram529_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram530_run box27686_12_gram530_left_eq box27686_12_gram530_right_eq box27686_12_gram531_checked box27686_12_gram532_checked

private def box27686_12_gram533_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram529_right.bind (run row27686Orientation.signs 4 0x437575a154a1a471))).map Grid.toRows)
private def box27686_12_gram533_run0 : Option (Grid 12) := box27686_12_gram533_run0Rows.map Grid.ofRows
private theorem box27686_12_gram533_run0_eq : (box27686_12_gram529_right.bind (run row27686Orientation.signs 4 0x437575a154a1a471)) = box27686_12_gram533_run0 := by decide +kernel

private theorem box27686_12_gram533_run : box27686_12_gram529_right.bind (run row27686Orientation.signs 4 0x437575a154a1a471) = box27686_12_gram533_run0 :=
  box27686_12_gram533_run0_eq

private def box27686_12_gram533_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram533_run0 0 0 3 7 (26281139228100) false).map Grid.toRows)
private def box27686_12_gram533_left : Option (Grid 12) := box27686_12_gram533_leftRows.map Grid.ofRows
private theorem box27686_12_gram533_left_eq : splitChild? row27686Orientation.signs box27686_12_gram533_run0 0 0 3 7 (26281139228100) false = box27686_12_gram533_left := by decide +kernel

private def box27686_12_gram533_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram533_run0 0 0 3 7 (26281139228100) true).map Grid.toRows)
private def box27686_12_gram533_right : Option (Grid 12) := box27686_12_gram533_rightRows.map Grid.ofRows
private theorem box27686_12_gram533_right_eq : splitChild? row27686Orientation.signs box27686_12_gram533_run0 0 0 3 7 (26281139228100) true = box27686_12_gram533_right := by decide +kernel

private def box27686_12_gram534_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram533_left.bind (run row27686Orientation.signs 11 0x87418490984084a7807387a187a38493a37143717031))).map Grid.toRows)
private def box27686_12_gram534_run0 : Option (Grid 12) := box27686_12_gram534_run0Rows.map Grid.ofRows
private theorem box27686_12_gram534_run0_eq : (box27686_12_gram533_left.bind (run row27686Orientation.signs 11 0x87418490984084a7807387a187a38493a37143717031)) = box27686_12_gram534_run0 := by decide +kernel

private theorem box27686_12_gram534_run : box27686_12_gram533_left.bind (run row27686Orientation.signs 11 0x87418490984084a7807387a187a38493a37143717031) = box27686_12_gram534_run0 :=
  box27686_12_gram534_run0_eq

def box27686_12_gram534 : Tree 12 := .close 11 0x87418490984084a7807387a187a38493a37143717031
private theorem box27686_12_gram534_checked : box27686_12_gram534.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram533_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram534_run (by decide +kernel)

private def box27686_12_gram535_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram533_right.bind (run row27686Orientation.signs 11 0x87418490984084a7807387a187a38493a37143717031))).map Grid.toRows)
private def box27686_12_gram535_run0 : Option (Grid 12) := box27686_12_gram535_run0Rows.map Grid.ofRows
private theorem box27686_12_gram535_run0_eq : (box27686_12_gram533_right.bind (run row27686Orientation.signs 11 0x87418490984084a7807387a187a38493a37143717031)) = box27686_12_gram535_run0 := by decide +kernel

private theorem box27686_12_gram535_run : box27686_12_gram533_right.bind (run row27686Orientation.signs 11 0x87418490984084a7807387a187a38493a37143717031) = box27686_12_gram535_run0 :=
  box27686_12_gram535_run0_eq

def box27686_12_gram535 : Tree 12 := .close 11 0x87418490984084a7807387a187a38493a37143717031
private theorem box27686_12_gram535_checked : box27686_12_gram535.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram533_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram535_run (by decide +kernel)

def box27686_12_gram533 : Tree 12 := .split 4 0x437575a154a1a471 3 7 (26281139228100) box27686_12_gram534 box27686_12_gram535
private theorem box27686_12_gram533_checked : box27686_12_gram533.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram529_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram533_run box27686_12_gram533_left_eq box27686_12_gram533_right_eq box27686_12_gram534_checked box27686_12_gram535_checked

def box27686_12_gram529 : Tree 12 := .split 1 0x8471 1 10 (43329746641927) box27686_12_gram530 box27686_12_gram533
private theorem box27686_12_gram529_checked : box27686_12_gram529.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram528_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram529_run box27686_12_gram529_left_eq box27686_12_gram529_right_eq box27686_12_gram530_checked box27686_12_gram533_checked

private def box27686_12_gram536_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram528_right.bind (run row27686Orientation.signs 2 0x84717031))).map Grid.toRows)
private def box27686_12_gram536_run0 : Option (Grid 12) := box27686_12_gram536_run0Rows.map Grid.ofRows
private theorem box27686_12_gram536_run0_eq : (box27686_12_gram528_right.bind (run row27686Orientation.signs 2 0x84717031)) = box27686_12_gram536_run0 := by decide +kernel

private theorem box27686_12_gram536_run : box27686_12_gram528_right.bind (run row27686Orientation.signs 2 0x84717031) = box27686_12_gram536_run0 :=
  box27686_12_gram536_run0_eq

private def box27686_12_gram536_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram536_run0 0 0 1 10 (43329746641927) false).map Grid.toRows)
private def box27686_12_gram536_left : Option (Grid 12) := box27686_12_gram536_leftRows.map Grid.ofRows
private theorem box27686_12_gram536_left_eq : splitChild? row27686Orientation.signs box27686_12_gram536_run0 0 0 1 10 (43329746641927) false = box27686_12_gram536_left := by decide +kernel

private def box27686_12_gram536_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram536_run0 0 0 1 10 (43329746641927) true).map Grid.toRows)
private def box27686_12_gram536_right : Option (Grid 12) := box27686_12_gram536_rightRows.map Grid.ofRows
private theorem box27686_12_gram536_right_eq : splitChild? row27686Orientation.signs box27686_12_gram536_run0 0 0 1 10 (43329746641927) true = box27686_12_gram536_right := by decide +kernel

private def box27686_12_gram537_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram536_left.bind (run row27686Orientation.signs 7 0x87418490984084a7807387a1a471))).map Grid.toRows)
private def box27686_12_gram537_run0 : Option (Grid 12) := box27686_12_gram537_run0Rows.map Grid.ofRows
private theorem box27686_12_gram537_run0_eq : (box27686_12_gram536_left.bind (run row27686Orientation.signs 7 0x87418490984084a7807387a1a471)) = box27686_12_gram537_run0 := by decide +kernel

private theorem box27686_12_gram537_run : box27686_12_gram536_left.bind (run row27686Orientation.signs 7 0x87418490984084a7807387a1a471) = box27686_12_gram537_run0 :=
  box27686_12_gram537_run0_eq

def box27686_12_gram537 : Tree 12 := .close 7 0x87418490984084a7807387a1a471
private theorem box27686_12_gram537_checked : box27686_12_gram537.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram536_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram537_run (by decide +kernel)

private def box27686_12_gram538_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram536_right.bind (run row27686Orientation.signs 7 0x81748490984084a7807387a1a471))).map Grid.toRows)
private def box27686_12_gram538_run0 : Option (Grid 12) := box27686_12_gram538_run0Rows.map Grid.ofRows
private theorem box27686_12_gram538_run0_eq : (box27686_12_gram536_right.bind (run row27686Orientation.signs 7 0x81748490984084a7807387a1a471)) = box27686_12_gram538_run0 := by decide +kernel

private theorem box27686_12_gram538_run : box27686_12_gram536_right.bind (run row27686Orientation.signs 7 0x81748490984084a7807387a1a471) = box27686_12_gram538_run0 :=
  box27686_12_gram538_run0_eq

def box27686_12_gram538 : Tree 12 := .close 7 0x81748490984084a7807387a1a471
private theorem box27686_12_gram538_checked : box27686_12_gram538.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram536_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram538_run (by decide +kernel)

def box27686_12_gram536 : Tree 12 := .split 2 0x84717031 1 10 (43329746641927) box27686_12_gram537 box27686_12_gram538
private theorem box27686_12_gram536_checked : box27686_12_gram536.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram528_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram536_run box27686_12_gram536_left_eq box27686_12_gram536_right_eq box27686_12_gram537_checked box27686_12_gram538_checked

def box27686_12_gram528 : Tree 12 := .split 0 0x0 1 7 (-89861023753828) box27686_12_gram529 box27686_12_gram536
private theorem box27686_12_gram528_checked : box27686_12_gram528.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram527_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram528_run box27686_12_gram528_left_eq box27686_12_gram528_right_eq box27686_12_gram529_checked box27686_12_gram536_checked

private theorem box27686_12_gram539_run : box27686_12_gram527_right.bind (run row27686Orientation.signs 0 0x0) = box27686_12_gram527_right :=
  run_from_zero row27686Orientation.signs 0 box27686_12_gram527_right

private def box27686_12_gram539_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram527_right 0 0 1 7 (-89861023753828) false).map Grid.toRows)
private def box27686_12_gram539_left : Option (Grid 12) := box27686_12_gram539_leftRows.map Grid.ofRows
private theorem box27686_12_gram539_left_eq : splitChild? row27686Orientation.signs box27686_12_gram527_right 0 0 1 7 (-89861023753828) false = box27686_12_gram539_left := by decide +kernel

private def box27686_12_gram539_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram527_right 0 0 1 7 (-89861023753828) true).map Grid.toRows)
private def box27686_12_gram539_right : Option (Grid 12) := box27686_12_gram539_rightRows.map Grid.ofRows
private theorem box27686_12_gram539_right_eq : splitChild? row27686Orientation.signs box27686_12_gram527_right 0 0 1 7 (-89861023753828) true = box27686_12_gram539_right := by decide +kernel

private def box27686_12_gram540_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram539_left.bind (run row27686Orientation.signs 3 0xa47184714371))).map Grid.toRows)
private def box27686_12_gram540_run0 : Option (Grid 12) := box27686_12_gram540_run0Rows.map Grid.ofRows
private theorem box27686_12_gram540_run0_eq : (box27686_12_gram539_left.bind (run row27686Orientation.signs 3 0xa47184714371)) = box27686_12_gram540_run0 := by decide +kernel

private theorem box27686_12_gram540_run : box27686_12_gram539_left.bind (run row27686Orientation.signs 3 0xa47184714371) = box27686_12_gram540_run0 :=
  box27686_12_gram540_run0_eq

private def box27686_12_gram540_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram540_run0 0 0 1 10 (43329746641927) false).map Grid.toRows)
private def box27686_12_gram540_left : Option (Grid 12) := box27686_12_gram540_leftRows.map Grid.ofRows
private theorem box27686_12_gram540_left_eq : splitChild? row27686Orientation.signs box27686_12_gram540_run0 0 0 1 10 (43329746641927) false = box27686_12_gram540_left := by decide +kernel

private def box27686_12_gram540_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram540_run0 0 0 1 10 (43329746641927) true).map Grid.toRows)
private def box27686_12_gram540_right : Option (Grid 12) := box27686_12_gram540_rightRows.map Grid.ofRows
private theorem box27686_12_gram540_right_eq : splitChild? row27686Orientation.signs box27686_12_gram540_run0 0 0 1 10 (43329746641927) true = box27686_12_gram540_right := by decide +kernel

private def box27686_12_gram541_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram540_left.bind (run row27686Orientation.signs 2 0xa471a341))).map Grid.toRows)
private def box27686_12_gram541_run0 : Option (Grid 12) := box27686_12_gram541_run0Rows.map Grid.ofRows
private theorem box27686_12_gram541_run0_eq : (box27686_12_gram540_left.bind (run row27686Orientation.signs 2 0xa471a341)) = box27686_12_gram541_run0 := by decide +kernel

private theorem box27686_12_gram541_run : box27686_12_gram540_left.bind (run row27686Orientation.signs 2 0xa471a341) = box27686_12_gram541_run0 :=
  box27686_12_gram541_run0_eq

private def box27686_12_gram541_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram541_run0 0 0 3 7 (50268882868830) false).map Grid.toRows)
private def box27686_12_gram541_left : Option (Grid 12) := box27686_12_gram541_leftRows.map Grid.ofRows
private theorem box27686_12_gram541_left_eq : splitChild? row27686Orientation.signs box27686_12_gram541_run0 0 0 3 7 (50268882868830) false = box27686_12_gram541_left := by decide +kernel

private def box27686_12_gram541_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram541_run0 0 0 3 7 (50268882868830) true).map Grid.toRows)
private def box27686_12_gram541_right : Option (Grid 12) := box27686_12_gram541_rightRows.map Grid.ofRows
private theorem box27686_12_gram541_right_eq : splitChild? row27686Orientation.signs box27686_12_gram541_run0 0 0 3 7 (50268882868830) true = box27686_12_gram541_right := by decide +kernel

private def box27686_12_gram542_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram541_left.bind (run row27686Orientation.signs 8 0x8490984084a7807387a187a3a3717031))).map Grid.toRows)
private def box27686_12_gram542_run0 : Option (Grid 12) := box27686_12_gram542_run0Rows.map Grid.ofRows
private theorem box27686_12_gram542_run0_eq : (box27686_12_gram541_left.bind (run row27686Orientation.signs 8 0x8490984084a7807387a187a3a3717031)) = box27686_12_gram542_run0 := by decide +kernel

private theorem box27686_12_gram542_run : box27686_12_gram541_left.bind (run row27686Orientation.signs 8 0x8490984084a7807387a187a3a3717031) = box27686_12_gram542_run0 :=
  box27686_12_gram542_run0_eq

def box27686_12_gram542 : Tree 12 := .close 8 0x8490984084a7807387a187a3a3717031
private theorem box27686_12_gram542_checked : box27686_12_gram542.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram541_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram542_run (by decide +kernel)

private def box27686_12_gram543_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram541_right.bind (run row27686Orientation.signs 8 0x8490984084a7807387a187a3a3717031))).map Grid.toRows)
private def box27686_12_gram543_run0 : Option (Grid 12) := box27686_12_gram543_run0Rows.map Grid.ofRows
private theorem box27686_12_gram543_run0_eq : (box27686_12_gram541_right.bind (run row27686Orientation.signs 8 0x8490984084a7807387a187a3a3717031)) = box27686_12_gram543_run0 := by decide +kernel

private theorem box27686_12_gram543_run : box27686_12_gram541_right.bind (run row27686Orientation.signs 8 0x8490984084a7807387a187a3a3717031) = box27686_12_gram543_run0 :=
  box27686_12_gram543_run0_eq

def box27686_12_gram543 : Tree 12 := .close 8 0x8490984084a7807387a187a3a3717031
private theorem box27686_12_gram543_checked : box27686_12_gram543.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram541_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram543_run (by decide +kernel)

def box27686_12_gram541 : Tree 12 := .split 2 0xa471a341 3 7 (50268882868830) box27686_12_gram542 box27686_12_gram543
private theorem box27686_12_gram541_checked : box27686_12_gram541.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram540_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram541_run box27686_12_gram541_left_eq box27686_12_gram541_right_eq box27686_12_gram542_checked box27686_12_gram543_checked

private def box27686_12_gram544_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram540_right.bind (run row27686Orientation.signs 3 0x435154a1a471))).map Grid.toRows)
private def box27686_12_gram544_run0 : Option (Grid 12) := box27686_12_gram544_run0Rows.map Grid.ofRows
private theorem box27686_12_gram544_run0_eq : (box27686_12_gram540_right.bind (run row27686Orientation.signs 3 0x435154a1a471)) = box27686_12_gram544_run0 := by decide +kernel

private theorem box27686_12_gram544_run : box27686_12_gram540_right.bind (run row27686Orientation.signs 3 0x435154a1a471) = box27686_12_gram544_run0 :=
  box27686_12_gram544_run0_eq

private def box27686_12_gram544_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram544_run0 0 0 3 7 (50268882868830) false).map Grid.toRows)
private def box27686_12_gram544_left : Option (Grid 12) := box27686_12_gram544_leftRows.map Grid.ofRows
private theorem box27686_12_gram544_left_eq : splitChild? row27686Orientation.signs box27686_12_gram544_run0 0 0 3 7 (50268882868830) false = box27686_12_gram544_left := by decide +kernel

private def box27686_12_gram544_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram544_run0 0 0 3 7 (50268882868830) true).map Grid.toRows)
private def box27686_12_gram544_right : Option (Grid 12) := box27686_12_gram544_rightRows.map Grid.ofRows
private theorem box27686_12_gram544_right_eq : splitChild? row27686Orientation.signs box27686_12_gram544_run0 0 0 3 7 (50268882868830) true = box27686_12_gram544_right := by decide +kernel

private def box27686_12_gram545_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram544_left.bind (run row27686Orientation.signs 12 0x84a084909830a073807387a1a341403187a3a37143717031))).map Grid.toRows)
private def box27686_12_gram545_run0 : Option (Grid 12) := box27686_12_gram545_run0Rows.map Grid.ofRows
private theorem box27686_12_gram545_run0_eq : (box27686_12_gram544_left.bind (run row27686Orientation.signs 12 0x84a084909830a073807387a1a341403187a3a37143717031)) = box27686_12_gram545_run0 := by decide +kernel

private theorem box27686_12_gram545_run : box27686_12_gram544_left.bind (run row27686Orientation.signs 12 0x84a084909830a073807387a1a341403187a3a37143717031) = box27686_12_gram545_run0 :=
  box27686_12_gram545_run0_eq

def box27686_12_gram545 : Tree 12 := .close 12 0x84a084909830a073807387a1a341403187a3a37143717031
private theorem box27686_12_gram545_checked : box27686_12_gram545.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram544_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram545_run (by decide +kernel)

private def box27686_12_gram546_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram544_right.bind (run row27686Orientation.signs 11 0x84908470984084a7807387a1403187a3a37143717031))).map Grid.toRows)
private def box27686_12_gram546_run0 : Option (Grid 12) := box27686_12_gram546_run0Rows.map Grid.ofRows
private theorem box27686_12_gram546_run0_eq : (box27686_12_gram544_right.bind (run row27686Orientation.signs 11 0x84908470984084a7807387a1403187a3a37143717031)) = box27686_12_gram546_run0 := by decide +kernel

private theorem box27686_12_gram546_run : box27686_12_gram544_right.bind (run row27686Orientation.signs 11 0x84908470984084a7807387a1403187a3a37143717031) = box27686_12_gram546_run0 :=
  box27686_12_gram546_run0_eq

def box27686_12_gram546 : Tree 12 := .close 11 0x84908470984084a7807387a1403187a3a37143717031
private theorem box27686_12_gram546_checked : box27686_12_gram546.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram544_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram546_run (by decide +kernel)

def box27686_12_gram544 : Tree 12 := .split 3 0x435154a1a471 3 7 (50268882868830) box27686_12_gram545 box27686_12_gram546
private theorem box27686_12_gram544_checked : box27686_12_gram544.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram540_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram544_run box27686_12_gram544_left_eq box27686_12_gram544_right_eq box27686_12_gram545_checked box27686_12_gram546_checked

def box27686_12_gram540 : Tree 12 := .split 3 0xa47184714371 1 10 (43329746641927) box27686_12_gram541 box27686_12_gram544
private theorem box27686_12_gram540_checked : box27686_12_gram540.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram539_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram540_run box27686_12_gram540_left_eq box27686_12_gram540_right_eq box27686_12_gram541_checked box27686_12_gram544_checked

private def box27686_12_gram547_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram539_right.bind (run row27686Orientation.signs 2 0x84717031))).map Grid.toRows)
private def box27686_12_gram547_run0 : Option (Grid 12) := box27686_12_gram547_run0Rows.map Grid.ofRows
private theorem box27686_12_gram547_run0_eq : (box27686_12_gram539_right.bind (run row27686Orientation.signs 2 0x84717031)) = box27686_12_gram547_run0 := by decide +kernel

private theorem box27686_12_gram547_run : box27686_12_gram539_right.bind (run row27686Orientation.signs 2 0x84717031) = box27686_12_gram547_run0 :=
  box27686_12_gram547_run0_eq

private def box27686_12_gram547_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram547_run0 0 0 1 10 (43329746641927) false).map Grid.toRows)
private def box27686_12_gram547_left : Option (Grid 12) := box27686_12_gram547_leftRows.map Grid.ofRows
private theorem box27686_12_gram547_left_eq : splitChild? row27686Orientation.signs box27686_12_gram547_run0 0 0 1 10 (43329746641927) false = box27686_12_gram547_left := by decide +kernel

private def box27686_12_gram547_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram547_run0 0 0 1 10 (43329746641927) true).map Grid.toRows)
private def box27686_12_gram547_right : Option (Grid 12) := box27686_12_gram547_rightRows.map Grid.ofRows
private theorem box27686_12_gram547_right_eq : splitChild? row27686Orientation.signs box27686_12_gram547_run0 0 0 1 10 (43329746641927) true = box27686_12_gram547_right := by decide +kernel

private def box27686_12_gram548_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram547_left.bind (run row27686Orientation.signs 7 0x87418490984084a7807387a1a471))).map Grid.toRows)
private def box27686_12_gram548_run0 : Option (Grid 12) := box27686_12_gram548_run0Rows.map Grid.ofRows
private theorem box27686_12_gram548_run0_eq : (box27686_12_gram547_left.bind (run row27686Orientation.signs 7 0x87418490984084a7807387a1a471)) = box27686_12_gram548_run0 := by decide +kernel

private theorem box27686_12_gram548_run : box27686_12_gram547_left.bind (run row27686Orientation.signs 7 0x87418490984084a7807387a1a471) = box27686_12_gram548_run0 :=
  box27686_12_gram548_run0_eq

def box27686_12_gram548 : Tree 12 := .close 7 0x87418490984084a7807387a1a471
private theorem box27686_12_gram548_checked : box27686_12_gram548.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram547_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram548_run (by decide +kernel)

private def box27686_12_gram549_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram547_right.bind (run row27686Orientation.signs 7 0x87418490984084a7807387a1a471))).map Grid.toRows)
private def box27686_12_gram549_run0 : Option (Grid 12) := box27686_12_gram549_run0Rows.map Grid.ofRows
private theorem box27686_12_gram549_run0_eq : (box27686_12_gram547_right.bind (run row27686Orientation.signs 7 0x87418490984084a7807387a1a471)) = box27686_12_gram549_run0 := by decide +kernel

private theorem box27686_12_gram549_run : box27686_12_gram547_right.bind (run row27686Orientation.signs 7 0x87418490984084a7807387a1a471) = box27686_12_gram549_run0 :=
  box27686_12_gram549_run0_eq

def box27686_12_gram549 : Tree 12 := .close 7 0x87418490984084a7807387a1a471
private theorem box27686_12_gram549_checked : box27686_12_gram549.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram547_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram549_run (by decide +kernel)

def box27686_12_gram547 : Tree 12 := .split 2 0x84717031 1 10 (43329746641927) box27686_12_gram548 box27686_12_gram549
private theorem box27686_12_gram547_checked : box27686_12_gram547.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram539_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram547_run box27686_12_gram547_left_eq box27686_12_gram547_right_eq box27686_12_gram548_checked box27686_12_gram549_checked

def box27686_12_gram539 : Tree 12 := .split 0 0x0 1 7 (-89861023753828) box27686_12_gram540 box27686_12_gram547
private theorem box27686_12_gram539_checked : box27686_12_gram539.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram527_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram539_run box27686_12_gram539_left_eq box27686_12_gram539_right_eq box27686_12_gram540_checked box27686_12_gram547_checked

def box27686_12_gram527 : Tree 12 := .split 0 0x0 3 7 (38275011048465) box27686_12_gram528 box27686_12_gram539
private theorem box27686_12_gram527_checked : box27686_12_gram527.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram526_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram527_run box27686_12_gram527_left_eq box27686_12_gram527_right_eq box27686_12_gram528_checked box27686_12_gram539_checked

private theorem box27686_12_gram550_run : box27686_12_gram526_right.bind (run row27686Orientation.signs 0 0x0) = box27686_12_gram526_right :=
  run_from_zero row27686Orientation.signs 0 box27686_12_gram526_right

private def box27686_12_gram550_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram526_right 0 0 3 7 (38275011048465) false).map Grid.toRows)
private def box27686_12_gram550_left : Option (Grid 12) := box27686_12_gram550_leftRows.map Grid.ofRows
private theorem box27686_12_gram550_left_eq : splitChild? row27686Orientation.signs box27686_12_gram526_right 0 0 3 7 (38275011048465) false = box27686_12_gram550_left := by decide +kernel

private def box27686_12_gram550_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram526_right 0 0 3 7 (38275011048465) true).map Grid.toRows)
private def box27686_12_gram550_right : Option (Grid 12) := box27686_12_gram550_rightRows.map Grid.ofRows
private theorem box27686_12_gram550_right_eq : splitChild? row27686Orientation.signs box27686_12_gram526_right 0 0 3 7 (38275011048465) true = box27686_12_gram550_right := by decide +kernel

private theorem box27686_12_gram551_run : box27686_12_gram550_left.bind (run row27686Orientation.signs 0 0x0) = box27686_12_gram550_left :=
  run_from_zero row27686Orientation.signs 0 box27686_12_gram550_left

private def box27686_12_gram551_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram550_left 0 0 1 10 (89861023753827) false).map Grid.toRows)
private def box27686_12_gram551_left : Option (Grid 12) := box27686_12_gram551_leftRows.map Grid.ofRows
private theorem box27686_12_gram551_left_eq : splitChild? row27686Orientation.signs box27686_12_gram550_left 0 0 1 10 (89861023753827) false = box27686_12_gram551_left := by decide +kernel

private def box27686_12_gram551_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram550_left 0 0 1 10 (89861023753827) true).map Grid.toRows)
private def box27686_12_gram551_right : Option (Grid 12) := box27686_12_gram551_rightRows.map Grid.ofRows
private theorem box27686_12_gram551_right_eq : splitChild? row27686Orientation.signs box27686_12_gram550_left 0 0 1 10 (89861023753827) true = box27686_12_gram551_right := by decide +kernel

private theorem box27686_12_gram552_run : box27686_12_gram551_left.bind (run row27686Orientation.signs 0 0x0) = box27686_12_gram551_left :=
  run_from_zero row27686Orientation.signs 0 box27686_12_gram551_left

private def box27686_12_gram552_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram551_left 0 0 1 7 (-89861023753828) false).map Grid.toRows)
private def box27686_12_gram552_left : Option (Grid 12) := box27686_12_gram552_leftRows.map Grid.ofRows
private theorem box27686_12_gram552_left_eq : splitChild? row27686Orientation.signs box27686_12_gram551_left 0 0 1 7 (-89861023753828) false = box27686_12_gram552_left := by decide +kernel

private def box27686_12_gram552_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram551_left 0 0 1 7 (-89861023753828) true).map Grid.toRows)
private def box27686_12_gram552_right : Option (Grid 12) := box27686_12_gram552_rightRows.map Grid.ofRows
private theorem box27686_12_gram552_right_eq : splitChild? row27686Orientation.signs box27686_12_gram551_left 0 0 1 7 (-89861023753828) true = box27686_12_gram552_right := by decide +kernel

private def box27686_12_gram553_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram552_left.bind (run row27686Orientation.signs 17 0x87418490984084a7807387a1403187a384934371a341437575a154a1a471a3717031))).map Grid.toRows)
private def box27686_12_gram553_run0 : Option (Grid 12) := box27686_12_gram553_run0Rows.map Grid.ofRows
private theorem box27686_12_gram553_run0_eq : (box27686_12_gram552_left.bind (run row27686Orientation.signs 17 0x87418490984084a7807387a1403187a384934371a341437575a154a1a471a3717031)) = box27686_12_gram553_run0 := by decide +kernel

private theorem box27686_12_gram553_run : box27686_12_gram552_left.bind (run row27686Orientation.signs 17 0x87418490984084a7807387a1403187a384934371a341437575a154a1a471a3717031) = box27686_12_gram553_run0 :=
  box27686_12_gram553_run0_eq

def box27686_12_gram553 : Tree 12 := .close 17 0x87418490984084a7807387a1403187a384934371a341437575a154a1a471a3717031
private theorem box27686_12_gram553_checked : box27686_12_gram553.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram552_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram553_run (by decide +kernel)

private def box27686_12_gram554_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram552_right.bind (run row27686Orientation.signs 23 0xa981a9719731819091809810809491749783807387a184719840983084a78173807387a187a3a4718471a3717031))).map Grid.toRows)
private def box27686_12_gram554_run0 : Option (Grid 12) := box27686_12_gram554_run0Rows.map Grid.ofRows
private theorem box27686_12_gram554_run0_eq : (box27686_12_gram552_right.bind (run row27686Orientation.signs 23 0xa981a9719731819091809810809491749783807387a184719840983084a78173807387a187a3a4718471a3717031)) = box27686_12_gram554_run0 := by decide +kernel

private theorem box27686_12_gram554_run : box27686_12_gram552_right.bind (run row27686Orientation.signs 23 0xa981a9719731819091809810809491749783807387a184719840983084a78173807387a187a3a4718471a3717031) = box27686_12_gram554_run0 :=
  box27686_12_gram554_run0_eq

def box27686_12_gram554 : Tree 12 := .close 23 0xa981a9719731819091809810809491749783807387a184719840983084a78173807387a187a3a4718471a3717031
private theorem box27686_12_gram554_checked : box27686_12_gram554.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram552_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram554_run (by decide +kernel)

def box27686_12_gram552 : Tree 12 := .split 0 0x0 1 7 (-89861023753828) box27686_12_gram553 box27686_12_gram554
private theorem box27686_12_gram552_checked : box27686_12_gram552.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram551_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram552_run box27686_12_gram552_left_eq box27686_12_gram552_right_eq box27686_12_gram553_checked box27686_12_gram554_checked

private def box27686_12_gram555_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram551_right.bind (run row27686Orientation.signs 4 0x437575a154a1a471))).map Grid.toRows)
private def box27686_12_gram555_run0 : Option (Grid 12) := box27686_12_gram555_run0Rows.map Grid.ofRows
private theorem box27686_12_gram555_run0_eq : (box27686_12_gram551_right.bind (run row27686Orientation.signs 4 0x437575a154a1a471)) = box27686_12_gram555_run0 := by decide +kernel

private theorem box27686_12_gram555_run : box27686_12_gram551_right.bind (run row27686Orientation.signs 4 0x437575a154a1a471) = box27686_12_gram555_run0 :=
  box27686_12_gram555_run0_eq

private def box27686_12_gram555_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram555_run0 0 0 1 7 (-89861023753828) false).map Grid.toRows)
private def box27686_12_gram555_left : Option (Grid 12) := box27686_12_gram555_leftRows.map Grid.ofRows
private theorem box27686_12_gram555_left_eq : splitChild? row27686Orientation.signs box27686_12_gram555_run0 0 0 1 7 (-89861023753828) false = box27686_12_gram555_left := by decide +kernel

private def box27686_12_gram555_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram555_run0 0 0 1 7 (-89861023753828) true).map Grid.toRows)
private def box27686_12_gram555_right : Option (Grid 12) := box27686_12_gram555_rightRows.map Grid.ofRows
private theorem box27686_12_gram555_right_eq : splitChild? row27686Orientation.signs box27686_12_gram555_run0 0 0 1 7 (-89861023753828) true = box27686_12_gram555_right := by decide +kernel

private def box27686_12_gram556_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram555_left.bind (run row27686Orientation.signs 18 0x87a18741849081909810917497838471984084a7807387a187a3a3418493a47143717031))).map Grid.toRows)
private def box27686_12_gram556_run0 : Option (Grid 12) := box27686_12_gram556_run0Rows.map Grid.ofRows
private theorem box27686_12_gram556_run0_eq : (box27686_12_gram555_left.bind (run row27686Orientation.signs 18 0x87a18741849081909810917497838471984084a7807387a187a3a3418493a47143717031)) = box27686_12_gram556_run0 := by decide +kernel

private theorem box27686_12_gram556_run : box27686_12_gram555_left.bind (run row27686Orientation.signs 18 0x87a18741849081909810917497838471984084a7807387a187a3a3418493a47143717031) = box27686_12_gram556_run0 :=
  box27686_12_gram556_run0_eq

def box27686_12_gram556 : Tree 12 := .close 18 0x87a18741849081909810917497838471984084a7807387a187a3a3418493a47143717031
private theorem box27686_12_gram556_checked : box27686_12_gram556.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram555_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram556_run (by decide +kernel)

private def box27686_12_gram557_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram555_right.bind (run row27686Orientation.signs 24 0x9174978398109174978398109174978398408493984098308473807387a187a3a34140318493437143755471a3717031))).map Grid.toRows)
private def box27686_12_gram557_run0 : Option (Grid 12) := box27686_12_gram557_run0Rows.map Grid.ofRows
private theorem box27686_12_gram557_run0_eq : (box27686_12_gram555_right.bind (run row27686Orientation.signs 24 0x9174978398109174978398109174978398408493984098308473807387a187a3a34140318493437143755471a3717031)) = box27686_12_gram557_run0 := by decide +kernel

private theorem box27686_12_gram557_run : box27686_12_gram555_right.bind (run row27686Orientation.signs 24 0x9174978398109174978398109174978398408493984098308473807387a187a3a34140318493437143755471a3717031) = box27686_12_gram557_run0 :=
  box27686_12_gram557_run0_eq

private def box27686_12_gram557_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram557_run0 0 0 3 7 (26281139228100) false).map Grid.toRows)
private def box27686_12_gram557_left : Option (Grid 12) := box27686_12_gram557_leftRows.map Grid.ofRows
private theorem box27686_12_gram557_left_eq : splitChild? row27686Orientation.signs box27686_12_gram557_run0 0 0 3 7 (26281139228100) false = box27686_12_gram557_left := by decide +kernel

private def box27686_12_gram557_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram557_run0 0 0 3 7 (26281139228100) true).map Grid.toRows)
private def box27686_12_gram557_right : Option (Grid 12) := box27686_12_gram557_rightRows.map Grid.ofRows
private theorem box27686_12_gram557_right_eq : splitChild? row27686Orientation.signs box27686_12_gram557_run0 0 0 3 7 (26281139228100) true = box27686_12_gram557_right := by decide +kernel

private def box27686_12_gram558_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram557_left.bind (run row27686Orientation.signs 23 0xa981a97197318190981071949174978390839173807387a1819397839873917387a1809197319174978381737031))).map Grid.toRows)
private def box27686_12_gram558_run0 : Option (Grid 12) := box27686_12_gram558_run0Rows.map Grid.ofRows
private theorem box27686_12_gram558_run0_eq : (box27686_12_gram557_left.bind (run row27686Orientation.signs 23 0xa981a97197318190981071949174978390839173807387a1819397839873917387a1809197319174978381737031)) = box27686_12_gram558_run0 := by decide +kernel

private theorem box27686_12_gram558_run : box27686_12_gram557_left.bind (run row27686Orientation.signs 23 0xa981a97197318190981071949174978390839173807387a1819397839873917387a1809197319174978381737031) = box27686_12_gram558_run0 :=
  box27686_12_gram558_run0_eq

def box27686_12_gram558 : Tree 12 := .close 23 0xa981a97197318190981071949174978390839173807387a1819397839873917387a1809197319174978381737031
private theorem box27686_12_gram558_checked : box27686_12_gram558.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram557_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram558_run (by decide +kernel)

private def box27686_12_gram559_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram557_right.bind (run row27686Orientation.signs 8 0x97319174978387a18193987391739731))).map Grid.toRows)
private def box27686_12_gram559_run0 : Option (Grid 12) := box27686_12_gram559_run0Rows.map Grid.ofRows
private theorem box27686_12_gram559_run0_eq : (box27686_12_gram557_right.bind (run row27686Orientation.signs 8 0x97319174978387a18193987391739731)) = box27686_12_gram559_run0 := by decide +kernel

private theorem box27686_12_gram559_run : box27686_12_gram557_right.bind (run row27686Orientation.signs 8 0x97319174978387a18193987391739731) = box27686_12_gram559_run0 :=
  box27686_12_gram559_run0_eq

def box27686_12_gram559 : Tree 12 := .close 8 0x97319174978387a18193987391739731
private theorem box27686_12_gram559_checked : box27686_12_gram559.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram557_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram559_run (by decide +kernel)

def box27686_12_gram557 : Tree 12 := .split 24 0x9174978398109174978398109174978398408493984098308473807387a187a3a34140318493437143755471a3717031 3 7 (26281139228100) box27686_12_gram558 box27686_12_gram559
private theorem box27686_12_gram557_checked : box27686_12_gram557.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram555_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram557_run box27686_12_gram557_left_eq box27686_12_gram557_right_eq box27686_12_gram558_checked box27686_12_gram559_checked

def box27686_12_gram555 : Tree 12 := .split 4 0x437575a154a1a471 1 7 (-89861023753828) box27686_12_gram556 box27686_12_gram557
private theorem box27686_12_gram555_checked : box27686_12_gram555.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram551_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram555_run box27686_12_gram555_left_eq box27686_12_gram555_right_eq box27686_12_gram556_checked box27686_12_gram557_checked

def box27686_12_gram551 : Tree 12 := .split 0 0x0 1 10 (89861023753827) box27686_12_gram552 box27686_12_gram555
private theorem box27686_12_gram551_checked : box27686_12_gram551.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram550_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram551_run box27686_12_gram551_left_eq box27686_12_gram551_right_eq box27686_12_gram552_checked box27686_12_gram555_checked

private theorem box27686_12_gram560_run : box27686_12_gram550_right.bind (run row27686Orientation.signs 0 0x0) = box27686_12_gram550_right :=
  run_from_zero row27686Orientation.signs 0 box27686_12_gram550_right

private def box27686_12_gram560_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram550_right 0 0 1 10 (89861023753827) false).map Grid.toRows)
private def box27686_12_gram560_left : Option (Grid 12) := box27686_12_gram560_leftRows.map Grid.ofRows
private theorem box27686_12_gram560_left_eq : splitChild? row27686Orientation.signs box27686_12_gram550_right 0 0 1 10 (89861023753827) false = box27686_12_gram560_left := by decide +kernel

private def box27686_12_gram560_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram550_right 0 0 1 10 (89861023753827) true).map Grid.toRows)
private def box27686_12_gram560_right : Option (Grid 12) := box27686_12_gram560_rightRows.map Grid.ofRows
private theorem box27686_12_gram560_right_eq : splitChild? row27686Orientation.signs box27686_12_gram550_right 0 0 1 10 (89861023753827) true = box27686_12_gram560_right := by decide +kernel

private theorem box27686_12_gram561_run : box27686_12_gram560_left.bind (run row27686Orientation.signs 0 0x0) = box27686_12_gram560_left :=
  run_from_zero row27686Orientation.signs 0 box27686_12_gram560_left

private def box27686_12_gram561_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram560_left 0 0 1 7 (-89861023753828) false).map Grid.toRows)
private def box27686_12_gram561_left : Option (Grid 12) := box27686_12_gram561_leftRows.map Grid.ofRows
private theorem box27686_12_gram561_left_eq : splitChild? row27686Orientation.signs box27686_12_gram560_left 0 0 1 7 (-89861023753828) false = box27686_12_gram561_left := by decide +kernel

private def box27686_12_gram561_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram560_left 0 0 1 7 (-89861023753828) true).map Grid.toRows)
private def box27686_12_gram561_right : Option (Grid 12) := box27686_12_gram561_rightRows.map Grid.ofRows
private theorem box27686_12_gram561_right_eq : splitChild? row27686Orientation.signs box27686_12_gram560_left 0 0 1 7 (-89861023753828) true = box27686_12_gram561_right := by decide +kernel

private def box27686_12_gram562_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram561_left.bind (run row27686Orientation.signs 18 0x8190981091749783807387a19871974087a3a3414031437143519741917354a1a4717031))).map Grid.toRows)
private def box27686_12_gram562_run0 : Option (Grid 12) := box27686_12_gram562_run0Rows.map Grid.ofRows
private theorem box27686_12_gram562_run0_eq : (box27686_12_gram561_left.bind (run row27686Orientation.signs 18 0x8190981091749783807387a19871974087a3a3414031437143519741917354a1a4717031)) = box27686_12_gram562_run0 := by decide +kernel

private theorem box27686_12_gram562_run : box27686_12_gram561_left.bind (run row27686Orientation.signs 18 0x8190981091749783807387a19871974087a3a3414031437143519741917354a1a4717031) = box27686_12_gram562_run0 :=
  box27686_12_gram562_run0_eq

def box27686_12_gram562 : Tree 12 := .close 18 0x8190981091749783807387a19871974087a3a3414031437143519741917354a1a4717031
private theorem box27686_12_gram562_checked : box27686_12_gram562.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram561_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram562_run (by decide +kernel)

private def box27686_12_gram563_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram561_right.bind (run row27686Orientation.signs 16 0x9810809491748493978343818471984084a7807387a187a3a4718471a3717031))).map Grid.toRows)
private def box27686_12_gram563_run0 : Option (Grid 12) := box27686_12_gram563_run0Rows.map Grid.ofRows
private theorem box27686_12_gram563_run0_eq : (box27686_12_gram561_right.bind (run row27686Orientation.signs 16 0x9810809491748493978343818471984084a7807387a187a3a4718471a3717031)) = box27686_12_gram563_run0 := by decide +kernel

private theorem box27686_12_gram563_run : box27686_12_gram561_right.bind (run row27686Orientation.signs 16 0x9810809491748493978343818471984084a7807387a187a3a4718471a3717031) = box27686_12_gram563_run0 :=
  box27686_12_gram563_run0_eq

def box27686_12_gram563 : Tree 12 := .close 16 0x9810809491748493978343818471984084a7807387a187a3a4718471a3717031
private theorem box27686_12_gram563_checked : box27686_12_gram563.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram561_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram563_run (by decide +kernel)

def box27686_12_gram561 : Tree 12 := .split 0 0x0 1 7 (-89861023753828) box27686_12_gram562 box27686_12_gram563
private theorem box27686_12_gram561_checked : box27686_12_gram561.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram560_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram561_run box27686_12_gram561_left_eq box27686_12_gram561_right_eq box27686_12_gram562_checked box27686_12_gram563_checked

private def box27686_12_gram564_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram560_right.bind (run row27686Orientation.signs 3 0x435154a1a471))).map Grid.toRows)
private def box27686_12_gram564_run0 : Option (Grid 12) := box27686_12_gram564_run0Rows.map Grid.ofRows
private theorem box27686_12_gram564_run0_eq : (box27686_12_gram560_right.bind (run row27686Orientation.signs 3 0x435154a1a471)) = box27686_12_gram564_run0 := by decide +kernel

private theorem box27686_12_gram564_run : box27686_12_gram560_right.bind (run row27686Orientation.signs 3 0x435154a1a471) = box27686_12_gram564_run0 :=
  box27686_12_gram564_run0_eq

private def box27686_12_gram564_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram564_run0 0 0 1 7 (-89861023753828) false).map Grid.toRows)
private def box27686_12_gram564_left : Option (Grid 12) := box27686_12_gram564_leftRows.map Grid.ofRows
private theorem box27686_12_gram564_left_eq : splitChild? row27686Orientation.signs box27686_12_gram564_run0 0 0 1 7 (-89861023753828) false = box27686_12_gram564_left := by decide +kernel

private def box27686_12_gram564_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram564_run0 0 0 1 7 (-89861023753828) true).map Grid.toRows)
private def box27686_12_gram564_right : Option (Grid 12) := box27686_12_gram564_rightRows.map Grid.ofRows
private theorem box27686_12_gram564_right_eq : splitChild? row27686Orientation.signs box27686_12_gram564_run0 0 0 1 7 (-89861023753828) true = box27686_12_gram564_right := by decide +kernel

private def box27686_12_gram565_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram564_left.bind (run row27686Orientation.signs 13 0x817484718490984084a78493807387a187a3a341a47143717031))).map Grid.toRows)
private def box27686_12_gram565_run0 : Option (Grid 12) := box27686_12_gram565_run0Rows.map Grid.ofRows
private theorem box27686_12_gram565_run0_eq : (box27686_12_gram564_left.bind (run row27686Orientation.signs 13 0x817484718490984084a78493807387a187a3a341a47143717031)) = box27686_12_gram565_run0 := by decide +kernel

private theorem box27686_12_gram565_run : box27686_12_gram564_left.bind (run row27686Orientation.signs 13 0x817484718490984084a78493807387a187a3a341a47143717031) = box27686_12_gram565_run0 :=
  box27686_12_gram565_run0_eq

def box27686_12_gram565 : Tree 12 := .close 13 0x817484718490984084a78493807387a187a3a341a47143717031
private theorem box27686_12_gram565_checked : box27686_12_gram565.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram564_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram565_run (by decide +kernel)

private def box27686_12_gram566_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram564_right.bind (run row27686Orientation.signs 32 0x81a77184817487a18741849081939173809184719031981084a79174978391738741849098109174978384a0984084a7807387a187a3a073a051a3414031849343714375507375a1a4717031))).map Grid.toRows)
private def box27686_12_gram566_run0 : Option (Grid 12) := box27686_12_gram566_run0Rows.map Grid.ofRows
private theorem box27686_12_gram566_run0_eq : (box27686_12_gram564_right.bind (run row27686Orientation.signs 32 0x81a77184817487a18741849081939173809184719031981084a79174978391738741849098109174978384a0984084a7807387a187a3a073a051a3414031849343714375507375a1a4717031)) = box27686_12_gram566_run0 := by decide +kernel

private def box27686_12_gram566_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram566_run0.bind (run row27686Orientation.signs 6 0x81a77184817487a187418490))).map Grid.toRows)
private def box27686_12_gram566_run32 : Option (Grid 12) := box27686_12_gram566_run32Rows.map Grid.ofRows
private theorem box27686_12_gram566_run32_eq : (box27686_12_gram566_run0.bind (run row27686Orientation.signs 6 0x81a77184817487a187418490)) = box27686_12_gram566_run32 := by decide +kernel

private theorem box27686_12_gram566_run : box27686_12_gram564_right.bind (run row27686Orientation.signs 38 0x81a77184817487a18741849081939173809184719031981084a79174978391738741849098109174978384a0984084a7807387a187a3a073a051a3414031849343714375507375a1a4717031) = box27686_12_gram566_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x81a77184817487a18741849081939173809184719031981084a79174978391738741849098109174978384a0984084a7807387a187a3a073a051a3414031849343714375507375a1a4717031 box27686_12_gram566_run0_eq (box27686_12_gram566_run32_eq)

def box27686_12_gram566 : Tree 12 := .close 38 0x81a77184817487a18741849081939173809184719031981084a79174978391738741849098109174978384a0984084a7807387a187a3a073a051a3414031849343714375507375a1a4717031
private theorem box27686_12_gram566_checked : box27686_12_gram566.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram564_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram566_run (by decide +kernel)

def box27686_12_gram564 : Tree 12 := .split 3 0x435154a1a471 1 7 (-89861023753828) box27686_12_gram565 box27686_12_gram566
private theorem box27686_12_gram564_checked : box27686_12_gram564.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram560_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram564_run box27686_12_gram564_left_eq box27686_12_gram564_right_eq box27686_12_gram565_checked box27686_12_gram566_checked

def box27686_12_gram560 : Tree 12 := .split 0 0x0 1 10 (89861023753827) box27686_12_gram561 box27686_12_gram564
private theorem box27686_12_gram560_checked : box27686_12_gram560.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram550_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram560_run box27686_12_gram560_left_eq box27686_12_gram560_right_eq box27686_12_gram561_checked box27686_12_gram564_checked

def box27686_12_gram550 : Tree 12 := .split 0 0x0 3 7 (38275011048465) box27686_12_gram551 box27686_12_gram560
private theorem box27686_12_gram550_checked : box27686_12_gram550.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram526_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram550_run box27686_12_gram550_left_eq box27686_12_gram550_right_eq box27686_12_gram551_checked box27686_12_gram560_checked

def box27686_12_gram526 : Tree 12 := .split 0 0x0 1 10 (66595385197877) box27686_12_gram527 box27686_12_gram550
theorem box27686_12_gram526_checked : box27686_12_gram526.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram525_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram526_run box27686_12_gram526_left_eq box27686_12_gram526_right_eq box27686_12_gram527_checked box27686_12_gram550_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
