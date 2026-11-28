module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box31.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box31.Bounds

/-! # Gram checks for row 27686 on coherence interval 31

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_31_gram293_run : box27686_31_gram292_left.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram292_left :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram292_left

private def box27686_31_gram293_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram292_left 0 0 3 7 (-48061712914222) false).map Grid.toRows)
private def box27686_31_gram293_left : Option (Grid 12) := box27686_31_gram293_leftRows.map Grid.ofRows
private theorem box27686_31_gram293_left_eq : splitChild? row27686Orientation.signs box27686_31_gram292_left 0 0 3 7 (-48061712914222) false = box27686_31_gram293_left := by decide +kernel

private def box27686_31_gram293_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram292_left 0 0 3 7 (-48061712914222) true).map Grid.toRows)
private def box27686_31_gram293_right : Option (Grid 12) := box27686_31_gram293_rightRows.map Grid.ofRows
private theorem box27686_31_gram293_right_eq : splitChild? row27686Orientation.signs box27686_31_gram292_left 0 0 3 7 (-48061712914222) true = box27686_31_gram293_right := by decide +kernel

private theorem box27686_31_gram294_run : box27686_31_gram293_left.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram293_left :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram293_left

private def box27686_31_gram294_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram293_left 0 0 1 7 (-97653386698534) false).map Grid.toRows)
private def box27686_31_gram294_left : Option (Grid 12) := box27686_31_gram294_leftRows.map Grid.ofRows
private theorem box27686_31_gram294_left_eq : splitChild? row27686Orientation.signs box27686_31_gram293_left 0 0 1 7 (-97653386698534) false = box27686_31_gram294_left := by decide +kernel

private def box27686_31_gram294_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram293_left 0 0 1 7 (-97653386698534) true).map Grid.toRows)
private def box27686_31_gram294_right : Option (Grid 12) := box27686_31_gram294_rightRows.map Grid.ofRows
private theorem box27686_31_gram294_right_eq : splitChild? row27686Orientation.signs box27686_31_gram293_left 0 0 1 7 (-97653386698534) true = box27686_31_gram294_right := by decide +kernel

private def box27686_31_gram295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram294_left.bind (run row27686Orientation.signs 5 0x71434371439191749731))).map Grid.toRows)
private def box27686_31_gram295_run0 : Option (Grid 12) := box27686_31_gram295_run0Rows.map Grid.ofRows
private theorem box27686_31_gram295_run0_eq : (box27686_31_gram294_left.bind (run row27686Orientation.signs 5 0x71434371439191749731)) = box27686_31_gram295_run0 := by decide +kernel

private theorem box27686_31_gram295_run : box27686_31_gram294_left.bind (run row27686Orientation.signs 5 0x71434371439191749731) = box27686_31_gram295_run0 :=
  box27686_31_gram295_run0_eq

def box27686_31_gram295 : Tree 12 := .close 5 0x71434371439191749731
private theorem box27686_31_gram295_checked : box27686_31_gram295.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram294_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram295_run (by decide +kernel)

private def box27686_31_gram296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram294_right.bind (run row27686Orientation.signs 6 0x714343717341439191749731))).map Grid.toRows)
private def box27686_31_gram296_run0 : Option (Grid 12) := box27686_31_gram296_run0Rows.map Grid.ofRows
private theorem box27686_31_gram296_run0_eq : (box27686_31_gram294_right.bind (run row27686Orientation.signs 6 0x714343717341439191749731)) = box27686_31_gram296_run0 := by decide +kernel

private theorem box27686_31_gram296_run : box27686_31_gram294_right.bind (run row27686Orientation.signs 6 0x714343717341439191749731) = box27686_31_gram296_run0 :=
  box27686_31_gram296_run0_eq

def box27686_31_gram296 : Tree 12 := .close 6 0x714343717341439191749731
private theorem box27686_31_gram296_checked : box27686_31_gram296.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram294_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram296_run (by decide +kernel)

def box27686_31_gram294 : Tree 12 := .split 0 0x0 1 7 (-97653386698534) box27686_31_gram295 box27686_31_gram296
private theorem box27686_31_gram294_checked : box27686_31_gram294.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram293_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram294_run box27686_31_gram294_left_eq box27686_31_gram294_right_eq box27686_31_gram295_checked box27686_31_gram296_checked

private theorem box27686_31_gram297_run : box27686_31_gram293_right.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram293_right :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram293_right

private def box27686_31_gram297_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram293_right 0 0 1 7 (-97653386698534) false).map Grid.toRows)
private def box27686_31_gram297_left : Option (Grid 12) := box27686_31_gram297_leftRows.map Grid.ofRows
private theorem box27686_31_gram297_left_eq : splitChild? row27686Orientation.signs box27686_31_gram293_right 0 0 1 7 (-97653386698534) false = box27686_31_gram297_left := by decide +kernel

private def box27686_31_gram297_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram293_right 0 0 1 7 (-97653386698534) true).map Grid.toRows)
private def box27686_31_gram297_right : Option (Grid 12) := box27686_31_gram297_rightRows.map Grid.ofRows
private theorem box27686_31_gram297_right_eq : splitChild? row27686Orientation.signs box27686_31_gram293_right 0 0 1 7 (-97653386698534) true = box27686_31_gram297_right := by decide +kernel

private def box27686_31_gram298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram297_left.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_31_gram298_run0 : Option (Grid 12) := box27686_31_gram298_run0Rows.map Grid.ofRows
private theorem box27686_31_gram298_run0_eq : (box27686_31_gram297_left.bind (run row27686Orientation.signs 1 0x7031)) = box27686_31_gram298_run0 := by decide +kernel

private theorem box27686_31_gram298_run : box27686_31_gram297_left.bind (run row27686Orientation.signs 1 0x7031) = box27686_31_gram298_run0 :=
  box27686_31_gram298_run0_eq

private def box27686_31_gram298_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram298_run0 0 0 1 10 (52835198318171) false).map Grid.toRows)
private def box27686_31_gram298_left : Option (Grid 12) := box27686_31_gram298_leftRows.map Grid.ofRows
private theorem box27686_31_gram298_left_eq : splitChild? row27686Orientation.signs box27686_31_gram298_run0 0 0 1 10 (52835198318171) false = box27686_31_gram298_left := by decide +kernel

private def box27686_31_gram298_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram298_run0 0 0 1 10 (52835198318171) true).map Grid.toRows)
private def box27686_31_gram298_right : Option (Grid 12) := box27686_31_gram298_rightRows.map Grid.ofRows
private theorem box27686_31_gram298_right_eq : splitChild? row27686Orientation.signs box27686_31_gram298_run0 0 0 1 10 (52835198318171) true = box27686_31_gram298_right := by decide +kernel

private def box27686_31_gram299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram298_left.bind (run row27686Orientation.signs 13 0x81748493981091434371438184a78173807387a187a3a471a371))).map Grid.toRows)
private def box27686_31_gram299_run0 : Option (Grid 12) := box27686_31_gram299_run0Rows.map Grid.ofRows
private theorem box27686_31_gram299_run0_eq : (box27686_31_gram298_left.bind (run row27686Orientation.signs 13 0x81748493981091434371438184a78173807387a187a3a471a371)) = box27686_31_gram299_run0 := by decide +kernel

private theorem box27686_31_gram299_run : box27686_31_gram298_left.bind (run row27686Orientation.signs 13 0x81748493981091434371438184a78173807387a187a3a471a371) = box27686_31_gram299_run0 :=
  box27686_31_gram299_run0_eq

def box27686_31_gram299 : Tree 12 := .close 13 0x81748493981091434371438184a78173807387a187a3a471a371
private theorem box27686_31_gram299_checked : box27686_31_gram299.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram298_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram299_run (by decide +kernel)

private def box27686_31_gram300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram298_right.bind (run row27686Orientation.signs 17 0x8174849387a198719741914081734031914387a14371437587a375a154a1a471a371))).map Grid.toRows)
private def box27686_31_gram300_run0 : Option (Grid 12) := box27686_31_gram300_run0Rows.map Grid.ofRows
private theorem box27686_31_gram300_run0_eq : (box27686_31_gram298_right.bind (run row27686Orientation.signs 17 0x8174849387a198719741914081734031914387a14371437587a375a154a1a471a371)) = box27686_31_gram300_run0 := by decide +kernel

private theorem box27686_31_gram300_run : box27686_31_gram298_right.bind (run row27686Orientation.signs 17 0x8174849387a198719741914081734031914387a14371437587a375a154a1a471a371) = box27686_31_gram300_run0 :=
  box27686_31_gram300_run0_eq

def box27686_31_gram300 : Tree 12 := .close 17 0x8174849387a198719741914081734031914387a14371437587a375a154a1a471a371
private theorem box27686_31_gram300_checked : box27686_31_gram300.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram298_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram300_run (by decide +kernel)

def box27686_31_gram298 : Tree 12 := .split 1 0x7031 1 10 (52835198318171) box27686_31_gram299 box27686_31_gram300
private theorem box27686_31_gram298_checked : box27686_31_gram298.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram297_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram298_run box27686_31_gram298_left_eq box27686_31_gram298_right_eq box27686_31_gram299_checked box27686_31_gram300_checked

private def box27686_31_gram301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram297_right.bind (run row27686Orientation.signs 11 0x817387a1817387a184a7817387a187a3a471a3717031))).map Grid.toRows)
private def box27686_31_gram301_run0 : Option (Grid 12) := box27686_31_gram301_run0Rows.map Grid.ofRows
private theorem box27686_31_gram301_run0_eq : (box27686_31_gram297_right.bind (run row27686Orientation.signs 11 0x817387a1817387a184a7817387a187a3a471a3717031)) = box27686_31_gram301_run0 := by decide +kernel

private theorem box27686_31_gram301_run : box27686_31_gram297_right.bind (run row27686Orientation.signs 11 0x817387a1817387a184a7817387a187a3a471a3717031) = box27686_31_gram301_run0 :=
  box27686_31_gram301_run0_eq

private def box27686_31_gram301_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram301_run0 0 0 1 10 (52835198318171) false).map Grid.toRows)
private def box27686_31_gram301_left : Option (Grid 12) := box27686_31_gram301_leftRows.map Grid.ofRows
private theorem box27686_31_gram301_left_eq : splitChild? row27686Orientation.signs box27686_31_gram301_run0 0 0 1 10 (52835198318171) false = box27686_31_gram301_left := by decide +kernel

private def box27686_31_gram301_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram301_run0 0 0 1 10 (52835198318171) true).map Grid.toRows)
private def box27686_31_gram301_right : Option (Grid 12) := box27686_31_gram301_rightRows.map Grid.ofRows
private theorem box27686_31_gram301_right_eq : splitChild? row27686Orientation.signs box27686_31_gram301_run0 0 0 1 10 (52835198318171) true = box27686_31_gram301_right := by decide +kernel

private def box27686_31_gram302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram301_left.bind (run row27686Orientation.signs 16 0x8174849387a143717184817484939840981080739143437143818471817387a1))).map Grid.toRows)
private def box27686_31_gram302_run0 : Option (Grid 12) := box27686_31_gram302_run0Rows.map Grid.ofRows
private theorem box27686_31_gram302_run0_eq : (box27686_31_gram301_left.bind (run row27686Orientation.signs 16 0x8174849387a143717184817484939840981080739143437143818471817387a1)) = box27686_31_gram302_run0 := by decide +kernel

private theorem box27686_31_gram302_run : box27686_31_gram301_left.bind (run row27686Orientation.signs 16 0x8174849387a143717184817484939840981080739143437143818471817387a1) = box27686_31_gram302_run0 :=
  box27686_31_gram302_run0_eq

def box27686_31_gram302 : Tree 12 := .close 16 0x8174849387a143717184817484939840981080739143437143818471817387a1
private theorem box27686_31_gram302_checked : box27686_31_gram302.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram301_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram302_run (by decide +kernel)

private def box27686_31_gram303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram301_right.bind (run row27686Orientation.signs 32 0xa871874171a881a771848174849387a14371874171848174849387a18471437171848174849387a18471437171848174849387a18471984098108173914387a18471437143758173807387a15371817387a175a154a1))).map Grid.toRows)
private def box27686_31_gram303_run0 : Option (Grid 12) := box27686_31_gram303_run0Rows.map Grid.ofRows
private theorem box27686_31_gram303_run0_eq : (box27686_31_gram301_right.bind (run row27686Orientation.signs 32 0xa871874171a881a771848174849387a14371874171848174849387a18471437171848174849387a18471437171848174849387a18471984098108173914387a18471437143758173807387a15371817387a175a154a1)) = box27686_31_gram303_run0 := by decide +kernel

private def box27686_31_gram303_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram303_run0.bind (run row27686Orientation.signs 11 0xa871874171a881a771848174849387a1437187417184))).map Grid.toRows)
private def box27686_31_gram303_run32 : Option (Grid 12) := box27686_31_gram303_run32Rows.map Grid.ofRows
private theorem box27686_31_gram303_run32_eq : (box27686_31_gram303_run0.bind (run row27686Orientation.signs 11 0xa871874171a881a771848174849387a1437187417184)) = box27686_31_gram303_run32 := by decide +kernel

private theorem box27686_31_gram303_run : box27686_31_gram301_right.bind (run row27686Orientation.signs 43 0xa871874171a881a771848174849387a14371874171848174849387a18471437171848174849387a18471437171848174849387a18471984098108173914387a18471437143758173807387a15371817387a175a154a1) = box27686_31_gram303_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0xa871874171a881a771848174849387a14371874171848174849387a18471437171848174849387a18471437171848174849387a18471984098108173914387a18471437143758173807387a15371817387a175a154a1 box27686_31_gram303_run0_eq (box27686_31_gram303_run32_eq)

def box27686_31_gram303 : Tree 12 := .close 43 0xa871874171a881a771848174849387a14371874171848174849387a18471437171848174849387a18471437171848174849387a18471984098108173914387a18471437143758173807387a15371817387a175a154a1
private theorem box27686_31_gram303_checked : box27686_31_gram303.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram301_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram303_run (by decide +kernel)

def box27686_31_gram301 : Tree 12 := .split 11 0x817387a1817387a184a7817387a187a3a471a3717031 1 10 (52835198318171) box27686_31_gram302 box27686_31_gram303
private theorem box27686_31_gram301_checked : box27686_31_gram301.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram297_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram301_run box27686_31_gram301_left_eq box27686_31_gram301_right_eq box27686_31_gram302_checked box27686_31_gram303_checked

def box27686_31_gram297 : Tree 12 := .split 0 0x0 1 7 (-97653386698534) box27686_31_gram298 box27686_31_gram301
private theorem box27686_31_gram297_checked : box27686_31_gram297.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram293_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram297_run box27686_31_gram297_left_eq box27686_31_gram297_right_eq box27686_31_gram298_checked box27686_31_gram301_checked

def box27686_31_gram293 : Tree 12 := .split 0 0x0 3 7 (-48061712914222) box27686_31_gram294 box27686_31_gram297
theorem box27686_31_gram293_checked : box27686_31_gram293.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram292_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram293_run box27686_31_gram293_left_eq box27686_31_gram293_right_eq box27686_31_gram294_checked box27686_31_gram297_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
