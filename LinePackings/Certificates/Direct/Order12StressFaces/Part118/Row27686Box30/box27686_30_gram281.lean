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
private theorem box27686_30_gram281_run : box27686_30_gram280_left.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram280_left :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram280_left

private def box27686_30_gram281_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram280_left 0 0 3 7 (-48581038289651) false).map Grid.toRows)
private def box27686_30_gram281_left : Option (Grid 12) := box27686_30_gram281_leftRows.map Grid.ofRows
private theorem box27686_30_gram281_left_eq : splitChild? row27686Orientation.signs box27686_30_gram280_left 0 0 3 7 (-48581038289651) false = box27686_30_gram281_left := by decide +kernel

private def box27686_30_gram281_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram280_left 0 0 3 7 (-48581038289651) true).map Grid.toRows)
private def box27686_30_gram281_right : Option (Grid 12) := box27686_30_gram281_rightRows.map Grid.ofRows
private theorem box27686_30_gram281_right_eq : splitChild? row27686Orientation.signs box27686_30_gram280_left 0 0 3 7 (-48581038289651) true = box27686_30_gram281_right := by decide +kernel

private theorem box27686_30_gram282_run : box27686_30_gram281_left.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram281_left :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram281_left

private def box27686_30_gram282_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram281_left 0 0 1 7 (-97240534856991) false).map Grid.toRows)
private def box27686_30_gram282_left : Option (Grid 12) := box27686_30_gram282_leftRows.map Grid.ofRows
private theorem box27686_30_gram282_left_eq : splitChild? row27686Orientation.signs box27686_30_gram281_left 0 0 1 7 (-97240534856991) false = box27686_30_gram282_left := by decide +kernel

private def box27686_30_gram282_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram281_left 0 0 1 7 (-97240534856991) true).map Grid.toRows)
private def box27686_30_gram282_right : Option (Grid 12) := box27686_30_gram282_rightRows.map Grid.ofRows
private theorem box27686_30_gram282_right_eq : splitChild? row27686Orientation.signs box27686_30_gram281_left 0 0 1 7 (-97240534856991) true = box27686_30_gram282_right := by decide +kernel

private def box27686_30_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram282_left.bind (run row27686Orientation.signs 4 0x7341439191749731))).map Grid.toRows)
private def box27686_30_gram283_run0 : Option (Grid 12) := box27686_30_gram283_run0Rows.map Grid.ofRows
private theorem box27686_30_gram283_run0_eq : (box27686_30_gram282_left.bind (run row27686Orientation.signs 4 0x7341439191749731)) = box27686_30_gram283_run0 := by decide +kernel

private theorem box27686_30_gram283_run : box27686_30_gram282_left.bind (run row27686Orientation.signs 4 0x7341439191749731) = box27686_30_gram283_run0 :=
  box27686_30_gram283_run0_eq

def box27686_30_gram283 : Tree 12 := .close 4 0x7341439191749731
private theorem box27686_30_gram283_checked : box27686_30_gram283.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram282_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram283_run (by decide +kernel)

private def box27686_30_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram282_right.bind (run row27686Orientation.signs 6 0x714343717341439191749731))).map Grid.toRows)
private def box27686_30_gram284_run0 : Option (Grid 12) := box27686_30_gram284_run0Rows.map Grid.ofRows
private theorem box27686_30_gram284_run0_eq : (box27686_30_gram282_right.bind (run row27686Orientation.signs 6 0x714343717341439191749731)) = box27686_30_gram284_run0 := by decide +kernel

private theorem box27686_30_gram284_run : box27686_30_gram282_right.bind (run row27686Orientation.signs 6 0x714343717341439191749731) = box27686_30_gram284_run0 :=
  box27686_30_gram284_run0_eq

def box27686_30_gram284 : Tree 12 := .close 6 0x714343717341439191749731
private theorem box27686_30_gram284_checked : box27686_30_gram284.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram282_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram284_run (by decide +kernel)

def box27686_30_gram282 : Tree 12 := .split 0 0x0 1 7 (-97240534856991) box27686_30_gram283 box27686_30_gram284
private theorem box27686_30_gram282_checked : box27686_30_gram282.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram281_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram282_run box27686_30_gram282_left_eq box27686_30_gram282_right_eq box27686_30_gram283_checked box27686_30_gram284_checked

private theorem box27686_30_gram285_run : box27686_30_gram281_right.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram281_right :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram281_right

private def box27686_30_gram285_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram281_right 0 0 1 7 (-97240534856991) false).map Grid.toRows)
private def box27686_30_gram285_left : Option (Grid 12) := box27686_30_gram285_leftRows.map Grid.ofRows
private theorem box27686_30_gram285_left_eq : splitChild? row27686Orientation.signs box27686_30_gram281_right 0 0 1 7 (-97240534856991) false = box27686_30_gram285_left := by decide +kernel

private def box27686_30_gram285_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram281_right 0 0 1 7 (-97240534856991) true).map Grid.toRows)
private def box27686_30_gram285_right : Option (Grid 12) := box27686_30_gram285_rightRows.map Grid.ofRows
private theorem box27686_30_gram285_right_eq : splitChild? row27686Orientation.signs box27686_30_gram281_right 0 0 1 7 (-97240534856991) true = box27686_30_gram285_right := by decide +kernel

private def box27686_30_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram285_left.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_30_gram286_run0 : Option (Grid 12) := box27686_30_gram286_run0Rows.map Grid.ofRows
private theorem box27686_30_gram286_run0_eq : (box27686_30_gram285_left.bind (run row27686Orientation.signs 1 0x7031)) = box27686_30_gram286_run0 := by decide +kernel

private theorem box27686_30_gram286_run : box27686_30_gram285_left.bind (run row27686Orientation.signs 1 0x7031) = box27686_30_gram286_run0 :=
  box27686_30_gram286_run0_eq

private def box27686_30_gram286_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram286_run0 0 0 1 10 (52331092921398) false).map Grid.toRows)
private def box27686_30_gram286_left : Option (Grid 12) := box27686_30_gram286_leftRows.map Grid.ofRows
private theorem box27686_30_gram286_left_eq : splitChild? row27686Orientation.signs box27686_30_gram286_run0 0 0 1 10 (52331092921398) false = box27686_30_gram286_left := by decide +kernel

private def box27686_30_gram286_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram286_run0 0 0 1 10 (52331092921398) true).map Grid.toRows)
private def box27686_30_gram286_right : Option (Grid 12) := box27686_30_gram286_rightRows.map Grid.ofRows
private theorem box27686_30_gram286_right_eq : splitChild? row27686Orientation.signs box27686_30_gram286_run0 0 0 1 10 (52331092921398) true = box27686_30_gram286_right := by decide +kernel

private def box27686_30_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram286_left.bind (run row27686Orientation.signs 13 0x817484939810807391434371438184a7817387a187a3a471a371))).map Grid.toRows)
private def box27686_30_gram287_run0 : Option (Grid 12) := box27686_30_gram287_run0Rows.map Grid.ofRows
private theorem box27686_30_gram287_run0_eq : (box27686_30_gram286_left.bind (run row27686Orientation.signs 13 0x817484939810807391434371438184a7817387a187a3a471a371)) = box27686_30_gram287_run0 := by decide +kernel

private theorem box27686_30_gram287_run : box27686_30_gram286_left.bind (run row27686Orientation.signs 13 0x817484939810807391434371438184a7817387a187a3a471a371) = box27686_30_gram287_run0 :=
  box27686_30_gram287_run0_eq

def box27686_30_gram287 : Tree 12 := .close 13 0x817484939810807391434371438184a7817387a187a3a471a371
private theorem box27686_30_gram287_checked : box27686_30_gram287.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram286_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram287_run (by decide +kernel)

private def box27686_30_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram286_right.bind (run row27686Orientation.signs 20 0xa871874171848174849387a184a19871974184a78173914387a14371437587a375a154a1a471a371))).map Grid.toRows)
private def box27686_30_gram288_run0 : Option (Grid 12) := box27686_30_gram288_run0Rows.map Grid.ofRows
private theorem box27686_30_gram288_run0_eq : (box27686_30_gram286_right.bind (run row27686Orientation.signs 20 0xa871874171848174849387a184a19871974184a78173914387a14371437587a375a154a1a471a371)) = box27686_30_gram288_run0 := by decide +kernel

private theorem box27686_30_gram288_run : box27686_30_gram286_right.bind (run row27686Orientation.signs 20 0xa871874171848174849387a184a19871974184a78173914387a14371437587a375a154a1a471a371) = box27686_30_gram288_run0 :=
  box27686_30_gram288_run0_eq

def box27686_30_gram288 : Tree 12 := .close 20 0xa871874171848174849387a184a19871974184a78173914387a14371437587a375a154a1a471a371
private theorem box27686_30_gram288_checked : box27686_30_gram288.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram286_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram288_run (by decide +kernel)

def box27686_30_gram286 : Tree 12 := .split 1 0x7031 1 10 (52331092921398) box27686_30_gram287 box27686_30_gram288
private theorem box27686_30_gram286_checked : box27686_30_gram286.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram285_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram286_run box27686_30_gram286_left_eq box27686_30_gram286_right_eq box27686_30_gram287_checked box27686_30_gram288_checked

private def box27686_30_gram289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram285_right.bind (run row27686Orientation.signs 7 0x84a7817387a187a3a471a3717031))).map Grid.toRows)
private def box27686_30_gram289_run0 : Option (Grid 12) := box27686_30_gram289_run0Rows.map Grid.ofRows
private theorem box27686_30_gram289_run0_eq : (box27686_30_gram285_right.bind (run row27686Orientation.signs 7 0x84a7817387a187a3a471a3717031)) = box27686_30_gram289_run0 := by decide +kernel

private theorem box27686_30_gram289_run : box27686_30_gram285_right.bind (run row27686Orientation.signs 7 0x84a7817387a187a3a471a3717031) = box27686_30_gram289_run0 :=
  box27686_30_gram289_run0_eq

private def box27686_30_gram289_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram289_run0 0 0 1 10 (52331092921398) false).map Grid.toRows)
private def box27686_30_gram289_left : Option (Grid 12) := box27686_30_gram289_leftRows.map Grid.ofRows
private theorem box27686_30_gram289_left_eq : splitChild? row27686Orientation.signs box27686_30_gram289_run0 0 0 1 10 (52331092921398) false = box27686_30_gram289_left := by decide +kernel

private def box27686_30_gram289_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram289_run0 0 0 1 10 (52331092921398) true).map Grid.toRows)
private def box27686_30_gram289_right : Option (Grid 12) := box27686_30_gram289_rightRows.map Grid.ofRows
private theorem box27686_30_gram289_right_eq : splitChild? row27686Orientation.signs box27686_30_gram289_run0 0 0 1 10 (52331092921398) true = box27686_30_gram289_right := by decide +kernel

private def box27686_30_gram290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram289_left.bind (run row27686Orientation.signs 15 0x87a187417184817484939840981080739143437187a143818471817387a1))).map Grid.toRows)
private def box27686_30_gram290_run0 : Option (Grid 12) := box27686_30_gram290_run0Rows.map Grid.ofRows
private theorem box27686_30_gram290_run0_eq : (box27686_30_gram289_left.bind (run row27686Orientation.signs 15 0x87a187417184817484939840981080739143437187a143818471817387a1)) = box27686_30_gram290_run0 := by decide +kernel

private theorem box27686_30_gram290_run : box27686_30_gram289_left.bind (run row27686Orientation.signs 15 0x87a187417184817484939840981080739143437187a143818471817387a1) = box27686_30_gram290_run0 :=
  box27686_30_gram290_run0_eq

def box27686_30_gram290 : Tree 12 := .close 15 0x87a187417184817484939840981080739143437187a143818471817387a1
private theorem box27686_30_gram290_checked : box27686_30_gram290.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram289_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram290_run (by decide +kernel)

private def box27686_30_gram291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram289_right.bind (run row27686Orientation.signs 32 0x81a771848174849387a184714371874171848174849387a18471437171848174849387a19840981081738073914387a1847143714375817387a175a154a1a471))).map Grid.toRows)
private def box27686_30_gram291_run0 : Option (Grid 12) := box27686_30_gram291_run0Rows.map Grid.ofRows
private theorem box27686_30_gram291_run0_eq : (box27686_30_gram289_right.bind (run row27686Orientation.signs 32 0x81a771848174849387a184714371874171848174849387a18471437171848174849387a19840981081738073914387a1847143714375817387a175a154a1a471)) = box27686_30_gram291_run0 := by decide +kernel

private theorem box27686_30_gram291_run : box27686_30_gram289_right.bind (run row27686Orientation.signs 32 0x81a771848174849387a184714371874171848174849387a18471437171848174849387a19840981081738073914387a1847143714375817387a175a154a1a471) = box27686_30_gram291_run0 :=
  box27686_30_gram291_run0_eq

def box27686_30_gram291 : Tree 12 := .close 32 0x81a771848174849387a184714371874171848174849387a18471437171848174849387a19840981081738073914387a1847143714375817387a175a154a1a471
private theorem box27686_30_gram291_checked : box27686_30_gram291.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram289_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram291_run (by decide +kernel)

def box27686_30_gram289 : Tree 12 := .split 7 0x84a7817387a187a3a471a3717031 1 10 (52331092921398) box27686_30_gram290 box27686_30_gram291
private theorem box27686_30_gram289_checked : box27686_30_gram289.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram285_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram289_run box27686_30_gram289_left_eq box27686_30_gram289_right_eq box27686_30_gram290_checked box27686_30_gram291_checked

def box27686_30_gram285 : Tree 12 := .split 0 0x0 1 7 (-97240534856991) box27686_30_gram286 box27686_30_gram289
private theorem box27686_30_gram285_checked : box27686_30_gram285.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram281_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram285_run box27686_30_gram285_left_eq box27686_30_gram285_right_eq box27686_30_gram286_checked box27686_30_gram289_checked

def box27686_30_gram281 : Tree 12 := .split 0 0x0 3 7 (-48581038289651) box27686_30_gram282 box27686_30_gram285
theorem box27686_30_gram281_checked : box27686_30_gram281.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram280_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram281_run box27686_30_gram281_left_eq box27686_30_gram281_right_eq box27686_30_gram282_checked box27686_30_gram285_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
