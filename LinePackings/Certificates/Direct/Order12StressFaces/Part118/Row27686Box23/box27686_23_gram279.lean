module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box23.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box23.Bounds

/-! # Gram checks for row 27686 on coherence interval 23

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_23_gram279_run : box27686_23_gram278_left.bind (run row27686Orientation.signs 0 0x0) = box27686_23_gram278_left :=
  run_from_zero row27686Orientation.signs 0 box27686_23_gram278_left

private def box27686_23_gram279_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram278_left 0 0 1 7 (-71586646132274) false).map Grid.toRows)
private def box27686_23_gram279_left : Option (Grid 12) := box27686_23_gram279_leftRows.map Grid.ofRows
private theorem box27686_23_gram279_left_eq : splitChild? row27686Orientation.signs box27686_23_gram278_left 0 0 1 7 (-71586646132274) false = box27686_23_gram279_left := by decide +kernel

private def box27686_23_gram279_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram278_left 0 0 1 7 (-71586646132274) true).map Grid.toRows)
private def box27686_23_gram279_right : Option (Grid 12) := box27686_23_gram279_rightRows.map Grid.ofRows
private theorem box27686_23_gram279_right_eq : splitChild? row27686Orientation.signs box27686_23_gram278_left 0 0 1 7 (-71586646132274) true = box27686_23_gram279_right := by decide +kernel

private theorem box27686_23_gram280_run : box27686_23_gram279_left.bind (run row27686Orientation.signs 0 0x0) = box27686_23_gram279_left :=
  run_from_zero row27686Orientation.signs 0 box27686_23_gram279_left

private def box27686_23_gram280_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram279_left 0 0 1 10 (71586646132273) false).map Grid.toRows)
private def box27686_23_gram280_left : Option (Grid 12) := box27686_23_gram280_leftRows.map Grid.ofRows
private theorem box27686_23_gram280_left_eq : splitChild? row27686Orientation.signs box27686_23_gram279_left 0 0 1 10 (71586646132273) false = box27686_23_gram280_left := by decide +kernel

private def box27686_23_gram280_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram279_left 0 0 1 10 (71586646132273) true).map Grid.toRows)
private def box27686_23_gram280_right : Option (Grid 12) := box27686_23_gram280_rightRows.map Grid.ofRows
private theorem box27686_23_gram280_right_eq : splitChild? row27686Orientation.signs box27686_23_gram279_left 0 0 1 10 (71586646132273) true = box27686_23_gram280_right := by decide +kernel

private theorem box27686_23_gram281_run : box27686_23_gram280_left.bind (run row27686Orientation.signs 0 0x0) = box27686_23_gram280_left :=
  run_from_zero row27686Orientation.signs 0 box27686_23_gram280_left

private def box27686_23_gram281_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram280_left 0 0 3 7 (-52174765499981) false).map Grid.toRows)
private def box27686_23_gram281_left : Option (Grid 12) := box27686_23_gram281_leftRows.map Grid.ofRows
private theorem box27686_23_gram281_left_eq : splitChild? row27686Orientation.signs box27686_23_gram280_left 0 0 3 7 (-52174765499981) false = box27686_23_gram281_left := by decide +kernel

private def box27686_23_gram281_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram280_left 0 0 3 7 (-52174765499981) true).map Grid.toRows)
private def box27686_23_gram281_right : Option (Grid 12) := box27686_23_gram281_rightRows.map Grid.ofRows
private theorem box27686_23_gram281_right_eq : splitChild? row27686Orientation.signs box27686_23_gram280_left 0 0 3 7 (-52174765499981) true = box27686_23_gram281_right := by decide +kernel

private def box27686_23_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram281_left.bind (run row27686Orientation.signs 3 0x439191749731))).map Grid.toRows)
private def box27686_23_gram282_run0 : Option (Grid 12) := box27686_23_gram282_run0Rows.map Grid.ofRows
private theorem box27686_23_gram282_run0_eq : (box27686_23_gram281_left.bind (run row27686Orientation.signs 3 0x439191749731)) = box27686_23_gram282_run0 := by decide +kernel

private theorem box27686_23_gram282_run : box27686_23_gram281_left.bind (run row27686Orientation.signs 3 0x439191749731) = box27686_23_gram282_run0 :=
  box27686_23_gram282_run0_eq

private def box27686_23_gram282_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram282_run0 0 0 1 7 (-94359057447180) false).map Grid.toRows)
private def box27686_23_gram282_left : Option (Grid 12) := box27686_23_gram282_leftRows.map Grid.ofRows
private theorem box27686_23_gram282_left_eq : splitChild? row27686Orientation.signs box27686_23_gram282_run0 0 0 1 7 (-94359057447180) false = box27686_23_gram282_left := by decide +kernel

private def box27686_23_gram282_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram282_run0 0 0 1 7 (-94359057447180) true).map Grid.toRows)
private def box27686_23_gram282_right : Option (Grid 12) := box27686_23_gram282_rightRows.map Grid.ofRows
private theorem box27686_23_gram282_right_eq : splitChild? row27686Orientation.signs box27686_23_gram282_run0 0 0 1 7 (-94359057447180) true = box27686_23_gram282_right := by decide +kernel

private def box27686_23_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram282_left.bind (run row27686Orientation.signs 1 0x7341))).map Grid.toRows)
private def box27686_23_gram283_run0 : Option (Grid 12) := box27686_23_gram283_run0Rows.map Grid.ofRows
private theorem box27686_23_gram283_run0_eq : (box27686_23_gram282_left.bind (run row27686Orientation.signs 1 0x7341)) = box27686_23_gram283_run0 := by decide +kernel

private theorem box27686_23_gram283_run : box27686_23_gram282_left.bind (run row27686Orientation.signs 1 0x7341) = box27686_23_gram283_run0 :=
  box27686_23_gram283_run0_eq

def box27686_23_gram283 : Tree 12 := .close 1 0x7341
private theorem box27686_23_gram283_checked : box27686_23_gram283.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram282_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram283_run (by decide +kernel)

private def box27686_23_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram282_right.bind (run row27686Orientation.signs 8 0x734143a7a38787a1a471a37173418731))).map Grid.toRows)
private def box27686_23_gram284_run0 : Option (Grid 12) := box27686_23_gram284_run0Rows.map Grid.ofRows
private theorem box27686_23_gram284_run0_eq : (box27686_23_gram282_right.bind (run row27686Orientation.signs 8 0x734143a7a38787a1a471a37173418731)) = box27686_23_gram284_run0 := by decide +kernel

private theorem box27686_23_gram284_run : box27686_23_gram282_right.bind (run row27686Orientation.signs 8 0x734143a7a38787a1a471a37173418731) = box27686_23_gram284_run0 :=
  box27686_23_gram284_run0_eq

def box27686_23_gram284 : Tree 12 := .close 8 0x734143a7a38787a1a471a37173418731
private theorem box27686_23_gram284_checked : box27686_23_gram284.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram282_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram284_run (by decide +kernel)

def box27686_23_gram282 : Tree 12 := .split 3 0x439191749731 1 7 (-94359057447180) box27686_23_gram283 box27686_23_gram284
private theorem box27686_23_gram282_checked : box27686_23_gram282.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram281_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram282_run box27686_23_gram282_left_eq box27686_23_gram282_right_eq box27686_23_gram283_checked box27686_23_gram284_checked

private theorem box27686_23_gram285_run : box27686_23_gram281_right.bind (run row27686Orientation.signs 0 0x0) = box27686_23_gram281_right :=
  run_from_zero row27686Orientation.signs 0 box27686_23_gram281_right

private def box27686_23_gram285_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram281_right 0 0 1 7 (-94359057447180) false).map Grid.toRows)
private def box27686_23_gram285_left : Option (Grid 12) := box27686_23_gram285_leftRows.map Grid.ofRows
private theorem box27686_23_gram285_left_eq : splitChild? row27686Orientation.signs box27686_23_gram281_right 0 0 1 7 (-94359057447180) false = box27686_23_gram285_left := by decide +kernel

private def box27686_23_gram285_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram281_right 0 0 1 7 (-94359057447180) true).map Grid.toRows)
private def box27686_23_gram285_right : Option (Grid 12) := box27686_23_gram285_rightRows.map Grid.ofRows
private theorem box27686_23_gram285_right_eq : splitChild? row27686Orientation.signs box27686_23_gram281_right 0 0 1 7 (-94359057447180) true = box27686_23_gram285_right := by decide +kernel

private def box27686_23_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram285_left.bind (run row27686Orientation.signs 5 0x917487a3a37197317031))).map Grid.toRows)
private def box27686_23_gram286_run0 : Option (Grid 12) := box27686_23_gram286_run0Rows.map Grid.ofRows
private theorem box27686_23_gram286_run0_eq : (box27686_23_gram285_left.bind (run row27686Orientation.signs 5 0x917487a3a37197317031)) = box27686_23_gram286_run0 := by decide +kernel

private theorem box27686_23_gram286_run : box27686_23_gram285_left.bind (run row27686Orientation.signs 5 0x917487a3a37197317031) = box27686_23_gram286_run0 :=
  box27686_23_gram286_run0_eq

private def box27686_23_gram286_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram286_run0 0 0 1 10 (48814234817367) false).map Grid.toRows)
private def box27686_23_gram286_left : Option (Grid 12) := box27686_23_gram286_leftRows.map Grid.ofRows
private theorem box27686_23_gram286_left_eq : splitChild? row27686Orientation.signs box27686_23_gram286_run0 0 0 1 10 (48814234817367) false = box27686_23_gram286_left := by decide +kernel

private def box27686_23_gram286_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram286_run0 0 0 1 10 (48814234817367) true).map Grid.toRows)
private def box27686_23_gram286_right : Option (Grid 12) := box27686_23_gram286_rightRows.map Grid.ofRows
private theorem box27686_23_gram286_right_eq : splitChild? row27686Orientation.signs box27686_23_gram286_run0 0 0 1 10 (48814234817367) true = box27686_23_gram286_right := by decide +kernel

private def box27686_23_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram286_left.bind (run row27686Orientation.signs 22 0x90749783908380739843809143719741734198109174978387a184a14381987084a78173807387a1a4719741))).map Grid.toRows)
private def box27686_23_gram287_run0 : Option (Grid 12) := box27686_23_gram287_run0Rows.map Grid.ofRows
private theorem box27686_23_gram287_run0_eq : (box27686_23_gram286_left.bind (run row27686Orientation.signs 22 0x90749783908380739843809143719741734198109174978387a184a14381987084a78173807387a1a4719741)) = box27686_23_gram287_run0 := by decide +kernel

private theorem box27686_23_gram287_run : box27686_23_gram286_left.bind (run row27686Orientation.signs 22 0x90749783908380739843809143719741734198109174978387a184a14381987084a78173807387a1a4719741) = box27686_23_gram287_run0 :=
  box27686_23_gram287_run0_eq

def box27686_23_gram287 : Tree 12 := .close 22 0x90749783908380739843809143719741734198109174978387a184a14381987084a78173807387a1a4719741
private theorem box27686_23_gram287_checked : box27686_23_gram287.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram286_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram287_run (by decide +kernel)

private def box27686_23_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram286_right.bind (run row27686Orientation.signs 18 0x9074978387a197414031981081738073914387a143717341437587a375a154a1a471a371))).map Grid.toRows)
private def box27686_23_gram288_run0 : Option (Grid 12) := box27686_23_gram288_run0Rows.map Grid.ofRows
private theorem box27686_23_gram288_run0_eq : (box27686_23_gram286_right.bind (run row27686Orientation.signs 18 0x9074978387a197414031981081738073914387a143717341437587a375a154a1a471a371)) = box27686_23_gram288_run0 := by decide +kernel

private theorem box27686_23_gram288_run : box27686_23_gram286_right.bind (run row27686Orientation.signs 18 0x9074978387a197414031981081738073914387a143717341437587a375a154a1a471a371) = box27686_23_gram288_run0 :=
  box27686_23_gram288_run0_eq

def box27686_23_gram288 : Tree 12 := .close 18 0x9074978387a197414031981081738073914387a143717341437587a375a154a1a471a371
private theorem box27686_23_gram288_checked : box27686_23_gram288.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram286_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram288_run (by decide +kernel)

def box27686_23_gram286 : Tree 12 := .split 5 0x917487a3a37197317031 1 10 (48814234817367) box27686_23_gram287 box27686_23_gram288
private theorem box27686_23_gram286_checked : box27686_23_gram286.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram285_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram286_run box27686_23_gram286_left_eq box27686_23_gram286_right_eq box27686_23_gram287_checked box27686_23_gram288_checked

private def box27686_23_gram289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram285_right.bind (run row27686Orientation.signs 32 0xa1877184817484934371874171848174849387a1847143717341984084938173807387a143819871847197419174817387a1817387a184a7817387a187a3a471a37197317031))).map Grid.toRows)
private def box27686_23_gram289_run0 : Option (Grid 12) := box27686_23_gram289_run0Rows.map Grid.ofRows
private theorem box27686_23_gram289_run0_eq : (box27686_23_gram285_right.bind (run row27686Orientation.signs 32 0xa1877184817484934371874171848174849387a1847143717341984084938173807387a143819871847197419174817387a1817387a184a7817387a187a3a471a37197317031)) = box27686_23_gram289_run0 := by decide +kernel

private def box27686_23_gram289_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram289_run0.bind (run row27686Orientation.signs 3 0xa18771848174))).map Grid.toRows)
private def box27686_23_gram289_run32 : Option (Grid 12) := box27686_23_gram289_run32Rows.map Grid.ofRows
private theorem box27686_23_gram289_run32_eq : (box27686_23_gram289_run0.bind (run row27686Orientation.signs 3 0xa18771848174)) = box27686_23_gram289_run32 := by decide +kernel

private theorem box27686_23_gram289_run : box27686_23_gram285_right.bind (run row27686Orientation.signs 35 0xa1877184817484934371874171848174849387a1847143717341984084938173807387a143819871847197419174817387a1817387a184a7817387a187a3a471a37197317031) = box27686_23_gram289_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0xa1877184817484934371874171848174849387a1847143717341984084938173807387a143819871847197419174817387a1817387a184a7817387a187a3a471a37197317031 box27686_23_gram289_run0_eq (box27686_23_gram289_run32_eq)

def box27686_23_gram289 : Tree 12 := .close 35 0xa1877184817484934371874171848174849387a1847143717341984084938173807387a143819871847197419174817387a1817387a184a7817387a187a3a471a37197317031
private theorem box27686_23_gram289_checked : box27686_23_gram289.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram285_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram289_run (by decide +kernel)

def box27686_23_gram285 : Tree 12 := .split 0 0x0 1 7 (-94359057447180) box27686_23_gram286 box27686_23_gram289
private theorem box27686_23_gram285_checked : box27686_23_gram285.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram281_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram285_run box27686_23_gram285_left_eq box27686_23_gram285_right_eq box27686_23_gram286_checked box27686_23_gram289_checked

def box27686_23_gram281 : Tree 12 := .split 0 0x0 3 7 (-52174765499981) box27686_23_gram282 box27686_23_gram285
private theorem box27686_23_gram281_checked : box27686_23_gram281.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram280_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram281_run box27686_23_gram281_left_eq box27686_23_gram281_right_eq box27686_23_gram282_checked box27686_23_gram285_checked

private def box27686_23_gram290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram280_right.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box27686_23_gram290_run0 : Option (Grid 12) := box27686_23_gram290_run0Rows.map Grid.ofRows
private theorem box27686_23_gram290_run0_eq : (box27686_23_gram280_right.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_23_gram290_run0 := by decide +kernel

private theorem box27686_23_gram290_run : box27686_23_gram280_right.bind (run row27686Orientation.signs 1 0x75a1) = box27686_23_gram290_run0 :=
  box27686_23_gram290_run0_eq

private def box27686_23_gram290_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram290_run0 0 0 3 7 (-52174765499981) false).map Grid.toRows)
private def box27686_23_gram290_left : Option (Grid 12) := box27686_23_gram290_leftRows.map Grid.ofRows
private theorem box27686_23_gram290_left_eq : splitChild? row27686Orientation.signs box27686_23_gram290_run0 0 0 3 7 (-52174765499981) false = box27686_23_gram290_left := by decide +kernel

private def box27686_23_gram290_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram290_run0 0 0 3 7 (-52174765499981) true).map Grid.toRows)
private def box27686_23_gram290_right : Option (Grid 12) := box27686_23_gram290_rightRows.map Grid.ofRows
private theorem box27686_23_gram290_right_eq : splitChild? row27686Orientation.signs box27686_23_gram290_run0 0 0 3 7 (-52174765499981) true = box27686_23_gram290_right := by decide +kernel

private def box27686_23_gram291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram290_left.bind (run row27686Orientation.signs 3 0x439191749731))).map Grid.toRows)
private def box27686_23_gram291_run0 : Option (Grid 12) := box27686_23_gram291_run0Rows.map Grid.ofRows
private theorem box27686_23_gram291_run0_eq : (box27686_23_gram290_left.bind (run row27686Orientation.signs 3 0x439191749731)) = box27686_23_gram291_run0 := by decide +kernel

private theorem box27686_23_gram291_run : box27686_23_gram290_left.bind (run row27686Orientation.signs 3 0x439191749731) = box27686_23_gram291_run0 :=
  box27686_23_gram291_run0_eq

private def box27686_23_gram291_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram291_run0 0 0 1 7 (-94359057447180) false).map Grid.toRows)
private def box27686_23_gram291_left : Option (Grid 12) := box27686_23_gram291_leftRows.map Grid.ofRows
private theorem box27686_23_gram291_left_eq : splitChild? row27686Orientation.signs box27686_23_gram291_run0 0 0 1 7 (-94359057447180) false = box27686_23_gram291_left := by decide +kernel

private def box27686_23_gram291_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram291_run0 0 0 1 7 (-94359057447180) true).map Grid.toRows)
private def box27686_23_gram291_right : Option (Grid 12) := box27686_23_gram291_rightRows.map Grid.ofRows
private theorem box27686_23_gram291_right_eq : splitChild? row27686Orientation.signs box27686_23_gram291_run0 0 0 1 7 (-94359057447180) true = box27686_23_gram291_right := by decide +kernel

private def box27686_23_gram292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram291_left.bind (run row27686Orientation.signs 1 0x7341))).map Grid.toRows)
private def box27686_23_gram292_run0 : Option (Grid 12) := box27686_23_gram292_run0Rows.map Grid.ofRows
private theorem box27686_23_gram292_run0_eq : (box27686_23_gram291_left.bind (run row27686Orientation.signs 1 0x7341)) = box27686_23_gram292_run0 := by decide +kernel

private theorem box27686_23_gram292_run : box27686_23_gram291_left.bind (run row27686Orientation.signs 1 0x7341) = box27686_23_gram292_run0 :=
  box27686_23_gram292_run0_eq

def box27686_23_gram292 : Tree 12 := .close 1 0x7341
private theorem box27686_23_gram292_checked : box27686_23_gram292.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram291_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram292_run (by decide +kernel)

private def box27686_23_gram293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram291_right.bind (run row27686Orientation.signs 4 0x734143a7a471a371))).map Grid.toRows)
private def box27686_23_gram293_run0 : Option (Grid 12) := box27686_23_gram293_run0Rows.map Grid.ofRows
private theorem box27686_23_gram293_run0_eq : (box27686_23_gram291_right.bind (run row27686Orientation.signs 4 0x734143a7a471a371)) = box27686_23_gram293_run0 := by decide +kernel

private theorem box27686_23_gram293_run : box27686_23_gram291_right.bind (run row27686Orientation.signs 4 0x734143a7a471a371) = box27686_23_gram293_run0 :=
  box27686_23_gram293_run0_eq

def box27686_23_gram293 : Tree 12 := .close 4 0x734143a7a471a371
private theorem box27686_23_gram293_checked : box27686_23_gram293.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram291_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram293_run (by decide +kernel)

def box27686_23_gram291 : Tree 12 := .split 3 0x439191749731 1 7 (-94359057447180) box27686_23_gram292 box27686_23_gram293
private theorem box27686_23_gram291_checked : box27686_23_gram291.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram290_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram291_run box27686_23_gram291_left_eq box27686_23_gram291_right_eq box27686_23_gram292_checked box27686_23_gram293_checked

private theorem box27686_23_gram294_run : box27686_23_gram290_right.bind (run row27686Orientation.signs 0 0x0) = box27686_23_gram290_right :=
  run_from_zero row27686Orientation.signs 0 box27686_23_gram290_right

private def box27686_23_gram294_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram290_right 0 0 1 7 (-94359057447180) false).map Grid.toRows)
private def box27686_23_gram294_left : Option (Grid 12) := box27686_23_gram294_leftRows.map Grid.ofRows
private theorem box27686_23_gram294_left_eq : splitChild? row27686Orientation.signs box27686_23_gram290_right 0 0 1 7 (-94359057447180) false = box27686_23_gram294_left := by decide +kernel

private def box27686_23_gram294_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram290_right 0 0 1 7 (-94359057447180) true).map Grid.toRows)
private def box27686_23_gram294_right : Option (Grid 12) := box27686_23_gram294_rightRows.map Grid.ofRows
private theorem box27686_23_gram294_right_eq : splitChild? row27686Orientation.signs box27686_23_gram290_right 0 0 1 7 (-94359057447180) true = box27686_23_gram294_right := by decide +kernel

private def box27686_23_gram295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram294_left.bind (run row27686Orientation.signs 15 0x9173974097317031914097417341403191434371437587a375a15471a371))).map Grid.toRows)
private def box27686_23_gram295_run0 : Option (Grid 12) := box27686_23_gram295_run0Rows.map Grid.ofRows
private theorem box27686_23_gram295_run0_eq : (box27686_23_gram294_left.bind (run row27686Orientation.signs 15 0x9173974097317031914097417341403191434371437587a375a15471a371)) = box27686_23_gram295_run0 := by decide +kernel

private theorem box27686_23_gram295_run : box27686_23_gram294_left.bind (run row27686Orientation.signs 15 0x9173974097317031914097417341403191434371437587a375a15471a371) = box27686_23_gram295_run0 :=
  box27686_23_gram295_run0_eq

private def box27686_23_gram295_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram295_run0 0 0 1 10 (94359057447178) false).map Grid.toRows)
private def box27686_23_gram295_left : Option (Grid 12) := box27686_23_gram295_leftRows.map Grid.ofRows
private theorem box27686_23_gram295_left_eq : splitChild? row27686Orientation.signs box27686_23_gram295_run0 0 0 1 10 (94359057447178) false = box27686_23_gram295_left := by decide +kernel

private def box27686_23_gram295_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram295_run0 0 0 1 10 (94359057447178) true).map Grid.toRows)
private def box27686_23_gram295_right : Option (Grid 12) := box27686_23_gram295_rightRows.map Grid.ofRows
private theorem box27686_23_gram295_right_eq : splitChild? row27686Orientation.signs box27686_23_gram295_run0 0 0 1 10 (94359057447178) true = box27686_23_gram295_right := by decide +kernel

private def box27686_23_gram296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram295_left.bind (run row27686Orientation.signs 6 0x8174849387a19871817387a1))).map Grid.toRows)
private def box27686_23_gram296_run0 : Option (Grid 12) := box27686_23_gram296_run0Rows.map Grid.ofRows
private theorem box27686_23_gram296_run0_eq : (box27686_23_gram295_left.bind (run row27686Orientation.signs 6 0x8174849387a19871817387a1)) = box27686_23_gram296_run0 := by decide +kernel

private theorem box27686_23_gram296_run : box27686_23_gram295_left.bind (run row27686Orientation.signs 6 0x8174849387a19871817387a1) = box27686_23_gram296_run0 :=
  box27686_23_gram296_run0_eq

def box27686_23_gram296 : Tree 12 := .close 6 0x8174849387a19871817387a1
private theorem box27686_23_gram296_checked : box27686_23_gram296.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram295_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram296_run (by decide +kernel)

private def box27686_23_gram297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram295_right.bind (run row27686Orientation.signs 12 0xa940a091a98398739871a07387a1a341a04187a3a471a371))).map Grid.toRows)
private def box27686_23_gram297_run0 : Option (Grid 12) := box27686_23_gram297_run0Rows.map Grid.ofRows
private theorem box27686_23_gram297_run0_eq : (box27686_23_gram295_right.bind (run row27686Orientation.signs 12 0xa940a091a98398739871a07387a1a341a04187a3a471a371)) = box27686_23_gram297_run0 := by decide +kernel

private theorem box27686_23_gram297_run : box27686_23_gram295_right.bind (run row27686Orientation.signs 12 0xa940a091a98398739871a07387a1a341a04187a3a471a371) = box27686_23_gram297_run0 :=
  box27686_23_gram297_run0_eq

private def box27686_23_gram297_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram297_run0 0 0 1 10 (105745263104631) false).map Grid.toRows)
private def box27686_23_gram297_left : Option (Grid 12) := box27686_23_gram297_leftRows.map Grid.ofRows
private theorem box27686_23_gram297_left_eq : splitChild? row27686Orientation.signs box27686_23_gram297_run0 0 0 1 10 (105745263104631) false = box27686_23_gram297_left := by decide +kernel

private def box27686_23_gram297_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram297_run0 0 0 1 10 (105745263104631) true).map Grid.toRows)
private def box27686_23_gram297_right : Option (Grid 12) := box27686_23_gram297_rightRows.map Grid.ofRows
private theorem box27686_23_gram297_right_eq : splitChild? row27686Orientation.signs box27686_23_gram297_run0 0 0 1 10 (105745263104631) true = box27686_23_gram297_right := by decide +kernel

private def box27686_23_gram298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram297_left.bind (run row27686Orientation.signs 5 0x817487a18174849387a1))).map Grid.toRows)
private def box27686_23_gram298_run0 : Option (Grid 12) := box27686_23_gram298_run0Rows.map Grid.ofRows
private theorem box27686_23_gram298_run0_eq : (box27686_23_gram297_left.bind (run row27686Orientation.signs 5 0x817487a18174849387a1)) = box27686_23_gram298_run0 := by decide +kernel

private theorem box27686_23_gram298_run : box27686_23_gram297_left.bind (run row27686Orientation.signs 5 0x817487a18174849387a1) = box27686_23_gram298_run0 :=
  box27686_23_gram298_run0_eq

def box27686_23_gram298 : Tree 12 := .close 5 0x817487a18174849387a1
private theorem box27686_23_gram298_checked : box27686_23_gram298.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram297_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram298_run (by decide +kernel)

private def box27686_23_gram299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram297_right.bind (run row27686Orientation.signs 32 0xa094a0848493a983807387a184a18091a481a4714371703173a871a8a387917487939783817387a18741974073a8817387a184a18741703173a8817384a1874173a887a38793817384a18471a341a490a94073a887a390a38793a983a091a341a041a490a940974090a38493a983a471a371a341a041))).map Grid.toRows)
private def box27686_23_gram299_run0 : Option (Grid 12) := box27686_23_gram299_run0Rows.map Grid.ofRows
private theorem box27686_23_gram299_run0_eq : (box27686_23_gram297_right.bind (run row27686Orientation.signs 32 0xa094a0848493a983807387a184a18091a481a4714371703173a871a8a387917487939783817387a18741974073a8817387a184a18741703173a8817384a1874173a887a38793817384a18471a341a490a94073a887a390a38793a983a091a341a041a490a940974090a38493a983a471a371a341a041)) = box27686_23_gram299_run0 := by decide +kernel

private def box27686_23_gram299_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram299_run0.bind (run row27686Orientation.signs 27 0xa094a0848493a983807387a184a18091a481a4714371703173a871a8a387917487939783817387a18741974073a8817387a184a18741))).map Grid.toRows)
private def box27686_23_gram299_run32 : Option (Grid 12) := box27686_23_gram299_run32Rows.map Grid.ofRows
private theorem box27686_23_gram299_run32_eq : (box27686_23_gram299_run0.bind (run row27686Orientation.signs 27 0xa094a0848493a983807387a184a18091a481a4714371703173a871a8a387917487939783817387a18741974073a8817387a184a18741)) = box27686_23_gram299_run32 := by decide +kernel

private theorem box27686_23_gram299_run : box27686_23_gram297_right.bind (run row27686Orientation.signs 59 0xa094a0848493a983807387a184a18091a481a4714371703173a871a8a387917487939783817387a18741974073a8817387a184a18741703173a8817384a1874173a887a38793817384a18471a341a490a94073a887a390a38793a983a091a341a041a490a940974090a38493a983a471a371a341a041) = box27686_23_gram299_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0xa094a0848493a983807387a184a18091a481a4714371703173a871a8a387917487939783817387a18741974073a8817387a184a18741703173a8817384a1874173a887a38793817384a18471a341a490a94073a887a390a38793a983a091a341a041a490a940974090a38493a983a471a371a341a041 box27686_23_gram299_run0_eq (box27686_23_gram299_run32_eq)

def box27686_23_gram299 : Tree 12 := .close 59 0xa094a0848493a983807387a184a18091a481a4714371703173a871a8a387917487939783817387a18741974073a8817387a184a18741703173a8817384a1874173a887a38793817384a18471a341a490a94073a887a390a38793a983a091a341a041a490a940974090a38493a983a471a371a341a041
private theorem box27686_23_gram299_checked : box27686_23_gram299.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram297_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram299_run (by decide +kernel)

def box27686_23_gram297 : Tree 12 := .split 12 0xa940a091a98398739871a07387a1a341a04187a3a471a371 1 10 (105745263104631) box27686_23_gram298 box27686_23_gram299
private theorem box27686_23_gram297_checked : box27686_23_gram297.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram295_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram297_run box27686_23_gram297_left_eq box27686_23_gram297_right_eq box27686_23_gram298_checked box27686_23_gram299_checked

def box27686_23_gram295 : Tree 12 := .split 15 0x9173974097317031914097417341403191434371437587a375a15471a371 1 10 (94359057447178) box27686_23_gram296 box27686_23_gram297
private theorem box27686_23_gram295_checked : box27686_23_gram295.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram294_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram295_run box27686_23_gram295_left_eq box27686_23_gram295_right_eq box27686_23_gram296_checked box27686_23_gram297_checked

private def box27686_23_gram300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram294_right.bind (run row27686Orientation.signs 17 0x9741973191407341403187a391434371954143a77341327043a7a4715471a3717031))).map Grid.toRows)
private def box27686_23_gram300_run0 : Option (Grid 12) := box27686_23_gram300_run0Rows.map Grid.ofRows
private theorem box27686_23_gram300_run0_eq : (box27686_23_gram294_right.bind (run row27686Orientation.signs 17 0x9741973191407341403187a391434371954143a77341327043a7a4715471a3717031)) = box27686_23_gram300_run0 := by decide +kernel

private theorem box27686_23_gram300_run : box27686_23_gram294_right.bind (run row27686Orientation.signs 17 0x9741973191407341403187a391434371954143a77341327043a7a4715471a3717031) = box27686_23_gram300_run0 :=
  box27686_23_gram300_run0_eq

private def box27686_23_gram300_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram300_run0 0 0 1 10 (94359057447178) false).map Grid.toRows)
private def box27686_23_gram300_left : Option (Grid 12) := box27686_23_gram300_leftRows.map Grid.ofRows
private theorem box27686_23_gram300_left_eq : splitChild? row27686Orientation.signs box27686_23_gram300_run0 0 0 1 10 (94359057447178) false = box27686_23_gram300_left := by decide +kernel

private def box27686_23_gram300_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram300_run0 0 0 1 10 (94359057447178) true).map Grid.toRows)
private def box27686_23_gram300_right : Option (Grid 12) := box27686_23_gram300_rightRows.map Grid.ofRows
private theorem box27686_23_gram300_right_eq : splitChild? row27686Orientation.signs box27686_23_gram300_run0 0 0 1 10 (94359057447178) true = box27686_23_gram300_right := by decide +kernel

private def box27686_23_gram301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram300_left.bind (run row27686Orientation.signs 32 0xb065b573b0735073b753b56260527532703275a1b7815371b25187417341502121303210b398b198a18752b6b2657094b2847184b08491748174849397839873b573827352732173807387a175a1b781b4814281847153714371874173415041974021303210b398b198b3874287b7947094b1847184917481748493978390839873827321738073703287a175a1847154714371974187417341403191402130321071849174849397839083817321738073703287a175a180918471437187417341403121303210718491748493b1939783b083817321738073703287a184714371874173413210b398718498738173217387a1847197418741213032108173217387a18741213032109174849397838173217387a184718741984021303210849381732173807387a1987184712130321084738173217387a12130))).map Grid.toRows)
private def box27686_23_gram301_run0 : Option (Grid 12) := box27686_23_gram301_run0Rows.map Grid.ofRows
private theorem box27686_23_gram301_run0_eq : (box27686_23_gram300_left.bind (run row27686Orientation.signs 32 0xb065b573b0735073b753b56260527532703275a1b7815371b25187417341502121303210b398b198a18752b6b2657094b2847184b08491748174849397839873b573827352732173807387a175a1b781b4814281847153714371874173415041974021303210b398b198b3874287b7947094b1847184917481748493978390839873827321738073703287a175a1847154714371974187417341403191402130321071849174849397839083817321738073703287a175a180918471437187417341403121303210718491748493b1939783b083817321738073703287a184714371874173413210b398718498738173217387a1847197418741213032108173217387a18741213032109174849397838173217387a184718741984021303210849381732173807387a1987184712130321084738173217387a12130)) = box27686_23_gram301_run0 := by decide +kernel

private def box27686_23_gram301_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram301_run0.bind (run row27686Orientation.signs 32 0xb065b573b0735073b753b56260527532703275a1b7815371b25187417341502121303210b398b198a18752b6b2657094b2847184b08491748174849397839873b573827352732173807387a175a1b781b4814281847153714371874173415041974021303210b398b198b3874287b7947094b1847184917481748493978390839873827321738073703287a175a1847154714371974187417341403191402130321071849174849397839083817321738073703287a175a180918471437187417341403121303210718491748493b1939783b083817321738073703287a184714371874173413210b398718498738173217387a18471974187412130))).map Grid.toRows)
private def box27686_23_gram301_run32 : Option (Grid 12) := box27686_23_gram301_run32Rows.map Grid.ofRows
private theorem box27686_23_gram301_run32_eq : (box27686_23_gram301_run0.bind (run row27686Orientation.signs 32 0xb065b573b0735073b753b56260527532703275a1b7815371b25187417341502121303210b398b198a18752b6b2657094b2847184b08491748174849397839873b573827352732173807387a175a1b781b4814281847153714371874173415041974021303210b398b198b3874287b7947094b1847184917481748493978390839873827321738073703287a175a1847154714371974187417341403191402130321071849174849397839083817321738073703287a175a180918471437187417341403121303210718491748493b1939783b083817321738073703287a184714371874173413210b398718498738173217387a18471974187412130)) = box27686_23_gram301_run32 := by decide +kernel

private def box27686_23_gram301_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram301_run32.bind (run row27686Orientation.signs 32 0xb065b573b0735073b753b56260527532703275a1b7815371b25187417341502121303210b398b198a18752b6b2657094b2847184b08491748174849397839873b573827352732173807387a175a1b781b4814281847153714371874173415041974021303210b398b198b3874287b7947094b1847184917481748493978390839873827321738073703287a175a1847154714371974187417341403191402130321071849174849397839083817321738073703287a175a180918471))).map Grid.toRows)
private def box27686_23_gram301_run64 : Option (Grid 12) := box27686_23_gram301_run64Rows.map Grid.ofRows
private theorem box27686_23_gram301_run64_eq : (box27686_23_gram301_run32.bind (run row27686Orientation.signs 32 0xb065b573b0735073b753b56260527532703275a1b7815371b25187417341502121303210b398b198a18752b6b2657094b2847184b08491748174849397839873b573827352732173807387a175a1b781b4814281847153714371874173415041974021303210b398b198b3874287b7947094b1847184917481748493978390839873827321738073703287a175a1847154714371974187417341403191402130321071849174849397839083817321738073703287a175a180918471)) = box27686_23_gram301_run64 := by decide +kernel

private def box27686_23_gram301_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram301_run64.bind (run row27686Orientation.signs 32 0xb065b573b0735073b753b56260527532703275a1b7815371b25187417341502121303210b398b198a18752b6b2657094b2847184b08491748174849397839873b573827352732173807387a175a1b781b4814281847153714371874173415041974021303210b398b198b3874287b7947094b1847184917481748493))).map Grid.toRows)
private def box27686_23_gram301_run96 : Option (Grid 12) := box27686_23_gram301_run96Rows.map Grid.ofRows
private theorem box27686_23_gram301_run96_eq : (box27686_23_gram301_run64.bind (run row27686Orientation.signs 32 0xb065b573b0735073b753b56260527532703275a1b7815371b25187417341502121303210b398b198a18752b6b2657094b2847184b08491748174849397839873b573827352732173807387a175a1b781b4814281847153714371874173415041974021303210b398b198b3874287b7947094b1847184917481748493)) = box27686_23_gram301_run96 := by decide +kernel

private def box27686_23_gram301_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram301_run96.bind (run row27686Orientation.signs 30 0xb065b573b0735073b753b56260527532703275a1b7815371b25187417341502121303210b398b198a18752b6b2657094b2847184b084917481748493))).map Grid.toRows)
private def box27686_23_gram301_run128 : Option (Grid 12) := box27686_23_gram301_run128Rows.map Grid.ofRows
private theorem box27686_23_gram301_run128_eq : (box27686_23_gram301_run96.bind (run row27686Orientation.signs 30 0xb065b573b0735073b753b56260527532703275a1b7815371b25187417341502121303210b398b198a18752b6b2657094b2847184b084917481748493)) = box27686_23_gram301_run128 := by decide +kernel

private theorem box27686_23_gram301_run : box27686_23_gram300_left.bind (run row27686Orientation.signs 158 0xb065b573b0735073b753b56260527532703275a1b7815371b25187417341502121303210b398b198a18752b6b2657094b2847184b08491748174849397839873b573827352732173807387a175a1b781b4814281847153714371874173415041974021303210b398b198b3874287b7947094b1847184917481748493978390839873827321738073703287a175a1847154714371974187417341403191402130321071849174849397839083817321738073703287a175a180918471437187417341403121303210718491748493b1939783b083817321738073703287a184714371874173413210b398718498738173217387a1847197418741213032108173217387a18741213032109174849397838173217387a184718741984021303210849381732173807387a1987184712130321084738173217387a12130) = box27686_23_gram301_run128 :=
  run_from_eq row27686Orientation.signs 32 126 0xb065b573b0735073b753b56260527532703275a1b7815371b25187417341502121303210b398b198a18752b6b2657094b2847184b08491748174849397839873b573827352732173807387a175a1b781b4814281847153714371874173415041974021303210b398b198b3874287b7947094b1847184917481748493978390839873827321738073703287a175a1847154714371974187417341403191402130321071849174849397839083817321738073703287a175a180918471437187417341403121303210718491748493b1939783b083817321738073703287a184714371874173413210b398718498738173217387a1847197418741213032108173217387a18741213032109174849397838173217387a184718741984021303210849381732173807387a1987184712130321084738173217387a12130 box27686_23_gram301_run0_eq (run_from_eq row27686Orientation.signs 32 94 0xb065b573b0735073b753b56260527532703275a1b7815371b25187417341502121303210b398b198a18752b6b2657094b2847184b08491748174849397839873b573827352732173807387a175a1b781b4814281847153714371874173415041974021303210b398b198b3874287b7947094b1847184917481748493978390839873827321738073703287a175a1847154714371974187417341403191402130321071849174849397839083817321738073703287a175a180918471437187417341403121303210718491748493b1939783b083817321738073703287a184714371874173413210b398718498738173217387a18471974187412130 box27686_23_gram301_run32_eq (run_from_eq row27686Orientation.signs 32 62 0xb065b573b0735073b753b56260527532703275a1b7815371b25187417341502121303210b398b198a18752b6b2657094b2847184b08491748174849397839873b573827352732173807387a175a1b781b4814281847153714371874173415041974021303210b398b198b3874287b7947094b1847184917481748493978390839873827321738073703287a175a1847154714371974187417341403191402130321071849174849397839083817321738073703287a175a180918471 box27686_23_gram301_run64_eq (run_from_eq row27686Orientation.signs 32 30 0xb065b573b0735073b753b56260527532703275a1b7815371b25187417341502121303210b398b198a18752b6b2657094b2847184b08491748174849397839873b573827352732173807387a175a1b781b4814281847153714371874173415041974021303210b398b198b3874287b7947094b1847184917481748493 box27686_23_gram301_run96_eq (box27686_23_gram301_run128_eq))))

def box27686_23_gram301 : Tree 12 := .close 158 0xb065b573b0735073b753b56260527532703275a1b7815371b25187417341502121303210b398b198a18752b6b2657094b2847184b08491748174849397839873b573827352732173807387a175a1b781b4814281847153714371874173415041974021303210b398b198b3874287b7947094b1847184917481748493978390839873827321738073703287a175a1847154714371974187417341403191402130321071849174849397839083817321738073703287a175a180918471437187417341403121303210718491748493b1939783b083817321738073703287a184714371874173413210b398718498738173217387a1847197418741213032108173217387a18741213032109174849397838173217387a184718741984021303210849381732173807387a1987184712130321084738173217387a12130
private theorem box27686_23_gram301_checked : box27686_23_gram301.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram300_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram301_run (by decide +kernel)

private def box27686_23_gram302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram300_right.bind (run row27686Orientation.signs 4 0x2173321021732130))).map Grid.toRows)
private def box27686_23_gram302_run0 : Option (Grid 12) := box27686_23_gram302_run0Rows.map Grid.ofRows
private theorem box27686_23_gram302_run0_eq : (box27686_23_gram300_right.bind (run row27686Orientation.signs 4 0x2173321021732130)) = box27686_23_gram302_run0 := by decide +kernel

private theorem box27686_23_gram302_run : box27686_23_gram300_right.bind (run row27686Orientation.signs 4 0x2173321021732130) = box27686_23_gram302_run0 :=
  box27686_23_gram302_run0_eq

private def box27686_23_gram302_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram302_run0 0 0 1 7 (-82972851789727) false).map Grid.toRows)
private def box27686_23_gram302_left : Option (Grid 12) := box27686_23_gram302_leftRows.map Grid.ofRows
private theorem box27686_23_gram302_left_eq : splitChild? row27686Orientation.signs box27686_23_gram302_run0 0 0 1 7 (-82972851789727) false = box27686_23_gram302_left := by decide +kernel

private def box27686_23_gram302_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram302_run0 0 0 1 7 (-82972851789727) true).map Grid.toRows)
private def box27686_23_gram302_right : Option (Grid 12) := box27686_23_gram302_rightRows.map Grid.ofRows
private theorem box27686_23_gram302_right_eq : splitChild? row27686Orientation.signs box27686_23_gram302_run0 0 0 1 7 (-82972851789727) true = box27686_23_gram302_right := by decide +kernel

private def box27686_23_gram303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram302_left.bind (run row27686Orientation.signs 2 0x31744371))).map Grid.toRows)
private def box27686_23_gram303_run0 : Option (Grid 12) := box27686_23_gram303_run0Rows.map Grid.ofRows
private theorem box27686_23_gram303_run0_eq : (box27686_23_gram302_left.bind (run row27686Orientation.signs 2 0x31744371)) = box27686_23_gram303_run0 := by decide +kernel

private theorem box27686_23_gram303_run : box27686_23_gram302_left.bind (run row27686Orientation.signs 2 0x31744371) = box27686_23_gram303_run0 :=
  box27686_23_gram303_run0_eq

def box27686_23_gram303 : Tree 12 := .close 2 0x31744371
private theorem box27686_23_gram303_checked : box27686_23_gram303.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram302_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram303_run (by decide +kernel)

private def box27686_23_gram304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram302_right.bind (run row27686Orientation.signs 32 0x86b987935273917321736072763270329650213032109873957321736072635276329571974021303210527321733210217396726352763270329740213092103210527321736352213063203210927352732173605270329871504197319740914021303210527321735073904370325471537197417031403191402130321087a375a321739143904375a1a3714371734121303210))).map Grid.toRows)
private def box27686_23_gram304_run0 : Option (Grid 12) := box27686_23_gram304_run0Rows.map Grid.ofRows
private theorem box27686_23_gram304_run0_eq : (box27686_23_gram302_right.bind (run row27686Orientation.signs 32 0x86b987935273917321736072763270329650213032109873957321736072635276329571974021303210527321733210217396726352763270329740213092103210527321736352213063203210927352732173605270329871504197319740914021303210527321735073904370325471537197417031403191402130321087a375a321739143904375a1a3714371734121303210)) = box27686_23_gram304_run0 := by decide +kernel

private def box27686_23_gram304_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram304_run0.bind (run row27686Orientation.signs 32 0x86b9879352739173217360727632703296502130321098739573217360726352763295719740213032105273217332102173967263527632703297402130921032105273217363522130632032109273527321736052))).map Grid.toRows)
private def box27686_23_gram304_run32 : Option (Grid 12) := box27686_23_gram304_run32Rows.map Grid.ofRows
private theorem box27686_23_gram304_run32_eq : (box27686_23_gram304_run0.bind (run row27686Orientation.signs 32 0x86b9879352739173217360727632703296502130321098739573217360726352763295719740213032105273217332102173967263527632703297402130921032105273217363522130632032109273527321736052)) = box27686_23_gram304_run32 := by decide +kernel

private def box27686_23_gram304_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram304_run32.bind (run row27686Orientation.signs 11 0x86b98793527391732173607276327032965021303210))).map Grid.toRows)
private def box27686_23_gram304_run64 : Option (Grid 12) := box27686_23_gram304_run64Rows.map Grid.ofRows
private theorem box27686_23_gram304_run64_eq : (box27686_23_gram304_run32.bind (run row27686Orientation.signs 11 0x86b98793527391732173607276327032965021303210)) = box27686_23_gram304_run64 := by decide +kernel

private theorem box27686_23_gram304_run : box27686_23_gram302_right.bind (run row27686Orientation.signs 75 0x86b987935273917321736072763270329650213032109873957321736072635276329571974021303210527321733210217396726352763270329740213092103210527321736352213063203210927352732173605270329871504197319740914021303210527321735073904370325471537197417031403191402130321087a375a321739143904375a1a3714371734121303210) = box27686_23_gram304_run64 :=
  run_from_eq row27686Orientation.signs 32 43 0x86b987935273917321736072763270329650213032109873957321736072635276329571974021303210527321733210217396726352763270329740213092103210527321736352213063203210927352732173605270329871504197319740914021303210527321735073904370325471537197417031403191402130321087a375a321739143904375a1a3714371734121303210 box27686_23_gram304_run0_eq (run_from_eq row27686Orientation.signs 32 11 0x86b9879352739173217360727632703296502130321098739573217360726352763295719740213032105273217332102173967263527632703297402130921032105273217363522130632032109273527321736052 box27686_23_gram304_run32_eq (box27686_23_gram304_run64_eq))

private def box27686_23_gram304_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram304_run64 0 0 1 10 (105745263104631) false).map Grid.toRows)
private def box27686_23_gram304_left : Option (Grid 12) := box27686_23_gram304_leftRows.map Grid.ofRows
private theorem box27686_23_gram304_left_eq : splitChild? row27686Orientation.signs box27686_23_gram304_run64 0 0 1 10 (105745263104631) false = box27686_23_gram304_left := by decide +kernel

private def box27686_23_gram304_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram304_run64 0 0 1 10 (105745263104631) true).map Grid.toRows)
private def box27686_23_gram304_right : Option (Grid 12) := box27686_23_gram304_rightRows.map Grid.ofRows
private theorem box27686_23_gram304_right_eq : splitChild? row27686Orientation.signs box27686_23_gram304_run64 0 0 1 10 (105745263104631) true = box27686_23_gram304_right := by decide +kernel

private def box27686_23_gram305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram304_left.bind (run row27686Orientation.signs 28 0x816261528132826186b961a996b886a561a5a67598a385a382a3a98398738573a273827352738173a65387a185a175a1a971a37196509740))).map Grid.toRows)
private def box27686_23_gram305_run0 : Option (Grid 12) := box27686_23_gram305_run0Rows.map Grid.ofRows
private theorem box27686_23_gram305_run0_eq : (box27686_23_gram304_left.bind (run row27686Orientation.signs 28 0x816261528132826186b961a996b886a561a5a67598a385a382a3a98398738573a273827352738173a65387a185a175a1a971a37196509740)) = box27686_23_gram305_run0 := by decide +kernel

private theorem box27686_23_gram305_run : box27686_23_gram304_left.bind (run row27686Orientation.signs 28 0x816261528132826186b961a996b886a561a5a67598a385a382a3a98398738573a273827352738173a65387a185a175a1a971a37196509740) = box27686_23_gram305_run0 :=
  box27686_23_gram305_run0_eq

def box27686_23_gram305 : Tree 12 := .close 28 0x816261528132826186b961a996b886a561a5a67598a385a382a3a98398738573a273827352738173a65387a185a175a1a971a37196509740
private theorem box27686_23_gram305_checked : box27686_23_gram305.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram304_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram305_run (by decide +kernel)

private def box27686_23_gram306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram304_right.bind (run row27686Orientation.signs 32 0x21636382618263528132826186212130321086b996b8529661a5a69398739673827381732173769263527632a97153718621632197402130321086b961a587a392a38793a9839873a2738273527391732173a6536352703287a175a1a971a3719650974021303210))).map Grid.toRows)
private def box27686_23_gram306_run0 : Option (Grid 12) := box27686_23_gram306_run0Rows.map Grid.ofRows
private theorem box27686_23_gram306_run0_eq : (box27686_23_gram304_right.bind (run row27686Orientation.signs 32 0x21636382618263528132826186212130321086b996b8529661a5a69398739673827381732173769263527632a97153718621632197402130321086b961a587a392a38793a9839873a2738273527391732173a6536352703287a175a1a971a3719650974021303210)) = box27686_23_gram306_run0 := by decide +kernel

private def box27686_23_gram306_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram306_run0.bind (run row27686Orientation.signs 20 0x21636382618263528132826186212130321086b996b8529661a5a693987396738273817321737692))).map Grid.toRows)
private def box27686_23_gram306_run32 : Option (Grid 12) := box27686_23_gram306_run32Rows.map Grid.ofRows
private theorem box27686_23_gram306_run32_eq : (box27686_23_gram306_run0.bind (run row27686Orientation.signs 20 0x21636382618263528132826186212130321086b996b8529661a5a693987396738273817321737692)) = box27686_23_gram306_run32 := by decide +kernel

private theorem box27686_23_gram306_run : box27686_23_gram304_right.bind (run row27686Orientation.signs 52 0x21636382618263528132826186212130321086b996b8529661a5a69398739673827381732173769263527632a97153718621632197402130321086b961a587a392a38793a9839873a2738273527391732173a6536352703287a175a1a971a3719650974021303210) = box27686_23_gram306_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x21636382618263528132826186212130321086b996b8529661a5a69398739673827381732173769263527632a97153718621632197402130321086b961a587a392a38793a9839873a2738273527391732173a6536352703287a175a1a971a3719650974021303210 box27686_23_gram306_run0_eq (box27686_23_gram306_run32_eq)

def box27686_23_gram306 : Tree 12 := .close 52 0x21636382618263528132826186212130321086b996b8529661a5a69398739673827381732173769263527632a97153718621632197402130321086b961a587a392a38793a9839873a2738273527391732173a6536352703287a175a1a971a3719650974021303210
private theorem box27686_23_gram306_checked : box27686_23_gram306.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram304_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram306_run (by decide +kernel)

def box27686_23_gram304 : Tree 12 := .split 75 0x86b987935273917321736072763270329650213032109873957321736072635276329571974021303210527321733210217396726352763270329740213092103210527321736352213063203210927352732173605270329871504197319740914021303210527321735073904370325471537197417031403191402130321087a375a321739143904375a1a3714371734121303210 1 10 (105745263104631) box27686_23_gram305 box27686_23_gram306
private theorem box27686_23_gram304_checked : box27686_23_gram304.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram302_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram304_run box27686_23_gram304_left_eq box27686_23_gram304_right_eq box27686_23_gram305_checked box27686_23_gram306_checked

def box27686_23_gram302 : Tree 12 := .split 4 0x2173321021732130 1 7 (-82972851789727) box27686_23_gram303 box27686_23_gram304
private theorem box27686_23_gram302_checked : box27686_23_gram302.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram300_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram302_run box27686_23_gram302_left_eq box27686_23_gram302_right_eq box27686_23_gram303_checked box27686_23_gram304_checked

def box27686_23_gram300 : Tree 12 := .split 17 0x9741973191407341403187a391434371954143a77341327043a7a4715471a3717031 1 10 (94359057447178) box27686_23_gram301 box27686_23_gram302
private theorem box27686_23_gram300_checked : box27686_23_gram300.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram294_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram300_run box27686_23_gram300_left_eq box27686_23_gram300_right_eq box27686_23_gram301_checked box27686_23_gram302_checked

def box27686_23_gram294 : Tree 12 := .split 0 0x0 1 7 (-94359057447180) box27686_23_gram295 box27686_23_gram300
private theorem box27686_23_gram294_checked : box27686_23_gram294.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram290_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram294_run box27686_23_gram294_left_eq box27686_23_gram294_right_eq box27686_23_gram295_checked box27686_23_gram300_checked

def box27686_23_gram290 : Tree 12 := .split 1 0x75a1 3 7 (-52174765499981) box27686_23_gram291 box27686_23_gram294
private theorem box27686_23_gram290_checked : box27686_23_gram290.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram280_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram290_run box27686_23_gram290_left_eq box27686_23_gram290_right_eq box27686_23_gram291_checked box27686_23_gram294_checked

def box27686_23_gram280 : Tree 12 := .split 0 0x0 1 10 (71586646132273) box27686_23_gram281 box27686_23_gram290
private theorem box27686_23_gram280_checked : box27686_23_gram280.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram279_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram280_run box27686_23_gram280_left_eq box27686_23_gram280_right_eq box27686_23_gram281_checked box27686_23_gram290_checked

private def box27686_23_gram307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram279_right.bind (run row27686Orientation.signs 6 0x213070323270703232707031))).map Grid.toRows)
private def box27686_23_gram307_run0 : Option (Grid 12) := box27686_23_gram307_run0Rows.map Grid.ofRows
private theorem box27686_23_gram307_run0_eq : (box27686_23_gram279_right.bind (run row27686Orientation.signs 6 0x213070323270703232707031)) = box27686_23_gram307_run0 := by decide +kernel

private theorem box27686_23_gram307_run : box27686_23_gram279_right.bind (run row27686Orientation.signs 6 0x213070323270703232707031) = box27686_23_gram307_run0 :=
  box27686_23_gram307_run0_eq

private def box27686_23_gram307_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram307_run0 0 0 1 10 (71586646132273) false).map Grid.toRows)
private def box27686_23_gram307_left : Option (Grid 12) := box27686_23_gram307_leftRows.map Grid.ofRows
private theorem box27686_23_gram307_left_eq : splitChild? row27686Orientation.signs box27686_23_gram307_run0 0 0 1 10 (71586646132273) false = box27686_23_gram307_left := by decide +kernel

private def box27686_23_gram307_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram307_run0 0 0 1 10 (71586646132273) true).map Grid.toRows)
private def box27686_23_gram307_right : Option (Grid 12) := box27686_23_gram307_rightRows.map Grid.ofRows
private theorem box27686_23_gram307_right_eq : splitChild? row27686Orientation.signs box27686_23_gram307_run0 0 0 1 10 (71586646132273) true = box27686_23_gram307_right := by decide +kernel

private theorem box27686_23_gram308_run : box27686_23_gram307_left.bind (run row27686Orientation.signs 0 0x0) = box27686_23_gram307_left :=
  run_from_zero row27686Orientation.signs 0 box27686_23_gram307_left

private def box27686_23_gram308_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram307_left 0 0 3 7 (-52174765499981) false).map Grid.toRows)
private def box27686_23_gram308_left : Option (Grid 12) := box27686_23_gram308_leftRows.map Grid.ofRows
private theorem box27686_23_gram308_left_eq : splitChild? row27686Orientation.signs box27686_23_gram307_left 0 0 3 7 (-52174765499981) false = box27686_23_gram308_left := by decide +kernel

private def box27686_23_gram308_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram307_left 0 0 3 7 (-52174765499981) true).map Grid.toRows)
private def box27686_23_gram308_right : Option (Grid 12) := box27686_23_gram308_rightRows.map Grid.ofRows
private theorem box27686_23_gram308_right_eq : splitChild? row27686Orientation.signs box27686_23_gram307_left 0 0 3 7 (-52174765499981) true = box27686_23_gram308_right := by decide +kernel

private def box27686_23_gram309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram308_left.bind (run row27686Orientation.signs 9 0x732121303210217321303210217332707032))).map Grid.toRows)
private def box27686_23_gram309_run0 : Option (Grid 12) := box27686_23_gram309_run0Rows.map Grid.ofRows
private theorem box27686_23_gram309_run0_eq : (box27686_23_gram308_left.bind (run row27686Orientation.signs 9 0x732121303210217321303210217332707032)) = box27686_23_gram309_run0 := by decide +kernel

private theorem box27686_23_gram309_run : box27686_23_gram308_left.bind (run row27686Orientation.signs 9 0x732121303210217321303210217332707032) = box27686_23_gram309_run0 :=
  box27686_23_gram309_run0_eq

def box27686_23_gram309 : Tree 12 := .close 9 0x732121303210217321303210217332707032
private theorem box27686_23_gram309_checked : box27686_23_gram309.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram308_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram309_run (by decide +kernel)

private def box27686_23_gram310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram308_right.bind (run row27686Orientation.signs 32 0xa8718741817484939843713287a184714371732121309810321084a743a791748173217380737132703287a1a471a3713271703173212130321081732173713232719731732121303210217387a12130321021733270))).map Grid.toRows)
private def box27686_23_gram310_run0 : Option (Grid 12) := box27686_23_gram310_run0Rows.map Grid.ofRows
private theorem box27686_23_gram310_run0_eq : (box27686_23_gram308_right.bind (run row27686Orientation.signs 32 0xa8718741817484939843713287a184714371732121309810321084a743a791748173217380737132703287a1a471a3713271703173212130321081732173713232719731732121303210217387a12130321021733270)) = box27686_23_gram310_run0 := by decide +kernel

private def box27686_23_gram310_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram310_run0.bind (run row27686Orientation.signs 11 0xa8718741817484939843713287a18471437173212130))).map Grid.toRows)
private def box27686_23_gram310_run32 : Option (Grid 12) := box27686_23_gram310_run32Rows.map Grid.ofRows
private theorem box27686_23_gram310_run32_eq : (box27686_23_gram310_run0.bind (run row27686Orientation.signs 11 0xa8718741817484939843713287a18471437173212130)) = box27686_23_gram310_run32 := by decide +kernel

private theorem box27686_23_gram310_run : box27686_23_gram308_right.bind (run row27686Orientation.signs 43 0xa8718741817484939843713287a184714371732121309810321084a743a791748173217380737132703287a1a471a3713271703173212130321081732173713232719731732121303210217387a12130321021733270) = box27686_23_gram310_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0xa8718741817484939843713287a184714371732121309810321084a743a791748173217380737132703287a1a471a3713271703173212130321081732173713232719731732121303210217387a12130321021733270 box27686_23_gram310_run0_eq (box27686_23_gram310_run32_eq)

def box27686_23_gram310 : Tree 12 := .close 43 0xa8718741817484939843713287a184714371732121309810321084a743a791748173217380737132703287a1a471a3713271703173212130321081732173713232719731732121303210217387a12130321021733270
private theorem box27686_23_gram310_checked : box27686_23_gram310.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram308_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram310_run (by decide +kernel)

def box27686_23_gram308 : Tree 12 := .split 0 0x0 3 7 (-52174765499981) box27686_23_gram309 box27686_23_gram310
private theorem box27686_23_gram308_checked : box27686_23_gram308.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram307_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram308_run box27686_23_gram308_left_eq box27686_23_gram308_right_eq box27686_23_gram309_checked box27686_23_gram310_checked

private theorem box27686_23_gram311_run : box27686_23_gram307_right.bind (run row27686Orientation.signs 0 0x0) = box27686_23_gram307_right :=
  run_from_zero row27686Orientation.signs 0 box27686_23_gram307_right

private def box27686_23_gram311_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram307_right 0 0 3 7 (-52174765499981) false).map Grid.toRows)
private def box27686_23_gram311_left : Option (Grid 12) := box27686_23_gram311_leftRows.map Grid.ofRows
private theorem box27686_23_gram311_left_eq : splitChild? row27686Orientation.signs box27686_23_gram307_right 0 0 3 7 (-52174765499981) false = box27686_23_gram311_left := by decide +kernel

private def box27686_23_gram311_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram307_right 0 0 3 7 (-52174765499981) true).map Grid.toRows)
private def box27686_23_gram311_right : Option (Grid 12) := box27686_23_gram311_rightRows.map Grid.ofRows
private theorem box27686_23_gram311_right_eq : splitChild? row27686Orientation.signs box27686_23_gram307_right 0 0 3 7 (-52174765499981) true = box27686_23_gram311_right := by decide +kernel

private def box27686_23_gram312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram311_left.bind (run row27686Orientation.signs 9 0x732121303210217321303210217332707032))).map Grid.toRows)
private def box27686_23_gram312_run0 : Option (Grid 12) := box27686_23_gram312_run0Rows.map Grid.ofRows
private theorem box27686_23_gram312_run0_eq : (box27686_23_gram311_left.bind (run row27686Orientation.signs 9 0x732121303210217321303210217332707032)) = box27686_23_gram312_run0 := by decide +kernel

private theorem box27686_23_gram312_run : box27686_23_gram311_left.bind (run row27686Orientation.signs 9 0x732121303210217321303210217332707032) = box27686_23_gram312_run0 :=
  box27686_23_gram312_run0_eq

def box27686_23_gram312 : Tree 12 := .close 9 0x732121303210217321303210217332707032
private theorem box27686_23_gram312_checked : box27686_23_gram312.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram311_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram312_run (by decide +kernel)

private def box27686_23_gram313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram311_right.bind (run row27686Orientation.signs 32 0x6532537152712130321063b9b3985296b376b79475a3987396739573927321739743b792769296726352713298719571a37153714371527132719231732197409140213063209210321087a375a32173974391439043607271327032a37153714371327140717031732163212130321075a321734072713275a142713271954142317031732192302130321043a7217371327032a4715471a3717321213032102173713273212130321021732130321021733270))).map Grid.toRows)
private def box27686_23_gram313_run0 : Option (Grid 12) := box27686_23_gram313_run0Rows.map Grid.ofRows
private theorem box27686_23_gram313_run0_eq : (box27686_23_gram311_right.bind (run row27686Orientation.signs 32 0x6532537152712130321063b9b3985296b376b79475a3987396739573927321739743b792769296726352713298719571a37153714371527132719231732197409140213063209210321087a375a32173974391439043607271327032a37153714371327140717031732163212130321075a321734072713275a142713271954142317031732192302130321043a7217371327032a4715471a3717321213032102173713273212130321021732130321021733270)) = box27686_23_gram313_run0 := by decide +kernel

private def box27686_23_gram313_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram313_run0.bind (run row27686Orientation.signs 32 0x6532537152712130321063b9b3985296b376b79475a3987396739573927321739743b792769296726352713298719571a37153714371527132719231732197409140213063209210321087a375a32173974391439043607271327032a37153714371327140717031732163212130321075a32173))).map Grid.toRows)
private def box27686_23_gram313_run32 : Option (Grid 12) := box27686_23_gram313_run32Rows.map Grid.ofRows
private theorem box27686_23_gram313_run32_eq : (box27686_23_gram313_run0.bind (run row27686Orientation.signs 32 0x6532537152712130321063b9b3985296b376b79475a3987396739573927321739743b792769296726352713298719571a37153714371527132719231732197409140213063209210321087a375a32173974391439043607271327032a37153714371327140717031732163212130321075a32173)) = box27686_23_gram313_run32 := by decide +kernel

private def box27686_23_gram313_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram313_run32.bind (run row27686Orientation.signs 26 0x6532537152712130321063b9b3985296b376b79475a3987396739573927321739743b792769296726352713298719571a3715371))).map Grid.toRows)
private def box27686_23_gram313_run64 : Option (Grid 12) := box27686_23_gram313_run64Rows.map Grid.ofRows
private theorem box27686_23_gram313_run64_eq : (box27686_23_gram313_run32.bind (run row27686Orientation.signs 26 0x6532537152712130321063b9b3985296b376b79475a3987396739573927321739743b792769296726352713298719571a3715371)) = box27686_23_gram313_run64 := by decide +kernel

private theorem box27686_23_gram313_run : box27686_23_gram311_right.bind (run row27686Orientation.signs 90 0x6532537152712130321063b9b3985296b376b79475a3987396739573927321739743b792769296726352713298719571a37153714371527132719231732197409140213063209210321087a375a32173974391439043607271327032a37153714371327140717031732163212130321075a321734072713275a142713271954142317031732192302130321043a7217371327032a4715471a3717321213032102173713273212130321021732130321021733270) = box27686_23_gram313_run64 :=
  run_from_eq row27686Orientation.signs 32 58 0x6532537152712130321063b9b3985296b376b79475a3987396739573927321739743b792769296726352713298719571a37153714371527132719231732197409140213063209210321087a375a32173974391439043607271327032a37153714371327140717031732163212130321075a321734072713275a142713271954142317031732192302130321043a7217371327032a4715471a3717321213032102173713273212130321021732130321021733270 box27686_23_gram313_run0_eq (run_from_eq row27686Orientation.signs 32 26 0x6532537152712130321063b9b3985296b376b79475a3987396739573927321739743b792769296726352713298719571a37153714371527132719231732197409140213063209210321087a375a32173974391439043607271327032a37153714371327140717031732163212130321075a32173 box27686_23_gram313_run32_eq (box27686_23_gram313_run64_eq))

def box27686_23_gram313 : Tree 12 := .close 90 0x6532537152712130321063b9b3985296b376b79475a3987396739573927321739743b792769296726352713298719571a37153714371527132719231732197409140213063209210321087a375a32173974391439043607271327032a37153714371327140717031732163212130321075a321734072713275a142713271954142317031732192302130321043a7217371327032a4715471a3717321213032102173713273212130321021732130321021733270
private theorem box27686_23_gram313_checked : box27686_23_gram313.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram311_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram313_run (by decide +kernel)

def box27686_23_gram311 : Tree 12 := .split 0 0x0 3 7 (-52174765499981) box27686_23_gram312 box27686_23_gram313
private theorem box27686_23_gram311_checked : box27686_23_gram311.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram307_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram311_run box27686_23_gram311_left_eq box27686_23_gram311_right_eq box27686_23_gram312_checked box27686_23_gram313_checked

def box27686_23_gram307 : Tree 12 := .split 6 0x213070323270703232707031 1 10 (71586646132273) box27686_23_gram308 box27686_23_gram311
private theorem box27686_23_gram307_checked : box27686_23_gram307.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram279_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram307_run box27686_23_gram307_left_eq box27686_23_gram307_right_eq box27686_23_gram308_checked box27686_23_gram311_checked

def box27686_23_gram279 : Tree 12 := .split 0 0x0 1 7 (-71586646132274) box27686_23_gram280 box27686_23_gram307
theorem box27686_23_gram279_checked : box27686_23_gram279.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram278_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram279_run box27686_23_gram279_left_eq box27686_23_gram279_right_eq box27686_23_gram280_checked box27686_23_gram307_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
