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
private theorem box27686_12_gram205_run : box27686_12_gram204_left.bind (run row27686Orientation.signs 0 0x0) = box27686_12_gram204_left :=
  run_from_zero row27686Orientation.signs 0 box27686_12_gram204_left

private def box27686_12_gram205_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram204_left 0 0 1 7 (-66595385197878) false).map Grid.toRows)
private def box27686_12_gram205_left : Option (Grid 12) := box27686_12_gram205_leftRows.map Grid.ofRows
private theorem box27686_12_gram205_left_eq : splitChild? row27686Orientation.signs box27686_12_gram204_left 0 0 1 7 (-66595385197878) false = box27686_12_gram205_left := by decide +kernel

private def box27686_12_gram205_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram204_left 0 0 1 7 (-66595385197878) true).map Grid.toRows)
private def box27686_12_gram205_right : Option (Grid 12) := box27686_12_gram205_rightRows.map Grid.ofRows
private theorem box27686_12_gram205_right_eq : splitChild? row27686Orientation.signs box27686_12_gram204_left 0 0 1 7 (-66595385197878) true = box27686_12_gram205_right := by decide +kernel

private theorem box27686_12_gram206_run : box27686_12_gram205_left.bind (run row27686Orientation.signs 0 0x0) = box27686_12_gram205_left :=
  run_from_zero row27686Orientation.signs 0 box27686_12_gram205_left

private def box27686_12_gram206_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram205_left 0 0 1 10 (66595385197877) false).map Grid.toRows)
private def box27686_12_gram206_left : Option (Grid 12) := box27686_12_gram206_leftRows.map Grid.ofRows
private theorem box27686_12_gram206_left_eq : splitChild? row27686Orientation.signs box27686_12_gram205_left 0 0 1 10 (66595385197877) false = box27686_12_gram206_left := by decide +kernel

private def box27686_12_gram206_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram205_left 0 0 1 10 (66595385197877) true).map Grid.toRows)
private def box27686_12_gram206_right : Option (Grid 12) := box27686_12_gram206_rightRows.map Grid.ofRows
private theorem box27686_12_gram206_right_eq : splitChild? row27686Orientation.signs box27686_12_gram205_left 0 0 1 10 (66595385197877) true = box27686_12_gram206_right := by decide +kernel

private def box27686_12_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram206_left.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
private def box27686_12_gram207_run0 : Option (Grid 12) := box27686_12_gram207_run0Rows.map Grid.ofRows
private theorem box27686_12_gram207_run0_eq : (box27686_12_gram206_left.bind (run row27686Orientation.signs 1 0xa471)) = box27686_12_gram207_run0 := by decide +kernel

private theorem box27686_12_gram207_run : box27686_12_gram206_left.bind (run row27686Orientation.signs 1 0xa471) = box27686_12_gram207_run0 :=
  box27686_12_gram207_run0_eq

private def box27686_12_gram207_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram207_run0 0 0 3 7 (-57675963514456) false).map Grid.toRows)
private def box27686_12_gram207_left : Option (Grid 12) := box27686_12_gram207_leftRows.map Grid.ofRows
private theorem box27686_12_gram207_left_eq : splitChild? row27686Orientation.signs box27686_12_gram207_run0 0 0 3 7 (-57675963514456) false = box27686_12_gram207_left := by decide +kernel

private def box27686_12_gram207_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram207_run0 0 0 3 7 (-57675963514456) true).map Grid.toRows)
private def box27686_12_gram207_right : Option (Grid 12) := box27686_12_gram207_rightRows.map Grid.ofRows
private theorem box27686_12_gram207_right_eq : splitChild? row27686Orientation.signs box27686_12_gram207_run0 0 0 3 7 (-57675963514456) true = box27686_12_gram207_right := by decide +kernel

private def box27686_12_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram207_left.bind (run row27686Orientation.signs 4 0x84a743a787a18731))).map Grid.toRows)
private def box27686_12_gram208_run0 : Option (Grid 12) := box27686_12_gram208_run0Rows.map Grid.ofRows
private theorem box27686_12_gram208_run0_eq : (box27686_12_gram207_left.bind (run row27686Orientation.signs 4 0x84a743a787a18731)) = box27686_12_gram208_run0 := by decide +kernel

private theorem box27686_12_gram208_run : box27686_12_gram207_left.bind (run row27686Orientation.signs 4 0x84a743a787a18731) = box27686_12_gram208_run0 :=
  box27686_12_gram208_run0_eq

private def box27686_12_gram208_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram208_run0 0 0 1 7 (-89861023753828) false).map Grid.toRows)
private def box27686_12_gram208_left : Option (Grid 12) := box27686_12_gram208_leftRows.map Grid.ofRows
private theorem box27686_12_gram208_left_eq : splitChild? row27686Orientation.signs box27686_12_gram208_run0 0 0 1 7 (-89861023753828) false = box27686_12_gram208_left := by decide +kernel

private def box27686_12_gram208_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram208_run0 0 0 1 7 (-89861023753828) true).map Grid.toRows)
private def box27686_12_gram208_right : Option (Grid 12) := box27686_12_gram208_rightRows.map Grid.ofRows
private theorem box27686_12_gram208_right_eq : splitChild? row27686Orientation.signs box27686_12_gram208_run0 0 0 1 7 (-89861023753828) true = box27686_12_gram208_right := by decide +kernel

private def box27686_12_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram208_left.bind (run row27686Orientation.signs 5 0x71434381847143717341))).map Grid.toRows)
private def box27686_12_gram209_run0 : Option (Grid 12) := box27686_12_gram209_run0Rows.map Grid.ofRows
private theorem box27686_12_gram209_run0_eq : (box27686_12_gram208_left.bind (run row27686Orientation.signs 5 0x71434381847143717341)) = box27686_12_gram209_run0 := by decide +kernel

private theorem box27686_12_gram209_run : box27686_12_gram208_left.bind (run row27686Orientation.signs 5 0x71434381847143717341) = box27686_12_gram209_run0 :=
  box27686_12_gram209_run0_eq

def box27686_12_gram209 : Tree 12 := .close 5 0x71434381847143717341
private theorem box27686_12_gram209_checked : box27686_12_gram209.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram208_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram209_run (by decide +kernel)

private def box27686_12_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram208_right.bind (run row27686Orientation.signs 7 0x8073804343818471437173417031))).map Grid.toRows)
private def box27686_12_gram210_run0 : Option (Grid 12) := box27686_12_gram210_run0Rows.map Grid.ofRows
private theorem box27686_12_gram210_run0_eq : (box27686_12_gram208_right.bind (run row27686Orientation.signs 7 0x8073804343818471437173417031)) = box27686_12_gram210_run0 := by decide +kernel

private theorem box27686_12_gram210_run : box27686_12_gram208_right.bind (run row27686Orientation.signs 7 0x8073804343818471437173417031) = box27686_12_gram210_run0 :=
  box27686_12_gram210_run0_eq

def box27686_12_gram210 : Tree 12 := .close 7 0x8073804343818471437173417031
private theorem box27686_12_gram210_checked : box27686_12_gram210.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram208_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram210_run (by decide +kernel)

def box27686_12_gram208 : Tree 12 := .split 4 0x84a743a787a18731 1 7 (-89861023753828) box27686_12_gram209 box27686_12_gram210
private theorem box27686_12_gram208_checked : box27686_12_gram208.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram207_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram208_run box27686_12_gram208_left_eq box27686_12_gram208_right_eq box27686_12_gram209_checked box27686_12_gram210_checked

private theorem box27686_12_gram211_run : box27686_12_gram207_right.bind (run row27686Orientation.signs 0 0x0) = box27686_12_gram207_right :=
  run_from_zero row27686Orientation.signs 0 box27686_12_gram207_right

private def box27686_12_gram211_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram207_right 0 0 1 7 (-89861023753828) false).map Grid.toRows)
private def box27686_12_gram211_left : Option (Grid 12) := box27686_12_gram211_leftRows.map Grid.ofRows
private theorem box27686_12_gram211_left_eq : splitChild? row27686Orientation.signs box27686_12_gram207_right 0 0 1 7 (-89861023753828) false = box27686_12_gram211_left := by decide +kernel

private def box27686_12_gram211_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram207_right 0 0 1 7 (-89861023753828) true).map Grid.toRows)
private def box27686_12_gram211_right : Option (Grid 12) := box27686_12_gram211_rightRows.map Grid.ofRows
private theorem box27686_12_gram211_right_eq : splitChild? row27686Orientation.signs box27686_12_gram207_right 0 0 1 7 (-89861023753828) true = box27686_12_gram211_right := by decide +kernel

private def box27686_12_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram211_left.bind (run row27686Orientation.signs 5 0x71434371439191749731))).map Grid.toRows)
private def box27686_12_gram212_run0 : Option (Grid 12) := box27686_12_gram212_run0Rows.map Grid.ofRows
private theorem box27686_12_gram212_run0_eq : (box27686_12_gram211_left.bind (run row27686Orientation.signs 5 0x71434371439191749731)) = box27686_12_gram212_run0 := by decide +kernel

private theorem box27686_12_gram212_run : box27686_12_gram211_left.bind (run row27686Orientation.signs 5 0x71434371439191749731) = box27686_12_gram212_run0 :=
  box27686_12_gram212_run0_eq

def box27686_12_gram212 : Tree 12 := .close 5 0x71434371439191749731
private theorem box27686_12_gram212_checked : box27686_12_gram212.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram211_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram212_run (by decide +kernel)

private def box27686_12_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram211_right.bind (run row27686Orientation.signs 25 0x8074849380738091409184714371734170949174849397839873703287a143919871974132709174817387a1973187317031))).map Grid.toRows)
private def box27686_12_gram213_run0 : Option (Grid 12) := box27686_12_gram213_run0Rows.map Grid.ofRows
private theorem box27686_12_gram213_run0_eq : (box27686_12_gram211_right.bind (run row27686Orientation.signs 25 0x8074849380738091409184714371734170949174849397839873703287a143919871974132709174817387a1973187317031)) = box27686_12_gram213_run0 := by decide +kernel

private theorem box27686_12_gram213_run : box27686_12_gram211_right.bind (run row27686Orientation.signs 25 0x8074849380738091409184714371734170949174849397839873703287a143919871974132709174817387a1973187317031) = box27686_12_gram213_run0 :=
  box27686_12_gram213_run0_eq

def box27686_12_gram213 : Tree 12 := .close 25 0x8074849380738091409184714371734170949174849397839873703287a143919871974132709174817387a1973187317031
private theorem box27686_12_gram213_checked : box27686_12_gram213.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram211_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram213_run (by decide +kernel)

def box27686_12_gram211 : Tree 12 := .split 0 0x0 1 7 (-89861023753828) box27686_12_gram212 box27686_12_gram213
private theorem box27686_12_gram211_checked : box27686_12_gram211.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram207_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram211_run box27686_12_gram211_left_eq box27686_12_gram211_right_eq box27686_12_gram212_checked box27686_12_gram213_checked

def box27686_12_gram207 : Tree 12 := .split 1 0xa471 3 7 (-57675963514456) box27686_12_gram208 box27686_12_gram211
private theorem box27686_12_gram207_checked : box27686_12_gram207.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram206_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram207_run box27686_12_gram207_left_eq box27686_12_gram207_right_eq box27686_12_gram208_checked box27686_12_gram211_checked

private def box27686_12_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram206_right.bind (run row27686Orientation.signs 1 0xa371))).map Grid.toRows)
private def box27686_12_gram214_run0 : Option (Grid 12) := box27686_12_gram214_run0Rows.map Grid.ofRows
private theorem box27686_12_gram214_run0_eq : (box27686_12_gram206_right.bind (run row27686Orientation.signs 1 0xa371)) = box27686_12_gram214_run0 := by decide +kernel

private theorem box27686_12_gram214_run : box27686_12_gram206_right.bind (run row27686Orientation.signs 1 0xa371) = box27686_12_gram214_run0 :=
  box27686_12_gram214_run0_eq

private def box27686_12_gram214_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram214_run0 0 0 3 7 (-57675963514456) false).map Grid.toRows)
private def box27686_12_gram214_left : Option (Grid 12) := box27686_12_gram214_leftRows.map Grid.ofRows
private theorem box27686_12_gram214_left_eq : splitChild? row27686Orientation.signs box27686_12_gram214_run0 0 0 3 7 (-57675963514456) false = box27686_12_gram214_left := by decide +kernel

private def box27686_12_gram214_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram214_run0 0 0 3 7 (-57675963514456) true).map Grid.toRows)
private def box27686_12_gram214_right : Option (Grid 12) := box27686_12_gram214_rightRows.map Grid.ofRows
private theorem box27686_12_gram214_right_eq : splitChild? row27686Orientation.signs box27686_12_gram214_run0 0 0 3 7 (-57675963514456) true = box27686_12_gram214_right := by decide +kernel

private theorem box27686_12_gram215_run : box27686_12_gram214_left.bind (run row27686Orientation.signs 0 0x0) = box27686_12_gram214_left :=
  run_from_zero row27686Orientation.signs 0 box27686_12_gram214_left

private def box27686_12_gram215_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram214_left 0 0 1 10 (89861023753827) false).map Grid.toRows)
private def box27686_12_gram215_left : Option (Grid 12) := box27686_12_gram215_leftRows.map Grid.ofRows
private theorem box27686_12_gram215_left_eq : splitChild? row27686Orientation.signs box27686_12_gram214_left 0 0 1 10 (89861023753827) false = box27686_12_gram215_left := by decide +kernel

private def box27686_12_gram215_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram214_left 0 0 1 10 (89861023753827) true).map Grid.toRows)
private def box27686_12_gram215_right : Option (Grid 12) := box27686_12_gram215_rightRows.map Grid.ofRows
private theorem box27686_12_gram215_right_eq : splitChild? row27686Orientation.signs box27686_12_gram214_left 0 0 1 10 (89861023753827) true = box27686_12_gram215_right := by decide +kernel

private def box27686_12_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram215_left.bind (run row27686Orientation.signs 7 0x714343717341437575a154a1a471))).map Grid.toRows)
private def box27686_12_gram216_run0 : Option (Grid 12) := box27686_12_gram216_run0Rows.map Grid.ofRows
private theorem box27686_12_gram216_run0_eq : (box27686_12_gram215_left.bind (run row27686Orientation.signs 7 0x714343717341437575a154a1a471)) = box27686_12_gram216_run0 := by decide +kernel

private theorem box27686_12_gram216_run : box27686_12_gram215_left.bind (run row27686Orientation.signs 7 0x714343717341437575a154a1a471) = box27686_12_gram216_run0 :=
  box27686_12_gram216_run0_eq

def box27686_12_gram216 : Tree 12 := .close 7 0x714343717341437575a154a1a471
private theorem box27686_12_gram216_checked : box27686_12_gram216.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram215_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram216_run (by decide +kernel)

private def box27686_12_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram215_right.bind (run row27686Orientation.signs 7 0x714343717341437575a154a1a471))).map Grid.toRows)
private def box27686_12_gram217_run0 : Option (Grid 12) := box27686_12_gram217_run0Rows.map Grid.ofRows
private theorem box27686_12_gram217_run0_eq : (box27686_12_gram215_right.bind (run row27686Orientation.signs 7 0x714343717341437575a154a1a471)) = box27686_12_gram217_run0 := by decide +kernel

private theorem box27686_12_gram217_run : box27686_12_gram215_right.bind (run row27686Orientation.signs 7 0x714343717341437575a154a1a471) = box27686_12_gram217_run0 :=
  box27686_12_gram217_run0_eq

def box27686_12_gram217 : Tree 12 := .close 7 0x714343717341437575a154a1a471
private theorem box27686_12_gram217_checked : box27686_12_gram217.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram215_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram217_run (by decide +kernel)

def box27686_12_gram215 : Tree 12 := .split 0 0x0 1 10 (89861023753827) box27686_12_gram216 box27686_12_gram217
private theorem box27686_12_gram215_checked : box27686_12_gram215.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram214_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram215_run box27686_12_gram215_left_eq box27686_12_gram215_right_eq box27686_12_gram216_checked box27686_12_gram217_checked

private def box27686_12_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram214_right.bind (run row27686Orientation.signs 1 0x87a3))).map Grid.toRows)
private def box27686_12_gram218_run0 : Option (Grid 12) := box27686_12_gram218_run0Rows.map Grid.ofRows
private theorem box27686_12_gram218_run0_eq : (box27686_12_gram214_right.bind (run row27686Orientation.signs 1 0x87a3)) = box27686_12_gram218_run0 := by decide +kernel

private theorem box27686_12_gram218_run : box27686_12_gram214_right.bind (run row27686Orientation.signs 1 0x87a3) = box27686_12_gram218_run0 :=
  box27686_12_gram218_run0_eq

private def box27686_12_gram218_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram218_run0 0 0 1 10 (89861023753827) false).map Grid.toRows)
private def box27686_12_gram218_left : Option (Grid 12) := box27686_12_gram218_leftRows.map Grid.ofRows
private theorem box27686_12_gram218_left_eq : splitChild? row27686Orientation.signs box27686_12_gram218_run0 0 0 1 10 (89861023753827) false = box27686_12_gram218_left := by decide +kernel

private def box27686_12_gram218_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram218_run0 0 0 1 10 (89861023753827) true).map Grid.toRows)
private def box27686_12_gram218_right : Option (Grid 12) := box27686_12_gram218_rightRows.map Grid.ofRows
private theorem box27686_12_gram218_right_eq : splitChild? row27686Orientation.signs box27686_12_gram218_run0 0 0 1 10 (89861023753827) true = box27686_12_gram218_right := by decide +kernel

private def box27686_12_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram218_left.bind (run row27686Orientation.signs 32 0x31747143437173207094718484939783987197419174978387a198719741917497838173987197419174978387a19871974191409783817387a1983140318173914387a143714375817387a175a154a1a471))).map Grid.toRows)
private def box27686_12_gram219_run0 : Option (Grid 12) := box27686_12_gram219_run0Rows.map Grid.ofRows
private theorem box27686_12_gram219_run0_eq : (box27686_12_gram218_left.bind (run row27686Orientation.signs 32 0x31747143437173207094718484939783987197419174978387a198719741917497838173987197419174978387a19871974191409783817387a1983140318173914387a143714375817387a175a154a1a471)) = box27686_12_gram219_run0 := by decide +kernel

private def box27686_12_gram219_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram219_run0.bind (run row27686Orientation.signs 9 0x317471434371732070947184849397839871))).map Grid.toRows)
private def box27686_12_gram219_run32 : Option (Grid 12) := box27686_12_gram219_run32Rows.map Grid.ofRows
private theorem box27686_12_gram219_run32_eq : (box27686_12_gram219_run0.bind (run row27686Orientation.signs 9 0x317471434371732070947184849397839871)) = box27686_12_gram219_run32 := by decide +kernel

private theorem box27686_12_gram219_run : box27686_12_gram218_left.bind (run row27686Orientation.signs 41 0x31747143437173207094718484939783987197419174978387a198719741917497838173987197419174978387a19871974191409783817387a1983140318173914387a143714375817387a175a154a1a471) = box27686_12_gram219_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x31747143437173207094718484939783987197419174978387a198719741917497838173987197419174978387a19871974191409783817387a1983140318173914387a143714375817387a175a154a1a471 box27686_12_gram219_run0_eq (box27686_12_gram219_run32_eq)

def box27686_12_gram219 : Tree 12 := .close 41 0x31747143437173207094718484939783987197419174978387a198719741917497838173987197419174978387a19871974191409783817387a1983140318173914387a143714375817387a175a154a1a471
private theorem box27686_12_gram219_checked : box27686_12_gram219.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram218_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram219_run (by decide +kernel)

private def box27686_12_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram218_right.bind (run row27686Orientation.signs 4 0x437575a154a1a471))).map Grid.toRows)
private def box27686_12_gram220_run0 : Option (Grid 12) := box27686_12_gram220_run0Rows.map Grid.ofRows
private theorem box27686_12_gram220_run0_eq : (box27686_12_gram218_right.bind (run row27686Orientation.signs 4 0x437575a154a1a471)) = box27686_12_gram220_run0 := by decide +kernel

private theorem box27686_12_gram220_run : box27686_12_gram218_right.bind (run row27686Orientation.signs 4 0x437575a154a1a471) = box27686_12_gram220_run0 :=
  box27686_12_gram220_run0_eq

private def box27686_12_gram220_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram220_run0 0 0 1 7 (-89861023753828) false).map Grid.toRows)
private def box27686_12_gram220_left : Option (Grid 12) := box27686_12_gram220_leftRows.map Grid.ofRows
private theorem box27686_12_gram220_left_eq : splitChild? row27686Orientation.signs box27686_12_gram220_run0 0 0 1 7 (-89861023753828) false = box27686_12_gram220_left := by decide +kernel

private def box27686_12_gram220_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram220_run0 0 0 1 7 (-89861023753828) true).map Grid.toRows)
private def box27686_12_gram220_right : Option (Grid 12) := box27686_12_gram220_rightRows.map Grid.ofRows
private theorem box27686_12_gram220_right_eq : splitChild? row27686Orientation.signs box27686_12_gram220_run0 0 0 1 7 (-89861023753828) true = box27686_12_gram220_right := by decide +kernel

private def box27686_12_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram220_left.bind (run row27686Orientation.signs 2 0x71434371))).map Grid.toRows)
private def box27686_12_gram221_run0 : Option (Grid 12) := box27686_12_gram221_run0Rows.map Grid.ofRows
private theorem box27686_12_gram221_run0_eq : (box27686_12_gram220_left.bind (run row27686Orientation.signs 2 0x71434371)) = box27686_12_gram221_run0 := by decide +kernel

private theorem box27686_12_gram221_run : box27686_12_gram220_left.bind (run row27686Orientation.signs 2 0x71434371) = box27686_12_gram221_run0 :=
  box27686_12_gram221_run0_eq

def box27686_12_gram221 : Tree 12 := .close 2 0x71434371
private theorem box27686_12_gram221_checked : box27686_12_gram221.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram220_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram221_run (by decide +kernel)

private def box27686_12_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram220_right.bind (run row27686Orientation.signs 2 0x31744371))).map Grid.toRows)
private def box27686_12_gram222_run0 : Option (Grid 12) := box27686_12_gram222_run0Rows.map Grid.ofRows
private theorem box27686_12_gram222_run0_eq : (box27686_12_gram220_right.bind (run row27686Orientation.signs 2 0x31744371)) = box27686_12_gram222_run0 := by decide +kernel

private theorem box27686_12_gram222_run : box27686_12_gram220_right.bind (run row27686Orientation.signs 2 0x31744371) = box27686_12_gram222_run0 :=
  box27686_12_gram222_run0_eq

def box27686_12_gram222 : Tree 12 := .close 2 0x31744371
private theorem box27686_12_gram222_checked : box27686_12_gram222.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram220_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram222_run (by decide +kernel)

def box27686_12_gram220 : Tree 12 := .split 4 0x437575a154a1a471 1 7 (-89861023753828) box27686_12_gram221 box27686_12_gram222
private theorem box27686_12_gram220_checked : box27686_12_gram220.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram218_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram220_run box27686_12_gram220_left_eq box27686_12_gram220_right_eq box27686_12_gram221_checked box27686_12_gram222_checked

def box27686_12_gram218 : Tree 12 := .split 1 0x87a3 1 10 (89861023753827) box27686_12_gram219 box27686_12_gram220
private theorem box27686_12_gram218_checked : box27686_12_gram218.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram214_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram218_run box27686_12_gram218_left_eq box27686_12_gram218_right_eq box27686_12_gram219_checked box27686_12_gram220_checked

def box27686_12_gram214 : Tree 12 := .split 1 0xa371 3 7 (-57675963514456) box27686_12_gram215 box27686_12_gram218
private theorem box27686_12_gram214_checked : box27686_12_gram214.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram206_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram214_run box27686_12_gram214_left_eq box27686_12_gram214_right_eq box27686_12_gram215_checked box27686_12_gram218_checked

def box27686_12_gram206 : Tree 12 := .split 0 0x0 1 10 (66595385197877) box27686_12_gram207 box27686_12_gram214
private theorem box27686_12_gram206_checked : box27686_12_gram206.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram205_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram206_run box27686_12_gram206_left_eq box27686_12_gram206_right_eq box27686_12_gram207_checked box27686_12_gram214_checked

private def box27686_12_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram205_right.bind (run row27686Orientation.signs 5 0x21307032327070327031))).map Grid.toRows)
private def box27686_12_gram223_run0 : Option (Grid 12) := box27686_12_gram223_run0Rows.map Grid.ofRows
private theorem box27686_12_gram223_run0_eq : (box27686_12_gram205_right.bind (run row27686Orientation.signs 5 0x21307032327070327031)) = box27686_12_gram223_run0 := by decide +kernel

private theorem box27686_12_gram223_run : box27686_12_gram205_right.bind (run row27686Orientation.signs 5 0x21307032327070327031) = box27686_12_gram223_run0 :=
  box27686_12_gram223_run0_eq

private def box27686_12_gram223_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram223_run0 0 0 1 10 (66595385197877) false).map Grid.toRows)
private def box27686_12_gram223_left : Option (Grid 12) := box27686_12_gram223_leftRows.map Grid.ofRows
private theorem box27686_12_gram223_left_eq : splitChild? row27686Orientation.signs box27686_12_gram223_run0 0 0 1 10 (66595385197877) false = box27686_12_gram223_left := by decide +kernel

private def box27686_12_gram223_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram223_run0 0 0 1 10 (66595385197877) true).map Grid.toRows)
private def box27686_12_gram223_right : Option (Grid 12) := box27686_12_gram223_rightRows.map Grid.ofRows
private theorem box27686_12_gram223_right_eq : splitChild? row27686Orientation.signs box27686_12_gram223_run0 0 0 1 10 (66595385197877) true = box27686_12_gram223_right := by decide +kernel

private theorem box27686_12_gram224_run : box27686_12_gram223_left.bind (run row27686Orientation.signs 0 0x0) = box27686_12_gram223_left :=
  run_from_zero row27686Orientation.signs 0 box27686_12_gram223_left

private def box27686_12_gram224_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram223_left 0 0 3 7 (-57675963514456) false).map Grid.toRows)
private def box27686_12_gram224_left : Option (Grid 12) := box27686_12_gram224_leftRows.map Grid.ofRows
private theorem box27686_12_gram224_left_eq : splitChild? row27686Orientation.signs box27686_12_gram223_left 0 0 3 7 (-57675963514456) false = box27686_12_gram224_left := by decide +kernel

private def box27686_12_gram224_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram223_left 0 0 3 7 (-57675963514456) true).map Grid.toRows)
private def box27686_12_gram224_right : Option (Grid 12) := box27686_12_gram224_rightRows.map Grid.ofRows
private theorem box27686_12_gram224_right_eq : splitChild? row27686Orientation.signs box27686_12_gram223_left 0 0 3 7 (-57675963514456) true = box27686_12_gram224_right := by decide +kernel

private def box27686_12_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram224_left.bind (run row27686Orientation.signs 12 0x702121702130712032102173703232702130703270313270))).map Grid.toRows)
private def box27686_12_gram225_run0 : Option (Grid 12) := box27686_12_gram225_run0Rows.map Grid.ofRows
private theorem box27686_12_gram225_run0_eq : (box27686_12_gram224_left.bind (run row27686Orientation.signs 12 0x702121702130712032102173703232702130703270313270)) = box27686_12_gram225_run0 := by decide +kernel

private theorem box27686_12_gram225_run : box27686_12_gram224_left.bind (run row27686Orientation.signs 12 0x702121702130712032102173703232702130703270313270) = box27686_12_gram225_run0 :=
  box27686_12_gram225_run0_eq

def box27686_12_gram225 : Tree 12 := .close 12 0x702121702130712032102173703232702130703270313270
private theorem box27686_12_gram225_checked : box27686_12_gram225.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram224_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram225_run (by decide +kernel)

private def box27686_12_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram224_right.bind (run row27686Orientation.signs 8 0x10737032327173212130321021733270))).map Grid.toRows)
private def box27686_12_gram226_run0 : Option (Grid 12) := box27686_12_gram226_run0Rows.map Grid.ofRows
private theorem box27686_12_gram226_run0_eq : (box27686_12_gram224_right.bind (run row27686Orientation.signs 8 0x10737032327173212130321021733270)) = box27686_12_gram226_run0 := by decide +kernel

private theorem box27686_12_gram226_run : box27686_12_gram224_right.bind (run row27686Orientation.signs 8 0x10737032327173212130321021733270) = box27686_12_gram226_run0 :=
  box27686_12_gram226_run0_eq

def box27686_12_gram226 : Tree 12 := .close 8 0x10737032327173212130321021733270
private theorem box27686_12_gram226_checked : box27686_12_gram226.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram224_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram226_run (by decide +kernel)

def box27686_12_gram224 : Tree 12 := .split 0 0x0 3 7 (-57675963514456) box27686_12_gram225 box27686_12_gram226
private theorem box27686_12_gram224_checked : box27686_12_gram224.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram223_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram224_run box27686_12_gram224_left_eq box27686_12_gram224_right_eq box27686_12_gram225_checked box27686_12_gram226_checked

private theorem box27686_12_gram227_run : box27686_12_gram223_right.bind (run row27686Orientation.signs 0 0x0) = box27686_12_gram223_right :=
  run_from_zero row27686Orientation.signs 0 box27686_12_gram223_right

private def box27686_12_gram227_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram223_right 0 0 3 7 (-57675963514456) false).map Grid.toRows)
private def box27686_12_gram227_left : Option (Grid 12) := box27686_12_gram227_leftRows.map Grid.ofRows
private theorem box27686_12_gram227_left_eq : splitChild? row27686Orientation.signs box27686_12_gram223_right 0 0 3 7 (-57675963514456) false = box27686_12_gram227_left := by decide +kernel

private def box27686_12_gram227_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram223_right 0 0 3 7 (-57675963514456) true).map Grid.toRows)
private def box27686_12_gram227_right : Option (Grid 12) := box27686_12_gram227_rightRows.map Grid.ofRows
private theorem box27686_12_gram227_right_eq : splitChild? row27686Orientation.signs box27686_12_gram223_right 0 0 3 7 (-57675963514456) true = box27686_12_gram227_right := by decide +kernel

private def box27686_12_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram227_left.bind (run row27686Orientation.signs 12 0x702121702130712032102173703232702130703270313270))).map Grid.toRows)
private def box27686_12_gram228_run0 : Option (Grid 12) := box27686_12_gram228_run0Rows.map Grid.ofRows
private theorem box27686_12_gram228_run0_eq : (box27686_12_gram227_left.bind (run row27686Orientation.signs 12 0x702121702130712032102173703232702130703270313270)) = box27686_12_gram228_run0 := by decide +kernel

private theorem box27686_12_gram228_run : box27686_12_gram227_left.bind (run row27686Orientation.signs 12 0x702121702130712032102173703232702130703270313270) = box27686_12_gram228_run0 :=
  box27686_12_gram228_run0_eq

def box27686_12_gram228 : Tree 12 := .close 12 0x702121702130712032102173703232702130703270313270
private theorem box27686_12_gram228_checked : box27686_12_gram228.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram227_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram228_run (by decide +kernel)

private def box27686_12_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram227_right.bind (run row27686Orientation.signs 8 0x10737032327173212130321021733270))).map Grid.toRows)
private def box27686_12_gram229_run0 : Option (Grid 12) := box27686_12_gram229_run0Rows.map Grid.ofRows
private theorem box27686_12_gram229_run0_eq : (box27686_12_gram227_right.bind (run row27686Orientation.signs 8 0x10737032327173212130321021733270)) = box27686_12_gram229_run0 := by decide +kernel

private theorem box27686_12_gram229_run : box27686_12_gram227_right.bind (run row27686Orientation.signs 8 0x10737032327173212130321021733270) = box27686_12_gram229_run0 :=
  box27686_12_gram229_run0_eq

def box27686_12_gram229 : Tree 12 := .close 8 0x10737032327173212130321021733270
private theorem box27686_12_gram229_checked : box27686_12_gram229.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram227_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram229_run (by decide +kernel)

def box27686_12_gram227 : Tree 12 := .split 0 0x0 3 7 (-57675963514456) box27686_12_gram228 box27686_12_gram229
private theorem box27686_12_gram227_checked : box27686_12_gram227.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram223_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram227_run box27686_12_gram227_left_eq box27686_12_gram227_right_eq box27686_12_gram228_checked box27686_12_gram229_checked

def box27686_12_gram223 : Tree 12 := .split 5 0x21307032327070327031 1 10 (66595385197877) box27686_12_gram224 box27686_12_gram227
private theorem box27686_12_gram223_checked : box27686_12_gram223.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram205_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram223_run box27686_12_gram223_left_eq box27686_12_gram223_right_eq box27686_12_gram224_checked box27686_12_gram227_checked

def box27686_12_gram205 : Tree 12 := .split 0 0x0 1 7 (-66595385197878) box27686_12_gram206 box27686_12_gram223
theorem box27686_12_gram205_checked : box27686_12_gram205.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram204_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram205_run box27686_12_gram205_left_eq box27686_12_gram205_right_eq box27686_12_gram206_checked box27686_12_gram223_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
