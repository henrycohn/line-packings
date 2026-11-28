module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box28.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box28.Bounds

/-! # Gram checks for row 27686 on coherence interval 28

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_28_gram300_run : box27686_28_gram299_left.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram299_left :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram299_left

private def box27686_28_gram300_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram299_left 0 0 1 10 (73869947641292) false).map Grid.toRows)
private def box27686_28_gram300_left : Option (Grid 12) := box27686_28_gram300_leftRows.map Grid.ofRows
private theorem box27686_28_gram300_left_eq : splitChild? row27686Orientation.signs box27686_28_gram299_left 0 0 1 10 (73869947641292) false = box27686_28_gram300_left := by decide +kernel

private def box27686_28_gram300_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram299_left 0 0 1 10 (73869947641292) true).map Grid.toRows)
private def box27686_28_gram300_right : Option (Grid 12) := box27686_28_gram300_rightRows.map Grid.ofRows
private theorem box27686_28_gram300_right_eq : splitChild? row27686Orientation.signs box27686_28_gram299_left 0 0 1 10 (73869947641292) true = box27686_28_gram300_right := by decide +kernel

private theorem box27686_28_gram301_run : box27686_28_gram300_left.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram300_left :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram300_left

private def box27686_28_gram301_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram300_left 0 0 3 7 (-49615230648674) false).map Grid.toRows)
private def box27686_28_gram301_left : Option (Grid 12) := box27686_28_gram301_leftRows.map Grid.ofRows
private theorem box27686_28_gram301_left_eq : splitChild? row27686Orientation.signs box27686_28_gram300_left 0 0 3 7 (-49615230648674) false = box27686_28_gram301_left := by decide +kernel

private def box27686_28_gram301_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram300_left 0 0 3 7 (-49615230648674) true).map Grid.toRows)
private def box27686_28_gram301_right : Option (Grid 12) := box27686_28_gram301_rightRows.map Grid.ofRows
private theorem box27686_28_gram301_right_eq : splitChild? row27686Orientation.signs box27686_28_gram300_left 0 0 3 7 (-49615230648674) true = box27686_28_gram301_right := by decide +kernel

private theorem box27686_28_gram302_run : box27686_28_gram301_left.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram301_left :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram301_left

private def box27686_28_gram302_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram301_left 0 0 1 7 (-96415740332584) false).map Grid.toRows)
private def box27686_28_gram302_left : Option (Grid 12) := box27686_28_gram302_leftRows.map Grid.ofRows
private theorem box27686_28_gram302_left_eq : splitChild? row27686Orientation.signs box27686_28_gram301_left 0 0 1 7 (-96415740332584) false = box27686_28_gram302_left := by decide +kernel

private def box27686_28_gram302_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram301_left 0 0 1 7 (-96415740332584) true).map Grid.toRows)
private def box27686_28_gram302_right : Option (Grid 12) := box27686_28_gram302_rightRows.map Grid.ofRows
private theorem box27686_28_gram302_right_eq : splitChild? row27686Orientation.signs box27686_28_gram301_left 0 0 1 7 (-96415740332584) true = box27686_28_gram302_right := by decide +kernel

private def box27686_28_gram303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram302_left.bind (run row27686Orientation.signs 4 0x7341439191749731))).map Grid.toRows)
private def box27686_28_gram303_run0 : Option (Grid 12) := box27686_28_gram303_run0Rows.map Grid.ofRows
private theorem box27686_28_gram303_run0_eq : (box27686_28_gram302_left.bind (run row27686Orientation.signs 4 0x7341439191749731)) = box27686_28_gram303_run0 := by decide +kernel

private theorem box27686_28_gram303_run : box27686_28_gram302_left.bind (run row27686Orientation.signs 4 0x7341439191749731) = box27686_28_gram303_run0 :=
  box27686_28_gram303_run0_eq

def box27686_28_gram303 : Tree 12 := .close 4 0x7341439191749731
private theorem box27686_28_gram303_checked : box27686_28_gram303.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram302_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram303_run (by decide +kernel)

private def box27686_28_gram304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram302_right.bind (run row27686Orientation.signs 6 0x714343717341439191749731))).map Grid.toRows)
private def box27686_28_gram304_run0 : Option (Grid 12) := box27686_28_gram304_run0Rows.map Grid.ofRows
private theorem box27686_28_gram304_run0_eq : (box27686_28_gram302_right.bind (run row27686Orientation.signs 6 0x714343717341439191749731)) = box27686_28_gram304_run0 := by decide +kernel

private theorem box27686_28_gram304_run : box27686_28_gram302_right.bind (run row27686Orientation.signs 6 0x714343717341439191749731) = box27686_28_gram304_run0 :=
  box27686_28_gram304_run0_eq

def box27686_28_gram304 : Tree 12 := .close 6 0x714343717341439191749731
private theorem box27686_28_gram304_checked : box27686_28_gram304.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram302_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram304_run (by decide +kernel)

def box27686_28_gram302 : Tree 12 := .split 0 0x0 1 7 (-96415740332584) box27686_28_gram303 box27686_28_gram304
private theorem box27686_28_gram302_checked : box27686_28_gram302.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram301_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram302_run box27686_28_gram302_left_eq box27686_28_gram302_right_eq box27686_28_gram303_checked box27686_28_gram304_checked

private theorem box27686_28_gram305_run : box27686_28_gram301_right.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram301_right :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram301_right

private def box27686_28_gram305_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram301_right 0 0 1 7 (-96415740332584) false).map Grid.toRows)
private def box27686_28_gram305_left : Option (Grid 12) := box27686_28_gram305_leftRows.map Grid.ofRows
private theorem box27686_28_gram305_left_eq : splitChild? row27686Orientation.signs box27686_28_gram301_right 0 0 1 7 (-96415740332584) false = box27686_28_gram305_left := by decide +kernel

private def box27686_28_gram305_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram301_right 0 0 1 7 (-96415740332584) true).map Grid.toRows)
private def box27686_28_gram305_right : Option (Grid 12) := box27686_28_gram305_rightRows.map Grid.ofRows
private theorem box27686_28_gram305_right_eq : splitChild? row27686Orientation.signs box27686_28_gram301_right 0 0 1 7 (-96415740332584) true = box27686_28_gram305_right := by decide +kernel

private def box27686_28_gram306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram305_left.bind (run row27686Orientation.signs 3 0x87a3a3717031))).map Grid.toRows)
private def box27686_28_gram306_run0 : Option (Grid 12) := box27686_28_gram306_run0Rows.map Grid.ofRows
private theorem box27686_28_gram306_run0_eq : (box27686_28_gram305_left.bind (run row27686Orientation.signs 3 0x87a3a3717031)) = box27686_28_gram306_run0 := by decide +kernel

private theorem box27686_28_gram306_run : box27686_28_gram305_left.bind (run row27686Orientation.signs 3 0x87a3a3717031) = box27686_28_gram306_run0 :=
  box27686_28_gram306_run0_eq

private def box27686_28_gram306_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram306_run0 0 0 1 10 (51324154950001) false).map Grid.toRows)
private def box27686_28_gram306_left : Option (Grid 12) := box27686_28_gram306_leftRows.map Grid.ofRows
private theorem box27686_28_gram306_left_eq : splitChild? row27686Orientation.signs box27686_28_gram306_run0 0 0 1 10 (51324154950001) false = box27686_28_gram306_left := by decide +kernel

private def box27686_28_gram306_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram306_run0 0 0 1 10 (51324154950001) true).map Grid.toRows)
private def box27686_28_gram306_right : Option (Grid 12) := box27686_28_gram306_rightRows.map Grid.ofRows
private theorem box27686_28_gram306_right_eq : splitChild? row27686Orientation.signs box27686_28_gram306_run0 0 0 1 10 (51324154950001) true = box27686_28_gram306_right := by decide +kernel

private def box27686_28_gram307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram306_left.bind (run row27686Orientation.signs 11 0x817484939810807391434371438184a7817387a1a471))).map Grid.toRows)
private def box27686_28_gram307_run0 : Option (Grid 12) := box27686_28_gram307_run0Rows.map Grid.ofRows
private theorem box27686_28_gram307_run0_eq : (box27686_28_gram306_left.bind (run row27686Orientation.signs 11 0x817484939810807391434371438184a7817387a1a471)) = box27686_28_gram307_run0 := by decide +kernel

private theorem box27686_28_gram307_run : box27686_28_gram306_left.bind (run row27686Orientation.signs 11 0x817484939810807391434371438184a7817387a1a471) = box27686_28_gram307_run0 :=
  box27686_28_gram307_run0_eq

def box27686_28_gram307 : Tree 12 := .close 11 0x817484939810807391434371438184a7817387a1a471
private theorem box27686_28_gram307_checked : box27686_28_gram307.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram306_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram307_run (by decide +kernel)

private def box27686_28_gram308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram306_right.bind (run row27686Orientation.signs 15 0x8174849387a1981081738073914387a14371437587a375a154a1a471a371))).map Grid.toRows)
private def box27686_28_gram308_run0 : Option (Grid 12) := box27686_28_gram308_run0Rows.map Grid.ofRows
private theorem box27686_28_gram308_run0_eq : (box27686_28_gram306_right.bind (run row27686Orientation.signs 15 0x8174849387a1981081738073914387a14371437587a375a154a1a471a371)) = box27686_28_gram308_run0 := by decide +kernel

private theorem box27686_28_gram308_run : box27686_28_gram306_right.bind (run row27686Orientation.signs 15 0x8174849387a1981081738073914387a14371437587a375a154a1a471a371) = box27686_28_gram308_run0 :=
  box27686_28_gram308_run0_eq

def box27686_28_gram308 : Tree 12 := .close 15 0x8174849387a1981081738073914387a14371437587a375a154a1a471a371
private theorem box27686_28_gram308_checked : box27686_28_gram308.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram306_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram308_run (by decide +kernel)

def box27686_28_gram306 : Tree 12 := .split 3 0x87a3a3717031 1 10 (51324154950001) box27686_28_gram307 box27686_28_gram308
private theorem box27686_28_gram306_checked : box27686_28_gram306.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram305_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram306_run box27686_28_gram306_left_eq box27686_28_gram306_right_eq box27686_28_gram307_checked box27686_28_gram308_checked

private def box27686_28_gram309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram305_right.bind (run row27686Orientation.signs 11 0x817387a184a7817387a1917487a3a471a37197317031))).map Grid.toRows)
private def box27686_28_gram309_run0 : Option (Grid 12) := box27686_28_gram309_run0Rows.map Grid.ofRows
private theorem box27686_28_gram309_run0_eq : (box27686_28_gram305_right.bind (run row27686Orientation.signs 11 0x817387a184a7817387a1917487a3a471a37197317031)) = box27686_28_gram309_run0 := by decide +kernel

private theorem box27686_28_gram309_run : box27686_28_gram305_right.bind (run row27686Orientation.signs 11 0x817387a184a7817387a1917487a3a471a37197317031) = box27686_28_gram309_run0 :=
  box27686_28_gram309_run0_eq

private def box27686_28_gram309_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram309_run0 0 0 1 10 (51324154950001) false).map Grid.toRows)
private def box27686_28_gram309_left : Option (Grid 12) := box27686_28_gram309_leftRows.map Grid.ofRows
private theorem box27686_28_gram309_left_eq : splitChild? row27686Orientation.signs box27686_28_gram309_run0 0 0 1 10 (51324154950001) false = box27686_28_gram309_left := by decide +kernel

private def box27686_28_gram309_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram309_run0 0 0 1 10 (51324154950001) true).map Grid.toRows)
private def box27686_28_gram309_right : Option (Grid 12) := box27686_28_gram309_rightRows.map Grid.ofRows
private theorem box27686_28_gram309_right_eq : splitChild? row27686Orientation.signs box27686_28_gram309_run0 0 0 1 10 (51324154950001) true = box27686_28_gram309_right := by decide +kernel

private def box27686_28_gram310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram309_left.bind (run row27686Orientation.signs 16 0xa871874171848174849343719840807387a143814081847198318173807387a1))).map Grid.toRows)
private def box27686_28_gram310_run0 : Option (Grid 12) := box27686_28_gram310_run0Rows.map Grid.ofRows
private theorem box27686_28_gram310_run0_eq : (box27686_28_gram309_left.bind (run row27686Orientation.signs 16 0xa871874171848174849343719840807387a143814081847198318173807387a1)) = box27686_28_gram310_run0 := by decide +kernel

private theorem box27686_28_gram310_run : box27686_28_gram309_left.bind (run row27686Orientation.signs 16 0xa871874171848174849343719840807387a143814081847198318173807387a1) = box27686_28_gram310_run0 :=
  box27686_28_gram310_run0_eq

def box27686_28_gram310 : Tree 12 := .close 16 0xa871874171848174849343719840807387a143814081847198318173807387a1
private theorem box27686_28_gram310_checked : box27686_28_gram310.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram309_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram310_run (by decide +kernel)

private def box27686_28_gram311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram309_right.bind (run row27686Orientation.signs 25 0xa18771848174849387a14371874171848174849387a1984098108173914387a18471437143758173807387a175a154a1a471))).map Grid.toRows)
private def box27686_28_gram311_run0 : Option (Grid 12) := box27686_28_gram311_run0Rows.map Grid.ofRows
private theorem box27686_28_gram311_run0_eq : (box27686_28_gram309_right.bind (run row27686Orientation.signs 25 0xa18771848174849387a14371874171848174849387a1984098108173914387a18471437143758173807387a175a154a1a471)) = box27686_28_gram311_run0 := by decide +kernel

private theorem box27686_28_gram311_run : box27686_28_gram309_right.bind (run row27686Orientation.signs 25 0xa18771848174849387a14371874171848174849387a1984098108173914387a18471437143758173807387a175a154a1a471) = box27686_28_gram311_run0 :=
  box27686_28_gram311_run0_eq

def box27686_28_gram311 : Tree 12 := .close 25 0xa18771848174849387a14371874171848174849387a1984098108173914387a18471437143758173807387a175a154a1a471
private theorem box27686_28_gram311_checked : box27686_28_gram311.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram309_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram311_run (by decide +kernel)

def box27686_28_gram309 : Tree 12 := .split 11 0x817387a184a7817387a1917487a3a471a37197317031 1 10 (51324154950001) box27686_28_gram310 box27686_28_gram311
private theorem box27686_28_gram309_checked : box27686_28_gram309.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram305_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram309_run box27686_28_gram309_left_eq box27686_28_gram309_right_eq box27686_28_gram310_checked box27686_28_gram311_checked

def box27686_28_gram305 : Tree 12 := .split 0 0x0 1 7 (-96415740332584) box27686_28_gram306 box27686_28_gram309
private theorem box27686_28_gram305_checked : box27686_28_gram305.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram301_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram305_run box27686_28_gram305_left_eq box27686_28_gram305_right_eq box27686_28_gram306_checked box27686_28_gram309_checked

def box27686_28_gram301 : Tree 12 := .split 0 0x0 3 7 (-49615230648674) box27686_28_gram302 box27686_28_gram305
private theorem box27686_28_gram301_checked : box27686_28_gram301.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram300_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram301_run box27686_28_gram301_left_eq box27686_28_gram301_right_eq box27686_28_gram302_checked box27686_28_gram305_checked

private def box27686_28_gram312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram300_right.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box27686_28_gram312_run0 : Option (Grid 12) := box27686_28_gram312_run0Rows.map Grid.ofRows
private theorem box27686_28_gram312_run0_eq : (box27686_28_gram300_right.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_28_gram312_run0 := by decide +kernel

private theorem box27686_28_gram312_run : box27686_28_gram300_right.bind (run row27686Orientation.signs 1 0x75a1) = box27686_28_gram312_run0 :=
  box27686_28_gram312_run0_eq

private def box27686_28_gram312_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram312_run0 0 0 3 7 (-49615230648674) false).map Grid.toRows)
private def box27686_28_gram312_left : Option (Grid 12) := box27686_28_gram312_leftRows.map Grid.ofRows
private theorem box27686_28_gram312_left_eq : splitChild? row27686Orientation.signs box27686_28_gram312_run0 0 0 3 7 (-49615230648674) false = box27686_28_gram312_left := by decide +kernel

private def box27686_28_gram312_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram312_run0 0 0 3 7 (-49615230648674) true).map Grid.toRows)
private def box27686_28_gram312_right : Option (Grid 12) := box27686_28_gram312_rightRows.map Grid.ofRows
private theorem box27686_28_gram312_right_eq : splitChild? row27686Orientation.signs box27686_28_gram312_run0 0 0 3 7 (-49615230648674) true = box27686_28_gram312_right := by decide +kernel

private def box27686_28_gram313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram312_left.bind (run row27686Orientation.signs 1 0x75a3))).map Grid.toRows)
private def box27686_28_gram313_run0 : Option (Grid 12) := box27686_28_gram313_run0Rows.map Grid.ofRows
private theorem box27686_28_gram313_run0_eq : (box27686_28_gram312_left.bind (run row27686Orientation.signs 1 0x75a3)) = box27686_28_gram313_run0 := by decide +kernel

private theorem box27686_28_gram313_run : box27686_28_gram312_left.bind (run row27686Orientation.signs 1 0x75a3) = box27686_28_gram313_run0 :=
  box27686_28_gram313_run0_eq

private def box27686_28_gram313_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram313_run0 0 0 1 7 (-96415740332584) false).map Grid.toRows)
private def box27686_28_gram313_left : Option (Grid 12) := box27686_28_gram313_leftRows.map Grid.ofRows
private theorem box27686_28_gram313_left_eq : splitChild? row27686Orientation.signs box27686_28_gram313_run0 0 0 1 7 (-96415740332584) false = box27686_28_gram313_left := by decide +kernel

private def box27686_28_gram313_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram313_run0 0 0 1 7 (-96415740332584) true).map Grid.toRows)
private def box27686_28_gram313_right : Option (Grid 12) := box27686_28_gram313_rightRows.map Grid.ofRows
private theorem box27686_28_gram313_right_eq : splitChild? row27686Orientation.signs box27686_28_gram313_run0 0 0 1 7 (-96415740332584) true = box27686_28_gram313_right := by decide +kernel

private def box27686_28_gram314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram313_left.bind (run row27686Orientation.signs 5 0x7341437575a154715371))).map Grid.toRows)
private def box27686_28_gram314_run0 : Option (Grid 12) := box27686_28_gram314_run0Rows.map Grid.ofRows
private theorem box27686_28_gram314_run0_eq : (box27686_28_gram313_left.bind (run row27686Orientation.signs 5 0x7341437575a154715371)) = box27686_28_gram314_run0 := by decide +kernel

private theorem box27686_28_gram314_run : box27686_28_gram313_left.bind (run row27686Orientation.signs 5 0x7341437575a154715371) = box27686_28_gram314_run0 :=
  box27686_28_gram314_run0_eq

def box27686_28_gram314 : Tree 12 := .close 5 0x7341437575a154715371
private theorem box27686_28_gram314_checked : box27686_28_gram314.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram313_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram314_run (by decide +kernel)

private def box27686_28_gram315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram313_right.bind (run row27686Orientation.signs 6 0x71434371734143a7a471a371))).map Grid.toRows)
private def box27686_28_gram315_run0 : Option (Grid 12) := box27686_28_gram315_run0Rows.map Grid.ofRows
private theorem box27686_28_gram315_run0_eq : (box27686_28_gram313_right.bind (run row27686Orientation.signs 6 0x71434371734143a7a471a371)) = box27686_28_gram315_run0 := by decide +kernel

private theorem box27686_28_gram315_run : box27686_28_gram313_right.bind (run row27686Orientation.signs 6 0x71434371734143a7a471a371) = box27686_28_gram315_run0 :=
  box27686_28_gram315_run0_eq

def box27686_28_gram315 : Tree 12 := .close 6 0x71434371734143a7a471a371
private theorem box27686_28_gram315_checked : box27686_28_gram315.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram313_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram315_run (by decide +kernel)

def box27686_28_gram313 : Tree 12 := .split 1 0x75a3 1 7 (-96415740332584) box27686_28_gram314 box27686_28_gram315
private theorem box27686_28_gram313_checked : box27686_28_gram313.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram312_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram313_run box27686_28_gram313_left_eq box27686_28_gram313_right_eq box27686_28_gram314_checked box27686_28_gram315_checked

private theorem box27686_28_gram316_run : box27686_28_gram312_right.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram312_right :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram312_right

private def box27686_28_gram316_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram312_right 0 0 1 7 (-96415740332584) false).map Grid.toRows)
private def box27686_28_gram316_left : Option (Grid 12) := box27686_28_gram316_leftRows.map Grid.ofRows
private theorem box27686_28_gram316_left_eq : splitChild? row27686Orientation.signs box27686_28_gram312_right 0 0 1 7 (-96415740332584) false = box27686_28_gram316_left := by decide +kernel

private def box27686_28_gram316_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram312_right 0 0 1 7 (-96415740332584) true).map Grid.toRows)
private def box27686_28_gram316_right : Option (Grid 12) := box27686_28_gram316_rightRows.map Grid.ofRows
private theorem box27686_28_gram316_right_eq : splitChild? row27686Orientation.signs box27686_28_gram312_right 0 0 1 7 (-96415740332584) true = box27686_28_gram316_right := by decide +kernel

private theorem box27686_28_gram317_run : box27686_28_gram316_left.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram316_left :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram316_left

private def box27686_28_gram317_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram316_left 0 0 1 10 (96415740332583) false).map Grid.toRows)
private def box27686_28_gram317_left : Option (Grid 12) := box27686_28_gram317_leftRows.map Grid.ofRows
private theorem box27686_28_gram317_left_eq : splitChild? row27686Orientation.signs box27686_28_gram316_left 0 0 1 10 (96415740332583) false = box27686_28_gram317_left := by decide +kernel

private def box27686_28_gram317_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram316_left 0 0 1 10 (96415740332583) true).map Grid.toRows)
private def box27686_28_gram317_right : Option (Grid 12) := box27686_28_gram317_rightRows.map Grid.ofRows
private theorem box27686_28_gram317_right_eq : splitChild? row27686Orientation.signs box27686_28_gram316_left 0 0 1 10 (96415740332583) true = box27686_28_gram317_right := by decide +kernel

private def box27686_28_gram318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram317_left.bind (run row27686Orientation.signs 24 0x817487a18174849387a19840849381738073987184719741703184a7914387a143717341437587a375a154a1a471a371))).map Grid.toRows)
private def box27686_28_gram318_run0 : Option (Grid 12) := box27686_28_gram318_run0Rows.map Grid.ofRows
private theorem box27686_28_gram318_run0_eq : (box27686_28_gram317_left.bind (run row27686Orientation.signs 24 0x817487a18174849387a19840849381738073987184719741703184a7914387a143717341437587a375a154a1a471a371)) = box27686_28_gram318_run0 := by decide +kernel

private theorem box27686_28_gram318_run : box27686_28_gram317_left.bind (run row27686Orientation.signs 24 0x817487a18174849387a19840849381738073987184719741703184a7914387a143717341437587a375a154a1a471a371) = box27686_28_gram318_run0 :=
  box27686_28_gram318_run0_eq

def box27686_28_gram318 : Tree 12 := .close 24 0x817487a18174849387a19840849381738073987184719741703184a7914387a143717341437587a375a154a1a471a371
private theorem box27686_28_gram318_checked : box27686_28_gram318.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram317_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram318_run (by decide +kernel)

private def box27686_28_gram319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram317_right.bind (run row27686Orientation.signs 7 0x9741403191434371437554a1a471))).map Grid.toRows)
private def box27686_28_gram319_run0 : Option (Grid 12) := box27686_28_gram319_run0Rows.map Grid.ofRows
private theorem box27686_28_gram319_run0_eq : (box27686_28_gram317_right.bind (run row27686Orientation.signs 7 0x9741403191434371437554a1a471)) = box27686_28_gram319_run0 := by decide +kernel

private theorem box27686_28_gram319_run : box27686_28_gram317_right.bind (run row27686Orientation.signs 7 0x9741403191434371437554a1a471) = box27686_28_gram319_run0 :=
  box27686_28_gram319_run0_eq

private def box27686_28_gram319_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram319_run0 0 0 1 7 (-107688636678230) false).map Grid.toRows)
private def box27686_28_gram319_left : Option (Grid 12) := box27686_28_gram319_leftRows.map Grid.ofRows
private theorem box27686_28_gram319_left_eq : splitChild? row27686Orientation.signs box27686_28_gram319_run0 0 0 1 7 (-107688636678230) false = box27686_28_gram319_left := by decide +kernel

private def box27686_28_gram319_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram319_run0 0 0 1 7 (-107688636678230) true).map Grid.toRows)
private def box27686_28_gram319_right : Option (Grid 12) := box27686_28_gram319_rightRows.map Grid.ofRows
private theorem box27686_28_gram319_right_eq : splitChild? row27686Orientation.signs box27686_28_gram319_run0 0 0 1 7 (-107688636678230) true = box27686_28_gram319_right := by decide +kernel

private def box27686_28_gram320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram319_left.bind (run row27686Orientation.signs 8 0x73a887939871974087a3a37173417031))).map Grid.toRows)
private def box27686_28_gram320_run0 : Option (Grid 12) := box27686_28_gram320_run0Rows.map Grid.ofRows
private theorem box27686_28_gram320_run0_eq : (box27686_28_gram319_left.bind (run row27686Orientation.signs 8 0x73a887939871974087a3a37173417031)) = box27686_28_gram320_run0 := by decide +kernel

private theorem box27686_28_gram320_run : box27686_28_gram319_left.bind (run row27686Orientation.signs 8 0x73a887939871974087a3a37173417031) = box27686_28_gram320_run0 :=
  box27686_28_gram320_run0_eq

def box27686_28_gram320 : Tree 12 := .close 8 0x73a887939871974087a3a37173417031
private theorem box27686_28_gram320_checked : box27686_28_gram320.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram319_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram320_run (by decide +kernel)

private def box27686_28_gram321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram319_right.bind (run row27686Orientation.signs 23 0x8493b193987391733270a9409740b3988793a9839873a0739871a04170314031974087a3a471a371437173417031))).map Grid.toRows)
private def box27686_28_gram321_run0 : Option (Grid 12) := box27686_28_gram321_run0Rows.map Grid.ofRows
private theorem box27686_28_gram321_run0_eq : (box27686_28_gram319_right.bind (run row27686Orientation.signs 23 0x8493b193987391733270a9409740b3988793a9839873a0739871a04170314031974087a3a471a371437173417031)) = box27686_28_gram321_run0 := by decide +kernel

private theorem box27686_28_gram321_run : box27686_28_gram319_right.bind (run row27686Orientation.signs 23 0x8493b193987391733270a9409740b3988793a9839873a0739871a04170314031974087a3a471a371437173417031) = box27686_28_gram321_run0 :=
  box27686_28_gram321_run0_eq

private def box27686_28_gram321_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram321_run0 0 0 1 10 (107688636678228) false).map Grid.toRows)
private def box27686_28_gram321_left : Option (Grid 12) := box27686_28_gram321_leftRows.map Grid.ofRows
private theorem box27686_28_gram321_left_eq : splitChild? row27686Orientation.signs box27686_28_gram321_run0 0 0 1 10 (107688636678228) false = box27686_28_gram321_left := by decide +kernel

private def box27686_28_gram321_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram321_run0 0 0 1 10 (107688636678228) true).map Grid.toRows)
private def box27686_28_gram321_right : Option (Grid 12) := box27686_28_gram321_rightRows.map Grid.ofRows
private theorem box27686_28_gram321_right_eq : splitChild? row27686Orientation.signs box27686_28_gram321_run0 0 0 1 10 (107688636678228) true = box27686_28_gram321_right := by decide +kernel

private def box27686_28_gram322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram321_left.bind (run row27686Orientation.signs 8 0x40a880a4a09480a3a9838073a471a371))).map Grid.toRows)
private def box27686_28_gram322_run0 : Option (Grid 12) := box27686_28_gram322_run0Rows.map Grid.ofRows
private theorem box27686_28_gram322_run0_eq : (box27686_28_gram321_left.bind (run row27686Orientation.signs 8 0x40a880a4a09480a3a9838073a471a371)) = box27686_28_gram322_run0 := by decide +kernel

private theorem box27686_28_gram322_run : box27686_28_gram321_left.bind (run row27686Orientation.signs 8 0x40a880a4a09480a3a9838073a471a371) = box27686_28_gram322_run0 :=
  box27686_28_gram322_run0_eq

def box27686_28_gram322 : Tree 12 := .close 8 0x40a880a4a09480a3a9838073a471a371
private theorem box27686_28_gram322_checked : box27686_28_gram322.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram321_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram322_run (by decide +kernel)

private def box27686_28_gram323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram321_right.bind (run row27686Orientation.signs 29 0x52b6b265b573b273b753b7a8b39898a387a3b5735273ba81b7815371a341a940b398b198b794817498a397a387a3a98375a1a471a371a341a041))).map Grid.toRows)
private def box27686_28_gram323_run0 : Option (Grid 12) := box27686_28_gram323_run0Rows.map Grid.ofRows
private theorem box27686_28_gram323_run0_eq : (box27686_28_gram321_right.bind (run row27686Orientation.signs 29 0x52b6b265b573b273b753b7a8b39898a387a3b5735273ba81b7815371a341a940b398b198b794817498a397a387a3a98375a1a471a371a341a041)) = box27686_28_gram323_run0 := by decide +kernel

private theorem box27686_28_gram323_run : box27686_28_gram321_right.bind (run row27686Orientation.signs 29 0x52b6b265b573b273b753b7a8b39898a387a3b5735273ba81b7815371a341a940b398b198b794817498a397a387a3a98375a1a471a371a341a041) = box27686_28_gram323_run0 :=
  box27686_28_gram323_run0_eq

def box27686_28_gram323 : Tree 12 := .close 29 0x52b6b265b573b273b753b7a8b39898a387a3b5735273ba81b7815371a341a940b398b198b794817498a397a387a3a98375a1a471a371a341a041
private theorem box27686_28_gram323_checked : box27686_28_gram323.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram321_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram323_run (by decide +kernel)

def box27686_28_gram321 : Tree 12 := .split 23 0x8493b193987391733270a9409740b3988793a9839873a0739871a04170314031974087a3a471a371437173417031 1 10 (107688636678228) box27686_28_gram322 box27686_28_gram323
private theorem box27686_28_gram321_checked : box27686_28_gram321.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram319_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram321_run box27686_28_gram321_left_eq box27686_28_gram321_right_eq box27686_28_gram322_checked box27686_28_gram323_checked

def box27686_28_gram319 : Tree 12 := .split 7 0x9741403191434371437554a1a471 1 7 (-107688636678230) box27686_28_gram320 box27686_28_gram321
private theorem box27686_28_gram319_checked : box27686_28_gram319.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram317_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram319_run box27686_28_gram319_left_eq box27686_28_gram319_right_eq box27686_28_gram320_checked box27686_28_gram321_checked

def box27686_28_gram317 : Tree 12 := .split 0 0x0 1 10 (96415740332583) box27686_28_gram318 box27686_28_gram319
private theorem box27686_28_gram317_checked : box27686_28_gram317.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram316_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram317_run box27686_28_gram317_left_eq box27686_28_gram317_right_eq box27686_28_gram318_checked box27686_28_gram319_checked

private def box27686_28_gram324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram316_right.bind (run row27686Orientation.signs 5 0x9230327087a3a471a371))).map Grid.toRows)
private def box27686_28_gram324_run0 : Option (Grid 12) := box27686_28_gram324_run0Rows.map Grid.ofRows
private theorem box27686_28_gram324_run0_eq : (box27686_28_gram316_right.bind (run row27686Orientation.signs 5 0x9230327087a3a471a371)) = box27686_28_gram324_run0 := by decide +kernel

private theorem box27686_28_gram324_run : box27686_28_gram316_right.bind (run row27686Orientation.signs 5 0x9230327087a3a471a371) = box27686_28_gram324_run0 :=
  box27686_28_gram324_run0_eq

private def box27686_28_gram324_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram324_run0 0 0 1 10 (96415740332583) false).map Grid.toRows)
private def box27686_28_gram324_left : Option (Grid 12) := box27686_28_gram324_leftRows.map Grid.ofRows
private theorem box27686_28_gram324_left_eq : splitChild? row27686Orientation.signs box27686_28_gram324_run0 0 0 1 10 (96415740332583) false = box27686_28_gram324_left := by decide +kernel

private def box27686_28_gram324_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram324_run0 0 0 1 10 (96415740332583) true).map Grid.toRows)
private def box27686_28_gram324_right : Option (Grid 12) := box27686_28_gram324_rightRows.map Grid.ofRows
private theorem box27686_28_gram324_right_eq : splitChild? row27686Orientation.signs box27686_28_gram324_run0 0 0 1 10 (96415740332583) true = box27686_28_gram324_right := by decide +kernel

private def box27686_28_gram325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram324_left.bind (run row27686Orientation.signs 8 0x9831403191434371437587a175a154a1))).map Grid.toRows)
private def box27686_28_gram325_run0 : Option (Grid 12) := box27686_28_gram325_run0Rows.map Grid.ofRows
private theorem box27686_28_gram325_run0_eq : (box27686_28_gram324_left.bind (run row27686Orientation.signs 8 0x9831403191434371437587a175a154a1)) = box27686_28_gram325_run0 := by decide +kernel

private theorem box27686_28_gram325_run : box27686_28_gram324_left.bind (run row27686Orientation.signs 8 0x9831403191434371437587a175a154a1) = box27686_28_gram325_run0 :=
  box27686_28_gram325_run0_eq

private def box27686_28_gram325_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram325_run0 0 0 3 7 (-37853415446960) false).map Grid.toRows)
private def box27686_28_gram325_left : Option (Grid 12) := box27686_28_gram325_leftRows.map Grid.ofRows
private theorem box27686_28_gram325_left_eq : splitChild? row27686Orientation.signs box27686_28_gram325_run0 0 0 3 7 (-37853415446960) false = box27686_28_gram325_left := by decide +kernel

private def box27686_28_gram325_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram325_run0 0 0 3 7 (-37853415446960) true).map Grid.toRows)
private def box27686_28_gram325_right : Option (Grid 12) := box27686_28_gram325_rightRows.map Grid.ofRows
private theorem box27686_28_gram325_right_eq : splitChild? row27686Orientation.signs box27686_28_gram325_run0 0 0 3 7 (-37853415446960) true = box27686_28_gram325_right := by decide +kernel

private def box27686_28_gram326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram325_left.bind (run row27686Orientation.signs 1 0x3174))).map Grid.toRows)
private def box27686_28_gram326_run0 : Option (Grid 12) := box27686_28_gram326_run0Rows.map Grid.ofRows
private theorem box27686_28_gram326_run0_eq : (box27686_28_gram325_left.bind (run row27686Orientation.signs 1 0x3174)) = box27686_28_gram326_run0 := by decide +kernel

private theorem box27686_28_gram326_run : box27686_28_gram325_left.bind (run row27686Orientation.signs 1 0x3174) = box27686_28_gram326_run0 :=
  box27686_28_gram326_run0_eq

def box27686_28_gram326 : Tree 12 := .close 1 0x3174
private theorem box27686_28_gram326_checked : box27686_28_gram326.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram325_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram326_run (by decide +kernel)

private def box27686_28_gram327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram325_right.bind (run row27686Orientation.signs 32 0x8173703287a18741327070949174b19397839083987381738073703287a18091974187413270b3987094917497839873817387a1974187419140817387a184718741917484939783817387a198408493817387a184718473817380737031))).map Grid.toRows)
private def box27686_28_gram327_run0 : Option (Grid 12) := box27686_28_gram327_run0Rows.map Grid.ofRows
private theorem box27686_28_gram327_run0_eq : (box27686_28_gram325_right.bind (run row27686Orientation.signs 32 0x8173703287a18741327070949174b19397839083987381738073703287a18091974187413270b3987094917497839873817387a1974187419140817387a184718741917484939783817387a198408493817387a184718473817380737031)) = box27686_28_gram327_run0 := by decide +kernel

private def box27686_28_gram327_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram327_run0.bind (run row27686Orientation.signs 15 0x8173703287a18741327070949174b19397839083987381738073703287a1))).map Grid.toRows)
private def box27686_28_gram327_run32 : Option (Grid 12) := box27686_28_gram327_run32Rows.map Grid.ofRows
private theorem box27686_28_gram327_run32_eq : (box27686_28_gram327_run0.bind (run row27686Orientation.signs 15 0x8173703287a18741327070949174b19397839083987381738073703287a1)) = box27686_28_gram327_run32 := by decide +kernel

private theorem box27686_28_gram327_run : box27686_28_gram325_right.bind (run row27686Orientation.signs 47 0x8173703287a18741327070949174b19397839083987381738073703287a18091974187413270b3987094917497839873817387a1974187419140817387a184718741917484939783817387a198408493817387a184718473817380737031) = box27686_28_gram327_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x8173703287a18741327070949174b19397839083987381738073703287a18091974187413270b3987094917497839873817387a1974187419140817387a184718741917484939783817387a198408493817387a184718473817380737031 box27686_28_gram327_run0_eq (box27686_28_gram327_run32_eq)

private def box27686_28_gram327_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram327_run32 0 0 1 7 (-85142843986939) false).map Grid.toRows)
private def box27686_28_gram327_left : Option (Grid 12) := box27686_28_gram327_leftRows.map Grid.ofRows
private theorem box27686_28_gram327_left_eq : splitChild? row27686Orientation.signs box27686_28_gram327_run32 0 0 1 7 (-85142843986939) false = box27686_28_gram327_left := by decide +kernel

private def box27686_28_gram327_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram327_run32 0 0 1 7 (-85142843986939) true).map Grid.toRows)
private def box27686_28_gram327_right : Option (Grid 12) := box27686_28_gram327_rightRows.map Grid.ofRows
private theorem box27686_28_gram327_right_eq : splitChild? row27686Orientation.signs box27686_28_gram327_run32 0 0 1 7 (-85142843986939) true = box27686_28_gram327_right := by decide +kernel

private def box27686_28_gram328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram327_left.bind (run row27686Orientation.signs 7 0xa1848174849387a1a47184714371))).map Grid.toRows)
private def box27686_28_gram328_run0 : Option (Grid 12) := box27686_28_gram328_run0Rows.map Grid.ofRows
private theorem box27686_28_gram328_run0_eq : (box27686_28_gram327_left.bind (run row27686Orientation.signs 7 0xa1848174849387a1a47184714371)) = box27686_28_gram328_run0 := by decide +kernel

private theorem box27686_28_gram328_run : box27686_28_gram327_left.bind (run row27686Orientation.signs 7 0xa1848174849387a1a47184714371) = box27686_28_gram328_run0 :=
  box27686_28_gram328_run0_eq

def box27686_28_gram328 : Tree 12 := .close 7 0xa1848174849387a1a47184714371
private theorem box27686_28_gram328_checked : box27686_28_gram328.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram327_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram328_run (by decide +kernel)

private def box27686_28_gram329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram327_right.bind (run row27686Orientation.signs 32 0xb763b7537653b5626352b73263203210b39852b6b265b2849873b573827352732173605287a1b781b4814281847187415041973121303210b398b198428752b6b284917497839873b573827352738173217387a1b781b4814281847154715371974187414031914021303210b398b1984287b794b18491748493978390839873827381732173807387a175a1809184714371974187417031327091402130))).map Grid.toRows)
private def box27686_28_gram329_run0 : Option (Grid 12) := box27686_28_gram329_run0Rows.map Grid.ofRows
private theorem box27686_28_gram329_run0_eq : (box27686_28_gram327_right.bind (run row27686Orientation.signs 32 0xb763b7537653b5626352b73263203210b39852b6b265b2849873b573827352732173605287a1b781b4814281847187415041973121303210b398b198428752b6b284917497839873b573827352738173217387a1b781b4814281847154715371974187414031914021303210b398b1984287b794b18491748493978390839873827381732173807387a175a1809184714371974187417031327091402130)) = box27686_28_gram329_run0 := by decide +kernel

private def box27686_28_gram329_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram329_run0.bind (run row27686Orientation.signs 32 0xb763b7537653b5626352b73263203210b39852b6b265b2849873b573827352732173605287a1b781b4814281847187415041973121303210b398b198428752b6b284917497839873b573827352738173217387a1b781b481428184715471))).map Grid.toRows)
private def box27686_28_gram329_run32 : Option (Grid 12) := box27686_28_gram329_run32Rows.map Grid.ofRows
private theorem box27686_28_gram329_run32_eq : (box27686_28_gram329_run0.bind (run row27686Orientation.signs 32 0xb763b7537653b5626352b73263203210b39852b6b265b2849873b573827352732173605287a1b781b4814281847187415041973121303210b398b198428752b6b284917497839873b573827352738173217387a1b781b481428184715471)) = box27686_28_gram329_run32 := by decide +kernel

private def box27686_28_gram329_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram329_run32.bind (run row27686Orientation.signs 15 0xb763b7537653b5626352b73263203210b39852b6b265b2849873b5738273))).map Grid.toRows)
private def box27686_28_gram329_run64 : Option (Grid 12) := box27686_28_gram329_run64Rows.map Grid.ofRows
private theorem box27686_28_gram329_run64_eq : (box27686_28_gram329_run32.bind (run row27686Orientation.signs 15 0xb763b7537653b5626352b73263203210b39852b6b265b2849873b5738273)) = box27686_28_gram329_run64 := by decide +kernel

private theorem box27686_28_gram329_run : box27686_28_gram327_right.bind (run row27686Orientation.signs 79 0xb763b7537653b5626352b73263203210b39852b6b265b2849873b573827352732173605287a1b781b4814281847187415041973121303210b398b198428752b6b284917497839873b573827352738173217387a1b781b4814281847154715371974187414031914021303210b398b1984287b794b18491748493978390839873827381732173807387a175a1809184714371974187417031327091402130) = box27686_28_gram329_run64 :=
  run_from_eq row27686Orientation.signs 32 47 0xb763b7537653b5626352b73263203210b39852b6b265b2849873b573827352732173605287a1b781b4814281847187415041973121303210b398b198428752b6b284917497839873b573827352738173217387a1b781b4814281847154715371974187414031914021303210b398b1984287b794b18491748493978390839873827381732173807387a175a1809184714371974187417031327091402130 box27686_28_gram329_run0_eq (run_from_eq row27686Orientation.signs 32 15 0xb763b7537653b5626352b73263203210b39852b6b265b2849873b573827352732173605287a1b781b4814281847187415041973121303210b398b198428752b6b284917497839873b573827352738173217387a1b781b481428184715471 box27686_28_gram329_run32_eq (box27686_28_gram329_run64_eq))

def box27686_28_gram329 : Tree 12 := .close 79 0xb763b7537653b5626352b73263203210b39852b6b265b2849873b573827352732173605287a1b781b4814281847187415041973121303210b398b198428752b6b284917497839873b573827352738173217387a1b781b4814281847154715371974187414031914021303210b398b1984287b794b18491748493978390839873827381732173807387a175a1809184714371974187417031327091402130
private theorem box27686_28_gram329_checked : box27686_28_gram329.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram327_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram329_run (by decide +kernel)

def box27686_28_gram327 : Tree 12 := .split 47 0x8173703287a18741327070949174b19397839083987381738073703287a18091974187413270b3987094917497839873817387a1974187419140817387a184718741917484939783817387a198408493817387a184718473817380737031 1 7 (-85142843986939) box27686_28_gram328 box27686_28_gram329
private theorem box27686_28_gram327_checked : box27686_28_gram327.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram325_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram327_run box27686_28_gram327_left_eq box27686_28_gram327_right_eq box27686_28_gram328_checked box27686_28_gram329_checked

def box27686_28_gram325 : Tree 12 := .split 8 0x9831403191434371437587a175a154a1 3 7 (-37853415446960) box27686_28_gram326 box27686_28_gram327
private theorem box27686_28_gram325_checked : box27686_28_gram325.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram324_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram325_run box27686_28_gram325_left_eq box27686_28_gram325_right_eq box27686_28_gram326_checked box27686_28_gram327_checked

private def box27686_28_gram330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram324_right.bind (run row27686Orientation.signs 5 0x4375957475a154a1a941))).map Grid.toRows)
private def box27686_28_gram330_run0 : Option (Grid 12) := box27686_28_gram330_run0Rows.map Grid.ofRows
private theorem box27686_28_gram330_run0_eq : (box27686_28_gram324_right.bind (run row27686Orientation.signs 5 0x4375957475a154a1a941)) = box27686_28_gram330_run0 := by decide +kernel

private theorem box27686_28_gram330_run : box27686_28_gram324_right.bind (run row27686Orientation.signs 5 0x4375957475a154a1a941) = box27686_28_gram330_run0 :=
  box27686_28_gram330_run0_eq

private def box27686_28_gram330_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram330_run0 0 0 3 7 (-37853415446960) false).map Grid.toRows)
private def box27686_28_gram330_left : Option (Grid 12) := box27686_28_gram330_leftRows.map Grid.ofRows
private theorem box27686_28_gram330_left_eq : splitChild? row27686Orientation.signs box27686_28_gram330_run0 0 0 3 7 (-37853415446960) false = box27686_28_gram330_left := by decide +kernel

private def box27686_28_gram330_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram330_run0 0 0 3 7 (-37853415446960) true).map Grid.toRows)
private def box27686_28_gram330_right : Option (Grid 12) := box27686_28_gram330_rightRows.map Grid.ofRows
private theorem box27686_28_gram330_right_eq : splitChild? row27686Orientation.signs box27686_28_gram330_run0 0 0 3 7 (-37853415446960) true = box27686_28_gram330_right := by decide +kernel

private def box27686_28_gram331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram330_left.bind (run row27686Orientation.signs 2 0x31744371))).map Grid.toRows)
private def box27686_28_gram331_run0 : Option (Grid 12) := box27686_28_gram331_run0Rows.map Grid.ofRows
private theorem box27686_28_gram331_run0_eq : (box27686_28_gram330_left.bind (run row27686Orientation.signs 2 0x31744371)) = box27686_28_gram331_run0 := by decide +kernel

private theorem box27686_28_gram331_run : box27686_28_gram330_left.bind (run row27686Orientation.signs 2 0x31744371) = box27686_28_gram331_run0 :=
  box27686_28_gram331_run0_eq

def box27686_28_gram331 : Tree 12 := .close 2 0x31744371
private theorem box27686_28_gram331_checked : box27686_28_gram331.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram330_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram331_run (by decide +kernel)

private def box27686_28_gram332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram330_right.bind (run row27686Orientation.signs 4 0x327087a3a3717031))).map Grid.toRows)
private def box27686_28_gram332_run0 : Option (Grid 12) := box27686_28_gram332_run0Rows.map Grid.ofRows
private theorem box27686_28_gram332_run0_eq : (box27686_28_gram330_right.bind (run row27686Orientation.signs 4 0x327087a3a3717031)) = box27686_28_gram332_run0 := by decide +kernel

private theorem box27686_28_gram332_run : box27686_28_gram330_right.bind (run row27686Orientation.signs 4 0x327087a3a3717031) = box27686_28_gram332_run0 :=
  box27686_28_gram332_run0_eq

private def box27686_28_gram332_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram332_run0 0 0 1 7 (-85142843986939) false).map Grid.toRows)
private def box27686_28_gram332_left : Option (Grid 12) := box27686_28_gram332_leftRows.map Grid.ofRows
private theorem box27686_28_gram332_left_eq : splitChild? row27686Orientation.signs box27686_28_gram332_run0 0 0 1 7 (-85142843986939) false = box27686_28_gram332_left := by decide +kernel

private def box27686_28_gram332_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram332_run0 0 0 1 7 (-85142843986939) true).map Grid.toRows)
private def box27686_28_gram332_right : Option (Grid 12) := box27686_28_gram332_rightRows.map Grid.ofRows
private theorem box27686_28_gram332_right_eq : splitChild? row27686Orientation.signs box27686_28_gram332_run0 0 0 1 7 (-85142843986939) true = box27686_28_gram332_right := by decide +kernel

private def box27686_28_gram333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram332_left.bind (run row27686Orientation.signs 13 0x98719731974091409043973140313270a073914387a143717031))).map Grid.toRows)
private def box27686_28_gram333_run0 : Option (Grid 12) := box27686_28_gram333_run0Rows.map Grid.ofRows
private theorem box27686_28_gram333_run0_eq : (box27686_28_gram332_left.bind (run row27686Orientation.signs 13 0x98719731974091409043973140313270a073914387a143717031)) = box27686_28_gram333_run0 := by decide +kernel

private theorem box27686_28_gram333_run : box27686_28_gram332_left.bind (run row27686Orientation.signs 13 0x98719731974091409043973140313270a073914387a143717031) = box27686_28_gram333_run0 :=
  box27686_28_gram333_run0_eq

private def box27686_28_gram333_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram333_run0 0 0 1 10 (107688636678228) false).map Grid.toRows)
private def box27686_28_gram333_left : Option (Grid 12) := box27686_28_gram333_leftRows.map Grid.ofRows
private theorem box27686_28_gram333_left_eq : splitChild? row27686Orientation.signs box27686_28_gram333_run0 0 0 1 10 (107688636678228) false = box27686_28_gram333_left := by decide +kernel

private def box27686_28_gram333_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram333_run0 0 0 1 10 (107688636678228) true).map Grid.toRows)
private def box27686_28_gram333_right : Option (Grid 12) := box27686_28_gram333_rightRows.map Grid.ofRows
private theorem box27686_28_gram333_right_eq : splitChild? row27686Orientation.signs box27686_28_gram333_run0 0 0 1 10 (107688636678228) true = box27686_28_gram333_right := by decide +kernel

private def box27686_28_gram334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram333_left.bind (run row27686Orientation.signs 32 0xb265b573b273b753b732b7818741b398b2659873b57387a1b78184718741b398b198b794b19398735273817353718741b39897a387a38493a983987387a175a1a971a371))).map Grid.toRows)
private def box27686_28_gram334_run0 : Option (Grid 12) := box27686_28_gram334_run0Rows.map Grid.ofRows
private theorem box27686_28_gram334_run0_eq : (box27686_28_gram333_left.bind (run row27686Orientation.signs 32 0xb265b573b273b753b732b7818741b398b2659873b57387a1b78184718741b398b198b794b19398735273817353718741b39897a387a38493a983987387a175a1a971a371)) = box27686_28_gram334_run0 := by decide +kernel

private def box27686_28_gram334_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram334_run0.bind (run row27686Orientation.signs 2 0xb265b573))).map Grid.toRows)
private def box27686_28_gram334_run32 : Option (Grid 12) := box27686_28_gram334_run32Rows.map Grid.ofRows
private theorem box27686_28_gram334_run32_eq : (box27686_28_gram334_run0.bind (run row27686Orientation.signs 2 0xb265b573)) = box27686_28_gram334_run32 := by decide +kernel

private theorem box27686_28_gram334_run : box27686_28_gram333_left.bind (run row27686Orientation.signs 34 0xb265b573b273b753b732b7818741b398b2659873b57387a1b78184718741b398b198b794b19398735273817353718741b39897a387a38493a983987387a175a1a971a371) = box27686_28_gram334_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0xb265b573b273b753b732b7818741b398b2659873b57387a1b78184718741b398b198b794b19398735273817353718741b39897a387a38493a983987387a175a1a971a371 box27686_28_gram334_run0_eq (box27686_28_gram334_run32_eq)

def box27686_28_gram334 : Tree 12 := .close 34 0xb265b573b273b753b732b7818741b398b2659873b57387a1b78184718741b398b198b794b19398735273817353718741b39897a387a38493a983987387a175a1a971a371
private theorem box27686_28_gram334_checked : box27686_28_gram334.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram333_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram334_run (by decide +kernel)

private def box27686_28_gram335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram333_right.bind (run row27686Orientation.signs 14 0xb193a940b39887a38493987398715371a341a04187a375a1a471a371))).map Grid.toRows)
private def box27686_28_gram335_run0 : Option (Grid 12) := box27686_28_gram335_run0Rows.map Grid.ofRows
private theorem box27686_28_gram335_run0_eq : (box27686_28_gram333_right.bind (run row27686Orientation.signs 14 0xb193a940b39887a38493987398715371a341a04187a375a1a471a371)) = box27686_28_gram335_run0 := by decide +kernel

private theorem box27686_28_gram335_run : box27686_28_gram333_right.bind (run row27686Orientation.signs 14 0xb193a940b39887a38493987398715371a341a04187a375a1a471a371) = box27686_28_gram335_run0 :=
  box27686_28_gram335_run0_eq

private def box27686_28_gram335_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram335_run0 0 0 3 7 (-31972507846103) false).map Grid.toRows)
private def box27686_28_gram335_left : Option (Grid 12) := box27686_28_gram335_leftRows.map Grid.ofRows
private theorem box27686_28_gram335_left_eq : splitChild? row27686Orientation.signs box27686_28_gram335_run0 0 0 3 7 (-31972507846103) false = box27686_28_gram335_left := by decide +kernel

private def box27686_28_gram335_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram335_run0 0 0 3 7 (-31972507846103) true).map Grid.toRows)
private def box27686_28_gram335_right : Option (Grid 12) := box27686_28_gram335_rightRows.map Grid.ofRows
private theorem box27686_28_gram335_right_eq : splitChild? row27686Orientation.signs box27686_28_gram335_run0 0 0 3 7 (-31972507846103) true = box27686_28_gram335_right := by decide +kernel

private def box27686_28_gram336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram335_left.bind (run row27686Orientation.signs 1 0x3174))).map Grid.toRows)
private def box27686_28_gram336_run0 : Option (Grid 12) := box27686_28_gram336_run0Rows.map Grid.ofRows
private theorem box27686_28_gram336_run0_eq : (box27686_28_gram335_left.bind (run row27686Orientation.signs 1 0x3174)) = box27686_28_gram336_run0 := by decide +kernel

private theorem box27686_28_gram336_run : box27686_28_gram335_left.bind (run row27686Orientation.signs 1 0x3174) = box27686_28_gram336_run0 :=
  box27686_28_gram336_run0_eq

def box27686_28_gram336 : Tree 12 := .close 1 0x3174
private theorem box27686_28_gram336_checked : box27686_28_gram336.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram335_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram336_run (by decide +kernel)

private def box27686_28_gram337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram335_right.bind (run row27686Orientation.signs 32 0xb265b573b273b753b732b790b398b098b785b265b065b794b084b0939783b4839873b57385736052b7818571847187418041b398b198b79498a387a390a380a3a9839873527381735073a37170313270))).map Grid.toRows)
private def box27686_28_gram337_run0 : Option (Grid 12) := box27686_28_gram337_run0Rows.map Grid.ofRows
private theorem box27686_28_gram337_run0_eq : (box27686_28_gram335_right.bind (run row27686Orientation.signs 32 0xb265b573b273b753b732b790b398b098b785b265b065b794b084b0939783b4839873b57385736052b7818571847187418041b398b198b79498a387a390a380a3a9839873527381735073a37170313270)) = box27686_28_gram337_run0 := by decide +kernel

private def box27686_28_gram337_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram337_run0.bind (run row27686Orientation.signs 8 0xb265b573b273b753b732b790b398b098))).map Grid.toRows)
private def box27686_28_gram337_run32 : Option (Grid 12) := box27686_28_gram337_run32Rows.map Grid.ofRows
private theorem box27686_28_gram337_run32_eq : (box27686_28_gram337_run0.bind (run row27686Orientation.signs 8 0xb265b573b273b753b732b790b398b098)) = box27686_28_gram337_run32 := by decide +kernel

private theorem box27686_28_gram337_run : box27686_28_gram335_right.bind (run row27686Orientation.signs 40 0xb265b573b273b753b732b790b398b098b785b265b065b794b084b0939783b4839873b57385736052b7818571847187418041b398b198b79498a387a390a380a3a9839873527381735073a37170313270) = box27686_28_gram337_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0xb265b573b273b753b732b790b398b098b785b265b065b794b084b0939783b4839873b57385736052b7818571847187418041b398b198b79498a387a390a380a3a9839873527381735073a37170313270 box27686_28_gram337_run0_eq (box27686_28_gram337_run32_eq)

def box27686_28_gram337 : Tree 12 := .close 40 0xb265b573b273b753b732b790b398b098b785b265b065b794b084b0939783b4839873b57385736052b7818571847187418041b398b198b79498a387a390a380a3a9839873527381735073a37170313270
private theorem box27686_28_gram337_checked : box27686_28_gram337.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram335_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram337_run (by decide +kernel)

def box27686_28_gram335 : Tree 12 := .split 14 0xb193a940b39887a38493987398715371a341a04187a375a1a471a371 3 7 (-31972507846103) box27686_28_gram336 box27686_28_gram337
private theorem box27686_28_gram335_checked : box27686_28_gram335.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram333_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram335_run box27686_28_gram335_left_eq box27686_28_gram335_right_eq box27686_28_gram336_checked box27686_28_gram337_checked

def box27686_28_gram333 : Tree 12 := .split 13 0x98719731974091409043973140313270a073914387a143717031 1 10 (107688636678228) box27686_28_gram334 box27686_28_gram335
private theorem box27686_28_gram333_checked : box27686_28_gram333.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram332_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram333_run box27686_28_gram333_left_eq box27686_28_gram333_right_eq box27686_28_gram334_checked box27686_28_gram335_checked

private def box27686_28_gram338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram332_right.bind (run row27686Orientation.signs 32 0x217321303210217321303210217321303210217321306320321021736052213032108493527321739831213032102173507390438471537140312130321087a375a384732173914375a1a471a371437170312130))).map Grid.toRows)
private def box27686_28_gram338_run0 : Option (Grid 12) := box27686_28_gram338_run0Rows.map Grid.ofRows
private theorem box27686_28_gram338_run0_eq : (box27686_28_gram332_right.bind (run row27686Orientation.signs 32 0x217321303210217321303210217321303210217321306320321021736052213032108493527321739831213032102173507390438471537140312130321087a375a384732173914375a1a471a371437170312130)) = box27686_28_gram338_run0 := by decide +kernel

private def box27686_28_gram338_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram338_run0.bind (run row27686Orientation.signs 10 0x2173213032102173213032102173213032102173))).map Grid.toRows)
private def box27686_28_gram338_run32 : Option (Grid 12) := box27686_28_gram338_run32Rows.map Grid.ofRows
private theorem box27686_28_gram338_run32_eq : (box27686_28_gram338_run0.bind (run row27686Orientation.signs 10 0x2173213032102173213032102173213032102173)) = box27686_28_gram338_run32 := by decide +kernel

private theorem box27686_28_gram338_run : box27686_28_gram332_right.bind (run row27686Orientation.signs 42 0x217321303210217321303210217321303210217321306320321021736052213032108493527321739831213032102173507390438471537140312130321087a375a384732173914375a1a471a371437170312130) = box27686_28_gram338_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x217321303210217321303210217321303210217321306320321021736052213032108493527321739831213032102173507390438471537140312130321087a375a384732173914375a1a471a371437170312130 box27686_28_gram338_run0_eq (box27686_28_gram338_run32_eq)

private def box27686_28_gram338_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram338_run32 0 0 1 10 (107688636678228) false).map Grid.toRows)
private def box27686_28_gram338_left : Option (Grid 12) := box27686_28_gram338_leftRows.map Grid.ofRows
private theorem box27686_28_gram338_left_eq : splitChild? row27686Orientation.signs box27686_28_gram338_run32 0 0 1 10 (107688636678228) false = box27686_28_gram338_left := by decide +kernel

private def box27686_28_gram338_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram338_run32 0 0 1 10 (107688636678228) true).map Grid.toRows)
private def box27686_28_gram338_right : Option (Grid 12) := box27686_28_gram338_rightRows.map Grid.ofRows
private theorem box27686_28_gram338_right_eq : splitChild? row27686Orientation.signs box27686_28_gram338_run32 0 0 1 10 (107688636678228) true = box27686_28_gram338_right := by decide +kernel

private def box27686_28_gram339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram338_left.bind (run row27686Orientation.signs 32 0x976476936493968397537692649295626352648195718471974163219140321086b961a996b898b6a68592a3908398738573a273527381732173807387a196a18571974187418041423186219140321086b996b861a5a67582a390a39873a273827381732173a6536352763287a196a184a197418741a6218621a94091402130321064a561a582a390a38493a983a273527381732173a653635284715371a041a94098402130321087a38273527381732173a073807387a175a184a1a471a371a04121303210))).map Grid.toRows)
private def box27686_28_gram339_run0 : Option (Grid 12) := box27686_28_gram339_run0Rows.map Grid.ofRows
private theorem box27686_28_gram339_run0_eq : (box27686_28_gram338_left.bind (run row27686Orientation.signs 32 0x976476936493968397537692649295626352648195718471974163219140321086b961a996b898b6a68592a3908398738573a273527381732173807387a196a18571974187418041423186219140321086b996b861a5a67582a390a39873a273827381732173a6536352763287a196a184a197418741a6218621a94091402130321064a561a582a390a38493a983a273527381732173a653635284715371a041a94098402130321087a38273527381732173a073807387a175a184a1a471a371a04121303210)) = box27686_28_gram339_run0 := by decide +kernel

private def box27686_28_gram339_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram339_run0.bind (run row27686Orientation.signs 32 0x976476936493968397537692649295626352648195718471974163219140321086b961a996b898b6a68592a3908398738573a273527381732173807387a196a18571974187418041423186219140321086b996b861a5a67582a390a39873a273827381732173a6536352763287a196a184a197418741a6218621a94091402130321064a561a5))).map Grid.toRows)
private def box27686_28_gram339_run32 : Option (Grid 12) := box27686_28_gram339_run32Rows.map Grid.ofRows
private theorem box27686_28_gram339_run32_eq : (box27686_28_gram339_run0.bind (run row27686Orientation.signs 32 0x976476936493968397537692649295626352648195718471974163219140321086b961a996b898b6a68592a3908398738573a273527381732173807387a196a18571974187418041423186219140321086b996b861a5a67582a390a39873a273827381732173a6536352763287a196a184a197418741a6218621a94091402130321064a561a5)) = box27686_28_gram339_run32 := by decide +kernel

private def box27686_28_gram339_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram339_run32.bind (run row27686Orientation.signs 32 0x976476936493968397537692649295626352648195718471974163219140321086b961a996b898b6a68592a3908398738573a273527381732173807387a196a1857197418741))).map Grid.toRows)
private def box27686_28_gram339_run64 : Option (Grid 12) := box27686_28_gram339_run64Rows.map Grid.ofRows
private theorem box27686_28_gram339_run64_eq : (box27686_28_gram339_run32.bind (run row27686Orientation.signs 32 0x976476936493968397537692649295626352648195718471974163219140321086b961a996b898b6a68592a3908398738573a273527381732173807387a196a1857197418741)) = box27686_28_gram339_run64 := by decide +kernel

private def box27686_28_gram339_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram339_run64.bind (run row27686Orientation.signs 3 0x976476936493))).map Grid.toRows)
private def box27686_28_gram339_run96 : Option (Grid 12) := box27686_28_gram339_run96Rows.map Grid.ofRows
private theorem box27686_28_gram339_run96_eq : (box27686_28_gram339_run64.bind (run row27686Orientation.signs 3 0x976476936493)) = box27686_28_gram339_run96 := by decide +kernel

private theorem box27686_28_gram339_run : box27686_28_gram338_left.bind (run row27686Orientation.signs 99 0x976476936493968397537692649295626352648195718471974163219140321086b961a996b898b6a68592a3908398738573a273527381732173807387a196a18571974187418041423186219140321086b996b861a5a67582a390a39873a273827381732173a6536352763287a196a184a197418741a6218621a94091402130321064a561a582a390a38493a983a273527381732173a653635284715371a041a94098402130321087a38273527381732173a073807387a175a184a1a471a371a04121303210) = box27686_28_gram339_run96 :=
  run_from_eq row27686Orientation.signs 32 67 0x976476936493968397537692649295626352648195718471974163219140321086b961a996b898b6a68592a3908398738573a273527381732173807387a196a18571974187418041423186219140321086b996b861a5a67582a390a39873a273827381732173a6536352763287a196a184a197418741a6218621a94091402130321064a561a582a390a38493a983a273527381732173a653635284715371a041a94098402130321087a38273527381732173a073807387a175a184a1a471a371a04121303210 box27686_28_gram339_run0_eq (run_from_eq row27686Orientation.signs 32 35 0x976476936493968397537692649295626352648195718471974163219140321086b961a996b898b6a68592a3908398738573a273527381732173807387a196a18571974187418041423186219140321086b996b861a5a67582a390a39873a273827381732173a6536352763287a196a184a197418741a6218621a94091402130321064a561a5 box27686_28_gram339_run32_eq (run_from_eq row27686Orientation.signs 32 3 0x976476936493968397537692649295626352648195718471974163219140321086b961a996b898b6a68592a3908398738573a273527381732173807387a196a1857197418741 box27686_28_gram339_run64_eq (box27686_28_gram339_run96_eq)))

def box27686_28_gram339 : Tree 12 := .close 99 0x976476936493968397537692649295626352648195718471974163219140321086b961a996b898b6a68592a3908398738573a273527381732173807387a196a18571974187418041423186219140321086b996b861a5a67582a390a39873a273827381732173a6536352763287a196a184a197418741a6218621a94091402130321064a561a582a390a38493a983a273527381732173a653635284715371a041a94098402130321087a38273527381732173a073807387a175a184a1a471a371a04121303210
private theorem box27686_28_gram339_checked : box27686_28_gram339.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram338_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram339_run (by decide +kernel)

private def box27686_28_gram340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram338_right.bind (run row27686Orientation.signs 15 0x763296a1a621a94061a5a6536352a041a983a273527387a175a1a471a031))).map Grid.toRows)
private def box27686_28_gram340_run0 : Option (Grid 12) := box27686_28_gram340_run0Rows.map Grid.ofRows
private theorem box27686_28_gram340_run0_eq : (box27686_28_gram338_right.bind (run row27686Orientation.signs 15 0x763296a1a621a94061a5a6536352a041a983a273527387a175a1a471a031)) = box27686_28_gram340_run0 := by decide +kernel

private theorem box27686_28_gram340_run : box27686_28_gram338_right.bind (run row27686Orientation.signs 15 0x763296a1a621a94061a5a6536352a041a983a273527387a175a1a471a031) = box27686_28_gram340_run0 :=
  box27686_28_gram340_run0_eq

private def box27686_28_gram340_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram340_run0 0 0 3 7 (-31972507846103) false).map Grid.toRows)
private def box27686_28_gram340_left : Option (Grid 12) := box27686_28_gram340_leftRows.map Grid.ofRows
private theorem box27686_28_gram340_left_eq : splitChild? row27686Orientation.signs box27686_28_gram340_run0 0 0 3 7 (-31972507846103) false = box27686_28_gram340_left := by decide +kernel

private def box27686_28_gram340_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram340_run0 0 0 3 7 (-31972507846103) true).map Grid.toRows)
private def box27686_28_gram340_right : Option (Grid 12) := box27686_28_gram340_rightRows.map Grid.ofRows
private theorem box27686_28_gram340_right_eq : splitChild? row27686Orientation.signs box27686_28_gram340_run0 0 0 3 7 (-31972507846103) true = box27686_28_gram340_right := by decide +kernel

private def box27686_28_gram341_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram340_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6987396737653635276328621632197402130321086b961a596a3a98398738273527381732173a6536352703298715371974197314031a6216321a94091402130321061a587a375a3a27352732173a073a653914390436352a37153714371))).map Grid.toRows)
private def box27686_28_gram341_run0 : Option (Grid 12) := box27686_28_gram341_run0Rows.map Grid.ofRows
private theorem box27686_28_gram341_run0_eq : (box27686_28_gram340_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6987396737653635276328621632197402130321086b961a596a3a98398738273527381732173a6536352703298715371974197314031a6216321a94091402130321061a587a375a3a27352732173a073a653914390436352a37153714371)) = box27686_28_gram341_run0 := by decide +kernel

private def box27686_28_gram341_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram341_run0.bind (run row27686Orientation.signs 19 0x63b996b8b39898b6987396737653635276328621632197402130321086b961a596a3a9839873))).map Grid.toRows)
private def box27686_28_gram341_run32 : Option (Grid 12) := box27686_28_gram341_run32Rows.map Grid.ofRows
private theorem box27686_28_gram341_run32_eq : (box27686_28_gram341_run0.bind (run row27686Orientation.signs 19 0x63b996b8b39898b6987396737653635276328621632197402130321086b961a596a3a9839873)) = box27686_28_gram341_run32 := by decide +kernel

private theorem box27686_28_gram341_run : box27686_28_gram340_left.bind (run row27686Orientation.signs 51 0x63b996b8b39898b6987396737653635276328621632197402130321086b961a596a3a98398738273527381732173a6536352703298715371974197314031a6216321a94091402130321061a587a375a3a27352732173a073a653914390436352a37153714371) = box27686_28_gram341_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x63b996b8b39898b6987396737653635276328621632197402130321086b961a596a3a98398738273527381732173a6536352703298715371974197314031a6216321a94091402130321061a587a375a3a27352732173a073a653914390436352a37153714371 box27686_28_gram341_run0_eq (box27686_28_gram341_run32_eq)

def box27686_28_gram341 : Tree 12 := .close 51 0x63b996b8b39898b6987396737653635276328621632197402130321086b961a596a3a98398738273527381732173a6536352703298715371974197314031a6216321a94091402130321061a587a375a3a27352732173a073a653914390436352a37153714371
private theorem box27686_28_gram341_checked : box27686_28_gram341.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram340_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram341_run (by decide +kernel)

private def box27686_28_gram342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram340_right.bind (run row27686Orientation.signs 32 0x63a996b898b69683987363529741a6218621632191402130321086b961a596a382a390a3a9839873a2738273527381732173a6536352537197416321a9409840914021303210a67587a375a380a352732173a073a371))).map Grid.toRows)
private def box27686_28_gram342_run0 : Option (Grid 12) := box27686_28_gram342_run0Rows.map Grid.ofRows
private theorem box27686_28_gram342_run0_eq : (box27686_28_gram340_right.bind (run row27686Orientation.signs 32 0x63a996b898b69683987363529741a6218621632191402130321086b961a596a382a390a3a9839873a2738273527381732173a6536352537197416321a9409840914021303210a67587a375a380a352732173a073a371)) = box27686_28_gram342_run0 := by decide +kernel

private def box27686_28_gram342_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram342_run0.bind (run row27686Orientation.signs 11 0x63a996b898b69683987363529741a621862163219140))).map Grid.toRows)
private def box27686_28_gram342_run32 : Option (Grid 12) := box27686_28_gram342_run32Rows.map Grid.ofRows
private theorem box27686_28_gram342_run32_eq : (box27686_28_gram342_run0.bind (run row27686Orientation.signs 11 0x63a996b898b69683987363529741a621862163219140)) = box27686_28_gram342_run32 := by decide +kernel

private theorem box27686_28_gram342_run : box27686_28_gram340_right.bind (run row27686Orientation.signs 43 0x63a996b898b69683987363529741a6218621632191402130321086b961a596a382a390a3a9839873a2738273527381732173a6536352537197416321a9409840914021303210a67587a375a380a352732173a073a371) = box27686_28_gram342_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x63a996b898b69683987363529741a6218621632191402130321086b961a596a382a390a3a9839873a2738273527381732173a6536352537197416321a9409840914021303210a67587a375a380a352732173a073a371 box27686_28_gram342_run0_eq (box27686_28_gram342_run32_eq)

def box27686_28_gram342 : Tree 12 := .close 43 0x63a996b898b69683987363529741a6218621632191402130321086b961a596a382a390a3a9839873a2738273527381732173a6536352537197416321a9409840914021303210a67587a375a380a352732173a073a371
private theorem box27686_28_gram342_checked : box27686_28_gram342.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram340_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram342_run (by decide +kernel)

def box27686_28_gram340 : Tree 12 := .split 15 0x763296a1a621a94061a5a6536352a041a983a273527387a175a1a471a031 3 7 (-31972507846103) box27686_28_gram341 box27686_28_gram342
private theorem box27686_28_gram340_checked : box27686_28_gram340.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram338_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram340_run box27686_28_gram340_left_eq box27686_28_gram340_right_eq box27686_28_gram341_checked box27686_28_gram342_checked

def box27686_28_gram338 : Tree 12 := .split 42 0x217321303210217321303210217321303210217321306320321021736052213032108493527321739831213032102173507390438471537140312130321087a375a384732173914375a1a471a371437170312130 1 10 (107688636678228) box27686_28_gram339 box27686_28_gram340
private theorem box27686_28_gram338_checked : box27686_28_gram338.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram332_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram338_run box27686_28_gram338_left_eq box27686_28_gram338_right_eq box27686_28_gram339_checked box27686_28_gram340_checked

def box27686_28_gram332 : Tree 12 := .split 4 0x327087a3a3717031 1 7 (-85142843986939) box27686_28_gram333 box27686_28_gram338
private theorem box27686_28_gram332_checked : box27686_28_gram332.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram330_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram332_run box27686_28_gram332_left_eq box27686_28_gram332_right_eq box27686_28_gram333_checked box27686_28_gram338_checked

def box27686_28_gram330 : Tree 12 := .split 5 0x4375957475a154a1a941 3 7 (-37853415446960) box27686_28_gram331 box27686_28_gram332
private theorem box27686_28_gram330_checked : box27686_28_gram330.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram324_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram330_run box27686_28_gram330_left_eq box27686_28_gram330_right_eq box27686_28_gram331_checked box27686_28_gram332_checked

def box27686_28_gram324 : Tree 12 := .split 5 0x9230327087a3a471a371 1 10 (96415740332583) box27686_28_gram325 box27686_28_gram330
private theorem box27686_28_gram324_checked : box27686_28_gram324.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram316_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram324_run box27686_28_gram324_left_eq box27686_28_gram324_right_eq box27686_28_gram325_checked box27686_28_gram330_checked

def box27686_28_gram316 : Tree 12 := .split 0 0x0 1 7 (-96415740332584) box27686_28_gram317 box27686_28_gram324
private theorem box27686_28_gram316_checked : box27686_28_gram316.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram312_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram316_run box27686_28_gram316_left_eq box27686_28_gram316_right_eq box27686_28_gram317_checked box27686_28_gram324_checked

def box27686_28_gram312 : Tree 12 := .split 1 0x75a1 3 7 (-49615230648674) box27686_28_gram313 box27686_28_gram316
private theorem box27686_28_gram312_checked : box27686_28_gram312.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram300_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram312_run box27686_28_gram312_left_eq box27686_28_gram312_right_eq box27686_28_gram313_checked box27686_28_gram316_checked

def box27686_28_gram300 : Tree 12 := .split 0 0x0 1 10 (73869947641292) box27686_28_gram301 box27686_28_gram312
theorem box27686_28_gram300_checked : box27686_28_gram300.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram299_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram300_run box27686_28_gram300_left_eq box27686_28_gram300_right_eq box27686_28_gram301_checked box27686_28_gram312_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
