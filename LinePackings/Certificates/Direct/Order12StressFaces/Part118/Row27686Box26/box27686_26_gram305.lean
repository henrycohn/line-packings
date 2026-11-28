module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box26.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box26.Bounds

/-! # Gram checks for row 27686 on coherence interval 26

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_26_gram305_run : box27686_26_gram304_left.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram304_left :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram304_left

private def box27686_26_gram305_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram304_left 0 0 3 7 (-50643487233730) false).map Grid.toRows)
private def box27686_26_gram305_left : Option (Grid 12) := box27686_26_gram305_leftRows.map Grid.ofRows
private theorem box27686_26_gram305_left_eq : splitChild? row27686Orientation.signs box27686_26_gram304_left 0 0 3 7 (-50643487233730) false = box27686_26_gram305_left := by decide +kernel

private def box27686_26_gram305_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram304_left 0 0 3 7 (-50643487233730) true).map Grid.toRows)
private def box27686_26_gram305_right : Option (Grid 12) := box27686_26_gram305_rightRows.map Grid.ofRows
private theorem box27686_26_gram305_right_eq : splitChild? row27686Orientation.signs box27686_26_gram304_left 0 0 3 7 (-50643487233730) true = box27686_26_gram305_right := by decide +kernel

private theorem box27686_26_gram306_run : box27686_26_gram305_left.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram305_left :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram305_left

private def box27686_26_gram306_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram305_left 0 0 1 7 (-95592158019745) false).map Grid.toRows)
private def box27686_26_gram306_left : Option (Grid 12) := box27686_26_gram306_leftRows.map Grid.ofRows
private theorem box27686_26_gram306_left_eq : splitChild? row27686Orientation.signs box27686_26_gram305_left 0 0 1 7 (-95592158019745) false = box27686_26_gram306_left := by decide +kernel

private def box27686_26_gram306_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram305_left 0 0 1 7 (-95592158019745) true).map Grid.toRows)
private def box27686_26_gram306_right : Option (Grid 12) := box27686_26_gram306_rightRows.map Grid.ofRows
private theorem box27686_26_gram306_right_eq : splitChild? row27686Orientation.signs box27686_26_gram305_left 0 0 1 7 (-95592158019745) true = box27686_26_gram306_right := by decide +kernel

private def box27686_26_gram307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram306_left.bind (run row27686Orientation.signs 4 0x7341439191749731))).map Grid.toRows)
private def box27686_26_gram307_run0 : Option (Grid 12) := box27686_26_gram307_run0Rows.map Grid.ofRows
private theorem box27686_26_gram307_run0_eq : (box27686_26_gram306_left.bind (run row27686Orientation.signs 4 0x7341439191749731)) = box27686_26_gram307_run0 := by decide +kernel

private theorem box27686_26_gram307_run : box27686_26_gram306_left.bind (run row27686Orientation.signs 4 0x7341439191749731) = box27686_26_gram307_run0 :=
  box27686_26_gram307_run0_eq

def box27686_26_gram307 : Tree 12 := .close 4 0x7341439191749731
private theorem box27686_26_gram307_checked : box27686_26_gram307.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram306_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram307_run (by decide +kernel)

private def box27686_26_gram308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram306_right.bind (run row27686Orientation.signs 4 0x7341439191749731))).map Grid.toRows)
private def box27686_26_gram308_run0 : Option (Grid 12) := box27686_26_gram308_run0Rows.map Grid.ofRows
private theorem box27686_26_gram308_run0_eq : (box27686_26_gram306_right.bind (run row27686Orientation.signs 4 0x7341439191749731)) = box27686_26_gram308_run0 := by decide +kernel

private theorem box27686_26_gram308_run : box27686_26_gram306_right.bind (run row27686Orientation.signs 4 0x7341439191749731) = box27686_26_gram308_run0 :=
  box27686_26_gram308_run0_eq

def box27686_26_gram308 : Tree 12 := .close 4 0x7341439191749731
private theorem box27686_26_gram308_checked : box27686_26_gram308.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram306_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram308_run (by decide +kernel)

def box27686_26_gram306 : Tree 12 := .split 0 0x0 1 7 (-95592158019745) box27686_26_gram307 box27686_26_gram308
private theorem box27686_26_gram306_checked : box27686_26_gram306.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram305_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram306_run box27686_26_gram306_left_eq box27686_26_gram306_right_eq box27686_26_gram307_checked box27686_26_gram308_checked

private theorem box27686_26_gram309_run : box27686_26_gram305_right.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram305_right :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram305_right

private def box27686_26_gram309_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram305_right 0 0 1 7 (-95592158019745) false).map Grid.toRows)
private def box27686_26_gram309_left : Option (Grid 12) := box27686_26_gram309_leftRows.map Grid.ofRows
private theorem box27686_26_gram309_left_eq : splitChild? row27686Orientation.signs box27686_26_gram305_right 0 0 1 7 (-95592158019745) false = box27686_26_gram309_left := by decide +kernel

private def box27686_26_gram309_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram305_right 0 0 1 7 (-95592158019745) true).map Grid.toRows)
private def box27686_26_gram309_right : Option (Grid 12) := box27686_26_gram309_rightRows.map Grid.ofRows
private theorem box27686_26_gram309_right_eq : splitChild? row27686Orientation.signs box27686_26_gram305_right 0 0 1 7 (-95592158019745) true = box27686_26_gram309_right := by decide +kernel

private def box27686_26_gram310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram309_left.bind (run row27686Orientation.signs 3 0x87a3a3717031))).map Grid.toRows)
private def box27686_26_gram310_run0 : Option (Grid 12) := box27686_26_gram310_run0Rows.map Grid.ofRows
private theorem box27686_26_gram310_run0_eq : (box27686_26_gram309_left.bind (run row27686Orientation.signs 3 0x87a3a3717031)) = box27686_26_gram310_run0 := by decide +kernel

private theorem box27686_26_gram310_run : box27686_26_gram309_left.bind (run row27686Orientation.signs 3 0x87a3a3717031) = box27686_26_gram310_run0 :=
  box27686_26_gram310_run0_eq

private def box27686_26_gram310_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram310_run0 0 0 1 10 (50318914074800) false).map Grid.toRows)
private def box27686_26_gram310_left : Option (Grid 12) := box27686_26_gram310_leftRows.map Grid.ofRows
private theorem box27686_26_gram310_left_eq : splitChild? row27686Orientation.signs box27686_26_gram310_run0 0 0 1 10 (50318914074800) false = box27686_26_gram310_left := by decide +kernel

private def box27686_26_gram310_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram310_run0 0 0 1 10 (50318914074800) true).map Grid.toRows)
private def box27686_26_gram310_right : Option (Grid 12) := box27686_26_gram310_rightRows.map Grid.ofRows
private theorem box27686_26_gram310_right_eq : splitChild? row27686Orientation.signs box27686_26_gram310_run0 0 0 1 10 (50318914074800) true = box27686_26_gram310_right := by decide +kernel

private def box27686_26_gram311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram310_left.bind (run row27686Orientation.signs 18 0x9074978387a19741703140319810817380739143437173414381847184a7817387a1a471))).map Grid.toRows)
private def box27686_26_gram311_run0 : Option (Grid 12) := box27686_26_gram311_run0Rows.map Grid.ofRows
private theorem box27686_26_gram311_run0_eq : (box27686_26_gram310_left.bind (run row27686Orientation.signs 18 0x9074978387a19741703140319810817380739143437173414381847184a7817387a1a471)) = box27686_26_gram311_run0 := by decide +kernel

private theorem box27686_26_gram311_run : box27686_26_gram310_left.bind (run row27686Orientation.signs 18 0x9074978387a19741703140319810817380739143437173414381847184a7817387a1a471) = box27686_26_gram311_run0 :=
  box27686_26_gram311_run0_eq

def box27686_26_gram311 : Tree 12 := .close 18 0x9074978387a19741703140319810817380739143437173414381847184a7817387a1a471
private theorem box27686_26_gram311_checked : box27686_26_gram311.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram310_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram311_run (by decide +kernel)

private def box27686_26_gram312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram310_right.bind (run row27686Orientation.signs 14 0x8174849398108073914387a143717341437587a375a154a1a471a371))).map Grid.toRows)
private def box27686_26_gram312_run0 : Option (Grid 12) := box27686_26_gram312_run0Rows.map Grid.ofRows
private theorem box27686_26_gram312_run0_eq : (box27686_26_gram310_right.bind (run row27686Orientation.signs 14 0x8174849398108073914387a143717341437587a375a154a1a471a371)) = box27686_26_gram312_run0 := by decide +kernel

private theorem box27686_26_gram312_run : box27686_26_gram310_right.bind (run row27686Orientation.signs 14 0x8174849398108073914387a143717341437587a375a154a1a471a371) = box27686_26_gram312_run0 :=
  box27686_26_gram312_run0_eq

def box27686_26_gram312 : Tree 12 := .close 14 0x8174849398108073914387a143717341437587a375a154a1a471a371
private theorem box27686_26_gram312_checked : box27686_26_gram312.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram310_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram312_run (by decide +kernel)

def box27686_26_gram310 : Tree 12 := .split 3 0x87a3a3717031 1 10 (50318914074800) box27686_26_gram311 box27686_26_gram312
private theorem box27686_26_gram310_checked : box27686_26_gram310.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram309_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram310_run box27686_26_gram310_left_eq box27686_26_gram310_right_eq box27686_26_gram311_checked box27686_26_gram312_checked

private def box27686_26_gram313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram309_right.bind (run row27686Orientation.signs 9 0x84a7817387a1917487a3a471a37197317031))).map Grid.toRows)
private def box27686_26_gram313_run0 : Option (Grid 12) := box27686_26_gram313_run0Rows.map Grid.ofRows
private theorem box27686_26_gram313_run0_eq : (box27686_26_gram309_right.bind (run row27686Orientation.signs 9 0x84a7817387a1917487a3a471a37197317031)) = box27686_26_gram313_run0 := by decide +kernel

private theorem box27686_26_gram313_run : box27686_26_gram309_right.bind (run row27686Orientation.signs 9 0x84a7817387a1917487a3a471a37197317031) = box27686_26_gram313_run0 :=
  box27686_26_gram313_run0_eq

private def box27686_26_gram313_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram313_run0 0 0 1 10 (50318914074800) false).map Grid.toRows)
private def box27686_26_gram313_left : Option (Grid 12) := box27686_26_gram313_leftRows.map Grid.ofRows
private theorem box27686_26_gram313_left_eq : splitChild? row27686Orientation.signs box27686_26_gram313_run0 0 0 1 10 (50318914074800) false = box27686_26_gram313_left := by decide +kernel

private def box27686_26_gram313_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram313_run0 0 0 1 10 (50318914074800) true).map Grid.toRows)
private def box27686_26_gram313_right : Option (Grid 12) := box27686_26_gram313_rightRows.map Grid.ofRows
private theorem box27686_26_gram313_right_eq : splitChild? row27686Orientation.signs box27686_26_gram313_run0 0 0 1 10 (50318914074800) true = box27686_26_gram313_right := by decide +kernel

private def box27686_26_gram314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram313_left.bind (run row27686Orientation.signs 11 0x8174849387a1437198404381847198318173807387a1))).map Grid.toRows)
private def box27686_26_gram314_run0 : Option (Grid 12) := box27686_26_gram314_run0Rows.map Grid.ofRows
private theorem box27686_26_gram314_run0_eq : (box27686_26_gram313_left.bind (run row27686Orientation.signs 11 0x8174849387a1437198404381847198318173807387a1)) = box27686_26_gram314_run0 := by decide +kernel

private theorem box27686_26_gram314_run : box27686_26_gram313_left.bind (run row27686Orientation.signs 11 0x8174849387a1437198404381847198318173807387a1) = box27686_26_gram314_run0 :=
  box27686_26_gram314_run0_eq

def box27686_26_gram314 : Tree 12 := .close 11 0x8174849387a1437198404381847198318173807387a1
private theorem box27686_26_gram314_checked : box27686_26_gram314.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram313_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram314_run (by decide +kernel)

private def box27686_26_gram315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram313_right.bind (run row27686Orientation.signs 17 0x817487a171848174849387a19840849384714371983143758173807387a175a154a1))).map Grid.toRows)
private def box27686_26_gram315_run0 : Option (Grid 12) := box27686_26_gram315_run0Rows.map Grid.ofRows
private theorem box27686_26_gram315_run0_eq : (box27686_26_gram313_right.bind (run row27686Orientation.signs 17 0x817487a171848174849387a19840849384714371983143758173807387a175a154a1)) = box27686_26_gram315_run0 := by decide +kernel

private theorem box27686_26_gram315_run : box27686_26_gram313_right.bind (run row27686Orientation.signs 17 0x817487a171848174849387a19840849384714371983143758173807387a175a154a1) = box27686_26_gram315_run0 :=
  box27686_26_gram315_run0_eq

def box27686_26_gram315 : Tree 12 := .close 17 0x817487a171848174849387a19840849384714371983143758173807387a175a154a1
private theorem box27686_26_gram315_checked : box27686_26_gram315.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram313_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram315_run (by decide +kernel)

def box27686_26_gram313 : Tree 12 := .split 9 0x84a7817387a1917487a3a471a37197317031 1 10 (50318914074800) box27686_26_gram314 box27686_26_gram315
private theorem box27686_26_gram313_checked : box27686_26_gram313.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram309_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram313_run box27686_26_gram313_left_eq box27686_26_gram313_right_eq box27686_26_gram314_checked box27686_26_gram315_checked

def box27686_26_gram309 : Tree 12 := .split 0 0x0 1 7 (-95592158019745) box27686_26_gram310 box27686_26_gram313
private theorem box27686_26_gram309_checked : box27686_26_gram309.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram305_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram309_run box27686_26_gram309_left_eq box27686_26_gram309_right_eq box27686_26_gram310_checked box27686_26_gram313_checked

def box27686_26_gram305 : Tree 12 := .split 0 0x0 3 7 (-50643487233730) box27686_26_gram306 box27686_26_gram309
theorem box27686_26_gram305_checked : box27686_26_gram305.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram304_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram305_run box27686_26_gram305_left_eq box27686_26_gram305_right_eq box27686_26_gram306_checked box27686_26_gram309_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
