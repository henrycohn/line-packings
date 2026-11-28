module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box11.Bounds

/-! # Gram checks for row 27686 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_11_gram199_run : box27686_11_gram198_left.bind (run row27686Orientation.signs 0 0x0) = box27686_11_gram198_left :=
  run_from_zero row27686Orientation.signs 0 box27686_11_gram198_left

private def box27686_11_gram199_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram198_left 0 0 1 7 (-66143816184665) false).map Grid.toRows)
private def box27686_11_gram199_left : Option (Grid 12) := box27686_11_gram199_leftRows.map Grid.ofRows
private theorem box27686_11_gram199_left_eq : splitChild? row27686Orientation.signs box27686_11_gram198_left 0 0 1 7 (-66143816184665) false = box27686_11_gram199_left := by decide +kernel

private def box27686_11_gram199_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram198_left 0 0 1 7 (-66143816184665) true).map Grid.toRows)
private def box27686_11_gram199_right : Option (Grid 12) := box27686_11_gram199_rightRows.map Grid.ofRows
private theorem box27686_11_gram199_right_eq : splitChild? row27686Orientation.signs box27686_11_gram198_left 0 0 1 7 (-66143816184665) true = box27686_11_gram199_right := by decide +kernel

private theorem box27686_11_gram200_run : box27686_11_gram199_left.bind (run row27686Orientation.signs 0 0x0) = box27686_11_gram199_left :=
  run_from_zero row27686Orientation.signs 0 box27686_11_gram199_left

private def box27686_11_gram200_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram199_left 0 0 1 10 (66143816184664) false).map Grid.toRows)
private def box27686_11_gram200_left : Option (Grid 12) := box27686_11_gram200_leftRows.map Grid.ofRows
private theorem box27686_11_gram200_left_eq : splitChild? row27686Orientation.signs box27686_11_gram199_left 0 0 1 10 (66143816184664) false = box27686_11_gram200_left := by decide +kernel

private def box27686_11_gram200_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram199_left 0 0 1 10 (66143816184664) true).map Grid.toRows)
private def box27686_11_gram200_right : Option (Grid 12) := box27686_11_gram200_rightRows.map Grid.ofRows
private theorem box27686_11_gram200_right_eq : splitChild? row27686Orientation.signs box27686_11_gram199_left 0 0 1 10 (66143816184664) true = box27686_11_gram200_right := by decide +kernel

private def box27686_11_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram200_left.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
private def box27686_11_gram201_run0 : Option (Grid 12) := box27686_11_gram201_run0Rows.map Grid.ofRows
private theorem box27686_11_gram201_run0_eq : (box27686_11_gram200_left.bind (run row27686Orientation.signs 1 0xa471)) = box27686_11_gram201_run0 := by decide +kernel

private theorem box27686_11_gram201_run : box27686_11_gram200_left.bind (run row27686Orientation.signs 1 0xa471) = box27686_11_gram201_run0 :=
  box27686_11_gram201_run0_eq

private def box27686_11_gram201_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram201_run0 0 0 3 7 (-58167268498299) false).map Grid.toRows)
private def box27686_11_gram201_left : Option (Grid 12) := box27686_11_gram201_leftRows.map Grid.ofRows
private theorem box27686_11_gram201_left_eq : splitChild? row27686Orientation.signs box27686_11_gram201_run0 0 0 3 7 (-58167268498299) false = box27686_11_gram201_left := by decide +kernel

private def box27686_11_gram201_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram201_run0 0 0 3 7 (-58167268498299) true).map Grid.toRows)
private def box27686_11_gram201_right : Option (Grid 12) := box27686_11_gram201_rightRows.map Grid.ofRows
private theorem box27686_11_gram201_right_eq : splitChild? row27686Orientation.signs box27686_11_gram201_run0 0 0 3 7 (-58167268498299) true = box27686_11_gram201_right := by decide +kernel

private def box27686_11_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram201_left.bind (run row27686Orientation.signs 4 0x84a743a787a18731))).map Grid.toRows)
private def box27686_11_gram202_run0 : Option (Grid 12) := box27686_11_gram202_run0Rows.map Grid.ofRows
private theorem box27686_11_gram202_run0_eq : (box27686_11_gram201_left.bind (run row27686Orientation.signs 4 0x84a743a787a18731)) = box27686_11_gram202_run0 := by decide +kernel

private theorem box27686_11_gram202_run : box27686_11_gram201_left.bind (run row27686Orientation.signs 4 0x84a743a787a18731) = box27686_11_gram202_run0 :=
  box27686_11_gram202_run0_eq

private def box27686_11_gram202_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram202_run0 0 0 1 7 (-89453929917239) false).map Grid.toRows)
private def box27686_11_gram202_left : Option (Grid 12) := box27686_11_gram202_leftRows.map Grid.ofRows
private theorem box27686_11_gram202_left_eq : splitChild? row27686Orientation.signs box27686_11_gram202_run0 0 0 1 7 (-89453929917239) false = box27686_11_gram202_left := by decide +kernel

private def box27686_11_gram202_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram202_run0 0 0 1 7 (-89453929917239) true).map Grid.toRows)
private def box27686_11_gram202_right : Option (Grid 12) := box27686_11_gram202_rightRows.map Grid.ofRows
private theorem box27686_11_gram202_right_eq : splitChild? row27686Orientation.signs box27686_11_gram202_run0 0 0 1 7 (-89453929917239) true = box27686_11_gram202_right := by decide +kernel

private def box27686_11_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram202_left.bind (run row27686Orientation.signs 5 0x71434381847143717341))).map Grid.toRows)
private def box27686_11_gram203_run0 : Option (Grid 12) := box27686_11_gram203_run0Rows.map Grid.ofRows
private theorem box27686_11_gram203_run0_eq : (box27686_11_gram202_left.bind (run row27686Orientation.signs 5 0x71434381847143717341)) = box27686_11_gram203_run0 := by decide +kernel

private theorem box27686_11_gram203_run : box27686_11_gram202_left.bind (run row27686Orientation.signs 5 0x71434381847143717341) = box27686_11_gram203_run0 :=
  box27686_11_gram203_run0_eq

def box27686_11_gram203 : Tree 12 := .close 5 0x71434381847143717341
private theorem box27686_11_gram203_checked : box27686_11_gram203.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram202_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram203_run (by decide +kernel)

private def box27686_11_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram202_right.bind (run row27686Orientation.signs 7 0x8073804343818471437173417031))).map Grid.toRows)
private def box27686_11_gram204_run0 : Option (Grid 12) := box27686_11_gram204_run0Rows.map Grid.ofRows
private theorem box27686_11_gram204_run0_eq : (box27686_11_gram202_right.bind (run row27686Orientation.signs 7 0x8073804343818471437173417031)) = box27686_11_gram204_run0 := by decide +kernel

private theorem box27686_11_gram204_run : box27686_11_gram202_right.bind (run row27686Orientation.signs 7 0x8073804343818471437173417031) = box27686_11_gram204_run0 :=
  box27686_11_gram204_run0_eq

def box27686_11_gram204 : Tree 12 := .close 7 0x8073804343818471437173417031
private theorem box27686_11_gram204_checked : box27686_11_gram204.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram202_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram204_run (by decide +kernel)

def box27686_11_gram202 : Tree 12 := .split 4 0x84a743a787a18731 1 7 (-89453929917239) box27686_11_gram203 box27686_11_gram204
private theorem box27686_11_gram202_checked : box27686_11_gram202.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram201_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram202_run box27686_11_gram202_left_eq box27686_11_gram202_right_eq box27686_11_gram203_checked box27686_11_gram204_checked

private theorem box27686_11_gram205_run : box27686_11_gram201_right.bind (run row27686Orientation.signs 0 0x0) = box27686_11_gram201_right :=
  run_from_zero row27686Orientation.signs 0 box27686_11_gram201_right

private def box27686_11_gram205_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram201_right 0 0 1 7 (-89453929917239) false).map Grid.toRows)
private def box27686_11_gram205_left : Option (Grid 12) := box27686_11_gram205_leftRows.map Grid.ofRows
private theorem box27686_11_gram205_left_eq : splitChild? row27686Orientation.signs box27686_11_gram201_right 0 0 1 7 (-89453929917239) false = box27686_11_gram205_left := by decide +kernel

private def box27686_11_gram205_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram201_right 0 0 1 7 (-89453929917239) true).map Grid.toRows)
private def box27686_11_gram205_right : Option (Grid 12) := box27686_11_gram205_rightRows.map Grid.ofRows
private theorem box27686_11_gram205_right_eq : splitChild? row27686Orientation.signs box27686_11_gram201_right 0 0 1 7 (-89453929917239) true = box27686_11_gram205_right := by decide +kernel

private def box27686_11_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram205_left.bind (run row27686Orientation.signs 5 0x71434371439191749731))).map Grid.toRows)
private def box27686_11_gram206_run0 : Option (Grid 12) := box27686_11_gram206_run0Rows.map Grid.ofRows
private theorem box27686_11_gram206_run0_eq : (box27686_11_gram205_left.bind (run row27686Orientation.signs 5 0x71434371439191749731)) = box27686_11_gram206_run0 := by decide +kernel

private theorem box27686_11_gram206_run : box27686_11_gram205_left.bind (run row27686Orientation.signs 5 0x71434371439191749731) = box27686_11_gram206_run0 :=
  box27686_11_gram206_run0_eq

def box27686_11_gram206 : Tree 12 := .close 5 0x71434371439191749731
private theorem box27686_11_gram206_checked : box27686_11_gram206.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram205_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram206_run (by decide +kernel)

private def box27686_11_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram205_right.bind (run row27686Orientation.signs 26 0x9741974091407094917490749783908398738073703287a1987197417341327043a7a3879174817387a1a471a371973187317031))).map Grid.toRows)
private def box27686_11_gram207_run0 : Option (Grid 12) := box27686_11_gram207_run0Rows.map Grid.ofRows
private theorem box27686_11_gram207_run0_eq : (box27686_11_gram205_right.bind (run row27686Orientation.signs 26 0x9741974091407094917490749783908398738073703287a1987197417341327043a7a3879174817387a1a471a371973187317031)) = box27686_11_gram207_run0 := by decide +kernel

private theorem box27686_11_gram207_run : box27686_11_gram205_right.bind (run row27686Orientation.signs 26 0x9741974091407094917490749783908398738073703287a1987197417341327043a7a3879174817387a1a471a371973187317031) = box27686_11_gram207_run0 :=
  box27686_11_gram207_run0_eq

def box27686_11_gram207 : Tree 12 := .close 26 0x9741974091407094917490749783908398738073703287a1987197417341327043a7a3879174817387a1a471a371973187317031
private theorem box27686_11_gram207_checked : box27686_11_gram207.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram205_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram207_run (by decide +kernel)

def box27686_11_gram205 : Tree 12 := .split 0 0x0 1 7 (-89453929917239) box27686_11_gram206 box27686_11_gram207
private theorem box27686_11_gram205_checked : box27686_11_gram205.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram201_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram205_run box27686_11_gram205_left_eq box27686_11_gram205_right_eq box27686_11_gram206_checked box27686_11_gram207_checked

def box27686_11_gram201 : Tree 12 := .split 1 0xa471 3 7 (-58167268498299) box27686_11_gram202 box27686_11_gram205
private theorem box27686_11_gram201_checked : box27686_11_gram201.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram200_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram201_run box27686_11_gram201_left_eq box27686_11_gram201_right_eq box27686_11_gram202_checked box27686_11_gram205_checked

private def box27686_11_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram200_right.bind (run row27686Orientation.signs 1 0xa371))).map Grid.toRows)
private def box27686_11_gram208_run0 : Option (Grid 12) := box27686_11_gram208_run0Rows.map Grid.ofRows
private theorem box27686_11_gram208_run0_eq : (box27686_11_gram200_right.bind (run row27686Orientation.signs 1 0xa371)) = box27686_11_gram208_run0 := by decide +kernel

private theorem box27686_11_gram208_run : box27686_11_gram200_right.bind (run row27686Orientation.signs 1 0xa371) = box27686_11_gram208_run0 :=
  box27686_11_gram208_run0_eq

private def box27686_11_gram208_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram208_run0 0 0 3 7 (-58167268498299) false).map Grid.toRows)
private def box27686_11_gram208_left : Option (Grid 12) := box27686_11_gram208_leftRows.map Grid.ofRows
private theorem box27686_11_gram208_left_eq : splitChild? row27686Orientation.signs box27686_11_gram208_run0 0 0 3 7 (-58167268498299) false = box27686_11_gram208_left := by decide +kernel

private def box27686_11_gram208_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram208_run0 0 0 3 7 (-58167268498299) true).map Grid.toRows)
private def box27686_11_gram208_right : Option (Grid 12) := box27686_11_gram208_rightRows.map Grid.ofRows
private theorem box27686_11_gram208_right_eq : splitChild? row27686Orientation.signs box27686_11_gram208_run0 0 0 3 7 (-58167268498299) true = box27686_11_gram208_right := by decide +kernel

private theorem box27686_11_gram209_run : box27686_11_gram208_left.bind (run row27686Orientation.signs 0 0x0) = box27686_11_gram208_left :=
  run_from_zero row27686Orientation.signs 0 box27686_11_gram208_left

private def box27686_11_gram209_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram208_left 0 0 1 10 (89453929917238) false).map Grid.toRows)
private def box27686_11_gram209_left : Option (Grid 12) := box27686_11_gram209_leftRows.map Grid.ofRows
private theorem box27686_11_gram209_left_eq : splitChild? row27686Orientation.signs box27686_11_gram208_left 0 0 1 10 (89453929917238) false = box27686_11_gram209_left := by decide +kernel

private def box27686_11_gram209_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram208_left 0 0 1 10 (89453929917238) true).map Grid.toRows)
private def box27686_11_gram209_right : Option (Grid 12) := box27686_11_gram209_rightRows.map Grid.ofRows
private theorem box27686_11_gram209_right_eq : splitChild? row27686Orientation.signs box27686_11_gram208_left 0 0 1 10 (89453929917238) true = box27686_11_gram209_right := by decide +kernel

private def box27686_11_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram209_left.bind (run row27686Orientation.signs 7 0x714343717341437575a154a1a471))).map Grid.toRows)
private def box27686_11_gram210_run0 : Option (Grid 12) := box27686_11_gram210_run0Rows.map Grid.ofRows
private theorem box27686_11_gram210_run0_eq : (box27686_11_gram209_left.bind (run row27686Orientation.signs 7 0x714343717341437575a154a1a471)) = box27686_11_gram210_run0 := by decide +kernel

private theorem box27686_11_gram210_run : box27686_11_gram209_left.bind (run row27686Orientation.signs 7 0x714343717341437575a154a1a471) = box27686_11_gram210_run0 :=
  box27686_11_gram210_run0_eq

def box27686_11_gram210 : Tree 12 := .close 7 0x714343717341437575a154a1a471
private theorem box27686_11_gram210_checked : box27686_11_gram210.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram209_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram210_run (by decide +kernel)

private def box27686_11_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram209_right.bind (run row27686Orientation.signs 7 0x714343717341437575a154a1a471))).map Grid.toRows)
private def box27686_11_gram211_run0 : Option (Grid 12) := box27686_11_gram211_run0Rows.map Grid.ofRows
private theorem box27686_11_gram211_run0_eq : (box27686_11_gram209_right.bind (run row27686Orientation.signs 7 0x714343717341437575a154a1a471)) = box27686_11_gram211_run0 := by decide +kernel

private theorem box27686_11_gram211_run : box27686_11_gram209_right.bind (run row27686Orientation.signs 7 0x714343717341437575a154a1a471) = box27686_11_gram211_run0 :=
  box27686_11_gram211_run0_eq

def box27686_11_gram211 : Tree 12 := .close 7 0x714343717341437575a154a1a471
private theorem box27686_11_gram211_checked : box27686_11_gram211.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram209_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram211_run (by decide +kernel)

def box27686_11_gram209 : Tree 12 := .split 0 0x0 1 10 (89453929917238) box27686_11_gram210 box27686_11_gram211
private theorem box27686_11_gram209_checked : box27686_11_gram209.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram208_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram209_run box27686_11_gram209_left_eq box27686_11_gram209_right_eq box27686_11_gram210_checked box27686_11_gram211_checked

private def box27686_11_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram208_right.bind (run row27686Orientation.signs 2 0x87a39731))).map Grid.toRows)
private def box27686_11_gram212_run0 : Option (Grid 12) := box27686_11_gram212_run0Rows.map Grid.ofRows
private theorem box27686_11_gram212_run0_eq : (box27686_11_gram208_right.bind (run row27686Orientation.signs 2 0x87a39731)) = box27686_11_gram212_run0 := by decide +kernel

private theorem box27686_11_gram212_run : box27686_11_gram208_right.bind (run row27686Orientation.signs 2 0x87a39731) = box27686_11_gram212_run0 :=
  box27686_11_gram212_run0_eq

private def box27686_11_gram212_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram212_run0 0 0 1 10 (89453929917238) false).map Grid.toRows)
private def box27686_11_gram212_left : Option (Grid 12) := box27686_11_gram212_leftRows.map Grid.ofRows
private theorem box27686_11_gram212_left_eq : splitChild? row27686Orientation.signs box27686_11_gram212_run0 0 0 1 10 (89453929917238) false = box27686_11_gram212_left := by decide +kernel

private def box27686_11_gram212_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram212_run0 0 0 1 10 (89453929917238) true).map Grid.toRows)
private def box27686_11_gram212_right : Option (Grid 12) := box27686_11_gram212_rightRows.map Grid.ofRows
private theorem box27686_11_gram212_right_eq : splitChild? row27686Orientation.signs box27686_11_gram212_run0 0 0 1 10 (89453929917238) true = box27686_11_gram212_right := by decide +kernel

private def box27686_11_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram212_left.bind (run row27686Orientation.signs 32 0x31747143437173207094718484939783817387a19871974191749783817387a19871974191409783817387a198719741403184a78173914387a143714375817387a175a154a1a471))).map Grid.toRows)
private def box27686_11_gram213_run0 : Option (Grid 12) := box27686_11_gram213_run0Rows.map Grid.ofRows
private theorem box27686_11_gram213_run0_eq : (box27686_11_gram212_left.bind (run row27686Orientation.signs 32 0x31747143437173207094718484939783817387a19871974191749783817387a19871974191409783817387a198719741403184a78173914387a143714375817387a175a154a1a471)) = box27686_11_gram213_run0 := by decide +kernel

private def box27686_11_gram213_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram213_run0.bind (run row27686Orientation.signs 4 0x3174714343717320))).map Grid.toRows)
private def box27686_11_gram213_run32 : Option (Grid 12) := box27686_11_gram213_run32Rows.map Grid.ofRows
private theorem box27686_11_gram213_run32_eq : (box27686_11_gram213_run0.bind (run row27686Orientation.signs 4 0x3174714343717320)) = box27686_11_gram213_run32 := by decide +kernel

private theorem box27686_11_gram213_run : box27686_11_gram212_left.bind (run row27686Orientation.signs 36 0x31747143437173207094718484939783817387a19871974191749783817387a19871974191409783817387a198719741403184a78173914387a143714375817387a175a154a1a471) = box27686_11_gram213_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x31747143437173207094718484939783817387a19871974191749783817387a19871974191409783817387a198719741403184a78173914387a143714375817387a175a154a1a471 box27686_11_gram213_run0_eq (box27686_11_gram213_run32_eq)

def box27686_11_gram213 : Tree 12 := .close 36 0x31747143437173207094718484939783817387a19871974191749783817387a19871974191409783817387a198719741403184a78173914387a143714375817387a175a154a1a471
private theorem box27686_11_gram213_checked : box27686_11_gram213.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram212_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram213_run (by decide +kernel)

private def box27686_11_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram212_right.bind (run row27686Orientation.signs 4 0x437575a154a1a471))).map Grid.toRows)
private def box27686_11_gram214_run0 : Option (Grid 12) := box27686_11_gram214_run0Rows.map Grid.ofRows
private theorem box27686_11_gram214_run0_eq : (box27686_11_gram212_right.bind (run row27686Orientation.signs 4 0x437575a154a1a471)) = box27686_11_gram214_run0 := by decide +kernel

private theorem box27686_11_gram214_run : box27686_11_gram212_right.bind (run row27686Orientation.signs 4 0x437575a154a1a471) = box27686_11_gram214_run0 :=
  box27686_11_gram214_run0_eq

private def box27686_11_gram214_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram214_run0 0 0 1 7 (-89453929917239) false).map Grid.toRows)
private def box27686_11_gram214_left : Option (Grid 12) := box27686_11_gram214_leftRows.map Grid.ofRows
private theorem box27686_11_gram214_left_eq : splitChild? row27686Orientation.signs box27686_11_gram214_run0 0 0 1 7 (-89453929917239) false = box27686_11_gram214_left := by decide +kernel

private def box27686_11_gram214_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram214_run0 0 0 1 7 (-89453929917239) true).map Grid.toRows)
private def box27686_11_gram214_right : Option (Grid 12) := box27686_11_gram214_rightRows.map Grid.ofRows
private theorem box27686_11_gram214_right_eq : splitChild? row27686Orientation.signs box27686_11_gram214_run0 0 0 1 7 (-89453929917239) true = box27686_11_gram214_right := by decide +kernel

private def box27686_11_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram214_left.bind (run row27686Orientation.signs 2 0x71434371))).map Grid.toRows)
private def box27686_11_gram215_run0 : Option (Grid 12) := box27686_11_gram215_run0Rows.map Grid.ofRows
private theorem box27686_11_gram215_run0_eq : (box27686_11_gram214_left.bind (run row27686Orientation.signs 2 0x71434371)) = box27686_11_gram215_run0 := by decide +kernel

private theorem box27686_11_gram215_run : box27686_11_gram214_left.bind (run row27686Orientation.signs 2 0x71434371) = box27686_11_gram215_run0 :=
  box27686_11_gram215_run0_eq

def box27686_11_gram215 : Tree 12 := .close 2 0x71434371
private theorem box27686_11_gram215_checked : box27686_11_gram215.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram214_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram215_run (by decide +kernel)

private def box27686_11_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram214_right.bind (run row27686Orientation.signs 2 0x31744371))).map Grid.toRows)
private def box27686_11_gram216_run0 : Option (Grid 12) := box27686_11_gram216_run0Rows.map Grid.ofRows
private theorem box27686_11_gram216_run0_eq : (box27686_11_gram214_right.bind (run row27686Orientation.signs 2 0x31744371)) = box27686_11_gram216_run0 := by decide +kernel

private theorem box27686_11_gram216_run : box27686_11_gram214_right.bind (run row27686Orientation.signs 2 0x31744371) = box27686_11_gram216_run0 :=
  box27686_11_gram216_run0_eq

def box27686_11_gram216 : Tree 12 := .close 2 0x31744371
private theorem box27686_11_gram216_checked : box27686_11_gram216.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram214_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram216_run (by decide +kernel)

def box27686_11_gram214 : Tree 12 := .split 4 0x437575a154a1a471 1 7 (-89453929917239) box27686_11_gram215 box27686_11_gram216
private theorem box27686_11_gram214_checked : box27686_11_gram214.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram212_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram214_run box27686_11_gram214_left_eq box27686_11_gram214_right_eq box27686_11_gram215_checked box27686_11_gram216_checked

def box27686_11_gram212 : Tree 12 := .split 2 0x87a39731 1 10 (89453929917238) box27686_11_gram213 box27686_11_gram214
private theorem box27686_11_gram212_checked : box27686_11_gram212.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram208_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram212_run box27686_11_gram212_left_eq box27686_11_gram212_right_eq box27686_11_gram213_checked box27686_11_gram214_checked

def box27686_11_gram208 : Tree 12 := .split 1 0xa371 3 7 (-58167268498299) box27686_11_gram209 box27686_11_gram212
private theorem box27686_11_gram208_checked : box27686_11_gram208.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram200_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram208_run box27686_11_gram208_left_eq box27686_11_gram208_right_eq box27686_11_gram209_checked box27686_11_gram212_checked

def box27686_11_gram200 : Tree 12 := .split 0 0x0 1 10 (66143816184664) box27686_11_gram201 box27686_11_gram208
private theorem box27686_11_gram200_checked : box27686_11_gram200.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram199_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram200_run box27686_11_gram200_left_eq box27686_11_gram200_right_eq box27686_11_gram201_checked box27686_11_gram208_checked

private def box27686_11_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram199_right.bind (run row27686Orientation.signs 4 0x2130703232707031))).map Grid.toRows)
private def box27686_11_gram217_run0 : Option (Grid 12) := box27686_11_gram217_run0Rows.map Grid.ofRows
private theorem box27686_11_gram217_run0_eq : (box27686_11_gram199_right.bind (run row27686Orientation.signs 4 0x2130703232707031)) = box27686_11_gram217_run0 := by decide +kernel

private theorem box27686_11_gram217_run : box27686_11_gram199_right.bind (run row27686Orientation.signs 4 0x2130703232707031) = box27686_11_gram217_run0 :=
  box27686_11_gram217_run0_eq

private def box27686_11_gram217_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram217_run0 0 0 1 10 (66143816184664) false).map Grid.toRows)
private def box27686_11_gram217_left : Option (Grid 12) := box27686_11_gram217_leftRows.map Grid.ofRows
private theorem box27686_11_gram217_left_eq : splitChild? row27686Orientation.signs box27686_11_gram217_run0 0 0 1 10 (66143816184664) false = box27686_11_gram217_left := by decide +kernel

private def box27686_11_gram217_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram217_run0 0 0 1 10 (66143816184664) true).map Grid.toRows)
private def box27686_11_gram217_right : Option (Grid 12) := box27686_11_gram217_rightRows.map Grid.ofRows
private theorem box27686_11_gram217_right_eq : splitChild? row27686Orientation.signs box27686_11_gram217_run0 0 0 1 10 (66143816184664) true = box27686_11_gram217_right := by decide +kernel

private theorem box27686_11_gram218_run : box27686_11_gram217_left.bind (run row27686Orientation.signs 0 0x0) = box27686_11_gram217_left :=
  run_from_zero row27686Orientation.signs 0 box27686_11_gram217_left

private def box27686_11_gram218_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram217_left 0 0 3 7 (-58167268498299) false).map Grid.toRows)
private def box27686_11_gram218_left : Option (Grid 12) := box27686_11_gram218_leftRows.map Grid.ofRows
private theorem box27686_11_gram218_left_eq : splitChild? row27686Orientation.signs box27686_11_gram217_left 0 0 3 7 (-58167268498299) false = box27686_11_gram218_left := by decide +kernel

private def box27686_11_gram218_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram217_left 0 0 3 7 (-58167268498299) true).map Grid.toRows)
private def box27686_11_gram218_right : Option (Grid 12) := box27686_11_gram218_rightRows.map Grid.ofRows
private theorem box27686_11_gram218_right_eq : splitChild? row27686Orientation.signs box27686_11_gram217_left 0 0 3 7 (-58167268498299) true = box27686_11_gram218_right := by decide +kernel

private def box27686_11_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram218_left.bind (run row27686Orientation.signs 10 0x7021217021303210217370323270213070323270))).map Grid.toRows)
private def box27686_11_gram219_run0 : Option (Grid 12) := box27686_11_gram219_run0Rows.map Grid.ofRows
private theorem box27686_11_gram219_run0_eq : (box27686_11_gram218_left.bind (run row27686Orientation.signs 10 0x7021217021303210217370323270213070323270)) = box27686_11_gram219_run0 := by decide +kernel

private theorem box27686_11_gram219_run : box27686_11_gram218_left.bind (run row27686Orientation.signs 10 0x7021217021303210217370323270213070323270) = box27686_11_gram219_run0 :=
  box27686_11_gram219_run0_eq

def box27686_11_gram219 : Tree 12 := .close 10 0x7021217021303210217370323270213070323270
private theorem box27686_11_gram219_checked : box27686_11_gram219.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram218_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram219_run (by decide +kernel)

private def box27686_11_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram218_right.bind (run row27686Orientation.signs 7 0x1073703273212130321021733270))).map Grid.toRows)
private def box27686_11_gram220_run0 : Option (Grid 12) := box27686_11_gram220_run0Rows.map Grid.ofRows
private theorem box27686_11_gram220_run0_eq : (box27686_11_gram218_right.bind (run row27686Orientation.signs 7 0x1073703273212130321021733270)) = box27686_11_gram220_run0 := by decide +kernel

private theorem box27686_11_gram220_run : box27686_11_gram218_right.bind (run row27686Orientation.signs 7 0x1073703273212130321021733270) = box27686_11_gram220_run0 :=
  box27686_11_gram220_run0_eq

def box27686_11_gram220 : Tree 12 := .close 7 0x1073703273212130321021733270
private theorem box27686_11_gram220_checked : box27686_11_gram220.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram218_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram220_run (by decide +kernel)

def box27686_11_gram218 : Tree 12 := .split 0 0x0 3 7 (-58167268498299) box27686_11_gram219 box27686_11_gram220
private theorem box27686_11_gram218_checked : box27686_11_gram218.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram217_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram218_run box27686_11_gram218_left_eq box27686_11_gram218_right_eq box27686_11_gram219_checked box27686_11_gram220_checked

private theorem box27686_11_gram221_run : box27686_11_gram217_right.bind (run row27686Orientation.signs 0 0x0) = box27686_11_gram217_right :=
  run_from_zero row27686Orientation.signs 0 box27686_11_gram217_right

private def box27686_11_gram221_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram217_right 0 0 3 7 (-58167268498299) false).map Grid.toRows)
private def box27686_11_gram221_left : Option (Grid 12) := box27686_11_gram221_leftRows.map Grid.ofRows
private theorem box27686_11_gram221_left_eq : splitChild? row27686Orientation.signs box27686_11_gram217_right 0 0 3 7 (-58167268498299) false = box27686_11_gram221_left := by decide +kernel

private def box27686_11_gram221_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram217_right 0 0 3 7 (-58167268498299) true).map Grid.toRows)
private def box27686_11_gram221_right : Option (Grid 12) := box27686_11_gram221_rightRows.map Grid.ofRows
private theorem box27686_11_gram221_right_eq : splitChild? row27686Orientation.signs box27686_11_gram217_right 0 0 3 7 (-58167268498299) true = box27686_11_gram221_right := by decide +kernel

private def box27686_11_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram221_left.bind (run row27686Orientation.signs 10 0x7021217021303210217370323270213070323270))).map Grid.toRows)
private def box27686_11_gram222_run0 : Option (Grid 12) := box27686_11_gram222_run0Rows.map Grid.ofRows
private theorem box27686_11_gram222_run0_eq : (box27686_11_gram221_left.bind (run row27686Orientation.signs 10 0x7021217021303210217370323270213070323270)) = box27686_11_gram222_run0 := by decide +kernel

private theorem box27686_11_gram222_run : box27686_11_gram221_left.bind (run row27686Orientation.signs 10 0x7021217021303210217370323270213070323270) = box27686_11_gram222_run0 :=
  box27686_11_gram222_run0_eq

def box27686_11_gram222 : Tree 12 := .close 10 0x7021217021303210217370323270213070323270
private theorem box27686_11_gram222_checked : box27686_11_gram222.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram221_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram222_run (by decide +kernel)

private def box27686_11_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram221_right.bind (run row27686Orientation.signs 7 0x1073703273212130321021733270))).map Grid.toRows)
private def box27686_11_gram223_run0 : Option (Grid 12) := box27686_11_gram223_run0Rows.map Grid.ofRows
private theorem box27686_11_gram223_run0_eq : (box27686_11_gram221_right.bind (run row27686Orientation.signs 7 0x1073703273212130321021733270)) = box27686_11_gram223_run0 := by decide +kernel

private theorem box27686_11_gram223_run : box27686_11_gram221_right.bind (run row27686Orientation.signs 7 0x1073703273212130321021733270) = box27686_11_gram223_run0 :=
  box27686_11_gram223_run0_eq

def box27686_11_gram223 : Tree 12 := .close 7 0x1073703273212130321021733270
private theorem box27686_11_gram223_checked : box27686_11_gram223.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram221_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram223_run (by decide +kernel)

def box27686_11_gram221 : Tree 12 := .split 0 0x0 3 7 (-58167268498299) box27686_11_gram222 box27686_11_gram223
private theorem box27686_11_gram221_checked : box27686_11_gram221.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram217_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram221_run box27686_11_gram221_left_eq box27686_11_gram221_right_eq box27686_11_gram222_checked box27686_11_gram223_checked

def box27686_11_gram217 : Tree 12 := .split 4 0x2130703232707031 1 10 (66143816184664) box27686_11_gram218 box27686_11_gram221
private theorem box27686_11_gram217_checked : box27686_11_gram217.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram199_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram217_run box27686_11_gram217_left_eq box27686_11_gram217_right_eq box27686_11_gram218_checked box27686_11_gram221_checked

def box27686_11_gram199 : Tree 12 := .split 0 0x0 1 7 (-66143816184665) box27686_11_gram200 box27686_11_gram217
theorem box27686_11_gram199_checked : box27686_11_gram199.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram198_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram199_run box27686_11_gram199_left_eq box27686_11_gram199_right_eq box27686_11_gram200_checked box27686_11_gram217_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
