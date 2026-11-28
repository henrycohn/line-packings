module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box27.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box27.Bounds

/-! # Gram checks for row 27686 on coherence interval 27

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_27_gram306_run : box27686_27_gram305_left.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram305_left :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram305_left

private def box27686_27_gram306_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram305_left 0 0 1 10 (73412560012546) false).map Grid.toRows)
private def box27686_27_gram306_left : Option (Grid 12) := box27686_27_gram306_leftRows.map Grid.ofRows
private theorem box27686_27_gram306_left_eq : splitChild? row27686Orientation.signs box27686_27_gram305_left 0 0 1 10 (73412560012546) false = box27686_27_gram306_left := by decide +kernel

private def box27686_27_gram306_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram305_left 0 0 1 10 (73412560012546) true).map Grid.toRows)
private def box27686_27_gram306_right : Option (Grid 12) := box27686_27_gram306_rightRows.map Grid.ofRows
private theorem box27686_27_gram306_right_eq : splitChild? row27686Orientation.signs box27686_27_gram305_left 0 0 1 10 (73412560012546) true = box27686_27_gram306_right := by decide +kernel

private theorem box27686_27_gram307_run : box27686_27_gram306_left.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram306_left :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram306_left

private def box27686_27_gram307_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram306_left 0 0 3 7 (-50130100256815) false).map Grid.toRows)
private def box27686_27_gram307_left : Option (Grid 12) := box27686_27_gram307_leftRows.map Grid.ofRows
private theorem box27686_27_gram307_left_eq : splitChild? row27686Orientation.signs box27686_27_gram306_left 0 0 3 7 (-50130100256815) false = box27686_27_gram307_left := by decide +kernel

private def box27686_27_gram307_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram306_left 0 0 3 7 (-50130100256815) true).map Grid.toRows)
private def box27686_27_gram307_right : Option (Grid 12) := box27686_27_gram307_rightRows.map Grid.ofRows
private theorem box27686_27_gram307_right_eq : splitChild? row27686Orientation.signs box27686_27_gram306_left 0 0 3 7 (-50130100256815) true = box27686_27_gram307_right := by decide +kernel

private theorem box27686_27_gram308_run : box27686_27_gram307_left.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram307_left :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram307_left

private def box27686_27_gram308_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram307_left 0 0 1 7 (-96003797649718) false).map Grid.toRows)
private def box27686_27_gram308_left : Option (Grid 12) := box27686_27_gram308_leftRows.map Grid.ofRows
private theorem box27686_27_gram308_left_eq : splitChild? row27686Orientation.signs box27686_27_gram307_left 0 0 1 7 (-96003797649718) false = box27686_27_gram308_left := by decide +kernel

private def box27686_27_gram308_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram307_left 0 0 1 7 (-96003797649718) true).map Grid.toRows)
private def box27686_27_gram308_right : Option (Grid 12) := box27686_27_gram308_rightRows.map Grid.ofRows
private theorem box27686_27_gram308_right_eq : splitChild? row27686Orientation.signs box27686_27_gram307_left 0 0 1 7 (-96003797649718) true = box27686_27_gram308_right := by decide +kernel

private def box27686_27_gram309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram308_left.bind (run row27686Orientation.signs 4 0x7341439191749731))).map Grid.toRows)
private def box27686_27_gram309_run0 : Option (Grid 12) := box27686_27_gram309_run0Rows.map Grid.ofRows
private theorem box27686_27_gram309_run0_eq : (box27686_27_gram308_left.bind (run row27686Orientation.signs 4 0x7341439191749731)) = box27686_27_gram309_run0 := by decide +kernel

private theorem box27686_27_gram309_run : box27686_27_gram308_left.bind (run row27686Orientation.signs 4 0x7341439191749731) = box27686_27_gram309_run0 :=
  box27686_27_gram309_run0_eq

def box27686_27_gram309 : Tree 12 := .close 4 0x7341439191749731
private theorem box27686_27_gram309_checked : box27686_27_gram309.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram308_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram309_run (by decide +kernel)

private def box27686_27_gram310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram308_right.bind (run row27686Orientation.signs 6 0x714343717341439191749731))).map Grid.toRows)
private def box27686_27_gram310_run0 : Option (Grid 12) := box27686_27_gram310_run0Rows.map Grid.ofRows
private theorem box27686_27_gram310_run0_eq : (box27686_27_gram308_right.bind (run row27686Orientation.signs 6 0x714343717341439191749731)) = box27686_27_gram310_run0 := by decide +kernel

private theorem box27686_27_gram310_run : box27686_27_gram308_right.bind (run row27686Orientation.signs 6 0x714343717341439191749731) = box27686_27_gram310_run0 :=
  box27686_27_gram310_run0_eq

def box27686_27_gram310 : Tree 12 := .close 6 0x714343717341439191749731
private theorem box27686_27_gram310_checked : box27686_27_gram310.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram308_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram310_run (by decide +kernel)

def box27686_27_gram308 : Tree 12 := .split 0 0x0 1 7 (-96003797649718) box27686_27_gram309 box27686_27_gram310
private theorem box27686_27_gram308_checked : box27686_27_gram308.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram307_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram308_run box27686_27_gram308_left_eq box27686_27_gram308_right_eq box27686_27_gram309_checked box27686_27_gram310_checked

private theorem box27686_27_gram311_run : box27686_27_gram307_right.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram307_right :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram307_right

private def box27686_27_gram311_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram307_right 0 0 1 7 (-96003797649718) false).map Grid.toRows)
private def box27686_27_gram311_left : Option (Grid 12) := box27686_27_gram311_leftRows.map Grid.ofRows
private theorem box27686_27_gram311_left_eq : splitChild? row27686Orientation.signs box27686_27_gram307_right 0 0 1 7 (-96003797649718) false = box27686_27_gram311_left := by decide +kernel

private def box27686_27_gram311_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram307_right 0 0 1 7 (-96003797649718) true).map Grid.toRows)
private def box27686_27_gram311_right : Option (Grid 12) := box27686_27_gram311_rightRows.map Grid.ofRows
private theorem box27686_27_gram311_right_eq : splitChild? row27686Orientation.signs box27686_27_gram307_right 0 0 1 7 (-96003797649718) true = box27686_27_gram311_right := by decide +kernel

private def box27686_27_gram312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram311_left.bind (run row27686Orientation.signs 3 0x87a3a3717031))).map Grid.toRows)
private def box27686_27_gram312_run0 : Option (Grid 12) := box27686_27_gram312_run0Rows.map Grid.ofRows
private theorem box27686_27_gram312_run0_eq : (box27686_27_gram311_left.bind (run row27686Orientation.signs 3 0x87a3a3717031)) = box27686_27_gram312_run0 := by decide +kernel

private theorem box27686_27_gram312_run : box27686_27_gram311_left.bind (run row27686Orientation.signs 3 0x87a3a3717031) = box27686_27_gram312_run0 :=
  box27686_27_gram312_run0_eq

private def box27686_27_gram312_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram312_run0 0 0 1 10 (50821322375375) false).map Grid.toRows)
private def box27686_27_gram312_left : Option (Grid 12) := box27686_27_gram312_leftRows.map Grid.ofRows
private theorem box27686_27_gram312_left_eq : splitChild? row27686Orientation.signs box27686_27_gram312_run0 0 0 1 10 (50821322375375) false = box27686_27_gram312_left := by decide +kernel

private def box27686_27_gram312_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram312_run0 0 0 1 10 (50821322375375) true).map Grid.toRows)
private def box27686_27_gram312_right : Option (Grid 12) := box27686_27_gram312_rightRows.map Grid.ofRows
private theorem box27686_27_gram312_right_eq : splitChild? row27686Orientation.signs box27686_27_gram312_run0 0 0 1 10 (50821322375375) true = box27686_27_gram312_right := by decide +kernel

private def box27686_27_gram313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram312_left.bind (run row27686Orientation.signs 11 0x81748493981091434371438184a78173807387a1a471))).map Grid.toRows)
private def box27686_27_gram313_run0 : Option (Grid 12) := box27686_27_gram313_run0Rows.map Grid.ofRows
private theorem box27686_27_gram313_run0_eq : (box27686_27_gram312_left.bind (run row27686Orientation.signs 11 0x81748493981091434371438184a78173807387a1a471)) = box27686_27_gram313_run0 := by decide +kernel

private theorem box27686_27_gram313_run : box27686_27_gram312_left.bind (run row27686Orientation.signs 11 0x81748493981091434371438184a78173807387a1a471) = box27686_27_gram313_run0 :=
  box27686_27_gram313_run0_eq

def box27686_27_gram313 : Tree 12 := .close 11 0x81748493981091434371438184a78173807387a1a471
private theorem box27686_27_gram313_checked : box27686_27_gram313.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram312_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram313_run (by decide +kernel)

private def box27686_27_gram314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram312_right.bind (run row27686Orientation.signs 14 0x8174849398108073914387a143717341437587a375a154a1a471a371))).map Grid.toRows)
private def box27686_27_gram314_run0 : Option (Grid 12) := box27686_27_gram314_run0Rows.map Grid.ofRows
private theorem box27686_27_gram314_run0_eq : (box27686_27_gram312_right.bind (run row27686Orientation.signs 14 0x8174849398108073914387a143717341437587a375a154a1a471a371)) = box27686_27_gram314_run0 := by decide +kernel

private theorem box27686_27_gram314_run : box27686_27_gram312_right.bind (run row27686Orientation.signs 14 0x8174849398108073914387a143717341437587a375a154a1a471a371) = box27686_27_gram314_run0 :=
  box27686_27_gram314_run0_eq

def box27686_27_gram314 : Tree 12 := .close 14 0x8174849398108073914387a143717341437587a375a154a1a471a371
private theorem box27686_27_gram314_checked : box27686_27_gram314.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram312_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram314_run (by decide +kernel)

def box27686_27_gram312 : Tree 12 := .split 3 0x87a3a3717031 1 10 (50821322375375) box27686_27_gram313 box27686_27_gram314
private theorem box27686_27_gram312_checked : box27686_27_gram312.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram311_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram312_run box27686_27_gram312_left_eq box27686_27_gram312_right_eq box27686_27_gram313_checked box27686_27_gram314_checked

private def box27686_27_gram315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram311_right.bind (run row27686Orientation.signs 9 0x84a7817387a1917487a3a471a37197317031))).map Grid.toRows)
private def box27686_27_gram315_run0 : Option (Grid 12) := box27686_27_gram315_run0Rows.map Grid.ofRows
private theorem box27686_27_gram315_run0_eq : (box27686_27_gram311_right.bind (run row27686Orientation.signs 9 0x84a7817387a1917487a3a471a37197317031)) = box27686_27_gram315_run0 := by decide +kernel

private theorem box27686_27_gram315_run : box27686_27_gram311_right.bind (run row27686Orientation.signs 9 0x84a7817387a1917487a3a471a37197317031) = box27686_27_gram315_run0 :=
  box27686_27_gram315_run0_eq

private def box27686_27_gram315_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram315_run0 0 0 1 10 (50821322375375) false).map Grid.toRows)
private def box27686_27_gram315_left : Option (Grid 12) := box27686_27_gram315_leftRows.map Grid.ofRows
private theorem box27686_27_gram315_left_eq : splitChild? row27686Orientation.signs box27686_27_gram315_run0 0 0 1 10 (50821322375375) false = box27686_27_gram315_left := by decide +kernel

private def box27686_27_gram315_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram315_run0 0 0 1 10 (50821322375375) true).map Grid.toRows)
private def box27686_27_gram315_right : Option (Grid 12) := box27686_27_gram315_rightRows.map Grid.ofRows
private theorem box27686_27_gram315_right_eq : splitChild? row27686Orientation.signs box27686_27_gram315_run0 0 0 1 10 (50821322375375) true = box27686_27_gram315_right := by decide +kernel

private def box27686_27_gram316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram315_left.bind (run row27686Orientation.signs 16 0x9831917481748493978387a1437198408173807387a1438184719831817387a1))).map Grid.toRows)
private def box27686_27_gram316_run0 : Option (Grid 12) := box27686_27_gram316_run0Rows.map Grid.ofRows
private theorem box27686_27_gram316_run0_eq : (box27686_27_gram315_left.bind (run row27686Orientation.signs 16 0x9831917481748493978387a1437198408173807387a1438184719831817387a1)) = box27686_27_gram316_run0 := by decide +kernel

private theorem box27686_27_gram316_run : box27686_27_gram315_left.bind (run row27686Orientation.signs 16 0x9831917481748493978387a1437198408173807387a1438184719831817387a1) = box27686_27_gram316_run0 :=
  box27686_27_gram316_run0_eq

def box27686_27_gram316 : Tree 12 := .close 16 0x9831917481748493978387a1437198408173807387a1438184719831817387a1
private theorem box27686_27_gram316_checked : box27686_27_gram316.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram315_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram316_run (by decide +kernel)

private def box27686_27_gram317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram315_right.bind (run row27686Orientation.signs 27 0x8174849387a14371718481748493847198409810849398539543914387a185a1857184714371437595748173807387a175a154a1a471))).map Grid.toRows)
private def box27686_27_gram317_run0 : Option (Grid 12) := box27686_27_gram317_run0Rows.map Grid.ofRows
private theorem box27686_27_gram317_run0_eq : (box27686_27_gram315_right.bind (run row27686Orientation.signs 27 0x8174849387a14371718481748493847198409810849398539543914387a185a1857184714371437595748173807387a175a154a1a471)) = box27686_27_gram317_run0 := by decide +kernel

private theorem box27686_27_gram317_run : box27686_27_gram315_right.bind (run row27686Orientation.signs 27 0x8174849387a14371718481748493847198409810849398539543914387a185a1857184714371437595748173807387a175a154a1a471) = box27686_27_gram317_run0 :=
  box27686_27_gram317_run0_eq

def box27686_27_gram317 : Tree 12 := .close 27 0x8174849387a14371718481748493847198409810849398539543914387a185a1857184714371437595748173807387a175a154a1a471
private theorem box27686_27_gram317_checked : box27686_27_gram317.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram315_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram317_run (by decide +kernel)

def box27686_27_gram315 : Tree 12 := .split 9 0x84a7817387a1917487a3a471a37197317031 1 10 (50821322375375) box27686_27_gram316 box27686_27_gram317
private theorem box27686_27_gram315_checked : box27686_27_gram315.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram311_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram315_run box27686_27_gram315_left_eq box27686_27_gram315_right_eq box27686_27_gram316_checked box27686_27_gram317_checked

def box27686_27_gram311 : Tree 12 := .split 0 0x0 1 7 (-96003797649718) box27686_27_gram312 box27686_27_gram315
private theorem box27686_27_gram311_checked : box27686_27_gram311.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram307_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram311_run box27686_27_gram311_left_eq box27686_27_gram311_right_eq box27686_27_gram312_checked box27686_27_gram315_checked

def box27686_27_gram307 : Tree 12 := .split 0 0x0 3 7 (-50130100256815) box27686_27_gram308 box27686_27_gram311
private theorem box27686_27_gram307_checked : box27686_27_gram307.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram306_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram307_run box27686_27_gram307_left_eq box27686_27_gram307_right_eq box27686_27_gram308_checked box27686_27_gram311_checked

private def box27686_27_gram318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram306_right.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box27686_27_gram318_run0 : Option (Grid 12) := box27686_27_gram318_run0Rows.map Grid.ofRows
private theorem box27686_27_gram318_run0_eq : (box27686_27_gram306_right.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_27_gram318_run0 := by decide +kernel

private theorem box27686_27_gram318_run : box27686_27_gram306_right.bind (run row27686Orientation.signs 1 0x75a1) = box27686_27_gram318_run0 :=
  box27686_27_gram318_run0_eq

private def box27686_27_gram318_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram318_run0 0 0 3 7 (-50130100256815) false).map Grid.toRows)
private def box27686_27_gram318_left : Option (Grid 12) := box27686_27_gram318_leftRows.map Grid.ofRows
private theorem box27686_27_gram318_left_eq : splitChild? row27686Orientation.signs box27686_27_gram318_run0 0 0 3 7 (-50130100256815) false = box27686_27_gram318_left := by decide +kernel

private def box27686_27_gram318_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram318_run0 0 0 3 7 (-50130100256815) true).map Grid.toRows)
private def box27686_27_gram318_right : Option (Grid 12) := box27686_27_gram318_rightRows.map Grid.ofRows
private theorem box27686_27_gram318_right_eq : splitChild? row27686Orientation.signs box27686_27_gram318_run0 0 0 3 7 (-50130100256815) true = box27686_27_gram318_right := by decide +kernel

private def box27686_27_gram319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram318_left.bind (run row27686Orientation.signs 1 0x75a3))).map Grid.toRows)
private def box27686_27_gram319_run0 : Option (Grid 12) := box27686_27_gram319_run0Rows.map Grid.ofRows
private theorem box27686_27_gram319_run0_eq : (box27686_27_gram318_left.bind (run row27686Orientation.signs 1 0x75a3)) = box27686_27_gram319_run0 := by decide +kernel

private theorem box27686_27_gram319_run : box27686_27_gram318_left.bind (run row27686Orientation.signs 1 0x75a3) = box27686_27_gram319_run0 :=
  box27686_27_gram319_run0_eq

private def box27686_27_gram319_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram319_run0 0 0 1 7 (-96003797649718) false).map Grid.toRows)
private def box27686_27_gram319_left : Option (Grid 12) := box27686_27_gram319_leftRows.map Grid.ofRows
private theorem box27686_27_gram319_left_eq : splitChild? row27686Orientation.signs box27686_27_gram319_run0 0 0 1 7 (-96003797649718) false = box27686_27_gram319_left := by decide +kernel

private def box27686_27_gram319_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram319_run0 0 0 1 7 (-96003797649718) true).map Grid.toRows)
private def box27686_27_gram319_right : Option (Grid 12) := box27686_27_gram319_rightRows.map Grid.ofRows
private theorem box27686_27_gram319_right_eq : splitChild? row27686Orientation.signs box27686_27_gram319_run0 0 0 1 7 (-96003797649718) true = box27686_27_gram319_right := by decide +kernel

private def box27686_27_gram320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram319_left.bind (run row27686Orientation.signs 4 0x7341437575a15471))).map Grid.toRows)
private def box27686_27_gram320_run0 : Option (Grid 12) := box27686_27_gram320_run0Rows.map Grid.ofRows
private theorem box27686_27_gram320_run0_eq : (box27686_27_gram319_left.bind (run row27686Orientation.signs 4 0x7341437575a15471)) = box27686_27_gram320_run0 := by decide +kernel

private theorem box27686_27_gram320_run : box27686_27_gram319_left.bind (run row27686Orientation.signs 4 0x7341437575a15471) = box27686_27_gram320_run0 :=
  box27686_27_gram320_run0_eq

def box27686_27_gram320 : Tree 12 := .close 4 0x7341437575a15471
private theorem box27686_27_gram320_checked : box27686_27_gram320.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram319_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram320_run (by decide +kernel)

private def box27686_27_gram321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram319_right.bind (run row27686Orientation.signs 6 0x71434371734143a7a471a371))).map Grid.toRows)
private def box27686_27_gram321_run0 : Option (Grid 12) := box27686_27_gram321_run0Rows.map Grid.ofRows
private theorem box27686_27_gram321_run0_eq : (box27686_27_gram319_right.bind (run row27686Orientation.signs 6 0x71434371734143a7a471a371)) = box27686_27_gram321_run0 := by decide +kernel

private theorem box27686_27_gram321_run : box27686_27_gram319_right.bind (run row27686Orientation.signs 6 0x71434371734143a7a471a371) = box27686_27_gram321_run0 :=
  box27686_27_gram321_run0_eq

def box27686_27_gram321 : Tree 12 := .close 6 0x71434371734143a7a471a371
private theorem box27686_27_gram321_checked : box27686_27_gram321.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram319_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram321_run (by decide +kernel)

def box27686_27_gram319 : Tree 12 := .split 1 0x75a3 1 7 (-96003797649718) box27686_27_gram320 box27686_27_gram321
private theorem box27686_27_gram319_checked : box27686_27_gram319.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram318_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram319_run box27686_27_gram319_left_eq box27686_27_gram319_right_eq box27686_27_gram320_checked box27686_27_gram321_checked

private theorem box27686_27_gram322_run : box27686_27_gram318_right.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram318_right :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram318_right

private def box27686_27_gram322_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram318_right 0 0 1 7 (-96003797649718) false).map Grid.toRows)
private def box27686_27_gram322_left : Option (Grid 12) := box27686_27_gram322_leftRows.map Grid.ofRows
private theorem box27686_27_gram322_left_eq : splitChild? row27686Orientation.signs box27686_27_gram318_right 0 0 1 7 (-96003797649718) false = box27686_27_gram322_left := by decide +kernel

private def box27686_27_gram322_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram318_right 0 0 1 7 (-96003797649718) true).map Grid.toRows)
private def box27686_27_gram322_right : Option (Grid 12) := box27686_27_gram322_rightRows.map Grid.ofRows
private theorem box27686_27_gram322_right_eq : splitChild? row27686Orientation.signs box27686_27_gram318_right 0 0 1 7 (-96003797649718) true = box27686_27_gram322_right := by decide +kernel

private theorem box27686_27_gram323_run : box27686_27_gram322_left.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram322_left :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram322_left

private def box27686_27_gram323_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram322_left 0 0 1 10 (96003797649717) false).map Grid.toRows)
private def box27686_27_gram323_left : Option (Grid 12) := box27686_27_gram323_leftRows.map Grid.ofRows
private theorem box27686_27_gram323_left_eq : splitChild? row27686Orientation.signs box27686_27_gram322_left 0 0 1 10 (96003797649717) false = box27686_27_gram323_left := by decide +kernel

private def box27686_27_gram323_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram322_left 0 0 1 10 (96003797649717) true).map Grid.toRows)
private def box27686_27_gram323_right : Option (Grid 12) := box27686_27_gram323_rightRows.map Grid.ofRows
private theorem box27686_27_gram323_right_eq : splitChild? row27686Orientation.signs box27686_27_gram322_left 0 0 1 10 (96003797649717) true = box27686_27_gram323_right := by decide +kernel

private def box27686_27_gram324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram323_left.bind (run row27686Orientation.signs 27 0x87a18741718481748493987398408493978387a184a1809198718471974184738173914387a143717341437587a375a154a1a471a371))).map Grid.toRows)
private def box27686_27_gram324_run0 : Option (Grid 12) := box27686_27_gram324_run0Rows.map Grid.ofRows
private theorem box27686_27_gram324_run0_eq : (box27686_27_gram323_left.bind (run row27686Orientation.signs 27 0x87a18741718481748493987398408493978387a184a1809198718471974184738173914387a143717341437587a375a154a1a471a371)) = box27686_27_gram324_run0 := by decide +kernel

private theorem box27686_27_gram324_run : box27686_27_gram323_left.bind (run row27686Orientation.signs 27 0x87a18741718481748493987398408493978387a184a1809198718471974184738173914387a143717341437587a375a154a1a471a371) = box27686_27_gram324_run0 :=
  box27686_27_gram324_run0_eq

def box27686_27_gram324 : Tree 12 := .close 27 0x87a18741718481748493987398408493978387a184a1809198718471974184738173914387a143717341437587a375a154a1a471a371
private theorem box27686_27_gram324_checked : box27686_27_gram324.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram323_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram324_run (by decide +kernel)

private def box27686_27_gram325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram323_right.bind (run row27686Orientation.signs 9 0x97414031914343717341437575a154a1a471))).map Grid.toRows)
private def box27686_27_gram325_run0 : Option (Grid 12) := box27686_27_gram325_run0Rows.map Grid.ofRows
private theorem box27686_27_gram325_run0_eq : (box27686_27_gram323_right.bind (run row27686Orientation.signs 9 0x97414031914343717341437575a154a1a471)) = box27686_27_gram325_run0 := by decide +kernel

private theorem box27686_27_gram325_run : box27686_27_gram323_right.bind (run row27686Orientation.signs 9 0x97414031914343717341437575a154a1a471) = box27686_27_gram325_run0 :=
  box27686_27_gram325_run0_eq

private def box27686_27_gram325_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram325_run0 0 0 1 7 (-107299416468304) false).map Grid.toRows)
private def box27686_27_gram325_left : Option (Grid 12) := box27686_27_gram325_leftRows.map Grid.ofRows
private theorem box27686_27_gram325_left_eq : splitChild? row27686Orientation.signs box27686_27_gram325_run0 0 0 1 7 (-107299416468304) false = box27686_27_gram325_left := by decide +kernel

private def box27686_27_gram325_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram325_run0 0 0 1 7 (-107299416468304) true).map Grid.toRows)
private def box27686_27_gram325_right : Option (Grid 12) := box27686_27_gram325_rightRows.map Grid.ofRows
private theorem box27686_27_gram325_right_eq : splitChild? row27686Orientation.signs box27686_27_gram325_run0 0 0 1 7 (-107299416468304) true = box27686_27_gram325_right := by decide +kernel

private def box27686_27_gram326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram325_left.bind (run row27686Orientation.signs 8 0x73a887939871974087a3a37173417031))).map Grid.toRows)
private def box27686_27_gram326_run0 : Option (Grid 12) := box27686_27_gram326_run0Rows.map Grid.ofRows
private theorem box27686_27_gram326_run0_eq : (box27686_27_gram325_left.bind (run row27686Orientation.signs 8 0x73a887939871974087a3a37173417031)) = box27686_27_gram326_run0 := by decide +kernel

private theorem box27686_27_gram326_run : box27686_27_gram325_left.bind (run row27686Orientation.signs 8 0x73a887939871974087a3a37173417031) = box27686_27_gram326_run0 :=
  box27686_27_gram326_run0_eq

def box27686_27_gram326 : Tree 12 := .close 8 0x73a887939871974087a3a37173417031
private theorem box27686_27_gram326_checked : box27686_27_gram326.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram325_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram326_run (by decide +kernel)

private def box27686_27_gram327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram325_right.bind (run row27686Orientation.signs 32 0x52b6b265b573b2735273b753b78187413270b7a873a8b398b1989873b573817387a1ba81b7818741b7a8817387a18471817387a1ba81817387a1b398b19887938493b1939873917381739740b398879398739871537170314031974087a3904375a1a371437173417031))).map Grid.toRows)
private def box27686_27_gram327_run0 : Option (Grid 12) := box27686_27_gram327_run0Rows.map Grid.ofRows
private theorem box27686_27_gram327_run0_eq : (box27686_27_gram325_right.bind (run row27686Orientation.signs 32 0x52b6b265b573b2735273b753b78187413270b7a873a8b398b1989873b573817387a1ba81b7818741b7a8817387a18471817387a1ba81817387a1b398b19887938493b1939873917381739740b398879398739871537170314031974087a3904375a1a371437173417031)) = box27686_27_gram327_run0 := by decide +kernel

private def box27686_27_gram327_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram327_run0.bind (run row27686Orientation.signs 21 0x52b6b265b573b2735273b753b78187413270b7a873a8b398b1989873b573817387a1ba81b7818741b7a8))).map Grid.toRows)
private def box27686_27_gram327_run32 : Option (Grid 12) := box27686_27_gram327_run32Rows.map Grid.ofRows
private theorem box27686_27_gram327_run32_eq : (box27686_27_gram327_run0.bind (run row27686Orientation.signs 21 0x52b6b265b573b2735273b753b78187413270b7a873a8b398b1989873b573817387a1ba81b7818741b7a8)) = box27686_27_gram327_run32 := by decide +kernel

private theorem box27686_27_gram327_run : box27686_27_gram325_right.bind (run row27686Orientation.signs 53 0x52b6b265b573b2735273b753b78187413270b7a873a8b398b1989873b573817387a1ba81b7818741b7a8817387a18471817387a1ba81817387a1b398b19887938493b1939873917381739740b398879398739871537170314031974087a3904375a1a371437173417031) = box27686_27_gram327_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x52b6b265b573b2735273b753b78187413270b7a873a8b398b1989873b573817387a1ba81b7818741b7a8817387a18471817387a1ba81817387a1b398b19887938493b1939873917381739740b398879398739871537170314031974087a3904375a1a371437173417031 box27686_27_gram327_run0_eq (box27686_27_gram327_run32_eq)

def box27686_27_gram327 : Tree 12 := .close 53 0x52b6b265b573b2735273b753b78187413270b7a873a8b398b1989873b573817387a1ba81b7818741b7a8817387a18471817387a1ba81817387a1b398b19887938493b1939873917381739740b398879398739871537170314031974087a3904375a1a371437173417031
private theorem box27686_27_gram327_checked : box27686_27_gram327.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram325_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram327_run (by decide +kernel)

def box27686_27_gram325 : Tree 12 := .split 9 0x97414031914343717341437575a154a1a471 1 7 (-107299416468304) box27686_27_gram326 box27686_27_gram327
private theorem box27686_27_gram325_checked : box27686_27_gram325.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram323_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram325_run box27686_27_gram325_left_eq box27686_27_gram325_right_eq box27686_27_gram326_checked box27686_27_gram327_checked

def box27686_27_gram323 : Tree 12 := .split 0 0x0 1 10 (96003797649717) box27686_27_gram324 box27686_27_gram325
private theorem box27686_27_gram323_checked : box27686_27_gram323.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram322_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram323_run box27686_27_gram323_left_eq box27686_27_gram323_right_eq box27686_27_gram324_checked box27686_27_gram325_checked

private def box27686_27_gram328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram322_right.bind (run row27686Orientation.signs 5 0x9230327087a3a3717031))).map Grid.toRows)
private def box27686_27_gram328_run0 : Option (Grid 12) := box27686_27_gram328_run0Rows.map Grid.ofRows
private theorem box27686_27_gram328_run0_eq : (box27686_27_gram322_right.bind (run row27686Orientation.signs 5 0x9230327087a3a3717031)) = box27686_27_gram328_run0 := by decide +kernel

private theorem box27686_27_gram328_run : box27686_27_gram322_right.bind (run row27686Orientation.signs 5 0x9230327087a3a3717031) = box27686_27_gram328_run0 :=
  box27686_27_gram328_run0_eq

private def box27686_27_gram328_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram328_run0 0 0 1 10 (96003797649717) false).map Grid.toRows)
private def box27686_27_gram328_left : Option (Grid 12) := box27686_27_gram328_leftRows.map Grid.ofRows
private theorem box27686_27_gram328_left_eq : splitChild? row27686Orientation.signs box27686_27_gram328_run0 0 0 1 10 (96003797649717) false = box27686_27_gram328_left := by decide +kernel

private def box27686_27_gram328_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram328_run0 0 0 1 10 (96003797649717) true).map Grid.toRows)
private def box27686_27_gram328_right : Option (Grid 12) := box27686_27_gram328_rightRows.map Grid.ofRows
private theorem box27686_27_gram328_right_eq : splitChild? row27686Orientation.signs box27686_27_gram328_run0 0 0 1 10 (96003797649717) true = box27686_27_gram328_right := by decide +kernel

private def box27686_27_gram329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram328_left.bind (run row27686Orientation.signs 13 0x9831403184738173914387a143714375817387a175a154a1a471))).map Grid.toRows)
private def box27686_27_gram329_run0 : Option (Grid 12) := box27686_27_gram329_run0Rows.map Grid.ofRows
private theorem box27686_27_gram329_run0_eq : (box27686_27_gram328_left.bind (run row27686Orientation.signs 13 0x9831403184738173914387a143714375817387a175a154a1a471)) = box27686_27_gram329_run0 := by decide +kernel

private theorem box27686_27_gram329_run : box27686_27_gram328_left.bind (run row27686Orientation.signs 13 0x9831403184738173914387a143714375817387a175a154a1a471) = box27686_27_gram329_run0 :=
  box27686_27_gram329_run0_eq

private def box27686_27_gram329_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram329_run0 0 0 3 7 (-38353278161707) false).map Grid.toRows)
private def box27686_27_gram329_left : Option (Grid 12) := box27686_27_gram329_leftRows.map Grid.ofRows
private theorem box27686_27_gram329_left_eq : splitChild? row27686Orientation.signs box27686_27_gram329_run0 0 0 3 7 (-38353278161707) false = box27686_27_gram329_left := by decide +kernel

private def box27686_27_gram329_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram329_run0 0 0 3 7 (-38353278161707) true).map Grid.toRows)
private def box27686_27_gram329_right : Option (Grid 12) := box27686_27_gram329_rightRows.map Grid.ofRows
private theorem box27686_27_gram329_right_eq : splitChild? row27686Orientation.signs box27686_27_gram329_run0 0 0 3 7 (-38353278161707) true = box27686_27_gram329_right := by decide +kernel

private def box27686_27_gram330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram329_left.bind (run row27686Orientation.signs 1 0x3174))).map Grid.toRows)
private def box27686_27_gram330_run0 : Option (Grid 12) := box27686_27_gram330_run0Rows.map Grid.ofRows
private theorem box27686_27_gram330_run0_eq : (box27686_27_gram329_left.bind (run row27686Orientation.signs 1 0x3174)) = box27686_27_gram330_run0 := by decide +kernel

private theorem box27686_27_gram330_run : box27686_27_gram329_left.bind (run row27686Orientation.signs 1 0x3174) = box27686_27_gram330_run0 :=
  box27686_27_gram330_run0_eq

def box27686_27_gram330 : Tree 12 := .close 1 0x3174
private theorem box27686_27_gram330_checked : box27686_27_gram330.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram329_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram330_run (by decide +kernel)

private def box27686_27_gram331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram329_right.bind (run row27686Orientation.signs 32 0x7094917497839083987381738073703287a180919741874132709140709491749783908398738173703287a1817387a187413270b193817387a1b39870949783b083908398738173807387a180918741973191749783817387a18471974187418493817387a198408493817380738471))).map Grid.toRows)
private def box27686_27_gram331_run0 : Option (Grid 12) := box27686_27_gram331_run0Rows.map Grid.ofRows
private theorem box27686_27_gram331_run0_eq : (box27686_27_gram329_right.bind (run row27686Orientation.signs 32 0x7094917497839083987381738073703287a180919741874132709140709491749783908398738173703287a1817387a187413270b193817387a1b39870949783b083908398738173807387a180918741973191749783817387a18471974187418493817387a198408493817380738471)) = box27686_27_gram331_run0 := by decide +kernel

private def box27686_27_gram331_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram331_run0.bind (run row27686Orientation.signs 24 0x7094917497839083987381738073703287a180919741874132709140709491749783908398738173703287a1817387a1))).map Grid.toRows)
private def box27686_27_gram331_run32 : Option (Grid 12) := box27686_27_gram331_run32Rows.map Grid.ofRows
private theorem box27686_27_gram331_run32_eq : (box27686_27_gram331_run0.bind (run row27686Orientation.signs 24 0x7094917497839083987381738073703287a180919741874132709140709491749783908398738173703287a1817387a1)) = box27686_27_gram331_run32 := by decide +kernel

private theorem box27686_27_gram331_run : box27686_27_gram329_right.bind (run row27686Orientation.signs 56 0x7094917497839083987381738073703287a180919741874132709140709491749783908398738173703287a1817387a187413270b193817387a1b39870949783b083908398738173807387a180918741973191749783817387a18471974187418493817387a198408493817380738471) = box27686_27_gram331_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x7094917497839083987381738073703287a180919741874132709140709491749783908398738173703287a1817387a187413270b193817387a1b39870949783b083908398738173807387a180918741973191749783817387a18471974187418493817387a198408493817380738471 box27686_27_gram331_run0_eq (box27686_27_gram331_run32_eq)

private def box27686_27_gram331_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram331_run32 0 0 1 7 (-84708178831133) false).map Grid.toRows)
private def box27686_27_gram331_left : Option (Grid 12) := box27686_27_gram331_leftRows.map Grid.ofRows
private theorem box27686_27_gram331_left_eq : splitChild? row27686Orientation.signs box27686_27_gram331_run32 0 0 1 7 (-84708178831133) false = box27686_27_gram331_left := by decide +kernel

private def box27686_27_gram331_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram331_run32 0 0 1 7 (-84708178831133) true).map Grid.toRows)
private def box27686_27_gram331_right : Option (Grid 12) := box27686_27_gram331_rightRows.map Grid.ofRows
private theorem box27686_27_gram331_right_eq : splitChild? row27686Orientation.signs box27686_27_gram331_run32 0 0 1 7 (-84708178831133) true = box27686_27_gram331_right := by decide +kernel

private def box27686_27_gram332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram331_left.bind (run row27686Orientation.signs 4 0x8174849387a14371))).map Grid.toRows)
private def box27686_27_gram332_run0 : Option (Grid 12) := box27686_27_gram332_run0Rows.map Grid.ofRows
private theorem box27686_27_gram332_run0_eq : (box27686_27_gram331_left.bind (run row27686Orientation.signs 4 0x8174849387a14371)) = box27686_27_gram332_run0 := by decide +kernel

private theorem box27686_27_gram332_run : box27686_27_gram331_left.bind (run row27686Orientation.signs 4 0x8174849387a14371) = box27686_27_gram332_run0 :=
  box27686_27_gram332_run0_eq

def box27686_27_gram332 : Tree 12 := .close 4 0x8174849387a14371
private theorem box27686_27_gram332_checked : box27686_27_gram332.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram331_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram332_run (by decide +kernel)

private def box27686_27_gram333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram331_right.bind (run row27686Orientation.signs 32 0xb095b065b084957475a3978390839873b57395738073b5626052b7327532703287a18091974150415021b490914021303210b398b387a38752b6b265b794b284b084917497839873b573827352738173217387a1b781b4814281847154715371974187414031914021303210b398b198b3874287b794b18491748493978390839873827381732173807387a175a1809184714371974187417031327091402130))).map Grid.toRows)
private def box27686_27_gram333_run0 : Option (Grid 12) := box27686_27_gram333_run0Rows.map Grid.ofRows
private theorem box27686_27_gram333_run0_eq : (box27686_27_gram331_right.bind (run row27686Orientation.signs 32 0xb095b065b084957475a3978390839873b57395738073b5626052b7327532703287a18091974150415021b490914021303210b398b387a38752b6b265b794b284b084917497839873b573827352738173217387a1b781b4814281847154715371974187414031914021303210b398b198b3874287b794b18491748493978390839873827381732173807387a175a1809184714371974187417031327091402130)) = box27686_27_gram333_run0 := by decide +kernel

private def box27686_27_gram333_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram333_run0.bind (run row27686Orientation.signs 32 0xb095b065b084957475a3978390839873b57395738073b5626052b7327532703287a18091974150415021b490914021303210b398b387a38752b6b265b794b284b084917497839873b573827352738173217387a1b781b4814281847154715371))).map Grid.toRows)
private def box27686_27_gram333_run32 : Option (Grid 12) := box27686_27_gram333_run32Rows.map Grid.ofRows
private theorem box27686_27_gram333_run32_eq : (box27686_27_gram333_run0.bind (run row27686Orientation.signs 32 0xb095b065b084957475a3978390839873b57395738073b5626052b7327532703287a18091974150415021b490914021303210b398b387a38752b6b265b794b284b084917497839873b573827352738173217387a1b781b4814281847154715371)) = box27686_27_gram333_run32 := by decide +kernel

private def box27686_27_gram333_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram333_run32.bind (run row27686Orientation.signs 16 0xb095b065b084957475a3978390839873b57395738073b5626052b73275327032))).map Grid.toRows)
private def box27686_27_gram333_run64 : Option (Grid 12) := box27686_27_gram333_run64Rows.map Grid.ofRows
private theorem box27686_27_gram333_run64_eq : (box27686_27_gram333_run32.bind (run row27686Orientation.signs 16 0xb095b065b084957475a3978390839873b57395738073b5626052b73275327032)) = box27686_27_gram333_run64 := by decide +kernel

private theorem box27686_27_gram333_run : box27686_27_gram331_right.bind (run row27686Orientation.signs 80 0xb095b065b084957475a3978390839873b57395738073b5626052b7327532703287a18091974150415021b490914021303210b398b387a38752b6b265b794b284b084917497839873b573827352738173217387a1b781b4814281847154715371974187414031914021303210b398b198b3874287b794b18491748493978390839873827381732173807387a175a1809184714371974187417031327091402130) = box27686_27_gram333_run64 :=
  run_from_eq row27686Orientation.signs 32 48 0xb095b065b084957475a3978390839873b57395738073b5626052b7327532703287a18091974150415021b490914021303210b398b387a38752b6b265b794b284b084917497839873b573827352738173217387a1b781b4814281847154715371974187414031914021303210b398b198b3874287b794b18491748493978390839873827381732173807387a175a1809184714371974187417031327091402130 box27686_27_gram333_run0_eq (run_from_eq row27686Orientation.signs 32 16 0xb095b065b084957475a3978390839873b57395738073b5626052b7327532703287a18091974150415021b490914021303210b398b387a38752b6b265b794b284b084917497839873b573827352738173217387a1b781b4814281847154715371 box27686_27_gram333_run32_eq (box27686_27_gram333_run64_eq))

def box27686_27_gram333 : Tree 12 := .close 80 0xb095b065b084957475a3978390839873b57395738073b5626052b7327532703287a18091974150415021b490914021303210b398b387a38752b6b265b794b284b084917497839873b573827352738173217387a1b781b4814281847154715371974187414031914021303210b398b198b3874287b794b18491748493978390839873827381732173807387a175a1809184714371974187417031327091402130
private theorem box27686_27_gram333_checked : box27686_27_gram333.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram331_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram333_run (by decide +kernel)

def box27686_27_gram331 : Tree 12 := .split 56 0x7094917497839083987381738073703287a180919741874132709140709491749783908398738173703287a1817387a187413270b193817387a1b39870949783b083908398738173807387a180918741973191749783817387a18471974187418493817387a198408493817380738471 1 7 (-84708178831133) box27686_27_gram332 box27686_27_gram333
private theorem box27686_27_gram331_checked : box27686_27_gram331.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram329_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram331_run box27686_27_gram331_left_eq box27686_27_gram331_right_eq box27686_27_gram332_checked box27686_27_gram333_checked

def box27686_27_gram329 : Tree 12 := .split 13 0x9831403184738173914387a143714375817387a175a154a1a471 3 7 (-38353278161707) box27686_27_gram330 box27686_27_gram331
private theorem box27686_27_gram329_checked : box27686_27_gram329.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram328_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram329_run box27686_27_gram329_left_eq box27686_27_gram329_right_eq box27686_27_gram330_checked box27686_27_gram331_checked

private def box27686_27_gram334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram328_right.bind (run row27686Orientation.signs 9 0x91404031914343714375957475a154a1a471))).map Grid.toRows)
private def box27686_27_gram334_run0 : Option (Grid 12) := box27686_27_gram334_run0Rows.map Grid.ofRows
private theorem box27686_27_gram334_run0_eq : (box27686_27_gram328_right.bind (run row27686Orientation.signs 9 0x91404031914343714375957475a154a1a471)) = box27686_27_gram334_run0 := by decide +kernel

private theorem box27686_27_gram334_run : box27686_27_gram328_right.bind (run row27686Orientation.signs 9 0x91404031914343714375957475a154a1a471) = box27686_27_gram334_run0 :=
  box27686_27_gram334_run0_eq

private def box27686_27_gram334_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram334_run0 0 0 3 7 (-38353278161707) false).map Grid.toRows)
private def box27686_27_gram334_left : Option (Grid 12) := box27686_27_gram334_leftRows.map Grid.ofRows
private theorem box27686_27_gram334_left_eq : splitChild? row27686Orientation.signs box27686_27_gram334_run0 0 0 3 7 (-38353278161707) false = box27686_27_gram334_left := by decide +kernel

private def box27686_27_gram334_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram334_run0 0 0 3 7 (-38353278161707) true).map Grid.toRows)
private def box27686_27_gram334_right : Option (Grid 12) := box27686_27_gram334_rightRows.map Grid.ofRows
private theorem box27686_27_gram334_right_eq : splitChild? row27686Orientation.signs box27686_27_gram334_run0 0 0 3 7 (-38353278161707) true = box27686_27_gram334_right := by decide +kernel

private def box27686_27_gram335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram334_left.bind (run row27686Orientation.signs 1 0x3174))).map Grid.toRows)
private def box27686_27_gram335_run0 : Option (Grid 12) := box27686_27_gram335_run0Rows.map Grid.ofRows
private theorem box27686_27_gram335_run0_eq : (box27686_27_gram334_left.bind (run row27686Orientation.signs 1 0x3174)) = box27686_27_gram335_run0 := by decide +kernel

private theorem box27686_27_gram335_run : box27686_27_gram334_left.bind (run row27686Orientation.signs 1 0x3174) = box27686_27_gram335_run0 :=
  box27686_27_gram335_run0_eq

def box27686_27_gram335 : Tree 12 := .close 1 0x3174
private theorem box27686_27_gram335_checked : box27686_27_gram335.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram334_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram335_run (by decide +kernel)

private def box27686_27_gram336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram334_right.bind (run row27686Orientation.signs 2 0x21732130))).map Grid.toRows)
private def box27686_27_gram336_run0 : Option (Grid 12) := box27686_27_gram336_run0Rows.map Grid.ofRows
private theorem box27686_27_gram336_run0_eq : (box27686_27_gram334_right.bind (run row27686Orientation.signs 2 0x21732130)) = box27686_27_gram336_run0 := by decide +kernel

private theorem box27686_27_gram336_run : box27686_27_gram334_right.bind (run row27686Orientation.signs 2 0x21732130) = box27686_27_gram336_run0 :=
  box27686_27_gram336_run0_eq

private def box27686_27_gram336_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram336_run0 0 0 1 7 (-84708178831133) false).map Grid.toRows)
private def box27686_27_gram336_left : Option (Grid 12) := box27686_27_gram336_leftRows.map Grid.ofRows
private theorem box27686_27_gram336_left_eq : splitChild? row27686Orientation.signs box27686_27_gram336_run0 0 0 1 7 (-84708178831133) false = box27686_27_gram336_left := by decide +kernel

private def box27686_27_gram336_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram336_run0 0 0 1 7 (-84708178831133) true).map Grid.toRows)
private def box27686_27_gram336_right : Option (Grid 12) := box27686_27_gram336_rightRows.map Grid.ofRows
private theorem box27686_27_gram336_right_eq : splitChild? row27686Orientation.signs box27686_27_gram336_run0 0 0 1 7 (-84708178831133) true = box27686_27_gram336_right := by decide +kernel

private def box27686_27_gram337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram336_left.bind (run row27686Orientation.signs 32 0x217321303210217321303210217321303210879321739740213032108493a9839873217398719731403197402130321087a32173a07391439043a371537143719741703121303210))).map Grid.toRows)
private def box27686_27_gram337_run0 : Option (Grid 12) := box27686_27_gram337_run0Rows.map Grid.ofRows
private theorem box27686_27_gram337_run0_eq : (box27686_27_gram336_left.bind (run row27686Orientation.signs 32 0x217321303210217321303210217321303210879321739740213032108493a9839873217398719731403197402130321087a32173a07391439043a371537143719741703121303210)) = box27686_27_gram337_run0 := by decide +kernel

private def box27686_27_gram337_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram337_run0.bind (run row27686Orientation.signs 4 0x2173213032102173))).map Grid.toRows)
private def box27686_27_gram337_run32 : Option (Grid 12) := box27686_27_gram337_run32Rows.map Grid.ofRows
private theorem box27686_27_gram337_run32_eq : (box27686_27_gram337_run0.bind (run row27686Orientation.signs 4 0x2173213032102173)) = box27686_27_gram337_run32 := by decide +kernel

private theorem box27686_27_gram337_run : box27686_27_gram336_left.bind (run row27686Orientation.signs 36 0x217321303210217321303210217321303210879321739740213032108493a9839873217398719731403197402130321087a32173a07391439043a371537143719741703121303210) = box27686_27_gram337_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x217321303210217321303210217321303210879321739740213032108493a9839873217398719731403197402130321087a32173a07391439043a371537143719741703121303210 box27686_27_gram337_run0_eq (box27686_27_gram337_run32_eq)

private def box27686_27_gram337_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram337_run32 0 0 1 10 (107299416468302) false).map Grid.toRows)
private def box27686_27_gram337_left : Option (Grid 12) := box27686_27_gram337_leftRows.map Grid.ofRows
private theorem box27686_27_gram337_left_eq : splitChild? row27686Orientation.signs box27686_27_gram337_run32 0 0 1 10 (107299416468302) false = box27686_27_gram337_left := by decide +kernel

private def box27686_27_gram337_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram337_run32 0 0 1 10 (107299416468302) true).map Grid.toRows)
private def box27686_27_gram337_right : Option (Grid 12) := box27686_27_gram337_rightRows.map Grid.ofRows
private theorem box27686_27_gram337_right_eq : splitChild? row27686Orientation.signs box27686_27_gram337_run32 0 0 1 10 (107299416468302) true = box27686_27_gram337_right := by decide +kernel

private def box27686_27_gram338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram337_left.bind (run row27686Orientation.signs 32 0x52b6b265b573b2735273b753b781b571b398b198b794b184b193b78397839873817387a184a153718741b39898a3a9839873817387a175a184a1a971a471a371))).map Grid.toRows)
private def box27686_27_gram338_run0 : Option (Grid 12) := box27686_27_gram338_run0Rows.map Grid.ofRows
private theorem box27686_27_gram338_run0_eq : (box27686_27_gram337_left.bind (run row27686Orientation.signs 32 0x52b6b265b573b2735273b753b781b571b398b198b794b184b193b78397839873817387a184a153718741b39898a3a9839873817387a175a184a1a971a471a371)) = box27686_27_gram338_run0 := by decide +kernel

private theorem box27686_27_gram338_run : box27686_27_gram337_left.bind (run row27686Orientation.signs 32 0x52b6b265b573b2735273b753b781b571b398b198b794b184b193b78397839873817387a184a153718741b39898a3a9839873817387a175a184a1a971a471a371) = box27686_27_gram338_run0 :=
  box27686_27_gram338_run0_eq

def box27686_27_gram338 : Tree 12 := .close 32 0x52b6b265b573b2735273b753b781b571b398b198b794b184b193b78397839873817387a184a153718741b39898a3a9839873817387a175a184a1a971a471a371
private theorem box27686_27_gram338_checked : box27686_27_gram338.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram337_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram338_run (by decide +kernel)

private def box27686_27_gram339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram337_right.bind (run row27686Orientation.signs 32 0x81b6b1766175b16586b4b184b493b78386738173617375637653645376328471874186b963b9b36596a3a65363b996a38173a653b35263b9b265b573b352635296a1b7818741b19861a5a675b265b57352738173a65363527632b781847187413210b398b198b19398735273817321736352847187416450a940213063203210b39864a5b79487a38493a983987381732173605254715371a341a0415041973191402130321087a352732173507375a154a1a471a37121303210))).map Grid.toRows)
private def box27686_27_gram339_run0 : Option (Grid 12) := box27686_27_gram339_run0Rows.map Grid.ofRows
private theorem box27686_27_gram339_run0_eq : (box27686_27_gram337_right.bind (run row27686Orientation.signs 32 0x81b6b1766175b16586b4b184b493b78386738173617375637653645376328471874186b963b9b36596a3a65363b996a38173a653b35263b9b265b573b352635296a1b7818741b19861a5a675b265b57352738173a65363527632b781847187413210b398b198b19398735273817321736352847187416450a940213063203210b39864a5b79487a38493a983987381732173605254715371a341a0415041973191402130321087a352732173507375a154a1a471a37121303210)) = box27686_27_gram339_run0 := by decide +kernel

private def box27686_27_gram339_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram339_run0.bind (run row27686Orientation.signs 32 0x81b6b1766175b16586b4b184b493b78386738173617375637653645376328471874186b963b9b36596a3a65363b996a38173a653b35263b9b265b573b352635296a1b7818741b19861a5a675b265b57352738173a65363527632b781847187413210b398b198b19398735273817321736352847187416450a940))).map Grid.toRows)
private def box27686_27_gram339_run32 : Option (Grid 12) := box27686_27_gram339_run32Rows.map Grid.ofRows
private theorem box27686_27_gram339_run32_eq : (box27686_27_gram339_run0.bind (run row27686Orientation.signs 32 0x81b6b1766175b16586b4b184b493b78386738173617375637653645376328471874186b963b9b36596a3a65363b996a38173a653b35263b9b265b573b352635296a1b7818741b19861a5a675b265b57352738173a65363527632b781847187413210b398b198b19398735273817321736352847187416450a940)) = box27686_27_gram339_run32 := by decide +kernel

private def box27686_27_gram339_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram339_run32.bind (run row27686Orientation.signs 29 0x81b6b1766175b16586b4b184b493b78386738173617375637653645376328471874186b963b9b36596a3a65363b996a38173a653b35263b9b265))).map Grid.toRows)
private def box27686_27_gram339_run64 : Option (Grid 12) := box27686_27_gram339_run64Rows.map Grid.ofRows
private theorem box27686_27_gram339_run64_eq : (box27686_27_gram339_run32.bind (run row27686Orientation.signs 29 0x81b6b1766175b16586b4b184b493b78386738173617375637653645376328471874186b963b9b36596a3a65363b996a38173a653b35263b9b265)) = box27686_27_gram339_run64 := by decide +kernel

private theorem box27686_27_gram339_run : box27686_27_gram337_right.bind (run row27686Orientation.signs 93 0x81b6b1766175b16586b4b184b493b78386738173617375637653645376328471874186b963b9b36596a3a65363b996a38173a653b35263b9b265b573b352635296a1b7818741b19861a5a675b265b57352738173a65363527632b781847187413210b398b198b19398735273817321736352847187416450a940213063203210b39864a5b79487a38493a983987381732173605254715371a341a0415041973191402130321087a352732173507375a154a1a471a37121303210) = box27686_27_gram339_run64 :=
  run_from_eq row27686Orientation.signs 32 61 0x81b6b1766175b16586b4b184b493b78386738173617375637653645376328471874186b963b9b36596a3a65363b996a38173a653b35263b9b265b573b352635296a1b7818741b19861a5a675b265b57352738173a65363527632b781847187413210b398b198b19398735273817321736352847187416450a940213063203210b39864a5b79487a38493a983987381732173605254715371a341a0415041973191402130321087a352732173507375a154a1a471a37121303210 box27686_27_gram339_run0_eq (run_from_eq row27686Orientation.signs 32 29 0x81b6b1766175b16586b4b184b493b78386738173617375637653645376328471874186b963b9b36596a3a65363b996a38173a653b35263b9b265b573b352635296a1b7818741b19861a5a675b265b57352738173a65363527632b781847187413210b398b198b19398735273817321736352847187416450a940 box27686_27_gram339_run32_eq (box27686_27_gram339_run64_eq))

def box27686_27_gram339 : Tree 12 := .close 93 0x81b6b1766175b16586b4b184b493b78386738173617375637653645376328471874186b963b9b36596a3a65363b996a38173a653b35263b9b265b573b352635296a1b7818741b19861a5a675b265b57352738173a65363527632b781847187413210b398b198b19398735273817321736352847187416450a940213063203210b39864a5b79487a38493a983987381732173605254715371a341a0415041973191402130321087a352732173507375a154a1a471a37121303210
private theorem box27686_27_gram339_checked : box27686_27_gram339.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram337_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram339_run (by decide +kernel)

def box27686_27_gram337 : Tree 12 := .split 36 0x217321303210217321303210217321303210879321739740213032108493a9839873217398719731403197402130321087a32173a07391439043a371537143719741703121303210 1 10 (107299416468302) box27686_27_gram338 box27686_27_gram339
private theorem box27686_27_gram337_checked : box27686_27_gram337.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram336_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram337_run box27686_27_gram337_left_eq box27686_27_gram337_right_eq box27686_27_gram338_checked box27686_27_gram339_checked

private def box27686_27_gram340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram336_right.bind (run row27686Orientation.signs 32 0x2173213032102173213032102173213032102130321021732130632032108493217360528091974150419831914021303210527321739043537140312130321075a32173a073914375a1a4715471a371437121303210))).map Grid.toRows)
private def box27686_27_gram340_run0 : Option (Grid 12) := box27686_27_gram340_run0Rows.map Grid.ofRows
private theorem box27686_27_gram340_run0_eq : (box27686_27_gram336_right.bind (run row27686Orientation.signs 32 0x2173213032102173213032102173213032102130321021732130632032108493217360528091974150419831914021303210527321739043537140312130321075a32173a073914375a1a4715471a371437121303210)) = box27686_27_gram340_run0 := by decide +kernel

private def box27686_27_gram340_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram340_run0.bind (run row27686Orientation.signs 11 0x21732130321021732130321021732130321021303210))).map Grid.toRows)
private def box27686_27_gram340_run32 : Option (Grid 12) := box27686_27_gram340_run32Rows.map Grid.ofRows
private theorem box27686_27_gram340_run32_eq : (box27686_27_gram340_run0.bind (run row27686Orientation.signs 11 0x21732130321021732130321021732130321021303210)) = box27686_27_gram340_run32 := by decide +kernel

private theorem box27686_27_gram340_run : box27686_27_gram336_right.bind (run row27686Orientation.signs 43 0x2173213032102173213032102173213032102130321021732130632032108493217360528091974150419831914021303210527321739043537140312130321075a32173a073914375a1a4715471a371437121303210) = box27686_27_gram340_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x2173213032102173213032102173213032102130321021732130632032108493217360528091974150419831914021303210527321739043537140312130321075a32173a073914375a1a4715471a371437121303210 box27686_27_gram340_run0_eq (box27686_27_gram340_run32_eq)

private def box27686_27_gram340_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram340_run32 0 0 1 10 (107299416468302) false).map Grid.toRows)
private def box27686_27_gram340_left : Option (Grid 12) := box27686_27_gram340_leftRows.map Grid.ofRows
private theorem box27686_27_gram340_left_eq : splitChild? row27686Orientation.signs box27686_27_gram340_run32 0 0 1 10 (107299416468302) false = box27686_27_gram340_left := by decide +kernel

private def box27686_27_gram340_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram340_run32 0 0 1 10 (107299416468302) true).map Grid.toRows)
private def box27686_27_gram340_right : Option (Grid 12) := box27686_27_gram340_rightRows.map Grid.ofRows
private theorem box27686_27_gram340_right_eq : splitChild? row27686Orientation.signs box27686_27_gram340_run32 0 0 1 10 (107299416468302) true = box27686_27_gram340_right := by decide +kernel

private def box27686_27_gram341_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram340_left.bind (run row27686Orientation.signs 32 0xb98698a596a586a5a965a69385739562635287a1874186b996b892a398735273817387a196a184a18741a6218621a9402130321061a582a38493a9839873a27381732173a653954363528571847154715371a04198402130321087a380a382735273217387a175a1a471a371a04121303210))).map Grid.toRows)
private def box27686_27_gram341_run0 : Option (Grid 12) := box27686_27_gram341_run0Rows.map Grid.ofRows
private theorem box27686_27_gram341_run0_eq : (box27686_27_gram340_left.bind (run row27686Orientation.signs 32 0xb98698a596a586a5a965a69385739562635287a1874186b996b892a398735273817387a196a184a18741a6218621a9402130321061a582a38493a9839873a27381732173a653954363528571847154715371a04198402130321087a380a382735273217387a175a1a471a371a04121303210)) = box27686_27_gram341_run0 := by decide +kernel

private def box27686_27_gram341_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram341_run0.bind (run row27686Orientation.signs 25 0xb98698a596a586a5a965a69385739562635287a1874186b996b892a398735273817387a196a184a18741a6218621a9402130))).map Grid.toRows)
private def box27686_27_gram341_run32 : Option (Grid 12) := box27686_27_gram341_run32Rows.map Grid.ofRows
private theorem box27686_27_gram341_run32_eq : (box27686_27_gram341_run0.bind (run row27686Orientation.signs 25 0xb98698a596a586a5a965a69385739562635287a1874186b996b892a398735273817387a196a184a18741a6218621a9402130)) = box27686_27_gram341_run32 := by decide +kernel

private theorem box27686_27_gram341_run : box27686_27_gram340_left.bind (run row27686Orientation.signs 57 0xb98698a596a586a5a965a69385739562635287a1874186b996b892a398735273817387a196a184a18741a6218621a9402130321061a582a38493a9839873a27381732173a653954363528571847154715371a04198402130321087a380a382735273217387a175a1a471a371a04121303210) = box27686_27_gram341_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0xb98698a596a586a5a965a69385739562635287a1874186b996b892a398735273817387a196a184a18741a6218621a9402130321061a582a38493a9839873a27381732173a653954363528571847154715371a04198402130321087a380a382735273217387a175a1a471a371a04121303210 box27686_27_gram341_run0_eq (box27686_27_gram341_run32_eq)

def box27686_27_gram341 : Tree 12 := .close 57 0xb98698a596a586a5a965a69385739562635287a1874186b996b892a398735273817387a196a184a18741a6218621a9402130321061a582a38493a9839873a27381732173a653954363528571847154715371a04198402130321087a380a382735273217387a175a1a471a371a04121303210
private theorem box27686_27_gram341_checked : box27686_27_gram341.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram340_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram341_run (by decide +kernel)

private def box27686_27_gram342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram340_right.bind (run row27686Orientation.signs 11 0xa940961064a561526052a983527375a1a471a371a041))).map Grid.toRows)
private def box27686_27_gram342_run0 : Option (Grid 12) := box27686_27_gram342_run0Rows.map Grid.ofRows
private theorem box27686_27_gram342_run0_eq : (box27686_27_gram340_right.bind (run row27686Orientation.signs 11 0xa940961064a561526052a983527375a1a471a371a041)) = box27686_27_gram342_run0 := by decide +kernel

private theorem box27686_27_gram342_run : box27686_27_gram340_right.bind (run row27686Orientation.signs 11 0xa940961064a561526052a983527375a1a471a371a041) = box27686_27_gram342_run0 :=
  box27686_27_gram342_run0_eq

private def box27686_27_gram342_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram342_run0 0 0 3 7 (-32464867114153) false).map Grid.toRows)
private def box27686_27_gram342_left : Option (Grid 12) := box27686_27_gram342_leftRows.map Grid.ofRows
private theorem box27686_27_gram342_left_eq : splitChild? row27686Orientation.signs box27686_27_gram342_run0 0 0 3 7 (-32464867114153) false = box27686_27_gram342_left := by decide +kernel

private def box27686_27_gram342_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram342_run0 0 0 3 7 (-32464867114153) true).map Grid.toRows)
private def box27686_27_gram342_right : Option (Grid 12) := box27686_27_gram342_rightRows.map Grid.ofRows
private theorem box27686_27_gram342_right_eq : splitChild? row27686Orientation.signs box27686_27_gram342_run0 0 0 3 7 (-32464867114153) true = box27686_27_gram342_right := by decide +kernel

private def box27686_27_gram343_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram342_left.bind (run row27686Orientation.signs 32 0x7165617476936493968376838673769264926452635264509740321086b952969873967395735473927352732173769263527632703253714231632196509740213032107094957487a375a392a3a9739573a2735273217350739743904363527032a3715371437197317031))).map Grid.toRows)
private def box27686_27_gram343_run0 : Option (Grid 12) := box27686_27_gram343_run0Rows.map Grid.ofRows
private theorem box27686_27_gram343_run0_eq : (box27686_27_gram342_left.bind (run row27686Orientation.signs 32 0x7165617476936493968376838673769264926452635264509740321086b952969873967395735473927352732173769263527632703253714231632196509740213032107094957487a375a392a3a9739573a2735273217350739743904363527032a3715371437197317031)) = box27686_27_gram343_run0 := by decide +kernel

private def box27686_27_gram343_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram343_run0.bind (run row27686Orientation.signs 22 0x7165617476936493968376838673769264926452635264509740321086b95296987396739573547392735273))).map Grid.toRows)
private def box27686_27_gram343_run32 : Option (Grid 12) := box27686_27_gram343_run32Rows.map Grid.ofRows
private theorem box27686_27_gram343_run32_eq : (box27686_27_gram343_run0.bind (run row27686Orientation.signs 22 0x7165617476936493968376838673769264926452635264509740321086b95296987396739573547392735273)) = box27686_27_gram343_run32 := by decide +kernel

private theorem box27686_27_gram343_run : box27686_27_gram342_left.bind (run row27686Orientation.signs 54 0x7165617476936493968376838673769264926452635264509740321086b952969873967395735473927352732173769263527632703253714231632196509740213032107094957487a375a392a3a9739573a2735273217350739743904363527032a3715371437197317031) = box27686_27_gram343_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x7165617476936493968376838673769264926452635264509740321086b952969873967395735473927352732173769263527632703253714231632196509740213032107094957487a375a392a3a9739573a2735273217350739743904363527032a3715371437197317031 box27686_27_gram343_run0_eq (box27686_27_gram343_run32_eq)

def box27686_27_gram343 : Tree 12 := .close 54 0x7165617476936493968376838673769264926452635264509740321086b952969873967395735473927352732173769263527632703253714231632196509740213032107094957487a375a392a3a9739573a2735273217350739743904363527032a3715371437197317031
private theorem box27686_27_gram343_checked : box27686_27_gram343.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram342_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram343_run (by decide +kernel)

private def box27686_27_gram344_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram342_right.bind (run row27686Orientation.signs 29 0x63b8b39898b696836352862186b961a596a39873827352738173a653635296a153719731a6216321984087a375a380a3a983a27352732173a371))).map Grid.toRows)
private def box27686_27_gram344_run0 : Option (Grid 12) := box27686_27_gram344_run0Rows.map Grid.ofRows
private theorem box27686_27_gram344_run0_eq : (box27686_27_gram342_right.bind (run row27686Orientation.signs 29 0x63b8b39898b696836352862186b961a596a39873827352738173a653635296a153719731a6216321984087a375a380a3a983a27352732173a371)) = box27686_27_gram344_run0 := by decide +kernel

private theorem box27686_27_gram344_run : box27686_27_gram342_right.bind (run row27686Orientation.signs 29 0x63b8b39898b696836352862186b961a596a39873827352738173a653635296a153719731a6216321984087a375a380a3a983a27352732173a371) = box27686_27_gram344_run0 :=
  box27686_27_gram344_run0_eq

def box27686_27_gram344 : Tree 12 := .close 29 0x63b8b39898b696836352862186b961a596a39873827352738173a653635296a153719731a6216321984087a375a380a3a983a27352732173a371
private theorem box27686_27_gram344_checked : box27686_27_gram344.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram342_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram344_run (by decide +kernel)

def box27686_27_gram342 : Tree 12 := .split 11 0xa940961064a561526052a983527375a1a471a371a041 3 7 (-32464867114153) box27686_27_gram343 box27686_27_gram344
private theorem box27686_27_gram342_checked : box27686_27_gram342.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram340_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram342_run box27686_27_gram342_left_eq box27686_27_gram342_right_eq box27686_27_gram343_checked box27686_27_gram344_checked

def box27686_27_gram340 : Tree 12 := .split 43 0x2173213032102173213032102173213032102130321021732130632032108493217360528091974150419831914021303210527321739043537140312130321075a32173a073914375a1a4715471a371437121303210 1 10 (107299416468302) box27686_27_gram341 box27686_27_gram342
private theorem box27686_27_gram340_checked : box27686_27_gram340.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram336_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram340_run box27686_27_gram340_left_eq box27686_27_gram340_right_eq box27686_27_gram341_checked box27686_27_gram342_checked

def box27686_27_gram336 : Tree 12 := .split 2 0x21732130 1 7 (-84708178831133) box27686_27_gram337 box27686_27_gram340
private theorem box27686_27_gram336_checked : box27686_27_gram336.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram334_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram336_run box27686_27_gram336_left_eq box27686_27_gram336_right_eq box27686_27_gram337_checked box27686_27_gram340_checked

def box27686_27_gram334 : Tree 12 := .split 9 0x91404031914343714375957475a154a1a471 3 7 (-38353278161707) box27686_27_gram335 box27686_27_gram336
private theorem box27686_27_gram334_checked : box27686_27_gram334.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram328_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram334_run box27686_27_gram334_left_eq box27686_27_gram334_right_eq box27686_27_gram335_checked box27686_27_gram336_checked

def box27686_27_gram328 : Tree 12 := .split 5 0x9230327087a3a3717031 1 10 (96003797649717) box27686_27_gram329 box27686_27_gram334
private theorem box27686_27_gram328_checked : box27686_27_gram328.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram322_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram328_run box27686_27_gram328_left_eq box27686_27_gram328_right_eq box27686_27_gram329_checked box27686_27_gram334_checked

def box27686_27_gram322 : Tree 12 := .split 0 0x0 1 7 (-96003797649718) box27686_27_gram323 box27686_27_gram328
private theorem box27686_27_gram322_checked : box27686_27_gram322.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram318_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram322_run box27686_27_gram322_left_eq box27686_27_gram322_right_eq box27686_27_gram323_checked box27686_27_gram328_checked

def box27686_27_gram318 : Tree 12 := .split 1 0x75a1 3 7 (-50130100256815) box27686_27_gram319 box27686_27_gram322
private theorem box27686_27_gram318_checked : box27686_27_gram318.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram306_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram318_run box27686_27_gram318_left_eq box27686_27_gram318_right_eq box27686_27_gram319_checked box27686_27_gram322_checked

def box27686_27_gram306 : Tree 12 := .split 0 0x0 1 10 (73412560012546) box27686_27_gram307 box27686_27_gram318
theorem box27686_27_gram306_checked : box27686_27_gram306.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram305_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram306_run box27686_27_gram306_left_eq box27686_27_gram306_right_eq box27686_27_gram307_checked box27686_27_gram318_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
