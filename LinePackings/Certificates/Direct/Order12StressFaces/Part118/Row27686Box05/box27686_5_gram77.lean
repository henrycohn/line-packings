module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box05.Bounds

/-! # Gram checks for row 27686 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_5_gram77_run : box27686_5_gram76_left.bind (run row27686Orientation.signs 0 0x0) = box27686_5_gram76_left :=
  run_from_zero row27686Orientation.signs 0 box27686_5_gram76_left

private def box27686_5_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram76_left 0 0 1 7 (-157744806918971) false).map Grid.toRows)
private def box27686_5_gram77_left : Option (Grid 12) := box27686_5_gram77_leftRows.map Grid.ofRows
private theorem box27686_5_gram77_left_eq : splitChild? row27686Orientation.signs box27686_5_gram76_left 0 0 1 7 (-157744806918971) false = box27686_5_gram77_left := by decide +kernel

private def box27686_5_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram76_left 0 0 1 7 (-157744806918971) true).map Grid.toRows)
private def box27686_5_gram77_right : Option (Grid 12) := box27686_5_gram77_rightRows.map Grid.ofRows
private theorem box27686_5_gram77_right_eq : splitChild? row27686Orientation.signs box27686_5_gram76_left 0 0 1 7 (-157744806918971) true = box27686_5_gram77_right := by decide +kernel

private def box27686_5_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram77_left.bind (run row27686Orientation.signs 3 0x974091747031))).map Grid.toRows)
private def box27686_5_gram78_run0 : Option (Grid 12) := box27686_5_gram78_run0Rows.map Grid.ofRows
private theorem box27686_5_gram78_run0_eq : (box27686_5_gram77_left.bind (run row27686Orientation.signs 3 0x974091747031)) = box27686_5_gram78_run0 := by decide +kernel

private theorem box27686_5_gram78_run : box27686_5_gram77_left.bind (run row27686Orientation.signs 3 0x974091747031) = box27686_5_gram78_run0 :=
  box27686_5_gram78_run0_eq

private def box27686_5_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram78_run0 0 0 1 10 (157744806918971) false).map Grid.toRows)
private def box27686_5_gram78_left : Option (Grid 12) := box27686_5_gram78_leftRows.map Grid.ofRows
private theorem box27686_5_gram78_left_eq : splitChild? row27686Orientation.signs box27686_5_gram78_run0 0 0 1 10 (157744806918971) false = box27686_5_gram78_left := by decide +kernel

private def box27686_5_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram78_run0 0 0 1 10 (157744806918971) true).map Grid.toRows)
private def box27686_5_gram78_right : Option (Grid 12) := box27686_5_gram78_rightRows.map Grid.ofRows
private theorem box27686_5_gram78_right_eq : splitChild? row27686Orientation.signs box27686_5_gram78_run0 0 0 1 10 (157744806918971) true = box27686_5_gram78_right := by decide +kernel

private def box27686_5_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram78_left.bind (run row27686Orientation.signs 4 0x4351a97454a1a471))).map Grid.toRows)
private def box27686_5_gram79_run0 : Option (Grid 12) := box27686_5_gram79_run0Rows.map Grid.ofRows
private theorem box27686_5_gram79_run0_eq : (box27686_5_gram78_left.bind (run row27686Orientation.signs 4 0x4351a97454a1a471)) = box27686_5_gram79_run0 := by decide +kernel

private theorem box27686_5_gram79_run : box27686_5_gram78_left.bind (run row27686Orientation.signs 4 0x4351a97454a1a471) = box27686_5_gram79_run0 :=
  box27686_5_gram79_run0_eq

private def box27686_5_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram79_run0 0 0 3 7 (-61084450010565) false).map Grid.toRows)
private def box27686_5_gram79_left : Option (Grid 12) := box27686_5_gram79_leftRows.map Grid.ofRows
private theorem box27686_5_gram79_left_eq : splitChild? row27686Orientation.signs box27686_5_gram79_run0 0 0 3 7 (-61084450010565) false = box27686_5_gram79_left := by decide +kernel

private def box27686_5_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram79_run0 0 0 3 7 (-61084450010565) true).map Grid.toRows)
private def box27686_5_gram79_right : Option (Grid 12) := box27686_5_gram79_rightRows.map Grid.ofRows
private theorem box27686_5_gram79_right_eq : splitChild? row27686Orientation.signs box27686_5_gram79_run0 0 0 3 7 (-61084450010565) true = box27686_5_gram79_right := by decide +kernel

private def box27686_5_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram79_left.bind (run row27686Orientation.signs 22 0x4371a0517341504170317130917354a173417031a47071307341a041703197407130734143919173a0737031))).map Grid.toRows)
private def box27686_5_gram80_run0 : Option (Grid 12) := box27686_5_gram80_run0Rows.map Grid.ofRows
private theorem box27686_5_gram80_run0_eq : (box27686_5_gram79_left.bind (run row27686Orientation.signs 22 0x4371a0517341504170317130917354a173417031a47071307341a041703197407130734143919173a0737031)) = box27686_5_gram80_run0 := by decide +kernel

private theorem box27686_5_gram80_run : box27686_5_gram79_left.bind (run row27686Orientation.signs 22 0x4371a0517341504170317130917354a173417031a47071307341a041703197407130734143919173a0737031) = box27686_5_gram80_run0 :=
  box27686_5_gram80_run0_eq

private def box27686_5_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram80_run0 0 0 1 10 (134169114948800) false).map Grid.toRows)
private def box27686_5_gram80_left : Option (Grid 12) := box27686_5_gram80_leftRows.map Grid.ofRows
private theorem box27686_5_gram80_left_eq : splitChild? row27686Orientation.signs box27686_5_gram80_run0 0 0 1 10 (134169114948800) false = box27686_5_gram80_left := by decide +kernel

private def box27686_5_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram80_run0 0 0 1 10 (134169114948800) true).map Grid.toRows)
private def box27686_5_gram80_right : Option (Grid 12) := box27686_5_gram80_rightRows.map Grid.ofRows
private theorem box27686_5_gram80_right_eq : splitChild? row27686Orientation.signs box27686_5_gram80_run0 0 0 1 10 (134169114948800) true = box27686_5_gram80_right := by decide +kernel

private def box27686_5_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram80_left.bind (run row27686Orientation.signs 7 0x73a88793a34173419831a4707130))).map Grid.toRows)
private def box27686_5_gram81_run0 : Option (Grid 12) := box27686_5_gram81_run0Rows.map Grid.ofRows
private theorem box27686_5_gram81_run0_eq : (box27686_5_gram80_left.bind (run row27686Orientation.signs 7 0x73a88793a34173419831a4707130)) = box27686_5_gram81_run0 := by decide +kernel

private theorem box27686_5_gram81_run : box27686_5_gram80_left.bind (run row27686Orientation.signs 7 0x73a88793a34173419831a4707130) = box27686_5_gram81_run0 :=
  box27686_5_gram81_run0_eq

def box27686_5_gram81 : Tree 12 := .close 7 0x73a88793a34173419831a4707130
private theorem box27686_5_gram81_checked : box27686_5_gram81.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram80_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram81_run (by decide +kernel)

private def box27686_5_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram80_right.bind (run row27686Orientation.signs 17 0x73a88793734198709740713087a380a38091a3517341a041983170314031a4707130))).map Grid.toRows)
private def box27686_5_gram82_run0 : Option (Grid 12) := box27686_5_gram82_run0Rows.map Grid.ofRows
private theorem box27686_5_gram82_run0_eq : (box27686_5_gram80_right.bind (run row27686Orientation.signs 17 0x73a88793734198709740713087a380a38091a3517341a041983170314031a4707130)) = box27686_5_gram82_run0 := by decide +kernel

private theorem box27686_5_gram82_run : box27686_5_gram80_right.bind (run row27686Orientation.signs 17 0x73a88793734198709740713087a380a38091a3517341a041983170314031a4707130) = box27686_5_gram82_run0 :=
  box27686_5_gram82_run0_eq

def box27686_5_gram82 : Tree 12 := .close 17 0x73a88793734198709740713087a380a38091a3517341a041983170314031a4707130
private theorem box27686_5_gram82_checked : box27686_5_gram82.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram80_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram82_run (by decide +kernel)

def box27686_5_gram80 : Tree 12 := .split 22 0x4371a0517341504170317130917354a173417031a47071307341a041703197407130734143919173a0737031 1 10 (134169114948800) box27686_5_gram81 box27686_5_gram82
private theorem box27686_5_gram80_checked : box27686_5_gram80.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram79_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram80_run box27686_5_gram80_left_eq box27686_5_gram80_right_eq box27686_5_gram81_checked box27686_5_gram82_checked

private theorem box27686_5_gram83_run : box27686_5_gram79_right.bind (run row27686Orientation.signs 0 0x0) = box27686_5_gram79_right :=
  run_from_zero row27686Orientation.signs 0 box27686_5_gram79_right

private def box27686_5_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram79_right 0 0 1 7 (-181320498889142) false).map Grid.toRows)
private def box27686_5_gram83_left : Option (Grid 12) := box27686_5_gram83_leftRows.map Grid.ofRows
private theorem box27686_5_gram83_left_eq : splitChild? row27686Orientation.signs box27686_5_gram79_right 0 0 1 7 (-181320498889142) false = box27686_5_gram83_left := by decide +kernel

private def box27686_5_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram79_right 0 0 1 7 (-181320498889142) true).map Grid.toRows)
private def box27686_5_gram83_right : Option (Grid 12) := box27686_5_gram83_rightRows.map Grid.ofRows
private theorem box27686_5_gram83_right_eq : splitChild? row27686Orientation.signs box27686_5_gram79_right 0 0 1 7 (-181320498889142) true = box27686_5_gram83_right := by decide +kernel

private def box27686_5_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram83_left.bind (run row27686Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27686_5_gram84_run0 : Option (Grid 12) := box27686_5_gram84_run0Rows.map Grid.ofRows
private theorem box27686_5_gram84_run0_eq : (box27686_5_gram83_left.bind (run row27686Orientation.signs 1 0x7210)) = box27686_5_gram84_run0 := by decide +kernel

private theorem box27686_5_gram84_run : box27686_5_gram83_left.bind (run row27686Orientation.signs 1 0x7210) = box27686_5_gram84_run0 :=
  box27686_5_gram84_run0_eq

def box27686_5_gram84 : Tree 12 := .close 1 0x7210
private theorem box27686_5_gram84_checked : box27686_5_gram84.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram83_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram84_run (by decide +kernel)

private def box27686_5_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram83_right.bind (run row27686Orientation.signs 11 0x8091a04198319173974070314031a471437173414370))).map Grid.toRows)
private def box27686_5_gram85_run0 : Option (Grid 12) := box27686_5_gram85_run0Rows.map Grid.ofRows
private theorem box27686_5_gram85_run0_eq : (box27686_5_gram83_right.bind (run row27686Orientation.signs 11 0x8091a04198319173974070314031a471437173414370)) = box27686_5_gram85_run0 := by decide +kernel

private theorem box27686_5_gram85_run : box27686_5_gram83_right.bind (run row27686Orientation.signs 11 0x8091a04198319173974070314031a471437173414370) = box27686_5_gram85_run0 :=
  box27686_5_gram85_run0_eq

private def box27686_5_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram85_run0 0 0 1 10 (134169114948800) false).map Grid.toRows)
private def box27686_5_gram85_left : Option (Grid 12) := box27686_5_gram85_leftRows.map Grid.ofRows
private theorem box27686_5_gram85_left_eq : splitChild? row27686Orientation.signs box27686_5_gram85_run0 0 0 1 10 (134169114948800) false = box27686_5_gram85_left := by decide +kernel

private def box27686_5_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram85_run0 0 0 1 10 (134169114948800) true).map Grid.toRows)
private def box27686_5_gram85_right : Option (Grid 12) := box27686_5_gram85_rightRows.map Grid.ofRows
private theorem box27686_5_gram85_right_eq : splitChild? row27686Orientation.signs box27686_5_gram85_run0 0 0 1 10 (134169114948800) true = box27686_5_gram85_right := by decide +kernel

private def box27686_5_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram85_left.bind (run row27686Orientation.signs 6 0xa097a094a983a083a471a341))).map Grid.toRows)
private def box27686_5_gram86_run0 : Option (Grid 12) := box27686_5_gram86_run0Rows.map Grid.ofRows
private theorem box27686_5_gram86_run0_eq : (box27686_5_gram85_left.bind (run row27686Orientation.signs 6 0xa097a094a983a083a471a341)) = box27686_5_gram86_run0 := by decide +kernel

private theorem box27686_5_gram86_run : box27686_5_gram85_left.bind (run row27686Orientation.signs 6 0xa097a094a983a083a471a341) = box27686_5_gram86_run0 :=
  box27686_5_gram86_run0_eq

def box27686_5_gram86 : Tree 12 := .close 6 0xa097a094a983a083a471a341
private theorem box27686_5_gram86_checked : box27686_5_gram86.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram85_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram86_run (by decide +kernel)

private def box27686_5_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram85_right.bind (run row27686Orientation.signs 6 0x73a88793981080a3a341a041))).map Grid.toRows)
private def box27686_5_gram87_run0 : Option (Grid 12) := box27686_5_gram87_run0Rows.map Grid.ofRows
private theorem box27686_5_gram87_run0_eq : (box27686_5_gram85_right.bind (run row27686Orientation.signs 6 0x73a88793981080a3a341a041)) = box27686_5_gram87_run0 := by decide +kernel

private theorem box27686_5_gram87_run : box27686_5_gram85_right.bind (run row27686Orientation.signs 6 0x73a88793981080a3a341a041) = box27686_5_gram87_run0 :=
  box27686_5_gram87_run0_eq

def box27686_5_gram87 : Tree 12 := .close 6 0x73a88793981080a3a341a041
private theorem box27686_5_gram87_checked : box27686_5_gram87.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram85_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram87_run (by decide +kernel)

def box27686_5_gram85 : Tree 12 := .split 11 0x8091a04198319173974070314031a471437173414370 1 10 (134169114948800) box27686_5_gram86 box27686_5_gram87
private theorem box27686_5_gram85_checked : box27686_5_gram85.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram83_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram85_run box27686_5_gram85_left_eq box27686_5_gram85_right_eq box27686_5_gram86_checked box27686_5_gram87_checked

def box27686_5_gram83 : Tree 12 := .split 0 0x0 1 7 (-181320498889142) box27686_5_gram84 box27686_5_gram85
private theorem box27686_5_gram83_checked : box27686_5_gram83.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram79_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram83_run box27686_5_gram83_left_eq box27686_5_gram83_right_eq box27686_5_gram84_checked box27686_5_gram85_checked

def box27686_5_gram79 : Tree 12 := .split 4 0x4351a97454a1a471 3 7 (-61084450010565) box27686_5_gram80 box27686_5_gram83
private theorem box27686_5_gram79_checked : box27686_5_gram79.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram78_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram79_run box27686_5_gram79_left_eq box27686_5_gram79_right_eq box27686_5_gram80_checked box27686_5_gram83_checked

private def box27686_5_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram78_right.bind (run row27686Orientation.signs 10 0x987080a3a041437587a375a354a1a471a451a351))).map Grid.toRows)
private def box27686_5_gram88_run0 : Option (Grid 12) := box27686_5_gram88_run0Rows.map Grid.ofRows
private theorem box27686_5_gram88_run0_eq : (box27686_5_gram78_right.bind (run row27686Orientation.signs 10 0x987080a3a041437587a375a354a1a471a451a351)) = box27686_5_gram88_run0 := by decide +kernel

private theorem box27686_5_gram88_run : box27686_5_gram78_right.bind (run row27686Orientation.signs 10 0x987080a3a041437587a375a354a1a471a451a351) = box27686_5_gram88_run0 :=
  box27686_5_gram88_run0_eq

private def box27686_5_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram88_run0 0 0 1 7 (-181320498889142) false).map Grid.toRows)
private def box27686_5_gram88_left : Option (Grid 12) := box27686_5_gram88_leftRows.map Grid.ofRows
private theorem box27686_5_gram88_left_eq : splitChild? row27686Orientation.signs box27686_5_gram88_run0 0 0 1 7 (-181320498889142) false = box27686_5_gram88_left := by decide +kernel

private def box27686_5_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram88_run0 0 0 1 7 (-181320498889142) true).map Grid.toRows)
private def box27686_5_gram88_right : Option (Grid 12) := box27686_5_gram88_rightRows.map Grid.ofRows
private theorem box27686_5_gram88_right_eq : splitChild? row27686Orientation.signs box27686_5_gram88_run0 0 0 1 7 (-181320498889142) true = box27686_5_gram88_right := by decide +kernel

private def box27686_5_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram88_left.bind (run row27686Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27686_5_gram89_run0 : Option (Grid 12) := box27686_5_gram89_run0Rows.map Grid.ofRows
private theorem box27686_5_gram89_run0_eq : (box27686_5_gram88_left.bind (run row27686Orientation.signs 1 0x7210)) = box27686_5_gram89_run0 := by decide +kernel

private theorem box27686_5_gram89_run : box27686_5_gram88_left.bind (run row27686Orientation.signs 1 0x7210) = box27686_5_gram89_run0 :=
  box27686_5_gram89_run0_eq

def box27686_5_gram89 : Tree 12 := .close 1 0x7210
private theorem box27686_5_gram89_checked : box27686_5_gram89.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram88_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram89_run (by decide +kernel)

private def box27686_5_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram88_right.bind (run row27686Orientation.signs 8 0x73a88793974073a88793907373417031))).map Grid.toRows)
private def box27686_5_gram90_run0 : Option (Grid 12) := box27686_5_gram90_run0Rows.map Grid.ofRows
private theorem box27686_5_gram90_run0_eq : (box27686_5_gram88_right.bind (run row27686Orientation.signs 8 0x73a88793974073a88793907373417031)) = box27686_5_gram90_run0 := by decide +kernel

private theorem box27686_5_gram90_run : box27686_5_gram88_right.bind (run row27686Orientation.signs 8 0x73a88793974073a88793907373417031) = box27686_5_gram90_run0 :=
  box27686_5_gram90_run0_eq

def box27686_5_gram90 : Tree 12 := .close 8 0x73a88793974073a88793907373417031
private theorem box27686_5_gram90_checked : box27686_5_gram90.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram88_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram90_run (by decide +kernel)

def box27686_5_gram88 : Tree 12 := .split 10 0x987080a3a041437587a375a354a1a471a451a351 1 7 (-181320498889142) box27686_5_gram89 box27686_5_gram90
private theorem box27686_5_gram88_checked : box27686_5_gram88.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram78_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram88_run box27686_5_gram88_left_eq box27686_5_gram88_right_eq box27686_5_gram89_checked box27686_5_gram90_checked

def box27686_5_gram78 : Tree 12 := .split 3 0x974091747031 1 10 (157744806918971) box27686_5_gram79 box27686_5_gram88
private theorem box27686_5_gram78_checked : box27686_5_gram78.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram77_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram78_run box27686_5_gram78_left_eq box27686_5_gram78_right_eq box27686_5_gram79_checked box27686_5_gram88_checked

private theorem box27686_5_gram91_run : box27686_5_gram77_right.bind (run row27686Orientation.signs 0 0x0) = box27686_5_gram77_right :=
  run_from_zero row27686Orientation.signs 0 box27686_5_gram77_right

private def box27686_5_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram77_right 0 0 1 10 (157744806918971) false).map Grid.toRows)
private def box27686_5_gram91_left : Option (Grid 12) := box27686_5_gram91_leftRows.map Grid.ofRows
private theorem box27686_5_gram91_left_eq : splitChild? row27686Orientation.signs box27686_5_gram77_right 0 0 1 10 (157744806918971) false = box27686_5_gram91_left := by decide +kernel

private def box27686_5_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram77_right 0 0 1 10 (157744806918971) true).map Grid.toRows)
private def box27686_5_gram91_right : Option (Grid 12) := box27686_5_gram91_rightRows.map Grid.ofRows
private theorem box27686_5_gram91_right_eq : splitChild? row27686Orientation.signs box27686_5_gram77_right 0 0 1 10 (157744806918971) true = box27686_5_gram91_right := by decide +kernel

private def box27686_5_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram91_left.bind (run row27686Orientation.signs 10 0x417371434371714343717341437575a154a1a471))).map Grid.toRows)
private def box27686_5_gram92_run0 : Option (Grid 12) := box27686_5_gram92_run0Rows.map Grid.ofRows
private theorem box27686_5_gram92_run0_eq : (box27686_5_gram91_left.bind (run row27686Orientation.signs 10 0x417371434371714343717341437575a154a1a471)) = box27686_5_gram92_run0 := by decide +kernel

private theorem box27686_5_gram92_run : box27686_5_gram91_left.bind (run row27686Orientation.signs 10 0x417371434371714343717341437575a154a1a471) = box27686_5_gram92_run0 :=
  box27686_5_gram92_run0_eq

def box27686_5_gram92 : Tree 12 := .close 10 0x417371434371714343717341437575a154a1a471
private theorem box27686_5_gram92_checked : box27686_5_gram92.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram91_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram92_run (by decide +kernel)

private def box27686_5_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram91_right.bind (run row27686Orientation.signs 10 0x417371434371714343717341437575a154a1a451))).map Grid.toRows)
private def box27686_5_gram93_run0 : Option (Grid 12) := box27686_5_gram93_run0Rows.map Grid.ofRows
private theorem box27686_5_gram93_run0_eq : (box27686_5_gram91_right.bind (run row27686Orientation.signs 10 0x417371434371714343717341437575a154a1a451)) = box27686_5_gram93_run0 := by decide +kernel

private theorem box27686_5_gram93_run : box27686_5_gram91_right.bind (run row27686Orientation.signs 10 0x417371434371714343717341437575a154a1a451) = box27686_5_gram93_run0 :=
  box27686_5_gram93_run0_eq

def box27686_5_gram93 : Tree 12 := .close 10 0x417371434371714343717341437575a154a1a451
private theorem box27686_5_gram93_checked : box27686_5_gram93.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram91_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram93_run (by decide +kernel)

def box27686_5_gram91 : Tree 12 := .split 0 0x0 1 10 (157744806918971) box27686_5_gram92 box27686_5_gram93
private theorem box27686_5_gram91_checked : box27686_5_gram91.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram77_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram91_run box27686_5_gram91_left_eq box27686_5_gram91_right_eq box27686_5_gram92_checked box27686_5_gram93_checked

def box27686_5_gram77 : Tree 12 := .split 0 0x0 1 7 (-157744806918971) box27686_5_gram78 box27686_5_gram91
theorem box27686_5_gram77_checked : box27686_5_gram77.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram76_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram77_run box27686_5_gram77_left_eq box27686_5_gram77_right_eq box27686_5_gram78_checked box27686_5_gram91_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
