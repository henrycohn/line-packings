module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box12.Bounds

/-! # Gram checks for row 11439 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box11439_12_gram76_run : box11439_12_gram0_right.bind (run row11439Orientation.signs 0 0x0) = box11439_12_gram0_right :=
  run_from_zero row11439Orientation.signs 0 box11439_12_gram0_right

private def box11439_12_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_12_gram0_right 0 0 3 5 (-115628117891555) false).map Grid.toRows)
private def box11439_12_gram76_left : Option (Grid 12) := box11439_12_gram76_leftRows.map Grid.ofRows
private theorem box11439_12_gram76_left_eq : splitChild? row11439Orientation.signs box11439_12_gram0_right 0 0 3 5 (-115628117891555) false = box11439_12_gram76_left := by decide +kernel

private def box11439_12_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_12_gram0_right 0 0 3 5 (-115628117891555) true).map Grid.toRows)
private def box11439_12_gram76_right : Option (Grid 12) := box11439_12_gram76_rightRows.map Grid.ofRows
private theorem box11439_12_gram76_right_eq : splitChild? row11439Orientation.signs box11439_12_gram0_right 0 0 3 5 (-115628117891555) true = box11439_12_gram76_right := by decide +kernel

private def box11439_12_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_12_gram76_left.bind (run row11439Orientation.signs 17 0xa354a43232412130432042103241403121304320324140312130321043a542532153))).map Grid.toRows)
private def box11439_12_gram77_run0 : Option (Grid 12) := box11439_12_gram77_run0Rows.map Grid.ofRows
private theorem box11439_12_gram77_run0_eq : (box11439_12_gram76_left.bind (run row11439Orientation.signs 17 0xa354a43232412130432042103241403121304320324140312130321043a542532153)) = box11439_12_gram77_run0 := by decide +kernel

private theorem box11439_12_gram77_run : box11439_12_gram76_left.bind (run row11439Orientation.signs 17 0xa354a43232412130432042103241403121304320324140312130321043a542532153) = box11439_12_gram77_run0 :=
  box11439_12_gram77_run0_eq

def box11439_12_gram77 : Tree 12 := .close 17 0xa354a43232412130432042103241403121304320324140312130321043a542532153
private theorem box11439_12_gram77_checked : box11439_12_gram77.checkToFrom row11439Orientation.signs (fun _ => false) box11439_12_gram76_left = true :=
  Tree.checkToFrom_close_eq box11439_12_gram77_run (by decide +kernel)

private theorem box11439_12_gram78_run : box11439_12_gram76_right.bind (run row11439Orientation.signs 0 0x0) = box11439_12_gram76_right :=
  run_from_zero row11439Orientation.signs 0 box11439_12_gram76_right

private def box11439_12_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_12_gram76_right 0 0 0 5 (113718984572452) false).map Grid.toRows)
private def box11439_12_gram78_left : Option (Grid 12) := box11439_12_gram78_leftRows.map Grid.ofRows
private theorem box11439_12_gram78_left_eq : splitChild? row11439Orientation.signs box11439_12_gram76_right 0 0 0 5 (113718984572452) false = box11439_12_gram78_left := by decide +kernel

private def box11439_12_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_12_gram76_right 0 0 0 5 (113718984572452) true).map Grid.toRows)
private def box11439_12_gram78_right : Option (Grid 12) := box11439_12_gram78_rightRows.map Grid.ofRows
private theorem box11439_12_gram78_right_eq : splitChild? row11439Orientation.signs box11439_12_gram76_right 0 0 0 5 (113718984572452) true = box11439_12_gram78_right := by decide +kernel

private theorem box11439_12_gram79_run : box11439_12_gram78_left.bind (run row11439Orientation.signs 0 0x0) = box11439_12_gram78_left :=
  run_from_zero row11439Orientation.signs 0 box11439_12_gram78_left

private def box11439_12_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_12_gram78_left 0 0 3 10 (-72088758595504) false).map Grid.toRows)
private def box11439_12_gram79_left : Option (Grid 12) := box11439_12_gram79_leftRows.map Grid.ofRows
private theorem box11439_12_gram79_left_eq : splitChild? row11439Orientation.signs box11439_12_gram78_left 0 0 3 10 (-72088758595504) false = box11439_12_gram79_left := by decide +kernel

private def box11439_12_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_12_gram78_left 0 0 3 10 (-72088758595504) true).map Grid.toRows)
private def box11439_12_gram79_right : Option (Grid 12) := box11439_12_gram79_rightRows.map Grid.ofRows
private theorem box11439_12_gram79_right_eq : splitChild? row11439Orientation.signs box11439_12_gram78_left 0 0 3 10 (-72088758595504) true = box11439_12_gram79_right := by decide +kernel

private theorem box11439_12_gram80_run : box11439_12_gram79_left.bind (run row11439Orientation.signs 0 0x0) = box11439_12_gram79_left :=
  run_from_zero row11439Orientation.signs 0 box11439_12_gram79_left

private def box11439_12_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_12_gram79_left 0 0 3 5 (-71108139688007) false).map Grid.toRows)
private def box11439_12_gram80_left : Option (Grid 12) := box11439_12_gram80_leftRows.map Grid.ofRows
private theorem box11439_12_gram80_left_eq : splitChild? row11439Orientation.signs box11439_12_gram79_left 0 0 3 5 (-71108139688007) false = box11439_12_gram80_left := by decide +kernel

private def box11439_12_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_12_gram79_left 0 0 3 5 (-71108139688007) true).map Grid.toRows)
private def box11439_12_gram80_right : Option (Grid 12) := box11439_12_gram80_rightRows.map Grid.ofRows
private theorem box11439_12_gram80_right_eq : splitChild? row11439Orientation.signs box11439_12_gram79_left 0 0 3 5 (-71108139688007) true = box11439_12_gram80_right := by decide +kernel

private def box11439_12_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_12_gram80_left.bind (run row11439Orientation.signs 3 0xa27585a3a753))).map Grid.toRows)
private def box11439_12_gram81_run0 : Option (Grid 12) := box11439_12_gram81_run0Rows.map Grid.ofRows
private theorem box11439_12_gram81_run0_eq : (box11439_12_gram80_left.bind (run row11439Orientation.signs 3 0xa27585a3a753)) = box11439_12_gram81_run0 := by decide +kernel

private theorem box11439_12_gram81_run : box11439_12_gram80_left.bind (run row11439Orientation.signs 3 0xa27585a3a753) = box11439_12_gram81_run0 :=
  box11439_12_gram81_run0_eq

private def box11439_12_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_12_gram81_run0 0 0 0 5 (70153573028455) false).map Grid.toRows)
private def box11439_12_gram81_left : Option (Grid 12) := box11439_12_gram81_leftRows.map Grid.ofRows
private theorem box11439_12_gram81_left_eq : splitChild? row11439Orientation.signs box11439_12_gram81_run0 0 0 0 5 (70153573028455) false = box11439_12_gram81_left := by decide +kernel

private def box11439_12_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_12_gram81_run0 0 0 0 5 (70153573028455) true).map Grid.toRows)
private def box11439_12_gram81_right : Option (Grid 12) := box11439_12_gram81_rightRows.map Grid.ofRows
private theorem box11439_12_gram81_right_eq : splitChild? row11439Orientation.signs box11439_12_gram81_run0 0 0 0 5 (70153573028455) true = box11439_12_gram81_right := by decide +kernel

private def box11439_12_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_12_gram81_left.bind (run row11439Orientation.signs 25 0xa2312130321032a5a375a152a231a7212130321032a5a183a152a27181505120a183a1528150213051203210213032102150))).map Grid.toRows)
private def box11439_12_gram82_run0 : Option (Grid 12) := box11439_12_gram82_run0Rows.map Grid.ofRows
private theorem box11439_12_gram82_run0_eq : (box11439_12_gram81_left.bind (run row11439Orientation.signs 25 0xa2312130321032a5a375a152a231a7212130321032a5a183a152a27181505120a183a1528150213051203210213032102150)) = box11439_12_gram82_run0 := by decide +kernel

private theorem box11439_12_gram82_run : box11439_12_gram81_left.bind (run row11439Orientation.signs 25 0xa2312130321032a5a375a152a231a7212130321032a5a183a152a27181505120a183a1528150213051203210213032102150) = box11439_12_gram82_run0 :=
  box11439_12_gram82_run0_eq

def box11439_12_gram82 : Tree 12 := .close 25 0xa2312130321032a5a375a152a231a7212130321032a5a183a152a27181505120a183a1528150213051203210213032102150
private theorem box11439_12_gram82_checked : box11439_12_gram82.checkToFrom row11439Orientation.signs (fun _ => false) box11439_12_gram81_left = true :=
  Tree.checkToFrom_close_eq box11439_12_gram82_run (by decide +kernel)

private theorem box11439_12_gram83_run : box11439_12_gram81_right.bind (run row11439Orientation.signs 0 0x0) = box11439_12_gram81_right :=
  run_from_zero row11439Orientation.signs 0 box11439_12_gram81_right

private def box11439_12_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_12_gram81_right 0 0 3 10 (-94839057151027) false).map Grid.toRows)
private def box11439_12_gram83_left : Option (Grid 12) := box11439_12_gram83_leftRows.map Grid.ofRows
private theorem box11439_12_gram83_left_eq : splitChild? row11439Orientation.signs box11439_12_gram81_right 0 0 3 10 (-94839057151027) false = box11439_12_gram83_left := by decide +kernel

private def box11439_12_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_12_gram81_right 0 0 3 10 (-94839057151027) true).map Grid.toRows)
private def box11439_12_gram83_right : Option (Grid 12) := box11439_12_gram83_rightRows.map Grid.ofRows
private theorem box11439_12_gram83_right_eq : splitChild? row11439Orientation.signs box11439_12_gram81_right 0 0 3 10 (-94839057151027) true = box11439_12_gram83_right := by decide +kernel

private def box11439_12_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_12_gram83_left.bind (run row11439Orientation.signs 5 0x21303270708387a385a3))).map Grid.toRows)
private def box11439_12_gram84_run0 : Option (Grid 12) := box11439_12_gram84_run0Rows.map Grid.ofRows
private theorem box11439_12_gram84_run0_eq : (box11439_12_gram83_left.bind (run row11439Orientation.signs 5 0x21303270708387a385a3)) = box11439_12_gram84_run0 := by decide +kernel

private theorem box11439_12_gram84_run : box11439_12_gram83_left.bind (run row11439Orientation.signs 5 0x21303270708387a385a3) = box11439_12_gram84_run0 :=
  box11439_12_gram84_run0_eq

private def box11439_12_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_12_gram84_run0 0 0 3 5 (-93368128789781) false).map Grid.toRows)
private def box11439_12_gram84_left : Option (Grid 12) := box11439_12_gram84_leftRows.map Grid.ofRows
private theorem box11439_12_gram84_left_eq : splitChild? row11439Orientation.signs box11439_12_gram84_run0 0 0 3 5 (-93368128789781) false = box11439_12_gram84_left := by decide +kernel

private def box11439_12_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_12_gram84_run0 0 0 3 5 (-93368128789781) true).map Grid.toRows)
private def box11439_12_gram84_right : Option (Grid 12) := box11439_12_gram84_rightRows.map Grid.ofRows
private theorem box11439_12_gram84_right_eq : splitChild? row11439Orientation.signs box11439_12_gram84_run0 0 0 3 5 (-93368128789781) true = box11439_12_gram84_right := by decide +kernel

private def box11439_12_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_12_gram84_left.bind (run row11439Orientation.signs 16 0x107371a2a1527032a2712130321021a7a275a154a1837083a753875381505130))).map Grid.toRows)
private def box11439_12_gram85_run0 : Option (Grid 12) := box11439_12_gram85_run0Rows.map Grid.ofRows
private theorem box11439_12_gram85_run0_eq : (box11439_12_gram84_left.bind (run row11439Orientation.signs 16 0x107371a2a1527032a2712130321021a7a275a154a1837083a753875381505130)) = box11439_12_gram85_run0 := by decide +kernel

private theorem box11439_12_gram85_run : box11439_12_gram84_left.bind (run row11439Orientation.signs 16 0x107371a2a1527032a2712130321021a7a275a154a1837083a753875381505130) = box11439_12_gram85_run0 :=
  box11439_12_gram85_run0_eq

def box11439_12_gram85 : Tree 12 := .close 16 0x107371a2a1527032a2712130321021a7a275a154a1837083a753875381505130
private theorem box11439_12_gram85_checked : box11439_12_gram85.checkToFrom row11439Orientation.signs (fun _ => false) box11439_12_gram84_left = true :=
  Tree.checkToFrom_close_eq box11439_12_gram85_run (by decide +kernel)

private def box11439_12_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_12_gram84_right.bind (run row11439Orientation.signs 22 0xa180a17081708730a130713070a3a1837083a0738753a052a2718170a27587a385a3a183a1738173a7537053))).map Grid.toRows)
private def box11439_12_gram86_run0 : Option (Grid 12) := box11439_12_gram86_run0Rows.map Grid.ofRows
private theorem box11439_12_gram86_run0_eq : (box11439_12_gram84_right.bind (run row11439Orientation.signs 22 0xa180a17081708730a130713070a3a1837083a0738753a052a2718170a27587a385a3a183a1738173a7537053)) = box11439_12_gram86_run0 := by decide +kernel

private theorem box11439_12_gram86_run : box11439_12_gram84_right.bind (run row11439Orientation.signs 22 0xa180a17081708730a130713070a3a1837083a0738753a052a2718170a27587a385a3a183a1738173a7537053) = box11439_12_gram86_run0 :=
  box11439_12_gram86_run0_eq

def box11439_12_gram86 : Tree 12 := .close 22 0xa180a17081708730a130713070a3a1837083a0738753a052a2718170a27587a385a3a183a1738173a7537053
private theorem box11439_12_gram86_checked : box11439_12_gram86.checkToFrom row11439Orientation.signs (fun _ => false) box11439_12_gram84_right = true :=
  Tree.checkToFrom_close_eq box11439_12_gram86_run (by decide +kernel)

def box11439_12_gram84 : Tree 12 := .split 5 0x21303270708387a385a3 3 5 (-93368128789781) box11439_12_gram85 box11439_12_gram86
private theorem box11439_12_gram84_checked : box11439_12_gram84.checkToFrom row11439Orientation.signs (fun _ => false) box11439_12_gram83_left = true :=
  Tree.checkToFrom_split_eq box11439_12_gram84_run box11439_12_gram84_left_eq box11439_12_gram84_right_eq box11439_12_gram85_checked box11439_12_gram86_checked

private def box11439_12_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_12_gram83_right.bind (run row11439Orientation.signs 28 0x50a8a07380738753a052a27185a0a780a180817070a3a1837083a073875385a070a570838173a043a052403143a5a27587a385a3a083a753))).map Grid.toRows)
private def box11439_12_gram87_run0 : Option (Grid 12) := box11439_12_gram87_run0Rows.map Grid.ofRows
private theorem box11439_12_gram87_run0_eq : (box11439_12_gram83_right.bind (run row11439Orientation.signs 28 0x50a8a07380738753a052a27185a0a780a180817070a3a1837083a073875385a070a570838173a043a052403143a5a27587a385a3a083a753)) = box11439_12_gram87_run0 := by decide +kernel

private theorem box11439_12_gram87_run : box11439_12_gram83_right.bind (run row11439Orientation.signs 28 0x50a8a07380738753a052a27185a0a780a180817070a3a1837083a073875385a070a570838173a043a052403143a5a27587a385a3a083a753) = box11439_12_gram87_run0 :=
  box11439_12_gram87_run0_eq

def box11439_12_gram87 : Tree 12 := .close 28 0x50a8a07380738753a052a27185a0a780a180817070a3a1837083a073875385a070a570838173a043a052403143a5a27587a385a3a083a753
private theorem box11439_12_gram87_checked : box11439_12_gram87.checkToFrom row11439Orientation.signs (fun _ => false) box11439_12_gram83_right = true :=
  Tree.checkToFrom_close_eq box11439_12_gram87_run (by decide +kernel)

def box11439_12_gram83 : Tree 12 := .split 0 0x0 3 10 (-94839057151027) box11439_12_gram84 box11439_12_gram87
private theorem box11439_12_gram83_checked : box11439_12_gram83.checkToFrom row11439Orientation.signs (fun _ => false) box11439_12_gram81_right = true :=
  Tree.checkToFrom_split_eq box11439_12_gram83_run box11439_12_gram83_left_eq box11439_12_gram83_right_eq box11439_12_gram84_checked box11439_12_gram87_checked

def box11439_12_gram81 : Tree 12 := .split 3 0xa27585a3a753 0 5 (70153573028455) box11439_12_gram82 box11439_12_gram83
private theorem box11439_12_gram81_checked : box11439_12_gram81.checkToFrom row11439Orientation.signs (fun _ => false) box11439_12_gram80_left = true :=
  Tree.checkToFrom_split_eq box11439_12_gram81_run box11439_12_gram81_left_eq box11439_12_gram81_right_eq box11439_12_gram82_checked box11439_12_gram83_checked

private theorem box11439_12_gram88_run : box11439_12_gram80_right.bind (run row11439Orientation.signs 0 0x0) = box11439_12_gram80_right :=
  run_from_zero row11439Orientation.signs 0 box11439_12_gram80_right

private def box11439_12_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_12_gram80_right 0 0 0 5 (70153573028455) false).map Grid.toRows)
private def box11439_12_gram88_left : Option (Grid 12) := box11439_12_gram88_leftRows.map Grid.ofRows
private theorem box11439_12_gram88_left_eq : splitChild? row11439Orientation.signs box11439_12_gram80_right 0 0 0 5 (70153573028455) false = box11439_12_gram88_left := by decide +kernel

private def box11439_12_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_12_gram80_right 0 0 0 5 (70153573028455) true).map Grid.toRows)
private def box11439_12_gram88_right : Option (Grid 12) := box11439_12_gram88_rightRows.map Grid.ofRows
private theorem box11439_12_gram88_right_eq : splitChild? row11439Orientation.signs box11439_12_gram80_right 0 0 0 5 (70153573028455) true = box11439_12_gram88_right := by decide +kernel

private def box11439_12_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_12_gram88_left.bind (run row11439Orientation.signs 3 0x312021505130))).map Grid.toRows)
private def box11439_12_gram89_run0 : Option (Grid 12) := box11439_12_gram89_run0Rows.map Grid.ofRows
private theorem box11439_12_gram89_run0_eq : (box11439_12_gram88_left.bind (run row11439Orientation.signs 3 0x312021505130)) = box11439_12_gram89_run0 := by decide +kernel

private theorem box11439_12_gram89_run : box11439_12_gram88_left.bind (run row11439Orientation.signs 3 0x312021505130) = box11439_12_gram89_run0 :=
  box11439_12_gram89_run0_eq

def box11439_12_gram89 : Tree 12 := .close 3 0x312021505130
private theorem box11439_12_gram89_checked : box11439_12_gram89.checkToFrom row11439Orientation.signs (fun _ => false) box11439_12_gram88_left = true :=
  Tree.checkToFrom_close_eq box11439_12_gram89_run (by decide +kernel)

private theorem box11439_12_gram90_run : box11439_12_gram88_right.bind (run row11439Orientation.signs 0 0x0) = box11439_12_gram88_right :=
  run_from_zero row11439Orientation.signs 0 box11439_12_gram88_right

private def box11439_12_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_12_gram88_right 0 0 3 10 (-94839057151027) false).map Grid.toRows)
private def box11439_12_gram90_left : Option (Grid 12) := box11439_12_gram90_leftRows.map Grid.ofRows
private theorem box11439_12_gram90_left_eq : splitChild? row11439Orientation.signs box11439_12_gram88_right 0 0 3 10 (-94839057151027) false = box11439_12_gram90_left := by decide +kernel

private def box11439_12_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_12_gram88_right 0 0 3 10 (-94839057151027) true).map Grid.toRows)
private def box11439_12_gram90_right : Option (Grid 12) := box11439_12_gram90_rightRows.map Grid.ofRows
private theorem box11439_12_gram90_right_eq : splitChild? row11439Orientation.signs box11439_12_gram88_right 0 0 3 10 (-94839057151027) true = box11439_12_gram90_right := by decide +kernel

private theorem box11439_12_gram91_run : box11439_12_gram90_left.bind (run row11439Orientation.signs 0 0x0) = box11439_12_gram90_left :=
  run_from_zero row11439Orientation.signs 0 box11439_12_gram90_left

private def box11439_12_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_12_gram90_left 0 0 3 5 (-48848150586233) false).map Grid.toRows)
private def box11439_12_gram91_left : Option (Grid 12) := box11439_12_gram91_leftRows.map Grid.ofRows
private theorem box11439_12_gram91_left_eq : splitChild? row11439Orientation.signs box11439_12_gram90_left 0 0 3 5 (-48848150586233) false = box11439_12_gram91_left := by decide +kernel

private def box11439_12_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_12_gram90_left 0 0 3 5 (-48848150586233) true).map Grid.toRows)
private def box11439_12_gram91_right : Option (Grid 12) := box11439_12_gram91_rightRows.map Grid.ofRows
private theorem box11439_12_gram91_right_eq : splitChild? row11439Orientation.signs box11439_12_gram90_left 0 0 3 5 (-48848150586233) true = box11439_12_gram91_right := by decide +kernel

private def box11439_12_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_12_gram91_left.bind (run row11439Orientation.signs 6 0xa073708387a385a3a7537053))).map Grid.toRows)
private def box11439_12_gram92_run0 : Option (Grid 12) := box11439_12_gram92_run0Rows.map Grid.ofRows
private theorem box11439_12_gram92_run0_eq : (box11439_12_gram91_left.bind (run row11439Orientation.signs 6 0xa073708387a385a3a7537053)) = box11439_12_gram92_run0 := by decide +kernel

private theorem box11439_12_gram92_run : box11439_12_gram91_left.bind (run row11439Orientation.signs 6 0xa073708387a385a3a7537053) = box11439_12_gram92_run0 :=
  box11439_12_gram92_run0_eq

private def box11439_12_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_12_gram92_run0 0 0 0 5 (91936278800453) false).map Grid.toRows)
private def box11439_12_gram92_left : Option (Grid 12) := box11439_12_gram92_leftRows.map Grid.ofRows
private theorem box11439_12_gram92_left_eq : splitChild? row11439Orientation.signs box11439_12_gram92_run0 0 0 0 5 (91936278800453) false = box11439_12_gram92_left := by decide +kernel

private def box11439_12_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_12_gram92_run0 0 0 0 5 (91936278800453) true).map Grid.toRows)
private def box11439_12_gram92_right : Option (Grid 12) := box11439_12_gram92_rightRows.map Grid.ofRows
private theorem box11439_12_gram92_right_eq : splitChild? row11439Orientation.signs box11439_12_gram92_run0 0 0 0 5 (91936278800453) true = box11439_12_gram92_right := by decide +kernel

private def box11439_12_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_12_gram92_left.bind (run row11439Orientation.signs 9 0xa052a27121303210a183a053815021505130))).map Grid.toRows)
private def box11439_12_gram93_run0 : Option (Grid 12) := box11439_12_gram93_run0Rows.map Grid.ofRows
private theorem box11439_12_gram93_run0_eq : (box11439_12_gram92_left.bind (run row11439Orientation.signs 9 0xa052a27121303210a183a053815021505130)) = box11439_12_gram93_run0 := by decide +kernel

private theorem box11439_12_gram93_run : box11439_12_gram92_left.bind (run row11439Orientation.signs 9 0xa052a27121303210a183a053815021505130) = box11439_12_gram93_run0 :=
  box11439_12_gram93_run0_eq

def box11439_12_gram93 : Tree 12 := .close 9 0xa052a27121303210a183a053815021505130
private theorem box11439_12_gram93_checked : box11439_12_gram93.checkToFrom row11439Orientation.signs (fun _ => false) box11439_12_gram92_left = true :=
  Tree.checkToFrom_close_eq box11439_12_gram93_run (by decide +kernel)

private def box11439_12_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_12_gram92_right.bind (run row11439Orientation.signs 13 0xa053a352a052a271325021303210a183a0737053815021505130))).map Grid.toRows)
private def box11439_12_gram94_run0 : Option (Grid 12) := box11439_12_gram94_run0Rows.map Grid.ofRows
private theorem box11439_12_gram94_run0_eq : (box11439_12_gram92_right.bind (run row11439Orientation.signs 13 0xa053a352a052a271325021303210a183a0737053815021505130)) = box11439_12_gram94_run0 := by decide +kernel

private theorem box11439_12_gram94_run : box11439_12_gram92_right.bind (run row11439Orientation.signs 13 0xa053a352a052a271325021303210a183a0737053815021505130) = box11439_12_gram94_run0 :=
  box11439_12_gram94_run0_eq

def box11439_12_gram94 : Tree 12 := .close 13 0xa053a352a052a271325021303210a183a0737053815021505130
private theorem box11439_12_gram94_checked : box11439_12_gram94.checkToFrom row11439Orientation.signs (fun _ => false) box11439_12_gram92_right = true :=
  Tree.checkToFrom_close_eq box11439_12_gram94_run (by decide +kernel)

def box11439_12_gram92 : Tree 12 := .split 6 0xa073708387a385a3a7537053 0 5 (91936278800453) box11439_12_gram93 box11439_12_gram94
private theorem box11439_12_gram92_checked : box11439_12_gram92.checkToFrom row11439Orientation.signs (fun _ => false) box11439_12_gram91_left = true :=
  Tree.checkToFrom_split_eq box11439_12_gram92_run box11439_12_gram92_left_eq box11439_12_gram92_right_eq box11439_12_gram93_checked box11439_12_gram94_checked

private def box11439_12_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_12_gram91_right.bind (run row11439Orientation.signs 7 0x312032a5a27676a5a75321505130))).map Grid.toRows)
private def box11439_12_gram95_run0 : Option (Grid 12) := box11439_12_gram95_run0Rows.map Grid.ofRows
private theorem box11439_12_gram95_run0_eq : (box11439_12_gram91_right.bind (run row11439Orientation.signs 7 0x312032a5a27676a5a75321505130)) = box11439_12_gram95_run0 := by decide +kernel

private theorem box11439_12_gram95_run : box11439_12_gram91_right.bind (run row11439Orientation.signs 7 0x312032a5a27676a5a75321505130) = box11439_12_gram95_run0 :=
  box11439_12_gram95_run0_eq

def box11439_12_gram95 : Tree 12 := .close 7 0x312032a5a27676a5a75321505130
private theorem box11439_12_gram95_checked : box11439_12_gram95.checkToFrom row11439Orientation.signs (fun _ => false) box11439_12_gram91_right = true :=
  Tree.checkToFrom_close_eq box11439_12_gram95_run (by decide +kernel)

def box11439_12_gram91 : Tree 12 := .split 0 0x0 3 5 (-48848150586233) box11439_12_gram92 box11439_12_gram95
private theorem box11439_12_gram91_checked : box11439_12_gram91.checkToFrom row11439Orientation.signs (fun _ => false) box11439_12_gram90_left = true :=
  Tree.checkToFrom_split_eq box11439_12_gram91_run box11439_12_gram91_left_eq box11439_12_gram91_right_eq box11439_12_gram92_checked box11439_12_gram95_checked

private theorem box11439_12_gram96_run : box11439_12_gram90_right.bind (run row11439Orientation.signs 0 0x0) = box11439_12_gram90_right :=
  run_from_zero row11439Orientation.signs 0 box11439_12_gram90_right

private def box11439_12_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_12_gram90_right 0 0 3 5 (-48848150586233) false).map Grid.toRows)
private def box11439_12_gram96_left : Option (Grid 12) := box11439_12_gram96_leftRows.map Grid.ofRows
private theorem box11439_12_gram96_left_eq : splitChild? row11439Orientation.signs box11439_12_gram90_right 0 0 3 5 (-48848150586233) false = box11439_12_gram96_left := by decide +kernel

private def box11439_12_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_12_gram90_right 0 0 3 5 (-48848150586233) true).map Grid.toRows)
private def box11439_12_gram96_right : Option (Grid 12) := box11439_12_gram96_rightRows.map Grid.ofRows
private theorem box11439_12_gram96_right_eq : splitChild? row11439Orientation.signs box11439_12_gram90_right 0 0 3 5 (-48848150586233) true = box11439_12_gram96_right := by decide +kernel

private def box11439_12_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_12_gram96_left.bind (run row11439Orientation.signs 8 0xa07370a570838753a052a27585a3a753))).map Grid.toRows)
private def box11439_12_gram97_run0 : Option (Grid 12) := box11439_12_gram97_run0Rows.map Grid.ofRows
private theorem box11439_12_gram97_run0_eq : (box11439_12_gram96_left.bind (run row11439Orientation.signs 8 0xa07370a570838753a052a27585a3a753)) = box11439_12_gram97_run0 := by decide +kernel

private theorem box11439_12_gram97_run : box11439_12_gram96_left.bind (run row11439Orientation.signs 8 0xa07370a570838753a052a27585a3a753) = box11439_12_gram97_run0 :=
  box11439_12_gram97_run0_eq

private def box11439_12_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_12_gram97_run0 0 0 0 5 (91936278800453) false).map Grid.toRows)
private def box11439_12_gram97_left : Option (Grid 12) := box11439_12_gram97_leftRows.map Grid.ofRows
private theorem box11439_12_gram97_left_eq : splitChild? row11439Orientation.signs box11439_12_gram97_run0 0 0 0 5 (91936278800453) false = box11439_12_gram97_left := by decide +kernel

private def box11439_12_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_12_gram97_run0 0 0 0 5 (91936278800453) true).map Grid.toRows)
private def box11439_12_gram97_right : Option (Grid 12) := box11439_12_gram97_rightRows.map Grid.ofRows
private theorem box11439_12_gram97_right_eq : splitChild? row11439Orientation.signs box11439_12_gram97_run0 0 0 0 5 (91936278800453) true = box11439_12_gram97_right := by decide +kernel

private def box11439_12_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_12_gram97_left.bind (run row11439Orientation.signs 2 0x50a3a053))).map Grid.toRows)
private def box11439_12_gram98_run0 : Option (Grid 12) := box11439_12_gram98_run0Rows.map Grid.ofRows
private theorem box11439_12_gram98_run0_eq : (box11439_12_gram97_left.bind (run row11439Orientation.signs 2 0x50a3a053)) = box11439_12_gram98_run0 := by decide +kernel

private theorem box11439_12_gram98_run : box11439_12_gram97_left.bind (run row11439Orientation.signs 2 0x50a3a053) = box11439_12_gram98_run0 :=
  box11439_12_gram98_run0_eq

def box11439_12_gram98 : Tree 12 := .close 2 0x50a3a053
private theorem box11439_12_gram98_checked : box11439_12_gram98.checkToFrom row11439Orientation.signs (fun _ => false) box11439_12_gram97_left = true :=
  Tree.checkToFrom_close_eq box11439_12_gram98_run (by decide +kernel)

private def box11439_12_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_12_gram97_right.bind (run row11439Orientation.signs 9 0xa081a1708170a13070a3a183a05281505130))).map Grid.toRows)
private def box11439_12_gram99_run0 : Option (Grid 12) := box11439_12_gram99_run0Rows.map Grid.ofRows
private theorem box11439_12_gram99_run0_eq : (box11439_12_gram97_right.bind (run row11439Orientation.signs 9 0xa081a1708170a13070a3a183a05281505130)) = box11439_12_gram99_run0 := by decide +kernel

private theorem box11439_12_gram99_run : box11439_12_gram97_right.bind (run row11439Orientation.signs 9 0xa081a1708170a13070a3a183a05281505130) = box11439_12_gram99_run0 :=
  box11439_12_gram99_run0_eq

def box11439_12_gram99 : Tree 12 := .close 9 0xa081a1708170a13070a3a183a05281505130
private theorem box11439_12_gram99_checked : box11439_12_gram99.checkToFrom row11439Orientation.signs (fun _ => false) box11439_12_gram97_right = true :=
  Tree.checkToFrom_close_eq box11439_12_gram99_run (by decide +kernel)

def box11439_12_gram97 : Tree 12 := .split 8 0xa07370a570838753a052a27585a3a753 0 5 (91936278800453) box11439_12_gram98 box11439_12_gram99
private theorem box11439_12_gram97_checked : box11439_12_gram97.checkToFrom row11439Orientation.signs (fun _ => false) box11439_12_gram96_left = true :=
  Tree.checkToFrom_split_eq box11439_12_gram97_run box11439_12_gram97_left_eq box11439_12_gram97_right_eq box11439_12_gram98_checked box11439_12_gram99_checked

private def box11439_12_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_12_gram96_right.bind (run row11439Orientation.signs 7 0x312032a5a27676a5a75321505130))).map Grid.toRows)
private def box11439_12_gram100_run0 : Option (Grid 12) := box11439_12_gram100_run0Rows.map Grid.ofRows
private theorem box11439_12_gram100_run0_eq : (box11439_12_gram96_right.bind (run row11439Orientation.signs 7 0x312032a5a27676a5a75321505130)) = box11439_12_gram100_run0 := by decide +kernel

private theorem box11439_12_gram100_run : box11439_12_gram96_right.bind (run row11439Orientation.signs 7 0x312032a5a27676a5a75321505130) = box11439_12_gram100_run0 :=
  box11439_12_gram100_run0_eq

def box11439_12_gram100 : Tree 12 := .close 7 0x312032a5a27676a5a75321505130
private theorem box11439_12_gram100_checked : box11439_12_gram100.checkToFrom row11439Orientation.signs (fun _ => false) box11439_12_gram96_right = true :=
  Tree.checkToFrom_close_eq box11439_12_gram100_run (by decide +kernel)

def box11439_12_gram96 : Tree 12 := .split 0 0x0 3 5 (-48848150586233) box11439_12_gram97 box11439_12_gram100
private theorem box11439_12_gram96_checked : box11439_12_gram96.checkToFrom row11439Orientation.signs (fun _ => false) box11439_12_gram90_right = true :=
  Tree.checkToFrom_split_eq box11439_12_gram96_run box11439_12_gram96_left_eq box11439_12_gram96_right_eq box11439_12_gram97_checked box11439_12_gram100_checked

def box11439_12_gram90 : Tree 12 := .split 0 0x0 3 10 (-94839057151027) box11439_12_gram91 box11439_12_gram96
private theorem box11439_12_gram90_checked : box11439_12_gram90.checkToFrom row11439Orientation.signs (fun _ => false) box11439_12_gram88_right = true :=
  Tree.checkToFrom_split_eq box11439_12_gram90_run box11439_12_gram90_left_eq box11439_12_gram90_right_eq box11439_12_gram91_checked box11439_12_gram96_checked

def box11439_12_gram88 : Tree 12 := .split 0 0x0 0 5 (70153573028455) box11439_12_gram89 box11439_12_gram90
private theorem box11439_12_gram88_checked : box11439_12_gram88.checkToFrom row11439Orientation.signs (fun _ => false) box11439_12_gram80_right = true :=
  Tree.checkToFrom_split_eq box11439_12_gram88_run box11439_12_gram88_left_eq box11439_12_gram88_right_eq box11439_12_gram89_checked box11439_12_gram90_checked

def box11439_12_gram80 : Tree 12 := .split 0 0x0 3 5 (-71108139688007) box11439_12_gram81 box11439_12_gram88
private theorem box11439_12_gram80_checked : box11439_12_gram80.checkToFrom row11439Orientation.signs (fun _ => false) box11439_12_gram79_left = true :=
  Tree.checkToFrom_split_eq box11439_12_gram80_run box11439_12_gram80_left_eq box11439_12_gram80_right_eq box11439_12_gram81_checked box11439_12_gram88_checked

private def box11439_12_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_12_gram79_right.bind (run row11439Orientation.signs 1 0xa083))).map Grid.toRows)
private def box11439_12_gram101_run0 : Option (Grid 12) := box11439_12_gram101_run0Rows.map Grid.ofRows
private theorem box11439_12_gram101_run0_eq : (box11439_12_gram79_right.bind (run row11439Orientation.signs 1 0xa083)) = box11439_12_gram101_run0 := by decide +kernel

private theorem box11439_12_gram101_run : box11439_12_gram79_right.bind (run row11439Orientation.signs 1 0xa083) = box11439_12_gram101_run0 :=
  box11439_12_gram101_run0_eq

private def box11439_12_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_12_gram101_run0 0 0 3 5 (-71108139688007) false).map Grid.toRows)
private def box11439_12_gram101_left : Option (Grid 12) := box11439_12_gram101_leftRows.map Grid.ofRows
private theorem box11439_12_gram101_left_eq : splitChild? row11439Orientation.signs box11439_12_gram101_run0 0 0 3 5 (-71108139688007) false = box11439_12_gram101_left := by decide +kernel

private def box11439_12_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_12_gram101_run0 0 0 3 5 (-71108139688007) true).map Grid.toRows)
private def box11439_12_gram101_right : Option (Grid 12) := box11439_12_gram101_rightRows.map Grid.ofRows
private theorem box11439_12_gram101_right_eq : splitChild? row11439Orientation.signs box11439_12_gram101_run0 0 0 3 5 (-71108139688007) true = box11439_12_gram101_right := by decide +kernel

private def box11439_12_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_12_gram101_left.bind (run row11439Orientation.signs 4 0x403143a5a275a753))).map Grid.toRows)
private def box11439_12_gram102_run0 : Option (Grid 12) := box11439_12_gram102_run0Rows.map Grid.ofRows
private theorem box11439_12_gram102_run0_eq : (box11439_12_gram101_left.bind (run row11439Orientation.signs 4 0x403143a5a275a753)) = box11439_12_gram102_run0 := by decide +kernel

private theorem box11439_12_gram102_run : box11439_12_gram101_left.bind (run row11439Orientation.signs 4 0x403143a5a275a753) = box11439_12_gram102_run0 :=
  box11439_12_gram102_run0_eq

private def box11439_12_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_12_gram102_run0 0 0 0 5 (70153573028455) false).map Grid.toRows)
private def box11439_12_gram102_left : Option (Grid 12) := box11439_12_gram102_leftRows.map Grid.ofRows
private theorem box11439_12_gram102_left_eq : splitChild? row11439Orientation.signs box11439_12_gram102_run0 0 0 0 5 (70153573028455) false = box11439_12_gram102_left := by decide +kernel

private def box11439_12_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_12_gram102_run0 0 0 0 5 (70153573028455) true).map Grid.toRows)
private def box11439_12_gram102_right : Option (Grid 12) := box11439_12_gram102_rightRows.map Grid.ofRows
private theorem box11439_12_gram102_right_eq : splitChild? row11439Orientation.signs box11439_12_gram102_run0 0 0 0 5 (70153573028455) true = box11439_12_gram102_right := by decide +kernel

private def box11439_12_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_12_gram102_left.bind (run row11439Orientation.signs 5 0x312032a5a24332102150))).map Grid.toRows)
private def box11439_12_gram103_run0 : Option (Grid 12) := box11439_12_gram103_run0Rows.map Grid.ofRows
private theorem box11439_12_gram103_run0_eq : (box11439_12_gram102_left.bind (run row11439Orientation.signs 5 0x312032a5a24332102150)) = box11439_12_gram103_run0 := by decide +kernel

private theorem box11439_12_gram103_run : box11439_12_gram102_left.bind (run row11439Orientation.signs 5 0x312032a5a24332102150) = box11439_12_gram103_run0 :=
  box11439_12_gram103_run0_eq

def box11439_12_gram103 : Tree 12 := .close 5 0x312032a5a24332102150
private theorem box11439_12_gram103_checked : box11439_12_gram103.checkToFrom row11439Orientation.signs (fun _ => false) box11439_12_gram102_left = true :=
  Tree.checkToFrom_close_eq box11439_12_gram103_run (by decide +kernel)

private def box11439_12_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_12_gram102_right.bind (run row11439Orientation.signs 3 0xa43040a3a052))).map Grid.toRows)
private def box11439_12_gram104_run0 : Option (Grid 12) := box11439_12_gram104_run0Rows.map Grid.ofRows
private theorem box11439_12_gram104_run0_eq : (box11439_12_gram102_right.bind (run row11439Orientation.signs 3 0xa43040a3a052)) = box11439_12_gram104_run0 := by decide +kernel

private theorem box11439_12_gram104_run : box11439_12_gram102_right.bind (run row11439Orientation.signs 3 0xa43040a3a052) = box11439_12_gram104_run0 :=
  box11439_12_gram104_run0_eq

def box11439_12_gram104 : Tree 12 := .close 3 0xa43040a3a052
private theorem box11439_12_gram104_checked : box11439_12_gram104.checkToFrom row11439Orientation.signs (fun _ => false) box11439_12_gram102_right = true :=
  Tree.checkToFrom_close_eq box11439_12_gram104_run (by decide +kernel)

def box11439_12_gram102 : Tree 12 := .split 4 0x403143a5a275a753 0 5 (70153573028455) box11439_12_gram103 box11439_12_gram104
private theorem box11439_12_gram102_checked : box11439_12_gram102.checkToFrom row11439Orientation.signs (fun _ => false) box11439_12_gram101_left = true :=
  Tree.checkToFrom_split_eq box11439_12_gram102_run box11439_12_gram102_left_eq box11439_12_gram102_right_eq box11439_12_gram103_checked box11439_12_gram104_checked

private theorem box11439_12_gram105_run : box11439_12_gram101_right.bind (run row11439Orientation.signs 0 0x0) = box11439_12_gram101_right :=
  run_from_zero row11439Orientation.signs 0 box11439_12_gram101_right

private def box11439_12_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_12_gram101_right 0 0 0 5 (70153573028455) false).map Grid.toRows)
private def box11439_12_gram105_left : Option (Grid 12) := box11439_12_gram105_leftRows.map Grid.ofRows
private theorem box11439_12_gram105_left_eq : splitChild? row11439Orientation.signs box11439_12_gram101_right 0 0 0 5 (70153573028455) false = box11439_12_gram105_left := by decide +kernel

private def box11439_12_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_12_gram101_right 0 0 0 5 (70153573028455) true).map Grid.toRows)
private def box11439_12_gram105_right : Option (Grid 12) := box11439_12_gram105_rightRows.map Grid.ofRows
private theorem box11439_12_gram105_right_eq : splitChild? row11439Orientation.signs box11439_12_gram101_right 0 0 0 5 (70153573028455) true = box11439_12_gram105_right := by decide +kernel

private def box11439_12_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_12_gram105_left.bind (run row11439Orientation.signs 3 0x312021505130))).map Grid.toRows)
private def box11439_12_gram106_run0 : Option (Grid 12) := box11439_12_gram106_run0Rows.map Grid.ofRows
private theorem box11439_12_gram106_run0_eq : (box11439_12_gram105_left.bind (run row11439Orientation.signs 3 0x312021505130)) = box11439_12_gram106_run0 := by decide +kernel

private theorem box11439_12_gram106_run : box11439_12_gram105_left.bind (run row11439Orientation.signs 3 0x312021505130) = box11439_12_gram106_run0 :=
  box11439_12_gram106_run0_eq

def box11439_12_gram106 : Tree 12 := .close 3 0x312021505130
private theorem box11439_12_gram106_checked : box11439_12_gram106.checkToFrom row11439Orientation.signs (fun _ => false) box11439_12_gram105_left = true :=
  Tree.checkToFrom_close_eq box11439_12_gram106_run (by decide +kernel)

private theorem box11439_12_gram107_run : box11439_12_gram105_right.bind (run row11439Orientation.signs 0 0x0) = box11439_12_gram105_right :=
  run_from_zero row11439Orientation.signs 0 box11439_12_gram105_right

private def box11439_12_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_12_gram105_right 0 0 3 10 (-49338460039981) false).map Grid.toRows)
private def box11439_12_gram107_left : Option (Grid 12) := box11439_12_gram107_leftRows.map Grid.ofRows
private theorem box11439_12_gram107_left_eq : splitChild? row11439Orientation.signs box11439_12_gram105_right 0 0 3 10 (-49338460039981) false = box11439_12_gram107_left := by decide +kernel

private def box11439_12_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_12_gram105_right 0 0 3 10 (-49338460039981) true).map Grid.toRows)
private def box11439_12_gram107_right : Option (Grid 12) := box11439_12_gram107_rightRows.map Grid.ofRows
private theorem box11439_12_gram107_right_eq : splitChild? row11439Orientation.signs box11439_12_gram105_right 0 0 3 10 (-49338460039981) true = box11439_12_gram107_right := by decide +kernel

private theorem box11439_12_gram108_run : box11439_12_gram107_left.bind (run row11439Orientation.signs 0 0x0) = box11439_12_gram107_left :=
  run_from_zero row11439Orientation.signs 0 box11439_12_gram107_left

private def box11439_12_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_12_gram107_left 0 0 3 5 (-48848150586233) false).map Grid.toRows)
private def box11439_12_gram108_left : Option (Grid 12) := box11439_12_gram108_leftRows.map Grid.ofRows
private theorem box11439_12_gram108_left_eq : splitChild? row11439Orientation.signs box11439_12_gram107_left 0 0 3 5 (-48848150586233) false = box11439_12_gram108_left := by decide +kernel

private def box11439_12_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_12_gram107_left 0 0 3 5 (-48848150586233) true).map Grid.toRows)
private def box11439_12_gram108_right : Option (Grid 12) := box11439_12_gram108_rightRows.map Grid.ofRows
private theorem box11439_12_gram108_right_eq : splitChild? row11439Orientation.signs box11439_12_gram107_left 0 0 3 5 (-48848150586233) true = box11439_12_gram108_right := by decide +kernel

private def box11439_12_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_12_gram108_left.bind (run row11439Orientation.signs 8 0x50323241213043a532a5a275a7534253))).map Grid.toRows)
private def box11439_12_gram109_run0 : Option (Grid 12) := box11439_12_gram109_run0Rows.map Grid.ofRows
private theorem box11439_12_gram109_run0_eq : (box11439_12_gram108_left.bind (run row11439Orientation.signs 8 0x50323241213043a532a5a275a7534253)) = box11439_12_gram109_run0 := by decide +kernel

private theorem box11439_12_gram109_run : box11439_12_gram108_left.bind (run row11439Orientation.signs 8 0x50323241213043a532a5a275a7534253) = box11439_12_gram109_run0 :=
  box11439_12_gram109_run0_eq

def box11439_12_gram109 : Tree 12 := .close 8 0x50323241213043a532a5a275a7534253
private theorem box11439_12_gram109_checked : box11439_12_gram109.checkToFrom row11439Orientation.signs (fun _ => false) box11439_12_gram108_left = true :=
  Tree.checkToFrom_close_eq box11439_12_gram109_run (by decide +kernel)

private def box11439_12_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_12_gram108_right.bind (run row11439Orientation.signs 6 0xa273a2533210a75321505130))).map Grid.toRows)
private def box11439_12_gram110_run0 : Option (Grid 12) := box11439_12_gram110_run0Rows.map Grid.ofRows
private theorem box11439_12_gram110_run0_eq : (box11439_12_gram108_right.bind (run row11439Orientation.signs 6 0xa273a2533210a75321505130)) = box11439_12_gram110_run0 := by decide +kernel

private theorem box11439_12_gram110_run : box11439_12_gram108_right.bind (run row11439Orientation.signs 6 0xa273a2533210a75321505130) = box11439_12_gram110_run0 :=
  box11439_12_gram110_run0_eq

def box11439_12_gram110 : Tree 12 := .close 6 0xa273a2533210a75321505130
private theorem box11439_12_gram110_checked : box11439_12_gram110.checkToFrom row11439Orientation.signs (fun _ => false) box11439_12_gram108_right = true :=
  Tree.checkToFrom_close_eq box11439_12_gram110_run (by decide +kernel)

def box11439_12_gram108 : Tree 12 := .split 0 0x0 3 5 (-48848150586233) box11439_12_gram109 box11439_12_gram110
private theorem box11439_12_gram108_checked : box11439_12_gram108.checkToFrom row11439Orientation.signs (fun _ => false) box11439_12_gram107_left = true :=
  Tree.checkToFrom_split_eq box11439_12_gram108_run box11439_12_gram108_left_eq box11439_12_gram108_right_eq box11439_12_gram109_checked box11439_12_gram110_checked

private def box11439_12_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_12_gram107_right.bind (run row11439Orientation.signs 1 0x43a5))).map Grid.toRows)
private def box11439_12_gram111_run0 : Option (Grid 12) := box11439_12_gram111_run0Rows.map Grid.ofRows
private theorem box11439_12_gram111_run0_eq : (box11439_12_gram107_right.bind (run row11439Orientation.signs 1 0x43a5)) = box11439_12_gram111_run0 := by decide +kernel

private theorem box11439_12_gram111_run : box11439_12_gram107_right.bind (run row11439Orientation.signs 1 0x43a5) = box11439_12_gram111_run0 :=
  box11439_12_gram111_run0_eq

private def box11439_12_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_12_gram111_run0 0 0 3 5 (-48848150586233) false).map Grid.toRows)
private def box11439_12_gram111_left : Option (Grid 12) := box11439_12_gram111_leftRows.map Grid.ofRows
private theorem box11439_12_gram111_left_eq : splitChild? row11439Orientation.signs box11439_12_gram111_run0 0 0 3 5 (-48848150586233) false = box11439_12_gram111_left := by decide +kernel

private def box11439_12_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_12_gram111_run0 0 0 3 5 (-48848150586233) true).map Grid.toRows)
private def box11439_12_gram111_right : Option (Grid 12) := box11439_12_gram111_rightRows.map Grid.ofRows
private theorem box11439_12_gram111_right_eq : splitChild? row11439Orientation.signs box11439_12_gram111_run0 0 0 3 5 (-48848150586233) true = box11439_12_gram111_right := by decide +kernel

private def box11439_12_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_12_gram111_left.bind (run row11439Orientation.signs 5 0x3241213032a5a275a753))).map Grid.toRows)
private def box11439_12_gram112_run0 : Option (Grid 12) := box11439_12_gram112_run0Rows.map Grid.ofRows
private theorem box11439_12_gram112_run0_eq : (box11439_12_gram111_left.bind (run row11439Orientation.signs 5 0x3241213032a5a275a753)) = box11439_12_gram112_run0 := by decide +kernel

private theorem box11439_12_gram112_run : box11439_12_gram111_left.bind (run row11439Orientation.signs 5 0x3241213032a5a275a753) = box11439_12_gram112_run0 :=
  box11439_12_gram112_run0_eq

def box11439_12_gram112 : Tree 12 := .close 5 0x3241213032a5a275a753
private theorem box11439_12_gram112_checked : box11439_12_gram112.checkToFrom row11439Orientation.signs (fun _ => false) box11439_12_gram111_left = true :=
  Tree.checkToFrom_close_eq box11439_12_gram112_run (by decide +kernel)

private def box11439_12_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_12_gram111_right.bind (run row11439Orientation.signs 5 0xa253a243321021505130))).map Grid.toRows)
private def box11439_12_gram113_run0 : Option (Grid 12) := box11439_12_gram113_run0Rows.map Grid.ofRows
private theorem box11439_12_gram113_run0_eq : (box11439_12_gram111_right.bind (run row11439Orientation.signs 5 0xa253a243321021505130)) = box11439_12_gram113_run0 := by decide +kernel

private theorem box11439_12_gram113_run : box11439_12_gram111_right.bind (run row11439Orientation.signs 5 0xa253a243321021505130) = box11439_12_gram113_run0 :=
  box11439_12_gram113_run0_eq

def box11439_12_gram113 : Tree 12 := .close 5 0xa253a243321021505130
private theorem box11439_12_gram113_checked : box11439_12_gram113.checkToFrom row11439Orientation.signs (fun _ => false) box11439_12_gram111_right = true :=
  Tree.checkToFrom_close_eq box11439_12_gram113_run (by decide +kernel)

def box11439_12_gram111 : Tree 12 := .split 1 0x43a5 3 5 (-48848150586233) box11439_12_gram112 box11439_12_gram113
private theorem box11439_12_gram111_checked : box11439_12_gram111.checkToFrom row11439Orientation.signs (fun _ => false) box11439_12_gram107_right = true :=
  Tree.checkToFrom_split_eq box11439_12_gram111_run box11439_12_gram111_left_eq box11439_12_gram111_right_eq box11439_12_gram112_checked box11439_12_gram113_checked

def box11439_12_gram107 : Tree 12 := .split 0 0x0 3 10 (-49338460039981) box11439_12_gram108 box11439_12_gram111
private theorem box11439_12_gram107_checked : box11439_12_gram107.checkToFrom row11439Orientation.signs (fun _ => false) box11439_12_gram105_right = true :=
  Tree.checkToFrom_split_eq box11439_12_gram107_run box11439_12_gram107_left_eq box11439_12_gram107_right_eq box11439_12_gram108_checked box11439_12_gram111_checked

def box11439_12_gram105 : Tree 12 := .split 0 0x0 0 5 (70153573028455) box11439_12_gram106 box11439_12_gram107
private theorem box11439_12_gram105_checked : box11439_12_gram105.checkToFrom row11439Orientation.signs (fun _ => false) box11439_12_gram101_right = true :=
  Tree.checkToFrom_split_eq box11439_12_gram105_run box11439_12_gram105_left_eq box11439_12_gram105_right_eq box11439_12_gram106_checked box11439_12_gram107_checked

def box11439_12_gram101 : Tree 12 := .split 1 0xa083 3 5 (-71108139688007) box11439_12_gram102 box11439_12_gram105
private theorem box11439_12_gram101_checked : box11439_12_gram101.checkToFrom row11439Orientation.signs (fun _ => false) box11439_12_gram79_right = true :=
  Tree.checkToFrom_split_eq box11439_12_gram101_run box11439_12_gram101_left_eq box11439_12_gram101_right_eq box11439_12_gram102_checked box11439_12_gram105_checked

def box11439_12_gram79 : Tree 12 := .split 0 0x0 3 10 (-72088758595504) box11439_12_gram80 box11439_12_gram101
private theorem box11439_12_gram79_checked : box11439_12_gram79.checkToFrom row11439Orientation.signs (fun _ => false) box11439_12_gram78_left = true :=
  Tree.checkToFrom_split_eq box11439_12_gram79_run box11439_12_gram79_left_eq box11439_12_gram79_right_eq box11439_12_gram80_checked box11439_12_gram101_checked

private def box11439_12_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_12_gram78_right.bind (run row11439Orientation.signs 5 0x40314310403143104053))).map Grid.toRows)
private def box11439_12_gram114_run0 : Option (Grid 12) := box11439_12_gram114_run0Rows.map Grid.ofRows
private theorem box11439_12_gram114_run0_eq : (box11439_12_gram78_right.bind (run row11439Orientation.signs 5 0x40314310403143104053)) = box11439_12_gram114_run0 := by decide +kernel

private theorem box11439_12_gram114_run : box11439_12_gram78_right.bind (run row11439Orientation.signs 5 0x40314310403143104053) = box11439_12_gram114_run0 :=
  box11439_12_gram114_run0_eq

private def box11439_12_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_12_gram114_run0 0 0 3 10 (-72088758595504) false).map Grid.toRows)
private def box11439_12_gram114_left : Option (Grid 12) := box11439_12_gram114_leftRows.map Grid.ofRows
private theorem box11439_12_gram114_left_eq : splitChild? row11439Orientation.signs box11439_12_gram114_run0 0 0 3 10 (-72088758595504) false = box11439_12_gram114_left := by decide +kernel

private def box11439_12_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_12_gram114_run0 0 0 3 10 (-72088758595504) true).map Grid.toRows)
private def box11439_12_gram114_right : Option (Grid 12) := box11439_12_gram114_rightRows.map Grid.ofRows
private theorem box11439_12_gram114_right_eq : splitChild? row11439Orientation.signs box11439_12_gram114_run0 0 0 3 10 (-72088758595504) true = box11439_12_gram114_right := by decide +kernel

private theorem box11439_12_gram115_run : box11439_12_gram114_left.bind (run row11439Orientation.signs 0 0x0) = box11439_12_gram114_left :=
  run_from_zero row11439Orientation.signs 0 box11439_12_gram114_left

private def box11439_12_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_12_gram114_left 0 0 3 5 (-71108139688007) false).map Grid.toRows)
private def box11439_12_gram115_left : Option (Grid 12) := box11439_12_gram115_leftRows.map Grid.ofRows
private theorem box11439_12_gram115_left_eq : splitChild? row11439Orientation.signs box11439_12_gram114_left 0 0 3 5 (-71108139688007) false = box11439_12_gram115_left := by decide +kernel

private def box11439_12_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_12_gram114_left 0 0 3 5 (-71108139688007) true).map Grid.toRows)
private def box11439_12_gram115_right : Option (Grid 12) := box11439_12_gram115_rightRows.map Grid.ofRows
private theorem box11439_12_gram115_right_eq : splitChild? row11439Orientation.signs box11439_12_gram114_left 0 0 3 5 (-71108139688007) true = box11439_12_gram115_right := by decide +kernel

private def box11439_12_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_12_gram115_left.bind (run row11439Orientation.signs 2 0x30414053))).map Grid.toRows)
private def box11439_12_gram116_run0 : Option (Grid 12) := box11439_12_gram116_run0Rows.map Grid.ofRows
private theorem box11439_12_gram116_run0_eq : (box11439_12_gram115_left.bind (run row11439Orientation.signs 2 0x30414053)) = box11439_12_gram116_run0 := by decide +kernel

private theorem box11439_12_gram116_run : box11439_12_gram115_left.bind (run row11439Orientation.signs 2 0x30414053) = box11439_12_gram116_run0 :=
  box11439_12_gram116_run0_eq

def box11439_12_gram116 : Tree 12 := .close 2 0x30414053
private theorem box11439_12_gram116_checked : box11439_12_gram116.checkToFrom row11439Orientation.signs (fun _ => false) box11439_12_gram115_left = true :=
  Tree.checkToFrom_close_eq box11439_12_gram116_run (by decide +kernel)

private theorem box11439_12_gram117_run : box11439_12_gram115_right.bind (run row11439Orientation.signs 0 0x0) = box11439_12_gram115_right :=
  run_from_zero row11439Orientation.signs 0 box11439_12_gram115_right

private def box11439_12_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_12_gram115_right 0 0 0 5 (157284396116449) false).map Grid.toRows)
private def box11439_12_gram117_left : Option (Grid 12) := box11439_12_gram117_leftRows.map Grid.ofRows
private theorem box11439_12_gram117_left_eq : splitChild? row11439Orientation.signs box11439_12_gram115_right 0 0 0 5 (157284396116449) false = box11439_12_gram117_left := by decide +kernel

private def box11439_12_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_12_gram115_right 0 0 0 5 (157284396116449) true).map Grid.toRows)
private def box11439_12_gram117_right : Option (Grid 12) := box11439_12_gram117_rightRows.map Grid.ofRows
private theorem box11439_12_gram117_right_eq : splitChild? row11439Orientation.signs box11439_12_gram115_right 0 0 0 5 (157284396116449) true = box11439_12_gram117_right := by decide +kernel

private def box11439_12_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_12_gram117_left.bind (run row11439Orientation.signs 1 0x4250))).map Grid.toRows)
private def box11439_12_gram118_run0 : Option (Grid 12) := box11439_12_gram118_run0Rows.map Grid.ofRows
private theorem box11439_12_gram118_run0_eq : (box11439_12_gram117_left.bind (run row11439Orientation.signs 1 0x4250)) = box11439_12_gram118_run0 := by decide +kernel

private theorem box11439_12_gram118_run : box11439_12_gram117_left.bind (run row11439Orientation.signs 1 0x4250) = box11439_12_gram118_run0 :=
  box11439_12_gram118_run0_eq

private def box11439_12_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_12_gram118_run0 0 0 3 10 (-94839057151027) false).map Grid.toRows)
private def box11439_12_gram118_left : Option (Grid 12) := box11439_12_gram118_leftRows.map Grid.ofRows
private theorem box11439_12_gram118_left_eq : splitChild? row11439Orientation.signs box11439_12_gram118_run0 0 0 3 10 (-94839057151027) false = box11439_12_gram118_left := by decide +kernel

private def box11439_12_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_12_gram118_run0 0 0 3 10 (-94839057151027) true).map Grid.toRows)
private def box11439_12_gram118_right : Option (Grid 12) := box11439_12_gram118_rightRows.map Grid.ofRows
private theorem box11439_12_gram118_right_eq : splitChild? row11439Orientation.signs box11439_12_gram118_run0 0 0 3 10 (-94839057151027) true = box11439_12_gram118_right := by decide +kernel

private def box11439_12_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_12_gram118_left.bind (run row11439Orientation.signs 1 0x85a3))).map Grid.toRows)
private def box11439_12_gram119_run0 : Option (Grid 12) := box11439_12_gram119_run0Rows.map Grid.ofRows
private theorem box11439_12_gram119_run0_eq : (box11439_12_gram118_left.bind (run row11439Orientation.signs 1 0x85a3)) = box11439_12_gram119_run0 := by decide +kernel

private theorem box11439_12_gram119_run : box11439_12_gram118_left.bind (run row11439Orientation.signs 1 0x85a3) = box11439_12_gram119_run0 :=
  box11439_12_gram119_run0_eq

private def box11439_12_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_12_gram119_run0 0 0 3 5 (-48848150586233) false).map Grid.toRows)
private def box11439_12_gram119_left : Option (Grid 12) := box11439_12_gram119_leftRows.map Grid.ofRows
private theorem box11439_12_gram119_left_eq : splitChild? row11439Orientation.signs box11439_12_gram119_run0 0 0 3 5 (-48848150586233) false = box11439_12_gram119_left := by decide +kernel

private def box11439_12_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_12_gram119_run0 0 0 3 5 (-48848150586233) true).map Grid.toRows)
private def box11439_12_gram119_right : Option (Grid 12) := box11439_12_gram119_rightRows.map Grid.ofRows
private theorem box11439_12_gram119_right_eq : splitChild? row11439Orientation.signs box11439_12_gram119_run0 0 0 3 5 (-48848150586233) true = box11439_12_gram119_right := by decide +kernel

private def box11439_12_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_12_gram119_left.bind (run row11439Orientation.signs 17 0x214042302130432032a5a24340313270425043107083875342537053405340314350))).map Grid.toRows)
private def box11439_12_gram120_run0 : Option (Grid 12) := box11439_12_gram120_run0Rows.map Grid.ofRows
private theorem box11439_12_gram120_run0_eq : (box11439_12_gram119_left.bind (run row11439Orientation.signs 17 0x214042302130432032a5a24340313270425043107083875342537053405340314350)) = box11439_12_gram120_run0 := by decide +kernel

private theorem box11439_12_gram120_run : box11439_12_gram119_left.bind (run row11439Orientation.signs 17 0x214042302130432032a5a24340313270425043107083875342537053405340314350) = box11439_12_gram120_run0 :=
  box11439_12_gram120_run0_eq

def box11439_12_gram120 : Tree 12 := .close 17 0x214042302130432032a5a24340313270425043107083875342537053405340314350
private theorem box11439_12_gram120_checked : box11439_12_gram120.checkToFrom row11439Orientation.signs (fun _ => false) box11439_12_gram119_left = true :=
  Tree.checkToFrom_close_eq box11439_12_gram120_run (by decide +kernel)

private def box11439_12_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_12_gram119_right.bind (run row11439Orientation.signs 7 0x32412130432032a5a27676a5a753))).map Grid.toRows)
private def box11439_12_gram121_run0 : Option (Grid 12) := box11439_12_gram121_run0Rows.map Grid.ofRows
private theorem box11439_12_gram121_run0_eq : (box11439_12_gram119_right.bind (run row11439Orientation.signs 7 0x32412130432032a5a27676a5a753)) = box11439_12_gram121_run0 := by decide +kernel

private theorem box11439_12_gram121_run : box11439_12_gram119_right.bind (run row11439Orientation.signs 7 0x32412130432032a5a27676a5a753) = box11439_12_gram121_run0 :=
  box11439_12_gram121_run0_eq

def box11439_12_gram121 : Tree 12 := .close 7 0x32412130432032a5a27676a5a753
private theorem box11439_12_gram121_checked : box11439_12_gram121.checkToFrom row11439Orientation.signs (fun _ => false) box11439_12_gram119_right = true :=
  Tree.checkToFrom_close_eq box11439_12_gram121_run (by decide +kernel)

def box11439_12_gram119 : Tree 12 := .split 1 0x85a3 3 5 (-48848150586233) box11439_12_gram120 box11439_12_gram121
private theorem box11439_12_gram119_checked : box11439_12_gram119.checkToFrom row11439Orientation.signs (fun _ => false) box11439_12_gram118_left = true :=
  Tree.checkToFrom_split_eq box11439_12_gram119_run box11439_12_gram119_left_eq box11439_12_gram119_right_eq box11439_12_gram120_checked box11439_12_gram121_checked

private theorem box11439_12_gram122_run : box11439_12_gram118_right.bind (run row11439Orientation.signs 0 0x0) = box11439_12_gram118_right :=
  run_from_zero row11439Orientation.signs 0 box11439_12_gram118_right

private def box11439_12_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_12_gram118_right 0 0 3 5 (-48848150586233) false).map Grid.toRows)
private def box11439_12_gram122_left : Option (Grid 12) := box11439_12_gram122_leftRows.map Grid.ofRows
private theorem box11439_12_gram122_left_eq : splitChild? row11439Orientation.signs box11439_12_gram118_right 0 0 3 5 (-48848150586233) false = box11439_12_gram122_left := by decide +kernel

private def box11439_12_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_12_gram118_right 0 0 3 5 (-48848150586233) true).map Grid.toRows)
private def box11439_12_gram122_right : Option (Grid 12) := box11439_12_gram122_rightRows.map Grid.ofRows
private theorem box11439_12_gram122_right_eq : splitChild? row11439Orientation.signs box11439_12_gram118_right 0 0 3 5 (-48848150586233) true = box11439_12_gram122_right := by decide +kernel

private def box11439_12_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_12_gram122_left.bind (run row11439Orientation.signs 10 0x432032a5a2434031425032404310405340314350))).map Grid.toRows)
private def box11439_12_gram123_run0 : Option (Grid 12) := box11439_12_gram123_run0Rows.map Grid.ofRows
private theorem box11439_12_gram123_run0_eq : (box11439_12_gram122_left.bind (run row11439Orientation.signs 10 0x432032a5a2434031425032404310405340314350)) = box11439_12_gram123_run0 := by decide +kernel

private theorem box11439_12_gram123_run : box11439_12_gram122_left.bind (run row11439Orientation.signs 10 0x432032a5a2434031425032404310405340314350) = box11439_12_gram123_run0 :=
  box11439_12_gram123_run0_eq

def box11439_12_gram123 : Tree 12 := .close 10 0x432032a5a2434031425032404310405340314350
private theorem box11439_12_gram123_checked : box11439_12_gram123.checkToFrom row11439Orientation.signs (fun _ => false) box11439_12_gram122_left = true :=
  Tree.checkToFrom_close_eq box11439_12_gram123_run (by decide +kernel)

private def box11439_12_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_12_gram122_right.bind (run row11439Orientation.signs 7 0xa2533241213032a5a27676a5a753))).map Grid.toRows)
private def box11439_12_gram124_run0 : Option (Grid 12) := box11439_12_gram124_run0Rows.map Grid.ofRows
private theorem box11439_12_gram124_run0_eq : (box11439_12_gram122_right.bind (run row11439Orientation.signs 7 0xa2533241213032a5a27676a5a753)) = box11439_12_gram124_run0 := by decide +kernel

private theorem box11439_12_gram124_run : box11439_12_gram122_right.bind (run row11439Orientation.signs 7 0xa2533241213032a5a27676a5a753) = box11439_12_gram124_run0 :=
  box11439_12_gram124_run0_eq

def box11439_12_gram124 : Tree 12 := .close 7 0xa2533241213032a5a27676a5a753
private theorem box11439_12_gram124_checked : box11439_12_gram124.checkToFrom row11439Orientation.signs (fun _ => false) box11439_12_gram122_right = true :=
  Tree.checkToFrom_close_eq box11439_12_gram124_run (by decide +kernel)

def box11439_12_gram122 : Tree 12 := .split 0 0x0 3 5 (-48848150586233) box11439_12_gram123 box11439_12_gram124
private theorem box11439_12_gram122_checked : box11439_12_gram122.checkToFrom row11439Orientation.signs (fun _ => false) box11439_12_gram118_right = true :=
  Tree.checkToFrom_split_eq box11439_12_gram122_run box11439_12_gram122_left_eq box11439_12_gram122_right_eq box11439_12_gram123_checked box11439_12_gram124_checked

def box11439_12_gram118 : Tree 12 := .split 1 0x4250 3 10 (-94839057151027) box11439_12_gram119 box11439_12_gram122
private theorem box11439_12_gram118_checked : box11439_12_gram118.checkToFrom row11439Orientation.signs (fun _ => false) box11439_12_gram117_left = true :=
  Tree.checkToFrom_split_eq box11439_12_gram118_run box11439_12_gram118_left_eq box11439_12_gram118_right_eq box11439_12_gram119_checked box11439_12_gram122_checked

private def box11439_12_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_12_gram117_right.bind (run row11439Orientation.signs 5 0x40314310405340314350))).map Grid.toRows)
private def box11439_12_gram125_run0 : Option (Grid 12) := box11439_12_gram125_run0Rows.map Grid.ofRows
private theorem box11439_12_gram125_run0_eq : (box11439_12_gram117_right.bind (run row11439Orientation.signs 5 0x40314310405340314350)) = box11439_12_gram125_run0 := by decide +kernel

private theorem box11439_12_gram125_run : box11439_12_gram117_right.bind (run row11439Orientation.signs 5 0x40314310405340314350) = box11439_12_gram125_run0 :=
  box11439_12_gram125_run0_eq

def box11439_12_gram125 : Tree 12 := .close 5 0x40314310405340314350
private theorem box11439_12_gram125_checked : box11439_12_gram125.checkToFrom row11439Orientation.signs (fun _ => false) box11439_12_gram117_right = true :=
  Tree.checkToFrom_close_eq box11439_12_gram125_run (by decide +kernel)

def box11439_12_gram117 : Tree 12 := .split 0 0x0 0 5 (157284396116449) box11439_12_gram118 box11439_12_gram125
private theorem box11439_12_gram117_checked : box11439_12_gram117.checkToFrom row11439Orientation.signs (fun _ => false) box11439_12_gram115_right = true :=
  Tree.checkToFrom_split_eq box11439_12_gram117_run box11439_12_gram117_left_eq box11439_12_gram117_right_eq box11439_12_gram118_checked box11439_12_gram125_checked

def box11439_12_gram115 : Tree 12 := .split 0 0x0 3 5 (-71108139688007) box11439_12_gram116 box11439_12_gram117
private theorem box11439_12_gram115_checked : box11439_12_gram115.checkToFrom row11439Orientation.signs (fun _ => false) box11439_12_gram114_left = true :=
  Tree.checkToFrom_split_eq box11439_12_gram115_run box11439_12_gram115_left_eq box11439_12_gram115_right_eq box11439_12_gram116_checked box11439_12_gram117_checked

private def box11439_12_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_12_gram114_right.bind (run row11439Orientation.signs 6 0x403143104031431040314310))).map Grid.toRows)
private def box11439_12_gram126_run0 : Option (Grid 12) := box11439_12_gram126_run0Rows.map Grid.ofRows
private theorem box11439_12_gram126_run0_eq : (box11439_12_gram114_right.bind (run row11439Orientation.signs 6 0x403143104031431040314310)) = box11439_12_gram126_run0 := by decide +kernel

private theorem box11439_12_gram126_run : box11439_12_gram114_right.bind (run row11439Orientation.signs 6 0x403143104031431040314310) = box11439_12_gram126_run0 :=
  box11439_12_gram126_run0_eq

private def box11439_12_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_12_gram126_run0 0 0 3 5 (-71108139688007) false).map Grid.toRows)
private def box11439_12_gram126_left : Option (Grid 12) := box11439_12_gram126_leftRows.map Grid.ofRows
private theorem box11439_12_gram126_left_eq : splitChild? row11439Orientation.signs box11439_12_gram126_run0 0 0 3 5 (-71108139688007) false = box11439_12_gram126_left := by decide +kernel

private def box11439_12_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_12_gram126_run0 0 0 3 5 (-71108139688007) true).map Grid.toRows)
private def box11439_12_gram126_right : Option (Grid 12) := box11439_12_gram126_rightRows.map Grid.ofRows
private theorem box11439_12_gram126_right_eq : splitChild? row11439Orientation.signs box11439_12_gram126_run0 0 0 3 5 (-71108139688007) true = box11439_12_gram126_right := by decide +kernel

private def box11439_12_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_12_gram126_left.bind (run row11439Orientation.signs 2 0x30414053))).map Grid.toRows)
private def box11439_12_gram127_run0 : Option (Grid 12) := box11439_12_gram127_run0Rows.map Grid.ofRows
private theorem box11439_12_gram127_run0_eq : (box11439_12_gram126_left.bind (run row11439Orientation.signs 2 0x30414053)) = box11439_12_gram127_run0 := by decide +kernel

private theorem box11439_12_gram127_run : box11439_12_gram126_left.bind (run row11439Orientation.signs 2 0x30414053) = box11439_12_gram127_run0 :=
  box11439_12_gram127_run0_eq

def box11439_12_gram127 : Tree 12 := .close 2 0x30414053
private theorem box11439_12_gram127_checked : box11439_12_gram127.checkToFrom row11439Orientation.signs (fun _ => false) box11439_12_gram126_left = true :=
  Tree.checkToFrom_close_eq box11439_12_gram127_run (by decide +kernel)

private def box11439_12_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_12_gram126_right.bind (run row11439Orientation.signs 2 0x32707053))).map Grid.toRows)
private def box11439_12_gram128_run0 : Option (Grid 12) := box11439_12_gram128_run0Rows.map Grid.ofRows
private theorem box11439_12_gram128_run0_eq : (box11439_12_gram126_right.bind (run row11439Orientation.signs 2 0x32707053)) = box11439_12_gram128_run0 := by decide +kernel

private theorem box11439_12_gram128_run : box11439_12_gram126_right.bind (run row11439Orientation.signs 2 0x32707053) = box11439_12_gram128_run0 :=
  box11439_12_gram128_run0_eq

private def box11439_12_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_12_gram128_run0 0 0 0 5 (157284396116449) false).map Grid.toRows)
private def box11439_12_gram128_left : Option (Grid 12) := box11439_12_gram128_leftRows.map Grid.ofRows
private theorem box11439_12_gram128_left_eq : splitChild? row11439Orientation.signs box11439_12_gram128_run0 0 0 0 5 (157284396116449) false = box11439_12_gram128_left := by decide +kernel

private def box11439_12_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_12_gram128_run0 0 0 0 5 (157284396116449) true).map Grid.toRows)
private def box11439_12_gram128_right : Option (Grid 12) := box11439_12_gram128_rightRows.map Grid.ofRows
private theorem box11439_12_gram128_right_eq : splitChild? row11439Orientation.signs box11439_12_gram128_run0 0 0 0 5 (157284396116449) true = box11439_12_gram128_right := by decide +kernel

private def box11439_12_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_12_gram128_left.bind (run row11439Orientation.signs 1 0x4250))).map Grid.toRows)
private def box11439_12_gram129_run0 : Option (Grid 12) := box11439_12_gram129_run0Rows.map Grid.ofRows
private theorem box11439_12_gram129_run0_eq : (box11439_12_gram128_left.bind (run row11439Orientation.signs 1 0x4250)) = box11439_12_gram129_run0 := by decide +kernel

private theorem box11439_12_gram129_run : box11439_12_gram128_left.bind (run row11439Orientation.signs 1 0x4250) = box11439_12_gram129_run0 :=
  box11439_12_gram129_run0_eq

private def box11439_12_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_12_gram129_run0 0 0 3 10 (-49338460039981) false).map Grid.toRows)
private def box11439_12_gram129_left : Option (Grid 12) := box11439_12_gram129_leftRows.map Grid.ofRows
private theorem box11439_12_gram129_left_eq : splitChild? row11439Orientation.signs box11439_12_gram129_run0 0 0 3 10 (-49338460039981) false = box11439_12_gram129_left := by decide +kernel

private def box11439_12_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_12_gram129_run0 0 0 3 10 (-49338460039981) true).map Grid.toRows)
private def box11439_12_gram129_right : Option (Grid 12) := box11439_12_gram129_rightRows.map Grid.ofRows
private theorem box11439_12_gram129_right_eq : splitChild? row11439Orientation.signs box11439_12_gram129_run0 0 0 3 10 (-49338460039981) true = box11439_12_gram129_right := by decide +kernel

private theorem box11439_12_gram130_run : box11439_12_gram129_left.bind (run row11439Orientation.signs 0 0x0) = box11439_12_gram129_left :=
  run_from_zero row11439Orientation.signs 0 box11439_12_gram129_left

private def box11439_12_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_12_gram129_left 0 0 3 5 (-48848150586233) false).map Grid.toRows)
private def box11439_12_gram130_left : Option (Grid 12) := box11439_12_gram130_leftRows.map Grid.ofRows
private theorem box11439_12_gram130_left_eq : splitChild? row11439Orientation.signs box11439_12_gram129_left 0 0 3 5 (-48848150586233) false = box11439_12_gram130_left := by decide +kernel

private def box11439_12_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_12_gram129_left 0 0 3 5 (-48848150586233) true).map Grid.toRows)
private def box11439_12_gram130_right : Option (Grid 12) := box11439_12_gram130_rightRows.map Grid.ofRows
private theorem box11439_12_gram130_right_eq : splitChild? row11439Orientation.signs box11439_12_gram129_left 0 0 3 5 (-48848150586233) true = box11439_12_gram130_right := by decide +kernel

private def box11439_12_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_12_gram130_left.bind (run row11439Orientation.signs 6 0x3241213032a54253a2434350))).map Grid.toRows)
private def box11439_12_gram131_run0 : Option (Grid 12) := box11439_12_gram131_run0Rows.map Grid.ofRows
private theorem box11439_12_gram131_run0_eq : (box11439_12_gram130_left.bind (run row11439Orientation.signs 6 0x3241213032a54253a2434350)) = box11439_12_gram131_run0 := by decide +kernel

private theorem box11439_12_gram131_run : box11439_12_gram130_left.bind (run row11439Orientation.signs 6 0x3241213032a54253a2434350) = box11439_12_gram131_run0 :=
  box11439_12_gram131_run0_eq

def box11439_12_gram131 : Tree 12 := .close 6 0x3241213032a54253a2434350
private theorem box11439_12_gram131_checked : box11439_12_gram131.checkToFrom row11439Orientation.signs (fun _ => false) box11439_12_gram130_left = true :=
  Tree.checkToFrom_close_eq box11439_12_gram131_run (by decide +kernel)

private def box11439_12_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_12_gram130_right.bind (run row11439Orientation.signs 2 0x32707053))).map Grid.toRows)
private def box11439_12_gram132_run0 : Option (Grid 12) := box11439_12_gram132_run0Rows.map Grid.ofRows
private theorem box11439_12_gram132_run0_eq : (box11439_12_gram130_right.bind (run row11439Orientation.signs 2 0x32707053)) = box11439_12_gram132_run0 := by decide +kernel

private theorem box11439_12_gram132_run : box11439_12_gram130_right.bind (run row11439Orientation.signs 2 0x32707053) = box11439_12_gram132_run0 :=
  box11439_12_gram132_run0_eq

private def box11439_12_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_12_gram132_run0 0 0 0 5 (135501690344450) false).map Grid.toRows)
private def box11439_12_gram132_left : Option (Grid 12) := box11439_12_gram132_leftRows.map Grid.ofRows
private theorem box11439_12_gram132_left_eq : splitChild? row11439Orientation.signs box11439_12_gram132_run0 0 0 0 5 (135501690344450) false = box11439_12_gram132_left := by decide +kernel

private def box11439_12_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_12_gram132_run0 0 0 0 5 (135501690344450) true).map Grid.toRows)
private def box11439_12_gram132_right : Option (Grid 12) := box11439_12_gram132_rightRows.map Grid.ofRows
private theorem box11439_12_gram132_right_eq : splitChild? row11439Orientation.signs box11439_12_gram132_run0 0 0 0 5 (135501690344450) true = box11439_12_gram132_right := by decide +kernel

private def box11439_12_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_12_gram132_left.bind (run row11439Orientation.signs 9 0x32412130321032a5a2434321425021505130))).map Grid.toRows)
private def box11439_12_gram133_run0 : Option (Grid 12) := box11439_12_gram133_run0Rows.map Grid.ofRows
private theorem box11439_12_gram133_run0_eq : (box11439_12_gram132_left.bind (run row11439Orientation.signs 9 0x32412130321032a5a2434321425021505130)) = box11439_12_gram133_run0 := by decide +kernel

private theorem box11439_12_gram133_run : box11439_12_gram132_left.bind (run row11439Orientation.signs 9 0x32412130321032a5a2434321425021505130) = box11439_12_gram133_run0 :=
  box11439_12_gram133_run0_eq

def box11439_12_gram133 : Tree 12 := .close 9 0x32412130321032a5a2434321425021505130
private theorem box11439_12_gram133_checked : box11439_12_gram133.checkToFrom row11439Orientation.signs (fun _ => false) box11439_12_gram132_left = true :=
  Tree.checkToFrom_close_eq box11439_12_gram133_run (by decide +kernel)

private def box11439_12_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_12_gram132_right.bind (run row11439Orientation.signs 7 0x432032a54053a243403143504250))).map Grid.toRows)
private def box11439_12_gram134_run0 : Option (Grid 12) := box11439_12_gram134_run0Rows.map Grid.ofRows
private theorem box11439_12_gram134_run0_eq : (box11439_12_gram132_right.bind (run row11439Orientation.signs 7 0x432032a54053a243403143504250)) = box11439_12_gram134_run0 := by decide +kernel

private theorem box11439_12_gram134_run : box11439_12_gram132_right.bind (run row11439Orientation.signs 7 0x432032a54053a243403143504250) = box11439_12_gram134_run0 :=
  box11439_12_gram134_run0_eq

def box11439_12_gram134 : Tree 12 := .close 7 0x432032a54053a243403143504250
private theorem box11439_12_gram134_checked : box11439_12_gram134.checkToFrom row11439Orientation.signs (fun _ => false) box11439_12_gram132_right = true :=
  Tree.checkToFrom_close_eq box11439_12_gram134_run (by decide +kernel)

def box11439_12_gram132 : Tree 12 := .split 2 0x32707053 0 5 (135501690344450) box11439_12_gram133 box11439_12_gram134
private theorem box11439_12_gram132_checked : box11439_12_gram132.checkToFrom row11439Orientation.signs (fun _ => false) box11439_12_gram130_right = true :=
  Tree.checkToFrom_split_eq box11439_12_gram132_run box11439_12_gram132_left_eq box11439_12_gram132_right_eq box11439_12_gram133_checked box11439_12_gram134_checked

def box11439_12_gram130 : Tree 12 := .split 0 0x0 3 5 (-48848150586233) box11439_12_gram131 box11439_12_gram132
private theorem box11439_12_gram130_checked : box11439_12_gram130.checkToFrom row11439Orientation.signs (fun _ => false) box11439_12_gram129_left = true :=
  Tree.checkToFrom_split_eq box11439_12_gram130_run box11439_12_gram130_left_eq box11439_12_gram130_right_eq box11439_12_gram131_checked box11439_12_gram132_checked

private def box11439_12_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_12_gram129_right.bind (run row11439Orientation.signs 12 0x20414231403143a0213032a5a243a052403143a5a083a243))).map Grid.toRows)
private def box11439_12_gram135_run0 : Option (Grid 12) := box11439_12_gram135_run0Rows.map Grid.ofRows
private theorem box11439_12_gram135_run0_eq : (box11439_12_gram129_right.bind (run row11439Orientation.signs 12 0x20414231403143a0213032a5a243a052403143a5a083a243)) = box11439_12_gram135_run0 := by decide +kernel

private theorem box11439_12_gram135_run : box11439_12_gram129_right.bind (run row11439Orientation.signs 12 0x20414231403143a0213032a5a243a052403143a5a083a243) = box11439_12_gram135_run0 :=
  box11439_12_gram135_run0_eq

def box11439_12_gram135 : Tree 12 := .close 12 0x20414231403143a0213032a5a243a052403143a5a083a243
private theorem box11439_12_gram135_checked : box11439_12_gram135.checkToFrom row11439Orientation.signs (fun _ => false) box11439_12_gram129_right = true :=
  Tree.checkToFrom_close_eq box11439_12_gram135_run (by decide +kernel)

def box11439_12_gram129 : Tree 12 := .split 1 0x4250 3 10 (-49338460039981) box11439_12_gram130 box11439_12_gram135
private theorem box11439_12_gram129_checked : box11439_12_gram129.checkToFrom row11439Orientation.signs (fun _ => false) box11439_12_gram128_left = true :=
  Tree.checkToFrom_split_eq box11439_12_gram129_run box11439_12_gram129_left_eq box11439_12_gram129_right_eq box11439_12_gram130_checked box11439_12_gram135_checked

private def box11439_12_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_12_gram128_right.bind (run row11439Orientation.signs 5 0x40314310405340314350))).map Grid.toRows)
private def box11439_12_gram136_run0 : Option (Grid 12) := box11439_12_gram136_run0Rows.map Grid.ofRows
private theorem box11439_12_gram136_run0_eq : (box11439_12_gram128_right.bind (run row11439Orientation.signs 5 0x40314310405340314350)) = box11439_12_gram136_run0 := by decide +kernel

private theorem box11439_12_gram136_run : box11439_12_gram128_right.bind (run row11439Orientation.signs 5 0x40314310405340314350) = box11439_12_gram136_run0 :=
  box11439_12_gram136_run0_eq

def box11439_12_gram136 : Tree 12 := .close 5 0x40314310405340314350
private theorem box11439_12_gram136_checked : box11439_12_gram136.checkToFrom row11439Orientation.signs (fun _ => false) box11439_12_gram128_right = true :=
  Tree.checkToFrom_close_eq box11439_12_gram136_run (by decide +kernel)

def box11439_12_gram128 : Tree 12 := .split 2 0x32707053 0 5 (157284396116449) box11439_12_gram129 box11439_12_gram136
private theorem box11439_12_gram128_checked : box11439_12_gram128.checkToFrom row11439Orientation.signs (fun _ => false) box11439_12_gram126_right = true :=
  Tree.checkToFrom_split_eq box11439_12_gram128_run box11439_12_gram128_left_eq box11439_12_gram128_right_eq box11439_12_gram129_checked box11439_12_gram136_checked

def box11439_12_gram126 : Tree 12 := .split 6 0x403143104031431040314310 3 5 (-71108139688007) box11439_12_gram127 box11439_12_gram128
private theorem box11439_12_gram126_checked : box11439_12_gram126.checkToFrom row11439Orientation.signs (fun _ => false) box11439_12_gram114_right = true :=
  Tree.checkToFrom_split_eq box11439_12_gram126_run box11439_12_gram126_left_eq box11439_12_gram126_right_eq box11439_12_gram127_checked box11439_12_gram128_checked

def box11439_12_gram114 : Tree 12 := .split 5 0x40314310403143104053 3 10 (-72088758595504) box11439_12_gram115 box11439_12_gram126
private theorem box11439_12_gram114_checked : box11439_12_gram114.checkToFrom row11439Orientation.signs (fun _ => false) box11439_12_gram78_right = true :=
  Tree.checkToFrom_split_eq box11439_12_gram114_run box11439_12_gram114_left_eq box11439_12_gram114_right_eq box11439_12_gram115_checked box11439_12_gram126_checked

def box11439_12_gram78 : Tree 12 := .split 0 0x0 0 5 (113718984572452) box11439_12_gram79 box11439_12_gram114
private theorem box11439_12_gram78_checked : box11439_12_gram78.checkToFrom row11439Orientation.signs (fun _ => false) box11439_12_gram76_right = true :=
  Tree.checkToFrom_split_eq box11439_12_gram78_run box11439_12_gram78_left_eq box11439_12_gram78_right_eq box11439_12_gram79_checked box11439_12_gram114_checked

def box11439_12_gram76 : Tree 12 := .split 0 0x0 3 5 (-115628117891555) box11439_12_gram77 box11439_12_gram78
theorem box11439_12_gram76_checked : box11439_12_gram76.checkToFrom row11439Orientation.signs (fun _ => false) box11439_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box11439_12_gram76_run box11439_12_gram76_left_eq box11439_12_gram76_right_eq box11439_12_gram77_checked box11439_12_gram78_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
