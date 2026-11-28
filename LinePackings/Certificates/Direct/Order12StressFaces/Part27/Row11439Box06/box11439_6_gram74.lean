module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box06.Bounds

/-! # Gram checks for row 11439 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box11439_6_gram74_run : box11439_6_gram16_right.bind (run row11439Orientation.signs 0 0x0) = box11439_6_gram16_right :=
  run_from_zero row11439Orientation.signs 0 box11439_6_gram16_right

private def box11439_6_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_6_gram16_right 0 0 0 5 (113065928756824) false).map Grid.toRows)
private def box11439_6_gram74_left : Option (Grid 12) := box11439_6_gram74_leftRows.map Grid.ofRows
private theorem box11439_6_gram74_left_eq : splitChild? row11439Orientation.signs box11439_6_gram16_right 0 0 0 5 (113065928756824) false = box11439_6_gram74_left := by decide +kernel

private def box11439_6_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_6_gram16_right 0 0 0 5 (113065928756824) true).map Grid.toRows)
private def box11439_6_gram74_right : Option (Grid 12) := box11439_6_gram74_rightRows.map Grid.ofRows
private theorem box11439_6_gram74_right_eq : splitChild? row11439Orientation.signs box11439_6_gram16_right 0 0 0 5 (113065928756824) true = box11439_6_gram74_right := by decide +kernel

private theorem box11439_6_gram75_run : box11439_6_gram74_left.bind (run row11439Orientation.signs 0 0x0) = box11439_6_gram74_left :=
  run_from_zero row11439Orientation.signs 0 box11439_6_gram74_left

private def box11439_6_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_6_gram74_left 0 0 3 5 (-66641564686245) false).map Grid.toRows)
private def box11439_6_gram75_left : Option (Grid 12) := box11439_6_gram75_leftRows.map Grid.ofRows
private theorem box11439_6_gram75_left_eq : splitChild? row11439Orientation.signs box11439_6_gram74_left 0 0 3 5 (-66641564686245) false = box11439_6_gram75_left := by decide +kernel

private def box11439_6_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_6_gram74_left 0 0 3 5 (-66641564686245) true).map Grid.toRows)
private def box11439_6_gram75_right : Option (Grid 12) := box11439_6_gram75_rightRows.map Grid.ofRows
private theorem box11439_6_gram75_right_eq : splitChild? row11439Orientation.signs box11439_6_gram74_left 0 0 3 5 (-66641564686245) true = box11439_6_gram75_right := by decide +kernel

private theorem box11439_6_gram76_run : box11439_6_gram75_left.bind (run row11439Orientation.signs 0 0x0) = box11439_6_gram75_left :=
  run_from_zero row11439Orientation.signs 0 box11439_6_gram75_left

private def box11439_6_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_6_gram75_left 0 0 3 10 (-66641564686245) false).map Grid.toRows)
private def box11439_6_gram76_left : Option (Grid 12) := box11439_6_gram76_leftRows.map Grid.ofRows
private theorem box11439_6_gram76_left_eq : splitChild? row11439Orientation.signs box11439_6_gram75_left 0 0 3 10 (-66641564686245) false = box11439_6_gram76_left := by decide +kernel

private def box11439_6_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_6_gram75_left 0 0 3 10 (-66641564686245) true).map Grid.toRows)
private def box11439_6_gram76_right : Option (Grid 12) := box11439_6_gram76_rightRows.map Grid.ofRows
private theorem box11439_6_gram76_right_eq : splitChild? row11439Orientation.signs box11439_6_gram75_left 0 0 3 10 (-66641564686245) true = box11439_6_gram76_right := by decide +kernel

private def box11439_6_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_6_gram76_left.bind (run row11439Orientation.signs 2 0x85a3a753))).map Grid.toRows)
private def box11439_6_gram77_run0 : Option (Grid 12) := box11439_6_gram77_run0Rows.map Grid.ofRows
private theorem box11439_6_gram77_run0_eq : (box11439_6_gram76_left.bind (run row11439Orientation.signs 2 0x85a3a753)) = box11439_6_gram77_run0 := by decide +kernel

private theorem box11439_6_gram77_run : box11439_6_gram76_left.bind (run row11439Orientation.signs 2 0x85a3a753) = box11439_6_gram77_run0 :=
  box11439_6_gram77_run0_eq

private def box11439_6_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_6_gram77_run0 0 0 0 5 (66565018421401) false).map Grid.toRows)
private def box11439_6_gram77_left : Option (Grid 12) := box11439_6_gram77_leftRows.map Grid.ofRows
private theorem box11439_6_gram77_left_eq : splitChild? row11439Orientation.signs box11439_6_gram77_run0 0 0 0 5 (66565018421401) false = box11439_6_gram77_left := by decide +kernel

private def box11439_6_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_6_gram77_run0 0 0 0 5 (66565018421401) true).map Grid.toRows)
private def box11439_6_gram77_right : Option (Grid 12) := box11439_6_gram77_rightRows.map Grid.ofRows
private theorem box11439_6_gram77_right_eq : splitChild? row11439Orientation.signs box11439_6_gram77_run0 0 0 0 5 (66565018421401) true = box11439_6_gram77_right := by decide +kernel

private def box11439_6_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_6_gram77_left.bind (run row11439Orientation.signs 8 0x312032a5a27332102130321021505130))).map Grid.toRows)
private def box11439_6_gram78_run0 : Option (Grid 12) := box11439_6_gram78_run0Rows.map Grid.ofRows
private theorem box11439_6_gram78_run0_eq : (box11439_6_gram77_left.bind (run row11439Orientation.signs 8 0x312032a5a27332102130321021505130)) = box11439_6_gram78_run0 := by decide +kernel

private theorem box11439_6_gram78_run : box11439_6_gram77_left.bind (run row11439Orientation.signs 8 0x312032a5a27332102130321021505130) = box11439_6_gram78_run0 :=
  box11439_6_gram78_run0_eq

def box11439_6_gram78 : Tree 12 := .close 8 0x312032a5a27332102130321021505130
private theorem box11439_6_gram78_checked : box11439_6_gram78.checkToFrom row11439Orientation.signs (fun _ => false) box11439_6_gram77_left = true :=
  Tree.checkToFrom_close_eq box11439_6_gram78_run (by decide +kernel)

private theorem box11439_6_gram79_run : box11439_6_gram77_right.bind (run row11439Orientation.signs 0 0x0) = box11439_6_gram77_right :=
  run_from_zero row11439Orientation.signs 0 box11439_6_gram77_right

private def box11439_6_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_6_gram77_right 0 0 3 5 (-89930292986378) false).map Grid.toRows)
private def box11439_6_gram79_left : Option (Grid 12) := box11439_6_gram79_leftRows.map Grid.ofRows
private theorem box11439_6_gram79_left_eq : splitChild? row11439Orientation.signs box11439_6_gram77_right 0 0 3 5 (-89930292986378) false = box11439_6_gram79_left := by decide +kernel

private def box11439_6_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_6_gram77_right 0 0 3 5 (-89930292986378) true).map Grid.toRows)
private def box11439_6_gram79_right : Option (Grid 12) := box11439_6_gram79_rightRows.map Grid.ofRows
private theorem box11439_6_gram79_right_eq : splitChild? row11439Orientation.signs box11439_6_gram77_right 0 0 3 5 (-89930292986378) true = box11439_6_gram79_right := by decide +kernel

private def box11439_6_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_6_gram79_left.bind (run row11439Orientation.signs 20 0x71a2a172a1527132a2713241a7212130321021a743a532a5a275a154a1838173a753875342535130))).map Grid.toRows)
private def box11439_6_gram80_run0 : Option (Grid 12) := box11439_6_gram80_run0Rows.map Grid.ofRows
private theorem box11439_6_gram80_run0_eq : (box11439_6_gram79_left.bind (run row11439Orientation.signs 20 0x71a2a172a1527132a2713241a7212130321021a743a532a5a275a154a1838173a753875342535130)) = box11439_6_gram80_run0 := by decide +kernel

private theorem box11439_6_gram80_run : box11439_6_gram79_left.bind (run row11439Orientation.signs 20 0x71a2a172a1527132a2713241a7212130321021a743a532a5a275a154a1838173a753875342535130) = box11439_6_gram80_run0 :=
  box11439_6_gram80_run0_eq

def box11439_6_gram80 : Tree 12 := .close 20 0x71a2a172a1527132a2713241a7212130321021a743a532a5a275a154a1838173a753875342535130
private theorem box11439_6_gram80_checked : box11439_6_gram80.checkToFrom row11439Orientation.signs (fun _ => false) box11439_6_gram79_left = true :=
  Tree.checkToFrom_close_eq box11439_6_gram80_run (by decide +kernel)

private def box11439_6_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_6_gram79_right.bind (run row11439Orientation.signs 32 0xa180a1708170a130713070a3a1838172a052a271a780a18081708230213082a570a5a18370838173a073875385a07083a073875385a032707083a0738753a05232a5a27585a37083a75387537053))).map Grid.toRows)
private def box11439_6_gram81_run0 : Option (Grid 12) := box11439_6_gram81_run0Rows.map Grid.ofRows
private theorem box11439_6_gram81_run0_eq : (box11439_6_gram79_right.bind (run row11439Orientation.signs 32 0xa180a1708170a130713070a3a1838172a052a271a780a18081708230213082a570a5a18370838173a073875385a07083a073875385a032707083a0738753a05232a5a27585a37083a75387537053)) = box11439_6_gram81_run0 := by decide +kernel

private def box11439_6_gram81_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_6_gram81_run0.bind (run row11439Orientation.signs 7 0xa180a1708170a130713070a3a183))).map Grid.toRows)
private def box11439_6_gram81_run32 : Option (Grid 12) := box11439_6_gram81_run32Rows.map Grid.ofRows
private theorem box11439_6_gram81_run32_eq : (box11439_6_gram81_run0.bind (run row11439Orientation.signs 7 0xa180a1708170a130713070a3a183)) = box11439_6_gram81_run32 := by decide +kernel

private theorem box11439_6_gram81_run : box11439_6_gram79_right.bind (run row11439Orientation.signs 39 0xa180a1708170a130713070a3a1838172a052a271a780a18081708230213082a570a5a18370838173a073875385a07083a073875385a032707083a0738753a05232a5a27585a37083a75387537053) = box11439_6_gram81_run32 :=
  run_from_eq row11439Orientation.signs 32 7 0xa180a1708170a130713070a3a1838172a052a271a780a18081708230213082a570a5a18370838173a073875385a07083a073875385a032707083a0738753a05232a5a27585a37083a75387537053 box11439_6_gram81_run0_eq (box11439_6_gram81_run32_eq)

def box11439_6_gram81 : Tree 12 := .close 39 0xa180a1708170a130713070a3a1838172a052a271a780a18081708230213082a570a5a18370838173a073875385a07083a073875385a032707083a0738753a05232a5a27585a37083a75387537053
private theorem box11439_6_gram81_checked : box11439_6_gram81.checkToFrom row11439Orientation.signs (fun _ => false) box11439_6_gram79_right = true :=
  Tree.checkToFrom_close_eq box11439_6_gram81_run (by decide +kernel)

def box11439_6_gram79 : Tree 12 := .split 0 0x0 3 5 (-89930292986378) box11439_6_gram80 box11439_6_gram81
private theorem box11439_6_gram79_checked : box11439_6_gram79.checkToFrom row11439Orientation.signs (fun _ => false) box11439_6_gram77_right = true :=
  Tree.checkToFrom_split_eq box11439_6_gram79_run box11439_6_gram79_left_eq box11439_6_gram79_right_eq box11439_6_gram80_checked box11439_6_gram81_checked

def box11439_6_gram77 : Tree 12 := .split 2 0x85a3a753 0 5 (66565018421401) box11439_6_gram78 box11439_6_gram79
private theorem box11439_6_gram77_checked : box11439_6_gram77.checkToFrom row11439Orientation.signs (fun _ => false) box11439_6_gram76_left = true :=
  Tree.checkToFrom_split_eq box11439_6_gram77_run box11439_6_gram77_left_eq box11439_6_gram77_right_eq box11439_6_gram78_checked box11439_6_gram79_checked

private def box11439_6_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_6_gram76_right.bind (run row11439Orientation.signs 6 0xa043403143a5a275a083a753))).map Grid.toRows)
private def box11439_6_gram82_run0 : Option (Grid 12) := box11439_6_gram82_run0Rows.map Grid.ofRows
private theorem box11439_6_gram82_run0_eq : (box11439_6_gram76_right.bind (run row11439Orientation.signs 6 0xa043403143a5a275a083a753)) = box11439_6_gram82_run0 := by decide +kernel

private theorem box11439_6_gram82_run : box11439_6_gram76_right.bind (run row11439Orientation.signs 6 0xa043403143a5a275a083a753) = box11439_6_gram82_run0 :=
  box11439_6_gram82_run0_eq

private def box11439_6_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_6_gram82_run0 0 0 0 5 (66565018421401) false).map Grid.toRows)
private def box11439_6_gram82_left : Option (Grid 12) := box11439_6_gram82_leftRows.map Grid.ofRows
private theorem box11439_6_gram82_left_eq : splitChild? row11439Orientation.signs box11439_6_gram82_run0 0 0 0 5 (66565018421401) false = box11439_6_gram82_left := by decide +kernel

private def box11439_6_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_6_gram82_run0 0 0 0 5 (66565018421401) true).map Grid.toRows)
private def box11439_6_gram82_right : Option (Grid 12) := box11439_6_gram82_rightRows.map Grid.ofRows
private theorem box11439_6_gram82_right_eq : splitChild? row11439Orientation.signs box11439_6_gram82_run0 0 0 0 5 (66565018421401) true = box11439_6_gram82_right := by decide +kernel

private def box11439_6_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_6_gram82_left.bind (run row11439Orientation.signs 5 0x312032a5a27332102150))).map Grid.toRows)
private def box11439_6_gram83_run0 : Option (Grid 12) := box11439_6_gram83_run0Rows.map Grid.ofRows
private theorem box11439_6_gram83_run0_eq : (box11439_6_gram82_left.bind (run row11439Orientation.signs 5 0x312032a5a27332102150)) = box11439_6_gram83_run0 := by decide +kernel

private theorem box11439_6_gram83_run : box11439_6_gram82_left.bind (run row11439Orientation.signs 5 0x312032a5a27332102150) = box11439_6_gram83_run0 :=
  box11439_6_gram83_run0_eq

def box11439_6_gram83 : Tree 12 := .close 5 0x312032a5a27332102150
private theorem box11439_6_gram83_checked : box11439_6_gram83.checkToFrom row11439Orientation.signs (fun _ => false) box11439_6_gram82_left = true :=
  Tree.checkToFrom_close_eq box11439_6_gram83_run (by decide +kernel)

private def box11439_6_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_6_gram82_right.bind (run row11439Orientation.signs 2 0x40a3a052))).map Grid.toRows)
private def box11439_6_gram84_run0 : Option (Grid 12) := box11439_6_gram84_run0Rows.map Grid.ofRows
private theorem box11439_6_gram84_run0_eq : (box11439_6_gram82_right.bind (run row11439Orientation.signs 2 0x40a3a052)) = box11439_6_gram84_run0 := by decide +kernel

private theorem box11439_6_gram84_run : box11439_6_gram82_right.bind (run row11439Orientation.signs 2 0x40a3a052) = box11439_6_gram84_run0 :=
  box11439_6_gram84_run0_eq

def box11439_6_gram84 : Tree 12 := .close 2 0x40a3a052
private theorem box11439_6_gram84_checked : box11439_6_gram84.checkToFrom row11439Orientation.signs (fun _ => false) box11439_6_gram82_right = true :=
  Tree.checkToFrom_close_eq box11439_6_gram84_run (by decide +kernel)

def box11439_6_gram82 : Tree 12 := .split 6 0xa043403143a5a275a083a753 0 5 (66565018421401) box11439_6_gram83 box11439_6_gram84
private theorem box11439_6_gram82_checked : box11439_6_gram82.checkToFrom row11439Orientation.signs (fun _ => false) box11439_6_gram76_right = true :=
  Tree.checkToFrom_split_eq box11439_6_gram82_run box11439_6_gram82_left_eq box11439_6_gram82_right_eq box11439_6_gram83_checked box11439_6_gram84_checked

def box11439_6_gram76 : Tree 12 := .split 0 0x0 3 10 (-66641564686245) box11439_6_gram77 box11439_6_gram82
private theorem box11439_6_gram76_checked : box11439_6_gram76.checkToFrom row11439Orientation.signs (fun _ => false) box11439_6_gram75_left = true :=
  Tree.checkToFrom_split_eq box11439_6_gram76_run box11439_6_gram76_left_eq box11439_6_gram76_right_eq box11439_6_gram77_checked box11439_6_gram82_checked

private theorem box11439_6_gram85_run : box11439_6_gram75_right.bind (run row11439Orientation.signs 0 0x0) = box11439_6_gram75_right :=
  run_from_zero row11439Orientation.signs 0 box11439_6_gram75_right

private def box11439_6_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_6_gram75_right 0 0 3 10 (-66641564686245) false).map Grid.toRows)
private def box11439_6_gram85_left : Option (Grid 12) := box11439_6_gram85_leftRows.map Grid.ofRows
private theorem box11439_6_gram85_left_eq : splitChild? row11439Orientation.signs box11439_6_gram75_right 0 0 3 10 (-66641564686245) false = box11439_6_gram85_left := by decide +kernel

private def box11439_6_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_6_gram75_right 0 0 3 10 (-66641564686245) true).map Grid.toRows)
private def box11439_6_gram85_right : Option (Grid 12) := box11439_6_gram85_rightRows.map Grid.ofRows
private theorem box11439_6_gram85_right_eq : splitChild? row11439Orientation.signs box11439_6_gram75_right 0 0 3 10 (-66641564686245) true = box11439_6_gram85_right := by decide +kernel

private theorem box11439_6_gram86_run : box11439_6_gram85_left.bind (run row11439Orientation.signs 0 0x0) = box11439_6_gram85_left :=
  run_from_zero row11439Orientation.signs 0 box11439_6_gram85_left

private def box11439_6_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_6_gram85_left 0 0 0 5 (66565018421401) false).map Grid.toRows)
private def box11439_6_gram86_left : Option (Grid 12) := box11439_6_gram86_leftRows.map Grid.ofRows
private theorem box11439_6_gram86_left_eq : splitChild? row11439Orientation.signs box11439_6_gram85_left 0 0 0 5 (66565018421401) false = box11439_6_gram86_left := by decide +kernel

private def box11439_6_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_6_gram85_left 0 0 0 5 (66565018421401) true).map Grid.toRows)
private def box11439_6_gram86_right : Option (Grid 12) := box11439_6_gram86_rightRows.map Grid.ofRows
private theorem box11439_6_gram86_right_eq : splitChild? row11439Orientation.signs box11439_6_gram85_left 0 0 0 5 (66565018421401) true = box11439_6_gram86_right := by decide +kernel

private def box11439_6_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_6_gram86_left.bind (run row11439Orientation.signs 3 0x312021505130))).map Grid.toRows)
private def box11439_6_gram87_run0 : Option (Grid 12) := box11439_6_gram87_run0Rows.map Grid.ofRows
private theorem box11439_6_gram87_run0_eq : (box11439_6_gram86_left.bind (run row11439Orientation.signs 3 0x312021505130)) = box11439_6_gram87_run0 := by decide +kernel

private theorem box11439_6_gram87_run : box11439_6_gram86_left.bind (run row11439Orientation.signs 3 0x312021505130) = box11439_6_gram87_run0 :=
  box11439_6_gram87_run0_eq

def box11439_6_gram87 : Tree 12 := .close 3 0x312021505130
private theorem box11439_6_gram87_checked : box11439_6_gram87.checkToFrom row11439Orientation.signs (fun _ => false) box11439_6_gram86_left = true :=
  Tree.checkToFrom_close_eq box11439_6_gram87_run (by decide +kernel)

private def box11439_6_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_6_gram86_right.bind (run row11439Orientation.signs 8 0x51203210213032102130321021505130))).map Grid.toRows)
private def box11439_6_gram88_run0 : Option (Grid 12) := box11439_6_gram88_run0Rows.map Grid.ofRows
private theorem box11439_6_gram88_run0_eq : (box11439_6_gram86_right.bind (run row11439Orientation.signs 8 0x51203210213032102130321021505130)) = box11439_6_gram88_run0 := by decide +kernel

private theorem box11439_6_gram88_run : box11439_6_gram86_right.bind (run row11439Orientation.signs 8 0x51203210213032102130321021505130) = box11439_6_gram88_run0 :=
  box11439_6_gram88_run0_eq

private def box11439_6_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_6_gram88_run0 0 0 3 5 (-43352836386112) false).map Grid.toRows)
private def box11439_6_gram88_left : Option (Grid 12) := box11439_6_gram88_leftRows.map Grid.ofRows
private theorem box11439_6_gram88_left_eq : splitChild? row11439Orientation.signs box11439_6_gram88_run0 0 0 3 5 (-43352836386112) false = box11439_6_gram88_left := by decide +kernel

private def box11439_6_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_6_gram88_run0 0 0 3 5 (-43352836386112) true).map Grid.toRows)
private def box11439_6_gram88_right : Option (Grid 12) := box11439_6_gram88_rightRows.map Grid.ofRows
private theorem box11439_6_gram88_right_eq : splitChild? row11439Orientation.signs box11439_6_gram88_run0 0 0 3 5 (-43352836386112) true = box11439_6_gram88_right := by decide +kernel

private def box11439_6_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_6_gram88_left.bind (run row11439Orientation.signs 12 0x10a3a183a053a172a152a05251325021213032a5a273a753))).map Grid.toRows)
private def box11439_6_gram89_run0 : Option (Grid 12) := box11439_6_gram89_run0Rows.map Grid.ofRows
private theorem box11439_6_gram89_run0_eq : (box11439_6_gram88_left.bind (run row11439Orientation.signs 12 0x10a3a183a053a172a152a05251325021213032a5a273a753)) = box11439_6_gram89_run0 := by decide +kernel

private theorem box11439_6_gram89_run : box11439_6_gram88_left.bind (run row11439Orientation.signs 12 0x10a3a183a053a172a152a05251325021213032a5a273a753) = box11439_6_gram89_run0 :=
  box11439_6_gram89_run0_eq

def box11439_6_gram89 : Tree 12 := .close 12 0x10a3a183a053a172a152a05251325021213032a5a273a753
private theorem box11439_6_gram89_checked : box11439_6_gram89.checkToFrom row11439Orientation.signs (fun _ => false) box11439_6_gram88_left = true :=
  Tree.checkToFrom_close_eq box11439_6_gram89_run (by decide +kernel)

private def box11439_6_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_6_gram88_right.bind (run row11439Orientation.signs 7 0x312032a5a273a753325021505130))).map Grid.toRows)
private def box11439_6_gram90_run0 : Option (Grid 12) := box11439_6_gram90_run0Rows.map Grid.ofRows
private theorem box11439_6_gram90_run0_eq : (box11439_6_gram88_right.bind (run row11439Orientation.signs 7 0x312032a5a273a753325021505130)) = box11439_6_gram90_run0 := by decide +kernel

private theorem box11439_6_gram90_run : box11439_6_gram88_right.bind (run row11439Orientation.signs 7 0x312032a5a273a753325021505130) = box11439_6_gram90_run0 :=
  box11439_6_gram90_run0_eq

def box11439_6_gram90 : Tree 12 := .close 7 0x312032a5a273a753325021505130
private theorem box11439_6_gram90_checked : box11439_6_gram90.checkToFrom row11439Orientation.signs (fun _ => false) box11439_6_gram88_right = true :=
  Tree.checkToFrom_close_eq box11439_6_gram90_run (by decide +kernel)

def box11439_6_gram88 : Tree 12 := .split 8 0x51203210213032102130321021505130 3 5 (-43352836386112) box11439_6_gram89 box11439_6_gram90
private theorem box11439_6_gram88_checked : box11439_6_gram88.checkToFrom row11439Orientation.signs (fun _ => false) box11439_6_gram86_right = true :=
  Tree.checkToFrom_split_eq box11439_6_gram88_run box11439_6_gram88_left_eq box11439_6_gram88_right_eq box11439_6_gram89_checked box11439_6_gram90_checked

def box11439_6_gram86 : Tree 12 := .split 0 0x0 0 5 (66565018421401) box11439_6_gram87 box11439_6_gram88
private theorem box11439_6_gram86_checked : box11439_6_gram86.checkToFrom row11439Orientation.signs (fun _ => false) box11439_6_gram85_left = true :=
  Tree.checkToFrom_split_eq box11439_6_gram86_run box11439_6_gram86_left_eq box11439_6_gram86_right_eq box11439_6_gram87_checked box11439_6_gram88_checked

private theorem box11439_6_gram91_run : box11439_6_gram85_right.bind (run row11439Orientation.signs 0 0x0) = box11439_6_gram85_right :=
  run_from_zero row11439Orientation.signs 0 box11439_6_gram85_right

private def box11439_6_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_6_gram85_right 0 0 0 5 (66565018421401) false).map Grid.toRows)
private def box11439_6_gram91_left : Option (Grid 12) := box11439_6_gram91_leftRows.map Grid.ofRows
private theorem box11439_6_gram91_left_eq : splitChild? row11439Orientation.signs box11439_6_gram85_right 0 0 0 5 (66565018421401) false = box11439_6_gram91_left := by decide +kernel

private def box11439_6_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_6_gram85_right 0 0 0 5 (66565018421401) true).map Grid.toRows)
private def box11439_6_gram91_right : Option (Grid 12) := box11439_6_gram91_rightRows.map Grid.ofRows
private theorem box11439_6_gram91_right_eq : splitChild? row11439Orientation.signs box11439_6_gram85_right 0 0 0 5 (66565018421401) true = box11439_6_gram91_right := by decide +kernel

private def box11439_6_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_6_gram91_left.bind (run row11439Orientation.signs 3 0x312021505130))).map Grid.toRows)
private def box11439_6_gram92_run0 : Option (Grid 12) := box11439_6_gram92_run0Rows.map Grid.ofRows
private theorem box11439_6_gram92_run0_eq : (box11439_6_gram91_left.bind (run row11439Orientation.signs 3 0x312021505130)) = box11439_6_gram92_run0 := by decide +kernel

private theorem box11439_6_gram92_run : box11439_6_gram91_left.bind (run row11439Orientation.signs 3 0x312021505130) = box11439_6_gram92_run0 :=
  box11439_6_gram92_run0_eq

def box11439_6_gram92 : Tree 12 := .close 3 0x312021505130
private theorem box11439_6_gram92_checked : box11439_6_gram92.checkToFrom row11439Orientation.signs (fun _ => false) box11439_6_gram91_left = true :=
  Tree.checkToFrom_close_eq box11439_6_gram92_run (by decide +kernel)

private def box11439_6_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_6_gram91_right.bind (run row11439Orientation.signs 7 0x3210213032102130321021505130))).map Grid.toRows)
private def box11439_6_gram93_run0 : Option (Grid 12) := box11439_6_gram93_run0Rows.map Grid.ofRows
private theorem box11439_6_gram93_run0_eq : (box11439_6_gram91_right.bind (run row11439Orientation.signs 7 0x3210213032102130321021505130)) = box11439_6_gram93_run0 := by decide +kernel

private theorem box11439_6_gram93_run : box11439_6_gram91_right.bind (run row11439Orientation.signs 7 0x3210213032102130321021505130) = box11439_6_gram93_run0 :=
  box11439_6_gram93_run0_eq

private def box11439_6_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_6_gram93_run0 0 0 3 5 (-43352836386112) false).map Grid.toRows)
private def box11439_6_gram93_left : Option (Grid 12) := box11439_6_gram93_leftRows.map Grid.ofRows
private theorem box11439_6_gram93_left_eq : splitChild? row11439Orientation.signs box11439_6_gram93_run0 0 0 3 5 (-43352836386112) false = box11439_6_gram93_left := by decide +kernel

private def box11439_6_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_6_gram93_run0 0 0 3 5 (-43352836386112) true).map Grid.toRows)
private def box11439_6_gram93_right : Option (Grid 12) := box11439_6_gram93_rightRows.map Grid.ofRows
private theorem box11439_6_gram93_right_eq : splitChild? row11439Orientation.signs box11439_6_gram93_run0 0 0 3 5 (-43352836386112) true = box11439_6_gram93_right := by decide +kernel

private def box11439_6_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_6_gram93_left.bind (run row11439Orientation.signs 3 0x32a5a273a753))).map Grid.toRows)
private def box11439_6_gram94_run0 : Option (Grid 12) := box11439_6_gram94_run0Rows.map Grid.ofRows
private theorem box11439_6_gram94_run0_eq : (box11439_6_gram93_left.bind (run row11439Orientation.signs 3 0x32a5a273a753)) = box11439_6_gram94_run0 := by decide +kernel

private theorem box11439_6_gram94_run : box11439_6_gram93_left.bind (run row11439Orientation.signs 3 0x32a5a273a753) = box11439_6_gram94_run0 :=
  box11439_6_gram94_run0_eq

def box11439_6_gram94 : Tree 12 := .close 3 0x32a5a273a753
private theorem box11439_6_gram94_checked : box11439_6_gram94.checkToFrom row11439Orientation.signs (fun _ => false) box11439_6_gram93_left = true :=
  Tree.checkToFrom_close_eq box11439_6_gram94_run (by decide +kernel)

private def box11439_6_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_6_gram93_right.bind (run row11439Orientation.signs 4 0x215442a3a2535130))).map Grid.toRows)
private def box11439_6_gram95_run0 : Option (Grid 12) := box11439_6_gram95_run0Rows.map Grid.ofRows
private theorem box11439_6_gram95_run0_eq : (box11439_6_gram93_right.bind (run row11439Orientation.signs 4 0x215442a3a2535130)) = box11439_6_gram95_run0 := by decide +kernel

private theorem box11439_6_gram95_run : box11439_6_gram93_right.bind (run row11439Orientation.signs 4 0x215442a3a2535130) = box11439_6_gram95_run0 :=
  box11439_6_gram95_run0_eq

def box11439_6_gram95 : Tree 12 := .close 4 0x215442a3a2535130
private theorem box11439_6_gram95_checked : box11439_6_gram95.checkToFrom row11439Orientation.signs (fun _ => false) box11439_6_gram93_right = true :=
  Tree.checkToFrom_close_eq box11439_6_gram95_run (by decide +kernel)

def box11439_6_gram93 : Tree 12 := .split 7 0x3210213032102130321021505130 3 5 (-43352836386112) box11439_6_gram94 box11439_6_gram95
private theorem box11439_6_gram93_checked : box11439_6_gram93.checkToFrom row11439Orientation.signs (fun _ => false) box11439_6_gram91_right = true :=
  Tree.checkToFrom_split_eq box11439_6_gram93_run box11439_6_gram93_left_eq box11439_6_gram93_right_eq box11439_6_gram94_checked box11439_6_gram95_checked

def box11439_6_gram91 : Tree 12 := .split 0 0x0 0 5 (66565018421401) box11439_6_gram92 box11439_6_gram93
private theorem box11439_6_gram91_checked : box11439_6_gram91.checkToFrom row11439Orientation.signs (fun _ => false) box11439_6_gram85_right = true :=
  Tree.checkToFrom_split_eq box11439_6_gram91_run box11439_6_gram91_left_eq box11439_6_gram91_right_eq box11439_6_gram92_checked box11439_6_gram93_checked

def box11439_6_gram85 : Tree 12 := .split 0 0x0 3 10 (-66641564686245) box11439_6_gram86 box11439_6_gram91
private theorem box11439_6_gram85_checked : box11439_6_gram85.checkToFrom row11439Orientation.signs (fun _ => false) box11439_6_gram75_right = true :=
  Tree.checkToFrom_split_eq box11439_6_gram85_run box11439_6_gram85_left_eq box11439_6_gram85_right_eq box11439_6_gram86_checked box11439_6_gram91_checked

def box11439_6_gram75 : Tree 12 := .split 0 0x0 3 5 (-66641564686245) box11439_6_gram76 box11439_6_gram85
private theorem box11439_6_gram75_checked : box11439_6_gram75.checkToFrom row11439Orientation.signs (fun _ => false) box11439_6_gram74_left = true :=
  Tree.checkToFrom_split_eq box11439_6_gram75_run box11439_6_gram75_left_eq box11439_6_gram75_right_eq box11439_6_gram76_checked box11439_6_gram85_checked

private theorem box11439_6_gram96_run : box11439_6_gram74_right.bind (run row11439Orientation.signs 0 0x0) = box11439_6_gram74_right :=
  run_from_zero row11439Orientation.signs 0 box11439_6_gram74_right

private def box11439_6_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_6_gram74_right 0 0 3 5 (-66641564686245) false).map Grid.toRows)
private def box11439_6_gram96_left : Option (Grid 12) := box11439_6_gram96_leftRows.map Grid.ofRows
private theorem box11439_6_gram96_left_eq : splitChild? row11439Orientation.signs box11439_6_gram74_right 0 0 3 5 (-66641564686245) false = box11439_6_gram96_left := by decide +kernel

private def box11439_6_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_6_gram74_right 0 0 3 5 (-66641564686245) true).map Grid.toRows)
private def box11439_6_gram96_right : Option (Grid 12) := box11439_6_gram96_rightRows.map Grid.ofRows
private theorem box11439_6_gram96_right_eq : splitChild? row11439Orientation.signs box11439_6_gram74_right 0 0 3 5 (-66641564686245) true = box11439_6_gram96_right := by decide +kernel

private def box11439_6_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_6_gram96_left.bind (run row11439Orientation.signs 20 0x42a04230a42032a5a243a043a0524031425032404310a2435043403143104253a053405340314350))).map Grid.toRows)
private def box11439_6_gram97_run0 : Option (Grid 12) := box11439_6_gram97_run0Rows.map Grid.ofRows
private theorem box11439_6_gram97_run0_eq : (box11439_6_gram96_left.bind (run row11439Orientation.signs 20 0x42a04230a42032a5a243a043a0524031425032404310a2435043403143104253a053405340314350)) = box11439_6_gram97_run0 := by decide +kernel

private theorem box11439_6_gram97_run : box11439_6_gram96_left.bind (run row11439Orientation.signs 20 0x42a04230a42032a5a243a043a0524031425032404310a2435043403143104253a053405340314350) = box11439_6_gram97_run0 :=
  box11439_6_gram97_run0_eq

def box11439_6_gram97 : Tree 12 := .close 20 0x42a04230a42032a5a243a043a0524031425032404310a2435043403143104253a053405340314350
private theorem box11439_6_gram97_checked : box11439_6_gram97.checkToFrom row11439Orientation.signs (fun _ => false) box11439_6_gram96_left = true :=
  Tree.checkToFrom_close_eq box11439_6_gram97_run (by decide +kernel)

private def box11439_6_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_6_gram96_right.bind (run row11439Orientation.signs 2 0x32707053))).map Grid.toRows)
private def box11439_6_gram98_run0 : Option (Grid 12) := box11439_6_gram98_run0Rows.map Grid.ofRows
private theorem box11439_6_gram98_run0_eq : (box11439_6_gram96_right.bind (run row11439Orientation.signs 2 0x32707053)) = box11439_6_gram98_run0 := by decide +kernel

private theorem box11439_6_gram98_run : box11439_6_gram96_right.bind (run row11439Orientation.signs 2 0x32707053) = box11439_6_gram98_run0 :=
  box11439_6_gram98_run0_eq

private def box11439_6_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_6_gram98_run0 0 0 3 10 (-66641564686245) false).map Grid.toRows)
private def box11439_6_gram98_left : Option (Grid 12) := box11439_6_gram98_leftRows.map Grid.ofRows
private theorem box11439_6_gram98_left_eq : splitChild? row11439Orientation.signs box11439_6_gram98_run0 0 0 3 10 (-66641564686245) false = box11439_6_gram98_left := by decide +kernel

private def box11439_6_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_6_gram98_run0 0 0 3 10 (-66641564686245) true).map Grid.toRows)
private def box11439_6_gram98_right : Option (Grid 12) := box11439_6_gram98_rightRows.map Grid.ofRows
private theorem box11439_6_gram98_right_eq : splitChild? row11439Orientation.signs box11439_6_gram98_run0 0 0 3 10 (-66641564686245) true = box11439_6_gram98_right := by decide +kernel

private theorem box11439_6_gram99_run : box11439_6_gram98_left.bind (run row11439Orientation.signs 0 0x0) = box11439_6_gram98_left :=
  run_from_zero row11439Orientation.signs 0 box11439_6_gram98_left

private def box11439_6_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_6_gram98_left 0 0 0 5 (159566839092247) false).map Grid.toRows)
private def box11439_6_gram99_left : Option (Grid 12) := box11439_6_gram99_leftRows.map Grid.ofRows
private theorem box11439_6_gram99_left_eq : splitChild? row11439Orientation.signs box11439_6_gram98_left 0 0 0 5 (159566839092247) false = box11439_6_gram99_left := by decide +kernel

private def box11439_6_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_6_gram98_left 0 0 0 5 (159566839092247) true).map Grid.toRows)
private def box11439_6_gram99_right : Option (Grid 12) := box11439_6_gram99_rightRows.map Grid.ofRows
private theorem box11439_6_gram99_right_eq : splitChild? row11439Orientation.signs box11439_6_gram98_left 0 0 0 5 (159566839092247) true = box11439_6_gram99_right := by decide +kernel

private theorem box11439_6_gram100_run : box11439_6_gram99_left.bind (run row11439Orientation.signs 0 0x0) = box11439_6_gram99_left :=
  run_from_zero row11439Orientation.signs 0 box11439_6_gram99_left

private def box11439_6_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_6_gram99_left 0 0 3 5 (-43352836386112) false).map Grid.toRows)
private def box11439_6_gram100_left : Option (Grid 12) := box11439_6_gram100_leftRows.map Grid.ofRows
private theorem box11439_6_gram100_left_eq : splitChild? row11439Orientation.signs box11439_6_gram99_left 0 0 3 5 (-43352836386112) false = box11439_6_gram100_left := by decide +kernel

private def box11439_6_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_6_gram99_left 0 0 3 5 (-43352836386112) true).map Grid.toRows)
private def box11439_6_gram100_right : Option (Grid 12) := box11439_6_gram100_rightRows.map Grid.ofRows
private theorem box11439_6_gram100_right_eq : splitChild? row11439Orientation.signs box11439_6_gram99_left 0 0 3 5 (-43352836386112) true = box11439_6_gram100_right := by decide +kernel

private def box11439_6_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_6_gram100_left.bind (run row11439Orientation.signs 31 0x10a3a183a352a152a05251323241a240213032a5a243a043a052403132708170425043108753a24340314250431085a3a073a75342537053405340314350))).map Grid.toRows)
private def box11439_6_gram101_run0 : Option (Grid 12) := box11439_6_gram101_run0Rows.map Grid.ofRows
private theorem box11439_6_gram101_run0_eq : (box11439_6_gram100_left.bind (run row11439Orientation.signs 31 0x10a3a183a352a152a05251323241a240213032a5a243a043a052403132708170425043108753a24340314250431085a3a073a75342537053405340314350)) = box11439_6_gram101_run0 := by decide +kernel

private theorem box11439_6_gram101_run : box11439_6_gram100_left.bind (run row11439Orientation.signs 31 0x10a3a183a352a152a05251323241a240213032a5a243a043a052403132708170425043108753a24340314250431085a3a073a75342537053405340314350) = box11439_6_gram101_run0 :=
  box11439_6_gram101_run0_eq

def box11439_6_gram101 : Tree 12 := .close 31 0x10a3a183a352a152a05251323241a240213032a5a243a043a052403132708170425043108753a24340314250431085a3a073a75342537053405340314350
private theorem box11439_6_gram101_checked : box11439_6_gram101.checkToFrom row11439Orientation.signs (fun _ => false) box11439_6_gram100_left = true :=
  Tree.checkToFrom_close_eq box11439_6_gram101_run (by decide +kernel)

private def box11439_6_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_6_gram100_right.bind (run row11439Orientation.signs 4 0x4350425040314350))).map Grid.toRows)
private def box11439_6_gram102_run0 : Option (Grid 12) := box11439_6_gram102_run0Rows.map Grid.ofRows
private theorem box11439_6_gram102_run0_eq : (box11439_6_gram100_right.bind (run row11439Orientation.signs 4 0x4350425040314350)) = box11439_6_gram102_run0 := by decide +kernel

private theorem box11439_6_gram102_run : box11439_6_gram100_right.bind (run row11439Orientation.signs 4 0x4350425040314350) = box11439_6_gram102_run0 :=
  box11439_6_gram102_run0_eq

private def box11439_6_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_6_gram102_run0 0 0 3 10 (-89930292986378) false).map Grid.toRows)
private def box11439_6_gram102_left : Option (Grid 12) := box11439_6_gram102_leftRows.map Grid.ofRows
private theorem box11439_6_gram102_left_eq : splitChild? row11439Orientation.signs box11439_6_gram102_run0 0 0 3 10 (-89930292986378) false = box11439_6_gram102_left := by decide +kernel

private def box11439_6_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_6_gram102_run0 0 0 3 10 (-89930292986378) true).map Grid.toRows)
private def box11439_6_gram102_right : Option (Grid 12) := box11439_6_gram102_rightRows.map Grid.ofRows
private theorem box11439_6_gram102_right_eq : splitChild? row11439Orientation.signs box11439_6_gram102_run0 0 0 3 10 (-89930292986378) true = box11439_6_gram102_right := by decide +kernel

private def box11439_6_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_6_gram102_left.bind (run row11439Orientation.signs 12 0xa253324121304310425332414021213032a5a27676a5a753))).map Grid.toRows)
private def box11439_6_gram103_run0 : Option (Grid 12) := box11439_6_gram103_run0Rows.map Grid.ofRows
private theorem box11439_6_gram103_run0_eq : (box11439_6_gram102_left.bind (run row11439Orientation.signs 12 0xa253324121304310425332414021213032a5a27676a5a753)) = box11439_6_gram103_run0 := by decide +kernel

private theorem box11439_6_gram103_run : box11439_6_gram102_left.bind (run row11439Orientation.signs 12 0xa253324121304310425332414021213032a5a27676a5a753) = box11439_6_gram103_run0 :=
  box11439_6_gram103_run0_eq

def box11439_6_gram103 : Tree 12 := .close 12 0xa253324121304310425332414021213032a5a27676a5a753
private theorem box11439_6_gram103_checked : box11439_6_gram103.checkToFrom row11439Orientation.signs (fun _ => false) box11439_6_gram102_left = true :=
  Tree.checkToFrom_close_eq box11439_6_gram103_run (by decide +kernel)

private theorem box11439_6_gram104_run : box11439_6_gram102_right.bind (run row11439Orientation.signs 0 0x0) = box11439_6_gram102_right :=
  run_from_zero row11439Orientation.signs 0 box11439_6_gram102_right

private def box11439_6_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_6_gram102_right 0 0 0 5 (136316383924535) false).map Grid.toRows)
private def box11439_6_gram104_left : Option (Grid 12) := box11439_6_gram104_leftRows.map Grid.ofRows
private theorem box11439_6_gram104_left_eq : splitChild? row11439Orientation.signs box11439_6_gram102_right 0 0 0 5 (136316383924535) false = box11439_6_gram104_left := by decide +kernel

private def box11439_6_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_6_gram102_right 0 0 0 5 (136316383924535) true).map Grid.toRows)
private def box11439_6_gram104_right : Option (Grid 12) := box11439_6_gram104_rightRows.map Grid.ofRows
private theorem box11439_6_gram104_right_eq : splitChild? row11439Orientation.signs box11439_6_gram102_right 0 0 0 5 (136316383924535) true = box11439_6_gram104_right := by decide +kernel

private def box11439_6_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_6_gram104_left.bind (run row11439Orientation.signs 8 0xa253a243435042503250321021505130))).map Grid.toRows)
private def box11439_6_gram105_run0 : Option (Grid 12) := box11439_6_gram105_run0Rows.map Grid.ofRows
private theorem box11439_6_gram105_run0_eq : (box11439_6_gram104_left.bind (run row11439Orientation.signs 8 0xa253a243435042503250321021505130)) = box11439_6_gram105_run0 := by decide +kernel

private theorem box11439_6_gram105_run : box11439_6_gram104_left.bind (run row11439Orientation.signs 8 0xa253a243435042503250321021505130) = box11439_6_gram105_run0 :=
  box11439_6_gram105_run0_eq

def box11439_6_gram105 : Tree 12 := .close 8 0xa253a243435042503250321021505130
private theorem box11439_6_gram105_checked : box11439_6_gram105.checkToFrom row11439Orientation.signs (fun _ => false) box11439_6_gram104_left = true :=
  Tree.checkToFrom_close_eq box11439_6_gram105_run (by decide +kernel)

private def box11439_6_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_6_gram104_right.bind (run row11439Orientation.signs 9 0x432032a5a243403142504310405340314350))).map Grid.toRows)
private def box11439_6_gram106_run0 : Option (Grid 12) := box11439_6_gram106_run0Rows.map Grid.ofRows
private theorem box11439_6_gram106_run0_eq : (box11439_6_gram104_right.bind (run row11439Orientation.signs 9 0x432032a5a243403142504310405340314350)) = box11439_6_gram106_run0 := by decide +kernel

private theorem box11439_6_gram106_run : box11439_6_gram104_right.bind (run row11439Orientation.signs 9 0x432032a5a243403142504310405340314350) = box11439_6_gram106_run0 :=
  box11439_6_gram106_run0_eq

def box11439_6_gram106 : Tree 12 := .close 9 0x432032a5a243403142504310405340314350
private theorem box11439_6_gram106_checked : box11439_6_gram106.checkToFrom row11439Orientation.signs (fun _ => false) box11439_6_gram104_right = true :=
  Tree.checkToFrom_close_eq box11439_6_gram106_run (by decide +kernel)

def box11439_6_gram104 : Tree 12 := .split 0 0x0 0 5 (136316383924535) box11439_6_gram105 box11439_6_gram106
private theorem box11439_6_gram104_checked : box11439_6_gram104.checkToFrom row11439Orientation.signs (fun _ => false) box11439_6_gram102_right = true :=
  Tree.checkToFrom_split_eq box11439_6_gram104_run box11439_6_gram104_left_eq box11439_6_gram104_right_eq box11439_6_gram105_checked box11439_6_gram106_checked

def box11439_6_gram102 : Tree 12 := .split 4 0x4350425040314350 3 10 (-89930292986378) box11439_6_gram103 box11439_6_gram104
private theorem box11439_6_gram102_checked : box11439_6_gram102.checkToFrom row11439Orientation.signs (fun _ => false) box11439_6_gram100_right = true :=
  Tree.checkToFrom_split_eq box11439_6_gram102_run box11439_6_gram102_left_eq box11439_6_gram102_right_eq box11439_6_gram103_checked box11439_6_gram104_checked

def box11439_6_gram100 : Tree 12 := .split 0 0x0 3 5 (-43352836386112) box11439_6_gram101 box11439_6_gram102
private theorem box11439_6_gram100_checked : box11439_6_gram100.checkToFrom row11439Orientation.signs (fun _ => false) box11439_6_gram99_left = true :=
  Tree.checkToFrom_split_eq box11439_6_gram100_run box11439_6_gram100_left_eq box11439_6_gram100_right_eq box11439_6_gram101_checked box11439_6_gram102_checked

private def box11439_6_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_6_gram99_right.bind (run row11439Orientation.signs 9 0x432032a5a243403142504310405340314350))).map Grid.toRows)
private def box11439_6_gram107_run0 : Option (Grid 12) := box11439_6_gram107_run0Rows.map Grid.ofRows
private theorem box11439_6_gram107_run0_eq : (box11439_6_gram99_right.bind (run row11439Orientation.signs 9 0x432032a5a243403142504310405340314350)) = box11439_6_gram107_run0 := by decide +kernel

private theorem box11439_6_gram107_run : box11439_6_gram99_right.bind (run row11439Orientation.signs 9 0x432032a5a243403142504310405340314350) = box11439_6_gram107_run0 :=
  box11439_6_gram107_run0_eq

def box11439_6_gram107 : Tree 12 := .close 9 0x432032a5a243403142504310405340314350
private theorem box11439_6_gram107_checked : box11439_6_gram107.checkToFrom row11439Orientation.signs (fun _ => false) box11439_6_gram99_right = true :=
  Tree.checkToFrom_close_eq box11439_6_gram107_run (by decide +kernel)

def box11439_6_gram99 : Tree 12 := .split 0 0x0 0 5 (159566839092247) box11439_6_gram100 box11439_6_gram107
private theorem box11439_6_gram99_checked : box11439_6_gram99.checkToFrom row11439Orientation.signs (fun _ => false) box11439_6_gram98_left = true :=
  Tree.checkToFrom_split_eq box11439_6_gram99_run box11439_6_gram99_left_eq box11439_6_gram99_right_eq box11439_6_gram100_checked box11439_6_gram107_checked

private def box11439_6_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_6_gram98_right.bind (run row11439Orientation.signs 2 0x403143a5))).map Grid.toRows)
private def box11439_6_gram108_run0 : Option (Grid 12) := box11439_6_gram108_run0Rows.map Grid.ofRows
private theorem box11439_6_gram108_run0_eq : (box11439_6_gram98_right.bind (run row11439Orientation.signs 2 0x403143a5)) = box11439_6_gram108_run0 := by decide +kernel

private theorem box11439_6_gram108_run : box11439_6_gram98_right.bind (run row11439Orientation.signs 2 0x403143a5) = box11439_6_gram108_run0 :=
  box11439_6_gram108_run0_eq

private def box11439_6_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_6_gram108_run0 0 0 0 5 (159566839092247) false).map Grid.toRows)
private def box11439_6_gram108_left : Option (Grid 12) := box11439_6_gram108_leftRows.map Grid.ofRows
private theorem box11439_6_gram108_left_eq : splitChild? row11439Orientation.signs box11439_6_gram108_run0 0 0 0 5 (159566839092247) false = box11439_6_gram108_left := by decide +kernel

private def box11439_6_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_6_gram108_run0 0 0 0 5 (159566839092247) true).map Grid.toRows)
private def box11439_6_gram108_right : Option (Grid 12) := box11439_6_gram108_rightRows.map Grid.ofRows
private theorem box11439_6_gram108_right_eq : splitChild? row11439Orientation.signs box11439_6_gram108_run0 0 0 0 5 (159566839092247) true = box11439_6_gram108_right := by decide +kernel

private def box11439_6_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_6_gram108_left.bind (run row11439Orientation.signs 1 0x4250))).map Grid.toRows)
private def box11439_6_gram109_run0 : Option (Grid 12) := box11439_6_gram109_run0Rows.map Grid.ofRows
private theorem box11439_6_gram109_run0_eq : (box11439_6_gram108_left.bind (run row11439Orientation.signs 1 0x4250)) = box11439_6_gram109_run0 := by decide +kernel

private theorem box11439_6_gram109_run : box11439_6_gram108_left.bind (run row11439Orientation.signs 1 0x4250) = box11439_6_gram109_run0 :=
  box11439_6_gram109_run0_eq

private def box11439_6_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_6_gram109_run0 0 0 3 5 (-43352836386112) false).map Grid.toRows)
private def box11439_6_gram109_left : Option (Grid 12) := box11439_6_gram109_leftRows.map Grid.ofRows
private theorem box11439_6_gram109_left_eq : splitChild? row11439Orientation.signs box11439_6_gram109_run0 0 0 3 5 (-43352836386112) false = box11439_6_gram109_left := by decide +kernel

private def box11439_6_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_6_gram109_run0 0 0 3 5 (-43352836386112) true).map Grid.toRows)
private def box11439_6_gram109_right : Option (Grid 12) := box11439_6_gram109_rightRows.map Grid.ofRows
private theorem box11439_6_gram109_right_eq : splitChild? row11439Orientation.signs box11439_6_gram109_run0 0 0 3 5 (-43352836386112) true = box11439_6_gram109_right := by decide +kernel

private def box11439_6_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_6_gram109_left.bind (run row11439Orientation.signs 7 0x3241213043a532a5a275a7534253))).map Grid.toRows)
private def box11439_6_gram110_run0 : Option (Grid 12) := box11439_6_gram110_run0Rows.map Grid.ofRows
private theorem box11439_6_gram110_run0_eq : (box11439_6_gram109_left.bind (run row11439Orientation.signs 7 0x3241213043a532a5a275a7534253)) = box11439_6_gram110_run0 := by decide +kernel

private theorem box11439_6_gram110_run : box11439_6_gram109_left.bind (run row11439Orientation.signs 7 0x3241213043a532a5a275a7534253) = box11439_6_gram110_run0 :=
  box11439_6_gram110_run0_eq

def box11439_6_gram110 : Tree 12 := .close 7 0x3241213043a532a5a275a7534253
private theorem box11439_6_gram110_checked : box11439_6_gram110.checkToFrom row11439Orientation.signs (fun _ => false) box11439_6_gram109_left = true :=
  Tree.checkToFrom_close_eq box11439_6_gram110_run (by decide +kernel)

private def box11439_6_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_6_gram109_right.bind (run row11439Orientation.signs 3 0x425332707053))).map Grid.toRows)
private def box11439_6_gram111_run0 : Option (Grid 12) := box11439_6_gram111_run0Rows.map Grid.ofRows
private theorem box11439_6_gram111_run0_eq : (box11439_6_gram109_right.bind (run row11439Orientation.signs 3 0x425332707053)) = box11439_6_gram111_run0 := by decide +kernel

private theorem box11439_6_gram111_run : box11439_6_gram109_right.bind (run row11439Orientation.signs 3 0x425332707053) = box11439_6_gram111_run0 :=
  box11439_6_gram111_run0_eq

private def box11439_6_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_6_gram111_run0 0 0 3 10 (-43352836386112) false).map Grid.toRows)
private def box11439_6_gram111_left : Option (Grid 12) := box11439_6_gram111_leftRows.map Grid.ofRows
private theorem box11439_6_gram111_left_eq : splitChild? row11439Orientation.signs box11439_6_gram111_run0 0 0 3 10 (-43352836386112) false = box11439_6_gram111_left := by decide +kernel

private def box11439_6_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_6_gram111_run0 0 0 3 10 (-43352836386112) true).map Grid.toRows)
private def box11439_6_gram111_right : Option (Grid 12) := box11439_6_gram111_rightRows.map Grid.ofRows
private theorem box11439_6_gram111_right_eq : splitChild? row11439Orientation.signs box11439_6_gram111_run0 0 0 3 10 (-43352836386112) true = box11439_6_gram111_right := by decide +kernel

private theorem box11439_6_gram112_run : box11439_6_gram111_left.bind (run row11439Orientation.signs 0 0x0) = box11439_6_gram111_left :=
  run_from_zero row11439Orientation.signs 0 box11439_6_gram111_left

private def box11439_6_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_6_gram111_left 0 0 0 5 (136316383924535) false).map Grid.toRows)
private def box11439_6_gram112_left : Option (Grid 12) := box11439_6_gram112_leftRows.map Grid.ofRows
private theorem box11439_6_gram112_left_eq : splitChild? row11439Orientation.signs box11439_6_gram111_left 0 0 0 5 (136316383924535) false = box11439_6_gram112_left := by decide +kernel

private def box11439_6_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_6_gram111_left 0 0 0 5 (136316383924535) true).map Grid.toRows)
private def box11439_6_gram112_right : Option (Grid 12) := box11439_6_gram112_rightRows.map Grid.ofRows
private theorem box11439_6_gram112_right_eq : splitChild? row11439Orientation.signs box11439_6_gram111_left 0 0 0 5 (136316383924535) true = box11439_6_gram112_right := by decide +kernel

private def box11439_6_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_6_gram112_left.bind (run row11439Orientation.signs 10 0xa432432143504250325021303210405121505130))).map Grid.toRows)
private def box11439_6_gram113_run0 : Option (Grid 12) := box11439_6_gram113_run0Rows.map Grid.ofRows
private theorem box11439_6_gram113_run0_eq : (box11439_6_gram112_left.bind (run row11439Orientation.signs 10 0xa432432143504250325021303210405121505130)) = box11439_6_gram113_run0 := by decide +kernel

private theorem box11439_6_gram113_run : box11439_6_gram112_left.bind (run row11439Orientation.signs 10 0xa432432143504250325021303210405121505130) = box11439_6_gram113_run0 :=
  box11439_6_gram113_run0_eq

def box11439_6_gram113 : Tree 12 := .close 10 0xa432432143504250325021303210405121505130
private theorem box11439_6_gram113_checked : box11439_6_gram113.checkToFrom row11439Orientation.signs (fun _ => false) box11439_6_gram112_left = true :=
  Tree.checkToFrom_close_eq box11439_6_gram113_run (by decide +kernel)

private def box11439_6_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_6_gram112_right.bind (run row11439Orientation.signs 6 0x3241213032a5a24343504250))).map Grid.toRows)
private def box11439_6_gram114_run0 : Option (Grid 12) := box11439_6_gram114_run0Rows.map Grid.ofRows
private theorem box11439_6_gram114_run0_eq : (box11439_6_gram112_right.bind (run row11439Orientation.signs 6 0x3241213032a5a24343504250)) = box11439_6_gram114_run0 := by decide +kernel

private theorem box11439_6_gram114_run : box11439_6_gram112_right.bind (run row11439Orientation.signs 6 0x3241213032a5a24343504250) = box11439_6_gram114_run0 :=
  box11439_6_gram114_run0_eq

def box11439_6_gram114 : Tree 12 := .close 6 0x3241213032a5a24343504250
private theorem box11439_6_gram114_checked : box11439_6_gram114.checkToFrom row11439Orientation.signs (fun _ => false) box11439_6_gram112_right = true :=
  Tree.checkToFrom_close_eq box11439_6_gram114_run (by decide +kernel)

def box11439_6_gram112 : Tree 12 := .split 0 0x0 0 5 (136316383924535) box11439_6_gram113 box11439_6_gram114
private theorem box11439_6_gram112_checked : box11439_6_gram112.checkToFrom row11439Orientation.signs (fun _ => false) box11439_6_gram111_left = true :=
  Tree.checkToFrom_split_eq box11439_6_gram112_run box11439_6_gram112_left_eq box11439_6_gram112_right_eq box11439_6_gram113_checked box11439_6_gram114_checked

private def box11439_6_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_6_gram111_right.bind (run row11439Orientation.signs 5 0x3241213032a5a24343a5))).map Grid.toRows)
private def box11439_6_gram115_run0 : Option (Grid 12) := box11439_6_gram115_run0Rows.map Grid.ofRows
private theorem box11439_6_gram115_run0_eq : (box11439_6_gram111_right.bind (run row11439Orientation.signs 5 0x3241213032a5a24343a5)) = box11439_6_gram115_run0 := by decide +kernel

private theorem box11439_6_gram115_run : box11439_6_gram111_right.bind (run row11439Orientation.signs 5 0x3241213032a5a24343a5) = box11439_6_gram115_run0 :=
  box11439_6_gram115_run0_eq

def box11439_6_gram115 : Tree 12 := .close 5 0x3241213032a5a24343a5
private theorem box11439_6_gram115_checked : box11439_6_gram115.checkToFrom row11439Orientation.signs (fun _ => false) box11439_6_gram111_right = true :=
  Tree.checkToFrom_close_eq box11439_6_gram115_run (by decide +kernel)

def box11439_6_gram111 : Tree 12 := .split 3 0x425332707053 3 10 (-43352836386112) box11439_6_gram112 box11439_6_gram115
private theorem box11439_6_gram111_checked : box11439_6_gram111.checkToFrom row11439Orientation.signs (fun _ => false) box11439_6_gram109_right = true :=
  Tree.checkToFrom_split_eq box11439_6_gram111_run box11439_6_gram111_left_eq box11439_6_gram111_right_eq box11439_6_gram112_checked box11439_6_gram115_checked

def box11439_6_gram109 : Tree 12 := .split 1 0x4250 3 5 (-43352836386112) box11439_6_gram110 box11439_6_gram111
private theorem box11439_6_gram109_checked : box11439_6_gram109.checkToFrom row11439Orientation.signs (fun _ => false) box11439_6_gram108_left = true :=
  Tree.checkToFrom_split_eq box11439_6_gram109_run box11439_6_gram109_left_eq box11439_6_gram109_right_eq box11439_6_gram110_checked box11439_6_gram111_checked

private def box11439_6_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_6_gram108_right.bind (run row11439Orientation.signs 9 0xa43232412170425043104053705240314350))).map Grid.toRows)
private def box11439_6_gram116_run0 : Option (Grid 12) := box11439_6_gram116_run0Rows.map Grid.ofRows
private theorem box11439_6_gram116_run0_eq : (box11439_6_gram108_right.bind (run row11439Orientation.signs 9 0xa43232412170425043104053705240314350)) = box11439_6_gram116_run0 := by decide +kernel

private theorem box11439_6_gram116_run : box11439_6_gram108_right.bind (run row11439Orientation.signs 9 0xa43232412170425043104053705240314350) = box11439_6_gram116_run0 :=
  box11439_6_gram116_run0_eq

def box11439_6_gram116 : Tree 12 := .close 9 0xa43232412170425043104053705240314350
private theorem box11439_6_gram116_checked : box11439_6_gram116.checkToFrom row11439Orientation.signs (fun _ => false) box11439_6_gram108_right = true :=
  Tree.checkToFrom_close_eq box11439_6_gram116_run (by decide +kernel)

def box11439_6_gram108 : Tree 12 := .split 2 0x403143a5 0 5 (159566839092247) box11439_6_gram109 box11439_6_gram116
private theorem box11439_6_gram108_checked : box11439_6_gram108.checkToFrom row11439Orientation.signs (fun _ => false) box11439_6_gram98_right = true :=
  Tree.checkToFrom_split_eq box11439_6_gram108_run box11439_6_gram108_left_eq box11439_6_gram108_right_eq box11439_6_gram109_checked box11439_6_gram116_checked

def box11439_6_gram98 : Tree 12 := .split 2 0x32707053 3 10 (-66641564686245) box11439_6_gram99 box11439_6_gram108
private theorem box11439_6_gram98_checked : box11439_6_gram98.checkToFrom row11439Orientation.signs (fun _ => false) box11439_6_gram96_right = true :=
  Tree.checkToFrom_split_eq box11439_6_gram98_run box11439_6_gram98_left_eq box11439_6_gram98_right_eq box11439_6_gram99_checked box11439_6_gram108_checked

def box11439_6_gram96 : Tree 12 := .split 0 0x0 3 5 (-66641564686245) box11439_6_gram97 box11439_6_gram98
private theorem box11439_6_gram96_checked : box11439_6_gram96.checkToFrom row11439Orientation.signs (fun _ => false) box11439_6_gram74_right = true :=
  Tree.checkToFrom_split_eq box11439_6_gram96_run box11439_6_gram96_left_eq box11439_6_gram96_right_eq box11439_6_gram97_checked box11439_6_gram98_checked

def box11439_6_gram74 : Tree 12 := .split 0 0x0 0 5 (113065928756824) box11439_6_gram75 box11439_6_gram96
theorem box11439_6_gram74_checked : box11439_6_gram74.checkToFrom row11439Orientation.signs (fun _ => false) box11439_6_gram16_right = true :=
  Tree.checkToFrom_split_eq box11439_6_gram74_run box11439_6_gram74_left_eq box11439_6_gram74_right_eq box11439_6_gram75_checked box11439_6_gram96_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
