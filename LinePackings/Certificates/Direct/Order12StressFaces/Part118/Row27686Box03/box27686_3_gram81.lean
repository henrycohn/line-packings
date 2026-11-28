module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box03.Bounds

/-! # Gram checks for row 27686 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_3_gram81_run : box27686_3_gram80_left.bind (run row27686Orientation.signs 0 0x0) = box27686_3_gram80_left :=
  run_from_zero row27686Orientation.signs 0 box27686_3_gram80_left

private def box27686_3_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram80_left 0 0 1 10 (157199288622896) false).map Grid.toRows)
private def box27686_3_gram81_left : Option (Grid 12) := box27686_3_gram81_leftRows.map Grid.ofRows
private theorem box27686_3_gram81_left_eq : splitChild? row27686Orientation.signs box27686_3_gram80_left 0 0 1 10 (157199288622896) false = box27686_3_gram81_left := by decide +kernel

private def box27686_3_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram80_left 0 0 1 10 (157199288622896) true).map Grid.toRows)
private def box27686_3_gram81_right : Option (Grid 12) := box27686_3_gram81_rightRows.map Grid.ofRows
private theorem box27686_3_gram81_right_eq : splitChild? row27686Orientation.signs box27686_3_gram80_left 0 0 1 10 (157199288622896) true = box27686_3_gram81_right := by decide +kernel

private theorem box27686_3_gram82_run : box27686_3_gram81_left.bind (run row27686Orientation.signs 0 0x0) = box27686_3_gram81_left :=
  run_from_zero row27686Orientation.signs 0 box27686_3_gram81_left

private def box27686_3_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram81_left 0 0 1 7 (-157199288622897) false).map Grid.toRows)
private def box27686_3_gram82_left : Option (Grid 12) := box27686_3_gram82_leftRows.map Grid.ofRows
private theorem box27686_3_gram82_left_eq : splitChild? row27686Orientation.signs box27686_3_gram81_left 0 0 1 7 (-157199288622897) false = box27686_3_gram82_left := by decide +kernel

private def box27686_3_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram81_left 0 0 1 7 (-157199288622897) true).map Grid.toRows)
private def box27686_3_gram82_right : Option (Grid 12) := box27686_3_gram82_rightRows.map Grid.ofRows
private theorem box27686_3_gram82_right_eq : splitChild? row27686Orientation.signs box27686_3_gram81_left 0 0 1 7 (-157199288622897) true = box27686_3_gram82_right := by decide +kernel

private def box27686_3_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram82_left.bind (run row27686Orientation.signs 10 0x97404375a974917475a154a1a471974175417031))).map Grid.toRows)
private def box27686_3_gram83_run0 : Option (Grid 12) := box27686_3_gram83_run0Rows.map Grid.ofRows
private theorem box27686_3_gram83_run0_eq : (box27686_3_gram82_left.bind (run row27686Orientation.signs 10 0x97404375a974917475a154a1a471974175417031)) = box27686_3_gram83_run0 := by decide +kernel

private theorem box27686_3_gram83_run : box27686_3_gram82_left.bind (run row27686Orientation.signs 10 0x97404375a974917475a154a1a471974175417031) = box27686_3_gram83_run0 :=
  box27686_3_gram83_run0_eq

private def box27686_3_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram83_run0 0 0 3 7 (-62045199766556) false).map Grid.toRows)
private def box27686_3_gram83_left : Option (Grid 12) := box27686_3_gram83_leftRows.map Grid.ofRows
private theorem box27686_3_gram83_left_eq : splitChild? row27686Orientation.signs box27686_3_gram83_run0 0 0 3 7 (-62045199766556) false = box27686_3_gram83_left := by decide +kernel

private def box27686_3_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram83_run0 0 0 3 7 (-62045199766556) true).map Grid.toRows)
private def box27686_3_gram83_right : Option (Grid 12) := box27686_3_gram83_rightRows.map Grid.ofRows
private theorem box27686_3_gram83_right_eq : splitChild? row27686Orientation.signs box27686_3_gram83_run0 0 0 3 7 (-62045199766556) true = box27686_3_gram83_right := by decide +kernel

private def box27686_3_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram83_left.bind (run row27686Orientation.signs 11 0x8793a04198319173a051734150414391974091737031))).map Grid.toRows)
private def box27686_3_gram84_run0 : Option (Grid 12) := box27686_3_gram84_run0Rows.map Grid.ofRows
private theorem box27686_3_gram84_run0_eq : (box27686_3_gram83_left.bind (run row27686Orientation.signs 11 0x8793a04198319173a051734150414391974091737031)) = box27686_3_gram84_run0 := by decide +kernel

private theorem box27686_3_gram84_run : box27686_3_gram83_left.bind (run row27686Orientation.signs 11 0x8793a04198319173a051734150414391974091737031) = box27686_3_gram84_run0 :=
  box27686_3_gram84_run0_eq

private def box27686_3_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram84_run0 0 0 1 10 (133535555458154) false).map Grid.toRows)
private def box27686_3_gram84_left : Option (Grid 12) := box27686_3_gram84_leftRows.map Grid.ofRows
private theorem box27686_3_gram84_left_eq : splitChild? row27686Orientation.signs box27686_3_gram84_run0 0 0 1 10 (133535555458154) false = box27686_3_gram84_left := by decide +kernel

private def box27686_3_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram84_run0 0 0 1 10 (133535555458154) true).map Grid.toRows)
private def box27686_3_gram84_right : Option (Grid 12) := box27686_3_gram84_rightRows.map Grid.ofRows
private theorem box27686_3_gram84_right_eq : splitChild? row27686Orientation.signs box27686_3_gram84_run0 0 0 1 10 (133535555458154) true = box27686_3_gram84_right := by decide +kernel

private def box27686_3_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram84_left.bind (run row27686Orientation.signs 3 0x73a8a341a470))).map Grid.toRows)
private def box27686_3_gram85_run0 : Option (Grid 12) := box27686_3_gram85_run0Rows.map Grid.ofRows
private theorem box27686_3_gram85_run0_eq : (box27686_3_gram84_left.bind (run row27686Orientation.signs 3 0x73a8a341a470)) = box27686_3_gram85_run0 := by decide +kernel

private theorem box27686_3_gram85_run : box27686_3_gram84_left.bind (run row27686Orientation.signs 3 0x73a8a341a470) = box27686_3_gram85_run0 :=
  box27686_3_gram85_run0_eq

def box27686_3_gram85 : Tree 12 := .close 3 0x73a8a341a470
private theorem box27686_3_gram85_checked : box27686_3_gram85.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram84_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram85_run (by decide +kernel)

private def box27686_3_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram84_right.bind (run row27686Orientation.signs 10 0x73a8879373a88793987087a380a3a351a041a470))).map Grid.toRows)
private def box27686_3_gram86_run0 : Option (Grid 12) := box27686_3_gram86_run0Rows.map Grid.ofRows
private theorem box27686_3_gram86_run0_eq : (box27686_3_gram84_right.bind (run row27686Orientation.signs 10 0x73a8879373a88793987087a380a3a351a041a470)) = box27686_3_gram86_run0 := by decide +kernel

private theorem box27686_3_gram86_run : box27686_3_gram84_right.bind (run row27686Orientation.signs 10 0x73a8879373a88793987087a380a3a351a041a470) = box27686_3_gram86_run0 :=
  box27686_3_gram86_run0_eq

def box27686_3_gram86 : Tree 12 := .close 10 0x73a8879373a88793987087a380a3a351a041a470
private theorem box27686_3_gram86_checked : box27686_3_gram86.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram84_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram86_run (by decide +kernel)

def box27686_3_gram84 : Tree 12 := .split 11 0x8793a04198319173a051734150414391974091737031 1 10 (133535555458154) box27686_3_gram85 box27686_3_gram86
private theorem box27686_3_gram84_checked : box27686_3_gram84.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram83_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram84_run box27686_3_gram84_left_eq box27686_3_gram84_right_eq box27686_3_gram85_checked box27686_3_gram86_checked

private def box27686_3_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram83_right.bind (run row27686Orientation.signs 11 0x40314370974091739073403143704031437097407031))).map Grid.toRows)
private def box27686_3_gram87_run0 : Option (Grid 12) := box27686_3_gram87_run0Rows.map Grid.ofRows
private theorem box27686_3_gram87_run0_eq : (box27686_3_gram83_right.bind (run row27686Orientation.signs 11 0x40314370974091739073403143704031437097407031)) = box27686_3_gram87_run0 := by decide +kernel

private theorem box27686_3_gram87_run : box27686_3_gram83_right.bind (run row27686Orientation.signs 11 0x40314370974091739073403143704031437097407031) = box27686_3_gram87_run0 :=
  box27686_3_gram87_run0_eq

private def box27686_3_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram87_run0 0 0 1 10 (133535555458154) false).map Grid.toRows)
private def box27686_3_gram87_left : Option (Grid 12) := box27686_3_gram87_leftRows.map Grid.ofRows
private theorem box27686_3_gram87_left_eq : splitChild? row27686Orientation.signs box27686_3_gram87_run0 0 0 1 10 (133535555458154) false = box27686_3_gram87_left := by decide +kernel

private def box27686_3_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram87_run0 0 0 1 10 (133535555458154) true).map Grid.toRows)
private def box27686_3_gram87_right : Option (Grid 12) := box27686_3_gram87_rightRows.map Grid.ofRows
private theorem box27686_3_gram87_right_eq : splitChild? row27686Orientation.signs box27686_3_gram87_run0 0 0 1 10 (133535555458154) true = box27686_3_gram87_right := by decide +kernel

private def box27686_3_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram87_left.bind (run row27686Orientation.signs 32 0xa094a9839073a341a4909870437073a8a09787a380a38793a983a341a490987087a380a3a983a341a490a983987080a3a041a970a47087a3a051a341a041504154a18091a4714370))).map Grid.toRows)
private def box27686_3_gram88_run0 : Option (Grid 12) := box27686_3_gram88_run0Rows.map Grid.ofRows
private theorem box27686_3_gram88_run0_eq : (box27686_3_gram87_left.bind (run row27686Orientation.signs 32 0xa094a9839073a341a4909870437073a8a09787a380a38793a983a341a490987087a380a3a983a341a490a983987080a3a041a970a47087a3a051a341a041504154a18091a4714370)) = box27686_3_gram88_run0 := by decide +kernel

private def box27686_3_gram88_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram88_run0.bind (run row27686Orientation.signs 4 0xa094a9839073a341))).map Grid.toRows)
private def box27686_3_gram88_run32 : Option (Grid 12) := box27686_3_gram88_run32Rows.map Grid.ofRows
private theorem box27686_3_gram88_run32_eq : (box27686_3_gram88_run0.bind (run row27686Orientation.signs 4 0xa094a9839073a341)) = box27686_3_gram88_run32 := by decide +kernel

private theorem box27686_3_gram88_run : box27686_3_gram87_left.bind (run row27686Orientation.signs 36 0xa094a9839073a341a4909870437073a8a09787a380a38793a983a341a490987087a380a3a983a341a490a983987080a3a041a970a47087a3a051a341a041504154a18091a4714370) = box27686_3_gram88_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0xa094a9839073a341a4909870437073a8a09787a380a38793a983a341a490987087a380a3a983a341a490a983987080a3a041a970a47087a3a051a341a041504154a18091a4714370 box27686_3_gram88_run0_eq (box27686_3_gram88_run32_eq)

def box27686_3_gram88 : Tree 12 := .close 36 0xa094a9839073a341a4909870437073a8a09787a380a38793a983a341a490987087a380a3a983a341a490a983987080a3a041a970a47087a3a051a341a041504154a18091a4714370
private theorem box27686_3_gram88_checked : box27686_3_gram88.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram87_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram88_run (by decide +kernel)

private def box27686_3_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram87_right.bind (run row27686Orientation.signs 27 0x73a887939870974073a880a787939073703173a88793987080a780a38793a051a04150419870a47087a380a354a1a351a051a0415041))).map Grid.toRows)
private def box27686_3_gram89_run0 : Option (Grid 12) := box27686_3_gram89_run0Rows.map Grid.ofRows
private theorem box27686_3_gram89_run0_eq : (box27686_3_gram87_right.bind (run row27686Orientation.signs 27 0x73a887939870974073a880a787939073703173a88793987080a780a38793a051a04150419870a47087a380a354a1a351a051a0415041)) = box27686_3_gram89_run0 := by decide +kernel

private theorem box27686_3_gram89_run : box27686_3_gram87_right.bind (run row27686Orientation.signs 27 0x73a887939870974073a880a787939073703173a88793987080a780a38793a051a04150419870a47087a380a354a1a351a051a0415041) = box27686_3_gram89_run0 :=
  box27686_3_gram89_run0_eq

def box27686_3_gram89 : Tree 12 := .close 27 0x73a887939870974073a880a787939073703173a88793987080a780a38793a051a04150419870a47087a380a354a1a351a051a0415041
private theorem box27686_3_gram89_checked : box27686_3_gram89.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram87_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram89_run (by decide +kernel)

def box27686_3_gram87 : Tree 12 := .split 11 0x40314370974091739073403143704031437097407031 1 10 (133535555458154) box27686_3_gram88 box27686_3_gram89
private theorem box27686_3_gram87_checked : box27686_3_gram87.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram83_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram87_run box27686_3_gram87_left_eq box27686_3_gram87_right_eq box27686_3_gram88_checked box27686_3_gram89_checked

def box27686_3_gram83 : Tree 12 := .split 10 0x97404375a974917475a154a1a471974175417031 3 7 (-62045199766556) box27686_3_gram84 box27686_3_gram87
private theorem box27686_3_gram83_checked : box27686_3_gram83.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram82_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram83_run box27686_3_gram83_left_eq box27686_3_gram83_right_eq box27686_3_gram84_checked box27686_3_gram87_checked

private def box27686_3_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram82_right.bind (run row27686Orientation.signs 8 0x4173714343717341437575a154a1a471))).map Grid.toRows)
private def box27686_3_gram90_run0 : Option (Grid 12) := box27686_3_gram90_run0Rows.map Grid.ofRows
private theorem box27686_3_gram90_run0_eq : (box27686_3_gram82_right.bind (run row27686Orientation.signs 8 0x4173714343717341437575a154a1a471)) = box27686_3_gram90_run0 := by decide +kernel

private theorem box27686_3_gram90_run : box27686_3_gram82_right.bind (run row27686Orientation.signs 8 0x4173714343717341437575a154a1a471) = box27686_3_gram90_run0 :=
  box27686_3_gram90_run0_eq

def box27686_3_gram90 : Tree 12 := .close 8 0x4173714343717341437575a154a1a471
private theorem box27686_3_gram90_checked : box27686_3_gram90.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram82_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram90_run (by decide +kernel)

def box27686_3_gram82 : Tree 12 := .split 0 0x0 1 7 (-157199288622897) box27686_3_gram83 box27686_3_gram90
private theorem box27686_3_gram82_checked : box27686_3_gram82.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram81_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram82_run box27686_3_gram82_left_eq box27686_3_gram82_right_eq box27686_3_gram83_checked box27686_3_gram90_checked

private def box27686_3_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram81_right.bind (run row27686Orientation.signs 6 0xa031437575a354a1a451a351))).map Grid.toRows)
private def box27686_3_gram91_run0 : Option (Grid 12) := box27686_3_gram91_run0Rows.map Grid.ofRows
private theorem box27686_3_gram91_run0_eq : (box27686_3_gram81_right.bind (run row27686Orientation.signs 6 0xa031437575a354a1a451a351)) = box27686_3_gram91_run0 := by decide +kernel

private theorem box27686_3_gram91_run : box27686_3_gram81_right.bind (run row27686Orientation.signs 6 0xa031437575a354a1a451a351) = box27686_3_gram91_run0 :=
  box27686_3_gram91_run0_eq

private def box27686_3_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram91_run0 0 0 1 7 (-157199288622897) false).map Grid.toRows)
private def box27686_3_gram91_left : Option (Grid 12) := box27686_3_gram91_leftRows.map Grid.ofRows
private theorem box27686_3_gram91_left_eq : splitChild? row27686Orientation.signs box27686_3_gram91_run0 0 0 1 7 (-157199288622897) false = box27686_3_gram91_left := by decide +kernel

private def box27686_3_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram91_run0 0 0 1 7 (-157199288622897) true).map Grid.toRows)
private def box27686_3_gram91_right : Option (Grid 12) := box27686_3_gram91_rightRows.map Grid.ofRows
private theorem box27686_3_gram91_right_eq : splitChild? row27686Orientation.signs box27686_3_gram91_run0 0 0 1 7 (-157199288622897) true = box27686_3_gram91_right := by decide +kernel

private def box27686_3_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram91_left.bind (run row27686Orientation.signs 32 0x73a88793974073a8879390737031403173a8437575a38793974073a8879354717031974073a887937031974073a88793703140319870974080a34371734170314375a07487a3754173417031))).map Grid.toRows)
private def box27686_3_gram92_run0 : Option (Grid 12) := box27686_3_gram92_run0Rows.map Grid.ofRows
private theorem box27686_3_gram92_run0_eq : (box27686_3_gram91_left.bind (run row27686Orientation.signs 32 0x73a88793974073a8879390737031403173a8437575a38793974073a8879354717031974073a887937031974073a88793703140319870974080a34371734170314375a07487a3754173417031)) = box27686_3_gram92_run0 := by decide +kernel

private def box27686_3_gram92_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram92_run0.bind (run row27686Orientation.signs 6 0x73a88793974073a887939073))).map Grid.toRows)
private def box27686_3_gram92_run32 : Option (Grid 12) := box27686_3_gram92_run32Rows.map Grid.ofRows
private theorem box27686_3_gram92_run32_eq : (box27686_3_gram92_run0.bind (run row27686Orientation.signs 6 0x73a88793974073a887939073)) = box27686_3_gram92_run32 := by decide +kernel

private theorem box27686_3_gram92_run : box27686_3_gram91_left.bind (run row27686Orientation.signs 38 0x73a88793974073a8879390737031403173a8437575a38793974073a8879354717031974073a887937031974073a88793703140319870974080a34371734170314375a07487a3754173417031) = box27686_3_gram92_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x73a88793974073a8879390737031403173a8437575a38793974073a8879354717031974073a887937031974073a88793703140319870974080a34371734170314375a07487a3754173417031 box27686_3_gram92_run0_eq (box27686_3_gram92_run32_eq)

def box27686_3_gram92 : Tree 12 := .close 38 0x73a88793974073a8879390737031403173a8437575a38793974073a8879354717031974073a887937031974073a88793703140319870974080a34371734170314375a07487a3754173417031
private theorem box27686_3_gram92_checked : box27686_3_gram92.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram91_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram92_run (by decide +kernel)

private def box27686_3_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram91_right.bind (run row27686Orientation.signs 5 0x41737143734143717341))).map Grid.toRows)
private def box27686_3_gram93_run0 : Option (Grid 12) := box27686_3_gram93_run0Rows.map Grid.ofRows
private theorem box27686_3_gram93_run0_eq : (box27686_3_gram91_right.bind (run row27686Orientation.signs 5 0x41737143734143717341)) = box27686_3_gram93_run0 := by decide +kernel

private theorem box27686_3_gram93_run : box27686_3_gram91_right.bind (run row27686Orientation.signs 5 0x41737143734143717341) = box27686_3_gram93_run0 :=
  box27686_3_gram93_run0_eq

def box27686_3_gram93 : Tree 12 := .close 5 0x41737143734143717341
private theorem box27686_3_gram93_checked : box27686_3_gram93.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram91_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram93_run (by decide +kernel)

def box27686_3_gram91 : Tree 12 := .split 6 0xa031437575a354a1a451a351 1 7 (-157199288622897) box27686_3_gram92 box27686_3_gram93
private theorem box27686_3_gram91_checked : box27686_3_gram91.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram81_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram91_run box27686_3_gram91_left_eq box27686_3_gram91_right_eq box27686_3_gram92_checked box27686_3_gram93_checked

def box27686_3_gram81 : Tree 12 := .split 0 0x0 1 10 (157199288622896) box27686_3_gram82 box27686_3_gram91
theorem box27686_3_gram81_checked : box27686_3_gram81.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram80_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram81_run box27686_3_gram81_left_eq box27686_3_gram81_right_eq box27686_3_gram82_checked box27686_3_gram91_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
