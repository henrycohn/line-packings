module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box02.Bounds

/-! # Gram checks for row 27686 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_2_gram71_run : box27686_2_gram70_left.bind (run row27686Orientation.signs 0 0x0) = box27686_2_gram70_left :=
  run_from_zero row27686Orientation.signs 0 box27686_2_gram70_left

private def box27686_2_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram70_left 0 0 1 7 (-156926711306594) false).map Grid.toRows)
private def box27686_2_gram71_left : Option (Grid 12) := box27686_2_gram71_leftRows.map Grid.ofRows
private theorem box27686_2_gram71_left_eq : splitChild? row27686Orientation.signs box27686_2_gram70_left 0 0 1 7 (-156926711306594) false = box27686_2_gram71_left := by decide +kernel

private def box27686_2_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram70_left 0 0 1 7 (-156926711306594) true).map Grid.toRows)
private def box27686_2_gram71_right : Option (Grid 12) := box27686_2_gram71_rightRows.map Grid.ofRows
private theorem box27686_2_gram71_right_eq : splitChild? row27686Orientation.signs box27686_2_gram70_left 0 0 1 7 (-156926711306594) true = box27686_2_gram71_right := by decide +kernel

private def box27686_2_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram71_left.bind (run row27686Orientation.signs 5 0x439191749740a4717031))).map Grid.toRows)
private def box27686_2_gram72_run0 : Option (Grid 12) := box27686_2_gram72_run0Rows.map Grid.ofRows
private theorem box27686_2_gram72_run0_eq : (box27686_2_gram71_left.bind (run row27686Orientation.signs 5 0x439191749740a4717031)) = box27686_2_gram72_run0 := by decide +kernel

private theorem box27686_2_gram72_run : box27686_2_gram71_left.bind (run row27686Orientation.signs 5 0x439191749740a4717031) = box27686_2_gram72_run0 :=
  box27686_2_gram72_run0_eq

private def box27686_2_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram72_run0 0 0 1 10 (156926711306594) false).map Grid.toRows)
private def box27686_2_gram72_left : Option (Grid 12) := box27686_2_gram72_leftRows.map Grid.ofRows
private theorem box27686_2_gram72_left_eq : splitChild? row27686Orientation.signs box27686_2_gram72_run0 0 0 1 10 (156926711306594) false = box27686_2_gram72_left := by decide +kernel

private def box27686_2_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram72_run0 0 0 1 10 (156926711306594) true).map Grid.toRows)
private def box27686_2_gram72_right : Option (Grid 12) := box27686_2_gram72_rightRows.map Grid.ofRows
private theorem box27686_2_gram72_right_eq : splitChild? row27686Orientation.signs box27686_2_gram72_run0 0 0 1 10 (156926711306594) true = box27686_2_gram72_right := by decide +kernel

private def box27686_2_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram72_left.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
private def box27686_2_gram73_run0 : Option (Grid 12) := box27686_2_gram73_run0Rows.map Grid.ofRows
private theorem box27686_2_gram73_run0_eq : (box27686_2_gram72_left.bind (run row27686Orientation.signs 1 0xa471)) = box27686_2_gram73_run0 := by decide +kernel

private theorem box27686_2_gram73_run : box27686_2_gram72_left.bind (run row27686Orientation.signs 1 0xa471) = box27686_2_gram73_run0 :=
  box27686_2_gram73_run0_eq

private def box27686_2_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram73_run0 0 0 3 7 (-62523397284809) false).map Grid.toRows)
private def box27686_2_gram73_left : Option (Grid 12) := box27686_2_gram73_leftRows.map Grid.ofRows
private theorem box27686_2_gram73_left_eq : splitChild? row27686Orientation.signs box27686_2_gram73_run0 0 0 3 7 (-62523397284809) false = box27686_2_gram73_left := by decide +kernel

private def box27686_2_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram73_run0 0 0 3 7 (-62523397284809) true).map Grid.toRows)
private def box27686_2_gram73_right : Option (Grid 12) := box27686_2_gram73_rightRows.map Grid.ofRows
private theorem box27686_2_gram73_right_eq : splitChild? row27686Orientation.signs box27686_2_gram73_run0 0 0 3 7 (-62523397284809) true = box27686_2_gram73_right := by decide +kernel

private def box27686_2_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram73_left.bind (run row27686Orientation.signs 2 0x43919173))).map Grid.toRows)
private def box27686_2_gram74_run0 : Option (Grid 12) := box27686_2_gram74_run0Rows.map Grid.ofRows
private theorem box27686_2_gram74_run0_eq : (box27686_2_gram73_left.bind (run row27686Orientation.signs 2 0x43919173)) = box27686_2_gram74_run0 := by decide +kernel

private theorem box27686_2_gram74_run : box27686_2_gram73_left.bind (run row27686Orientation.signs 2 0x43919173) = box27686_2_gram74_run0 :=
  box27686_2_gram74_run0_eq

private def box27686_2_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram74_run0 0 0 1 7 (-180634374152753) false).map Grid.toRows)
private def box27686_2_gram74_left : Option (Grid 12) := box27686_2_gram74_leftRows.map Grid.ofRows
private theorem box27686_2_gram74_left_eq : splitChild? row27686Orientation.signs box27686_2_gram74_run0 0 0 1 7 (-180634374152753) false = box27686_2_gram74_left := by decide +kernel

private def box27686_2_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram74_run0 0 0 1 7 (-180634374152753) true).map Grid.toRows)
private def box27686_2_gram74_right : Option (Grid 12) := box27686_2_gram74_rightRows.map Grid.ofRows
private theorem box27686_2_gram74_right_eq : splitChild? row27686Orientation.signs box27686_2_gram74_run0 0 0 1 7 (-180634374152753) true = box27686_2_gram74_right := by decide +kernel

private def box27686_2_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram74_left.bind (run row27686Orientation.signs 4 0x7410407373417031))).map Grid.toRows)
private def box27686_2_gram75_run0 : Option (Grid 12) := box27686_2_gram75_run0Rows.map Grid.ofRows
private theorem box27686_2_gram75_run0_eq : (box27686_2_gram74_left.bind (run row27686Orientation.signs 4 0x7410407373417031)) = box27686_2_gram75_run0 := by decide +kernel

private theorem box27686_2_gram75_run : box27686_2_gram74_left.bind (run row27686Orientation.signs 4 0x7410407373417031) = box27686_2_gram75_run0 :=
  box27686_2_gram75_run0_eq

def box27686_2_gram75 : Tree 12 := .close 4 0x7410407373417031
private theorem box27686_2_gram75_checked : box27686_2_gram75.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram74_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram75_run (by decide +kernel)

private def box27686_2_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram74_right.bind (run row27686Orientation.signs 1 0x7341))).map Grid.toRows)
private def box27686_2_gram76_run0 : Option (Grid 12) := box27686_2_gram76_run0Rows.map Grid.ofRows
private theorem box27686_2_gram76_run0_eq : (box27686_2_gram74_right.bind (run row27686Orientation.signs 1 0x7341)) = box27686_2_gram76_run0 := by decide +kernel

private theorem box27686_2_gram76_run : box27686_2_gram74_right.bind (run row27686Orientation.signs 1 0x7341) = box27686_2_gram76_run0 :=
  box27686_2_gram76_run0_eq

def box27686_2_gram76 : Tree 12 := .close 1 0x7341
private theorem box27686_2_gram76_checked : box27686_2_gram76.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram74_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram76_run (by decide +kernel)

def box27686_2_gram74 : Tree 12 := .split 2 0x43919173 1 7 (-180634374152753) box27686_2_gram75 box27686_2_gram76
private theorem box27686_2_gram74_checked : box27686_2_gram74.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram73_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram74_run box27686_2_gram74_left_eq box27686_2_gram74_right_eq box27686_2_gram75_checked box27686_2_gram76_checked

private def box27686_2_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram73_right.bind (run row27686Orientation.signs 2 0xa0414370))).map Grid.toRows)
private def box27686_2_gram77_run0 : Option (Grid 12) := box27686_2_gram77_run0Rows.map Grid.ofRows
private theorem box27686_2_gram77_run0_eq : (box27686_2_gram73_right.bind (run row27686Orientation.signs 2 0xa0414370)) = box27686_2_gram77_run0 := by decide +kernel

private theorem box27686_2_gram77_run : box27686_2_gram73_right.bind (run row27686Orientation.signs 2 0xa0414370) = box27686_2_gram77_run0 :=
  box27686_2_gram77_run0_eq

private def box27686_2_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram77_run0 0 0 1 7 (-180634374152753) false).map Grid.toRows)
private def box27686_2_gram77_left : Option (Grid 12) := box27686_2_gram77_leftRows.map Grid.ofRows
private theorem box27686_2_gram77_left_eq : splitChild? row27686Orientation.signs box27686_2_gram77_run0 0 0 1 7 (-180634374152753) false = box27686_2_gram77_left := by decide +kernel

private def box27686_2_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram77_run0 0 0 1 7 (-180634374152753) true).map Grid.toRows)
private def box27686_2_gram77_right : Option (Grid 12) := box27686_2_gram77_rightRows.map Grid.ofRows
private theorem box27686_2_gram77_right_eq : splitChild? row27686Orientation.signs box27686_2_gram77_run0 0 0 1 7 (-180634374152753) true = box27686_2_gram77_right := by decide +kernel

private def box27686_2_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram77_left.bind (run row27686Orientation.signs 20 0x73a8a354879354714371754198217521a47091709740923071302130321021a792733271a0717031))).map Grid.toRows)
private def box27686_2_gram78_run0 : Option (Grid 12) := box27686_2_gram78_run0Rows.map Grid.ofRows
private theorem box27686_2_gram78_run0_eq : (box27686_2_gram77_left.bind (run row27686Orientation.signs 20 0x73a8a354879354714371754198217521a47091709740923071302130321021a792733271a0717031)) = box27686_2_gram78_run0 := by decide +kernel

private theorem box27686_2_gram78_run : box27686_2_gram77_left.bind (run row27686Orientation.signs 20 0x73a8a354879354714371754198217521a47091709740923071302130321021a792733271a0717031) = box27686_2_gram78_run0 :=
  box27686_2_gram78_run0_eq

def box27686_2_gram78 : Tree 12 := .close 20 0x73a8a354879354714371754198217521a47091709740923071302130321021a792733271a0717031
private theorem box27686_2_gram78_checked : box27686_2_gram78.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram77_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram78_run (by decide +kernel)

private def box27686_2_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram77_right.bind (run row27686Orientation.signs 17 0x73a887939831914073a8879391739831974091737031403197409073437173417031))).map Grid.toRows)
private def box27686_2_gram79_run0 : Option (Grid 12) := box27686_2_gram79_run0Rows.map Grid.ofRows
private theorem box27686_2_gram79_run0_eq : (box27686_2_gram77_right.bind (run row27686Orientation.signs 17 0x73a887939831914073a8879391739831974091737031403197409073437173417031)) = box27686_2_gram79_run0 := by decide +kernel

private theorem box27686_2_gram79_run : box27686_2_gram77_right.bind (run row27686Orientation.signs 17 0x73a887939831914073a8879391739831974091737031403197409073437173417031) = box27686_2_gram79_run0 :=
  box27686_2_gram79_run0_eq

def box27686_2_gram79 : Tree 12 := .close 17 0x73a887939831914073a8879391739831974091737031403197409073437173417031
private theorem box27686_2_gram79_checked : box27686_2_gram79.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram77_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram79_run (by decide +kernel)

def box27686_2_gram77 : Tree 12 := .split 2 0xa0414370 1 7 (-180634374152753) box27686_2_gram78 box27686_2_gram79
private theorem box27686_2_gram77_checked : box27686_2_gram77.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram73_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram77_run box27686_2_gram77_left_eq box27686_2_gram77_right_eq box27686_2_gram78_checked box27686_2_gram79_checked

def box27686_2_gram73 : Tree 12 := .split 1 0xa471 3 7 (-62523397284809) box27686_2_gram74 box27686_2_gram77
private theorem box27686_2_gram73_checked : box27686_2_gram73.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram72_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram73_run box27686_2_gram73_left_eq box27686_2_gram73_right_eq box27686_2_gram74_checked box27686_2_gram77_checked

private def box27686_2_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram72_right.bind (run row27686Orientation.signs 30 0x73a88793974073a887937031974073a88793703173a88793974073a8879370314031987080a3437173414375a07487a375a354a1a471a451a351a041))).map Grid.toRows)
private def box27686_2_gram80_run0 : Option (Grid 12) := box27686_2_gram80_run0Rows.map Grid.ofRows
private theorem box27686_2_gram80_run0_eq : (box27686_2_gram72_right.bind (run row27686Orientation.signs 30 0x73a88793974073a887937031974073a88793703173a88793974073a8879370314031987080a3437173414375a07487a375a354a1a471a451a351a041)) = box27686_2_gram80_run0 := by decide +kernel

private theorem box27686_2_gram80_run : box27686_2_gram72_right.bind (run row27686Orientation.signs 30 0x73a88793974073a887937031974073a88793703173a88793974073a8879370314031987080a3437173414375a07487a375a354a1a471a451a351a041) = box27686_2_gram80_run0 :=
  box27686_2_gram80_run0_eq

def box27686_2_gram80 : Tree 12 := .close 30 0x73a88793974073a887937031974073a88793703173a88793974073a8879370314031987080a3437173414375a07487a375a354a1a471a451a351a041
private theorem box27686_2_gram80_checked : box27686_2_gram80.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram72_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram80_run (by decide +kernel)

def box27686_2_gram72 : Tree 12 := .split 5 0x439191749740a4717031 1 10 (156926711306594) box27686_2_gram73 box27686_2_gram80
private theorem box27686_2_gram72_checked : box27686_2_gram72.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram71_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram72_run box27686_2_gram72_left_eq box27686_2_gram72_right_eq box27686_2_gram73_checked box27686_2_gram80_checked

private theorem box27686_2_gram81_run : box27686_2_gram71_right.bind (run row27686Orientation.signs 0 0x0) = box27686_2_gram71_right :=
  run_from_zero row27686Orientation.signs 0 box27686_2_gram71_right

private def box27686_2_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram71_right 0 0 1 10 (156926711306594) false).map Grid.toRows)
private def box27686_2_gram81_left : Option (Grid 12) := box27686_2_gram81_leftRows.map Grid.ofRows
private theorem box27686_2_gram81_left_eq : splitChild? row27686Orientation.signs box27686_2_gram71_right 0 0 1 10 (156926711306594) false = box27686_2_gram81_left := by decide +kernel

private def box27686_2_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram71_right 0 0 1 10 (156926711306594) true).map Grid.toRows)
private def box27686_2_gram81_right : Option (Grid 12) := box27686_2_gram81_rightRows.map Grid.ofRows
private theorem box27686_2_gram81_right_eq : splitChild? row27686Orientation.signs box27686_2_gram71_right 0 0 1 10 (156926711306594) true = box27686_2_gram81_right := by decide +kernel

private def box27686_2_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram81_left.bind (run row27686Orientation.signs 8 0x4173714343717341437575a154a1a471))).map Grid.toRows)
private def box27686_2_gram82_run0 : Option (Grid 12) := box27686_2_gram82_run0Rows.map Grid.ofRows
private theorem box27686_2_gram82_run0_eq : (box27686_2_gram81_left.bind (run row27686Orientation.signs 8 0x4173714343717341437575a154a1a471)) = box27686_2_gram82_run0 := by decide +kernel

private theorem box27686_2_gram82_run : box27686_2_gram81_left.bind (run row27686Orientation.signs 8 0x4173714343717341437575a154a1a471) = box27686_2_gram82_run0 :=
  box27686_2_gram82_run0_eq

def box27686_2_gram82 : Tree 12 := .close 8 0x4173714343717341437575a154a1a471
private theorem box27686_2_gram82_checked : box27686_2_gram82.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram81_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram82_run (by decide +kernel)

private def box27686_2_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram81_right.bind (run row27686Orientation.signs 8 0x4173714343717341437575a154a1a451))).map Grid.toRows)
private def box27686_2_gram83_run0 : Option (Grid 12) := box27686_2_gram83_run0Rows.map Grid.ofRows
private theorem box27686_2_gram83_run0_eq : (box27686_2_gram81_right.bind (run row27686Orientation.signs 8 0x4173714343717341437575a154a1a451)) = box27686_2_gram83_run0 := by decide +kernel

private theorem box27686_2_gram83_run : box27686_2_gram81_right.bind (run row27686Orientation.signs 8 0x4173714343717341437575a154a1a451) = box27686_2_gram83_run0 :=
  box27686_2_gram83_run0_eq

def box27686_2_gram83 : Tree 12 := .close 8 0x4173714343717341437575a154a1a451
private theorem box27686_2_gram83_checked : box27686_2_gram83.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram81_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram83_run (by decide +kernel)

def box27686_2_gram81 : Tree 12 := .split 0 0x0 1 10 (156926711306594) box27686_2_gram82 box27686_2_gram83
private theorem box27686_2_gram81_checked : box27686_2_gram81.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram71_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram81_run box27686_2_gram81_left_eq box27686_2_gram81_right_eq box27686_2_gram82_checked box27686_2_gram83_checked

def box27686_2_gram71 : Tree 12 := .split 0 0x0 1 7 (-156926711306594) box27686_2_gram72 box27686_2_gram81
theorem box27686_2_gram71_checked : box27686_2_gram71.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram70_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram71_run box27686_2_gram71_left_eq box27686_2_gram71_right_eq box27686_2_gram72_checked box27686_2_gram81_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
