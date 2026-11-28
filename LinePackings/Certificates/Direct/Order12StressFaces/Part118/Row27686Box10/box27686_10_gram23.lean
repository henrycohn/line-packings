module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box10.Bounds

/-! # Gram checks for row 27686 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_10_gram23_run : box27686_10_gram22_left.bind (run row27686Orientation.signs 0 0x0) = box27686_10_gram22_left :=
  run_from_zero row27686Orientation.signs 0 box27686_10_gram22_left

private def box27686_10_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram22_left 0 0 3 7 (-34613757986428) false).map Grid.toRows)
private def box27686_10_gram23_left : Option (Grid 12) := box27686_10_gram23_leftRows.map Grid.ofRows
private theorem box27686_10_gram23_left_eq : splitChild? row27686Orientation.signs box27686_10_gram22_left 0 0 3 7 (-34613757986428) false = box27686_10_gram23_left := by decide +kernel

private def box27686_10_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram22_left 0 0 3 7 (-34613757986428) true).map Grid.toRows)
private def box27686_10_gram23_right : Option (Grid 12) := box27686_10_gram23_rightRows.map Grid.ofRows
private theorem box27686_10_gram23_right_eq : splitChild? row27686Orientation.signs box27686_10_gram22_left 0 0 3 7 (-34613757986428) true = box27686_10_gram23_right := by decide +kernel

private theorem box27686_10_gram24_run : box27686_10_gram23_left.bind (run row27686Orientation.signs 0 0x0) = box27686_10_gram23_left :=
  run_from_zero row27686Orientation.signs 0 box27686_10_gram23_left

private def box27686_10_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram23_left 0 0 1 7 (-159110724029404) false).map Grid.toRows)
private def box27686_10_gram24_left : Option (Grid 12) := box27686_10_gram24_leftRows.map Grid.ofRows
private theorem box27686_10_gram24_left_eq : splitChild? row27686Orientation.signs box27686_10_gram23_left 0 0 1 7 (-159110724029404) false = box27686_10_gram24_left := by decide +kernel

private def box27686_10_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram23_left 0 0 1 7 (-159110724029404) true).map Grid.toRows)
private def box27686_10_gram24_right : Option (Grid 12) := box27686_10_gram24_rightRows.map Grid.ofRows
private theorem box27686_10_gram24_right_eq : splitChild? row27686Orientation.signs box27686_10_gram23_left 0 0 1 7 (-159110724029404) true = box27686_10_gram24_right := by decide +kernel

private def box27686_10_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram24_left.bind (run row27686Orientation.signs 7 0x4351974091745471974175417031))).map Grid.toRows)
private def box27686_10_gram25_run0 : Option (Grid 12) := box27686_10_gram25_run0Rows.map Grid.ofRows
private theorem box27686_10_gram25_run0_eq : (box27686_10_gram24_left.bind (run row27686Orientation.signs 7 0x4351974091745471974175417031)) = box27686_10_gram25_run0 := by decide +kernel

private theorem box27686_10_gram25_run : box27686_10_gram24_left.bind (run row27686Orientation.signs 7 0x4351974091745471974175417031) = box27686_10_gram25_run0 :=
  box27686_10_gram25_run0_eq

private def box27686_10_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram25_run0 0 0 1 10 (65692610834925) false).map Grid.toRows)
private def box27686_10_gram25_left : Option (Grid 12) := box27686_10_gram25_leftRows.map Grid.ofRows
private theorem box27686_10_gram25_left_eq : splitChild? row27686Orientation.signs box27686_10_gram25_run0 0 0 1 10 (65692610834925) false = box27686_10_gram25_left := by decide +kernel

private def box27686_10_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram25_run0 0 0 1 10 (65692610834925) true).map Grid.toRows)
private def box27686_10_gram25_right : Option (Grid 12) := box27686_10_gram25_rightRows.map Grid.ofRows
private theorem box27686_10_gram25_right_eq : splitChild? row27686Orientation.signs box27686_10_gram25_run0 0 0 1 10 (65692610834925) true = box27686_10_gram25_right := by decide +kernel

private def box27686_10_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram25_left.bind (run row27686Orientation.signs 32 0x73a88793a3419831974073a887939173a471a341734198317031a17491739740914071a4a47173417031403171a4a174a4714371734171a4a1744391a4719173974071a4a174a471703171a4a174a451))).map Grid.toRows)
private def box27686_10_gram26_run0 : Option (Grid 12) := box27686_10_gram26_run0Rows.map Grid.ofRows
private theorem box27686_10_gram26_run0_eq : (box27686_10_gram25_left.bind (run row27686Orientation.signs 32 0x73a88793a3419831974073a887939173a471a341734198317031a17491739740914071a4a47173417031403171a4a174a4714371734171a4a1744391a4719173974071a4a174a471703171a4a174a451)) = box27686_10_gram26_run0 := by decide +kernel

private def box27686_10_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram26_run0.bind (run row27686Orientation.signs 8 0x73a88793a3419831974073a887939173))).map Grid.toRows)
private def box27686_10_gram26_run32 : Option (Grid 12) := box27686_10_gram26_run32Rows.map Grid.ofRows
private theorem box27686_10_gram26_run32_eq : (box27686_10_gram26_run0.bind (run row27686Orientation.signs 8 0x73a88793a3419831974073a887939173)) = box27686_10_gram26_run32 := by decide +kernel

private theorem box27686_10_gram26_run : box27686_10_gram25_left.bind (run row27686Orientation.signs 40 0x73a88793a3419831974073a887939173a471a341734198317031a17491739740914071a4a47173417031403171a4a174a4714371734171a4a1744391a4719173974071a4a174a471703171a4a174a451) = box27686_10_gram26_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x73a88793a3419831974073a887939173a471a341734198317031a17491739740914071a4a47173417031403171a4a174a4714371734171a4a1744391a4719173974071a4a174a471703171a4a174a451 box27686_10_gram26_run0_eq (box27686_10_gram26_run32_eq)

def box27686_10_gram26 : Tree 12 := .close 40 0x73a88793a3419831974073a887939173a471a341734198317031a17491739740914071a4a47173417031403171a4a174a4714371734171a4a1744391a4719173974071a4a174a471703171a4a174a451
private theorem box27686_10_gram26_checked : box27686_10_gram26.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram25_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram26_run (by decide +kernel)

private theorem box27686_10_gram27_run : box27686_10_gram25_right.bind (run row27686Orientation.signs 0 0x0) = box27686_10_gram25_right :=
  run_from_zero row27686Orientation.signs 0 box27686_10_gram25_right

private def box27686_10_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram25_right 0 0 3 7 (-58657111847735) false).map Grid.toRows)
private def box27686_10_gram27_left : Option (Grid 12) := box27686_10_gram27_leftRows.map Grid.ofRows
private theorem box27686_10_gram27_left_eq : splitChild? row27686Orientation.signs box27686_10_gram25_right 0 0 3 7 (-58657111847735) false = box27686_10_gram27_left := by decide +kernel

private def box27686_10_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram25_right 0 0 3 7 (-58657111847735) true).map Grid.toRows)
private def box27686_10_gram27_right : Option (Grid 12) := box27686_10_gram27_rightRows.map Grid.ofRows
private theorem box27686_10_gram27_right_eq : splitChild? row27686Orientation.signs box27686_10_gram25_right 0 0 3 7 (-58657111847735) true = box27686_10_gram27_right := by decide +kernel

private def box27686_10_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram27_left.bind (run row27686Orientation.signs 14 0x73a8879373a88793a3417341983191734391a4719740713091737031))).map Grid.toRows)
private def box27686_10_gram28_run0 : Option (Grid 12) := box27686_10_gram28_run0Rows.map Grid.ofRows
private theorem box27686_10_gram28_run0_eq : (box27686_10_gram27_left.bind (run row27686Orientation.signs 14 0x73a8879373a88793a3417341983191734391a4719740713091737031)) = box27686_10_gram28_run0 := by decide +kernel

private theorem box27686_10_gram28_run : box27686_10_gram27_left.bind (run row27686Orientation.signs 14 0x73a8879373a88793a3417341983191734391a4719740713091737031) = box27686_10_gram28_run0 :=
  box27686_10_gram28_run0_eq

def box27686_10_gram28 : Tree 12 := .close 14 0x73a8879373a88793a3417341983191734391a4719740713091737031
private theorem box27686_10_gram28_checked : box27686_10_gram28.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram27_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram28_run (by decide +kernel)

private def box27686_10_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram27_right.bind (run row27686Orientation.signs 5 0x70317130703171307031))).map Grid.toRows)
private def box27686_10_gram29_run0 : Option (Grid 12) := box27686_10_gram29_run0Rows.map Grid.ofRows
private theorem box27686_10_gram29_run0_eq : (box27686_10_gram27_right.bind (run row27686Orientation.signs 5 0x70317130703171307031)) = box27686_10_gram29_run0 := by decide +kernel

private theorem box27686_10_gram29_run : box27686_10_gram27_right.bind (run row27686Orientation.signs 5 0x70317130703171307031) = box27686_10_gram29_run0 :=
  box27686_10_gram29_run0_eq

private def box27686_10_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram29_run0 0 0 1 10 (89047139133544) false).map Grid.toRows)
private def box27686_10_gram29_left : Option (Grid 12) := box27686_10_gram29_leftRows.map Grid.ofRows
private theorem box27686_10_gram29_left_eq : splitChild? row27686Orientation.signs box27686_10_gram29_run0 0 0 1 10 (89047139133544) false = box27686_10_gram29_left := by decide +kernel

private def box27686_10_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram29_run0 0 0 1 10 (89047139133544) true).map Grid.toRows)
private def box27686_10_gram29_right : Option (Grid 12) := box27686_10_gram29_rightRows.map Grid.ofRows
private theorem box27686_10_gram29_right_eq : splitChild? row27686Orientation.signs box27686_10_gram29_run0 0 0 1 10 (89047139133544) true = box27686_10_gram29_right := by decide +kernel

private def box27686_10_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram29_left.bind (run row27686Orientation.signs 11 0x73a887939870974087a380a3a073a341a0414370a471))).map Grid.toRows)
private def box27686_10_gram30_run0 : Option (Grid 12) := box27686_10_gram30_run0Rows.map Grid.ofRows
private theorem box27686_10_gram30_run0_eq : (box27686_10_gram29_left.bind (run row27686Orientation.signs 11 0x73a887939870974087a380a3a073a341a0414370a471)) = box27686_10_gram30_run0 := by decide +kernel

private theorem box27686_10_gram30_run : box27686_10_gram29_left.bind (run row27686Orientation.signs 11 0x73a887939870974087a380a3a073a341a0414370a471) = box27686_10_gram30_run0 :=
  box27686_10_gram30_run0_eq

def box27686_10_gram30 : Tree 12 := .close 11 0x73a887939870974087a380a3a073a341a0414370a471
private theorem box27686_10_gram30_checked : box27686_10_gram30.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram29_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram30_run (by decide +kernel)

private def box27686_10_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram29_right.bind (run row27686Orientation.signs 14 0x73a887939870974087a380a38091a341a041403143709173a4719740))).map Grid.toRows)
private def box27686_10_gram31_run0 : Option (Grid 12) := box27686_10_gram31_run0Rows.map Grid.ofRows
private theorem box27686_10_gram31_run0_eq : (box27686_10_gram29_right.bind (run row27686Orientation.signs 14 0x73a887939870974087a380a38091a341a041403143709173a4719740)) = box27686_10_gram31_run0 := by decide +kernel

private theorem box27686_10_gram31_run : box27686_10_gram29_right.bind (run row27686Orientation.signs 14 0x73a887939870974087a380a38091a341a041403143709173a4719740) = box27686_10_gram31_run0 :=
  box27686_10_gram31_run0_eq

def box27686_10_gram31 : Tree 12 := .close 14 0x73a887939870974087a380a38091a341a041403143709173a4719740
private theorem box27686_10_gram31_checked : box27686_10_gram31.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram29_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram31_run (by decide +kernel)

def box27686_10_gram29 : Tree 12 := .split 5 0x70317130703171307031 1 10 (89047139133544) box27686_10_gram30 box27686_10_gram31
private theorem box27686_10_gram29_checked : box27686_10_gram29.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram27_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram29_run box27686_10_gram29_left_eq box27686_10_gram29_right_eq box27686_10_gram30_checked box27686_10_gram31_checked

def box27686_10_gram27 : Tree 12 := .split 0 0x0 3 7 (-58657111847735) box27686_10_gram28 box27686_10_gram29
private theorem box27686_10_gram27_checked : box27686_10_gram27.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram25_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram27_run box27686_10_gram27_left_eq box27686_10_gram27_right_eq box27686_10_gram28_checked box27686_10_gram29_checked

def box27686_10_gram25 : Tree 12 := .split 7 0x4351974091745471974175417031 1 10 (65692610834925) box27686_10_gram26 box27686_10_gram27
private theorem box27686_10_gram25_checked : box27686_10_gram25.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram24_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram25_run box27686_10_gram25_left_eq box27686_10_gram25_right_eq box27686_10_gram26_checked box27686_10_gram27_checked

private def box27686_10_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram24_right.bind (run row27686Orientation.signs 1 0x5471))).map Grid.toRows)
private def box27686_10_gram32_run0 : Option (Grid 12) := box27686_10_gram32_run0Rows.map Grid.ofRows
private theorem box27686_10_gram32_run0_eq : (box27686_10_gram24_right.bind (run row27686Orientation.signs 1 0x5471)) = box27686_10_gram32_run0 := by decide +kernel

private theorem box27686_10_gram32_run : box27686_10_gram24_right.bind (run row27686Orientation.signs 1 0x5471) = box27686_10_gram32_run0 :=
  box27686_10_gram32_run0_eq

private def box27686_10_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram32_run0 0 0 1 10 (65692610834925) false).map Grid.toRows)
private def box27686_10_gram32_left : Option (Grid 12) := box27686_10_gram32_leftRows.map Grid.ofRows
private theorem box27686_10_gram32_left_eq : splitChild? row27686Orientation.signs box27686_10_gram32_run0 0 0 1 10 (65692610834925) false = box27686_10_gram32_left := by decide +kernel

private def box27686_10_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram32_run0 0 0 1 10 (65692610834925) true).map Grid.toRows)
private def box27686_10_gram32_right : Option (Grid 12) := box27686_10_gram32_rightRows.map Grid.ofRows
private theorem box27686_10_gram32_right_eq : splitChild? row27686Orientation.signs box27686_10_gram32_run0 0 0 1 10 (65692610834925) true = box27686_10_gram32_right := by decide +kernel

private def box27686_10_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram32_left.bind (run row27686Orientation.signs 2 0x75a154a1))).map Grid.toRows)
private def box27686_10_gram33_run0 : Option (Grid 12) := box27686_10_gram33_run0Rows.map Grid.ofRows
private theorem box27686_10_gram33_run0_eq : (box27686_10_gram32_left.bind (run row27686Orientation.signs 2 0x75a154a1)) = box27686_10_gram33_run0 := by decide +kernel

private theorem box27686_10_gram33_run : box27686_10_gram32_left.bind (run row27686Orientation.signs 2 0x75a154a1) = box27686_10_gram33_run0 :=
  box27686_10_gram33_run0_eq

private def box27686_10_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram33_run0 0 0 3 7 (-58657111847735) false).map Grid.toRows)
private def box27686_10_gram33_left : Option (Grid 12) := box27686_10_gram33_leftRows.map Grid.ofRows
private theorem box27686_10_gram33_left_eq : splitChild? row27686Orientation.signs box27686_10_gram33_run0 0 0 3 7 (-58657111847735) false = box27686_10_gram33_left := by decide +kernel

private def box27686_10_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram33_run0 0 0 3 7 (-58657111847735) true).map Grid.toRows)
private def box27686_10_gram33_right : Option (Grid 12) := box27686_10_gram33_rightRows.map Grid.ofRows
private theorem box27686_10_gram33_right_eq : splitChild? row27686Orientation.signs box27686_10_gram33_run0 0 0 3 7 (-58657111847735) true = box27686_10_gram33_right := by decide +kernel

private def box27686_10_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram33_left.bind (run row27686Orientation.signs 8 0x71434371734143919174973173414375))).map Grid.toRows)
private def box27686_10_gram34_run0 : Option (Grid 12) := box27686_10_gram34_run0Rows.map Grid.ofRows
private theorem box27686_10_gram34_run0_eq : (box27686_10_gram33_left.bind (run row27686Orientation.signs 8 0x71434371734143919174973173414375)) = box27686_10_gram34_run0 := by decide +kernel

private theorem box27686_10_gram34_run : box27686_10_gram33_left.bind (run row27686Orientation.signs 8 0x71434371734143919174973173414375) = box27686_10_gram34_run0 :=
  box27686_10_gram34_run0_eq

def box27686_10_gram34 : Tree 12 := .close 8 0x71434371734143919174973173414375
private theorem box27686_10_gram34_checked : box27686_10_gram34.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram33_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram34_run (by decide +kernel)

private theorem box27686_10_gram35_run : box27686_10_gram33_right.bind (run row27686Orientation.signs 0 0x0) = box27686_10_gram33_right :=
  run_from_zero row27686Orientation.signs 0 box27686_10_gram33_right

private def box27686_10_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram33_right 0 0 1 7 (-135756195730785) false).map Grid.toRows)
private def box27686_10_gram35_left : Option (Grid 12) := box27686_10_gram35_leftRows.map Grid.ofRows
private theorem box27686_10_gram35_left_eq : splitChild? row27686Orientation.signs box27686_10_gram33_right 0 0 1 7 (-135756195730785) false = box27686_10_gram35_left := by decide +kernel

private def box27686_10_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram33_right 0 0 1 7 (-135756195730785) true).map Grid.toRows)
private def box27686_10_gram35_right : Option (Grid 12) := box27686_10_gram35_rightRows.map Grid.ofRows
private theorem box27686_10_gram35_right_eq : splitChild? row27686Orientation.signs box27686_10_gram33_right 0 0 1 7 (-135756195730785) true = box27686_10_gram35_right := by decide +kernel

private def box27686_10_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram35_left.bind (run row27686Orientation.signs 7 0x73a8879191739740a37197417031))).map Grid.toRows)
private def box27686_10_gram36_run0 : Option (Grid 12) := box27686_10_gram36_run0Rows.map Grid.ofRows
private theorem box27686_10_gram36_run0_eq : (box27686_10_gram35_left.bind (run row27686Orientation.signs 7 0x73a8879191739740a37197417031)) = box27686_10_gram36_run0 := by decide +kernel

private theorem box27686_10_gram36_run : box27686_10_gram35_left.bind (run row27686Orientation.signs 7 0x73a8879191739740a37197417031) = box27686_10_gram36_run0 :=
  box27686_10_gram36_run0_eq

def box27686_10_gram36 : Tree 12 := .close 7 0x73a8879191739740a37197417031
private theorem box27686_10_gram36_checked : box27686_10_gram36.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram35_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram36_run (by decide +kernel)

private def box27686_10_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram35_right.bind (run row27686Orientation.signs 5 0x4173437143a7a471a371))).map Grid.toRows)
private def box27686_10_gram37_run0 : Option (Grid 12) := box27686_10_gram37_run0Rows.map Grid.ofRows
private theorem box27686_10_gram37_run0_eq : (box27686_10_gram35_right.bind (run row27686Orientation.signs 5 0x4173437143a7a471a371)) = box27686_10_gram37_run0 := by decide +kernel

private theorem box27686_10_gram37_run : box27686_10_gram35_right.bind (run row27686Orientation.signs 5 0x4173437143a7a471a371) = box27686_10_gram37_run0 :=
  box27686_10_gram37_run0_eq

def box27686_10_gram37 : Tree 12 := .close 5 0x4173437143a7a471a371
private theorem box27686_10_gram37_checked : box27686_10_gram37.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram35_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram37_run (by decide +kernel)

def box27686_10_gram35 : Tree 12 := .split 0 0x0 1 7 (-135756195730785) box27686_10_gram36 box27686_10_gram37
private theorem box27686_10_gram35_checked : box27686_10_gram35.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram33_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram35_run box27686_10_gram35_left_eq box27686_10_gram35_right_eq box27686_10_gram36_checked box27686_10_gram37_checked

def box27686_10_gram33 : Tree 12 := .split 2 0x75a154a1 3 7 (-58657111847735) box27686_10_gram34 box27686_10_gram35
private theorem box27686_10_gram33_checked : box27686_10_gram33.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram32_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram33_run box27686_10_gram33_left_eq box27686_10_gram33_right_eq box27686_10_gram34_checked box27686_10_gram35_checked

private def box27686_10_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram32_right.bind (run row27686Orientation.signs 3 0x75a154a1a471))).map Grid.toRows)
private def box27686_10_gram38_run0 : Option (Grid 12) := box27686_10_gram38_run0Rows.map Grid.ofRows
private theorem box27686_10_gram38_run0_eq : (box27686_10_gram32_right.bind (run row27686Orientation.signs 3 0x75a154a1a471)) = box27686_10_gram38_run0 := by decide +kernel

private theorem box27686_10_gram38_run : box27686_10_gram32_right.bind (run row27686Orientation.signs 3 0x75a154a1a471) = box27686_10_gram38_run0 :=
  box27686_10_gram38_run0_eq

private def box27686_10_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram38_run0 0 0 3 7 (-58657111847735) false).map Grid.toRows)
private def box27686_10_gram38_left : Option (Grid 12) := box27686_10_gram38_leftRows.map Grid.ofRows
private theorem box27686_10_gram38_left_eq : splitChild? row27686Orientation.signs box27686_10_gram38_run0 0 0 3 7 (-58657111847735) false = box27686_10_gram38_left := by decide +kernel

private def box27686_10_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram38_run0 0 0 3 7 (-58657111847735) true).map Grid.toRows)
private def box27686_10_gram38_right : Option (Grid 12) := box27686_10_gram38_rightRows.map Grid.ofRows
private theorem box27686_10_gram38_right_eq : splitChild? row27686Orientation.signs box27686_10_gram38_run0 0 0 3 7 (-58657111847735) true = box27686_10_gram38_right := by decide +kernel

private def box27686_10_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram38_left.bind (run row27686Orientation.signs 8 0x71434371734143919174973173414375))).map Grid.toRows)
private def box27686_10_gram39_run0 : Option (Grid 12) := box27686_10_gram39_run0Rows.map Grid.ofRows
private theorem box27686_10_gram39_run0_eq : (box27686_10_gram38_left.bind (run row27686Orientation.signs 8 0x71434371734143919174973173414375)) = box27686_10_gram39_run0 := by decide +kernel

private theorem box27686_10_gram39_run : box27686_10_gram38_left.bind (run row27686Orientation.signs 8 0x71434371734143919174973173414375) = box27686_10_gram39_run0 :=
  box27686_10_gram39_run0_eq

def box27686_10_gram39 : Tree 12 := .close 8 0x71434371734143919174973173414375
private theorem box27686_10_gram39_checked : box27686_10_gram39.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram38_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram39_run (by decide +kernel)

private theorem box27686_10_gram40_run : box27686_10_gram38_right.bind (run row27686Orientation.signs 0 0x0) = box27686_10_gram38_right :=
  run_from_zero row27686Orientation.signs 0 box27686_10_gram38_right

private def box27686_10_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram38_right 0 0 1 7 (-135756195730785) false).map Grid.toRows)
private def box27686_10_gram40_left : Option (Grid 12) := box27686_10_gram40_leftRows.map Grid.ofRows
private theorem box27686_10_gram40_left_eq : splitChild? row27686Orientation.signs box27686_10_gram38_right 0 0 1 7 (-135756195730785) false = box27686_10_gram40_left := by decide +kernel

private def box27686_10_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram38_right 0 0 1 7 (-135756195730785) true).map Grid.toRows)
private def box27686_10_gram40_right : Option (Grid 12) := box27686_10_gram40_rightRows.map Grid.ofRows
private theorem box27686_10_gram40_right_eq : splitChild? row27686Orientation.signs box27686_10_gram38_right 0 0 1 7 (-135756195730785) true = box27686_10_gram40_right := by decide +kernel

private def box27686_10_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram40_left.bind (run row27686Orientation.signs 12 0x73a88793a3419831917343714351974054a1a47197417031))).map Grid.toRows)
private def box27686_10_gram41_run0 : Option (Grid 12) := box27686_10_gram41_run0Rows.map Grid.ofRows
private theorem box27686_10_gram41_run0_eq : (box27686_10_gram40_left.bind (run row27686Orientation.signs 12 0x73a88793a3419831917343714351974054a1a47197417031)) = box27686_10_gram41_run0 := by decide +kernel

private theorem box27686_10_gram41_run : box27686_10_gram40_left.bind (run row27686Orientation.signs 12 0x73a88793a3419831917343714351974054a1a47197417031) = box27686_10_gram41_run0 :=
  box27686_10_gram41_run0_eq

def box27686_10_gram41 : Tree 12 := .close 12 0x73a88793a3419831917343714351974054a1a47197417031
private theorem box27686_10_gram41_checked : box27686_10_gram41.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram40_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram41_run (by decide +kernel)

private def box27686_10_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram40_right.bind (run row27686Orientation.signs 4 0x41734371437575a1))).map Grid.toRows)
private def box27686_10_gram42_run0 : Option (Grid 12) := box27686_10_gram42_run0Rows.map Grid.ofRows
private theorem box27686_10_gram42_run0_eq : (box27686_10_gram40_right.bind (run row27686Orientation.signs 4 0x41734371437575a1)) = box27686_10_gram42_run0 := by decide +kernel

private theorem box27686_10_gram42_run : box27686_10_gram40_right.bind (run row27686Orientation.signs 4 0x41734371437575a1) = box27686_10_gram42_run0 :=
  box27686_10_gram42_run0_eq

def box27686_10_gram42 : Tree 12 := .close 4 0x41734371437575a1
private theorem box27686_10_gram42_checked : box27686_10_gram42.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram40_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram42_run (by decide +kernel)

def box27686_10_gram40 : Tree 12 := .split 0 0x0 1 7 (-135756195730785) box27686_10_gram41 box27686_10_gram42
private theorem box27686_10_gram40_checked : box27686_10_gram40.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram38_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram40_run box27686_10_gram40_left_eq box27686_10_gram40_right_eq box27686_10_gram41_checked box27686_10_gram42_checked

def box27686_10_gram38 : Tree 12 := .split 3 0x75a154a1a471 3 7 (-58657111847735) box27686_10_gram39 box27686_10_gram40
private theorem box27686_10_gram38_checked : box27686_10_gram38.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram32_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram38_run box27686_10_gram38_left_eq box27686_10_gram38_right_eq box27686_10_gram39_checked box27686_10_gram40_checked

def box27686_10_gram32 : Tree 12 := .split 1 0x5471 1 10 (65692610834925) box27686_10_gram33 box27686_10_gram38
private theorem box27686_10_gram32_checked : box27686_10_gram32.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram24_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram32_run box27686_10_gram32_left_eq box27686_10_gram32_right_eq box27686_10_gram33_checked box27686_10_gram38_checked

def box27686_10_gram24 : Tree 12 := .split 0 0x0 1 7 (-159110724029404) box27686_10_gram25 box27686_10_gram32
private theorem box27686_10_gram24_checked : box27686_10_gram24.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram23_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram24_run box27686_10_gram24_left_eq box27686_10_gram24_right_eq box27686_10_gram25_checked box27686_10_gram32_checked

private theorem box27686_10_gram43_run : box27686_10_gram23_right.bind (run row27686Orientation.signs 0 0x0) = box27686_10_gram23_right :=
  run_from_zero row27686Orientation.signs 0 box27686_10_gram23_right

private def box27686_10_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram23_right 0 0 1 7 (-159110724029404) false).map Grid.toRows)
private def box27686_10_gram43_left : Option (Grid 12) := box27686_10_gram43_leftRows.map Grid.ofRows
private theorem box27686_10_gram43_left_eq : splitChild? row27686Orientation.signs box27686_10_gram23_right 0 0 1 7 (-159110724029404) false = box27686_10_gram43_left := by decide +kernel

private def box27686_10_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram23_right 0 0 1 7 (-159110724029404) true).map Grid.toRows)
private def box27686_10_gram43_right : Option (Grid 12) := box27686_10_gram43_rightRows.map Grid.ofRows
private theorem box27686_10_gram43_right_eq : splitChild? row27686Orientation.signs box27686_10_gram23_right 0 0 1 7 (-159110724029404) true = box27686_10_gram43_right := by decide +kernel

private def box27686_10_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram43_left.bind (run row27686Orientation.signs 8 0x9740923071302130321021a732717041))).map Grid.toRows)
private def box27686_10_gram44_run0 : Option (Grid 12) := box27686_10_gram44_run0Rows.map Grid.ofRows
private theorem box27686_10_gram44_run0_eq : (box27686_10_gram43_left.bind (run row27686Orientation.signs 8 0x9740923071302130321021a732717041)) = box27686_10_gram44_run0 := by decide +kernel

private theorem box27686_10_gram44_run : box27686_10_gram43_left.bind (run row27686Orientation.signs 8 0x9740923071302130321021a732717041) = box27686_10_gram44_run0 :=
  box27686_10_gram44_run0_eq

private def box27686_10_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram44_run0 0 0 1 10 (65866996346729) false).map Grid.toRows)
private def box27686_10_gram44_left : Option (Grid 12) := box27686_10_gram44_leftRows.map Grid.ofRows
private theorem box27686_10_gram44_left_eq : splitChild? row27686Orientation.signs box27686_10_gram44_run0 0 0 1 10 (65866996346729) false = box27686_10_gram44_left := by decide +kernel

private def box27686_10_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram44_run0 0 0 1 10 (65866996346729) true).map Grid.toRows)
private def box27686_10_gram44_right : Option (Grid 12) := box27686_10_gram44_rightRows.map Grid.ofRows
private theorem box27686_10_gram44_right_eq : splitChild? row27686Orientation.signs box27686_10_gram44_run0 0 0 1 10 (65866996346729) true = box27686_10_gram44_right := by decide +kernel

private def box27686_10_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram44_left.bind (run row27686Orientation.signs 12 0x52a77653a27170316320609771a4a1749073765375a1a471))).map Grid.toRows)
private def box27686_10_gram45_run0 : Option (Grid 12) := box27686_10_gram45_run0Rows.map Grid.ofRows
private theorem box27686_10_gram45_run0_eq : (box27686_10_gram44_left.bind (run row27686Orientation.signs 12 0x52a77653a27170316320609771a4a1749073765375a1a471)) = box27686_10_gram45_run0 := by decide +kernel

private theorem box27686_10_gram45_run : box27686_10_gram44_left.bind (run row27686Orientation.signs 12 0x52a77653a27170316320609771a4a1749073765375a1a471) = box27686_10_gram45_run0 :=
  box27686_10_gram45_run0_eq

private def box27686_10_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram45_run0 0 0 3 7 (-10570404125121) false).map Grid.toRows)
private def box27686_10_gram45_left : Option (Grid 12) := box27686_10_gram45_leftRows.map Grid.ofRows
private theorem box27686_10_gram45_left_eq : splitChild? row27686Orientation.signs box27686_10_gram45_run0 0 0 3 7 (-10570404125121) false = box27686_10_gram45_left := by decide +kernel

private def box27686_10_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram45_run0 0 0 3 7 (-10570404125121) true).map Grid.toRows)
private def box27686_10_gram45_right : Option (Grid 12) := box27686_10_gram45_rightRows.map Grid.ofRows
private theorem box27686_10_gram45_right_eq : splitChild? row27686Orientation.signs box27686_10_gram45_run0 0 0 3 7 (-10570404125121) true = box27686_10_gram45_right := by decide +kernel

private def box27686_10_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram45_left.bind (run row27686Orientation.signs 12 0x71a4a4714370974071a4a471703171a4a174a47171a4a471))).map Grid.toRows)
private def box27686_10_gram46_run0 : Option (Grid 12) := box27686_10_gram46_run0Rows.map Grid.ofRows
private theorem box27686_10_gram46_run0_eq : (box27686_10_gram45_left.bind (run row27686Orientation.signs 12 0x71a4a4714370974071a4a471703171a4a174a47171a4a471)) = box27686_10_gram46_run0 := by decide +kernel

private theorem box27686_10_gram46_run : box27686_10_gram45_left.bind (run row27686Orientation.signs 12 0x71a4a4714370974071a4a471703171a4a174a47171a4a471) = box27686_10_gram46_run0 :=
  box27686_10_gram46_run0_eq

private def box27686_10_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram46_run0 0 0 1 10 (43981222079686) false).map Grid.toRows)
private def box27686_10_gram46_left : Option (Grid 12) := box27686_10_gram46_leftRows.map Grid.ofRows
private theorem box27686_10_gram46_left_eq : splitChild? row27686Orientation.signs box27686_10_gram46_run0 0 0 1 10 (43981222079686) false = box27686_10_gram46_left := by decide +kernel

private def box27686_10_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram46_run0 0 0 1 10 (43981222079686) true).map Grid.toRows)
private def box27686_10_gram46_right : Option (Grid 12) := box27686_10_gram46_rightRows.map Grid.ofRows
private theorem box27686_10_gram46_right_eq : splitChild? row27686Orientation.signs box27686_10_gram46_run0 0 0 1 10 (43981222079686) true = box27686_10_gram46_right := by decide +kernel

private def box27686_10_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram46_left.bind (run row27686Orientation.signs 2 0x705275a1))).map Grid.toRows)
private def box27686_10_gram47_run0 : Option (Grid 12) := box27686_10_gram47_run0Rows.map Grid.ofRows
private theorem box27686_10_gram47_run0_eq : (box27686_10_gram46_left.bind (run row27686Orientation.signs 2 0x705275a1)) = box27686_10_gram47_run0 := by decide +kernel

private theorem box27686_10_gram47_run : box27686_10_gram46_left.bind (run row27686Orientation.signs 2 0x705275a1) = box27686_10_gram47_run0 :=
  box27686_10_gram47_run0_eq

def box27686_10_gram47 : Tree 12 := .close 2 0x705275a1
private theorem box27686_10_gram47_checked : box27686_10_gram47.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram46_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram47_run (by decide +kernel)

private def box27686_10_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram46_right.bind (run row27686Orientation.signs 20 0x91a791a471a49174a9839173a34198709740a97487a380a39073a471a071a341a041703171a4a471))).map Grid.toRows)
private def box27686_10_gram48_run0 : Option (Grid 12) := box27686_10_gram48_run0Rows.map Grid.ofRows
private theorem box27686_10_gram48_run0_eq : (box27686_10_gram46_right.bind (run row27686Orientation.signs 20 0x91a791a471a49174a9839173a34198709740a97487a380a39073a471a071a341a041703171a4a471)) = box27686_10_gram48_run0 := by decide +kernel

private theorem box27686_10_gram48_run : box27686_10_gram46_right.bind (run row27686Orientation.signs 20 0x91a791a471a49174a9839173a34198709740a97487a380a39073a471a071a341a041703171a4a471) = box27686_10_gram48_run0 :=
  box27686_10_gram48_run0_eq

def box27686_10_gram48 : Tree 12 := .close 20 0x91a791a471a49174a9839173a34198709740a97487a380a39073a471a071a341a041703171a4a471
private theorem box27686_10_gram48_checked : box27686_10_gram48.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram46_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram48_run (by decide +kernel)

def box27686_10_gram46 : Tree 12 := .split 12 0x71a4a4714370974071a4a471703171a4a174a47171a4a471 1 10 (43981222079686) box27686_10_gram47 box27686_10_gram48
private theorem box27686_10_gram46_checked : box27686_10_gram46.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram45_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram46_run box27686_10_gram46_left_eq box27686_10_gram46_right_eq box27686_10_gram47_checked box27686_10_gram48_checked

private def box27686_10_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram45_right.bind (run row27686Orientation.signs 32 0x21a882a7879398638263635286a1a271a251a621532196709740713021306320321052a7a174617321739073765360726352615275a1a471a27132717031637097407130))).map Grid.toRows)
private def box27686_10_gram49_run0 : Option (Grid 12) := box27686_10_gram49_run0Rows.map Grid.ofRows
private theorem box27686_10_gram49_run0_eq : (box27686_10_gram45_right.bind (run row27686Orientation.signs 32 0x21a882a7879398638263635286a1a271a251a621532196709740713021306320321052a7a174617321739073765360726352615275a1a471a27132717031637097407130)) = box27686_10_gram49_run0 := by decide +kernel

private def box27686_10_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram49_run0.bind (run row27686Orientation.signs 2 0x21a882a7))).map Grid.toRows)
private def box27686_10_gram49_run32 : Option (Grid 12) := box27686_10_gram49_run32Rows.map Grid.ofRows
private theorem box27686_10_gram49_run32_eq : (box27686_10_gram49_run0.bind (run row27686Orientation.signs 2 0x21a882a7)) = box27686_10_gram49_run32 := by decide +kernel

private theorem box27686_10_gram49_run : box27686_10_gram45_right.bind (run row27686Orientation.signs 34 0x21a882a7879398638263635286a1a271a251a621532196709740713021306320321052a7a174617321739073765360726352615275a1a471a27132717031637097407130) = box27686_10_gram49_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x21a882a7879398638263635286a1a271a251a621532196709740713021306320321052a7a174617321739073765360726352615275a1a471a27132717031637097407130 box27686_10_gram49_run0_eq (box27686_10_gram49_run32_eq)

def box27686_10_gram49 : Tree 12 := .close 34 0x21a882a7879398638263635286a1a271a251a621532196709740713021306320321052a7a174617321739073765360726352615275a1a471a27132717031637097407130
private theorem box27686_10_gram49_checked : box27686_10_gram49.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram45_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram49_run (by decide +kernel)

def box27686_10_gram45 : Tree 12 := .split 12 0x52a77653a27170316320609771a4a1749073765375a1a471 3 7 (-10570404125121) box27686_10_gram46 box27686_10_gram49
private theorem box27686_10_gram45_checked : box27686_10_gram45.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram44_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram45_run box27686_10_gram45_left_eq box27686_10_gram45_right_eq box27686_10_gram46_checked box27686_10_gram49_checked

private def box27686_10_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram44_right.bind (run row27686Orientation.signs 2 0xa974a471))).map Grid.toRows)
private def box27686_10_gram50_run0 : Option (Grid 12) := box27686_10_gram50_run0Rows.map Grid.ofRows
private theorem box27686_10_gram50_run0_eq : (box27686_10_gram44_right.bind (run row27686Orientation.signs 2 0xa974a471)) = box27686_10_gram50_run0 := by decide +kernel

private theorem box27686_10_gram50_run : box27686_10_gram44_right.bind (run row27686Orientation.signs 2 0xa974a471) = box27686_10_gram50_run0 :=
  box27686_10_gram50_run0_eq

private def box27686_10_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram50_run0 0 0 3 7 (-10570404125121) false).map Grid.toRows)
private def box27686_10_gram50_left : Option (Grid 12) := box27686_10_gram50_leftRows.map Grid.ofRows
private theorem box27686_10_gram50_left_eq : splitChild? row27686Orientation.signs box27686_10_gram50_run0 0 0 3 7 (-10570404125121) false = box27686_10_gram50_left := by decide +kernel

private def box27686_10_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram50_run0 0 0 3 7 (-10570404125121) true).map Grid.toRows)
private def box27686_10_gram50_right : Option (Grid 12) := box27686_10_gram50_rightRows.map Grid.ofRows
private theorem box27686_10_gram50_right_eq : splitChild? row27686Orientation.signs box27686_10_gram50_run0 0 0 3 7 (-10570404125121) true = box27686_10_gram50_right := by decide +kernel

private def box27686_10_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram50_left.bind (run row27686Orientation.signs 7 0x437097409073a471703171307031))).map Grid.toRows)
private def box27686_10_gram51_run0 : Option (Grid 12) := box27686_10_gram51_run0Rows.map Grid.ofRows
private theorem box27686_10_gram51_run0_eq : (box27686_10_gram50_left.bind (run row27686Orientation.signs 7 0x437097409073a471703171307031)) = box27686_10_gram51_run0 := by decide +kernel

private theorem box27686_10_gram51_run : box27686_10_gram50_left.bind (run row27686Orientation.signs 7 0x437097409073a471703171307031) = box27686_10_gram51_run0 :=
  box27686_10_gram51_run0_eq

private def box27686_10_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram51_run0 0 0 1 10 (89134331889446) false).map Grid.toRows)
private def box27686_10_gram51_left : Option (Grid 12) := box27686_10_gram51_leftRows.map Grid.ofRows
private theorem box27686_10_gram51_left_eq : splitChild? row27686Orientation.signs box27686_10_gram51_run0 0 0 1 10 (89134331889446) false = box27686_10_gram51_left := by decide +kernel

private def box27686_10_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram51_run0 0 0 1 10 (89134331889446) true).map Grid.toRows)
private def box27686_10_gram51_right : Option (Grid 12) := box27686_10_gram51_rightRows.map Grid.ofRows
private theorem box27686_10_gram51_right_eq : splitChild? row27686Orientation.signs box27686_10_gram51_run0 0 0 1 10 (89134331889446) true = box27686_10_gram51_right := by decide +kernel

private def box27686_10_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram51_left.bind (run row27686Orientation.signs 14 0x30a880a7a097a09480a38793a983a341a041987087a3a471a071a341))).map Grid.toRows)
private def box27686_10_gram52_run0 : Option (Grid 12) := box27686_10_gram52_run0Rows.map Grid.ofRows
private theorem box27686_10_gram52_run0_eq : (box27686_10_gram51_left.bind (run row27686Orientation.signs 14 0x30a880a7a097a09480a38793a983a341a041987087a3a471a071a341)) = box27686_10_gram52_run0 := by decide +kernel

private theorem box27686_10_gram52_run : box27686_10_gram51_left.bind (run row27686Orientation.signs 14 0x30a880a7a097a09480a38793a983a341a041987087a3a471a071a341) = box27686_10_gram52_run0 :=
  box27686_10_gram52_run0_eq

def box27686_10_gram52 : Tree 12 := .close 14 0x30a880a7a097a09480a38793a983a341a041987087a3a471a071a341
private theorem box27686_10_gram52_checked : box27686_10_gram52.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram51_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram52_run (by decide +kernel)

private def box27686_10_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram51_right.bind (run row27686Orientation.signs 8 0x73a88793987087a380a3a341a041a471))).map Grid.toRows)
private def box27686_10_gram53_run0 : Option (Grid 12) := box27686_10_gram53_run0Rows.map Grid.ofRows
private theorem box27686_10_gram53_run0_eq : (box27686_10_gram51_right.bind (run row27686Orientation.signs 8 0x73a88793987087a380a3a341a041a471)) = box27686_10_gram53_run0 := by decide +kernel

private theorem box27686_10_gram53_run : box27686_10_gram51_right.bind (run row27686Orientation.signs 8 0x73a88793987087a380a3a341a041a471) = box27686_10_gram53_run0 :=
  box27686_10_gram53_run0_eq

def box27686_10_gram53 : Tree 12 := .close 8 0x73a88793987087a380a3a341a041a471
private theorem box27686_10_gram53_checked : box27686_10_gram53.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram51_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram53_run (by decide +kernel)

def box27686_10_gram51 : Tree 12 := .split 7 0x437097409073a471703171307031 1 10 (89134331889446) box27686_10_gram52 box27686_10_gram53
private theorem box27686_10_gram51_checked : box27686_10_gram51.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram50_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram51_run box27686_10_gram51_left_eq box27686_10_gram51_right_eq box27686_10_gram52_checked box27686_10_gram53_checked

private def box27686_10_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram50_right.bind (run row27686Orientation.signs 24 0x73a88793a3419821732143702130321092739173732197402130321091749073a4717031823071302130321032717031))).map Grid.toRows)
private def box27686_10_gram54_run0 : Option (Grid 12) := box27686_10_gram54_run0Rows.map Grid.ofRows
private theorem box27686_10_gram54_run0_eq : (box27686_10_gram50_right.bind (run row27686Orientation.signs 24 0x73a88793a3419821732143702130321092739173732197402130321091749073a4717031823071302130321032717031)) = box27686_10_gram54_run0 := by decide +kernel

private theorem box27686_10_gram54_run : box27686_10_gram50_right.bind (run row27686Orientation.signs 24 0x73a88793a3419821732143702130321092739173732197402130321091749073a4717031823071302130321032717031) = box27686_10_gram54_run0 :=
  box27686_10_gram54_run0_eq

def box27686_10_gram54 : Tree 12 := .close 24 0x73a88793a3419821732143702130321092739173732197402130321091749073a4717031823071302130321032717031
private theorem box27686_10_gram54_checked : box27686_10_gram54.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram50_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram54_run (by decide +kernel)

def box27686_10_gram50 : Tree 12 := .split 2 0xa974a471 3 7 (-10570404125121) box27686_10_gram51 box27686_10_gram54
private theorem box27686_10_gram50_checked : box27686_10_gram50.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram44_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram50_run box27686_10_gram50_left_eq box27686_10_gram50_right_eq box27686_10_gram51_checked box27686_10_gram54_checked

def box27686_10_gram44 : Tree 12 := .split 8 0x9740923071302130321021a732717041 1 10 (65866996346729) box27686_10_gram45 box27686_10_gram50
private theorem box27686_10_gram44_checked : box27686_10_gram44.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram43_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram44_run box27686_10_gram44_left_eq box27686_10_gram44_right_eq box27686_10_gram45_checked box27686_10_gram50_checked

private theorem box27686_10_gram55_run : box27686_10_gram43_right.bind (run row27686Orientation.signs 0 0x0) = box27686_10_gram43_right :=
  run_from_zero row27686Orientation.signs 0 box27686_10_gram43_right

private def box27686_10_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram43_right 0 0 1 10 (65692610834925) false).map Grid.toRows)
private def box27686_10_gram55_left : Option (Grid 12) := box27686_10_gram55_leftRows.map Grid.ofRows
private theorem box27686_10_gram55_left_eq : splitChild? row27686Orientation.signs box27686_10_gram43_right 0 0 1 10 (65692610834925) false = box27686_10_gram55_left := by decide +kernel

private def box27686_10_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram43_right 0 0 1 10 (65692610834925) true).map Grid.toRows)
private def box27686_10_gram55_right : Option (Grid 12) := box27686_10_gram55_rightRows.map Grid.ofRows
private theorem box27686_10_gram55_right_eq : splitChild? row27686Orientation.signs box27686_10_gram43_right 0 0 1 10 (65692610834925) true = box27686_10_gram55_right := by decide +kernel

private theorem box27686_10_gram56_run : box27686_10_gram55_left.bind (run row27686Orientation.signs 0 0x0) = box27686_10_gram55_left :=
  run_from_zero row27686Orientation.signs 0 box27686_10_gram55_left

private def box27686_10_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram55_left 0 0 3 7 (-10570404125121) false).map Grid.toRows)
private def box27686_10_gram56_left : Option (Grid 12) := box27686_10_gram56_leftRows.map Grid.ofRows
private theorem box27686_10_gram56_left_eq : splitChild? row27686Orientation.signs box27686_10_gram55_left 0 0 3 7 (-10570404125121) false = box27686_10_gram56_left := by decide +kernel

private def box27686_10_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram55_left 0 0 3 7 (-10570404125121) true).map Grid.toRows)
private def box27686_10_gram56_right : Option (Grid 12) := box27686_10_gram56_rightRows.map Grid.ofRows
private theorem box27686_10_gram56_right_eq : splitChild? row27686Orientation.signs box27686_10_gram55_left 0 0 3 7 (-10570404125121) true = box27686_10_gram56_right := by decide +kernel

private theorem box27686_10_gram57_run : box27686_10_gram56_left.bind (run row27686Orientation.signs 0 0x0) = box27686_10_gram56_left :=
  run_from_zero row27686Orientation.signs 0 box27686_10_gram56_left

private def box27686_10_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram56_left 0 0 1 7 (-135756195730785) false).map Grid.toRows)
private def box27686_10_gram57_left : Option (Grid 12) := box27686_10_gram57_leftRows.map Grid.ofRows
private theorem box27686_10_gram57_left_eq : splitChild? row27686Orientation.signs box27686_10_gram56_left 0 0 1 7 (-135756195730785) false = box27686_10_gram57_left := by decide +kernel

private def box27686_10_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram56_left 0 0 1 7 (-135756195730785) true).map Grid.toRows)
private def box27686_10_gram57_right : Option (Grid 12) := box27686_10_gram57_rightRows.map Grid.ofRows
private theorem box27686_10_gram57_right_eq : splitChild? row27686Orientation.signs box27686_10_gram56_left 0 0 1 7 (-135756195730785) true = box27686_10_gram57_right := by decide +kernel

private def box27686_10_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram57_left.bind (run row27686Orientation.signs 10 0x73a8879373a88793983191739740a37197417031))).map Grid.toRows)
private def box27686_10_gram58_run0 : Option (Grid 12) := box27686_10_gram58_run0Rows.map Grid.ofRows
private theorem box27686_10_gram58_run0_eq : (box27686_10_gram57_left.bind (run row27686Orientation.signs 10 0x73a8879373a88793983191739740a37197417031)) = box27686_10_gram58_run0 := by decide +kernel

private theorem box27686_10_gram58_run : box27686_10_gram57_left.bind (run row27686Orientation.signs 10 0x73a8879373a88793983191739740a37197417031) = box27686_10_gram58_run0 :=
  box27686_10_gram58_run0_eq

def box27686_10_gram58 : Tree 12 := .close 10 0x73a8879373a88793983191739740a37197417031
private theorem box27686_10_gram58_checked : box27686_10_gram58.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram57_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram58_run (by decide +kernel)

private def box27686_10_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram57_right.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_10_gram59_run0 : Option (Grid 12) := box27686_10_gram59_run0Rows.map Grid.ofRows
private theorem box27686_10_gram59_run0_eq : (box27686_10_gram57_right.bind (run row27686Orientation.signs 1 0x7031)) = box27686_10_gram59_run0 := by decide +kernel

private theorem box27686_10_gram59_run : box27686_10_gram57_right.bind (run row27686Orientation.signs 1 0x7031) = box27686_10_gram59_run0 :=
  box27686_10_gram59_run0_eq

private def box27686_10_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram59_run0 0 0 1 10 (42338082536305) false).map Grid.toRows)
private def box27686_10_gram59_left : Option (Grid 12) := box27686_10_gram59_leftRows.map Grid.ofRows
private theorem box27686_10_gram59_left_eq : splitChild? row27686Orientation.signs box27686_10_gram59_run0 0 0 1 10 (42338082536305) false = box27686_10_gram59_left := by decide +kernel

private def box27686_10_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram59_run0 0 0 1 10 (42338082536305) true).map Grid.toRows)
private def box27686_10_gram59_right : Option (Grid 12) := box27686_10_gram59_rightRows.map Grid.ofRows
private theorem box27686_10_gram59_right_eq : splitChild? row27686Orientation.signs box27686_10_gram59_run0 0 0 1 10 (42338082536305) true = box27686_10_gram59_right := by decide +kernel

private def box27686_10_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram59_left.bind (run row27686Orientation.signs 18 0x987387a19740981087a380a380919741a341a0414031a07391434371437575a154a1a471))).map Grid.toRows)
private def box27686_10_gram60_run0 : Option (Grid 12) := box27686_10_gram60_run0Rows.map Grid.ofRows
private theorem box27686_10_gram60_run0_eq : (box27686_10_gram59_left.bind (run row27686Orientation.signs 18 0x987387a19740981087a380a380919741a341a0414031a07391434371437575a154a1a471)) = box27686_10_gram60_run0 := by decide +kernel

private theorem box27686_10_gram60_run : box27686_10_gram59_left.bind (run row27686Orientation.signs 18 0x987387a19740981087a380a380919741a341a0414031a07391434371437575a154a1a471) = box27686_10_gram60_run0 :=
  box27686_10_gram60_run0_eq

def box27686_10_gram60 : Tree 12 := .close 18 0x987387a19740981087a380a380919741a341a0414031a07391434371437575a154a1a471
private theorem box27686_10_gram60_checked : box27686_10_gram60.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram59_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram60_run (by decide +kernel)

private def box27686_10_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram59_right.bind (run row27686Orientation.signs 17 0x987387a19740981087a380a3a08380919741a341a04191434371437575a154a1a471))).map Grid.toRows)
private def box27686_10_gram61_run0 : Option (Grid 12) := box27686_10_gram61_run0Rows.map Grid.ofRows
private theorem box27686_10_gram61_run0_eq : (box27686_10_gram59_right.bind (run row27686Orientation.signs 17 0x987387a19740981087a380a3a08380919741a341a04191434371437575a154a1a471)) = box27686_10_gram61_run0 := by decide +kernel

private theorem box27686_10_gram61_run : box27686_10_gram59_right.bind (run row27686Orientation.signs 17 0x987387a19740981087a380a3a08380919741a341a04191434371437575a154a1a471) = box27686_10_gram61_run0 :=
  box27686_10_gram61_run0_eq

def box27686_10_gram61 : Tree 12 := .close 17 0x987387a19740981087a380a3a08380919741a341a04191434371437575a154a1a471
private theorem box27686_10_gram61_checked : box27686_10_gram61.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram59_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram61_run (by decide +kernel)

def box27686_10_gram59 : Tree 12 := .split 1 0x7031 1 10 (42338082536305) box27686_10_gram60 box27686_10_gram61
private theorem box27686_10_gram59_checked : box27686_10_gram59.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram57_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram59_run box27686_10_gram59_left_eq box27686_10_gram59_right_eq box27686_10_gram60_checked box27686_10_gram61_checked

def box27686_10_gram57 : Tree 12 := .split 0 0x0 1 7 (-135756195730785) box27686_10_gram58 box27686_10_gram59
private theorem box27686_10_gram57_checked : box27686_10_gram57.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram56_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram57_run box27686_10_gram57_left_eq box27686_10_gram57_right_eq box27686_10_gram58_checked box27686_10_gram59_checked

private theorem box27686_10_gram62_run : box27686_10_gram56_right.bind (run row27686Orientation.signs 0 0x0) = box27686_10_gram56_right :=
  run_from_zero row27686Orientation.signs 0 box27686_10_gram56_right

private def box27686_10_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram56_right 0 0 1 7 (-135756195730785) false).map Grid.toRows)
private def box27686_10_gram62_left : Option (Grid 12) := box27686_10_gram62_leftRows.map Grid.ofRows
private theorem box27686_10_gram62_left_eq : splitChild? row27686Orientation.signs box27686_10_gram56_right 0 0 1 7 (-135756195730785) false = box27686_10_gram62_left := by decide +kernel

private def box27686_10_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram56_right 0 0 1 7 (-135756195730785) true).map Grid.toRows)
private def box27686_10_gram62_right : Option (Grid 12) := box27686_10_gram62_rightRows.map Grid.ofRows
private theorem box27686_10_gram62_right_eq : splitChild? row27686Orientation.signs box27686_10_gram56_right 0 0 1 7 (-135756195730785) true = box27686_10_gram62_right := by decide +kernel

private def box27686_10_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram62_left.bind (run row27686Orientation.signs 8 0x9173437143709740a471547197417031))).map Grid.toRows)
private def box27686_10_gram63_run0 : Option (Grid 12) := box27686_10_gram63_run0Rows.map Grid.ofRows
private theorem box27686_10_gram63_run0_eq : (box27686_10_gram62_left.bind (run row27686Orientation.signs 8 0x9173437143709740a471547197417031)) = box27686_10_gram63_run0 := by decide +kernel

private theorem box27686_10_gram63_run : box27686_10_gram62_left.bind (run row27686Orientation.signs 8 0x9173437143709740a471547197417031) = box27686_10_gram63_run0 :=
  box27686_10_gram63_run0_eq

private def box27686_10_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram63_run0 0 0 1 10 (42338082536305) false).map Grid.toRows)
private def box27686_10_gram63_left : Option (Grid 12) := box27686_10_gram63_leftRows.map Grid.ofRows
private theorem box27686_10_gram63_left_eq : splitChild? row27686Orientation.signs box27686_10_gram63_run0 0 0 1 10 (42338082536305) false = box27686_10_gram63_left := by decide +kernel

private def box27686_10_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram63_run0 0 0 1 10 (42338082536305) true).map Grid.toRows)
private def box27686_10_gram63_right : Option (Grid 12) := box27686_10_gram63_rightRows.map Grid.ofRows
private theorem box27686_10_gram63_right_eq : splitChild? row27686Orientation.signs box27686_10_gram63_run0 0 0 1 10 (42338082536305) true = box27686_10_gram63_right := by decide +kernel

private def box27686_10_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram63_left.bind (run row27686Orientation.signs 9 0x987387a19871874184a184a585a154a1a471))).map Grid.toRows)
private def box27686_10_gram64_run0 : Option (Grid 12) := box27686_10_gram64_run0Rows.map Grid.ofRows
private theorem box27686_10_gram64_run0_eq : (box27686_10_gram63_left.bind (run row27686Orientation.signs 9 0x987387a19871874184a184a585a154a1a471)) = box27686_10_gram64_run0 := by decide +kernel

private theorem box27686_10_gram64_run : box27686_10_gram63_left.bind (run row27686Orientation.signs 9 0x987387a19871874184a184a585a154a1a471) = box27686_10_gram64_run0 :=
  box27686_10_gram64_run0_eq

def box27686_10_gram64 : Tree 12 := .close 9 0x987387a19871874184a184a585a154a1a471
private theorem box27686_10_gram64_checked : box27686_10_gram64.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram63_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram64_run (by decide +kernel)

private def box27686_10_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram63_right.bind (run row27686Orientation.signs 5 0x987387a1987187a3a341))).map Grid.toRows)
private def box27686_10_gram65_run0 : Option (Grid 12) := box27686_10_gram65_run0Rows.map Grid.ofRows
private theorem box27686_10_gram65_run0_eq : (box27686_10_gram63_right.bind (run row27686Orientation.signs 5 0x987387a1987187a3a341)) = box27686_10_gram65_run0 := by decide +kernel

private theorem box27686_10_gram65_run : box27686_10_gram63_right.bind (run row27686Orientation.signs 5 0x987387a1987187a3a341) = box27686_10_gram65_run0 :=
  box27686_10_gram65_run0_eq

def box27686_10_gram65 : Tree 12 := .close 5 0x987387a1987187a3a341
private theorem box27686_10_gram65_checked : box27686_10_gram65.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram63_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram65_run (by decide +kernel)

def box27686_10_gram63 : Tree 12 := .split 8 0x9173437143709740a471547197417031 1 10 (42338082536305) box27686_10_gram64 box27686_10_gram65
private theorem box27686_10_gram63_checked : box27686_10_gram63.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram62_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram63_run box27686_10_gram63_left_eq box27686_10_gram63_right_eq box27686_10_gram64_checked box27686_10_gram65_checked

private def box27686_10_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram62_right.bind (run row27686Orientation.signs 3 0x547197417031))).map Grid.toRows)
private def box27686_10_gram66_run0 : Option (Grid 12) := box27686_10_gram66_run0Rows.map Grid.ofRows
private theorem box27686_10_gram66_run0_eq : (box27686_10_gram62_right.bind (run row27686Orientation.signs 3 0x547197417031)) = box27686_10_gram66_run0 := by decide +kernel

private theorem box27686_10_gram66_run : box27686_10_gram62_right.bind (run row27686Orientation.signs 3 0x547197417031) = box27686_10_gram66_run0 :=
  box27686_10_gram66_run0_eq

private def box27686_10_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram66_run0 0 0 1 10 (42338082536305) false).map Grid.toRows)
private def box27686_10_gram66_left : Option (Grid 12) := box27686_10_gram66_leftRows.map Grid.ofRows
private theorem box27686_10_gram66_left_eq : splitChild? row27686Orientation.signs box27686_10_gram66_run0 0 0 1 10 (42338082536305) false = box27686_10_gram66_left := by decide +kernel

private def box27686_10_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram66_run0 0 0 1 10 (42338082536305) true).map Grid.toRows)
private def box27686_10_gram66_right : Option (Grid 12) := box27686_10_gram66_rightRows.map Grid.ofRows
private theorem box27686_10_gram66_right_eq : splitChild? row27686Orientation.signs box27686_10_gram66_run0 0 0 1 10 (42338082536305) true = box27686_10_gram66_right := by decide +kernel

private def box27686_10_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram66_left.bind (run row27686Orientation.signs 3 0x437575a154a1))).map Grid.toRows)
private def box27686_10_gram67_run0 : Option (Grid 12) := box27686_10_gram67_run0Rows.map Grid.ofRows
private theorem box27686_10_gram67_run0_eq : (box27686_10_gram66_left.bind (run row27686Orientation.signs 3 0x437575a154a1)) = box27686_10_gram67_run0 := by decide +kernel

private theorem box27686_10_gram67_run : box27686_10_gram66_left.bind (run row27686Orientation.signs 3 0x437575a154a1) = box27686_10_gram67_run0 :=
  box27686_10_gram67_run0_eq

private def box27686_10_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram67_run0 0 0 3 7 (1451272805532) false).map Grid.toRows)
private def box27686_10_gram67_left : Option (Grid 12) := box27686_10_gram67_leftRows.map Grid.ofRows
private theorem box27686_10_gram67_left_eq : splitChild? row27686Orientation.signs box27686_10_gram67_run0 0 0 3 7 (1451272805532) false = box27686_10_gram67_left := by decide +kernel

private def box27686_10_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram67_run0 0 0 3 7 (1451272805532) true).map Grid.toRows)
private def box27686_10_gram67_right : Option (Grid 12) := box27686_10_gram67_rightRows.map Grid.ofRows
private theorem box27686_10_gram67_right_eq : splitChild? row27686Orientation.signs box27686_10_gram67_run0 0 0 3 7 (1451272805532) true = box27686_10_gram67_right := by decide +kernel

private def box27686_10_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram67_left.bind (run row27686Orientation.signs 10 0x987387a1987187a39173a3419740a37143717031))).map Grid.toRows)
private def box27686_10_gram68_run0 : Option (Grid 12) := box27686_10_gram68_run0Rows.map Grid.ofRows
private theorem box27686_10_gram68_run0_eq : (box27686_10_gram67_left.bind (run row27686Orientation.signs 10 0x987387a1987187a39173a3419740a37143717031)) = box27686_10_gram68_run0 := by decide +kernel

private theorem box27686_10_gram68_run : box27686_10_gram67_left.bind (run row27686Orientation.signs 10 0x987387a1987187a39173a3419740a37143717031) = box27686_10_gram68_run0 :=
  box27686_10_gram68_run0_eq

def box27686_10_gram68 : Tree 12 := .close 10 0x987387a1987187a39173a3419740a37143717031
private theorem box27686_10_gram68_checked : box27686_10_gram68.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram67_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram68_run (by decide +kernel)

private def box27686_10_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram67_right.bind (run row27686Orientation.signs 9 0x987387a19871974087a3a341a37143717031))).map Grid.toRows)
private def box27686_10_gram69_run0 : Option (Grid 12) := box27686_10_gram69_run0Rows.map Grid.ofRows
private theorem box27686_10_gram69_run0_eq : (box27686_10_gram67_right.bind (run row27686Orientation.signs 9 0x987387a19871974087a3a341a37143717031)) = box27686_10_gram69_run0 := by decide +kernel

private theorem box27686_10_gram69_run : box27686_10_gram67_right.bind (run row27686Orientation.signs 9 0x987387a19871974087a3a341a37143717031) = box27686_10_gram69_run0 :=
  box27686_10_gram69_run0_eq

def box27686_10_gram69 : Tree 12 := .close 9 0x987387a19871974087a3a341a37143717031
private theorem box27686_10_gram69_checked : box27686_10_gram69.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram67_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram69_run (by decide +kernel)

def box27686_10_gram67 : Tree 12 := .split 3 0x437575a154a1 3 7 (1451272805532) box27686_10_gram68 box27686_10_gram69
private theorem box27686_10_gram67_checked : box27686_10_gram67.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram66_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram67_run box27686_10_gram67_left_eq box27686_10_gram67_right_eq box27686_10_gram68_checked box27686_10_gram69_checked

private def box27686_10_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram66_right.bind (run row27686Orientation.signs 12 0x987387a19871974087a39741a34191434371435154a1a471))).map Grid.toRows)
private def box27686_10_gram70_run0 : Option (Grid 12) := box27686_10_gram70_run0Rows.map Grid.ofRows
private theorem box27686_10_gram70_run0_eq : (box27686_10_gram66_right.bind (run row27686Orientation.signs 12 0x987387a19871974087a39741a34191434371435154a1a471)) = box27686_10_gram70_run0 := by decide +kernel

private theorem box27686_10_gram70_run : box27686_10_gram66_right.bind (run row27686Orientation.signs 12 0x987387a19871974087a39741a34191434371435154a1a471) = box27686_10_gram70_run0 :=
  box27686_10_gram70_run0_eq

def box27686_10_gram70 : Tree 12 := .close 12 0x987387a19871974087a39741a34191434371435154a1a471
private theorem box27686_10_gram70_checked : box27686_10_gram70.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram66_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram70_run (by decide +kernel)

def box27686_10_gram66 : Tree 12 := .split 3 0x547197417031 1 10 (42338082536305) box27686_10_gram67 box27686_10_gram70
private theorem box27686_10_gram66_checked : box27686_10_gram66.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram62_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram66_run box27686_10_gram66_left_eq box27686_10_gram66_right_eq box27686_10_gram67_checked box27686_10_gram70_checked

def box27686_10_gram62 : Tree 12 := .split 0 0x0 1 7 (-135756195730785) box27686_10_gram63 box27686_10_gram66
private theorem box27686_10_gram62_checked : box27686_10_gram62.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram56_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram62_run box27686_10_gram62_left_eq box27686_10_gram62_right_eq box27686_10_gram63_checked box27686_10_gram66_checked

def box27686_10_gram56 : Tree 12 := .split 0 0x0 3 7 (-10570404125121) box27686_10_gram57 box27686_10_gram62
private theorem box27686_10_gram56_checked : box27686_10_gram56.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram55_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram56_run box27686_10_gram56_left_eq box27686_10_gram56_right_eq box27686_10_gram57_checked box27686_10_gram62_checked

private theorem box27686_10_gram71_run : box27686_10_gram55_right.bind (run row27686Orientation.signs 0 0x0) = box27686_10_gram55_right :=
  run_from_zero row27686Orientation.signs 0 box27686_10_gram55_right

private def box27686_10_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram55_right 0 0 3 7 (-10570404125121) false).map Grid.toRows)
private def box27686_10_gram71_left : Option (Grid 12) := box27686_10_gram71_leftRows.map Grid.ofRows
private theorem box27686_10_gram71_left_eq : splitChild? row27686Orientation.signs box27686_10_gram55_right 0 0 3 7 (-10570404125121) false = box27686_10_gram71_left := by decide +kernel

private def box27686_10_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram55_right 0 0 3 7 (-10570404125121) true).map Grid.toRows)
private def box27686_10_gram71_right : Option (Grid 12) := box27686_10_gram71_rightRows.map Grid.ofRows
private theorem box27686_10_gram71_right_eq : splitChild? row27686Orientation.signs box27686_10_gram55_right 0 0 3 7 (-10570404125121) true = box27686_10_gram71_right := by decide +kernel

private theorem box27686_10_gram72_run : box27686_10_gram71_left.bind (run row27686Orientation.signs 0 0x0) = box27686_10_gram71_left :=
  run_from_zero row27686Orientation.signs 0 box27686_10_gram71_left

private def box27686_10_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram71_left 0 0 1 7 (-135756195730785) false).map Grid.toRows)
private def box27686_10_gram72_left : Option (Grid 12) := box27686_10_gram72_leftRows.map Grid.ofRows
private theorem box27686_10_gram72_left_eq : splitChild? row27686Orientation.signs box27686_10_gram71_left 0 0 1 7 (-135756195730785) false = box27686_10_gram72_left := by decide +kernel

private def box27686_10_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram71_left 0 0 1 7 (-135756195730785) true).map Grid.toRows)
private def box27686_10_gram72_right : Option (Grid 12) := box27686_10_gram72_rightRows.map Grid.ofRows
private theorem box27686_10_gram72_right_eq : splitChild? row27686Orientation.signs box27686_10_gram71_left 0 0 1 7 (-135756195730785) true = box27686_10_gram72_right := by decide +kernel

private def box27686_10_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram72_left.bind (run row27686Orientation.signs 16 0x983191738091974091404031a9749173907343714351974054a1a47197417031))).map Grid.toRows)
private def box27686_10_gram73_run0 : Option (Grid 12) := box27686_10_gram73_run0Rows.map Grid.ofRows
private theorem box27686_10_gram73_run0_eq : (box27686_10_gram72_left.bind (run row27686Orientation.signs 16 0x983191738091974091404031a9749173907343714351974054a1a47197417031)) = box27686_10_gram73_run0 := by decide +kernel

private theorem box27686_10_gram73_run : box27686_10_gram72_left.bind (run row27686Orientation.signs 16 0x983191738091974091404031a9749173907343714351974054a1a47197417031) = box27686_10_gram73_run0 :=
  box27686_10_gram73_run0_eq

private def box27686_10_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram73_run0 0 0 1 10 (89047139133544) false).map Grid.toRows)
private def box27686_10_gram73_left : Option (Grid 12) := box27686_10_gram73_leftRows.map Grid.ofRows
private theorem box27686_10_gram73_left_eq : splitChild? row27686Orientation.signs box27686_10_gram73_run0 0 0 1 10 (89047139133544) false = box27686_10_gram73_left := by decide +kernel

private def box27686_10_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram73_run0 0 0 1 10 (89047139133544) true).map Grid.toRows)
private def box27686_10_gram73_right : Option (Grid 12) := box27686_10_gram73_rightRows.map Grid.ofRows
private theorem box27686_10_gram73_right_eq : splitChild? row27686Orientation.signs box27686_10_gram73_run0 0 0 1 10 (89047139133544) true = box27686_10_gram73_right := by decide +kernel

private def box27686_10_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram73_left.bind (run row27686Orientation.signs 7 0x91a7a19791a4a983a971a471a341))).map Grid.toRows)
private def box27686_10_gram74_run0 : Option (Grid 12) := box27686_10_gram74_run0Rows.map Grid.ofRows
private theorem box27686_10_gram74_run0_eq : (box27686_10_gram73_left.bind (run row27686Orientation.signs 7 0x91a7a19791a4a983a971a471a341)) = box27686_10_gram74_run0 := by decide +kernel

private theorem box27686_10_gram74_run : box27686_10_gram73_left.bind (run row27686Orientation.signs 7 0x91a7a19791a4a983a971a471a341) = box27686_10_gram74_run0 :=
  box27686_10_gram74_run0_eq

def box27686_10_gram74 : Tree 12 := .close 7 0x91a7a19791a4a983a971a471a341
private theorem box27686_10_gram74_checked : box27686_10_gram74.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram73_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram74_run (by decide +kernel)

private def box27686_10_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram73_right.bind (run row27686Orientation.signs 13 0xa094a983a341a041a490987087a380a3a983a083a471a341a041))).map Grid.toRows)
private def box27686_10_gram75_run0 : Option (Grid 12) := box27686_10_gram75_run0Rows.map Grid.ofRows
private theorem box27686_10_gram75_run0_eq : (box27686_10_gram73_right.bind (run row27686Orientation.signs 13 0xa094a983a341a041a490987087a380a3a983a083a471a341a041)) = box27686_10_gram75_run0 := by decide +kernel

private theorem box27686_10_gram75_run : box27686_10_gram73_right.bind (run row27686Orientation.signs 13 0xa094a983a341a041a490987087a380a3a983a083a471a341a041) = box27686_10_gram75_run0 :=
  box27686_10_gram75_run0_eq

def box27686_10_gram75 : Tree 12 := .close 13 0xa094a983a341a041a490987087a380a3a983a083a471a341a041
private theorem box27686_10_gram75_checked : box27686_10_gram75.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram73_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram75_run (by decide +kernel)

def box27686_10_gram73 : Tree 12 := .split 16 0x983191738091974091404031a9749173907343714351974054a1a47197417031 1 10 (89047139133544) box27686_10_gram74 box27686_10_gram75
private theorem box27686_10_gram73_checked : box27686_10_gram73.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram72_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram73_run box27686_10_gram73_left_eq box27686_10_gram73_right_eq box27686_10_gram74_checked box27686_10_gram75_checked

private def box27686_10_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram72_right.bind (run row27686Orientation.signs 15 0x8793849398319173974040314371a9414375a07375a154a1a47197417031))).map Grid.toRows)
private def box27686_10_gram76_run0 : Option (Grid 12) := box27686_10_gram76_run0Rows.map Grid.ofRows
private theorem box27686_10_gram76_run0_eq : (box27686_10_gram72_right.bind (run row27686Orientation.signs 15 0x8793849398319173974040314371a9414375a07375a154a1a47197417031)) = box27686_10_gram76_run0 := by decide +kernel

private theorem box27686_10_gram76_run : box27686_10_gram72_right.bind (run row27686Orientation.signs 15 0x8793849398319173974040314371a9414375a07375a154a1a47197417031) = box27686_10_gram76_run0 :=
  box27686_10_gram76_run0_eq

private def box27686_10_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram76_run0 0 0 1 10 (89047139133544) false).map Grid.toRows)
private def box27686_10_gram76_left : Option (Grid 12) := box27686_10_gram76_leftRows.map Grid.ofRows
private theorem box27686_10_gram76_left_eq : splitChild? row27686Orientation.signs box27686_10_gram76_run0 0 0 1 10 (89047139133544) false = box27686_10_gram76_left := by decide +kernel

private def box27686_10_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram76_run0 0 0 1 10 (89047139133544) true).map Grid.toRows)
private def box27686_10_gram76_right : Option (Grid 12) := box27686_10_gram76_rightRows.map Grid.ofRows
private theorem box27686_10_gram76_right_eq : splitChild? row27686Orientation.signs box27686_10_gram76_run0 0 0 1 10 (89047139133544) true = box27686_10_gram76_right := by decide +kernel

private def box27686_10_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram76_left.bind (run row27686Orientation.signs 2 0x73a8a341))).map Grid.toRows)
private def box27686_10_gram77_run0 : Option (Grid 12) := box27686_10_gram77_run0Rows.map Grid.ofRows
private theorem box27686_10_gram77_run0_eq : (box27686_10_gram76_left.bind (run row27686Orientation.signs 2 0x73a8a341)) = box27686_10_gram77_run0 := by decide +kernel

private theorem box27686_10_gram77_run : box27686_10_gram76_left.bind (run row27686Orientation.signs 2 0x73a8a341) = box27686_10_gram77_run0 :=
  box27686_10_gram77_run0_eq

def box27686_10_gram77 : Tree 12 := .close 2 0x73a8a341
private theorem box27686_10_gram77_checked : box27686_10_gram77.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram76_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram77_run (by decide +kernel)

private def box27686_10_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram76_right.bind (run row27686Orientation.signs 15 0x81748493987387a1984084a787a380a3a341a490a940a983a471a341a041))).map Grid.toRows)
private def box27686_10_gram78_run0 : Option (Grid 12) := box27686_10_gram78_run0Rows.map Grid.ofRows
private theorem box27686_10_gram78_run0_eq : (box27686_10_gram76_right.bind (run row27686Orientation.signs 15 0x81748493987387a1984084a787a380a3a341a490a940a983a471a341a041)) = box27686_10_gram78_run0 := by decide +kernel

private theorem box27686_10_gram78_run : box27686_10_gram76_right.bind (run row27686Orientation.signs 15 0x81748493987387a1984084a787a380a3a341a490a940a983a471a341a041) = box27686_10_gram78_run0 :=
  box27686_10_gram78_run0_eq

def box27686_10_gram78 : Tree 12 := .close 15 0x81748493987387a1984084a787a380a3a341a490a940a983a471a341a041
private theorem box27686_10_gram78_checked : box27686_10_gram78.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram76_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram78_run (by decide +kernel)

def box27686_10_gram76 : Tree 12 := .split 15 0x8793849398319173974040314371a9414375a07375a154a1a47197417031 1 10 (89047139133544) box27686_10_gram77 box27686_10_gram78
private theorem box27686_10_gram76_checked : box27686_10_gram76.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram72_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram76_run box27686_10_gram76_left_eq box27686_10_gram76_right_eq box27686_10_gram77_checked box27686_10_gram78_checked

def box27686_10_gram72 : Tree 12 := .split 0 0x0 1 7 (-135756195730785) box27686_10_gram73 box27686_10_gram76
private theorem box27686_10_gram72_checked : box27686_10_gram72.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram71_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram72_run box27686_10_gram72_left_eq box27686_10_gram72_right_eq box27686_10_gram73_checked box27686_10_gram76_checked

private theorem box27686_10_gram79_run : box27686_10_gram71_right.bind (run row27686Orientation.signs 0 0x0) = box27686_10_gram71_right :=
  run_from_zero row27686Orientation.signs 0 box27686_10_gram71_right

private def box27686_10_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram71_right 0 0 1 7 (-135756195730785) false).map Grid.toRows)
private def box27686_10_gram79_left : Option (Grid 12) := box27686_10_gram79_leftRows.map Grid.ofRows
private theorem box27686_10_gram79_left_eq : splitChild? row27686Orientation.signs box27686_10_gram71_right 0 0 1 7 (-135756195730785) false = box27686_10_gram79_left := by decide +kernel

private def box27686_10_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram71_right 0 0 1 7 (-135756195730785) true).map Grid.toRows)
private def box27686_10_gram79_right : Option (Grid 12) := box27686_10_gram79_rightRows.map Grid.ofRows
private theorem box27686_10_gram79_right_eq : splitChild? row27686Orientation.signs box27686_10_gram71_right 0 0 1 7 (-135756195730785) true = box27686_10_gram79_right := by decide +kernel

private def box27686_10_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram79_left.bind (run row27686Orientation.signs 10 0x9740917390734371a94143709740a47197417031))).map Grid.toRows)
private def box27686_10_gram80_run0 : Option (Grid 12) := box27686_10_gram80_run0Rows.map Grid.ofRows
private theorem box27686_10_gram80_run0_eq : (box27686_10_gram79_left.bind (run row27686Orientation.signs 10 0x9740917390734371a94143709740a47197417031)) = box27686_10_gram80_run0 := by decide +kernel

private theorem box27686_10_gram80_run : box27686_10_gram79_left.bind (run row27686Orientation.signs 10 0x9740917390734371a94143709740a47197417031) = box27686_10_gram80_run0 :=
  box27686_10_gram80_run0_eq

private def box27686_10_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram80_run0 0 0 1 10 (89047139133544) false).map Grid.toRows)
private def box27686_10_gram80_left : Option (Grid 12) := box27686_10_gram80_leftRows.map Grid.ofRows
private theorem box27686_10_gram80_left_eq : splitChild? row27686Orientation.signs box27686_10_gram80_run0 0 0 1 10 (89047139133544) false = box27686_10_gram80_left := by decide +kernel

private def box27686_10_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram80_run0 0 0 1 10 (89047139133544) true).map Grid.toRows)
private def box27686_10_gram80_right : Option (Grid 12) := box27686_10_gram80_rightRows.map Grid.ofRows
private theorem box27686_10_gram80_right_eq : splitChild? row27686Orientation.signs box27686_10_gram80_run0 0 0 1 10 (89047139133544) true = box27686_10_gram80_right := by decide +kernel

private def box27686_10_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram80_left.bind (run row27686Orientation.signs 5 0x987387a1987187a3a341))).map Grid.toRows)
private def box27686_10_gram81_run0 : Option (Grid 12) := box27686_10_gram81_run0Rows.map Grid.ofRows
private theorem box27686_10_gram81_run0_eq : (box27686_10_gram80_left.bind (run row27686Orientation.signs 5 0x987387a1987187a3a341)) = box27686_10_gram81_run0 := by decide +kernel

private theorem box27686_10_gram81_run : box27686_10_gram80_left.bind (run row27686Orientation.signs 5 0x987387a1987187a3a341) = box27686_10_gram81_run0 :=
  box27686_10_gram81_run0_eq

def box27686_10_gram81 : Tree 12 := .close 5 0x987387a1987187a3a341
private theorem box27686_10_gram81_checked : box27686_10_gram81.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram80_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram81_run (by decide +kernel)

private def box27686_10_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram80_right.bind (run row27686Orientation.signs 15 0xa097a094a9839870a94087a38073a051a341a041504187a354a1a471a341))).map Grid.toRows)
private def box27686_10_gram82_run0 : Option (Grid 12) := box27686_10_gram82_run0Rows.map Grid.ofRows
private theorem box27686_10_gram82_run0_eq : (box27686_10_gram80_right.bind (run row27686Orientation.signs 15 0xa097a094a9839870a94087a38073a051a341a041504187a354a1a471a341)) = box27686_10_gram82_run0 := by decide +kernel

private theorem box27686_10_gram82_run : box27686_10_gram80_right.bind (run row27686Orientation.signs 15 0xa097a094a9839870a94087a38073a051a341a041504187a354a1a471a341) = box27686_10_gram82_run0 :=
  box27686_10_gram82_run0_eq

def box27686_10_gram82 : Tree 12 := .close 15 0xa097a094a9839870a94087a38073a051a341a041504187a354a1a471a341
private theorem box27686_10_gram82_checked : box27686_10_gram82.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram80_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram82_run (by decide +kernel)

def box27686_10_gram80 : Tree 12 := .split 10 0x9740917390734371a94143709740a47197417031 1 10 (89047139133544) box27686_10_gram81 box27686_10_gram82
private theorem box27686_10_gram80_checked : box27686_10_gram80.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram79_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram80_run box27686_10_gram80_left_eq box27686_10_gram80_right_eq box27686_10_gram81_checked box27686_10_gram82_checked

private def box27686_10_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram79_right.bind (run row27686Orientation.signs 8 0x9740974191434371435154a1a4717031))).map Grid.toRows)
private def box27686_10_gram83_run0 : Option (Grid 12) := box27686_10_gram83_run0Rows.map Grid.ofRows
private theorem box27686_10_gram83_run0_eq : (box27686_10_gram79_right.bind (run row27686Orientation.signs 8 0x9740974191434371435154a1a4717031)) = box27686_10_gram83_run0 := by decide +kernel

private theorem box27686_10_gram83_run : box27686_10_gram79_right.bind (run row27686Orientation.signs 8 0x9740974191434371435154a1a4717031) = box27686_10_gram83_run0 :=
  box27686_10_gram83_run0_eq

private def box27686_10_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram83_run0 0 0 1 10 (89047139133544) false).map Grid.toRows)
private def box27686_10_gram83_left : Option (Grid 12) := box27686_10_gram83_leftRows.map Grid.ofRows
private theorem box27686_10_gram83_left_eq : splitChild? row27686Orientation.signs box27686_10_gram83_run0 0 0 1 10 (89047139133544) false = box27686_10_gram83_left := by decide +kernel

private def box27686_10_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram83_run0 0 0 1 10 (89047139133544) true).map Grid.toRows)
private def box27686_10_gram83_right : Option (Grid 12) := box27686_10_gram83_rightRows.map Grid.ofRows
private theorem box27686_10_gram83_right_eq : splitChild? row27686Orientation.signs box27686_10_gram83_run0 0 0 1 10 (89047139133544) true = box27686_10_gram83_right := by decide +kernel

private def box27686_10_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram83_left.bind (run row27686Orientation.signs 6 0x90839873807387a187a3a341))).map Grid.toRows)
private def box27686_10_gram84_run0 : Option (Grid 12) := box27686_10_gram84_run0Rows.map Grid.ofRows
private theorem box27686_10_gram84_run0_eq : (box27686_10_gram83_left.bind (run row27686Orientation.signs 6 0x90839873807387a187a3a341)) = box27686_10_gram84_run0 := by decide +kernel

private theorem box27686_10_gram84_run : box27686_10_gram83_left.bind (run row27686Orientation.signs 6 0x90839873807387a187a3a341) = box27686_10_gram84_run0 :=
  box27686_10_gram84_run0_eq

def box27686_10_gram84 : Tree 12 := .close 6 0x90839873807387a187a3a341
private theorem box27686_10_gram84_checked : box27686_10_gram84.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram83_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram84_run (by decide +kernel)

private def box27686_10_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram83_right.bind (run row27686Orientation.signs 2 0xa341a471))).map Grid.toRows)
private def box27686_10_gram85_run0 : Option (Grid 12) := box27686_10_gram85_run0Rows.map Grid.ofRows
private theorem box27686_10_gram85_run0_eq : (box27686_10_gram83_right.bind (run row27686Orientation.signs 2 0xa341a471)) = box27686_10_gram85_run0 := by decide +kernel

private theorem box27686_10_gram85_run : box27686_10_gram83_right.bind (run row27686Orientation.signs 2 0xa341a471) = box27686_10_gram85_run0 :=
  box27686_10_gram85_run0_eq

private def box27686_10_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram85_run0 0 0 3 7 (1451272805532) false).map Grid.toRows)
private def box27686_10_gram85_left : Option (Grid 12) := box27686_10_gram85_leftRows.map Grid.ofRows
private theorem box27686_10_gram85_left_eq : splitChild? row27686Orientation.signs box27686_10_gram85_run0 0 0 3 7 (1451272805532) false = box27686_10_gram85_left := by decide +kernel

private def box27686_10_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram85_run0 0 0 3 7 (1451272805532) true).map Grid.toRows)
private def box27686_10_gram85_right : Option (Grid 12) := box27686_10_gram85_rightRows.map Grid.ofRows
private theorem box27686_10_gram85_right_eq : splitChild? row27686Orientation.signs box27686_10_gram85_run0 0 0 3 7 (1451272805532) true = box27686_10_gram85_right := by decide +kernel

private def box27686_10_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram85_left.bind (run row27686Orientation.signs 9 0x90749783987387a1987187a39173a3717031))).map Grid.toRows)
private def box27686_10_gram86_run0 : Option (Grid 12) := box27686_10_gram86_run0Rows.map Grid.ofRows
private theorem box27686_10_gram86_run0_eq : (box27686_10_gram85_left.bind (run row27686Orientation.signs 9 0x90749783987387a1987187a39173a3717031)) = box27686_10_gram86_run0 := by decide +kernel

private theorem box27686_10_gram86_run : box27686_10_gram85_left.bind (run row27686Orientation.signs 9 0x90749783987387a1987187a39173a3717031) = box27686_10_gram86_run0 :=
  box27686_10_gram86_run0_eq

def box27686_10_gram86 : Tree 12 := .close 9 0x90749783987387a1987187a39173a3717031
private theorem box27686_10_gram86_checked : box27686_10_gram86.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram85_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram86_run (by decide +kernel)

private def box27686_10_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram85_right.bind (run row27686Orientation.signs 10 0x90749783987387a19871974087a39173a3717031))).map Grid.toRows)
private def box27686_10_gram87_run0 : Option (Grid 12) := box27686_10_gram87_run0Rows.map Grid.ofRows
private theorem box27686_10_gram87_run0_eq : (box27686_10_gram85_right.bind (run row27686Orientation.signs 10 0x90749783987387a19871974087a39173a3717031)) = box27686_10_gram87_run0 := by decide +kernel

private theorem box27686_10_gram87_run : box27686_10_gram85_right.bind (run row27686Orientation.signs 10 0x90749783987387a19871974087a39173a3717031) = box27686_10_gram87_run0 :=
  box27686_10_gram87_run0_eq

def box27686_10_gram87 : Tree 12 := .close 10 0x90749783987387a19871974087a39173a3717031
private theorem box27686_10_gram87_checked : box27686_10_gram87.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram85_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram87_run (by decide +kernel)

def box27686_10_gram85 : Tree 12 := .split 2 0xa341a471 3 7 (1451272805532) box27686_10_gram86 box27686_10_gram87
private theorem box27686_10_gram85_checked : box27686_10_gram85.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram83_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram85_run box27686_10_gram85_left_eq box27686_10_gram85_right_eq box27686_10_gram86_checked box27686_10_gram87_checked

def box27686_10_gram83 : Tree 12 := .split 8 0x9740974191434371435154a1a4717031 1 10 (89047139133544) box27686_10_gram84 box27686_10_gram85
private theorem box27686_10_gram83_checked : box27686_10_gram83.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram79_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram83_run box27686_10_gram83_left_eq box27686_10_gram83_right_eq box27686_10_gram84_checked box27686_10_gram85_checked

def box27686_10_gram79 : Tree 12 := .split 0 0x0 1 7 (-135756195730785) box27686_10_gram80 box27686_10_gram83
private theorem box27686_10_gram79_checked : box27686_10_gram79.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram71_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram79_run box27686_10_gram79_left_eq box27686_10_gram79_right_eq box27686_10_gram80_checked box27686_10_gram83_checked

def box27686_10_gram71 : Tree 12 := .split 0 0x0 3 7 (-10570404125121) box27686_10_gram72 box27686_10_gram79
private theorem box27686_10_gram71_checked : box27686_10_gram71.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram55_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram71_run box27686_10_gram71_left_eq box27686_10_gram71_right_eq box27686_10_gram72_checked box27686_10_gram79_checked

def box27686_10_gram55 : Tree 12 := .split 0 0x0 1 10 (65692610834925) box27686_10_gram56 box27686_10_gram71
private theorem box27686_10_gram55_checked : box27686_10_gram55.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram43_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram55_run box27686_10_gram55_left_eq box27686_10_gram55_right_eq box27686_10_gram56_checked box27686_10_gram71_checked

def box27686_10_gram43 : Tree 12 := .split 0 0x0 1 7 (-159110724029404) box27686_10_gram44 box27686_10_gram55
private theorem box27686_10_gram43_checked : box27686_10_gram43.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram23_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram43_run box27686_10_gram43_left_eq box27686_10_gram43_right_eq box27686_10_gram44_checked box27686_10_gram55_checked

def box27686_10_gram23 : Tree 12 := .split 0 0x0 3 7 (-34613757986428) box27686_10_gram24 box27686_10_gram43
theorem box27686_10_gram23_checked : box27686_10_gram23.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram22_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram23_run box27686_10_gram23_left_eq box27686_10_gram23_right_eq box27686_10_gram24_checked box27686_10_gram43_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
