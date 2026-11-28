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
private theorem box27686_5_gram21_run : box27686_5_gram20_left.bind (run row27686Orientation.signs 0 0x0) = box27686_5_gram20_left :=
  run_from_zero row27686Orientation.signs 0 box27686_5_gram20_left

private def box27686_5_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram20_left 0 0 3 7 (-36904391749667) false).map Grid.toRows)
private def box27686_5_gram21_left : Option (Grid 12) := box27686_5_gram21_leftRows.map Grid.ofRows
private theorem box27686_5_gram21_left_eq : splitChild? row27686Orientation.signs box27686_5_gram20_left 0 0 3 7 (-36904391749667) false = box27686_5_gram21_left := by decide +kernel

private def box27686_5_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram20_left 0 0 3 7 (-36904391749667) true).map Grid.toRows)
private def box27686_5_gram21_right : Option (Grid 12) := box27686_5_gram21_rightRows.map Grid.ofRows
private theorem box27686_5_gram21_right_eq : splitChild? row27686Orientation.signs box27686_5_gram20_left 0 0 3 7 (-36904391749667) true = box27686_5_gram21_right := by decide +kernel

private theorem box27686_5_gram22_run : box27686_5_gram21_left.bind (run row27686Orientation.signs 0 0x0) = box27686_5_gram21_left :=
  run_from_zero row27686Orientation.signs 0 box27686_5_gram21_left

private def box27686_5_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram21_left 0 0 1 7 (-157744806918971) false).map Grid.toRows)
private def box27686_5_gram22_left : Option (Grid 12) := box27686_5_gram22_leftRows.map Grid.ofRows
private theorem box27686_5_gram22_left_eq : splitChild? row27686Orientation.signs box27686_5_gram21_left 0 0 1 7 (-157744806918971) false = box27686_5_gram22_left := by decide +kernel

private def box27686_5_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram21_left 0 0 1 7 (-157744806918971) true).map Grid.toRows)
private def box27686_5_gram22_right : Option (Grid 12) := box27686_5_gram22_rightRows.map Grid.ofRows
private theorem box27686_5_gram22_right_eq : splitChild? row27686Orientation.signs box27686_5_gram21_left 0 0 1 7 (-157744806918971) true = box27686_5_gram22_right := by decide +kernel

private def box27686_5_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram22_left.bind (run row27686Orientation.signs 6 0x439191745471974075417031))).map Grid.toRows)
private def box27686_5_gram23_run0 : Option (Grid 12) := box27686_5_gram23_run0Rows.map Grid.ofRows
private theorem box27686_5_gram23_run0_eq : (box27686_5_gram22_left.bind (run row27686Orientation.signs 6 0x439191745471974075417031)) = box27686_5_gram23_run0 := by decide +kernel

private theorem box27686_5_gram23_run : box27686_5_gram22_left.bind (run row27686Orientation.signs 6 0x439191745471974075417031) = box27686_5_gram23_run0 :=
  box27686_5_gram23_run0_eq

private def box27686_5_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram23_run0 0 0 1 10 (63442039038289) false).map Grid.toRows)
private def box27686_5_gram23_left : Option (Grid 12) := box27686_5_gram23_leftRows.map Grid.ofRows
private theorem box27686_5_gram23_left_eq : splitChild? row27686Orientation.signs box27686_5_gram23_run0 0 0 1 10 (63442039038289) false = box27686_5_gram23_left := by decide +kernel

private def box27686_5_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram23_run0 0 0 1 10 (63442039038289) true).map Grid.toRows)
private def box27686_5_gram23_right : Option (Grid 12) := box27686_5_gram23_rightRows.map Grid.ofRows
private theorem box27686_5_gram23_right_eq : splitChild? row27686Orientation.signs box27686_5_gram23_run0 0 0 1 10 (63442039038289) true = box27686_5_gram23_right := by decide +kernel

private def box27686_5_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram23_left.bind (run row27686Orientation.signs 16 0x73a88793a34198319173a4714371734171a44391a471a1749173a47171a4a451))).map Grid.toRows)
private def box27686_5_gram24_run0 : Option (Grid 12) := box27686_5_gram24_run0Rows.map Grid.ofRows
private theorem box27686_5_gram24_run0_eq : (box27686_5_gram23_left.bind (run row27686Orientation.signs 16 0x73a88793a34198319173a4714371734171a44391a471a1749173a47171a4a451)) = box27686_5_gram24_run0 := by decide +kernel

private theorem box27686_5_gram24_run : box27686_5_gram23_left.bind (run row27686Orientation.signs 16 0x73a88793a34198319173a4714371734171a44391a471a1749173a47171a4a451) = box27686_5_gram24_run0 :=
  box27686_5_gram24_run0_eq

def box27686_5_gram24 : Tree 12 := .close 16 0x73a88793a34198319173a4714371734171a44391a471a1749173a47171a4a451
private theorem box27686_5_gram24_checked : box27686_5_gram24.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram23_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram24_run (by decide +kernel)

private def box27686_5_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram23_right.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
private def box27686_5_gram25_run0 : Option (Grid 12) := box27686_5_gram25_run0Rows.map Grid.ofRows
private theorem box27686_5_gram25_run0_eq : (box27686_5_gram23_right.bind (run row27686Orientation.signs 1 0xa471)) = box27686_5_gram25_run0 := by decide +kernel

private theorem box27686_5_gram25_run : box27686_5_gram23_right.bind (run row27686Orientation.signs 1 0xa471) = box27686_5_gram25_run0 :=
  box27686_5_gram25_run0_eq

private def box27686_5_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram25_run0 0 0 3 7 (-61084450010565) false).map Grid.toRows)
private def box27686_5_gram25_left : Option (Grid 12) := box27686_5_gram25_leftRows.map Grid.ofRows
private theorem box27686_5_gram25_left_eq : splitChild? row27686Orientation.signs box27686_5_gram25_run0 0 0 3 7 (-61084450010565) false = box27686_5_gram25_left := by decide +kernel

private def box27686_5_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram25_run0 0 0 3 7 (-61084450010565) true).map Grid.toRows)
private def box27686_5_gram25_right : Option (Grid 12) := box27686_5_gram25_rightRows.map Grid.ofRows
private theorem box27686_5_gram25_right_eq : splitChild? row27686Orientation.signs box27686_5_gram25_run0 0 0 3 7 (-61084450010565) true = box27686_5_gram25_right := by decide +kernel

private def box27686_5_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram25_left.bind (run row27686Orientation.signs 10 0x73a88793a3419831917373414391974091737031))).map Grid.toRows)
private def box27686_5_gram26_run0 : Option (Grid 12) := box27686_5_gram26_run0Rows.map Grid.ofRows
private theorem box27686_5_gram26_run0_eq : (box27686_5_gram25_left.bind (run row27686Orientation.signs 10 0x73a88793a3419831917373414391974091737031)) = box27686_5_gram26_run0 := by decide +kernel

private theorem box27686_5_gram26_run : box27686_5_gram25_left.bind (run row27686Orientation.signs 10 0x73a88793a3419831917373414391974091737031) = box27686_5_gram26_run0 :=
  box27686_5_gram26_run0_eq

def box27686_5_gram26 : Tree 12 := .close 10 0x73a88793a3419831917373414391974091737031
private theorem box27686_5_gram26_checked : box27686_5_gram26.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram25_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram26_run (by decide +kernel)

private theorem box27686_5_gram27_run : box27686_5_gram25_right.bind (run row27686Orientation.signs 0 0x0) = box27686_5_gram25_right :=
  run_from_zero row27686Orientation.signs 0 box27686_5_gram25_right

private def box27686_5_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram25_right 0 0 1 7 (-181320498889142) false).map Grid.toRows)
private def box27686_5_gram27_left : Option (Grid 12) := box27686_5_gram27_leftRows.map Grid.ofRows
private theorem box27686_5_gram27_left_eq : splitChild? row27686Orientation.signs box27686_5_gram25_right 0 0 1 7 (-181320498889142) false = box27686_5_gram27_left := by decide +kernel

private def box27686_5_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram25_right 0 0 1 7 (-181320498889142) true).map Grid.toRows)
private def box27686_5_gram27_right : Option (Grid 12) := box27686_5_gram27_rightRows.map Grid.ofRows
private theorem box27686_5_gram27_right_eq : splitChild? row27686Orientation.signs box27686_5_gram25_right 0 0 1 7 (-181320498889142) true = box27686_5_gram27_right := by decide +kernel

private def box27686_5_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram27_left.bind (run row27686Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27686_5_gram28_run0 : Option (Grid 12) := box27686_5_gram28_run0Rows.map Grid.ofRows
private theorem box27686_5_gram28_run0_eq : (box27686_5_gram27_left.bind (run row27686Orientation.signs 1 0x7210)) = box27686_5_gram28_run0 := by decide +kernel

private theorem box27686_5_gram28_run : box27686_5_gram27_left.bind (run row27686Orientation.signs 1 0x7210) = box27686_5_gram28_run0 :=
  box27686_5_gram28_run0_eq

def box27686_5_gram28 : Tree 12 := .close 1 0x7210
private theorem box27686_5_gram28_checked : box27686_5_gram28.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram27_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram28_run (by decide +kernel)

private def box27686_5_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram27_right.bind (run row27686Orientation.signs 11 0x91a7a197a983a34198319740a9749173a47143717031))).map Grid.toRows)
private def box27686_5_gram29_run0 : Option (Grid 12) := box27686_5_gram29_run0Rows.map Grid.ofRows
private theorem box27686_5_gram29_run0_eq : (box27686_5_gram27_right.bind (run row27686Orientation.signs 11 0x91a7a197a983a34198319740a9749173a47143717031)) = box27686_5_gram29_run0 := by decide +kernel

private theorem box27686_5_gram29_run : box27686_5_gram27_right.bind (run row27686Orientation.signs 11 0x91a7a197a983a34198319740a9749173a47143717031) = box27686_5_gram29_run0 :=
  box27686_5_gram29_run0_eq

def box27686_5_gram29 : Tree 12 := .close 11 0x91a7a197a983a34198319740a9749173a47143717031
private theorem box27686_5_gram29_checked : box27686_5_gram29.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram27_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram29_run (by decide +kernel)

def box27686_5_gram27 : Tree 12 := .split 0 0x0 1 7 (-181320498889142) box27686_5_gram28 box27686_5_gram29
private theorem box27686_5_gram27_checked : box27686_5_gram27.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram25_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram27_run box27686_5_gram27_left_eq box27686_5_gram27_right_eq box27686_5_gram28_checked box27686_5_gram29_checked

def box27686_5_gram25 : Tree 12 := .split 1 0xa471 3 7 (-61084450010565) box27686_5_gram26 box27686_5_gram27
private theorem box27686_5_gram25_checked : box27686_5_gram25.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram23_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram25_run box27686_5_gram25_left_eq box27686_5_gram25_right_eq box27686_5_gram26_checked box27686_5_gram27_checked

def box27686_5_gram23 : Tree 12 := .split 6 0x439191745471974075417031 1 10 (63442039038289) box27686_5_gram24 box27686_5_gram25
private theorem box27686_5_gram23_checked : box27686_5_gram23.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram22_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram23_run box27686_5_gram23_left_eq box27686_5_gram23_right_eq box27686_5_gram24_checked box27686_5_gram25_checked

private def box27686_5_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram22_right.bind (run row27686Orientation.signs 1 0x5471))).map Grid.toRows)
private def box27686_5_gram30_run0 : Option (Grid 12) := box27686_5_gram30_run0Rows.map Grid.ofRows
private theorem box27686_5_gram30_run0_eq : (box27686_5_gram22_right.bind (run row27686Orientation.signs 1 0x5471)) = box27686_5_gram30_run0 := by decide +kernel

private theorem box27686_5_gram30_run : box27686_5_gram22_right.bind (run row27686Orientation.signs 1 0x5471) = box27686_5_gram30_run0 :=
  box27686_5_gram30_run0_eq

private def box27686_5_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram30_run0 0 0 1 10 (63442039038289) false).map Grid.toRows)
private def box27686_5_gram30_left : Option (Grid 12) := box27686_5_gram30_leftRows.map Grid.ofRows
private theorem box27686_5_gram30_left_eq : splitChild? row27686Orientation.signs box27686_5_gram30_run0 0 0 1 10 (63442039038289) false = box27686_5_gram30_left := by decide +kernel

private def box27686_5_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram30_run0 0 0 1 10 (63442039038289) true).map Grid.toRows)
private def box27686_5_gram30_right : Option (Grid 12) := box27686_5_gram30_rightRows.map Grid.ofRows
private theorem box27686_5_gram30_right_eq : splitChild? row27686Orientation.signs box27686_5_gram30_run0 0 0 1 10 (63442039038289) true = box27686_5_gram30_right := by decide +kernel

private def box27686_5_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram30_left.bind (run row27686Orientation.signs 3 0x437575a154a1))).map Grid.toRows)
private def box27686_5_gram31_run0 : Option (Grid 12) := box27686_5_gram31_run0Rows.map Grid.ofRows
private theorem box27686_5_gram31_run0_eq : (box27686_5_gram30_left.bind (run row27686Orientation.signs 3 0x437575a154a1)) = box27686_5_gram31_run0 := by decide +kernel

private theorem box27686_5_gram31_run : box27686_5_gram30_left.bind (run row27686Orientation.signs 3 0x437575a154a1) = box27686_5_gram31_run0 :=
  box27686_5_gram31_run0_eq

private def box27686_5_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram31_run0 0 0 1 7 (-134169114948801) false).map Grid.toRows)
private def box27686_5_gram31_left : Option (Grid 12) := box27686_5_gram31_leftRows.map Grid.ofRows
private theorem box27686_5_gram31_left_eq : splitChild? row27686Orientation.signs box27686_5_gram31_run0 0 0 1 7 (-134169114948801) false = box27686_5_gram31_left := by decide +kernel

private def box27686_5_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram31_run0 0 0 1 7 (-134169114948801) true).map Grid.toRows)
private def box27686_5_gram31_right : Option (Grid 12) := box27686_5_gram31_rightRows.map Grid.ofRows
private theorem box27686_5_gram31_right_eq : splitChild? row27686Orientation.signs box27686_5_gram31_run0 0 0 1 7 (-134169114948801) true = box27686_5_gram31_right := by decide +kernel

private def box27686_5_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram31_left.bind (run row27686Orientation.signs 7 0x41734371734143a7a471a3717341))).map Grid.toRows)
private def box27686_5_gram32_run0 : Option (Grid 12) := box27686_5_gram32_run0Rows.map Grid.ofRows
private theorem box27686_5_gram32_run0_eq : (box27686_5_gram31_left.bind (run row27686Orientation.signs 7 0x41734371734143a7a471a3717341)) = box27686_5_gram32_run0 := by decide +kernel

private theorem box27686_5_gram32_run : box27686_5_gram31_left.bind (run row27686Orientation.signs 7 0x41734371734143a7a471a3717341) = box27686_5_gram32_run0 :=
  box27686_5_gram32_run0_eq

def box27686_5_gram32 : Tree 12 := .close 7 0x41734371734143a7a471a3717341
private theorem box27686_5_gram32_checked : box27686_5_gram32.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram31_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram32_run (by decide +kernel)

private def box27686_5_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram31_right.bind (run row27686Orientation.signs 6 0x71434371734143a7a471a371))).map Grid.toRows)
private def box27686_5_gram33_run0 : Option (Grid 12) := box27686_5_gram33_run0Rows.map Grid.ofRows
private theorem box27686_5_gram33_run0_eq : (box27686_5_gram31_right.bind (run row27686Orientation.signs 6 0x71434371734143a7a471a371)) = box27686_5_gram33_run0 := by decide +kernel

private theorem box27686_5_gram33_run : box27686_5_gram31_right.bind (run row27686Orientation.signs 6 0x71434371734143a7a471a371) = box27686_5_gram33_run0 :=
  box27686_5_gram33_run0_eq

def box27686_5_gram33 : Tree 12 := .close 6 0x71434371734143a7a471a371
private theorem box27686_5_gram33_checked : box27686_5_gram33.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram31_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram33_run (by decide +kernel)

def box27686_5_gram31 : Tree 12 := .split 3 0x437575a154a1 1 7 (-134169114948801) box27686_5_gram32 box27686_5_gram33
private theorem box27686_5_gram31_checked : box27686_5_gram31.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram30_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram31_run box27686_5_gram31_left_eq box27686_5_gram31_right_eq box27686_5_gram32_checked box27686_5_gram33_checked

private theorem box27686_5_gram34_run : box27686_5_gram30_right.bind (run row27686Orientation.signs 0 0x0) = box27686_5_gram30_right :=
  run_from_zero row27686Orientation.signs 0 box27686_5_gram30_right

private def box27686_5_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram30_right 0 0 1 7 (-134169114948801) false).map Grid.toRows)
private def box27686_5_gram34_left : Option (Grid 12) := box27686_5_gram34_leftRows.map Grid.ofRows
private theorem box27686_5_gram34_left_eq : splitChild? row27686Orientation.signs box27686_5_gram30_right 0 0 1 7 (-134169114948801) false = box27686_5_gram34_left := by decide +kernel

private def box27686_5_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram30_right 0 0 1 7 (-134169114948801) true).map Grid.toRows)
private def box27686_5_gram34_right : Option (Grid 12) := box27686_5_gram34_rightRows.map Grid.ofRows
private theorem box27686_5_gram34_right_eq : splitChild? row27686Orientation.signs box27686_5_gram30_right 0 0 1 7 (-134169114948801) true = box27686_5_gram34_right := by decide +kernel

private def box27686_5_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram34_left.bind (run row27686Orientation.signs 7 0x4173734143717341437575a15471))).map Grid.toRows)
private def box27686_5_gram35_run0 : Option (Grid 12) := box27686_5_gram35_run0Rows.map Grid.ofRows
private theorem box27686_5_gram35_run0_eq : (box27686_5_gram34_left.bind (run row27686Orientation.signs 7 0x4173734143717341437575a15471)) = box27686_5_gram35_run0 := by decide +kernel

private theorem box27686_5_gram35_run : box27686_5_gram34_left.bind (run row27686Orientation.signs 7 0x4173734143717341437575a15471) = box27686_5_gram35_run0 :=
  box27686_5_gram35_run0_eq

def box27686_5_gram35 : Tree 12 := .close 7 0x4173734143717341437575a15471
private theorem box27686_5_gram35_checked : box27686_5_gram35.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram34_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram35_run (by decide +kernel)

private def box27686_5_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram34_right.bind (run row27686Orientation.signs 5 0x7341437575a154a1a471))).map Grid.toRows)
private def box27686_5_gram36_run0 : Option (Grid 12) := box27686_5_gram36_run0Rows.map Grid.ofRows
private theorem box27686_5_gram36_run0_eq : (box27686_5_gram34_right.bind (run row27686Orientation.signs 5 0x7341437575a154a1a471)) = box27686_5_gram36_run0 := by decide +kernel

private theorem box27686_5_gram36_run : box27686_5_gram34_right.bind (run row27686Orientation.signs 5 0x7341437575a154a1a471) = box27686_5_gram36_run0 :=
  box27686_5_gram36_run0_eq

def box27686_5_gram36 : Tree 12 := .close 5 0x7341437575a154a1a471
private theorem box27686_5_gram36_checked : box27686_5_gram36.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram34_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram36_run (by decide +kernel)

def box27686_5_gram34 : Tree 12 := .split 0 0x0 1 7 (-134169114948801) box27686_5_gram35 box27686_5_gram36
private theorem box27686_5_gram34_checked : box27686_5_gram34.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram30_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram34_run box27686_5_gram34_left_eq box27686_5_gram34_right_eq box27686_5_gram35_checked box27686_5_gram36_checked

def box27686_5_gram30 : Tree 12 := .split 1 0x5471 1 10 (63442039038289) box27686_5_gram31 box27686_5_gram34
private theorem box27686_5_gram30_checked : box27686_5_gram30.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram22_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram30_run box27686_5_gram30_left_eq box27686_5_gram30_right_eq box27686_5_gram31_checked box27686_5_gram34_checked

def box27686_5_gram22 : Tree 12 := .split 0 0x0 1 7 (-157744806918971) box27686_5_gram23 box27686_5_gram30
private theorem box27686_5_gram22_checked : box27686_5_gram22.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram21_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram22_run box27686_5_gram22_left_eq box27686_5_gram22_right_eq box27686_5_gram23_checked box27686_5_gram30_checked

private theorem box27686_5_gram37_run : box27686_5_gram21_right.bind (run row27686Orientation.signs 0 0x0) = box27686_5_gram21_right :=
  run_from_zero row27686Orientation.signs 0 box27686_5_gram21_right

private def box27686_5_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram21_right 0 0 1 7 (-157744806918971) false).map Grid.toRows)
private def box27686_5_gram37_left : Option (Grid 12) := box27686_5_gram37_leftRows.map Grid.ofRows
private theorem box27686_5_gram37_left_eq : splitChild? row27686Orientation.signs box27686_5_gram21_right 0 0 1 7 (-157744806918971) false = box27686_5_gram37_left := by decide +kernel

private def box27686_5_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram21_right 0 0 1 7 (-157744806918971) true).map Grid.toRows)
private def box27686_5_gram37_right : Option (Grid 12) := box27686_5_gram37_rightRows.map Grid.ofRows
private theorem box27686_5_gram37_right_eq : splitChild? row27686Orientation.signs box27686_5_gram21_right 0 0 1 7 (-157744806918971) true = box27686_5_gram37_right := by decide +kernel

private def box27686_5_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram37_left.bind (run row27686Orientation.signs 9 0x321097402130321021a75471327170417531))).map Grid.toRows)
private def box27686_5_gram38_run0 : Option (Grid 12) := box27686_5_gram38_run0Rows.map Grid.ofRows
private theorem box27686_5_gram38_run0_eq : (box27686_5_gram37_left.bind (run row27686Orientation.signs 9 0x321097402130321021a75471327170417531)) = box27686_5_gram38_run0 := by decide +kernel

private theorem box27686_5_gram38_run : box27686_5_gram37_left.bind (run row27686Orientation.signs 9 0x321097402130321021a75471327170417531) = box27686_5_gram38_run0 :=
  box27686_5_gram38_run0_eq

private def box27686_5_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram38_run0 0 0 1 10 (63442039038289) false).map Grid.toRows)
private def box27686_5_gram38_left : Option (Grid 12) := box27686_5_gram38_leftRows.map Grid.ofRows
private theorem box27686_5_gram38_left_eq : splitChild? row27686Orientation.signs box27686_5_gram38_run0 0 0 1 10 (63442039038289) false = box27686_5_gram38_left := by decide +kernel

private def box27686_5_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram38_run0 0 0 1 10 (63442039038289) true).map Grid.toRows)
private def box27686_5_gram38_right : Option (Grid 12) := box27686_5_gram38_rightRows.map Grid.ofRows
private theorem box27686_5_gram38_right_eq : splitChild? row27686Orientation.signs box27686_5_gram38_run0 0 0 1 10 (63442039038289) true = box27686_5_gram38_right := by decide +kernel

private def box27686_5_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram38_left.bind (run row27686Orientation.signs 32 0x639771a4a17490736073765375a1a47170319740639771a4a471703171a4a4719670637071a4a17476536352a471632052a7609771a4a174765375a1a271a451))).map Grid.toRows)
private def box27686_5_gram39_run0 : Option (Grid 12) := box27686_5_gram39_run0Rows.map Grid.ofRows
private theorem box27686_5_gram39_run0_eq : (box27686_5_gram38_left.bind (run row27686Orientation.signs 32 0x639771a4a17490736073765375a1a47170319740639771a4a471703171a4a4719670637071a4a17476536352a471632052a7609771a4a174765375a1a271a451)) = box27686_5_gram39_run0 := by decide +kernel

private theorem box27686_5_gram39_run : box27686_5_gram38_left.bind (run row27686Orientation.signs 32 0x639771a4a17490736073765375a1a47170319740639771a4a471703171a4a4719670637071a4a17476536352a471632052a7609771a4a174765375a1a271a451) = box27686_5_gram39_run0 :=
  box27686_5_gram39_run0_eq

private def box27686_5_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram39_run0 0 0 3 7 (-12724333488769) false).map Grid.toRows)
private def box27686_5_gram39_left : Option (Grid 12) := box27686_5_gram39_leftRows.map Grid.ofRows
private theorem box27686_5_gram39_left_eq : splitChild? row27686Orientation.signs box27686_5_gram39_run0 0 0 3 7 (-12724333488769) false = box27686_5_gram39_left := by decide +kernel

private def box27686_5_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram39_run0 0 0 3 7 (-12724333488769) true).map Grid.toRows)
private def box27686_5_gram39_right : Option (Grid 12) := box27686_5_gram39_rightRows.map Grid.ofRows
private theorem box27686_5_gram39_right_eq : splitChild? row27686Orientation.signs box27686_5_gram39_run0 0 0 3 7 (-12724333488769) true = box27686_5_gram39_right := by decide +kernel

private def box27686_5_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram39_left.bind (run row27686Orientation.signs 2 0x43714370))).map Grid.toRows)
private def box27686_5_gram40_run0 : Option (Grid 12) := box27686_5_gram40_run0Rows.map Grid.ofRows
private theorem box27686_5_gram40_run0_eq : (box27686_5_gram39_left.bind (run row27686Orientation.signs 2 0x43714370)) = box27686_5_gram40_run0 := by decide +kernel

private theorem box27686_5_gram40_run : box27686_5_gram39_left.bind (run row27686Orientation.signs 2 0x43714370) = box27686_5_gram40_run0 :=
  box27686_5_gram40_run0_eq

private def box27686_5_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram40_run0 0 0 1 10 (41854834414798) false).map Grid.toRows)
private def box27686_5_gram40_left : Option (Grid 12) := box27686_5_gram40_leftRows.map Grid.ofRows
private theorem box27686_5_gram40_left_eq : splitChild? row27686Orientation.signs box27686_5_gram40_run0 0 0 1 10 (41854834414798) false = box27686_5_gram40_left := by decide +kernel

private def box27686_5_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram40_run0 0 0 1 10 (41854834414798) true).map Grid.toRows)
private def box27686_5_gram40_right : Option (Grid 12) := box27686_5_gram40_rightRows.map Grid.ofRows
private theorem box27686_5_gram40_right_eq : splitChild? row27686Orientation.signs box27686_5_gram40_run0 0 0 1 10 (41854834414798) true = box27686_5_gram40_right := by decide +kernel

private def box27686_5_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram40_left.bind (run row27686Orientation.signs 2 0x705275a1))).map Grid.toRows)
private def box27686_5_gram41_run0 : Option (Grid 12) := box27686_5_gram41_run0Rows.map Grid.ofRows
private theorem box27686_5_gram41_run0_eq : (box27686_5_gram40_left.bind (run row27686Orientation.signs 2 0x705275a1)) = box27686_5_gram41_run0 := by decide +kernel

private theorem box27686_5_gram41_run : box27686_5_gram40_left.bind (run row27686Orientation.signs 2 0x705275a1) = box27686_5_gram41_run0 :=
  box27686_5_gram41_run0_eq

def box27686_5_gram41 : Tree 12 := .close 2 0x705275a1
private theorem box27686_5_gram41_checked : box27686_5_gram41.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram40_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram41_run (by decide +kernel)

private def box27686_5_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram40_right.bind (run row27686Orientation.signs 18 0xa19791a471a4a983a34198709740a97487a380a39073a471a071a341a041703171a4a471))).map Grid.toRows)
private def box27686_5_gram42_run0 : Option (Grid 12) := box27686_5_gram42_run0Rows.map Grid.ofRows
private theorem box27686_5_gram42_run0_eq : (box27686_5_gram40_right.bind (run row27686Orientation.signs 18 0xa19791a471a4a983a34198709740a97487a380a39073a471a071a341a041703171a4a471)) = box27686_5_gram42_run0 := by decide +kernel

private theorem box27686_5_gram42_run : box27686_5_gram40_right.bind (run row27686Orientation.signs 18 0xa19791a471a4a983a34198709740a97487a380a39073a471a071a341a041703171a4a471) = box27686_5_gram42_run0 :=
  box27686_5_gram42_run0_eq

def box27686_5_gram42 : Tree 12 := .close 18 0xa19791a471a4a983a34198709740a97487a380a39073a471a071a341a041703171a4a471
private theorem box27686_5_gram42_checked : box27686_5_gram42.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram40_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram42_run (by decide +kernel)

def box27686_5_gram40 : Tree 12 := .split 2 0x43714370 1 10 (41854834414798) box27686_5_gram41 box27686_5_gram42
private theorem box27686_5_gram40_checked : box27686_5_gram40.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram39_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram40_run box27686_5_gram40_left_eq box27686_5_gram40_right_eq box27686_5_gram41_checked box27686_5_gram42_checked

private def box27686_5_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram39_right.bind (run row27686Orientation.signs 32 0x70a880a7a0978793a98390739863a07286a1a071a651a3417031a621a3214370974071302130632032106397a974a174967361737653615275a1a471a271a25170319740713021306320321052a76397a174967321739073765375a1a471a2713271703163709740))).map Grid.toRows)
private def box27686_5_gram43_run0 : Option (Grid 12) := box27686_5_gram43_run0Rows.map Grid.ofRows
private theorem box27686_5_gram43_run0_eq : (box27686_5_gram39_right.bind (run row27686Orientation.signs 32 0x70a880a7a0978793a98390739863a07286a1a071a651a3417031a621a3214370974071302130632032106397a974a174967361737653615275a1a471a271a25170319740713021306320321052a76397a174967321739073765375a1a471a2713271703163709740)) = box27686_5_gram43_run0 := by decide +kernel

private def box27686_5_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram43_run0.bind (run row27686Orientation.signs 20 0x70a880a7a0978793a98390739863a07286a1a071a651a3417031a621a32143709740713021306320))).map Grid.toRows)
private def box27686_5_gram43_run32 : Option (Grid 12) := box27686_5_gram43_run32Rows.map Grid.ofRows
private theorem box27686_5_gram43_run32_eq : (box27686_5_gram43_run0.bind (run row27686Orientation.signs 20 0x70a880a7a0978793a98390739863a07286a1a071a651a3417031a621a32143709740713021306320)) = box27686_5_gram43_run32 := by decide +kernel

private theorem box27686_5_gram43_run : box27686_5_gram39_right.bind (run row27686Orientation.signs 52 0x70a880a7a0978793a98390739863a07286a1a071a651a3417031a621a3214370974071302130632032106397a974a174967361737653615275a1a471a271a25170319740713021306320321052a76397a174967321739073765375a1a471a2713271703163709740) = box27686_5_gram43_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x70a880a7a0978793a98390739863a07286a1a071a651a3417031a621a3214370974071302130632032106397a974a174967361737653615275a1a471a271a25170319740713021306320321052a76397a174967321739073765375a1a471a2713271703163709740 box27686_5_gram43_run0_eq (box27686_5_gram43_run32_eq)

def box27686_5_gram43 : Tree 12 := .close 52 0x70a880a7a0978793a98390739863a07286a1a071a651a3417031a621a3214370974071302130632032106397a974a174967361737653615275a1a471a271a25170319740713021306320321052a76397a174967321739073765375a1a471a2713271703163709740
private theorem box27686_5_gram43_checked : box27686_5_gram43.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram39_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram43_run (by decide +kernel)

def box27686_5_gram39 : Tree 12 := .split 32 0x639771a4a17490736073765375a1a47170319740639771a4a471703171a4a4719670637071a4a17476536352a471632052a7609771a4a174765375a1a271a451 3 7 (-12724333488769) box27686_5_gram40 box27686_5_gram43
private theorem box27686_5_gram39_checked : box27686_5_gram39.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram38_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram39_run box27686_5_gram39_left_eq box27686_5_gram39_right_eq box27686_5_gram40_checked box27686_5_gram43_checked

private def box27686_5_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram38_right.bind (run row27686Orientation.signs 1 0xa974))).map Grid.toRows)
private def box27686_5_gram44_run0 : Option (Grid 12) := box27686_5_gram44_run0Rows.map Grid.ofRows
private theorem box27686_5_gram44_run0_eq : (box27686_5_gram38_right.bind (run row27686Orientation.signs 1 0xa974)) = box27686_5_gram44_run0 := by decide +kernel

private theorem box27686_5_gram44_run : box27686_5_gram38_right.bind (run row27686Orientation.signs 1 0xa974) = box27686_5_gram44_run0 :=
  box27686_5_gram44_run0_eq

private def box27686_5_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram44_run0 0 0 3 7 (-12724333488769) false).map Grid.toRows)
private def box27686_5_gram44_left : Option (Grid 12) := box27686_5_gram44_leftRows.map Grid.ofRows
private theorem box27686_5_gram44_left_eq : splitChild? row27686Orientation.signs box27686_5_gram44_run0 0 0 3 7 (-12724333488769) false = box27686_5_gram44_left := by decide +kernel

private def box27686_5_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram44_run0 0 0 3 7 (-12724333488769) true).map Grid.toRows)
private def box27686_5_gram44_right : Option (Grid 12) := box27686_5_gram44_rightRows.map Grid.ofRows
private theorem box27686_5_gram44_right_eq : splitChild? row27686Orientation.signs box27686_5_gram44_run0 0 0 3 7 (-12724333488769) true = box27686_5_gram44_right := by decide +kernel

private def box27686_5_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram44_left.bind (run row27686Orientation.signs 6 0x437097409073703171307031))).map Grid.toRows)
private def box27686_5_gram45_run0 : Option (Grid 12) := box27686_5_gram45_run0Rows.map Grid.ofRows
private theorem box27686_5_gram45_run0_eq : (box27686_5_gram44_left.bind (run row27686Orientation.signs 6 0x437097409073703171307031)) = box27686_5_gram45_run0 := by decide +kernel

private theorem box27686_5_gram45_run : box27686_5_gram44_left.bind (run row27686Orientation.signs 6 0x437097409073703171307031) = box27686_5_gram45_run0 :=
  box27686_5_gram45_run0_eq

private def box27686_5_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram45_run0 0 0 1 10 (87017731008459) false).map Grid.toRows)
private def box27686_5_gram45_left : Option (Grid 12) := box27686_5_gram45_leftRows.map Grid.ofRows
private theorem box27686_5_gram45_left_eq : splitChild? row27686Orientation.signs box27686_5_gram45_run0 0 0 1 10 (87017731008459) false = box27686_5_gram45_left := by decide +kernel

private def box27686_5_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram45_run0 0 0 1 10 (87017731008459) true).map Grid.toRows)
private def box27686_5_gram45_right : Option (Grid 12) := box27686_5_gram45_rightRows.map Grid.ofRows
private theorem box27686_5_gram45_right_eq : splitChild? row27686Orientation.signs box27686_5_gram45_run0 0 0 1 10 (87017731008459) true = box27686_5_gram45_right := by decide +kernel

private def box27686_5_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram45_left.bind (run row27686Orientation.signs 6 0x73a88793987087a3a341a471))).map Grid.toRows)
private def box27686_5_gram46_run0 : Option (Grid 12) := box27686_5_gram46_run0Rows.map Grid.ofRows
private theorem box27686_5_gram46_run0_eq : (box27686_5_gram45_left.bind (run row27686Orientation.signs 6 0x73a88793987087a3a341a471)) = box27686_5_gram46_run0 := by decide +kernel

private theorem box27686_5_gram46_run : box27686_5_gram45_left.bind (run row27686Orientation.signs 6 0x73a88793987087a3a341a471) = box27686_5_gram46_run0 :=
  box27686_5_gram46_run0_eq

def box27686_5_gram46 : Tree 12 := .close 6 0x73a88793987087a3a341a471
private theorem box27686_5_gram46_checked : box27686_5_gram46.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram45_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram46_run (by decide +kernel)

private theorem box27686_5_gram47_run : box27686_5_gram45_right.bind (run row27686Orientation.signs 0 0x0) = box27686_5_gram45_right :=
  run_from_zero row27686Orientation.signs 0 box27686_5_gram45_right

private def box27686_5_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram45_right 0 0 1 7 (-178312543368857) false).map Grid.toRows)
private def box27686_5_gram47_left : Option (Grid 12) := box27686_5_gram47_leftRows.map Grid.ofRows
private theorem box27686_5_gram47_left_eq : splitChild? row27686Orientation.signs box27686_5_gram45_right 0 0 1 7 (-178312543368857) false = box27686_5_gram47_left := by decide +kernel

private def box27686_5_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram45_right 0 0 1 7 (-178312543368857) true).map Grid.toRows)
private def box27686_5_gram47_right : Option (Grid 12) := box27686_5_gram47_rightRows.map Grid.ofRows
private theorem box27686_5_gram47_right_eq : splitChild? row27686Orientation.signs box27686_5_gram45_right 0 0 1 7 (-178312543368857) true = box27686_5_gram47_right := by decide +kernel

private def box27686_5_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram47_left.bind (run row27686Orientation.signs 1 0x3071))).map Grid.toRows)
private def box27686_5_gram48_run0 : Option (Grid 12) := box27686_5_gram48_run0Rows.map Grid.ofRows
private theorem box27686_5_gram48_run0_eq : (box27686_5_gram47_left.bind (run row27686Orientation.signs 1 0x3071)) = box27686_5_gram48_run0 := by decide +kernel

private theorem box27686_5_gram48_run : box27686_5_gram47_left.bind (run row27686Orientation.signs 1 0x3071) = box27686_5_gram48_run0 :=
  box27686_5_gram48_run0_eq

def box27686_5_gram48 : Tree 12 := .close 1 0x3071
private theorem box27686_5_gram48_checked : box27686_5_gram48.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram47_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram48_run (by decide +kernel)

private def box27686_5_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram47_right.bind (run row27686Orientation.signs 11 0xa094a983a083a341a0419831403191409173a4714371))).map Grid.toRows)
private def box27686_5_gram49_run0 : Option (Grid 12) := box27686_5_gram49_run0Rows.map Grid.ofRows
private theorem box27686_5_gram49_run0_eq : (box27686_5_gram47_right.bind (run row27686Orientation.signs 11 0xa094a983a083a341a0419831403191409173a4714371)) = box27686_5_gram49_run0 := by decide +kernel

private theorem box27686_5_gram49_run : box27686_5_gram47_right.bind (run row27686Orientation.signs 11 0xa094a983a083a341a0419831403191409173a4714371) = box27686_5_gram49_run0 :=
  box27686_5_gram49_run0_eq

def box27686_5_gram49 : Tree 12 := .close 11 0xa094a983a083a341a0419831403191409173a4714371
private theorem box27686_5_gram49_checked : box27686_5_gram49.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram47_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram49_run (by decide +kernel)

def box27686_5_gram47 : Tree 12 := .split 0 0x0 1 7 (-178312543368857) box27686_5_gram48 box27686_5_gram49
private theorem box27686_5_gram47_checked : box27686_5_gram47.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram45_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram47_run box27686_5_gram47_left_eq box27686_5_gram47_right_eq box27686_5_gram48_checked box27686_5_gram49_checked

def box27686_5_gram45 : Tree 12 := .split 6 0x437097409073703171307031 1 10 (87017731008459) box27686_5_gram46 box27686_5_gram47
private theorem box27686_5_gram45_checked : box27686_5_gram45.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram44_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram45_run box27686_5_gram45_left_eq box27686_5_gram45_right_eq box27686_5_gram46_checked box27686_5_gram47_checked

private def box27686_5_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram44_right.bind (run row27686Orientation.signs 19 0xa471703150214370974071302130321080939073703197407130213090737031713032717031))).map Grid.toRows)
private def box27686_5_gram50_run0 : Option (Grid 12) := box27686_5_gram50_run0Rows.map Grid.ofRows
private theorem box27686_5_gram50_run0_eq : (box27686_5_gram44_right.bind (run row27686Orientation.signs 19 0xa471703150214370974071302130321080939073703197407130213090737031713032717031)) = box27686_5_gram50_run0 := by decide +kernel

private theorem box27686_5_gram50_run : box27686_5_gram44_right.bind (run row27686Orientation.signs 19 0xa471703150214370974071302130321080939073703197407130213090737031713032717031) = box27686_5_gram50_run0 :=
  box27686_5_gram50_run0_eq

private def box27686_5_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram50_run0 0 0 1 10 (87017731008459) false).map Grid.toRows)
private def box27686_5_gram50_left : Option (Grid 12) := box27686_5_gram50_leftRows.map Grid.ofRows
private theorem box27686_5_gram50_left_eq : splitChild? row27686Orientation.signs box27686_5_gram50_run0 0 0 1 10 (87017731008459) false = box27686_5_gram50_left := by decide +kernel

private def box27686_5_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram50_run0 0 0 1 10 (87017731008459) true).map Grid.toRows)
private def box27686_5_gram50_right : Option (Grid 12) := box27686_5_gram50_rightRows.map Grid.ofRows
private theorem box27686_5_gram50_right_eq : splitChild? row27686Orientation.signs box27686_5_gram50_run0 0 0 1 10 (87017731008459) true = box27686_5_gram50_right := by decide +kernel

private def box27686_5_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram50_left.bind (run row27686Orientation.signs 6 0xa983a970987087a3a073a341))).map Grid.toRows)
private def box27686_5_gram51_run0 : Option (Grid 12) := box27686_5_gram51_run0Rows.map Grid.ofRows
private theorem box27686_5_gram51_run0_eq : (box27686_5_gram50_left.bind (run row27686Orientation.signs 6 0xa983a970987087a3a073a341)) = box27686_5_gram51_run0 := by decide +kernel

private theorem box27686_5_gram51_run : box27686_5_gram50_left.bind (run row27686Orientation.signs 6 0xa983a970987087a3a073a341) = box27686_5_gram51_run0 :=
  box27686_5_gram51_run0_eq

def box27686_5_gram51 : Tree 12 := .close 6 0xa983a970987087a3a073a341
private theorem box27686_5_gram51_checked : box27686_5_gram51.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram50_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram51_run (by decide +kernel)

private def box27686_5_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram50_right.bind (run row27686Orientation.signs 15 0xa41040a9a097a983a051a970987087a380a3a073507375a1a471a051a341))).map Grid.toRows)
private def box27686_5_gram52_run0 : Option (Grid 12) := box27686_5_gram52_run0Rows.map Grid.ofRows
private theorem box27686_5_gram52_run0_eq : (box27686_5_gram50_right.bind (run row27686Orientation.signs 15 0xa41040a9a097a983a051a970987087a380a3a073507375a1a471a051a341)) = box27686_5_gram52_run0 := by decide +kernel

private theorem box27686_5_gram52_run : box27686_5_gram50_right.bind (run row27686Orientation.signs 15 0xa41040a9a097a983a051a970987087a380a3a073507375a1a471a051a341) = box27686_5_gram52_run0 :=
  box27686_5_gram52_run0_eq

def box27686_5_gram52 : Tree 12 := .close 15 0xa41040a9a097a983a051a970987087a380a3a073507375a1a471a051a341
private theorem box27686_5_gram52_checked : box27686_5_gram52.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram50_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram52_run (by decide +kernel)

def box27686_5_gram50 : Tree 12 := .split 19 0xa471703150214370974071302130321080939073703197407130213090737031713032717031 1 10 (87017731008459) box27686_5_gram51 box27686_5_gram52
private theorem box27686_5_gram50_checked : box27686_5_gram50.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram44_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram50_run box27686_5_gram50_left_eq box27686_5_gram50_right_eq box27686_5_gram51_checked box27686_5_gram52_checked

def box27686_5_gram44 : Tree 12 := .split 1 0xa974 3 7 (-12724333488769) box27686_5_gram45 box27686_5_gram50
private theorem box27686_5_gram44_checked : box27686_5_gram44.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram38_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram44_run box27686_5_gram44_left_eq box27686_5_gram44_right_eq box27686_5_gram45_checked box27686_5_gram50_checked

def box27686_5_gram38 : Tree 12 := .split 9 0x321097402130321021a75471327170417531 1 10 (63442039038289) box27686_5_gram39 box27686_5_gram44
private theorem box27686_5_gram38_checked : box27686_5_gram38.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram37_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram38_run box27686_5_gram38_left_eq box27686_5_gram38_right_eq box27686_5_gram39_checked box27686_5_gram44_checked

private theorem box27686_5_gram53_run : box27686_5_gram37_right.bind (run row27686Orientation.signs 0 0x0) = box27686_5_gram37_right :=
  run_from_zero row27686Orientation.signs 0 box27686_5_gram37_right

private def box27686_5_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram37_right 0 0 1 10 (63442039038289) false).map Grid.toRows)
private def box27686_5_gram53_left : Option (Grid 12) := box27686_5_gram53_leftRows.map Grid.ofRows
private theorem box27686_5_gram53_left_eq : splitChild? row27686Orientation.signs box27686_5_gram37_right 0 0 1 10 (63442039038289) false = box27686_5_gram53_left := by decide +kernel

private def box27686_5_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram37_right 0 0 1 10 (63442039038289) true).map Grid.toRows)
private def box27686_5_gram53_right : Option (Grid 12) := box27686_5_gram53_rightRows.map Grid.ofRows
private theorem box27686_5_gram53_right_eq : splitChild? row27686Orientation.signs box27686_5_gram37_right 0 0 1 10 (63442039038289) true = box27686_5_gram53_right := by decide +kernel

private theorem box27686_5_gram54_run : box27686_5_gram53_left.bind (run row27686Orientation.signs 0 0x0) = box27686_5_gram53_left :=
  run_from_zero row27686Orientation.signs 0 box27686_5_gram53_left

private def box27686_5_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram53_left 0 0 3 7 (-12724333488769) false).map Grid.toRows)
private def box27686_5_gram54_left : Option (Grid 12) := box27686_5_gram54_leftRows.map Grid.ofRows
private theorem box27686_5_gram54_left_eq : splitChild? row27686Orientation.signs box27686_5_gram53_left 0 0 3 7 (-12724333488769) false = box27686_5_gram54_left := by decide +kernel

private def box27686_5_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram53_left 0 0 3 7 (-12724333488769) true).map Grid.toRows)
private def box27686_5_gram54_right : Option (Grid 12) := box27686_5_gram54_rightRows.map Grid.ofRows
private theorem box27686_5_gram54_right_eq : splitChild? row27686Orientation.signs box27686_5_gram53_left 0 0 3 7 (-12724333488769) true = box27686_5_gram54_right := by decide +kernel

private theorem box27686_5_gram55_run : box27686_5_gram54_left.bind (run row27686Orientation.signs 0 0x0) = box27686_5_gram54_left :=
  run_from_zero row27686Orientation.signs 0 box27686_5_gram54_left

private def box27686_5_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram54_left 0 0 1 7 (-134169114948801) false).map Grid.toRows)
private def box27686_5_gram55_left : Option (Grid 12) := box27686_5_gram55_leftRows.map Grid.ofRows
private theorem box27686_5_gram55_left_eq : splitChild? row27686Orientation.signs box27686_5_gram54_left 0 0 1 7 (-134169114948801) false = box27686_5_gram55_left := by decide +kernel

private def box27686_5_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram54_left 0 0 1 7 (-134169114948801) true).map Grid.toRows)
private def box27686_5_gram55_right : Option (Grid 12) := box27686_5_gram55_rightRows.map Grid.ofRows
private theorem box27686_5_gram55_right_eq : splitChild? row27686Orientation.signs box27686_5_gram54_left 0 0 1 7 (-134169114948801) true = box27686_5_gram55_right := by decide +kernel

private def box27686_5_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram55_left.bind (run row27686Orientation.signs 7 0x73a8879191739740a37197417031))).map Grid.toRows)
private def box27686_5_gram56_run0 : Option (Grid 12) := box27686_5_gram56_run0Rows.map Grid.ofRows
private theorem box27686_5_gram56_run0_eq : (box27686_5_gram55_left.bind (run row27686Orientation.signs 7 0x73a8879191739740a37197417031)) = box27686_5_gram56_run0 := by decide +kernel

private theorem box27686_5_gram56_run : box27686_5_gram55_left.bind (run row27686Orientation.signs 7 0x73a8879191739740a37197417031) = box27686_5_gram56_run0 :=
  box27686_5_gram56_run0_eq

def box27686_5_gram56 : Tree 12 := .close 7 0x73a8879191739740a37197417031
private theorem box27686_5_gram56_checked : box27686_5_gram56.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram55_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram56_run (by decide +kernel)

private def box27686_5_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram55_right.bind (run row27686Orientation.signs 8 0x73a88793983191739740a37197417031))).map Grid.toRows)
private def box27686_5_gram57_run0 : Option (Grid 12) := box27686_5_gram57_run0Rows.map Grid.ofRows
private theorem box27686_5_gram57_run0_eq : (box27686_5_gram55_right.bind (run row27686Orientation.signs 8 0x73a88793983191739740a37197417031)) = box27686_5_gram57_run0 := by decide +kernel

private theorem box27686_5_gram57_run : box27686_5_gram55_right.bind (run row27686Orientation.signs 8 0x73a88793983191739740a37197417031) = box27686_5_gram57_run0 :=
  box27686_5_gram57_run0_eq

def box27686_5_gram57 : Tree 12 := .close 8 0x73a88793983191739740a37197417031
private theorem box27686_5_gram57_checked : box27686_5_gram57.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram55_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram57_run (by decide +kernel)

def box27686_5_gram55 : Tree 12 := .split 0 0x0 1 7 (-134169114948801) box27686_5_gram56 box27686_5_gram57
private theorem box27686_5_gram55_checked : box27686_5_gram55.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram54_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram55_run box27686_5_gram55_left_eq box27686_5_gram55_right_eq box27686_5_gram56_checked box27686_5_gram57_checked

private theorem box27686_5_gram58_run : box27686_5_gram54_right.bind (run row27686Orientation.signs 0 0x0) = box27686_5_gram54_right :=
  run_from_zero row27686Orientation.signs 0 box27686_5_gram54_right

private def box27686_5_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram54_right 0 0 1 7 (-134169114948801) false).map Grid.toRows)
private def box27686_5_gram58_left : Option (Grid 12) := box27686_5_gram58_leftRows.map Grid.ofRows
private theorem box27686_5_gram58_left_eq : splitChild? row27686Orientation.signs box27686_5_gram54_right 0 0 1 7 (-134169114948801) false = box27686_5_gram58_left := by decide +kernel

private def box27686_5_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram54_right 0 0 1 7 (-134169114948801) true).map Grid.toRows)
private def box27686_5_gram58_right : Option (Grid 12) := box27686_5_gram58_rightRows.map Grid.ofRows
private theorem box27686_5_gram58_right_eq : splitChild? row27686Orientation.signs box27686_5_gram54_right 0 0 1 7 (-134169114948801) true = box27686_5_gram58_right := by decide +kernel

private def box27686_5_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram58_left.bind (run row27686Orientation.signs 14 0x8493879198319173974040319073437143709740a471547197417031))).map Grid.toRows)
private def box27686_5_gram59_run0 : Option (Grid 12) := box27686_5_gram59_run0Rows.map Grid.ofRows
private theorem box27686_5_gram59_run0_eq : (box27686_5_gram58_left.bind (run row27686Orientation.signs 14 0x8493879198319173974040319073437143709740a471547197417031)) = box27686_5_gram59_run0 := by decide +kernel

private theorem box27686_5_gram59_run : box27686_5_gram58_left.bind (run row27686Orientation.signs 14 0x8493879198319173974040319073437143709740a471547197417031) = box27686_5_gram59_run0 :=
  box27686_5_gram59_run0_eq

private def box27686_5_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram59_run0 0 0 1 10 (39866347068118) false).map Grid.toRows)
private def box27686_5_gram59_left : Option (Grid 12) := box27686_5_gram59_leftRows.map Grid.ofRows
private theorem box27686_5_gram59_left_eq : splitChild? row27686Orientation.signs box27686_5_gram59_run0 0 0 1 10 (39866347068118) false = box27686_5_gram59_left := by decide +kernel

private def box27686_5_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram59_run0 0 0 1 10 (39866347068118) true).map Grid.toRows)
private def box27686_5_gram59_right : Option (Grid 12) := box27686_5_gram59_rightRows.map Grid.ofRows
private theorem box27686_5_gram59_right_eq : splitChild? row27686Orientation.signs box27686_5_gram59_run0 0 0 1 10 (39866347068118) true = box27686_5_gram59_right := by decide +kernel

private def box27686_5_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram59_left.bind (run row27686Orientation.signs 11 0x87a18741873073a8809484a1a34184a585a154a1a471))).map Grid.toRows)
private def box27686_5_gram60_run0 : Option (Grid 12) := box27686_5_gram60_run0Rows.map Grid.ofRows
private theorem box27686_5_gram60_run0_eq : (box27686_5_gram59_left.bind (run row27686Orientation.signs 11 0x87a18741873073a8809484a1a34184a585a154a1a471)) = box27686_5_gram60_run0 := by decide +kernel

private theorem box27686_5_gram60_run : box27686_5_gram59_left.bind (run row27686Orientation.signs 11 0x87a18741873073a8809484a1a34184a585a154a1a471) = box27686_5_gram60_run0 :=
  box27686_5_gram60_run0_eq

def box27686_5_gram60 : Tree 12 := .close 11 0x87a18741873073a8809484a1a34184a585a154a1a471
private theorem box27686_5_gram60_checked : box27686_5_gram60.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram59_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram60_run (by decide +kernel)

private def box27686_5_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram59_right.bind (run row27686Orientation.signs 5 0x987387a1987187a3a341))).map Grid.toRows)
private def box27686_5_gram61_run0 : Option (Grid 12) := box27686_5_gram61_run0Rows.map Grid.ofRows
private theorem box27686_5_gram61_run0_eq : (box27686_5_gram59_right.bind (run row27686Orientation.signs 5 0x987387a1987187a3a341)) = box27686_5_gram61_run0 := by decide +kernel

private theorem box27686_5_gram61_run : box27686_5_gram59_right.bind (run row27686Orientation.signs 5 0x987387a1987187a3a341) = box27686_5_gram61_run0 :=
  box27686_5_gram61_run0_eq

def box27686_5_gram61 : Tree 12 := .close 5 0x987387a1987187a3a341
private theorem box27686_5_gram61_checked : box27686_5_gram61.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram59_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram61_run (by decide +kernel)

def box27686_5_gram59 : Tree 12 := .split 14 0x8493879198319173974040319073437143709740a471547197417031 1 10 (39866347068118) box27686_5_gram60 box27686_5_gram61
private theorem box27686_5_gram59_checked : box27686_5_gram59.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram58_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram59_run box27686_5_gram59_left_eq box27686_5_gram59_right_eq box27686_5_gram60_checked box27686_5_gram61_checked

private def box27686_5_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram58_right.bind (run row27686Orientation.signs 2 0x54717031))).map Grid.toRows)
private def box27686_5_gram62_run0 : Option (Grid 12) := box27686_5_gram62_run0Rows.map Grid.ofRows
private theorem box27686_5_gram62_run0_eq : (box27686_5_gram58_right.bind (run row27686Orientation.signs 2 0x54717031)) = box27686_5_gram62_run0 := by decide +kernel

private theorem box27686_5_gram62_run : box27686_5_gram58_right.bind (run row27686Orientation.signs 2 0x54717031) = box27686_5_gram62_run0 :=
  box27686_5_gram62_run0_eq

private def box27686_5_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram62_run0 0 0 1 10 (39866347068118) false).map Grid.toRows)
private def box27686_5_gram62_left : Option (Grid 12) := box27686_5_gram62_leftRows.map Grid.ofRows
private theorem box27686_5_gram62_left_eq : splitChild? row27686Orientation.signs box27686_5_gram62_run0 0 0 1 10 (39866347068118) false = box27686_5_gram62_left := by decide +kernel

private def box27686_5_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram62_run0 0 0 1 10 (39866347068118) true).map Grid.toRows)
private def box27686_5_gram62_right : Option (Grid 12) := box27686_5_gram62_rightRows.map Grid.ofRows
private theorem box27686_5_gram62_right_eq : splitChild? row27686Orientation.signs box27686_5_gram62_run0 0 0 1 10 (39866347068118) true = box27686_5_gram62_right := by decide +kernel

private def box27686_5_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram62_left.bind (run row27686Orientation.signs 14 0x90839873807387a1974087a39741a34191434371437575a154a1a471))).map Grid.toRows)
private def box27686_5_gram63_run0 : Option (Grid 12) := box27686_5_gram63_run0Rows.map Grid.ofRows
private theorem box27686_5_gram63_run0_eq : (box27686_5_gram62_left.bind (run row27686Orientation.signs 14 0x90839873807387a1974087a39741a34191434371437575a154a1a471)) = box27686_5_gram63_run0 := by decide +kernel

private theorem box27686_5_gram63_run : box27686_5_gram62_left.bind (run row27686Orientation.signs 14 0x90839873807387a1974087a39741a34191434371437575a154a1a471) = box27686_5_gram63_run0 :=
  box27686_5_gram63_run0_eq

def box27686_5_gram63 : Tree 12 := .close 14 0x90839873807387a1974087a39741a34191434371437575a154a1a471
private theorem box27686_5_gram63_checked : box27686_5_gram63.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram62_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram63_run (by decide +kernel)

private def box27686_5_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram62_right.bind (run row27686Orientation.signs 13 0x987387a19871974087a39741a34191434371437575a154a1a471))).map Grid.toRows)
private def box27686_5_gram64_run0 : Option (Grid 12) := box27686_5_gram64_run0Rows.map Grid.ofRows
private theorem box27686_5_gram64_run0_eq : (box27686_5_gram62_right.bind (run row27686Orientation.signs 13 0x987387a19871974087a39741a34191434371437575a154a1a471)) = box27686_5_gram64_run0 := by decide +kernel

private theorem box27686_5_gram64_run : box27686_5_gram62_right.bind (run row27686Orientation.signs 13 0x987387a19871974087a39741a34191434371437575a154a1a471) = box27686_5_gram64_run0 :=
  box27686_5_gram64_run0_eq

def box27686_5_gram64 : Tree 12 := .close 13 0x987387a19871974087a39741a34191434371437575a154a1a471
private theorem box27686_5_gram64_checked : box27686_5_gram64.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram62_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram64_run (by decide +kernel)

def box27686_5_gram62 : Tree 12 := .split 2 0x54717031 1 10 (39866347068118) box27686_5_gram63 box27686_5_gram64
private theorem box27686_5_gram62_checked : box27686_5_gram62.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram58_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram62_run box27686_5_gram62_left_eq box27686_5_gram62_right_eq box27686_5_gram63_checked box27686_5_gram64_checked

def box27686_5_gram58 : Tree 12 := .split 0 0x0 1 7 (-134169114948801) box27686_5_gram59 box27686_5_gram62
private theorem box27686_5_gram58_checked : box27686_5_gram58.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram54_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram58_run box27686_5_gram58_left_eq box27686_5_gram58_right_eq box27686_5_gram59_checked box27686_5_gram62_checked

def box27686_5_gram54 : Tree 12 := .split 0 0x0 3 7 (-12724333488769) box27686_5_gram55 box27686_5_gram58
private theorem box27686_5_gram54_checked : box27686_5_gram54.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram53_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram54_run box27686_5_gram54_left_eq box27686_5_gram54_right_eq box27686_5_gram55_checked box27686_5_gram58_checked

private def box27686_5_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram53_right.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box27686_5_gram65_run0 : Option (Grid 12) := box27686_5_gram65_run0Rows.map Grid.ofRows
private theorem box27686_5_gram65_run0_eq : (box27686_5_gram53_right.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_5_gram65_run0 := by decide +kernel

private theorem box27686_5_gram65_run : box27686_5_gram53_right.bind (run row27686Orientation.signs 1 0x75a1) = box27686_5_gram65_run0 :=
  box27686_5_gram65_run0_eq

private def box27686_5_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram65_run0 0 0 3 7 (-12724333488769) false).map Grid.toRows)
private def box27686_5_gram65_left : Option (Grid 12) := box27686_5_gram65_leftRows.map Grid.ofRows
private theorem box27686_5_gram65_left_eq : splitChild? row27686Orientation.signs box27686_5_gram65_run0 0 0 3 7 (-12724333488769) false = box27686_5_gram65_left := by decide +kernel

private def box27686_5_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram65_run0 0 0 3 7 (-12724333488769) true).map Grid.toRows)
private def box27686_5_gram65_right : Option (Grid 12) := box27686_5_gram65_rightRows.map Grid.ofRows
private theorem box27686_5_gram65_right_eq : splitChild? row27686Orientation.signs box27686_5_gram65_run0 0 0 3 7 (-12724333488769) true = box27686_5_gram65_right := by decide +kernel

private theorem box27686_5_gram66_run : box27686_5_gram65_left.bind (run row27686Orientation.signs 0 0x0) = box27686_5_gram65_left :=
  run_from_zero row27686Orientation.signs 0 box27686_5_gram65_left

private def box27686_5_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram65_left 0 0 1 7 (-134169114948801) false).map Grid.toRows)
private def box27686_5_gram66_left : Option (Grid 12) := box27686_5_gram66_leftRows.map Grid.ofRows
private theorem box27686_5_gram66_left_eq : splitChild? row27686Orientation.signs box27686_5_gram65_left 0 0 1 7 (-134169114948801) false = box27686_5_gram66_left := by decide +kernel

private def box27686_5_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram65_left 0 0 1 7 (-134169114948801) true).map Grid.toRows)
private def box27686_5_gram66_right : Option (Grid 12) := box27686_5_gram66_rightRows.map Grid.ofRows
private theorem box27686_5_gram66_right_eq : splitChild? row27686Orientation.signs box27686_5_gram65_left 0 0 1 7 (-134169114948801) true = box27686_5_gram66_right := by decide +kernel

private def box27686_5_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram66_left.bind (run row27686Orientation.signs 12 0x73a88793a34198319173437143519740a471547197417031))).map Grid.toRows)
private def box27686_5_gram67_run0 : Option (Grid 12) := box27686_5_gram67_run0Rows.map Grid.ofRows
private theorem box27686_5_gram67_run0_eq : (box27686_5_gram66_left.bind (run row27686Orientation.signs 12 0x73a88793a34198319173437143519740a471547197417031)) = box27686_5_gram67_run0 := by decide +kernel

private theorem box27686_5_gram67_run : box27686_5_gram66_left.bind (run row27686Orientation.signs 12 0x73a88793a34198319173437143519740a471547197417031) = box27686_5_gram67_run0 :=
  box27686_5_gram67_run0_eq

def box27686_5_gram67 : Tree 12 := .close 12 0x73a88793a34198319173437143519740a471547197417031
private theorem box27686_5_gram67_checked : box27686_5_gram67.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram66_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram67_run (by decide +kernel)

private def box27686_5_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram66_right.bind (run row27686Orientation.signs 10 0x73a8879373a88793a37198319173974097417031))).map Grid.toRows)
private def box27686_5_gram68_run0 : Option (Grid 12) := box27686_5_gram68_run0Rows.map Grid.ofRows
private theorem box27686_5_gram68_run0_eq : (box27686_5_gram66_right.bind (run row27686Orientation.signs 10 0x73a8879373a88793a37198319173974097417031)) = box27686_5_gram68_run0 := by decide +kernel

private theorem box27686_5_gram68_run : box27686_5_gram66_right.bind (run row27686Orientation.signs 10 0x73a8879373a88793a37198319173974097417031) = box27686_5_gram68_run0 :=
  box27686_5_gram68_run0_eq

def box27686_5_gram68 : Tree 12 := .close 10 0x73a8879373a88793a37198319173974097417031
private theorem box27686_5_gram68_checked : box27686_5_gram68.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram66_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram68_run (by decide +kernel)

def box27686_5_gram66 : Tree 12 := .split 0 0x0 1 7 (-134169114948801) box27686_5_gram67 box27686_5_gram68
private theorem box27686_5_gram66_checked : box27686_5_gram66.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram65_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram66_run box27686_5_gram66_left_eq box27686_5_gram66_right_eq box27686_5_gram67_checked box27686_5_gram68_checked

private theorem box27686_5_gram69_run : box27686_5_gram65_right.bind (run row27686Orientation.signs 0 0x0) = box27686_5_gram65_right :=
  run_from_zero row27686Orientation.signs 0 box27686_5_gram65_right

private def box27686_5_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram65_right 0 0 1 7 (-134169114948801) false).map Grid.toRows)
private def box27686_5_gram69_left : Option (Grid 12) := box27686_5_gram69_leftRows.map Grid.ofRows
private theorem box27686_5_gram69_left_eq : splitChild? row27686Orientation.signs box27686_5_gram65_right 0 0 1 7 (-134169114948801) false = box27686_5_gram69_left := by decide +kernel

private def box27686_5_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram65_right 0 0 1 7 (-134169114948801) true).map Grid.toRows)
private def box27686_5_gram69_right : Option (Grid 12) := box27686_5_gram69_rightRows.map Grid.ofRows
private theorem box27686_5_gram69_right_eq : splitChild? row27686Orientation.signs box27686_5_gram65_right 0 0 1 7 (-134169114948801) true = box27686_5_gram69_right := by decide +kernel

private def box27686_5_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram69_left.bind (run row27686Orientation.signs 12 0x9073504140319740a97454714371437075a1a47197417031))).map Grid.toRows)
private def box27686_5_gram70_run0 : Option (Grid 12) := box27686_5_gram70_run0Rows.map Grid.ofRows
private theorem box27686_5_gram70_run0_eq : (box27686_5_gram69_left.bind (run row27686Orientation.signs 12 0x9073504140319740a97454714371437075a1a47197417031)) = box27686_5_gram70_run0 := by decide +kernel

private theorem box27686_5_gram70_run : box27686_5_gram69_left.bind (run row27686Orientation.signs 12 0x9073504140319740a97454714371437075a1a47197417031) = box27686_5_gram70_run0 :=
  box27686_5_gram70_run0_eq

private def box27686_5_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram70_run0 0 0 1 10 (87017731008459) false).map Grid.toRows)
private def box27686_5_gram70_left : Option (Grid 12) := box27686_5_gram70_leftRows.map Grid.ofRows
private theorem box27686_5_gram70_left_eq : splitChild? row27686Orientation.signs box27686_5_gram70_run0 0 0 1 10 (87017731008459) false = box27686_5_gram70_left := by decide +kernel

private def box27686_5_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram70_run0 0 0 1 10 (87017731008459) true).map Grid.toRows)
private def box27686_5_gram70_right : Option (Grid 12) := box27686_5_gram70_rightRows.map Grid.ofRows
private theorem box27686_5_gram70_right_eq : splitChild? row27686Orientation.signs box27686_5_gram70_run0 0 0 1 10 (87017731008459) true = box27686_5_gram70_right := by decide +kernel

private def box27686_5_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram70_left.bind (run row27686Orientation.signs 5 0x987387a1987087a3a341))).map Grid.toRows)
private def box27686_5_gram71_run0 : Option (Grid 12) := box27686_5_gram71_run0Rows.map Grid.ofRows
private theorem box27686_5_gram71_run0_eq : (box27686_5_gram70_left.bind (run row27686Orientation.signs 5 0x987387a1987087a3a341)) = box27686_5_gram71_run0 := by decide +kernel

private theorem box27686_5_gram71_run : box27686_5_gram70_left.bind (run row27686Orientation.signs 5 0x987387a1987087a3a341) = box27686_5_gram71_run0 :=
  box27686_5_gram71_run0_eq

def box27686_5_gram71 : Tree 12 := .close 5 0x987387a1987087a3a341
private theorem box27686_5_gram71_checked : box27686_5_gram71.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram70_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram71_run (by decide +kernel)

private def box27686_5_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram70_right.bind (run row27686Orientation.signs 14 0xa09790a4a094a983a341a0419870a94087a380a3a471a051a341a041))).map Grid.toRows)
private def box27686_5_gram72_run0 : Option (Grid 12) := box27686_5_gram72_run0Rows.map Grid.ofRows
private theorem box27686_5_gram72_run0_eq : (box27686_5_gram70_right.bind (run row27686Orientation.signs 14 0xa09790a4a094a983a341a0419870a94087a380a3a471a051a341a041)) = box27686_5_gram72_run0 := by decide +kernel

private theorem box27686_5_gram72_run : box27686_5_gram70_right.bind (run row27686Orientation.signs 14 0xa09790a4a094a983a341a0419870a94087a380a3a471a051a341a041) = box27686_5_gram72_run0 :=
  box27686_5_gram72_run0_eq

def box27686_5_gram72 : Tree 12 := .close 14 0xa09790a4a094a983a341a0419870a94087a380a3a471a051a341a041
private theorem box27686_5_gram72_checked : box27686_5_gram72.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram70_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram72_run (by decide +kernel)

def box27686_5_gram70 : Tree 12 := .split 12 0x9073504140319740a97454714371437075a1a47197417031 1 10 (87017731008459) box27686_5_gram71 box27686_5_gram72
private theorem box27686_5_gram70_checked : box27686_5_gram70.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram69_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram70_run box27686_5_gram70_left_eq box27686_5_gram70_right_eq box27686_5_gram71_checked box27686_5_gram72_checked

private def box27686_5_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram69_right.bind (run row27686Orientation.signs 9 0x9173974040314371435154a1a47197417031))).map Grid.toRows)
private def box27686_5_gram73_run0 : Option (Grid 12) := box27686_5_gram73_run0Rows.map Grid.ofRows
private theorem box27686_5_gram73_run0_eq : (box27686_5_gram69_right.bind (run row27686Orientation.signs 9 0x9173974040314371435154a1a47197417031)) = box27686_5_gram73_run0 := by decide +kernel

private theorem box27686_5_gram73_run : box27686_5_gram69_right.bind (run row27686Orientation.signs 9 0x9173974040314371435154a1a47197417031) = box27686_5_gram73_run0 :=
  box27686_5_gram73_run0_eq

private def box27686_5_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram73_run0 0 0 1 10 (87017731008459) false).map Grid.toRows)
private def box27686_5_gram73_left : Option (Grid 12) := box27686_5_gram73_leftRows.map Grid.ofRows
private theorem box27686_5_gram73_left_eq : splitChild? row27686Orientation.signs box27686_5_gram73_run0 0 0 1 10 (87017731008459) false = box27686_5_gram73_left := by decide +kernel

private def box27686_5_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram73_run0 0 0 1 10 (87017731008459) true).map Grid.toRows)
private def box27686_5_gram73_right : Option (Grid 12) := box27686_5_gram73_rightRows.map Grid.ofRows
private theorem box27686_5_gram73_right_eq : splitChild? row27686Orientation.signs box27686_5_gram73_run0 0 0 1 10 (87017731008459) true = box27686_5_gram73_right := by decide +kernel

private def box27686_5_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram73_left.bind (run row27686Orientation.signs 5 0x987387a1987187a3a341))).map Grid.toRows)
private def box27686_5_gram74_run0 : Option (Grid 12) := box27686_5_gram74_run0Rows.map Grid.ofRows
private theorem box27686_5_gram74_run0_eq : (box27686_5_gram73_left.bind (run row27686Orientation.signs 5 0x987387a1987187a3a341)) = box27686_5_gram74_run0 := by decide +kernel

private theorem box27686_5_gram74_run : box27686_5_gram73_left.bind (run row27686Orientation.signs 5 0x987387a1987187a3a341) = box27686_5_gram74_run0 :=
  box27686_5_gram74_run0_eq

def box27686_5_gram74 : Tree 12 := .close 5 0x987387a1987187a3a341
private theorem box27686_5_gram74_checked : box27686_5_gram74.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram73_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram74_run (by decide +kernel)

private def box27686_5_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram73_right.bind (run row27686Orientation.signs 8 0x90749783987387a1987187a3a341a471))).map Grid.toRows)
private def box27686_5_gram75_run0 : Option (Grid 12) := box27686_5_gram75_run0Rows.map Grid.ofRows
private theorem box27686_5_gram75_run0_eq : (box27686_5_gram73_right.bind (run row27686Orientation.signs 8 0x90749783987387a1987187a3a341a471)) = box27686_5_gram75_run0 := by decide +kernel

private theorem box27686_5_gram75_run : box27686_5_gram73_right.bind (run row27686Orientation.signs 8 0x90749783987387a1987187a3a341a471) = box27686_5_gram75_run0 :=
  box27686_5_gram75_run0_eq

def box27686_5_gram75 : Tree 12 := .close 8 0x90749783987387a1987187a3a341a471
private theorem box27686_5_gram75_checked : box27686_5_gram75.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram73_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram75_run (by decide +kernel)

def box27686_5_gram73 : Tree 12 := .split 9 0x9173974040314371435154a1a47197417031 1 10 (87017731008459) box27686_5_gram74 box27686_5_gram75
private theorem box27686_5_gram73_checked : box27686_5_gram73.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram69_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram73_run box27686_5_gram73_left_eq box27686_5_gram73_right_eq box27686_5_gram74_checked box27686_5_gram75_checked

def box27686_5_gram69 : Tree 12 := .split 0 0x0 1 7 (-134169114948801) box27686_5_gram70 box27686_5_gram73
private theorem box27686_5_gram69_checked : box27686_5_gram69.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram65_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram69_run box27686_5_gram69_left_eq box27686_5_gram69_right_eq box27686_5_gram70_checked box27686_5_gram73_checked

def box27686_5_gram65 : Tree 12 := .split 1 0x75a1 3 7 (-12724333488769) box27686_5_gram66 box27686_5_gram69
private theorem box27686_5_gram65_checked : box27686_5_gram65.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram53_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram65_run box27686_5_gram65_left_eq box27686_5_gram65_right_eq box27686_5_gram66_checked box27686_5_gram69_checked

def box27686_5_gram53 : Tree 12 := .split 0 0x0 1 10 (63442039038289) box27686_5_gram54 box27686_5_gram65
private theorem box27686_5_gram53_checked : box27686_5_gram53.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram37_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram53_run box27686_5_gram53_left_eq box27686_5_gram53_right_eq box27686_5_gram54_checked box27686_5_gram65_checked

def box27686_5_gram37 : Tree 12 := .split 0 0x0 1 7 (-157744806918971) box27686_5_gram38 box27686_5_gram53
private theorem box27686_5_gram37_checked : box27686_5_gram37.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram21_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram37_run box27686_5_gram37_left_eq box27686_5_gram37_right_eq box27686_5_gram38_checked box27686_5_gram53_checked

def box27686_5_gram21 : Tree 12 := .split 0 0x0 3 7 (-36904391749667) box27686_5_gram22 box27686_5_gram37
theorem box27686_5_gram21_checked : box27686_5_gram21.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram20_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram21_run box27686_5_gram21_left_eq box27686_5_gram21_right_eq box27686_5_gram22_checked box27686_5_gram37_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
