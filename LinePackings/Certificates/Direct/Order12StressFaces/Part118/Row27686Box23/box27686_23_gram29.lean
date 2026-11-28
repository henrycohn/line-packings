module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box23.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box23.Bounds

/-! # Gram checks for row 27686 on coherence interval 23

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_23_gram29_run : box27686_23_gram28_left.bind (run row27686Orientation.signs 0 0x0) = box27686_23_gram28_left :=
  run_from_zero row27686Orientation.signs 0 box27686_23_gram28_left

private def box27686_23_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram28_left 0 0 3 7 (-28502412816191) false).map Grid.toRows)
private def box27686_23_gram29_left : Option (Grid 12) := box27686_23_gram29_leftRows.map Grid.ofRows
private theorem box27686_23_gram29_left_eq : splitChild? row27686Orientation.signs box27686_23_gram28_left 0 0 3 7 (-28502412816191) false = box27686_23_gram29_left := by decide +kernel

private def box27686_23_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram28_left 0 0 3 7 (-28502412816191) true).map Grid.toRows)
private def box27686_23_gram29_right : Option (Grid 12) := box27686_23_gram29_rightRows.map Grid.ofRows
private theorem box27686_23_gram29_right_eq : splitChild? row27686Orientation.signs box27686_23_gram28_left 0 0 3 7 (-28502412816191) true = box27686_23_gram29_right := by decide +kernel

private theorem box27686_23_gram30_run : box27686_23_gram29_left.bind (run row27686Orientation.signs 0 0x0) = box27686_23_gram29_left :=
  run_from_zero row27686Orientation.signs 0 box27686_23_gram29_left

private def box27686_23_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram29_left 0 0 1 7 (-162676291391896) false).map Grid.toRows)
private def box27686_23_gram30_left : Option (Grid 12) := box27686_23_gram30_leftRows.map Grid.ofRows
private theorem box27686_23_gram30_left_eq : splitChild? row27686Orientation.signs box27686_23_gram29_left 0 0 1 7 (-162676291391896) false = box27686_23_gram30_left := by decide +kernel

private def box27686_23_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram29_left 0 0 1 7 (-162676291391896) true).map Grid.toRows)
private def box27686_23_gram30_right : Option (Grid 12) := box27686_23_gram30_rightRows.map Grid.ofRows
private theorem box27686_23_gram30_right_eq : splitChild? row27686Orientation.signs box27686_23_gram29_left 0 0 1 7 (-162676291391896) true = box27686_23_gram30_right := by decide +kernel

private def box27686_23_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram30_left.bind (run row27686Orientation.signs 7 0x4391217091747031974071307031))).map Grid.toRows)
private def box27686_23_gram31_run0 : Option (Grid 12) := box27686_23_gram31_run0Rows.map Grid.ofRows
private theorem box27686_23_gram31_run0_eq : (box27686_23_gram30_left.bind (run row27686Orientation.signs 7 0x4391217091747031974071307031)) = box27686_23_gram31_run0 := by decide +kernel

private theorem box27686_23_gram31_run : box27686_23_gram30_left.bind (run row27686Orientation.signs 7 0x4391217091747031974071307031) = box27686_23_gram31_run0 :=
  box27686_23_gram31_run0_eq

private def box27686_23_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram31_run0 0 0 1 10 (71586646132273) false).map Grid.toRows)
private def box27686_23_gram31_left : Option (Grid 12) := box27686_23_gram31_leftRows.map Grid.ofRows
private theorem box27686_23_gram31_left_eq : splitChild? row27686Orientation.signs box27686_23_gram31_run0 0 0 1 10 (71586646132273) false = box27686_23_gram31_left := by decide +kernel

private def box27686_23_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram31_run0 0 0 1 10 (71586646132273) true).map Grid.toRows)
private def box27686_23_gram31_right : Option (Grid 12) := box27686_23_gram31_rightRows.map Grid.ofRows
private theorem box27686_23_gram31_right_eq : splitChild? row27686Orientation.signs box27686_23_gram31_run0 0 0 1 10 (71586646132273) true = box27686_23_gram31_right := by decide +kernel

private def box27686_23_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram31_left.bind (run row27686Orientation.signs 4 0x517275a121a5a271))).map Grid.toRows)
private def box27686_23_gram32_run0 : Option (Grid 12) := box27686_23_gram32_run0Rows.map Grid.ofRows
private theorem box27686_23_gram32_run0_eq : (box27686_23_gram31_left.bind (run row27686Orientation.signs 4 0x517275a121a5a271)) = box27686_23_gram32_run0 := by decide +kernel

private theorem box27686_23_gram32_run : box27686_23_gram31_left.bind (run row27686Orientation.signs 4 0x517275a121a5a271) = box27686_23_gram32_run0 :=
  box27686_23_gram32_run0_eq

def box27686_23_gram32 : Tree 12 := .close 4 0x517275a121a5a271
private theorem box27686_23_gram32_checked : box27686_23_gram32.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram31_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram32_run (by decide +kernel)

private def box27686_23_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram31_right.bind (run row27686Orientation.signs 1 0xa974))).map Grid.toRows)
private def box27686_23_gram33_run0 : Option (Grid 12) := box27686_23_gram33_run0Rows.map Grid.ofRows
private theorem box27686_23_gram33_run0_eq : (box27686_23_gram31_right.bind (run row27686Orientation.signs 1 0xa974)) = box27686_23_gram33_run0 := by decide +kernel

private theorem box27686_23_gram33_run : box27686_23_gram31_right.bind (run row27686Orientation.signs 1 0xa974) = box27686_23_gram33_run0 :=
  box27686_23_gram33_run0_eq

private def box27686_23_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram33_run0 0 0 3 7 (-52174765499981) false).map Grid.toRows)
private def box27686_23_gram33_left : Option (Grid 12) := box27686_23_gram33_leftRows.map Grid.ofRows
private theorem box27686_23_gram33_left_eq : splitChild? row27686Orientation.signs box27686_23_gram33_run0 0 0 3 7 (-52174765499981) false = box27686_23_gram33_left := by decide +kernel

private def box27686_23_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram33_run0 0 0 3 7 (-52174765499981) true).map Grid.toRows)
private def box27686_23_gram33_right : Option (Grid 12) := box27686_23_gram33_rightRows.map Grid.ofRows
private theorem box27686_23_gram33_right_eq : splitChild? row27686Orientation.signs box27686_23_gram33_run0 0 0 3 7 (-52174765499981) true = box27686_23_gram33_right := by decide +kernel

private def box27686_23_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram33_left.bind (run row27686Orientation.signs 11 0x73a88793a341734198319173a4714371974071307031))).map Grid.toRows)
private def box27686_23_gram34_run0 : Option (Grid 12) := box27686_23_gram34_run0Rows.map Grid.ofRows
private theorem box27686_23_gram34_run0_eq : (box27686_23_gram33_left.bind (run row27686Orientation.signs 11 0x73a88793a341734198319173a4714371974071307031)) = box27686_23_gram34_run0 := by decide +kernel

private theorem box27686_23_gram34_run : box27686_23_gram33_left.bind (run row27686Orientation.signs 11 0x73a88793a341734198319173a4714371974071307031) = box27686_23_gram34_run0 :=
  box27686_23_gram34_run0_eq

def box27686_23_gram34 : Tree 12 := .close 11 0x73a88793a341734198319173a4714371974071307031
private theorem box27686_23_gram34_checked : box27686_23_gram34.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram33_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram34_run (by decide +kernel)

private def box27686_23_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram33_right.bind (run row27686Orientation.signs 21 0xa9708091a04198314031914091739073a47143719740713090737031403171304371a071703171307031))).map Grid.toRows)
private def box27686_23_gram35_run0 : Option (Grid 12) := box27686_23_gram35_run0Rows.map Grid.ofRows
private theorem box27686_23_gram35_run0_eq : (box27686_23_gram33_right.bind (run row27686Orientation.signs 21 0xa9708091a04198314031914091739073a47143719740713090737031403171304371a071703171307031)) = box27686_23_gram35_run0 := by decide +kernel

private theorem box27686_23_gram35_run : box27686_23_gram33_right.bind (run row27686Orientation.signs 21 0xa9708091a04198314031914091739073a47143719740713090737031403171304371a071703171307031) = box27686_23_gram35_run0 :=
  box27686_23_gram35_run0_eq

private def box27686_23_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram35_run0 0 0 1 10 (94359057447178) false).map Grid.toRows)
private def box27686_23_gram35_left : Option (Grid 12) := box27686_23_gram35_leftRows.map Grid.ofRows
private theorem box27686_23_gram35_left_eq : splitChild? row27686Orientation.signs box27686_23_gram35_run0 0 0 1 10 (94359057447178) false = box27686_23_gram35_left := by decide +kernel

private def box27686_23_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram35_run0 0 0 1 10 (94359057447178) true).map Grid.toRows)
private def box27686_23_gram35_right : Option (Grid 12) := box27686_23_gram35_rightRows.map Grid.ofRows
private theorem box27686_23_gram35_right_eq : splitChild? row27686Orientation.signs box27686_23_gram35_run0 0 0 1 10 (94359057447178) true = box27686_23_gram35_right := by decide +kernel

private def box27686_23_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram35_left.bind (run row27686Orientation.signs 12 0xa983a341a970987080a9a09487a380a3a983a471a071a341))).map Grid.toRows)
private def box27686_23_gram36_run0 : Option (Grid 12) := box27686_23_gram36_run0Rows.map Grid.ofRows
private theorem box27686_23_gram36_run0_eq : (box27686_23_gram35_left.bind (run row27686Orientation.signs 12 0xa983a341a970987080a9a09487a380a3a983a471a071a341)) = box27686_23_gram36_run0 := by decide +kernel

private theorem box27686_23_gram36_run : box27686_23_gram35_left.bind (run row27686Orientation.signs 12 0xa983a341a970987080a9a09487a380a3a983a471a071a341) = box27686_23_gram36_run0 :=
  box27686_23_gram36_run0_eq

def box27686_23_gram36 : Tree 12 := .close 12 0xa983a341a970987080a9a09487a380a3a983a471a071a341
private theorem box27686_23_gram36_checked : box27686_23_gram36.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram35_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram36_run (by decide +kernel)

private def box27686_23_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram35_right.bind (run row27686Orientation.signs 9 0xa097a094a983987087a380a3a471a341a041))).map Grid.toRows)
private def box27686_23_gram37_run0 : Option (Grid 12) := box27686_23_gram37_run0Rows.map Grid.ofRows
private theorem box27686_23_gram37_run0_eq : (box27686_23_gram35_right.bind (run row27686Orientation.signs 9 0xa097a094a983987087a380a3a471a341a041)) = box27686_23_gram37_run0 := by decide +kernel

private theorem box27686_23_gram37_run : box27686_23_gram35_right.bind (run row27686Orientation.signs 9 0xa097a094a983987087a380a3a471a341a041) = box27686_23_gram37_run0 :=
  box27686_23_gram37_run0_eq

def box27686_23_gram37 : Tree 12 := .close 9 0xa097a094a983987087a380a3a471a341a041
private theorem box27686_23_gram37_checked : box27686_23_gram37.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram35_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram37_run (by decide +kernel)

def box27686_23_gram35 : Tree 12 := .split 21 0xa9708091a04198314031914091739073a47143719740713090737031403171304371a071703171307031 1 10 (94359057447178) box27686_23_gram36 box27686_23_gram37
private theorem box27686_23_gram35_checked : box27686_23_gram35.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram33_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram35_run box27686_23_gram35_left_eq box27686_23_gram35_right_eq box27686_23_gram36_checked box27686_23_gram37_checked

def box27686_23_gram33 : Tree 12 := .split 1 0xa974 3 7 (-52174765499981) box27686_23_gram34 box27686_23_gram35
private theorem box27686_23_gram33_checked : box27686_23_gram33.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram31_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram33_run box27686_23_gram33_left_eq box27686_23_gram33_right_eq box27686_23_gram34_checked box27686_23_gram35_checked

def box27686_23_gram31 : Tree 12 := .split 7 0x4391217091747031974071307031 1 10 (71586646132273) box27686_23_gram32 box27686_23_gram33
private theorem box27686_23_gram31_checked : box27686_23_gram31.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram30_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram31_run box27686_23_gram31_left_eq box27686_23_gram31_right_eq box27686_23_gram32_checked box27686_23_gram33_checked

private theorem box27686_23_gram38_run : box27686_23_gram30_right.bind (run row27686Orientation.signs 0 0x0) = box27686_23_gram30_right :=
  run_from_zero row27686Orientation.signs 0 box27686_23_gram30_right

private def box27686_23_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram30_right 0 0 1 10 (71586646132273) false).map Grid.toRows)
private def box27686_23_gram38_left : Option (Grid 12) := box27686_23_gram38_leftRows.map Grid.ofRows
private theorem box27686_23_gram38_left_eq : splitChild? row27686Orientation.signs box27686_23_gram30_right 0 0 1 10 (71586646132273) false = box27686_23_gram38_left := by decide +kernel

private def box27686_23_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram30_right 0 0 1 10 (71586646132273) true).map Grid.toRows)
private def box27686_23_gram38_right : Option (Grid 12) := box27686_23_gram38_rightRows.map Grid.ofRows
private theorem box27686_23_gram38_right_eq : splitChild? row27686Orientation.signs box27686_23_gram30_right 0 0 1 10 (71586646132273) true = box27686_23_gram38_right := by decide +kernel

private theorem box27686_23_gram39_run : box27686_23_gram38_left.bind (run row27686Orientation.signs 0 0x0) = box27686_23_gram38_left :=
  run_from_zero row27686Orientation.signs 0 box27686_23_gram38_left

private def box27686_23_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram38_left 0 0 3 7 (-52174765499981) false).map Grid.toRows)
private def box27686_23_gram39_left : Option (Grid 12) := box27686_23_gram39_leftRows.map Grid.ofRows
private theorem box27686_23_gram39_left_eq : splitChild? row27686Orientation.signs box27686_23_gram38_left 0 0 3 7 (-52174765499981) false = box27686_23_gram39_left := by decide +kernel

private def box27686_23_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram38_left 0 0 3 7 (-52174765499981) true).map Grid.toRows)
private def box27686_23_gram39_right : Option (Grid 12) := box27686_23_gram39_rightRows.map Grid.ofRows
private theorem box27686_23_gram39_right_eq : splitChild? row27686Orientation.signs box27686_23_gram38_left 0 0 3 7 (-52174765499981) true = box27686_23_gram39_right := by decide +kernel

private theorem box27686_23_gram40_run : box27686_23_gram39_left.bind (run row27686Orientation.signs 0 0x0) = box27686_23_gram39_left :=
  run_from_zero row27686Orientation.signs 0 box27686_23_gram39_left

private def box27686_23_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram39_left 0 0 1 7 (-139903880076991) false).map Grid.toRows)
private def box27686_23_gram40_left : Option (Grid 12) := box27686_23_gram40_leftRows.map Grid.ofRows
private theorem box27686_23_gram40_left_eq : splitChild? row27686Orientation.signs box27686_23_gram39_left 0 0 1 7 (-139903880076991) false = box27686_23_gram40_left := by decide +kernel

private def box27686_23_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram39_left 0 0 1 7 (-139903880076991) true).map Grid.toRows)
private def box27686_23_gram40_right : Option (Grid 12) := box27686_23_gram40_rightRows.map Grid.ofRows
private theorem box27686_23_gram40_right_eq : splitChild? row27686Orientation.signs box27686_23_gram39_left 0 0 1 7 (-139903880076991) true = box27686_23_gram40_right := by decide +kernel

private def box27686_23_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram40_left.bind (run row27686Orientation.signs 4 0x4173437143a7a471))).map Grid.toRows)
private def box27686_23_gram41_run0 : Option (Grid 12) := box27686_23_gram41_run0Rows.map Grid.ofRows
private theorem box27686_23_gram41_run0_eq : (box27686_23_gram40_left.bind (run row27686Orientation.signs 4 0x4173437143a7a471)) = box27686_23_gram41_run0 := by decide +kernel

private theorem box27686_23_gram41_run : box27686_23_gram40_left.bind (run row27686Orientation.signs 4 0x4173437143a7a471) = box27686_23_gram41_run0 :=
  box27686_23_gram41_run0_eq

def box27686_23_gram41 : Tree 12 := .close 4 0x4173437143a7a471
private theorem box27686_23_gram41_checked : box27686_23_gram41.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram40_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram41_run (by decide +kernel)

private def box27686_23_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram40_right.bind (run row27686Orientation.signs 5 0x71434371734143a7a471))).map Grid.toRows)
private def box27686_23_gram42_run0 : Option (Grid 12) := box27686_23_gram42_run0Rows.map Grid.ofRows
private theorem box27686_23_gram42_run0_eq : (box27686_23_gram40_right.bind (run row27686Orientation.signs 5 0x71434371734143a7a471)) = box27686_23_gram42_run0 := by decide +kernel

private theorem box27686_23_gram42_run : box27686_23_gram40_right.bind (run row27686Orientation.signs 5 0x71434371734143a7a471) = box27686_23_gram42_run0 :=
  box27686_23_gram42_run0_eq

def box27686_23_gram42 : Tree 12 := .close 5 0x71434371734143a7a471
private theorem box27686_23_gram42_checked : box27686_23_gram42.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram40_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram42_run (by decide +kernel)

def box27686_23_gram40 : Tree 12 := .split 0 0x0 1 7 (-139903880076991) box27686_23_gram41 box27686_23_gram42
private theorem box27686_23_gram40_checked : box27686_23_gram40.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram39_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram40_run box27686_23_gram40_left_eq box27686_23_gram40_right_eq box27686_23_gram41_checked box27686_23_gram42_checked

private theorem box27686_23_gram43_run : box27686_23_gram39_right.bind (run row27686Orientation.signs 0 0x0) = box27686_23_gram39_right :=
  run_from_zero row27686Orientation.signs 0 box27686_23_gram39_right

private def box27686_23_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram39_right 0 0 1 7 (-139903880076991) false).map Grid.toRows)
private def box27686_23_gram43_left : Option (Grid 12) := box27686_23_gram43_leftRows.map Grid.ofRows
private theorem box27686_23_gram43_left_eq : splitChild? row27686Orientation.signs box27686_23_gram39_right 0 0 1 7 (-139903880076991) false = box27686_23_gram43_left := by decide +kernel

private def box27686_23_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram39_right 0 0 1 7 (-139903880076991) true).map Grid.toRows)
private def box27686_23_gram43_right : Option (Grid 12) := box27686_23_gram43_rightRows.map Grid.ofRows
private theorem box27686_23_gram43_right_eq : splitChild? row27686Orientation.signs box27686_23_gram39_right 0 0 1 7 (-139903880076991) true = box27686_23_gram43_right := by decide +kernel

private def box27686_23_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram43_left.bind (run row27686Orientation.signs 10 0x73a88793a3419831439191739740a47197417031))).map Grid.toRows)
private def box27686_23_gram44_run0 : Option (Grid 12) := box27686_23_gram44_run0Rows.map Grid.ofRows
private theorem box27686_23_gram44_run0_eq : (box27686_23_gram43_left.bind (run row27686Orientation.signs 10 0x73a88793a3419831439191739740a47197417031)) = box27686_23_gram44_run0 := by decide +kernel

private theorem box27686_23_gram44_run : box27686_23_gram43_left.bind (run row27686Orientation.signs 10 0x73a88793a3419831439191739740a47197417031) = box27686_23_gram44_run0 :=
  box27686_23_gram44_run0_eq

def box27686_23_gram44 : Tree 12 := .close 10 0x73a88793a3419831439191739740a47197417031
private theorem box27686_23_gram44_checked : box27686_23_gram44.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram43_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram44_run (by decide +kernel)

private def box27686_23_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram43_right.bind (run row27686Orientation.signs 15 0x73a88793a341734143919831917397409741917397419173a47197417031))).map Grid.toRows)
private def box27686_23_gram45_run0 : Option (Grid 12) := box27686_23_gram45_run0Rows.map Grid.ofRows
private theorem box27686_23_gram45_run0_eq : (box27686_23_gram43_right.bind (run row27686Orientation.signs 15 0x73a88793a341734143919831917397409741917397419173a47197417031)) = box27686_23_gram45_run0 := by decide +kernel

private theorem box27686_23_gram45_run : box27686_23_gram43_right.bind (run row27686Orientation.signs 15 0x73a88793a341734143919831917397409741917397419173a47197417031) = box27686_23_gram45_run0 :=
  box27686_23_gram45_run0_eq

def box27686_23_gram45 : Tree 12 := .close 15 0x73a88793a341734143919831917397409741917397419173a47197417031
private theorem box27686_23_gram45_checked : box27686_23_gram45.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram43_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram45_run (by decide +kernel)

def box27686_23_gram43 : Tree 12 := .split 0 0x0 1 7 (-139903880076991) box27686_23_gram44 box27686_23_gram45
private theorem box27686_23_gram43_checked : box27686_23_gram43.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram39_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram43_run box27686_23_gram43_left_eq box27686_23_gram43_right_eq box27686_23_gram44_checked box27686_23_gram45_checked

def box27686_23_gram39 : Tree 12 := .split 0 0x0 3 7 (-52174765499981) box27686_23_gram40 box27686_23_gram43
private theorem box27686_23_gram39_checked : box27686_23_gram39.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram38_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram39_run box27686_23_gram39_left_eq box27686_23_gram39_right_eq box27686_23_gram40_checked box27686_23_gram43_checked

private theorem box27686_23_gram46_run : box27686_23_gram38_right.bind (run row27686Orientation.signs 0 0x0) = box27686_23_gram38_right :=
  run_from_zero row27686Orientation.signs 0 box27686_23_gram38_right

private def box27686_23_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram38_right 0 0 3 7 (-52174765499981) false).map Grid.toRows)
private def box27686_23_gram46_left : Option (Grid 12) := box27686_23_gram46_leftRows.map Grid.ofRows
private theorem box27686_23_gram46_left_eq : splitChild? row27686Orientation.signs box27686_23_gram38_right 0 0 3 7 (-52174765499981) false = box27686_23_gram46_left := by decide +kernel

private def box27686_23_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram38_right 0 0 3 7 (-52174765499981) true).map Grid.toRows)
private def box27686_23_gram46_right : Option (Grid 12) := box27686_23_gram46_rightRows.map Grid.ofRows
private theorem box27686_23_gram46_right_eq : splitChild? row27686Orientation.signs box27686_23_gram38_right 0 0 3 7 (-52174765499981) true = box27686_23_gram46_right := by decide +kernel

private theorem box27686_23_gram47_run : box27686_23_gram46_left.bind (run row27686Orientation.signs 0 0x0) = box27686_23_gram46_left :=
  run_from_zero row27686Orientation.signs 0 box27686_23_gram46_left

private def box27686_23_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram46_left 0 0 1 7 (-139903880076991) false).map Grid.toRows)
private def box27686_23_gram47_left : Option (Grid 12) := box27686_23_gram47_leftRows.map Grid.ofRows
private theorem box27686_23_gram47_left_eq : splitChild? row27686Orientation.signs box27686_23_gram46_left 0 0 1 7 (-139903880076991) false = box27686_23_gram47_left := by decide +kernel

private def box27686_23_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram46_left 0 0 1 7 (-139903880076991) true).map Grid.toRows)
private def box27686_23_gram47_right : Option (Grid 12) := box27686_23_gram47_rightRows.map Grid.ofRows
private theorem box27686_23_gram47_right_eq : splitChild? row27686Orientation.signs box27686_23_gram46_left 0 0 1 7 (-139903880076991) true = box27686_23_gram47_right := by decide +kernel

private def box27686_23_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram47_left.bind (run row27686Orientation.signs 4 0x4173437143a7a471))).map Grid.toRows)
private def box27686_23_gram48_run0 : Option (Grid 12) := box27686_23_gram48_run0Rows.map Grid.ofRows
private theorem box27686_23_gram48_run0_eq : (box27686_23_gram47_left.bind (run row27686Orientation.signs 4 0x4173437143a7a471)) = box27686_23_gram48_run0 := by decide +kernel

private theorem box27686_23_gram48_run : box27686_23_gram47_left.bind (run row27686Orientation.signs 4 0x4173437143a7a471) = box27686_23_gram48_run0 :=
  box27686_23_gram48_run0_eq

def box27686_23_gram48 : Tree 12 := .close 4 0x4173437143a7a471
private theorem box27686_23_gram48_checked : box27686_23_gram48.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram47_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram48_run (by decide +kernel)

private def box27686_23_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram47_right.bind (run row27686Orientation.signs 5 0x7341437575a154a1a471))).map Grid.toRows)
private def box27686_23_gram49_run0 : Option (Grid 12) := box27686_23_gram49_run0Rows.map Grid.ofRows
private theorem box27686_23_gram49_run0_eq : (box27686_23_gram47_right.bind (run row27686Orientation.signs 5 0x7341437575a154a1a471)) = box27686_23_gram49_run0 := by decide +kernel

private theorem box27686_23_gram49_run : box27686_23_gram47_right.bind (run row27686Orientation.signs 5 0x7341437575a154a1a471) = box27686_23_gram49_run0 :=
  box27686_23_gram49_run0_eq

def box27686_23_gram49 : Tree 12 := .close 5 0x7341437575a154a1a471
private theorem box27686_23_gram49_checked : box27686_23_gram49.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram47_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram49_run (by decide +kernel)

def box27686_23_gram47 : Tree 12 := .split 0 0x0 1 7 (-139903880076991) box27686_23_gram48 box27686_23_gram49
private theorem box27686_23_gram47_checked : box27686_23_gram47.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram46_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram47_run box27686_23_gram47_left_eq box27686_23_gram47_right_eq box27686_23_gram48_checked box27686_23_gram49_checked

private theorem box27686_23_gram50_run : box27686_23_gram46_right.bind (run row27686Orientation.signs 0 0x0) = box27686_23_gram46_right :=
  run_from_zero row27686Orientation.signs 0 box27686_23_gram46_right

private def box27686_23_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram46_right 0 0 1 7 (-139903880076991) false).map Grid.toRows)
private def box27686_23_gram50_left : Option (Grid 12) := box27686_23_gram50_leftRows.map Grid.ofRows
private theorem box27686_23_gram50_left_eq : splitChild? row27686Orientation.signs box27686_23_gram46_right 0 0 1 7 (-139903880076991) false = box27686_23_gram50_left := by decide +kernel

private def box27686_23_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram46_right 0 0 1 7 (-139903880076991) true).map Grid.toRows)
private def box27686_23_gram50_right : Option (Grid 12) := box27686_23_gram50_rightRows.map Grid.ofRows
private theorem box27686_23_gram50_right_eq : splitChild? row27686Orientation.signs box27686_23_gram46_right 0 0 1 7 (-139903880076991) true = box27686_23_gram50_right := by decide +kernel

private def box27686_23_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram50_left.bind (run row27686Orientation.signs 20 0x879380919831974091409173907370319740907373414031974043714351a94154a1a47197417031))).map Grid.toRows)
private def box27686_23_gram51_run0 : Option (Grid 12) := box27686_23_gram51_run0Rows.map Grid.ofRows
private theorem box27686_23_gram51_run0_eq : (box27686_23_gram50_left.bind (run row27686Orientation.signs 20 0x879380919831974091409173907370319740907373414031974043714351a94154a1a47197417031)) = box27686_23_gram51_run0 := by decide +kernel

private theorem box27686_23_gram51_run : box27686_23_gram50_left.bind (run row27686Orientation.signs 20 0x879380919831974091409173907370319740907373414031974043714351a94154a1a47197417031) = box27686_23_gram51_run0 :=
  box27686_23_gram51_run0_eq

private def box27686_23_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram51_run0 0 0 1 10 (94359057447178) false).map Grid.toRows)
private def box27686_23_gram51_left : Option (Grid 12) := box27686_23_gram51_leftRows.map Grid.ofRows
private theorem box27686_23_gram51_left_eq : splitChild? row27686Orientation.signs box27686_23_gram51_run0 0 0 1 10 (94359057447178) false = box27686_23_gram51_left := by decide +kernel

private def box27686_23_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram51_run0 0 0 1 10 (94359057447178) true).map Grid.toRows)
private def box27686_23_gram51_right : Option (Grid 12) := box27686_23_gram51_rightRows.map Grid.ofRows
private theorem box27686_23_gram51_right_eq : splitChild? row27686Orientation.signs box27686_23_gram51_run0 0 0 1 10 (94359057447178) true = box27686_23_gram51_right := by decide +kernel

private def box27686_23_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram51_left.bind (run row27686Orientation.signs 2 0x73a8a341))).map Grid.toRows)
private def box27686_23_gram52_run0 : Option (Grid 12) := box27686_23_gram52_run0Rows.map Grid.ofRows
private theorem box27686_23_gram52_run0_eq : (box27686_23_gram51_left.bind (run row27686Orientation.signs 2 0x73a8a341)) = box27686_23_gram52_run0 := by decide +kernel

private theorem box27686_23_gram52_run : box27686_23_gram51_left.bind (run row27686Orientation.signs 2 0x73a8a341) = box27686_23_gram52_run0 :=
  box27686_23_gram52_run0_eq

def box27686_23_gram52 : Tree 12 := .close 2 0x73a8a341
private theorem box27686_23_gram52_checked : box27686_23_gram52.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram51_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram52_run (by decide +kernel)

private def box27686_23_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram51_right.bind (run row27686Orientation.signs 32 0xa08780a470a4a09487a380a387938493a983a08390738091a3417031a4909870a940974073a884a7a09487a380a38793a98391739073a341a0417031a490a94073a8a983a083a471a341a041))).map Grid.toRows)
private def box27686_23_gram53_run0 : Option (Grid 12) := box27686_23_gram53_run0Rows.map Grid.ofRows
private theorem box27686_23_gram53_run0_eq : (box27686_23_gram51_right.bind (run row27686Orientation.signs 32 0xa08780a470a4a09487a380a387938493a983a08390738091a3417031a4909870a940974073a884a7a09487a380a38793a98391739073a341a0417031a490a94073a8a983a083a471a341a041)) = box27686_23_gram53_run0 := by decide +kernel

private def box27686_23_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram53_run0.bind (run row27686Orientation.signs 6 0xa08780a470a4a09487a380a3))).map Grid.toRows)
private def box27686_23_gram53_run32 : Option (Grid 12) := box27686_23_gram53_run32Rows.map Grid.ofRows
private theorem box27686_23_gram53_run32_eq : (box27686_23_gram53_run0.bind (run row27686Orientation.signs 6 0xa08780a470a4a09487a380a3)) = box27686_23_gram53_run32 := by decide +kernel

private theorem box27686_23_gram53_run : box27686_23_gram51_right.bind (run row27686Orientation.signs 38 0xa08780a470a4a09487a380a387938493a983a08390738091a3417031a4909870a940974073a884a7a09487a380a38793a98391739073a341a0417031a490a94073a8a983a083a471a341a041) = box27686_23_gram53_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0xa08780a470a4a09487a380a387938493a983a08390738091a3417031a4909870a940974073a884a7a09487a380a38793a98391739073a341a0417031a490a94073a8a983a083a471a341a041 box27686_23_gram53_run0_eq (box27686_23_gram53_run32_eq)

def box27686_23_gram53 : Tree 12 := .close 38 0xa08780a470a4a09487a380a387938493a983a08390738091a3417031a4909870a940974073a884a7a09487a380a38793a98391739073a341a0417031a490a94073a8a983a083a471a341a041
private theorem box27686_23_gram53_checked : box27686_23_gram53.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram51_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram53_run (by decide +kernel)

def box27686_23_gram51 : Tree 12 := .split 20 0x879380919831974091409173907370319740907373414031974043714351a94154a1a47197417031 1 10 (94359057447178) box27686_23_gram52 box27686_23_gram53
private theorem box27686_23_gram51_checked : box27686_23_gram51.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram50_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram51_run box27686_23_gram51_left_eq box27686_23_gram51_right_eq box27686_23_gram52_checked box27686_23_gram53_checked

private def box27686_23_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram50_right.bind (run row27686Orientation.signs 16 0x8793849380919831917397407031734140314371a9419741437575a154a1a471))).map Grid.toRows)
private def box27686_23_gram54_run0 : Option (Grid 12) := box27686_23_gram54_run0Rows.map Grid.ofRows
private theorem box27686_23_gram54_run0_eq : (box27686_23_gram50_right.bind (run row27686Orientation.signs 16 0x8793849380919831917397407031734140314371a9419741437575a154a1a471)) = box27686_23_gram54_run0 := by decide +kernel

private theorem box27686_23_gram54_run : box27686_23_gram50_right.bind (run row27686Orientation.signs 16 0x8793849380919831917397407031734140314371a9419741437575a154a1a471) = box27686_23_gram54_run0 :=
  box27686_23_gram54_run0_eq

private def box27686_23_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram54_run0 0 0 1 10 (94359057447178) false).map Grid.toRows)
private def box27686_23_gram54_left : Option (Grid 12) := box27686_23_gram54_leftRows.map Grid.ofRows
private theorem box27686_23_gram54_left_eq : splitChild? row27686Orientation.signs box27686_23_gram54_run0 0 0 1 10 (94359057447178) false = box27686_23_gram54_left := by decide +kernel

private def box27686_23_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram54_run0 0 0 1 10 (94359057447178) true).map Grid.toRows)
private def box27686_23_gram54_right : Option (Grid 12) := box27686_23_gram54_rightRows.map Grid.ofRows
private theorem box27686_23_gram54_right_eq : splitChild? row27686Orientation.signs box27686_23_gram54_run0 0 0 1 10 (94359057447178) true = box27686_23_gram54_right := by decide +kernel

private def box27686_23_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram54_left.bind (run row27686Orientation.signs 2 0x73a8a341))).map Grid.toRows)
private def box27686_23_gram55_run0 : Option (Grid 12) := box27686_23_gram55_run0Rows.map Grid.ofRows
private theorem box27686_23_gram55_run0_eq : (box27686_23_gram54_left.bind (run row27686Orientation.signs 2 0x73a8a341)) = box27686_23_gram55_run0 := by decide +kernel

private theorem box27686_23_gram55_run : box27686_23_gram54_left.bind (run row27686Orientation.signs 2 0x73a8a341) = box27686_23_gram55_run0 :=
  box27686_23_gram55_run0_eq

def box27686_23_gram55 : Tree 12 := .close 2 0x73a8a341
private theorem box27686_23_gram55_checked : box27686_23_gram55.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram54_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram55_run (by decide +kernel)

private def box27686_23_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram54_right.bind (run row27686Orientation.signs 16 0x73a88793984073a880a38471a341a490a94087a3a983a083a341a041a471a371))).map Grid.toRows)
private def box27686_23_gram56_run0 : Option (Grid 12) := box27686_23_gram56_run0Rows.map Grid.ofRows
private theorem box27686_23_gram56_run0_eq : (box27686_23_gram54_right.bind (run row27686Orientation.signs 16 0x73a88793984073a880a38471a341a490a94087a3a983a083a341a041a471a371)) = box27686_23_gram56_run0 := by decide +kernel

private theorem box27686_23_gram56_run : box27686_23_gram54_right.bind (run row27686Orientation.signs 16 0x73a88793984073a880a38471a341a490a94087a3a983a083a341a041a471a371) = box27686_23_gram56_run0 :=
  box27686_23_gram56_run0_eq

def box27686_23_gram56 : Tree 12 := .close 16 0x73a88793984073a880a38471a341a490a94087a3a983a083a341a041a471a371
private theorem box27686_23_gram56_checked : box27686_23_gram56.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram54_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram56_run (by decide +kernel)

def box27686_23_gram54 : Tree 12 := .split 16 0x8793849380919831917397407031734140314371a9419741437575a154a1a471 1 10 (94359057447178) box27686_23_gram55 box27686_23_gram56
private theorem box27686_23_gram54_checked : box27686_23_gram54.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram50_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram54_run box27686_23_gram54_left_eq box27686_23_gram54_right_eq box27686_23_gram55_checked box27686_23_gram56_checked

def box27686_23_gram50 : Tree 12 := .split 0 0x0 1 7 (-139903880076991) box27686_23_gram51 box27686_23_gram54
private theorem box27686_23_gram50_checked : box27686_23_gram50.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram46_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram50_run box27686_23_gram50_left_eq box27686_23_gram50_right_eq box27686_23_gram51_checked box27686_23_gram54_checked

def box27686_23_gram46 : Tree 12 := .split 0 0x0 3 7 (-52174765499981) box27686_23_gram47 box27686_23_gram50
private theorem box27686_23_gram46_checked : box27686_23_gram46.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram38_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram46_run box27686_23_gram46_left_eq box27686_23_gram46_right_eq box27686_23_gram47_checked box27686_23_gram50_checked

def box27686_23_gram38 : Tree 12 := .split 0 0x0 1 10 (71586646132273) box27686_23_gram39 box27686_23_gram46
private theorem box27686_23_gram38_checked : box27686_23_gram38.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram30_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram38_run box27686_23_gram38_left_eq box27686_23_gram38_right_eq box27686_23_gram39_checked box27686_23_gram46_checked

def box27686_23_gram30 : Tree 12 := .split 0 0x0 1 7 (-162676291391896) box27686_23_gram31 box27686_23_gram38
private theorem box27686_23_gram30_checked : box27686_23_gram30.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram29_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram30_run box27686_23_gram30_left_eq box27686_23_gram30_right_eq box27686_23_gram31_checked box27686_23_gram38_checked

private theorem box27686_23_gram57_run : box27686_23_gram29_right.bind (run row27686Orientation.signs 0 0x0) = box27686_23_gram29_right :=
  run_from_zero row27686Orientation.signs 0 box27686_23_gram29_right

private def box27686_23_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram29_right 0 0 1 10 (71586646132273) false).map Grid.toRows)
private def box27686_23_gram57_left : Option (Grid 12) := box27686_23_gram57_leftRows.map Grid.ofRows
private theorem box27686_23_gram57_left_eq : splitChild? row27686Orientation.signs box27686_23_gram29_right 0 0 1 10 (71586646132273) false = box27686_23_gram57_left := by decide +kernel

private def box27686_23_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram29_right 0 0 1 10 (71586646132273) true).map Grid.toRows)
private def box27686_23_gram57_right : Option (Grid 12) := box27686_23_gram57_rightRows.map Grid.ofRows
private theorem box27686_23_gram57_right_eq : splitChild? row27686Orientation.signs box27686_23_gram29_right 0 0 1 10 (71586646132273) true = box27686_23_gram57_right := by decide +kernel

private theorem box27686_23_gram58_run : box27686_23_gram57_left.bind (run row27686Orientation.signs 0 0x0) = box27686_23_gram57_left :=
  run_from_zero row27686Orientation.signs 0 box27686_23_gram57_left

private def box27686_23_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram57_left 0 0 1 7 (-161982111987531) false).map Grid.toRows)
private def box27686_23_gram58_left : Option (Grid 12) := box27686_23_gram58_leftRows.map Grid.ofRows
private theorem box27686_23_gram58_left_eq : splitChild? row27686Orientation.signs box27686_23_gram57_left 0 0 1 7 (-161982111987531) false = box27686_23_gram58_left := by decide +kernel

private def box27686_23_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram57_left 0 0 1 7 (-161982111987531) true).map Grid.toRows)
private def box27686_23_gram58_right : Option (Grid 12) := box27686_23_gram58_rightRows.map Grid.ofRows
private theorem box27686_23_gram58_right_eq : splitChild? row27686Orientation.signs box27686_23_gram57_left 0 0 1 7 (-161982111987531) true = box27686_23_gram58_right := by decide +kernel

private def box27686_23_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram58_left.bind (run row27686Orientation.signs 28 0x987387a2985282a152a19571a2718271a25195419231852175219740923071302130321021a79174957375a1547182713271974175417031))).map Grid.toRows)
private def box27686_23_gram59_run0 : Option (Grid 12) := box27686_23_gram59_run0Rows.map Grid.ofRows
private theorem box27686_23_gram59_run0_eq : (box27686_23_gram58_left.bind (run row27686Orientation.signs 28 0x987387a2985282a152a19571a2718271a25195419231852175219740923071302130321021a79174957375a1547182713271974175417031)) = box27686_23_gram59_run0 := by decide +kernel

private theorem box27686_23_gram59_run : box27686_23_gram58_left.bind (run row27686Orientation.signs 28 0x987387a2985282a152a19571a2718271a25195419231852175219740923071302130321021a79174957375a1547182713271974175417031) = box27686_23_gram59_run0 :=
  box27686_23_gram59_run0_eq

def box27686_23_gram59 : Tree 12 := .close 28 0x987387a2985282a152a19571a2718271a25195419231852175219740923071302130321021a79174957375a1547182713271974175417031
private theorem box27686_23_gram59_checked : box27686_23_gram59.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram58_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram59_run (by decide +kernel)

private theorem box27686_23_gram60_run : box27686_23_gram58_right.bind (run row27686Orientation.signs 0 0x0) = box27686_23_gram58_right :=
  run_from_zero row27686Orientation.signs 0 box27686_23_gram58_right

private def box27686_23_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram58_right 0 0 3 7 (-4830060132401) false).map Grid.toRows)
private def box27686_23_gram60_left : Option (Grid 12) := box27686_23_gram60_leftRows.map Grid.ofRows
private theorem box27686_23_gram60_left_eq : splitChild? row27686Orientation.signs box27686_23_gram58_right 0 0 3 7 (-4830060132401) false = box27686_23_gram60_left := by decide +kernel

private def box27686_23_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram58_right 0 0 3 7 (-4830060132401) true).map Grid.toRows)
private def box27686_23_gram60_right : Option (Grid 12) := box27686_23_gram60_rightRows.map Grid.ofRows
private theorem box27686_23_gram60_right_eq : splitChild? row27686Orientation.signs box27686_23_gram58_right 0 0 3 7 (-4830060132401) true = box27686_23_gram60_right := by decide +kernel

private theorem box27686_23_gram61_run : box27686_23_gram60_left.bind (run row27686Orientation.signs 0 0x0) = box27686_23_gram60_left :=
  run_from_zero row27686Orientation.signs 0 box27686_23_gram60_left

private def box27686_23_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram60_left 0 0 1 10 (48814234817367) false).map Grid.toRows)
private def box27686_23_gram61_left : Option (Grid 12) := box27686_23_gram61_leftRows.map Grid.ofRows
private theorem box27686_23_gram61_left_eq : splitChild? row27686Orientation.signs box27686_23_gram60_left 0 0 1 10 (48814234817367) false = box27686_23_gram61_left := by decide +kernel

private def box27686_23_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram60_left 0 0 1 10 (48814234817367) true).map Grid.toRows)
private def box27686_23_gram61_right : Option (Grid 12) := box27686_23_gram61_rightRows.map Grid.ofRows
private theorem box27686_23_gram61_right_eq : splitChild? row27686Orientation.signs box27686_23_gram60_left 0 0 1 10 (48814234817367) true = box27686_23_gram61_right := by decide +kernel

private def box27686_23_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram61_left.bind (run row27686Orientation.signs 1 0x54a1))).map Grid.toRows)
private def box27686_23_gram62_run0 : Option (Grid 12) := box27686_23_gram62_run0Rows.map Grid.ofRows
private theorem box27686_23_gram62_run0_eq : (box27686_23_gram61_left.bind (run row27686Orientation.signs 1 0x54a1)) = box27686_23_gram62_run0 := by decide +kernel

private theorem box27686_23_gram62_run : box27686_23_gram61_left.bind (run row27686Orientation.signs 1 0x54a1) = box27686_23_gram62_run0 :=
  box27686_23_gram62_run0_eq

private def box27686_23_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram62_run0 0 0 1 7 (-139556790374808) false).map Grid.toRows)
private def box27686_23_gram62_left : Option (Grid 12) := box27686_23_gram62_leftRows.map Grid.ofRows
private theorem box27686_23_gram62_left_eq : splitChild? row27686Orientation.signs box27686_23_gram62_run0 0 0 1 7 (-139556790374808) false = box27686_23_gram62_left := by decide +kernel

private def box27686_23_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram62_run0 0 0 1 7 (-139556790374808) true).map Grid.toRows)
private def box27686_23_gram62_right : Option (Grid 12) := box27686_23_gram62_rightRows.map Grid.ofRows
private theorem box27686_23_gram62_right_eq : splitChild? row27686Orientation.signs box27686_23_gram62_run0 0 0 1 7 (-139556790374808) true = box27686_23_gram62_right := by decide +kernel

private def box27686_23_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram62_left.bind (run row27686Orientation.signs 2 0x705275a1))).map Grid.toRows)
private def box27686_23_gram63_run0 : Option (Grid 12) := box27686_23_gram63_run0Rows.map Grid.ofRows
private theorem box27686_23_gram63_run0_eq : (box27686_23_gram62_left.bind (run row27686Orientation.signs 2 0x705275a1)) = box27686_23_gram63_run0 := by decide +kernel

private theorem box27686_23_gram63_run : box27686_23_gram62_left.bind (run row27686Orientation.signs 2 0x705275a1) = box27686_23_gram63_run0 :=
  box27686_23_gram63_run0_eq

def box27686_23_gram63 : Tree 12 := .close 2 0x705275a1
private theorem box27686_23_gram63_checked : box27686_23_gram63.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram62_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram63_run (by decide +kernel)

private def box27686_23_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram62_right.bind (run row27686Orientation.signs 17 0x87418490981084a78173807387a187a3a341849391434371437575a1a47154717031))).map Grid.toRows)
private def box27686_23_gram64_run0 : Option (Grid 12) := box27686_23_gram64_run0Rows.map Grid.ofRows
private theorem box27686_23_gram64_run0_eq : (box27686_23_gram62_right.bind (run row27686Orientation.signs 17 0x87418490981084a78173807387a187a3a341849391434371437575a1a47154717031)) = box27686_23_gram64_run0 := by decide +kernel

private theorem box27686_23_gram64_run : box27686_23_gram62_right.bind (run row27686Orientation.signs 17 0x87418490981084a78173807387a187a3a341849391434371437575a1a47154717031) = box27686_23_gram64_run0 :=
  box27686_23_gram64_run0_eq

def box27686_23_gram64 : Tree 12 := .close 17 0x87418490981084a78173807387a187a3a341849391434371437575a1a47154717031
private theorem box27686_23_gram64_checked : box27686_23_gram64.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram62_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram64_run (by decide +kernel)

def box27686_23_gram62 : Tree 12 := .split 1 0x54a1 1 7 (-139556790374808) box27686_23_gram63 box27686_23_gram64
private theorem box27686_23_gram62_checked : box27686_23_gram62.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram61_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram62_run box27686_23_gram62_left_eq box27686_23_gram62_right_eq box27686_23_gram63_checked box27686_23_gram64_checked

private theorem box27686_23_gram65_run : box27686_23_gram61_right.bind (run row27686Orientation.signs 0 0x0) = box27686_23_gram61_right :=
  run_from_zero row27686Orientation.signs 0 box27686_23_gram61_right

private def box27686_23_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram61_right 0 0 1 7 (-139556790374808) false).map Grid.toRows)
private def box27686_23_gram65_left : Option (Grid 12) := box27686_23_gram65_leftRows.map Grid.ofRows
private theorem box27686_23_gram65_left_eq : splitChild? row27686Orientation.signs box27686_23_gram61_right 0 0 1 7 (-139556790374808) false = box27686_23_gram65_left := by decide +kernel

private def box27686_23_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram61_right 0 0 1 7 (-139556790374808) true).map Grid.toRows)
private def box27686_23_gram65_right : Option (Grid 12) := box27686_23_gram65_rightRows.map Grid.ofRows
private theorem box27686_23_gram65_right_eq : splitChild? row27686Orientation.signs box27686_23_gram61_right 0 0 1 7 (-139556790374808) true = box27686_23_gram65_right := by decide +kernel

private def box27686_23_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram65_left.bind (run row27686Orientation.signs 16 0x987387a1987087a380a3a0739073a341437097404351a04154a1a47197417031))).map Grid.toRows)
private def box27686_23_gram66_run0 : Option (Grid 12) := box27686_23_gram66_run0Rows.map Grid.ofRows
private theorem box27686_23_gram66_run0_eq : (box27686_23_gram65_left.bind (run row27686Orientation.signs 16 0x987387a1987087a380a3a0739073a341437097404351a04154a1a47197417031)) = box27686_23_gram66_run0 := by decide +kernel

private theorem box27686_23_gram66_run : box27686_23_gram65_left.bind (run row27686Orientation.signs 16 0x987387a1987087a380a3a0739073a341437097404351a04154a1a47197417031) = box27686_23_gram66_run0 :=
  box27686_23_gram66_run0_eq

def box27686_23_gram66 : Tree 12 := .close 16 0x987387a1987087a380a3a0739073a341437097404351a04154a1a47197417031
private theorem box27686_23_gram66_checked : box27686_23_gram66.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram65_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram66_run (by decide +kernel)

private def box27686_23_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram65_right.bind (run row27686Orientation.signs 15 0x907497839810807387a187a39741a34191434371437575a154a1a4717031))).map Grid.toRows)
private def box27686_23_gram67_run0 : Option (Grid 12) := box27686_23_gram67_run0Rows.map Grid.ofRows
private theorem box27686_23_gram67_run0_eq : (box27686_23_gram65_right.bind (run row27686Orientation.signs 15 0x907497839810807387a187a39741a34191434371437575a154a1a4717031)) = box27686_23_gram67_run0 := by decide +kernel

private theorem box27686_23_gram67_run : box27686_23_gram65_right.bind (run row27686Orientation.signs 15 0x907497839810807387a187a39741a34191434371437575a154a1a4717031) = box27686_23_gram67_run0 :=
  box27686_23_gram67_run0_eq

def box27686_23_gram67 : Tree 12 := .close 15 0x907497839810807387a187a39741a34191434371437575a154a1a4717031
private theorem box27686_23_gram67_checked : box27686_23_gram67.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram65_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram67_run (by decide +kernel)

def box27686_23_gram65 : Tree 12 := .split 0 0x0 1 7 (-139556790374808) box27686_23_gram66 box27686_23_gram67
private theorem box27686_23_gram65_checked : box27686_23_gram65.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram61_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram65_run box27686_23_gram65_left_eq box27686_23_gram65_right_eq box27686_23_gram66_checked box27686_23_gram67_checked

def box27686_23_gram61 : Tree 12 := .split 0 0x0 1 10 (48814234817367) box27686_23_gram62 box27686_23_gram65
private theorem box27686_23_gram61_checked : box27686_23_gram61.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram60_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram61_run box27686_23_gram61_left_eq box27686_23_gram61_right_eq box27686_23_gram62_checked box27686_23_gram65_checked

private def box27686_23_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram60_right.bind (run row27686Orientation.signs 1 0x9173))).map Grid.toRows)
private def box27686_23_gram68_run0 : Option (Grid 12) := box27686_23_gram68_run0Rows.map Grid.ofRows
private theorem box27686_23_gram68_run0_eq : (box27686_23_gram60_right.bind (run row27686Orientation.signs 1 0x9173)) = box27686_23_gram68_run0 := by decide +kernel

private theorem box27686_23_gram68_run : box27686_23_gram60_right.bind (run row27686Orientation.signs 1 0x9173) = box27686_23_gram68_run0 :=
  box27686_23_gram68_run0_eq

private def box27686_23_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram68_run0 0 0 1 10 (48814234817367) false).map Grid.toRows)
private def box27686_23_gram68_left : Option (Grid 12) := box27686_23_gram68_leftRows.map Grid.ofRows
private theorem box27686_23_gram68_left_eq : splitChild? row27686Orientation.signs box27686_23_gram68_run0 0 0 1 10 (48814234817367) false = box27686_23_gram68_left := by decide +kernel

private def box27686_23_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram68_run0 0 0 1 10 (48814234817367) true).map Grid.toRows)
private def box27686_23_gram68_right : Option (Grid 12) := box27686_23_gram68_rightRows.map Grid.ofRows
private theorem box27686_23_gram68_right_eq : splitChild? row27686Orientation.signs box27686_23_gram68_run0 0 0 1 10 (48814234817367) true = box27686_23_gram68_right := by decide +kernel

private theorem box27686_23_gram69_run : box27686_23_gram68_left.bind (run row27686Orientation.signs 0 0x0) = box27686_23_gram68_left :=
  run_from_zero row27686Orientation.signs 0 box27686_23_gram68_left

private def box27686_23_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram68_left 0 0 1 7 (-139556790374808) false).map Grid.toRows)
private def box27686_23_gram69_left : Option (Grid 12) := box27686_23_gram69_leftRows.map Grid.ofRows
private theorem box27686_23_gram69_left_eq : splitChild? row27686Orientation.signs box27686_23_gram68_left 0 0 1 7 (-139556790374808) false = box27686_23_gram69_left := by decide +kernel

private def box27686_23_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram68_left 0 0 1 7 (-139556790374808) true).map Grid.toRows)
private def box27686_23_gram69_right : Option (Grid 12) := box27686_23_gram69_rightRows.map Grid.ofRows
private theorem box27686_23_gram69_right_eq : splitChild? row27686Orientation.signs box27686_23_gram68_left 0 0 1 7 (-139556790374808) true = box27686_23_gram69_right := by decide +kernel

private def box27686_23_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram69_left.bind (run row27686Orientation.signs 2 0x705275a1))).map Grid.toRows)
private def box27686_23_gram70_run0 : Option (Grid 12) := box27686_23_gram70_run0Rows.map Grid.ofRows
private theorem box27686_23_gram70_run0_eq : (box27686_23_gram69_left.bind (run row27686Orientation.signs 2 0x705275a1)) = box27686_23_gram70_run0 := by decide +kernel

private theorem box27686_23_gram70_run : box27686_23_gram69_left.bind (run row27686Orientation.signs 2 0x705275a1) = box27686_23_gram70_run0 :=
  box27686_23_gram70_run0_eq

def box27686_23_gram70 : Tree 12 := .close 2 0x705275a1
private theorem box27686_23_gram70_checked : box27686_23_gram70.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram69_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram70_run (by decide +kernel)

private def box27686_23_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram69_right.bind (run row27686Orientation.signs 4 0x9740a47197417031))).map Grid.toRows)
private def box27686_23_gram71_run0 : Option (Grid 12) := box27686_23_gram71_run0Rows.map Grid.ofRows
private theorem box27686_23_gram71_run0_eq : (box27686_23_gram69_right.bind (run row27686Orientation.signs 4 0x9740a47197417031)) = box27686_23_gram71_run0 := by decide +kernel

private theorem box27686_23_gram71_run : box27686_23_gram69_right.bind (run row27686Orientation.signs 4 0x9740a47197417031) = box27686_23_gram71_run0 :=
  box27686_23_gram71_run0_eq

private def box27686_23_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram71_run0 0 0 3 7 (7006116209494) false).map Grid.toRows)
private def box27686_23_gram71_left : Option (Grid 12) := box27686_23_gram71_leftRows.map Grid.ofRows
private theorem box27686_23_gram71_left_eq : splitChild? row27686Orientation.signs box27686_23_gram71_run0 0 0 3 7 (7006116209494) false = box27686_23_gram71_left := by decide +kernel

private def box27686_23_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram71_run0 0 0 3 7 (7006116209494) true).map Grid.toRows)
private def box27686_23_gram71_right : Option (Grid 12) := box27686_23_gram71_rightRows.map Grid.ofRows
private theorem box27686_23_gram71_right_eq : splitChild? row27686Orientation.signs box27686_23_gram71_run0 0 0 3 7 (7006116209494) true = box27686_23_gram71_right := by decide +kernel

private def box27686_23_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram71_left.bind (run row27686Orientation.signs 10 0x987387a19871974087a3a3414371439191737031))).map Grid.toRows)
private def box27686_23_gram72_run0 : Option (Grid 12) := box27686_23_gram72_run0Rows.map Grid.ofRows
private theorem box27686_23_gram72_run0_eq : (box27686_23_gram71_left.bind (run row27686Orientation.signs 10 0x987387a19871974087a3a3414371439191737031)) = box27686_23_gram72_run0 := by decide +kernel

private theorem box27686_23_gram72_run : box27686_23_gram71_left.bind (run row27686Orientation.signs 10 0x987387a19871974087a3a3414371439191737031) = box27686_23_gram72_run0 :=
  box27686_23_gram72_run0_eq

def box27686_23_gram72 : Tree 12 := .close 10 0x987387a19871974087a3a3414371439191737031
private theorem box27686_23_gram72_checked : box27686_23_gram72.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram71_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram72_run (by decide +kernel)

private def box27686_23_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram71_right.bind (run row27686Orientation.signs 10 0x987387a19871974087a3a3414031437143707031))).map Grid.toRows)
private def box27686_23_gram73_run0 : Option (Grid 12) := box27686_23_gram73_run0Rows.map Grid.ofRows
private theorem box27686_23_gram73_run0_eq : (box27686_23_gram71_right.bind (run row27686Orientation.signs 10 0x987387a19871974087a3a3414031437143707031)) = box27686_23_gram73_run0 := by decide +kernel

private theorem box27686_23_gram73_run : box27686_23_gram71_right.bind (run row27686Orientation.signs 10 0x987387a19871974087a3a3414031437143707031) = box27686_23_gram73_run0 :=
  box27686_23_gram73_run0_eq

def box27686_23_gram73 : Tree 12 := .close 10 0x987387a19871974087a3a3414031437143707031
private theorem box27686_23_gram73_checked : box27686_23_gram73.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram71_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram73_run (by decide +kernel)

def box27686_23_gram71 : Tree 12 := .split 4 0x9740a47197417031 3 7 (7006116209494) box27686_23_gram72 box27686_23_gram73
private theorem box27686_23_gram71_checked : box27686_23_gram71.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram69_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram71_run box27686_23_gram71_left_eq box27686_23_gram71_right_eq box27686_23_gram72_checked box27686_23_gram73_checked

def box27686_23_gram69 : Tree 12 := .split 0 0x0 1 7 (-139556790374808) box27686_23_gram70 box27686_23_gram71
private theorem box27686_23_gram69_checked : box27686_23_gram69.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram68_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram69_run box27686_23_gram69_left_eq box27686_23_gram69_right_eq box27686_23_gram70_checked box27686_23_gram71_checked

private theorem box27686_23_gram74_run : box27686_23_gram68_right.bind (run row27686Orientation.signs 0 0x0) = box27686_23_gram68_right :=
  run_from_zero row27686Orientation.signs 0 box27686_23_gram68_right

private def box27686_23_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram68_right 0 0 1 7 (-139556790374808) false).map Grid.toRows)
private def box27686_23_gram74_left : Option (Grid 12) := box27686_23_gram74_leftRows.map Grid.ofRows
private theorem box27686_23_gram74_left_eq : splitChild? row27686Orientation.signs box27686_23_gram68_right 0 0 1 7 (-139556790374808) false = box27686_23_gram74_left := by decide +kernel

private def box27686_23_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram68_right 0 0 1 7 (-139556790374808) true).map Grid.toRows)
private def box27686_23_gram74_right : Option (Grid 12) := box27686_23_gram74_rightRows.map Grid.ofRows
private theorem box27686_23_gram74_right_eq : splitChild? row27686Orientation.signs box27686_23_gram68_right 0 0 1 7 (-139556790374808) true = box27686_23_gram74_right := by decide +kernel

private def box27686_23_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram74_left.bind (run row27686Orientation.signs 16 0x987387a19870974087a380a3a0739073a341403143709740a471437197417031))).map Grid.toRows)
private def box27686_23_gram75_run0 : Option (Grid 12) := box27686_23_gram75_run0Rows.map Grid.ofRows
private theorem box27686_23_gram75_run0_eq : (box27686_23_gram74_left.bind (run row27686Orientation.signs 16 0x987387a19870974087a380a3a0739073a341403143709740a471437197417031)) = box27686_23_gram75_run0 := by decide +kernel

private theorem box27686_23_gram75_run : box27686_23_gram74_left.bind (run row27686Orientation.signs 16 0x987387a19870974087a380a3a0739073a341403143709740a471437197417031) = box27686_23_gram75_run0 :=
  box27686_23_gram75_run0_eq

def box27686_23_gram75 : Tree 12 := .close 16 0x987387a19870974087a380a3a0739073a341403143709740a471437197417031
private theorem box27686_23_gram75_checked : box27686_23_gram75.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram74_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram75_run (by decide +kernel)

private def box27686_23_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram74_right.bind (run row27686Orientation.signs 5 0x435154a1a47197417031))).map Grid.toRows)
private def box27686_23_gram76_run0 : Option (Grid 12) := box27686_23_gram76_run0Rows.map Grid.ofRows
private theorem box27686_23_gram76_run0_eq : (box27686_23_gram74_right.bind (run row27686Orientation.signs 5 0x435154a1a47197417031)) = box27686_23_gram76_run0 := by decide +kernel

private theorem box27686_23_gram76_run : box27686_23_gram74_right.bind (run row27686Orientation.signs 5 0x435154a1a47197417031) = box27686_23_gram76_run0 :=
  box27686_23_gram76_run0_eq

private def box27686_23_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram76_run0 0 0 3 7 (7006116209494) false).map Grid.toRows)
private def box27686_23_gram76_left : Option (Grid 12) := box27686_23_gram76_leftRows.map Grid.ofRows
private theorem box27686_23_gram76_left_eq : splitChild? row27686Orientation.signs box27686_23_gram76_run0 0 0 3 7 (7006116209494) false = box27686_23_gram76_left := by decide +kernel

private def box27686_23_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram76_run0 0 0 3 7 (7006116209494) true).map Grid.toRows)
private def box27686_23_gram76_right : Option (Grid 12) := box27686_23_gram76_rightRows.map Grid.ofRows
private theorem box27686_23_gram76_right_eq : splitChild? row27686Orientation.signs box27686_23_gram76_run0 0 0 3 7 (7006116209494) true = box27686_23_gram76_right := by decide +kernel

private def box27686_23_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram76_left.bind (run row27686Orientation.signs 9 0x987387a19871974087a3a341914343717031))).map Grid.toRows)
private def box27686_23_gram77_run0 : Option (Grid 12) := box27686_23_gram77_run0Rows.map Grid.ofRows
private theorem box27686_23_gram77_run0_eq : (box27686_23_gram76_left.bind (run row27686Orientation.signs 9 0x987387a19871974087a3a341914343717031)) = box27686_23_gram77_run0 := by decide +kernel

private theorem box27686_23_gram77_run : box27686_23_gram76_left.bind (run row27686Orientation.signs 9 0x987387a19871974087a3a341914343717031) = box27686_23_gram77_run0 :=
  box27686_23_gram77_run0_eq

def box27686_23_gram77 : Tree 12 := .close 9 0x987387a19871974087a3a341914343717031
private theorem box27686_23_gram77_checked : box27686_23_gram77.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram76_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram77_run (by decide +kernel)

private def box27686_23_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram76_right.bind (run row27686Orientation.signs 10 0x90839873807387a1974087a3a371a34170314370))).map Grid.toRows)
private def box27686_23_gram78_run0 : Option (Grid 12) := box27686_23_gram78_run0Rows.map Grid.ofRows
private theorem box27686_23_gram78_run0_eq : (box27686_23_gram76_right.bind (run row27686Orientation.signs 10 0x90839873807387a1974087a3a371a34170314370)) = box27686_23_gram78_run0 := by decide +kernel

private theorem box27686_23_gram78_run : box27686_23_gram76_right.bind (run row27686Orientation.signs 10 0x90839873807387a1974087a3a371a34170314370) = box27686_23_gram78_run0 :=
  box27686_23_gram78_run0_eq

def box27686_23_gram78 : Tree 12 := .close 10 0x90839873807387a1974087a3a371a34170314370
private theorem box27686_23_gram78_checked : box27686_23_gram78.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram76_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram78_run (by decide +kernel)

def box27686_23_gram76 : Tree 12 := .split 5 0x435154a1a47197417031 3 7 (7006116209494) box27686_23_gram77 box27686_23_gram78
private theorem box27686_23_gram76_checked : box27686_23_gram76.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram74_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram76_run box27686_23_gram76_left_eq box27686_23_gram76_right_eq box27686_23_gram77_checked box27686_23_gram78_checked

def box27686_23_gram74 : Tree 12 := .split 0 0x0 1 7 (-139556790374808) box27686_23_gram75 box27686_23_gram76
private theorem box27686_23_gram74_checked : box27686_23_gram74.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram68_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram74_run box27686_23_gram74_left_eq box27686_23_gram74_right_eq box27686_23_gram75_checked box27686_23_gram76_checked

def box27686_23_gram68 : Tree 12 := .split 1 0x9173 1 10 (48814234817367) box27686_23_gram69 box27686_23_gram74
private theorem box27686_23_gram68_checked : box27686_23_gram68.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram60_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram68_run box27686_23_gram68_left_eq box27686_23_gram68_right_eq box27686_23_gram69_checked box27686_23_gram74_checked

def box27686_23_gram60 : Tree 12 := .split 0 0x0 3 7 (-4830060132401) box27686_23_gram61 box27686_23_gram68
private theorem box27686_23_gram60_checked : box27686_23_gram60.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram58_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram60_run box27686_23_gram60_left_eq box27686_23_gram60_right_eq box27686_23_gram61_checked box27686_23_gram68_checked

def box27686_23_gram58 : Tree 12 := .split 0 0x0 1 7 (-161982111987531) box27686_23_gram59 box27686_23_gram60
private theorem box27686_23_gram58_checked : box27686_23_gram58.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram57_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram58_run box27686_23_gram58_left_eq box27686_23_gram58_right_eq box27686_23_gram59_checked box27686_23_gram60_checked

private theorem box27686_23_gram79_run : box27686_23_gram57_right.bind (run row27686Orientation.signs 0 0x0) = box27686_23_gram57_right :=
  run_from_zero row27686Orientation.signs 0 box27686_23_gram57_right

private def box27686_23_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram57_right 0 0 1 7 (-161982111987531) false).map Grid.toRows)
private def box27686_23_gram79_left : Option (Grid 12) := box27686_23_gram79_leftRows.map Grid.ofRows
private theorem box27686_23_gram79_left_eq : splitChild? row27686Orientation.signs box27686_23_gram57_right 0 0 1 7 (-161982111987531) false = box27686_23_gram79_left := by decide +kernel

private def box27686_23_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram57_right 0 0 1 7 (-161982111987531) true).map Grid.toRows)
private def box27686_23_gram79_right : Option (Grid 12) := box27686_23_gram79_rightRows.map Grid.ofRows
private theorem box27686_23_gram79_right_eq : splitChild? row27686Orientation.signs box27686_23_gram57_right 0 0 1 7 (-161982111987531) true = box27686_23_gram79_right := by decide +kernel

private def box27686_23_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram79_left.bind (run row27686Orientation.signs 23 0x73a88793a372a27198213210927373219740713021303210917470219740923071302130321021a7827132717031))).map Grid.toRows)
private def box27686_23_gram80_run0 : Option (Grid 12) := box27686_23_gram80_run0Rows.map Grid.ofRows
private theorem box27686_23_gram80_run0_eq : (box27686_23_gram79_left.bind (run row27686Orientation.signs 23 0x73a88793a372a27198213210927373219740713021303210917470219740923071302130321021a7827132717031)) = box27686_23_gram80_run0 := by decide +kernel

private theorem box27686_23_gram80_run : box27686_23_gram79_left.bind (run row27686Orientation.signs 23 0x73a88793a372a27198213210927373219740713021303210917470219740923071302130321021a7827132717031) = box27686_23_gram80_run0 :=
  box27686_23_gram80_run0_eq

def box27686_23_gram80 : Tree 12 := .close 23 0x73a88793a372a27198213210927373219740713021303210917470219740923071302130321021a7827132717031
private theorem box27686_23_gram80_checked : box27686_23_gram80.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram79_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram80_run (by decide +kernel)

private def box27686_23_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram79_right.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
private def box27686_23_gram81_run0 : Option (Grid 12) := box27686_23_gram81_run0Rows.map Grid.ofRows
private theorem box27686_23_gram81_run0_eq : (box27686_23_gram79_right.bind (run row27686Orientation.signs 1 0xa471)) = box27686_23_gram81_run0 := by decide +kernel

private theorem box27686_23_gram81_run : box27686_23_gram79_right.bind (run row27686Orientation.signs 1 0xa471) = box27686_23_gram81_run0 :=
  box27686_23_gram81_run0_eq

private def box27686_23_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram81_run0 0 0 3 7 (-4830060132401) false).map Grid.toRows)
private def box27686_23_gram81_left : Option (Grid 12) := box27686_23_gram81_leftRows.map Grid.ofRows
private theorem box27686_23_gram81_left_eq : splitChild? row27686Orientation.signs box27686_23_gram81_run0 0 0 3 7 (-4830060132401) false = box27686_23_gram81_left := by decide +kernel

private def box27686_23_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram81_run0 0 0 3 7 (-4830060132401) true).map Grid.toRows)
private def box27686_23_gram81_right : Option (Grid 12) := box27686_23_gram81_rightRows.map Grid.ofRows
private theorem box27686_23_gram81_right_eq : splitChild? row27686Orientation.signs box27686_23_gram81_run0 0 0 3 7 (-4830060132401) true = box27686_23_gram81_right := by decide +kernel

private theorem box27686_23_gram82_run : box27686_23_gram81_left.bind (run row27686Orientation.signs 0 0x0) = box27686_23_gram81_left :=
  run_from_zero row27686Orientation.signs 0 box27686_23_gram81_left

private def box27686_23_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram81_left 0 0 1 10 (94359057447178) false).map Grid.toRows)
private def box27686_23_gram82_left : Option (Grid 12) := box27686_23_gram82_leftRows.map Grid.ofRows
private theorem box27686_23_gram82_left_eq : splitChild? row27686Orientation.signs box27686_23_gram81_left 0 0 1 10 (94359057447178) false = box27686_23_gram82_left := by decide +kernel

private def box27686_23_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram81_left 0 0 1 10 (94359057447178) true).map Grid.toRows)
private def box27686_23_gram82_right : Option (Grid 12) := box27686_23_gram82_rightRows.map Grid.ofRows
private theorem box27686_23_gram82_right_eq : splitChild? row27686Orientation.signs box27686_23_gram81_left 0 0 1 10 (94359057447178) true = box27686_23_gram82_right := by decide +kernel

private def box27686_23_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram82_left.bind (run row27686Orientation.signs 4 0x435154a1a471a941))).map Grid.toRows)
private def box27686_23_gram83_run0 : Option (Grid 12) := box27686_23_gram83_run0Rows.map Grid.ofRows
private theorem box27686_23_gram83_run0_eq : (box27686_23_gram82_left.bind (run row27686Orientation.signs 4 0x435154a1a471a941)) = box27686_23_gram83_run0 := by decide +kernel

private theorem box27686_23_gram83_run : box27686_23_gram82_left.bind (run row27686Orientation.signs 4 0x435154a1a471a941) = box27686_23_gram83_run0 :=
  box27686_23_gram83_run0_eq

private def box27686_23_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram83_run0 0 0 1 7 (-139556790374808) false).map Grid.toRows)
private def box27686_23_gram83_left : Option (Grid 12) := box27686_23_gram83_leftRows.map Grid.ofRows
private theorem box27686_23_gram83_left_eq : splitChild? row27686Orientation.signs box27686_23_gram83_run0 0 0 1 7 (-139556790374808) false = box27686_23_gram83_left := by decide +kernel

private def box27686_23_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram83_run0 0 0 1 7 (-139556790374808) true).map Grid.toRows)
private def box27686_23_gram83_right : Option (Grid 12) := box27686_23_gram83_rightRows.map Grid.ofRows
private theorem box27686_23_gram83_right_eq : splitChild? row27686Orientation.signs box27686_23_gram83_run0 0 0 1 7 (-139556790374808) true = box27686_23_gram83_right := by decide +kernel

private def box27686_23_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram83_left.bind (run row27686Orientation.signs 17 0xa19791a4a98391739870a940974087a380a3a073a341a0414031a471437197417031))).map Grid.toRows)
private def box27686_23_gram84_run0 : Option (Grid 12) := box27686_23_gram84_run0Rows.map Grid.ofRows
private theorem box27686_23_gram84_run0_eq : (box27686_23_gram83_left.bind (run row27686Orientation.signs 17 0xa19791a4a98391739870a940974087a380a3a073a341a0414031a471437197417031)) = box27686_23_gram84_run0 := by decide +kernel

private theorem box27686_23_gram84_run : box27686_23_gram83_left.bind (run row27686Orientation.signs 17 0xa19791a4a98391739870a940974087a380a3a073a341a0414031a471437197417031) = box27686_23_gram84_run0 :=
  box27686_23_gram84_run0_eq

def box27686_23_gram84 : Tree 12 := .close 17 0xa19791a4a98391739870a940974087a380a3a073a341a0414031a471437197417031
private theorem box27686_23_gram84_checked : box27686_23_gram84.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram83_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram84_run (by decide +kernel)

private def box27686_23_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram83_right.bind (run row27686Orientation.signs 13 0x817484939873987087a1974087a39741a3419143a47143717031))).map Grid.toRows)
private def box27686_23_gram85_run0 : Option (Grid 12) := box27686_23_gram85_run0Rows.map Grid.ofRows
private theorem box27686_23_gram85_run0_eq : (box27686_23_gram83_right.bind (run row27686Orientation.signs 13 0x817484939873987087a1974087a39741a3419143a47143717031)) = box27686_23_gram85_run0 := by decide +kernel

private theorem box27686_23_gram85_run : box27686_23_gram83_right.bind (run row27686Orientation.signs 13 0x817484939873987087a1974087a39741a3419143a47143717031) = box27686_23_gram85_run0 :=
  box27686_23_gram85_run0_eq

def box27686_23_gram85 : Tree 12 := .close 13 0x817484939873987087a1974087a39741a3419143a47143717031
private theorem box27686_23_gram85_checked : box27686_23_gram85.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram83_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram85_run (by decide +kernel)

def box27686_23_gram83 : Tree 12 := .split 4 0x435154a1a471a941 1 7 (-139556790374808) box27686_23_gram84 box27686_23_gram85
private theorem box27686_23_gram83_checked : box27686_23_gram83.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram82_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram83_run box27686_23_gram83_left_eq box27686_23_gram83_right_eq box27686_23_gram84_checked box27686_23_gram85_checked

private def box27686_23_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram82_right.bind (run row27686Orientation.signs 4 0x437575a154a1a941))).map Grid.toRows)
private def box27686_23_gram86_run0 : Option (Grid 12) := box27686_23_gram86_run0Rows.map Grid.ofRows
private theorem box27686_23_gram86_run0_eq : (box27686_23_gram82_right.bind (run row27686Orientation.signs 4 0x437575a154a1a941)) = box27686_23_gram86_run0 := by decide +kernel

private theorem box27686_23_gram86_run : box27686_23_gram82_right.bind (run row27686Orientation.signs 4 0x437575a154a1a941) = box27686_23_gram86_run0 :=
  box27686_23_gram86_run0_eq

private def box27686_23_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram86_run0 0 0 1 7 (-139556790374808) false).map Grid.toRows)
private def box27686_23_gram86_left : Option (Grid 12) := box27686_23_gram86_leftRows.map Grid.ofRows
private theorem box27686_23_gram86_left_eq : splitChild? row27686Orientation.signs box27686_23_gram86_run0 0 0 1 7 (-139556790374808) false = box27686_23_gram86_left := by decide +kernel

private def box27686_23_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram86_run0 0 0 1 7 (-139556790374808) true).map Grid.toRows)
private def box27686_23_gram86_right : Option (Grid 12) := box27686_23_gram86_rightRows.map Grid.ofRows
private theorem box27686_23_gram86_right_eq : splitChild? row27686Orientation.signs box27686_23_gram86_run0 0 0 1 7 (-139556790374808) true = box27686_23_gram86_right := by decide +kernel

private def box27686_23_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram86_left.bind (run row27686Orientation.signs 16 0x8091974091739073974087a3a051a341a04150414031a4715471437197417031))).map Grid.toRows)
private def box27686_23_gram87_run0 : Option (Grid 12) := box27686_23_gram87_run0Rows.map Grid.ofRows
private theorem box27686_23_gram87_run0_eq : (box27686_23_gram86_left.bind (run row27686Orientation.signs 16 0x8091974091739073974087a3a051a341a04150414031a4715471437197417031)) = box27686_23_gram87_run0 := by decide +kernel

private theorem box27686_23_gram87_run : box27686_23_gram86_left.bind (run row27686Orientation.signs 16 0x8091974091739073974087a3a051a341a04150414031a4715471437197417031) = box27686_23_gram87_run0 :=
  box27686_23_gram87_run0_eq

private def box27686_23_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram87_run0 0 0 3 7 (-16666236474296) false).map Grid.toRows)
private def box27686_23_gram87_left : Option (Grid 12) := box27686_23_gram87_leftRows.map Grid.ofRows
private theorem box27686_23_gram87_left_eq : splitChild? row27686Orientation.signs box27686_23_gram87_run0 0 0 3 7 (-16666236474296) false = box27686_23_gram87_left := by decide +kernel

private def box27686_23_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram87_run0 0 0 3 7 (-16666236474296) true).map Grid.toRows)
private def box27686_23_gram87_right : Option (Grid 12) := box27686_23_gram87_rightRows.map Grid.ofRows
private theorem box27686_23_gram87_right_eq : splitChild? row27686Orientation.signs box27686_23_gram87_run0 0 0 3 7 (-16666236474296) true = box27686_23_gram87_right := by decide +kernel

private def box27686_23_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram87_left.bind (run row27686Orientation.signs 10 0x73a88793987080a38091974087a3917390737031))).map Grid.toRows)
private def box27686_23_gram88_run0 : Option (Grid 12) := box27686_23_gram88_run0Rows.map Grid.ofRows
private theorem box27686_23_gram88_run0_eq : (box27686_23_gram87_left.bind (run row27686Orientation.signs 10 0x73a88793987080a38091974087a3917390737031)) = box27686_23_gram88_run0 := by decide +kernel

private theorem box27686_23_gram88_run : box27686_23_gram87_left.bind (run row27686Orientation.signs 10 0x73a88793987080a38091974087a3917390737031) = box27686_23_gram88_run0 :=
  box27686_23_gram88_run0_eq

def box27686_23_gram88 : Tree 12 := .close 10 0x73a88793987080a38091974087a3917390737031
private theorem box27686_23_gram88_checked : box27686_23_gram88.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram87_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram88_run (by decide +kernel)

private def box27686_23_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram87_right.bind (run row27686Orientation.signs 27 0xa08780a4a09487a387938493a983a0738073a3417031a4909870a94073a88793a9839073807380919870974087a39173907380737031))).map Grid.toRows)
private def box27686_23_gram89_run0 : Option (Grid 12) := box27686_23_gram89_run0Rows.map Grid.ofRows
private theorem box27686_23_gram89_run0_eq : (box27686_23_gram87_right.bind (run row27686Orientation.signs 27 0xa08780a4a09487a387938493a983a0738073a3417031a4909870a94073a88793a9839073807380919870974087a39173907380737031)) = box27686_23_gram89_run0 := by decide +kernel

private theorem box27686_23_gram89_run : box27686_23_gram87_right.bind (run row27686Orientation.signs 27 0xa08780a4a09487a387938493a983a0738073a3417031a4909870a94073a88793a9839073807380919870974087a39173907380737031) = box27686_23_gram89_run0 :=
  box27686_23_gram89_run0_eq

def box27686_23_gram89 : Tree 12 := .close 27 0xa08780a4a09487a387938493a983a0738073a3417031a4909870a94073a88793a9839073807380919870974087a39173907380737031
private theorem box27686_23_gram89_checked : box27686_23_gram89.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram87_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram89_run (by decide +kernel)

def box27686_23_gram87 : Tree 12 := .split 16 0x8091974091739073974087a3a051a341a04150414031a4715471437197417031 3 7 (-16666236474296) box27686_23_gram88 box27686_23_gram89
private theorem box27686_23_gram87_checked : box27686_23_gram87.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram86_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram87_run box27686_23_gram87_left_eq box27686_23_gram87_right_eq box27686_23_gram88_checked box27686_23_gram89_checked

private def box27686_23_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram86_right.bind (run row27686Orientation.signs 4 0x4031a47143719741))).map Grid.toRows)
private def box27686_23_gram90_run0 : Option (Grid 12) := box27686_23_gram90_run0Rows.map Grid.ofRows
private theorem box27686_23_gram90_run0_eq : (box27686_23_gram86_right.bind (run row27686Orientation.signs 4 0x4031a47143719741)) = box27686_23_gram90_run0 := by decide +kernel

private theorem box27686_23_gram90_run : box27686_23_gram86_right.bind (run row27686Orientation.signs 4 0x4031a47143719741) = box27686_23_gram90_run0 :=
  box27686_23_gram90_run0_eq

private def box27686_23_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram90_run0 0 0 3 7 (-16666236474296) false).map Grid.toRows)
private def box27686_23_gram90_left : Option (Grid 12) := box27686_23_gram90_leftRows.map Grid.ofRows
private theorem box27686_23_gram90_left_eq : splitChild? row27686Orientation.signs box27686_23_gram90_run0 0 0 3 7 (-16666236474296) false = box27686_23_gram90_left := by decide +kernel

private def box27686_23_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram90_run0 0 0 3 7 (-16666236474296) true).map Grid.toRows)
private def box27686_23_gram90_right : Option (Grid 12) := box27686_23_gram90_rightRows.map Grid.ofRows
private theorem box27686_23_gram90_right_eq : splitChild? row27686Orientation.signs box27686_23_gram90_run0 0 0 3 7 (-16666236474296) true = box27686_23_gram90_right := by decide +kernel

private def box27686_23_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram90_left.bind (run row27686Orientation.signs 10 0x8091983191739740914090734031974043717031))).map Grid.toRows)
private def box27686_23_gram91_run0 : Option (Grid 12) := box27686_23_gram91_run0Rows.map Grid.ofRows
private theorem box27686_23_gram91_run0_eq : (box27686_23_gram90_left.bind (run row27686Orientation.signs 10 0x8091983191739740914090734031974043717031)) = box27686_23_gram91_run0 := by decide +kernel

private theorem box27686_23_gram91_run : box27686_23_gram90_left.bind (run row27686Orientation.signs 10 0x8091983191739740914090734031974043717031) = box27686_23_gram91_run0 :=
  box27686_23_gram91_run0_eq

private def box27686_23_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram91_run0 0 0 1 10 (105745263104631) false).map Grid.toRows)
private def box27686_23_gram91_left : Option (Grid 12) := box27686_23_gram91_leftRows.map Grid.ofRows
private theorem box27686_23_gram91_left_eq : splitChild? row27686Orientation.signs box27686_23_gram91_run0 0 0 1 10 (105745263104631) false = box27686_23_gram91_left := by decide +kernel

private def box27686_23_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram91_run0 0 0 1 10 (105745263104631) true).map Grid.toRows)
private def box27686_23_gram91_right : Option (Grid 12) := box27686_23_gram91_rightRows.map Grid.ofRows
private theorem box27686_23_gram91_right_eq : splitChild? row27686Orientation.signs box27686_23_gram91_run0 0 0 1 10 (105745263104631) true = box27686_23_gram91_right := by decide +kernel

private def box27686_23_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram91_left.bind (run row27686Orientation.signs 12 0xa983a34198a0a490a940a09480a3a983a083a471a341a041))).map Grid.toRows)
private def box27686_23_gram92_run0 : Option (Grid 12) := box27686_23_gram92_run0Rows.map Grid.ofRows
private theorem box27686_23_gram92_run0_eq : (box27686_23_gram91_left.bind (run row27686Orientation.signs 12 0xa983a34198a0a490a940a09480a3a983a083a471a341a041)) = box27686_23_gram92_run0 := by decide +kernel

private theorem box27686_23_gram92_run : box27686_23_gram91_left.bind (run row27686Orientation.signs 12 0xa983a34198a0a490a940a09480a3a983a083a471a341a041) = box27686_23_gram92_run0 :=
  box27686_23_gram92_run0_eq

def box27686_23_gram92 : Tree 12 := .close 12 0xa983a34198a0a490a940a09480a3a983a083a471a341a041
private theorem box27686_23_gram92_checked : box27686_23_gram92.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram91_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram92_run (by decide +kernel)

private def box27686_23_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram91_right.bind (run row27686Orientation.signs 16 0xa094a0848493a983987387a1a341a490981087a380a3a983a083a471a341a041))).map Grid.toRows)
private def box27686_23_gram93_run0 : Option (Grid 12) := box27686_23_gram93_run0Rows.map Grid.ofRows
private theorem box27686_23_gram93_run0_eq : (box27686_23_gram91_right.bind (run row27686Orientation.signs 16 0xa094a0848493a983987387a1a341a490981087a380a3a983a083a471a341a041)) = box27686_23_gram93_run0 := by decide +kernel

private theorem box27686_23_gram93_run : box27686_23_gram91_right.bind (run row27686Orientation.signs 16 0xa094a0848493a983987387a1a341a490981087a380a3a983a083a471a341a041) = box27686_23_gram93_run0 :=
  box27686_23_gram93_run0_eq

def box27686_23_gram93 : Tree 12 := .close 16 0xa094a0848493a983987387a1a341a490981087a380a3a983a083a471a341a041
private theorem box27686_23_gram93_checked : box27686_23_gram93.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram91_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram93_run (by decide +kernel)

def box27686_23_gram91 : Tree 12 := .split 10 0x8091983191739740914090734031974043717031 1 10 (105745263104631) box27686_23_gram92 box27686_23_gram93
private theorem box27686_23_gram91_checked : box27686_23_gram91.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram90_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram91_run box27686_23_gram91_left_eq box27686_23_gram91_right_eq box27686_23_gram92_checked box27686_23_gram93_checked

private def box27686_23_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram90_right.bind (run row27686Orientation.signs 3 0x917397407031))).map Grid.toRows)
private def box27686_23_gram94_run0 : Option (Grid 12) := box27686_23_gram94_run0Rows.map Grid.ofRows
private theorem box27686_23_gram94_run0_eq : (box27686_23_gram90_right.bind (run row27686Orientation.signs 3 0x917397407031)) = box27686_23_gram94_run0 := by decide +kernel

private theorem box27686_23_gram94_run : box27686_23_gram90_right.bind (run row27686Orientation.signs 3 0x917397407031) = box27686_23_gram94_run0 :=
  box27686_23_gram94_run0_eq

private def box27686_23_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram94_run0 0 0 1 10 (105745263104631) false).map Grid.toRows)
private def box27686_23_gram94_left : Option (Grid 12) := box27686_23_gram94_leftRows.map Grid.ofRows
private theorem box27686_23_gram94_left_eq : splitChild? row27686Orientation.signs box27686_23_gram94_run0 0 0 1 10 (105745263104631) false = box27686_23_gram94_left := by decide +kernel

private def box27686_23_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram94_run0 0 0 1 10 (105745263104631) true).map Grid.toRows)
private def box27686_23_gram94_right : Option (Grid 12) := box27686_23_gram94_rightRows.map Grid.ofRows
private theorem box27686_23_gram94_right_eq : splitChild? row27686Orientation.signs box27686_23_gram94_run0 0 0 1 10 (105745263104631) true = box27686_23_gram94_right := by decide +kernel

private def box27686_23_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram94_left.bind (run row27686Orientation.signs 8 0x109491749783987387a1987187a3a341))).map Grid.toRows)
private def box27686_23_gram95_run0 : Option (Grid 12) := box27686_23_gram95_run0Rows.map Grid.ofRows
private theorem box27686_23_gram95_run0_eq : (box27686_23_gram94_left.bind (run row27686Orientation.signs 8 0x109491749783987387a1987187a3a341)) = box27686_23_gram95_run0 := by decide +kernel

private theorem box27686_23_gram95_run : box27686_23_gram94_left.bind (run row27686Orientation.signs 8 0x109491749783987387a1987187a3a341) = box27686_23_gram95_run0 :=
  box27686_23_gram95_run0_eq

def box27686_23_gram95 : Tree 12 := .close 8 0x109491749783987387a1987187a3a341
private theorem box27686_23_gram95_checked : box27686_23_gram95.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram94_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram95_run (by decide +kernel)

private def box27686_23_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram94_right.bind (run row27686Orientation.signs 18 0xa094a983987387a1a341a490981087a3a98380739871a051a341a041504187a3a471a341))).map Grid.toRows)
private def box27686_23_gram96_run0 : Option (Grid 12) := box27686_23_gram96_run0Rows.map Grid.ofRows
private theorem box27686_23_gram96_run0_eq : (box27686_23_gram94_right.bind (run row27686Orientation.signs 18 0xa094a983987387a1a341a490981087a3a98380739871a051a341a041504187a3a471a341)) = box27686_23_gram96_run0 := by decide +kernel

private theorem box27686_23_gram96_run : box27686_23_gram94_right.bind (run row27686Orientation.signs 18 0xa094a983987387a1a341a490981087a3a98380739871a051a341a041504187a3a471a341) = box27686_23_gram96_run0 :=
  box27686_23_gram96_run0_eq

def box27686_23_gram96 : Tree 12 := .close 18 0xa094a983987387a1a341a490981087a3a98380739871a051a341a041504187a3a471a341
private theorem box27686_23_gram96_checked : box27686_23_gram96.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram94_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram96_run (by decide +kernel)

def box27686_23_gram94 : Tree 12 := .split 3 0x917397407031 1 10 (105745263104631) box27686_23_gram95 box27686_23_gram96
private theorem box27686_23_gram94_checked : box27686_23_gram94.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram90_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram94_run box27686_23_gram94_left_eq box27686_23_gram94_right_eq box27686_23_gram95_checked box27686_23_gram96_checked

def box27686_23_gram90 : Tree 12 := .split 4 0x4031a47143719741 3 7 (-16666236474296) box27686_23_gram91 box27686_23_gram94
private theorem box27686_23_gram90_checked : box27686_23_gram90.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram86_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram90_run box27686_23_gram90_left_eq box27686_23_gram90_right_eq box27686_23_gram91_checked box27686_23_gram94_checked

def box27686_23_gram86 : Tree 12 := .split 4 0x437575a154a1a941 1 7 (-139556790374808) box27686_23_gram87 box27686_23_gram90
private theorem box27686_23_gram86_checked : box27686_23_gram86.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram82_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram86_run box27686_23_gram86_left_eq box27686_23_gram86_right_eq box27686_23_gram87_checked box27686_23_gram90_checked

def box27686_23_gram82 : Tree 12 := .split 0 0x0 1 10 (94359057447178) box27686_23_gram83 box27686_23_gram86
private theorem box27686_23_gram82_checked : box27686_23_gram82.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram81_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram82_run box27686_23_gram82_left_eq box27686_23_gram82_right_eq box27686_23_gram83_checked box27686_23_gram86_checked

private def box27686_23_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram81_right.bind (run row27686Orientation.signs 1 0x9173))).map Grid.toRows)
private def box27686_23_gram97_run0 : Option (Grid 12) := box27686_23_gram97_run0Rows.map Grid.ofRows
private theorem box27686_23_gram97_run0_eq : (box27686_23_gram81_right.bind (run row27686Orientation.signs 1 0x9173)) = box27686_23_gram97_run0 := by decide +kernel

private theorem box27686_23_gram97_run : box27686_23_gram81_right.bind (run row27686Orientation.signs 1 0x9173) = box27686_23_gram97_run0 :=
  box27686_23_gram97_run0_eq

private def box27686_23_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram97_run0 0 0 1 10 (94359057447178) false).map Grid.toRows)
private def box27686_23_gram97_left : Option (Grid 12) := box27686_23_gram97_leftRows.map Grid.ofRows
private theorem box27686_23_gram97_left_eq : splitChild? row27686Orientation.signs box27686_23_gram97_run0 0 0 1 10 (94359057447178) false = box27686_23_gram97_left := by decide +kernel

private def box27686_23_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram97_run0 0 0 1 10 (94359057447178) true).map Grid.toRows)
private def box27686_23_gram97_right : Option (Grid 12) := box27686_23_gram97_rightRows.map Grid.ofRows
private theorem box27686_23_gram97_right_eq : splitChild? row27686Orientation.signs box27686_23_gram97_run0 0 0 1 10 (94359057447178) true = box27686_23_gram97_right := by decide +kernel

private def box27686_23_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram97_left.bind (run row27686Orientation.signs 3 0x435154a1a471))).map Grid.toRows)
private def box27686_23_gram98_run0 : Option (Grid 12) := box27686_23_gram98_run0Rows.map Grid.ofRows
private theorem box27686_23_gram98_run0_eq : (box27686_23_gram97_left.bind (run row27686Orientation.signs 3 0x435154a1a471)) = box27686_23_gram98_run0 := by decide +kernel

private theorem box27686_23_gram98_run : box27686_23_gram97_left.bind (run row27686Orientation.signs 3 0x435154a1a471) = box27686_23_gram98_run0 :=
  box27686_23_gram98_run0_eq

private def box27686_23_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram98_run0 0 0 1 7 (-139556790374808) false).map Grid.toRows)
private def box27686_23_gram98_left : Option (Grid 12) := box27686_23_gram98_leftRows.map Grid.ofRows
private theorem box27686_23_gram98_left_eq : splitChild? row27686Orientation.signs box27686_23_gram98_run0 0 0 1 7 (-139556790374808) false = box27686_23_gram98_left := by decide +kernel

private def box27686_23_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram98_run0 0 0 1 7 (-139556790374808) true).map Grid.toRows)
private def box27686_23_gram98_right : Option (Grid 12) := box27686_23_gram98_rightRows.map Grid.ofRows
private theorem box27686_23_gram98_right_eq : splitChild? row27686Orientation.signs box27686_23_gram98_run0 0 0 1 7 (-139556790374808) true = box27686_23_gram98_right := by decide +kernel

private def box27686_23_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram98_left.bind (run row27686Orientation.signs 20 0xa094a983907398708073a3414031974087a3a07390734371a941a34143709740a471437197417031))).map Grid.toRows)
private def box27686_23_gram99_run0 : Option (Grid 12) := box27686_23_gram99_run0Rows.map Grid.ofRows
private theorem box27686_23_gram99_run0_eq : (box27686_23_gram98_left.bind (run row27686Orientation.signs 20 0xa094a983907398708073a3414031974087a3a07390734371a941a34143709740a471437197417031)) = box27686_23_gram99_run0 := by decide +kernel

private theorem box27686_23_gram99_run : box27686_23_gram98_left.bind (run row27686Orientation.signs 20 0xa094a983907398708073a3414031974087a3a07390734371a941a34143709740a471437197417031) = box27686_23_gram99_run0 :=
  box27686_23_gram99_run0_eq

def box27686_23_gram99 : Tree 12 := .close 20 0xa094a983907398708073a3414031974087a3a07390734371a941a34143709740a471437197417031
private theorem box27686_23_gram99_checked : box27686_23_gram99.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram98_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram99_run (by decide +kernel)

private def box27686_23_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram98_right.bind (run row27686Orientation.signs 14 0x81748490987084a78493807387a1974087a3a341a471437197417031))).map Grid.toRows)
private def box27686_23_gram100_run0 : Option (Grid 12) := box27686_23_gram100_run0Rows.map Grid.ofRows
private theorem box27686_23_gram100_run0_eq : (box27686_23_gram98_right.bind (run row27686Orientation.signs 14 0x81748490987084a78493807387a1974087a3a341a471437197417031)) = box27686_23_gram100_run0 := by decide +kernel

private theorem box27686_23_gram100_run : box27686_23_gram98_right.bind (run row27686Orientation.signs 14 0x81748490987084a78493807387a1974087a3a341a471437197417031) = box27686_23_gram100_run0 :=
  box27686_23_gram100_run0_eq

def box27686_23_gram100 : Tree 12 := .close 14 0x81748490987084a78493807387a1974087a3a341a471437197417031
private theorem box27686_23_gram100_checked : box27686_23_gram100.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram98_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram100_run (by decide +kernel)

def box27686_23_gram98 : Tree 12 := .split 3 0x435154a1a471 1 7 (-139556790374808) box27686_23_gram99 box27686_23_gram100
private theorem box27686_23_gram98_checked : box27686_23_gram98.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram97_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram98_run box27686_23_gram98_left_eq box27686_23_gram98_right_eq box27686_23_gram99_checked box27686_23_gram100_checked

private def box27686_23_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram97_right.bind (run row27686Orientation.signs 3 0x435154a1a941))).map Grid.toRows)
private def box27686_23_gram101_run0 : Option (Grid 12) := box27686_23_gram101_run0Rows.map Grid.ofRows
private theorem box27686_23_gram101_run0_eq : (box27686_23_gram97_right.bind (run row27686Orientation.signs 3 0x435154a1a941)) = box27686_23_gram101_run0 := by decide +kernel

private theorem box27686_23_gram101_run : box27686_23_gram97_right.bind (run row27686Orientation.signs 3 0x435154a1a941) = box27686_23_gram101_run0 :=
  box27686_23_gram101_run0_eq

private def box27686_23_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram101_run0 0 0 1 7 (-139556790374808) false).map Grid.toRows)
private def box27686_23_gram101_left : Option (Grid 12) := box27686_23_gram101_leftRows.map Grid.ofRows
private theorem box27686_23_gram101_left_eq : splitChild? row27686Orientation.signs box27686_23_gram101_run0 0 0 1 7 (-139556790374808) false = box27686_23_gram101_left := by decide +kernel

private def box27686_23_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram101_run0 0 0 1 7 (-139556790374808) true).map Grid.toRows)
private def box27686_23_gram101_right : Option (Grid 12) := box27686_23_gram101_rightRows.map Grid.ofRows
private theorem box27686_23_gram101_right_eq : splitChild? row27686Orientation.signs box27686_23_gram101_run0 0 0 1 7 (-139556790374808) true = box27686_23_gram101_right := by decide +kernel

private def box27686_23_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram101_left.bind (run row27686Orientation.signs 10 0x97409073974087a3a3414031a471437197417031))).map Grid.toRows)
private def box27686_23_gram102_run0 : Option (Grid 12) := box27686_23_gram102_run0Rows.map Grid.ofRows
private theorem box27686_23_gram102_run0_eq : (box27686_23_gram101_left.bind (run row27686Orientation.signs 10 0x97409073974087a3a3414031a471437197417031)) = box27686_23_gram102_run0 := by decide +kernel

private theorem box27686_23_gram102_run : box27686_23_gram101_left.bind (run row27686Orientation.signs 10 0x97409073974087a3a3414031a471437197417031) = box27686_23_gram102_run0 :=
  box27686_23_gram102_run0_eq

private def box27686_23_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram102_run0 0 0 3 7 (7006116209494) false).map Grid.toRows)
private def box27686_23_gram102_left : Option (Grid 12) := box27686_23_gram102_leftRows.map Grid.ofRows
private theorem box27686_23_gram102_left_eq : splitChild? row27686Orientation.signs box27686_23_gram102_run0 0 0 3 7 (7006116209494) false = box27686_23_gram102_left := by decide +kernel

private def box27686_23_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram102_run0 0 0 3 7 (7006116209494) true).map Grid.toRows)
private def box27686_23_gram102_right : Option (Grid 12) := box27686_23_gram102_rightRows.map Grid.ofRows
private theorem box27686_23_gram102_right_eq : splitChild? row27686Orientation.signs box27686_23_gram102_run0 0 0 3 7 (7006116209494) true = box27686_23_gram102_right := by decide +kernel

private def box27686_23_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram102_left.bind (run row27686Orientation.signs 9 0x73a88793987087a38073a34187a343717031))).map Grid.toRows)
private def box27686_23_gram103_run0 : Option (Grid 12) := box27686_23_gram103_run0Rows.map Grid.ofRows
private theorem box27686_23_gram103_run0_eq : (box27686_23_gram102_left.bind (run row27686Orientation.signs 9 0x73a88793987087a38073a34187a343717031)) = box27686_23_gram103_run0 := by decide +kernel

private theorem box27686_23_gram103_run : box27686_23_gram102_left.bind (run row27686Orientation.signs 9 0x73a88793987087a38073a34187a343717031) = box27686_23_gram103_run0 :=
  box27686_23_gram103_run0_eq

def box27686_23_gram103 : Tree 12 := .close 9 0x73a88793987087a38073a34187a343717031
private theorem box27686_23_gram103_checked : box27686_23_gram103.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram102_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram103_run (by decide +kernel)

private def box27686_23_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram102_right.bind (run row27686Orientation.signs 10 0x73a88793a3419870974087a39073807343717031))).map Grid.toRows)
private def box27686_23_gram104_run0 : Option (Grid 12) := box27686_23_gram104_run0Rows.map Grid.ofRows
private theorem box27686_23_gram104_run0_eq : (box27686_23_gram102_right.bind (run row27686Orientation.signs 10 0x73a88793a3419870974087a39073807343717031)) = box27686_23_gram104_run0 := by decide +kernel

private theorem box27686_23_gram104_run : box27686_23_gram102_right.bind (run row27686Orientation.signs 10 0x73a88793a3419870974087a39073807343717031) = box27686_23_gram104_run0 :=
  box27686_23_gram104_run0_eq

def box27686_23_gram104 : Tree 12 := .close 10 0x73a88793a3419870974087a39073807343717031
private theorem box27686_23_gram104_checked : box27686_23_gram104.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram102_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram104_run (by decide +kernel)

def box27686_23_gram102 : Tree 12 := .split 10 0x97409073974087a3a3414031a471437197417031 3 7 (7006116209494) box27686_23_gram103 box27686_23_gram104
private theorem box27686_23_gram102_checked : box27686_23_gram102.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram101_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram102_run box27686_23_gram102_left_eq box27686_23_gram102_right_eq box27686_23_gram103_checked box27686_23_gram104_checked

private def box27686_23_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram101_right.bind (run row27686Orientation.signs 3 0x75a1a4719741))).map Grid.toRows)
private def box27686_23_gram105_run0 : Option (Grid 12) := box27686_23_gram105_run0Rows.map Grid.ofRows
private theorem box27686_23_gram105_run0_eq : (box27686_23_gram101_right.bind (run row27686Orientation.signs 3 0x75a1a4719741)) = box27686_23_gram105_run0 := by decide +kernel

private theorem box27686_23_gram105_run : box27686_23_gram101_right.bind (run row27686Orientation.signs 3 0x75a1a4719741) = box27686_23_gram105_run0 :=
  box27686_23_gram105_run0_eq

private def box27686_23_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram105_run0 0 0 3 7 (7006116209494) false).map Grid.toRows)
private def box27686_23_gram105_left : Option (Grid 12) := box27686_23_gram105_leftRows.map Grid.ofRows
private theorem box27686_23_gram105_left_eq : splitChild? row27686Orientation.signs box27686_23_gram105_run0 0 0 3 7 (7006116209494) false = box27686_23_gram105_left := by decide +kernel

private def box27686_23_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram105_run0 0 0 3 7 (7006116209494) true).map Grid.toRows)
private def box27686_23_gram105_right : Option (Grid 12) := box27686_23_gram105_rightRows.map Grid.ofRows
private theorem box27686_23_gram105_right_eq : splitChild? row27686Orientation.signs box27686_23_gram105_run0 0 0 3 7 (7006116209494) true = box27686_23_gram105_right := by decide +kernel

private def box27686_23_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram105_left.bind (run row27686Orientation.signs 7 0x9073917340319740507343717031))).map Grid.toRows)
private def box27686_23_gram106_run0 : Option (Grid 12) := box27686_23_gram106_run0Rows.map Grid.ofRows
private theorem box27686_23_gram106_run0_eq : (box27686_23_gram105_left.bind (run row27686Orientation.signs 7 0x9073917340319740507343717031)) = box27686_23_gram106_run0 := by decide +kernel

private theorem box27686_23_gram106_run : box27686_23_gram105_left.bind (run row27686Orientation.signs 7 0x9073917340319740507343717031) = box27686_23_gram106_run0 :=
  box27686_23_gram106_run0_eq

private def box27686_23_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram106_run0 0 0 1 10 (105745263104631) false).map Grid.toRows)
private def box27686_23_gram106_left : Option (Grid 12) := box27686_23_gram106_leftRows.map Grid.ofRows
private theorem box27686_23_gram106_left_eq : splitChild? row27686Orientation.signs box27686_23_gram106_run0 0 0 1 10 (105745263104631) false = box27686_23_gram106_left := by decide +kernel

private def box27686_23_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram106_run0 0 0 1 10 (105745263104631) true).map Grid.toRows)
private def box27686_23_gram106_right : Option (Grid 12) := box27686_23_gram106_rightRows.map Grid.ofRows
private theorem box27686_23_gram106_right_eq : splitChild? row27686Orientation.signs box27686_23_gram106_run0 0 0 1 10 (105745263104631) true = box27686_23_gram106_right := by decide +kernel

private def box27686_23_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram106_left.bind (run row27686Orientation.signs 7 0x91749783987387a1987187a3a341))).map Grid.toRows)
private def box27686_23_gram107_run0 : Option (Grid 12) := box27686_23_gram107_run0Rows.map Grid.ofRows
private theorem box27686_23_gram107_run0_eq : (box27686_23_gram106_left.bind (run row27686Orientation.signs 7 0x91749783987387a1987187a3a341)) = box27686_23_gram107_run0 := by decide +kernel

private theorem box27686_23_gram107_run : box27686_23_gram106_left.bind (run row27686Orientation.signs 7 0x91749783987387a1987187a3a341) = box27686_23_gram107_run0 :=
  box27686_23_gram107_run0_eq

def box27686_23_gram107 : Tree 12 := .close 7 0x91749783987387a1987187a3a341
private theorem box27686_23_gram107_checked : box27686_23_gram107.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram106_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram107_run (by decide +kernel)

private def box27686_23_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram106_right.bind (run row27686Orientation.signs 23 0xa0949074a9839783987387a1a341a490a940984084a787a387938493a98380739871a341a04187a3a471a051a341))).map Grid.toRows)
private def box27686_23_gram108_run0 : Option (Grid 12) := box27686_23_gram108_run0Rows.map Grid.ofRows
private theorem box27686_23_gram108_run0_eq : (box27686_23_gram106_right.bind (run row27686Orientation.signs 23 0xa0949074a9839783987387a1a341a490a940984084a787a387938493a98380739871a341a04187a3a471a051a341)) = box27686_23_gram108_run0 := by decide +kernel

private theorem box27686_23_gram108_run : box27686_23_gram106_right.bind (run row27686Orientation.signs 23 0xa0949074a9839783987387a1a341a490a940984084a787a387938493a98380739871a341a04187a3a471a051a341) = box27686_23_gram108_run0 :=
  box27686_23_gram108_run0_eq

def box27686_23_gram108 : Tree 12 := .close 23 0xa0949074a9839783987387a1a341a490a940984084a787a387938493a98380739871a341a04187a3a471a051a341
private theorem box27686_23_gram108_checked : box27686_23_gram108.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram106_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram108_run (by decide +kernel)

def box27686_23_gram106 : Tree 12 := .split 7 0x9073917340319740507343717031 1 10 (105745263104631) box27686_23_gram107 box27686_23_gram108
private theorem box27686_23_gram106_checked : box27686_23_gram106.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram105_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram106_run box27686_23_gram106_left_eq box27686_23_gram106_right_eq box27686_23_gram107_checked box27686_23_gram108_checked

private def box27686_23_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram105_right.bind (run row27686Orientation.signs 10 0x907398708073974087a3a3414031507343717031))).map Grid.toRows)
private def box27686_23_gram109_run0 : Option (Grid 12) := box27686_23_gram109_run0Rows.map Grid.ofRows
private theorem box27686_23_gram109_run0_eq : (box27686_23_gram105_right.bind (run row27686Orientation.signs 10 0x907398708073974087a3a3414031507343717031)) = box27686_23_gram109_run0 := by decide +kernel

private theorem box27686_23_gram109_run : box27686_23_gram105_right.bind (run row27686Orientation.signs 10 0x907398708073974087a3a3414031507343717031) = box27686_23_gram109_run0 :=
  box27686_23_gram109_run0_eq

private def box27686_23_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram109_run0 0 0 1 10 (105745263104631) false).map Grid.toRows)
private def box27686_23_gram109_left : Option (Grid 12) := box27686_23_gram109_leftRows.map Grid.ofRows
private theorem box27686_23_gram109_left_eq : splitChild? row27686Orientation.signs box27686_23_gram109_run0 0 0 1 10 (105745263104631) false = box27686_23_gram109_left := by decide +kernel

private def box27686_23_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram109_run0 0 0 1 10 (105745263104631) true).map Grid.toRows)
private def box27686_23_gram109_right : Option (Grid 12) := box27686_23_gram109_rightRows.map Grid.ofRows
private theorem box27686_23_gram109_right_eq : splitChild? row27686Orientation.signs box27686_23_gram109_run0 0 0 1 10 (105745263104631) true = box27686_23_gram109_right := by decide +kernel

private def box27686_23_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram109_left.bind (run row27686Orientation.signs 11 0xa983a341a4909870a94087a3a983a073a471a051a341))).map Grid.toRows)
private def box27686_23_gram110_run0 : Option (Grid 12) := box27686_23_gram110_run0Rows.map Grid.ofRows
private theorem box27686_23_gram110_run0_eq : (box27686_23_gram109_left.bind (run row27686Orientation.signs 11 0xa983a341a4909870a94087a3a983a073a471a051a341)) = box27686_23_gram110_run0 := by decide +kernel

private theorem box27686_23_gram110_run : box27686_23_gram109_left.bind (run row27686Orientation.signs 11 0xa983a341a4909870a94087a3a983a073a471a051a341) = box27686_23_gram110_run0 :=
  box27686_23_gram110_run0_eq

def box27686_23_gram110 : Tree 12 := .close 11 0xa983a341a4909870a94087a3a983a073a471a051a341
private theorem box27686_23_gram110_checked : box27686_23_gram110.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram109_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram110_run (by decide +kernel)

private def box27686_23_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram109_right.bind (run row27686Orientation.signs 8 0xa094a9839873a073987087a3a471a341))).map Grid.toRows)
private def box27686_23_gram111_run0 : Option (Grid 12) := box27686_23_gram111_run0Rows.map Grid.ofRows
private theorem box27686_23_gram111_run0_eq : (box27686_23_gram109_right.bind (run row27686Orientation.signs 8 0xa094a9839873a073987087a3a471a341)) = box27686_23_gram111_run0 := by decide +kernel

private theorem box27686_23_gram111_run : box27686_23_gram109_right.bind (run row27686Orientation.signs 8 0xa094a9839873a073987087a3a471a341) = box27686_23_gram111_run0 :=
  box27686_23_gram111_run0_eq

def box27686_23_gram111 : Tree 12 := .close 8 0xa094a9839873a073987087a3a471a341
private theorem box27686_23_gram111_checked : box27686_23_gram111.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram109_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram111_run (by decide +kernel)

def box27686_23_gram109 : Tree 12 := .split 10 0x907398708073974087a3a3414031507343717031 1 10 (105745263104631) box27686_23_gram110 box27686_23_gram111
private theorem box27686_23_gram109_checked : box27686_23_gram109.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram105_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram109_run box27686_23_gram109_left_eq box27686_23_gram109_right_eq box27686_23_gram110_checked box27686_23_gram111_checked

def box27686_23_gram105 : Tree 12 := .split 3 0x75a1a4719741 3 7 (7006116209494) box27686_23_gram106 box27686_23_gram109
private theorem box27686_23_gram105_checked : box27686_23_gram105.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram101_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram105_run box27686_23_gram105_left_eq box27686_23_gram105_right_eq box27686_23_gram106_checked box27686_23_gram109_checked

def box27686_23_gram101 : Tree 12 := .split 3 0x435154a1a941 1 7 (-139556790374808) box27686_23_gram102 box27686_23_gram105
private theorem box27686_23_gram101_checked : box27686_23_gram101.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram97_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram101_run box27686_23_gram101_left_eq box27686_23_gram101_right_eq box27686_23_gram102_checked box27686_23_gram105_checked

def box27686_23_gram97 : Tree 12 := .split 1 0x9173 1 10 (94359057447178) box27686_23_gram98 box27686_23_gram101
private theorem box27686_23_gram97_checked : box27686_23_gram97.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram81_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram97_run box27686_23_gram97_left_eq box27686_23_gram97_right_eq box27686_23_gram98_checked box27686_23_gram101_checked

def box27686_23_gram81 : Tree 12 := .split 1 0xa471 3 7 (-4830060132401) box27686_23_gram82 box27686_23_gram97
private theorem box27686_23_gram81_checked : box27686_23_gram81.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram79_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram81_run box27686_23_gram81_left_eq box27686_23_gram81_right_eq box27686_23_gram82_checked box27686_23_gram97_checked

def box27686_23_gram79 : Tree 12 := .split 0 0x0 1 7 (-161982111987531) box27686_23_gram80 box27686_23_gram81
private theorem box27686_23_gram79_checked : box27686_23_gram79.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram57_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram79_run box27686_23_gram79_left_eq box27686_23_gram79_right_eq box27686_23_gram80_checked box27686_23_gram81_checked

def box27686_23_gram57 : Tree 12 := .split 0 0x0 1 10 (71586646132273) box27686_23_gram58 box27686_23_gram79
private theorem box27686_23_gram57_checked : box27686_23_gram57.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram29_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram57_run box27686_23_gram57_left_eq box27686_23_gram57_right_eq box27686_23_gram58_checked box27686_23_gram79_checked

def box27686_23_gram29 : Tree 12 := .split 0 0x0 3 7 (-28502412816191) box27686_23_gram30 box27686_23_gram57
theorem box27686_23_gram29_checked : box27686_23_gram29.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram28_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram29_run box27686_23_gram29_left_eq box27686_23_gram29_right_eq box27686_23_gram30_checked box27686_23_gram57_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
