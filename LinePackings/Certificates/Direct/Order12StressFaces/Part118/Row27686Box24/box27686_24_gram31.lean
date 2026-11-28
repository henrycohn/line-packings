module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box24.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box24.Bounds

/-! # Gram checks for row 27686 on coherence interval 24

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_24_gram31_run : box27686_24_gram30_left.bind (run row27686Orientation.signs 0 0x0) = box27686_24_gram30_left :=
  run_from_zero row27686Orientation.signs 0 box27686_24_gram30_left

private def box27686_24_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram30_left 0 0 3 7 (-28022941223190) false).map Grid.toRows)
private def box27686_24_gram31_left : Option (Grid 12) := box27686_24_gram31_leftRows.map Grid.ofRows
private theorem box27686_24_gram31_left_eq : splitChild? row27686Orientation.signs box27686_24_gram30_left 0 0 3 7 (-28022941223190) false = box27686_24_gram31_left := by decide +kernel

private def box27686_24_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram30_left 0 0 3 7 (-28022941223190) true).map Grid.toRows)
private def box27686_24_gram31_right : Option (Grid 12) := box27686_24_gram31_rightRows.map Grid.ofRows
private theorem box27686_24_gram31_right_eq : splitChild? row27686Orientation.signs box27686_24_gram30_left 0 0 3 7 (-28022941223190) true = box27686_24_gram31_right := by decide +kernel

private theorem box27686_24_gram32_run : box27686_24_gram31_left.bind (run row27686Orientation.signs 0 0x0) = box27686_24_gram31_left :=
  run_from_zero row27686Orientation.signs 0 box27686_24_gram31_left

private def box27686_24_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram31_left 0 0 1 7 (-162951414352495) false).map Grid.toRows)
private def box27686_24_gram32_left : Option (Grid 12) := box27686_24_gram32_leftRows.map Grid.ofRows
private theorem box27686_24_gram32_left_eq : splitChild? row27686Orientation.signs box27686_24_gram31_left 0 0 1 7 (-162951414352495) false = box27686_24_gram32_left := by decide +kernel

private def box27686_24_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram31_left 0 0 1 7 (-162951414352495) true).map Grid.toRows)
private def box27686_24_gram32_right : Option (Grid 12) := box27686_24_gram32_rightRows.map Grid.ofRows
private theorem box27686_24_gram32_right_eq : splitChild? row27686Orientation.signs box27686_24_gram31_left 0 0 1 7 (-162951414352495) true = box27686_24_gram32_right := by decide +kernel

private def box27686_24_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram32_left.bind (run row27686Orientation.signs 4 0x4391917497407031))).map Grid.toRows)
private def box27686_24_gram33_run0 : Option (Grid 12) := box27686_24_gram33_run0Rows.map Grid.ofRows
private theorem box27686_24_gram33_run0_eq : (box27686_24_gram32_left.bind (run row27686Orientation.signs 4 0x4391917497407031)) = box27686_24_gram33_run0 := by decide +kernel

private theorem box27686_24_gram33_run : box27686_24_gram32_left.bind (run row27686Orientation.signs 4 0x4391917497407031) = box27686_24_gram33_run0 :=
  box27686_24_gram33_run0_eq

private def box27686_24_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram33_run0 0 0 1 10 (72042579107136) false).map Grid.toRows)
private def box27686_24_gram33_left : Option (Grid 12) := box27686_24_gram33_leftRows.map Grid.ofRows
private theorem box27686_24_gram33_left_eq : splitChild? row27686Orientation.signs box27686_24_gram33_run0 0 0 1 10 (72042579107136) false = box27686_24_gram33_left := by decide +kernel

private def box27686_24_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram33_run0 0 0 1 10 (72042579107136) true).map Grid.toRows)
private def box27686_24_gram33_right : Option (Grid 12) := box27686_24_gram33_rightRows.map Grid.ofRows
private theorem box27686_24_gram33_right_eq : splitChild? row27686Orientation.signs box27686_24_gram33_run0 0 0 1 10 (72042579107136) true = box27686_24_gram33_right := by decide +kernel

private def box27686_24_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram33_left.bind (run row27686Orientation.signs 2 0x517275a1))).map Grid.toRows)
private def box27686_24_gram34_run0 : Option (Grid 12) := box27686_24_gram34_run0Rows.map Grid.ofRows
private theorem box27686_24_gram34_run0_eq : (box27686_24_gram33_left.bind (run row27686Orientation.signs 2 0x517275a1)) = box27686_24_gram34_run0 := by decide +kernel

private theorem box27686_24_gram34_run : box27686_24_gram33_left.bind (run row27686Orientation.signs 2 0x517275a1) = box27686_24_gram34_run0 :=
  box27686_24_gram34_run0_eq

def box27686_24_gram34 : Tree 12 := .close 2 0x517275a1
private theorem box27686_24_gram34_checked : box27686_24_gram34.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram33_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram34_run (by decide +kernel)

private def box27686_24_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram33_right.bind (run row27686Orientation.signs 1 0xa974))).map Grid.toRows)
private def box27686_24_gram35_run0 : Option (Grid 12) := box27686_24_gram35_run0Rows.map Grid.ofRows
private theorem box27686_24_gram35_run0_eq : (box27686_24_gram33_right.bind (run row27686Orientation.signs 1 0xa974)) = box27686_24_gram35_run0 := by decide +kernel

private theorem box27686_24_gram35_run : box27686_24_gram33_right.bind (run row27686Orientation.signs 1 0xa974) = box27686_24_gram35_run0 :=
  box27686_24_gram35_run0_eq

private def box27686_24_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram35_run0 0 0 3 7 (-51665818543026) false).map Grid.toRows)
private def box27686_24_gram35_left : Option (Grid 12) := box27686_24_gram35_leftRows.map Grid.ofRows
private theorem box27686_24_gram35_left_eq : splitChild? row27686Orientation.signs box27686_24_gram35_run0 0 0 3 7 (-51665818543026) false = box27686_24_gram35_left := by decide +kernel

private def box27686_24_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram35_run0 0 0 3 7 (-51665818543026) true).map Grid.toRows)
private def box27686_24_gram35_right : Option (Grid 12) := box27686_24_gram35_rightRows.map Grid.ofRows
private theorem box27686_24_gram35_right_eq : splitChild? row27686Orientation.signs box27686_24_gram35_run0 0 0 3 7 (-51665818543026) true = box27686_24_gram35_right := by decide +kernel

private def box27686_24_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram35_left.bind (run row27686Orientation.signs 12 0x73a88793a341734198319173437097407130a47170317130))).map Grid.toRows)
private def box27686_24_gram36_run0 : Option (Grid 12) := box27686_24_gram36_run0Rows.map Grid.ofRows
private theorem box27686_24_gram36_run0_eq : (box27686_24_gram35_left.bind (run row27686Orientation.signs 12 0x73a88793a341734198319173437097407130a47170317130)) = box27686_24_gram36_run0 := by decide +kernel

private theorem box27686_24_gram36_run : box27686_24_gram35_left.bind (run row27686Orientation.signs 12 0x73a88793a341734198319173437097407130a47170317130) = box27686_24_gram36_run0 :=
  box27686_24_gram36_run0_eq

def box27686_24_gram36 : Tree 12 := .close 12 0x73a88793a341734198319173437097407130a47170317130
private theorem box27686_24_gram36_checked : box27686_24_gram36.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram35_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram36_run (by decide +kernel)

private def box27686_24_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram35_right.bind (run row27686Orientation.signs 14 0x8091a041974091739073a47140314371a07170319740713070317130))).map Grid.toRows)
private def box27686_24_gram37_run0 : Option (Grid 12) := box27686_24_gram37_run0Rows.map Grid.ofRows
private theorem box27686_24_gram37_run0_eq : (box27686_24_gram35_right.bind (run row27686Orientation.signs 14 0x8091a041974091739073a47140314371a07170319740713070317130)) = box27686_24_gram37_run0 := by decide +kernel

private theorem box27686_24_gram37_run : box27686_24_gram35_right.bind (run row27686Orientation.signs 14 0x8091a041974091739073a47140314371a07170319740713070317130) = box27686_24_gram37_run0 :=
  box27686_24_gram37_run0_eq

private def box27686_24_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram37_run0 0 0 1 10 (94769787918475) false).map Grid.toRows)
private def box27686_24_gram37_left : Option (Grid 12) := box27686_24_gram37_leftRows.map Grid.ofRows
private theorem box27686_24_gram37_left_eq : splitChild? row27686Orientation.signs box27686_24_gram37_run0 0 0 1 10 (94769787918475) false = box27686_24_gram37_left := by decide +kernel

private def box27686_24_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram37_run0 0 0 1 10 (94769787918475) true).map Grid.toRows)
private def box27686_24_gram37_right : Option (Grid 12) := box27686_24_gram37_rightRows.map Grid.ofRows
private theorem box27686_24_gram37_right_eq : splitChild? row27686Orientation.signs box27686_24_gram37_run0 0 0 1 10 (94769787918475) true = box27686_24_gram37_right := by decide +kernel

private def box27686_24_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram37_left.bind (run row27686Orientation.signs 9 0xa983a341a970987087a380a3a471a071a341))).map Grid.toRows)
private def box27686_24_gram38_run0 : Option (Grid 12) := box27686_24_gram38_run0Rows.map Grid.ofRows
private theorem box27686_24_gram38_run0_eq : (box27686_24_gram37_left.bind (run row27686Orientation.signs 9 0xa983a341a970987087a380a3a471a071a341)) = box27686_24_gram38_run0 := by decide +kernel

private theorem box27686_24_gram38_run : box27686_24_gram37_left.bind (run row27686Orientation.signs 9 0xa983a341a970987087a380a3a471a071a341) = box27686_24_gram38_run0 :=
  box27686_24_gram38_run0_eq

def box27686_24_gram38 : Tree 12 := .close 9 0xa983a341a970987087a380a3a471a071a341
private theorem box27686_24_gram38_checked : box27686_24_gram38.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram37_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram38_run (by decide +kernel)

private def box27686_24_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram37_right.bind (run row27686Orientation.signs 11 0xa09790a4a094a983a341987087a380a3a471a341a041))).map Grid.toRows)
private def box27686_24_gram39_run0 : Option (Grid 12) := box27686_24_gram39_run0Rows.map Grid.ofRows
private theorem box27686_24_gram39_run0_eq : (box27686_24_gram37_right.bind (run row27686Orientation.signs 11 0xa09790a4a094a983a341987087a380a3a471a341a041)) = box27686_24_gram39_run0 := by decide +kernel

private theorem box27686_24_gram39_run : box27686_24_gram37_right.bind (run row27686Orientation.signs 11 0xa09790a4a094a983a341987087a380a3a471a341a041) = box27686_24_gram39_run0 :=
  box27686_24_gram39_run0_eq

def box27686_24_gram39 : Tree 12 := .close 11 0xa09790a4a094a983a341987087a380a3a471a341a041
private theorem box27686_24_gram39_checked : box27686_24_gram39.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram37_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram39_run (by decide +kernel)

def box27686_24_gram37 : Tree 12 := .split 14 0x8091a041974091739073a47140314371a07170319740713070317130 1 10 (94769787918475) box27686_24_gram38 box27686_24_gram39
private theorem box27686_24_gram37_checked : box27686_24_gram37.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram35_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram37_run box27686_24_gram37_left_eq box27686_24_gram37_right_eq box27686_24_gram38_checked box27686_24_gram39_checked

def box27686_24_gram35 : Tree 12 := .split 1 0xa974 3 7 (-51665818543026) box27686_24_gram36 box27686_24_gram37
private theorem box27686_24_gram35_checked : box27686_24_gram35.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram33_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram35_run box27686_24_gram35_left_eq box27686_24_gram35_right_eq box27686_24_gram36_checked box27686_24_gram37_checked

def box27686_24_gram33 : Tree 12 := .split 4 0x4391917497407031 1 10 (72042579107136) box27686_24_gram34 box27686_24_gram35
private theorem box27686_24_gram33_checked : box27686_24_gram33.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram32_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram33_run box27686_24_gram33_left_eq box27686_24_gram33_right_eq box27686_24_gram34_checked box27686_24_gram35_checked

private theorem box27686_24_gram40_run : box27686_24_gram32_right.bind (run row27686Orientation.signs 0 0x0) = box27686_24_gram32_right :=
  run_from_zero row27686Orientation.signs 0 box27686_24_gram32_right

private def box27686_24_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram32_right 0 0 1 10 (72042579107136) false).map Grid.toRows)
private def box27686_24_gram40_left : Option (Grid 12) := box27686_24_gram40_leftRows.map Grid.ofRows
private theorem box27686_24_gram40_left_eq : splitChild? row27686Orientation.signs box27686_24_gram32_right 0 0 1 10 (72042579107136) false = box27686_24_gram40_left := by decide +kernel

private def box27686_24_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram32_right 0 0 1 10 (72042579107136) true).map Grid.toRows)
private def box27686_24_gram40_right : Option (Grid 12) := box27686_24_gram40_rightRows.map Grid.ofRows
private theorem box27686_24_gram40_right_eq : splitChild? row27686Orientation.signs box27686_24_gram32_right 0 0 1 10 (72042579107136) true = box27686_24_gram40_right := by decide +kernel

private theorem box27686_24_gram41_run : box27686_24_gram40_left.bind (run row27686Orientation.signs 0 0x0) = box27686_24_gram40_left :=
  run_from_zero row27686Orientation.signs 0 box27686_24_gram40_left

private def box27686_24_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram40_left 0 0 3 7 (-51665818543026) false).map Grid.toRows)
private def box27686_24_gram41_left : Option (Grid 12) := box27686_24_gram41_leftRows.map Grid.ofRows
private theorem box27686_24_gram41_left_eq : splitChild? row27686Orientation.signs box27686_24_gram40_left 0 0 3 7 (-51665818543026) false = box27686_24_gram41_left := by decide +kernel

private def box27686_24_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram40_left 0 0 3 7 (-51665818543026) true).map Grid.toRows)
private def box27686_24_gram41_right : Option (Grid 12) := box27686_24_gram41_rightRows.map Grid.ofRows
private theorem box27686_24_gram41_right_eq : splitChild? row27686Orientation.signs box27686_24_gram40_left 0 0 3 7 (-51665818543026) true = box27686_24_gram41_right := by decide +kernel

private theorem box27686_24_gram42_run : box27686_24_gram41_left.bind (run row27686Orientation.signs 0 0x0) = box27686_24_gram41_left :=
  run_from_zero row27686Orientation.signs 0 box27686_24_gram41_left

private def box27686_24_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram41_left 0 0 1 7 (-140224205541156) false).map Grid.toRows)
private def box27686_24_gram42_left : Option (Grid 12) := box27686_24_gram42_leftRows.map Grid.ofRows
private theorem box27686_24_gram42_left_eq : splitChild? row27686Orientation.signs box27686_24_gram41_left 0 0 1 7 (-140224205541156) false = box27686_24_gram42_left := by decide +kernel

private def box27686_24_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram41_left 0 0 1 7 (-140224205541156) true).map Grid.toRows)
private def box27686_24_gram42_right : Option (Grid 12) := box27686_24_gram42_rightRows.map Grid.ofRows
private theorem box27686_24_gram42_right_eq : splitChild? row27686Orientation.signs box27686_24_gram41_left 0 0 1 7 (-140224205541156) true = box27686_24_gram42_right := by decide +kernel

private def box27686_24_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram42_left.bind (run row27686Orientation.signs 4 0x4173437143a7a471))).map Grid.toRows)
private def box27686_24_gram43_run0 : Option (Grid 12) := box27686_24_gram43_run0Rows.map Grid.ofRows
private theorem box27686_24_gram43_run0_eq : (box27686_24_gram42_left.bind (run row27686Orientation.signs 4 0x4173437143a7a471)) = box27686_24_gram43_run0 := by decide +kernel

private theorem box27686_24_gram43_run : box27686_24_gram42_left.bind (run row27686Orientation.signs 4 0x4173437143a7a471) = box27686_24_gram43_run0 :=
  box27686_24_gram43_run0_eq

def box27686_24_gram43 : Tree 12 := .close 4 0x4173437143a7a471
private theorem box27686_24_gram43_checked : box27686_24_gram43.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram42_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram43_run (by decide +kernel)

private def box27686_24_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram42_right.bind (run row27686Orientation.signs 5 0x7143437143a7a471a371))).map Grid.toRows)
private def box27686_24_gram44_run0 : Option (Grid 12) := box27686_24_gram44_run0Rows.map Grid.ofRows
private theorem box27686_24_gram44_run0_eq : (box27686_24_gram42_right.bind (run row27686Orientation.signs 5 0x7143437143a7a471a371)) = box27686_24_gram44_run0 := by decide +kernel

private theorem box27686_24_gram44_run : box27686_24_gram42_right.bind (run row27686Orientation.signs 5 0x7143437143a7a471a371) = box27686_24_gram44_run0 :=
  box27686_24_gram44_run0_eq

def box27686_24_gram44 : Tree 12 := .close 5 0x7143437143a7a471a371
private theorem box27686_24_gram44_checked : box27686_24_gram44.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram42_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram44_run (by decide +kernel)

def box27686_24_gram42 : Tree 12 := .split 0 0x0 1 7 (-140224205541156) box27686_24_gram43 box27686_24_gram44
private theorem box27686_24_gram42_checked : box27686_24_gram42.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram41_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram42_run box27686_24_gram42_left_eq box27686_24_gram42_right_eq box27686_24_gram43_checked box27686_24_gram44_checked

private theorem box27686_24_gram45_run : box27686_24_gram41_right.bind (run row27686Orientation.signs 0 0x0) = box27686_24_gram41_right :=
  run_from_zero row27686Orientation.signs 0 box27686_24_gram41_right

private def box27686_24_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram41_right 0 0 1 7 (-140224205541156) false).map Grid.toRows)
private def box27686_24_gram45_left : Option (Grid 12) := box27686_24_gram45_leftRows.map Grid.ofRows
private theorem box27686_24_gram45_left_eq : splitChild? row27686Orientation.signs box27686_24_gram41_right 0 0 1 7 (-140224205541156) false = box27686_24_gram45_left := by decide +kernel

private def box27686_24_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram41_right 0 0 1 7 (-140224205541156) true).map Grid.toRows)
private def box27686_24_gram45_right : Option (Grid 12) := box27686_24_gram45_rightRows.map Grid.ofRows
private theorem box27686_24_gram45_right_eq : splitChild? row27686Orientation.signs box27686_24_gram41_right 0 0 1 7 (-140224205541156) true = box27686_24_gram45_right := by decide +kernel

private def box27686_24_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram45_left.bind (run row27686Orientation.signs 12 0x73a8879373a88793a3414391983191739740a47197417031))).map Grid.toRows)
private def box27686_24_gram46_run0 : Option (Grid 12) := box27686_24_gram46_run0Rows.map Grid.ofRows
private theorem box27686_24_gram46_run0_eq : (box27686_24_gram45_left.bind (run row27686Orientation.signs 12 0x73a8879373a88793a3414391983191739740a47197417031)) = box27686_24_gram46_run0 := by decide +kernel

private theorem box27686_24_gram46_run : box27686_24_gram45_left.bind (run row27686Orientation.signs 12 0x73a8879373a88793a3414391983191739740a47197417031) = box27686_24_gram46_run0 :=
  box27686_24_gram46_run0_eq

def box27686_24_gram46 : Tree 12 := .close 12 0x73a8879373a88793a3414391983191739740a47197417031
private theorem box27686_24_gram46_checked : box27686_24_gram46.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram45_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram46_run (by decide +kernel)

private def box27686_24_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram45_right.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_24_gram47_run0 : Option (Grid 12) := box27686_24_gram47_run0Rows.map Grid.ofRows
private theorem box27686_24_gram47_run0_eq : (box27686_24_gram45_right.bind (run row27686Orientation.signs 1 0x7031)) = box27686_24_gram47_run0 := by decide +kernel

private theorem box27686_24_gram47_run : box27686_24_gram45_right.bind (run row27686Orientation.signs 1 0x7031) = box27686_24_gram47_run0 :=
  box27686_24_gram47_run0_eq

private def box27686_24_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram47_run0 0 0 1 10 (49315370295797) false).map Grid.toRows)
private def box27686_24_gram47_left : Option (Grid 12) := box27686_24_gram47_leftRows.map Grid.ofRows
private theorem box27686_24_gram47_left_eq : splitChild? row27686Orientation.signs box27686_24_gram47_run0 0 0 1 10 (49315370295797) false = box27686_24_gram47_left := by decide +kernel

private def box27686_24_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram47_run0 0 0 1 10 (49315370295797) true).map Grid.toRows)
private def box27686_24_gram47_right : Option (Grid 12) := box27686_24_gram47_rightRows.map Grid.ofRows
private theorem box27686_24_gram47_right_eq : splitChild? row27686Orientation.signs box27686_24_gram47_run0 0 0 1 10 (49315370295797) true = box27686_24_gram47_right := by decide +kernel

private def box27686_24_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram47_left.bind (run row27686Orientation.signs 22 0x987387a198409740843087a380a38493a08380919741a3417341a0419831403191434371437575a154a1a471))).map Grid.toRows)
private def box27686_24_gram48_run0 : Option (Grid 12) := box27686_24_gram48_run0Rows.map Grid.ofRows
private theorem box27686_24_gram48_run0_eq : (box27686_24_gram47_left.bind (run row27686Orientation.signs 22 0x987387a198409740843087a380a38493a08380919741a3417341a0419831403191434371437575a154a1a471)) = box27686_24_gram48_run0 := by decide +kernel

private theorem box27686_24_gram48_run : box27686_24_gram47_left.bind (run row27686Orientation.signs 22 0x987387a198409740843087a380a38493a08380919741a3417341a0419831403191434371437575a154a1a471) = box27686_24_gram48_run0 :=
  box27686_24_gram48_run0_eq

def box27686_24_gram48 : Tree 12 := .close 22 0x987387a198409740843087a380a38493a08380919741a3417341a0419831403191434371437575a154a1a471
private theorem box27686_24_gram48_checked : box27686_24_gram48.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram47_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram48_run (by decide +kernel)

private def box27686_24_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram47_right.bind (run row27686Orientation.signs 19 0x987387a19740981087a380a3a08380919741a3417341a041403191434371437575a154a1a471))).map Grid.toRows)
private def box27686_24_gram49_run0 : Option (Grid 12) := box27686_24_gram49_run0Rows.map Grid.ofRows
private theorem box27686_24_gram49_run0_eq : (box27686_24_gram47_right.bind (run row27686Orientation.signs 19 0x987387a19740981087a380a3a08380919741a3417341a041403191434371437575a154a1a471)) = box27686_24_gram49_run0 := by decide +kernel

private theorem box27686_24_gram49_run : box27686_24_gram47_right.bind (run row27686Orientation.signs 19 0x987387a19740981087a380a3a08380919741a3417341a041403191434371437575a154a1a471) = box27686_24_gram49_run0 :=
  box27686_24_gram49_run0_eq

def box27686_24_gram49 : Tree 12 := .close 19 0x987387a19740981087a380a3a08380919741a3417341a041403191434371437575a154a1a471
private theorem box27686_24_gram49_checked : box27686_24_gram49.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram47_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram49_run (by decide +kernel)

def box27686_24_gram47 : Tree 12 := .split 1 0x7031 1 10 (49315370295797) box27686_24_gram48 box27686_24_gram49
private theorem box27686_24_gram47_checked : box27686_24_gram47.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram45_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram47_run box27686_24_gram47_left_eq box27686_24_gram47_right_eq box27686_24_gram48_checked box27686_24_gram49_checked

def box27686_24_gram45 : Tree 12 := .split 0 0x0 1 7 (-140224205541156) box27686_24_gram46 box27686_24_gram47
private theorem box27686_24_gram45_checked : box27686_24_gram45.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram41_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram45_run box27686_24_gram45_left_eq box27686_24_gram45_right_eq box27686_24_gram46_checked box27686_24_gram47_checked

def box27686_24_gram41 : Tree 12 := .split 0 0x0 3 7 (-51665818543026) box27686_24_gram42 box27686_24_gram45
private theorem box27686_24_gram41_checked : box27686_24_gram41.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram40_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram41_run box27686_24_gram41_left_eq box27686_24_gram41_right_eq box27686_24_gram42_checked box27686_24_gram45_checked

private theorem box27686_24_gram50_run : box27686_24_gram40_right.bind (run row27686Orientation.signs 0 0x0) = box27686_24_gram40_right :=
  run_from_zero row27686Orientation.signs 0 box27686_24_gram40_right

private def box27686_24_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram40_right 0 0 3 7 (-51665818543026) false).map Grid.toRows)
private def box27686_24_gram50_left : Option (Grid 12) := box27686_24_gram50_leftRows.map Grid.ofRows
private theorem box27686_24_gram50_left_eq : splitChild? row27686Orientation.signs box27686_24_gram40_right 0 0 3 7 (-51665818543026) false = box27686_24_gram50_left := by decide +kernel

private def box27686_24_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram40_right 0 0 3 7 (-51665818543026) true).map Grid.toRows)
private def box27686_24_gram50_right : Option (Grid 12) := box27686_24_gram50_rightRows.map Grid.ofRows
private theorem box27686_24_gram50_right_eq : splitChild? row27686Orientation.signs box27686_24_gram40_right 0 0 3 7 (-51665818543026) true = box27686_24_gram50_right := by decide +kernel

private theorem box27686_24_gram51_run : box27686_24_gram50_left.bind (run row27686Orientation.signs 0 0x0) = box27686_24_gram50_left :=
  run_from_zero row27686Orientation.signs 0 box27686_24_gram50_left

private def box27686_24_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram50_left 0 0 1 7 (-140224205541156) false).map Grid.toRows)
private def box27686_24_gram51_left : Option (Grid 12) := box27686_24_gram51_leftRows.map Grid.ofRows
private theorem box27686_24_gram51_left_eq : splitChild? row27686Orientation.signs box27686_24_gram50_left 0 0 1 7 (-140224205541156) false = box27686_24_gram51_left := by decide +kernel

private def box27686_24_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram50_left 0 0 1 7 (-140224205541156) true).map Grid.toRows)
private def box27686_24_gram51_right : Option (Grid 12) := box27686_24_gram51_rightRows.map Grid.ofRows
private theorem box27686_24_gram51_right_eq : splitChild? row27686Orientation.signs box27686_24_gram50_left 0 0 1 7 (-140224205541156) true = box27686_24_gram51_right := by decide +kernel

private def box27686_24_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram51_left.bind (run row27686Orientation.signs 5 0x41734371734143a7a471))).map Grid.toRows)
private def box27686_24_gram52_run0 : Option (Grid 12) := box27686_24_gram52_run0Rows.map Grid.ofRows
private theorem box27686_24_gram52_run0_eq : (box27686_24_gram51_left.bind (run row27686Orientation.signs 5 0x41734371734143a7a471)) = box27686_24_gram52_run0 := by decide +kernel

private theorem box27686_24_gram52_run : box27686_24_gram51_left.bind (run row27686Orientation.signs 5 0x41734371734143a7a471) = box27686_24_gram52_run0 :=
  box27686_24_gram52_run0_eq

def box27686_24_gram52 : Tree 12 := .close 5 0x41734371734143a7a471
private theorem box27686_24_gram52_checked : box27686_24_gram52.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram51_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram52_run (by decide +kernel)

private def box27686_24_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram51_right.bind (run row27686Orientation.signs 6 0x71434371437575a154a1a471))).map Grid.toRows)
private def box27686_24_gram53_run0 : Option (Grid 12) := box27686_24_gram53_run0Rows.map Grid.ofRows
private theorem box27686_24_gram53_run0_eq : (box27686_24_gram51_right.bind (run row27686Orientation.signs 6 0x71434371437575a154a1a471)) = box27686_24_gram53_run0 := by decide +kernel

private theorem box27686_24_gram53_run : box27686_24_gram51_right.bind (run row27686Orientation.signs 6 0x71434371437575a154a1a471) = box27686_24_gram53_run0 :=
  box27686_24_gram53_run0_eq

def box27686_24_gram53 : Tree 12 := .close 6 0x71434371437575a154a1a471
private theorem box27686_24_gram53_checked : box27686_24_gram53.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram51_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram53_run (by decide +kernel)

def box27686_24_gram51 : Tree 12 := .split 0 0x0 1 7 (-140224205541156) box27686_24_gram52 box27686_24_gram53
private theorem box27686_24_gram51_checked : box27686_24_gram51.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram50_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram51_run box27686_24_gram51_left_eq box27686_24_gram51_right_eq box27686_24_gram52_checked box27686_24_gram53_checked

private theorem box27686_24_gram54_run : box27686_24_gram50_right.bind (run row27686Orientation.signs 0 0x0) = box27686_24_gram50_right :=
  run_from_zero row27686Orientation.signs 0 box27686_24_gram50_right

private def box27686_24_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram50_right 0 0 1 7 (-140224205541156) false).map Grid.toRows)
private def box27686_24_gram54_left : Option (Grid 12) := box27686_24_gram54_leftRows.map Grid.ofRows
private theorem box27686_24_gram54_left_eq : splitChild? row27686Orientation.signs box27686_24_gram50_right 0 0 1 7 (-140224205541156) false = box27686_24_gram54_left := by decide +kernel

private def box27686_24_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram50_right 0 0 1 7 (-140224205541156) true).map Grid.toRows)
private def box27686_24_gram54_right : Option (Grid 12) := box27686_24_gram54_rightRows.map Grid.ofRows
private theorem box27686_24_gram54_right_eq : splitChild? row27686Orientation.signs box27686_24_gram50_right 0 0 1 7 (-140224205541156) true = box27686_24_gram54_right := by decide +kernel

private def box27686_24_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram54_left.bind (run row27686Orientation.signs 13 0x879380919831917390739740403143714351a94154a1a4717031))).map Grid.toRows)
private def box27686_24_gram55_run0 : Option (Grid 12) := box27686_24_gram55_run0Rows.map Grid.ofRows
private theorem box27686_24_gram55_run0_eq : (box27686_24_gram54_left.bind (run row27686Orientation.signs 13 0x879380919831917390739740403143714351a94154a1a4717031)) = box27686_24_gram55_run0 := by decide +kernel

private theorem box27686_24_gram55_run : box27686_24_gram54_left.bind (run row27686Orientation.signs 13 0x879380919831917390739740403143714351a94154a1a4717031) = box27686_24_gram55_run0 :=
  box27686_24_gram55_run0_eq

private def box27686_24_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram55_run0 0 0 1 10 (94769787918475) false).map Grid.toRows)
private def box27686_24_gram55_left : Option (Grid 12) := box27686_24_gram55_leftRows.map Grid.ofRows
private theorem box27686_24_gram55_left_eq : splitChild? row27686Orientation.signs box27686_24_gram55_run0 0 0 1 10 (94769787918475) false = box27686_24_gram55_left := by decide +kernel

private def box27686_24_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram55_run0 0 0 1 10 (94769787918475) true).map Grid.toRows)
private def box27686_24_gram55_right : Option (Grid 12) := box27686_24_gram55_rightRows.map Grid.ofRows
private theorem box27686_24_gram55_right_eq : splitChild? row27686Orientation.signs box27686_24_gram55_run0 0 0 1 10 (94769787918475) true = box27686_24_gram55_right := by decide +kernel

private def box27686_24_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram55_left.bind (run row27686Orientation.signs 2 0x73a8a341))).map Grid.toRows)
private def box27686_24_gram56_run0 : Option (Grid 12) := box27686_24_gram56_run0Rows.map Grid.ofRows
private theorem box27686_24_gram56_run0_eq : (box27686_24_gram55_left.bind (run row27686Orientation.signs 2 0x73a8a341)) = box27686_24_gram56_run0 := by decide +kernel

private theorem box27686_24_gram56_run : box27686_24_gram55_left.bind (run row27686Orientation.signs 2 0x73a8a341) = box27686_24_gram56_run0 :=
  box27686_24_gram56_run0_eq

def box27686_24_gram56 : Tree 12 := .close 2 0x73a8a341
private theorem box27686_24_gram56_checked : box27686_24_gram56.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram55_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram56_run (by decide +kernel)

private def box27686_24_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram55_right.bind (run row27686Orientation.signs 22 0xa094a08480a38493a9838091a341a4909870a940a09487a380a3a983a341a490a940a983a083a341a041a471))).map Grid.toRows)
private def box27686_24_gram57_run0 : Option (Grid 12) := box27686_24_gram57_run0Rows.map Grid.ofRows
private theorem box27686_24_gram57_run0_eq : (box27686_24_gram55_right.bind (run row27686Orientation.signs 22 0xa094a08480a38493a9838091a341a4909870a940a09487a380a3a983a341a490a940a983a083a341a041a471)) = box27686_24_gram57_run0 := by decide +kernel

private theorem box27686_24_gram57_run : box27686_24_gram55_right.bind (run row27686Orientation.signs 22 0xa094a08480a38493a9838091a341a4909870a940a09487a380a3a983a341a490a940a983a083a341a041a471) = box27686_24_gram57_run0 :=
  box27686_24_gram57_run0_eq

def box27686_24_gram57 : Tree 12 := .close 22 0xa094a08480a38493a9838091a341a4909870a940a09487a380a3a983a341a490a940a983a083a341a041a471
private theorem box27686_24_gram57_checked : box27686_24_gram57.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram55_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram57_run (by decide +kernel)

def box27686_24_gram55 : Tree 12 := .split 13 0x879380919831917390739740403143714351a94154a1a4717031 1 10 (94769787918475) box27686_24_gram56 box27686_24_gram57
private theorem box27686_24_gram55_checked : box27686_24_gram55.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram54_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram55_run box27686_24_gram55_left_eq box27686_24_gram55_right_eq box27686_24_gram56_checked box27686_24_gram57_checked

private def box27686_24_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram54_right.bind (run row27686Orientation.signs 18 0x8793849380919831917397407031914097417341403191434371a941437575a154a1a471))).map Grid.toRows)
private def box27686_24_gram58_run0 : Option (Grid 12) := box27686_24_gram58_run0Rows.map Grid.ofRows
private theorem box27686_24_gram58_run0_eq : (box27686_24_gram54_right.bind (run row27686Orientation.signs 18 0x8793849380919831917397407031914097417341403191434371a941437575a154a1a471)) = box27686_24_gram58_run0 := by decide +kernel

private theorem box27686_24_gram58_run : box27686_24_gram54_right.bind (run row27686Orientation.signs 18 0x8793849380919831917397407031914097417341403191434371a941437575a154a1a471) = box27686_24_gram58_run0 :=
  box27686_24_gram58_run0_eq

private def box27686_24_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram58_run0 0 0 1 10 (94769787918475) false).map Grid.toRows)
private def box27686_24_gram58_left : Option (Grid 12) := box27686_24_gram58_leftRows.map Grid.ofRows
private theorem box27686_24_gram58_left_eq : splitChild? row27686Orientation.signs box27686_24_gram58_run0 0 0 1 10 (94769787918475) false = box27686_24_gram58_left := by decide +kernel

private def box27686_24_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram58_run0 0 0 1 10 (94769787918475) true).map Grid.toRows)
private def box27686_24_gram58_right : Option (Grid 12) := box27686_24_gram58_rightRows.map Grid.ofRows
private theorem box27686_24_gram58_right_eq : splitChild? row27686Orientation.signs box27686_24_gram58_run0 0 0 1 10 (94769787918475) true = box27686_24_gram58_right := by decide +kernel

private def box27686_24_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram58_left.bind (run row27686Orientation.signs 2 0x73a8a341))).map Grid.toRows)
private def box27686_24_gram59_run0 : Option (Grid 12) := box27686_24_gram59_run0Rows.map Grid.ofRows
private theorem box27686_24_gram59_run0_eq : (box27686_24_gram58_left.bind (run row27686Orientation.signs 2 0x73a8a341)) = box27686_24_gram59_run0 := by decide +kernel

private theorem box27686_24_gram59_run : box27686_24_gram58_left.bind (run row27686Orientation.signs 2 0x73a8a341) = box27686_24_gram59_run0 :=
  box27686_24_gram59_run0_eq

def box27686_24_gram59 : Tree 12 := .close 2 0x73a8a341
private theorem box27686_24_gram59_checked : box27686_24_gram59.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram58_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram59_run (by decide +kernel)

private def box27686_24_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram58_right.bind (run row27686Orientation.signs 32 0x73a88793a341a490984073a880a387938493a9838471a341a490984087a380a38493a983a0838471a341a490984087a380a3a983a0838471a341a49087a3a983a083a341a490a940a983a083a341a041a471a371))).map Grid.toRows)
private def box27686_24_gram60_run0 : Option (Grid 12) := box27686_24_gram60_run0Rows.map Grid.ofRows
private theorem box27686_24_gram60_run0_eq : (box27686_24_gram58_right.bind (run row27686Orientation.signs 32 0x73a88793a341a490984073a880a387938493a9838471a341a490984087a380a38493a983a0838471a341a490984087a380a3a983a0838471a341a49087a3a983a083a341a490a940a983a083a341a041a471a371)) = box27686_24_gram60_run0 := by decide +kernel

private def box27686_24_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram60_run0.bind (run row27686Orientation.signs 10 0x73a88793a341a490984073a880a387938493a983))).map Grid.toRows)
private def box27686_24_gram60_run32 : Option (Grid 12) := box27686_24_gram60_run32Rows.map Grid.ofRows
private theorem box27686_24_gram60_run32_eq : (box27686_24_gram60_run0.bind (run row27686Orientation.signs 10 0x73a88793a341a490984073a880a387938493a983)) = box27686_24_gram60_run32 := by decide +kernel

private theorem box27686_24_gram60_run : box27686_24_gram58_right.bind (run row27686Orientation.signs 42 0x73a88793a341a490984073a880a387938493a9838471a341a490984087a380a38493a983a0838471a341a490984087a380a3a983a0838471a341a49087a3a983a083a341a490a940a983a083a341a041a471a371) = box27686_24_gram60_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x73a88793a341a490984073a880a387938493a9838471a341a490984087a380a38493a983a0838471a341a490984087a380a3a983a0838471a341a49087a3a983a083a341a490a940a983a083a341a041a471a371 box27686_24_gram60_run0_eq (box27686_24_gram60_run32_eq)

def box27686_24_gram60 : Tree 12 := .close 42 0x73a88793a341a490984073a880a387938493a9838471a341a490984087a380a38493a983a0838471a341a490984087a380a3a983a0838471a341a49087a3a983a083a341a490a940a983a083a341a041a471a371
private theorem box27686_24_gram60_checked : box27686_24_gram60.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram58_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram60_run (by decide +kernel)

def box27686_24_gram58 : Tree 12 := .split 18 0x8793849380919831917397407031914097417341403191434371a941437575a154a1a471 1 10 (94769787918475) box27686_24_gram59 box27686_24_gram60
private theorem box27686_24_gram58_checked : box27686_24_gram58.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram54_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram58_run box27686_24_gram58_left_eq box27686_24_gram58_right_eq box27686_24_gram59_checked box27686_24_gram60_checked

def box27686_24_gram54 : Tree 12 := .split 0 0x0 1 7 (-140224205541156) box27686_24_gram55 box27686_24_gram58
private theorem box27686_24_gram54_checked : box27686_24_gram54.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram50_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram54_run box27686_24_gram54_left_eq box27686_24_gram54_right_eq box27686_24_gram55_checked box27686_24_gram58_checked

def box27686_24_gram50 : Tree 12 := .split 0 0x0 3 7 (-51665818543026) box27686_24_gram51 box27686_24_gram54
private theorem box27686_24_gram50_checked : box27686_24_gram50.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram40_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram50_run box27686_24_gram50_left_eq box27686_24_gram50_right_eq box27686_24_gram51_checked box27686_24_gram54_checked

def box27686_24_gram40 : Tree 12 := .split 0 0x0 1 10 (72042579107136) box27686_24_gram41 box27686_24_gram50
private theorem box27686_24_gram40_checked : box27686_24_gram40.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram32_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram40_run box27686_24_gram40_left_eq box27686_24_gram40_right_eq box27686_24_gram41_checked box27686_24_gram50_checked

def box27686_24_gram32 : Tree 12 := .split 0 0x0 1 7 (-162951414352495) box27686_24_gram33 box27686_24_gram40
private theorem box27686_24_gram32_checked : box27686_24_gram32.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram31_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram32_run box27686_24_gram32_left_eq box27686_24_gram32_right_eq box27686_24_gram33_checked box27686_24_gram40_checked

private theorem box27686_24_gram61_run : box27686_24_gram31_right.bind (run row27686Orientation.signs 0 0x0) = box27686_24_gram31_right :=
  run_from_zero row27686Orientation.signs 0 box27686_24_gram31_right

private def box27686_24_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram31_right 0 0 1 10 (72042579107136) false).map Grid.toRows)
private def box27686_24_gram61_left : Option (Grid 12) := box27686_24_gram61_leftRows.map Grid.ofRows
private theorem box27686_24_gram61_left_eq : splitChild? row27686Orientation.signs box27686_24_gram31_right 0 0 1 10 (72042579107136) false = box27686_24_gram61_left := by decide +kernel

private def box27686_24_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram31_right 0 0 1 10 (72042579107136) true).map Grid.toRows)
private def box27686_24_gram61_right : Option (Grid 12) := box27686_24_gram61_rightRows.map Grid.ofRows
private theorem box27686_24_gram61_right_eq : splitChild? row27686Orientation.signs box27686_24_gram31_right 0 0 1 10 (72042579107136) true = box27686_24_gram61_right := by decide +kernel

private theorem box27686_24_gram62_run : box27686_24_gram61_left.bind (run row27686Orientation.signs 0 0x0) = box27686_24_gram61_left :=
  run_from_zero row27686Orientation.signs 0 box27686_24_gram61_left

private def box27686_24_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram61_left 0 0 1 7 (-161611321209616) false).map Grid.toRows)
private def box27686_24_gram62_left : Option (Grid 12) := box27686_24_gram62_leftRows.map Grid.ofRows
private theorem box27686_24_gram62_left_eq : splitChild? row27686Orientation.signs box27686_24_gram61_left 0 0 1 7 (-161611321209616) false = box27686_24_gram62_left := by decide +kernel

private def box27686_24_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram61_left 0 0 1 7 (-161611321209616) true).map Grid.toRows)
private def box27686_24_gram62_right : Option (Grid 12) := box27686_24_gram62_rightRows.map Grid.ofRows
private theorem box27686_24_gram62_right_eq : splitChild? row27686Orientation.signs box27686_24_gram61_left 0 0 1 7 (-161611321209616) true = box27686_24_gram62_right := by decide +kernel

private def box27686_24_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram62_left.bind (run row27686Orientation.signs 4 0x517275a171307031))).map Grid.toRows)
private def box27686_24_gram63_run0 : Option (Grid 12) := box27686_24_gram63_run0Rows.map Grid.ofRows
private theorem box27686_24_gram63_run0_eq : (box27686_24_gram62_left.bind (run row27686Orientation.signs 4 0x517275a171307031)) = box27686_24_gram63_run0 := by decide +kernel

private theorem box27686_24_gram63_run : box27686_24_gram62_left.bind (run row27686Orientation.signs 4 0x517275a171307031) = box27686_24_gram63_run0 :=
  box27686_24_gram63_run0_eq

def box27686_24_gram63 : Tree 12 := .close 4 0x517275a171307031
private theorem box27686_24_gram63_checked : box27686_24_gram63.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram62_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram63_run (by decide +kernel)

private theorem box27686_24_gram64_run : box27686_24_gram62_right.bind (run row27686Orientation.signs 0 0x0) = box27686_24_gram62_right :=
  run_from_zero row27686Orientation.signs 0 box27686_24_gram62_right

private def box27686_24_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram62_right 0 0 3 7 (-4380063903354) false).map Grid.toRows)
private def box27686_24_gram64_left : Option (Grid 12) := box27686_24_gram64_leftRows.map Grid.ofRows
private theorem box27686_24_gram64_left_eq : splitChild? row27686Orientation.signs box27686_24_gram62_right 0 0 3 7 (-4380063903354) false = box27686_24_gram64_left := by decide +kernel

private def box27686_24_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram62_right 0 0 3 7 (-4380063903354) true).map Grid.toRows)
private def box27686_24_gram64_right : Option (Grid 12) := box27686_24_gram64_rightRows.map Grid.ofRows
private theorem box27686_24_gram64_right_eq : splitChild? row27686Orientation.signs box27686_24_gram62_right 0 0 3 7 (-4380063903354) true = box27686_24_gram64_right := by decide +kernel

private theorem box27686_24_gram65_run : box27686_24_gram64_left.bind (run row27686Orientation.signs 0 0x0) = box27686_24_gram64_left :=
  run_from_zero row27686Orientation.signs 0 box27686_24_gram64_left

private def box27686_24_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram64_left 0 0 1 10 (49315370295797) false).map Grid.toRows)
private def box27686_24_gram65_left : Option (Grid 12) := box27686_24_gram65_leftRows.map Grid.ofRows
private theorem box27686_24_gram65_left_eq : splitChild? row27686Orientation.signs box27686_24_gram64_left 0 0 1 10 (49315370295797) false = box27686_24_gram65_left := by decide +kernel

private def box27686_24_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram64_left 0 0 1 10 (49315370295797) true).map Grid.toRows)
private def box27686_24_gram65_right : Option (Grid 12) := box27686_24_gram65_rightRows.map Grid.ofRows
private theorem box27686_24_gram65_right_eq : splitChild? row27686Orientation.signs box27686_24_gram64_left 0 0 1 10 (49315370295797) true = box27686_24_gram65_right := by decide +kernel

private def box27686_24_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram65_left.bind (run row27686Orientation.signs 1 0x54a1))).map Grid.toRows)
private def box27686_24_gram66_run0 : Option (Grid 12) := box27686_24_gram66_run0Rows.map Grid.ofRows
private theorem box27686_24_gram66_run0_eq : (box27686_24_gram65_left.bind (run row27686Orientation.signs 1 0x54a1)) = box27686_24_gram66_run0 := by decide +kernel

private theorem box27686_24_gram66_run : box27686_24_gram65_left.bind (run row27686Orientation.signs 1 0x54a1) = box27686_24_gram66_run0 :=
  box27686_24_gram66_run0_eq

private def box27686_24_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram66_run0 0 0 1 7 (-139554158969716) false).map Grid.toRows)
private def box27686_24_gram66_left : Option (Grid 12) := box27686_24_gram66_leftRows.map Grid.ofRows
private theorem box27686_24_gram66_left_eq : splitChild? row27686Orientation.signs box27686_24_gram66_run0 0 0 1 7 (-139554158969716) false = box27686_24_gram66_left := by decide +kernel

private def box27686_24_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram66_run0 0 0 1 7 (-139554158969716) true).map Grid.toRows)
private def box27686_24_gram66_right : Option (Grid 12) := box27686_24_gram66_rightRows.map Grid.ofRows
private theorem box27686_24_gram66_right_eq : splitChild? row27686Orientation.signs box27686_24_gram66_run0 0 0 1 7 (-139554158969716) true = box27686_24_gram66_right := by decide +kernel

private def box27686_24_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram66_left.bind (run row27686Orientation.signs 2 0x705275a1))).map Grid.toRows)
private def box27686_24_gram67_run0 : Option (Grid 12) := box27686_24_gram67_run0Rows.map Grid.ofRows
private theorem box27686_24_gram67_run0_eq : (box27686_24_gram66_left.bind (run row27686Orientation.signs 2 0x705275a1)) = box27686_24_gram67_run0 := by decide +kernel

private theorem box27686_24_gram67_run : box27686_24_gram66_left.bind (run row27686Orientation.signs 2 0x705275a1) = box27686_24_gram67_run0 :=
  box27686_24_gram67_run0_eq

def box27686_24_gram67 : Tree 12 := .close 2 0x705275a1
private theorem box27686_24_gram67_checked : box27686_24_gram67.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram66_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram67_run (by decide +kernel)

private def box27686_24_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram66_right.bind (run row27686Orientation.signs 16 0x87418490984084a78173807387a187a3a34184934371437575a1a47154717031))).map Grid.toRows)
private def box27686_24_gram68_run0 : Option (Grid 12) := box27686_24_gram68_run0Rows.map Grid.ofRows
private theorem box27686_24_gram68_run0_eq : (box27686_24_gram66_right.bind (run row27686Orientation.signs 16 0x87418490984084a78173807387a187a3a34184934371437575a1a47154717031)) = box27686_24_gram68_run0 := by decide +kernel

private theorem box27686_24_gram68_run : box27686_24_gram66_right.bind (run row27686Orientation.signs 16 0x87418490984084a78173807387a187a3a34184934371437575a1a47154717031) = box27686_24_gram68_run0 :=
  box27686_24_gram68_run0_eq

def box27686_24_gram68 : Tree 12 := .close 16 0x87418490984084a78173807387a187a3a34184934371437575a1a47154717031
private theorem box27686_24_gram68_checked : box27686_24_gram68.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram66_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram68_run (by decide +kernel)

def box27686_24_gram66 : Tree 12 := .split 1 0x54a1 1 7 (-139554158969716) box27686_24_gram67 box27686_24_gram68
private theorem box27686_24_gram66_checked : box27686_24_gram66.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram65_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram66_run box27686_24_gram66_left_eq box27686_24_gram66_right_eq box27686_24_gram67_checked box27686_24_gram68_checked

private theorem box27686_24_gram69_run : box27686_24_gram65_right.bind (run row27686Orientation.signs 0 0x0) = box27686_24_gram65_right :=
  run_from_zero row27686Orientation.signs 0 box27686_24_gram65_right

private def box27686_24_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram65_right 0 0 1 7 (-139554158969716) false).map Grid.toRows)
private def box27686_24_gram69_left : Option (Grid 12) := box27686_24_gram69_leftRows.map Grid.ofRows
private theorem box27686_24_gram69_left_eq : splitChild? row27686Orientation.signs box27686_24_gram65_right 0 0 1 7 (-139554158969716) false = box27686_24_gram69_left := by decide +kernel

private def box27686_24_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram65_right 0 0 1 7 (-139554158969716) true).map Grid.toRows)
private def box27686_24_gram69_right : Option (Grid 12) := box27686_24_gram69_rightRows.map Grid.ofRows
private theorem box27686_24_gram69_right_eq : splitChild? row27686Orientation.signs box27686_24_gram65_right 0 0 1 7 (-139554158969716) true = box27686_24_gram69_right := by decide +kernel

private def box27686_24_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram69_left.bind (run row27686Orientation.signs 16 0x987387a19870974087a380a3a341a04140314371435154a1a471a07197417031))).map Grid.toRows)
private def box27686_24_gram70_run0 : Option (Grid 12) := box27686_24_gram70_run0Rows.map Grid.ofRows
private theorem box27686_24_gram70_run0_eq : (box27686_24_gram69_left.bind (run row27686Orientation.signs 16 0x987387a19870974087a380a3a341a04140314371435154a1a471a07197417031)) = box27686_24_gram70_run0 := by decide +kernel

private theorem box27686_24_gram70_run : box27686_24_gram69_left.bind (run row27686Orientation.signs 16 0x987387a19870974087a380a3a341a04140314371435154a1a471a07197417031) = box27686_24_gram70_run0 :=
  box27686_24_gram70_run0_eq

def box27686_24_gram70 : Tree 12 := .close 16 0x987387a19870974087a380a3a341a04140314371435154a1a471a07197417031
private theorem box27686_24_gram70_checked : box27686_24_gram70.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram69_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram70_run (by decide +kernel)

private def box27686_24_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram69_right.bind (run row27686Orientation.signs 15 0x907497839810807387a187a39741a34191434371437575a154a1a4717031))).map Grid.toRows)
private def box27686_24_gram71_run0 : Option (Grid 12) := box27686_24_gram71_run0Rows.map Grid.ofRows
private theorem box27686_24_gram71_run0_eq : (box27686_24_gram69_right.bind (run row27686Orientation.signs 15 0x907497839810807387a187a39741a34191434371437575a154a1a4717031)) = box27686_24_gram71_run0 := by decide +kernel

private theorem box27686_24_gram71_run : box27686_24_gram69_right.bind (run row27686Orientation.signs 15 0x907497839810807387a187a39741a34191434371437575a154a1a4717031) = box27686_24_gram71_run0 :=
  box27686_24_gram71_run0_eq

def box27686_24_gram71 : Tree 12 := .close 15 0x907497839810807387a187a39741a34191434371437575a154a1a4717031
private theorem box27686_24_gram71_checked : box27686_24_gram71.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram69_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram71_run (by decide +kernel)

def box27686_24_gram69 : Tree 12 := .split 0 0x0 1 7 (-139554158969716) box27686_24_gram70 box27686_24_gram71
private theorem box27686_24_gram69_checked : box27686_24_gram69.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram65_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram69_run box27686_24_gram69_left_eq box27686_24_gram69_right_eq box27686_24_gram70_checked box27686_24_gram71_checked

def box27686_24_gram65 : Tree 12 := .split 0 0x0 1 10 (49315370295797) box27686_24_gram66 box27686_24_gram69
private theorem box27686_24_gram65_checked : box27686_24_gram65.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram64_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram65_run box27686_24_gram65_left_eq box27686_24_gram65_right_eq box27686_24_gram66_checked box27686_24_gram69_checked

private def box27686_24_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram64_right.bind (run row27686Orientation.signs 1 0x9173))).map Grid.toRows)
private def box27686_24_gram72_run0 : Option (Grid 12) := box27686_24_gram72_run0Rows.map Grid.ofRows
private theorem box27686_24_gram72_run0_eq : (box27686_24_gram64_right.bind (run row27686Orientation.signs 1 0x9173)) = box27686_24_gram72_run0 := by decide +kernel

private theorem box27686_24_gram72_run : box27686_24_gram64_right.bind (run row27686Orientation.signs 1 0x9173) = box27686_24_gram72_run0 :=
  box27686_24_gram72_run0_eq

private def box27686_24_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram72_run0 0 0 1 10 (49315370295797) false).map Grid.toRows)
private def box27686_24_gram72_left : Option (Grid 12) := box27686_24_gram72_leftRows.map Grid.ofRows
private theorem box27686_24_gram72_left_eq : splitChild? row27686Orientation.signs box27686_24_gram72_run0 0 0 1 10 (49315370295797) false = box27686_24_gram72_left := by decide +kernel

private def box27686_24_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram72_run0 0 0 1 10 (49315370295797) true).map Grid.toRows)
private def box27686_24_gram72_right : Option (Grid 12) := box27686_24_gram72_rightRows.map Grid.ofRows
private theorem box27686_24_gram72_right_eq : splitChild? row27686Orientation.signs box27686_24_gram72_run0 0 0 1 10 (49315370295797) true = box27686_24_gram72_right := by decide +kernel

private theorem box27686_24_gram73_run : box27686_24_gram72_left.bind (run row27686Orientation.signs 0 0x0) = box27686_24_gram72_left :=
  run_from_zero row27686Orientation.signs 0 box27686_24_gram72_left

private def box27686_24_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram72_left 0 0 1 7 (-139554158969716) false).map Grid.toRows)
private def box27686_24_gram73_left : Option (Grid 12) := box27686_24_gram73_leftRows.map Grid.ofRows
private theorem box27686_24_gram73_left_eq : splitChild? row27686Orientation.signs box27686_24_gram72_left 0 0 1 7 (-139554158969716) false = box27686_24_gram73_left := by decide +kernel

private def box27686_24_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram72_left 0 0 1 7 (-139554158969716) true).map Grid.toRows)
private def box27686_24_gram73_right : Option (Grid 12) := box27686_24_gram73_rightRows.map Grid.ofRows
private theorem box27686_24_gram73_right_eq : splitChild? row27686Orientation.signs box27686_24_gram72_left 0 0 1 7 (-139554158969716) true = box27686_24_gram73_right := by decide +kernel

private def box27686_24_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram73_left.bind (run row27686Orientation.signs 2 0x705275a1))).map Grid.toRows)
private def box27686_24_gram74_run0 : Option (Grid 12) := box27686_24_gram74_run0Rows.map Grid.ofRows
private theorem box27686_24_gram74_run0_eq : (box27686_24_gram73_left.bind (run row27686Orientation.signs 2 0x705275a1)) = box27686_24_gram74_run0 := by decide +kernel

private theorem box27686_24_gram74_run : box27686_24_gram73_left.bind (run row27686Orientation.signs 2 0x705275a1) = box27686_24_gram74_run0 :=
  box27686_24_gram74_run0_eq

def box27686_24_gram74 : Tree 12 := .close 2 0x705275a1
private theorem box27686_24_gram74_checked : box27686_24_gram74.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram73_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram74_run (by decide +kernel)

private def box27686_24_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram73_right.bind (run row27686Orientation.signs 4 0x9740a47197417031))).map Grid.toRows)
private def box27686_24_gram75_run0 : Option (Grid 12) := box27686_24_gram75_run0Rows.map Grid.ofRows
private theorem box27686_24_gram75_run0_eq : (box27686_24_gram73_right.bind (run row27686Orientation.signs 4 0x9740a47197417031)) = box27686_24_gram75_run0 := by decide +kernel

private theorem box27686_24_gram75_run : box27686_24_gram73_right.bind (run row27686Orientation.signs 4 0x9740a47197417031) = box27686_24_gram75_run0 :=
  box27686_24_gram75_run0_eq

private def box27686_24_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram75_run0 0 0 3 7 (7441374756564) false).map Grid.toRows)
private def box27686_24_gram75_left : Option (Grid 12) := box27686_24_gram75_leftRows.map Grid.ofRows
private theorem box27686_24_gram75_left_eq : splitChild? row27686Orientation.signs box27686_24_gram75_run0 0 0 3 7 (7441374756564) false = box27686_24_gram75_left := by decide +kernel

private def box27686_24_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram75_run0 0 0 3 7 (7441374756564) true).map Grid.toRows)
private def box27686_24_gram75_right : Option (Grid 12) := box27686_24_gram75_rightRows.map Grid.ofRows
private theorem box27686_24_gram75_right_eq : splitChild? row27686Orientation.signs box27686_24_gram75_run0 0 0 3 7 (7441374756564) true = box27686_24_gram75_right := by decide +kernel

private def box27686_24_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram75_left.bind (run row27686Orientation.signs 10 0x987387a19871974087a3a3414371439191737031))).map Grid.toRows)
private def box27686_24_gram76_run0 : Option (Grid 12) := box27686_24_gram76_run0Rows.map Grid.ofRows
private theorem box27686_24_gram76_run0_eq : (box27686_24_gram75_left.bind (run row27686Orientation.signs 10 0x987387a19871974087a3a3414371439191737031)) = box27686_24_gram76_run0 := by decide +kernel

private theorem box27686_24_gram76_run : box27686_24_gram75_left.bind (run row27686Orientation.signs 10 0x987387a19871974087a3a3414371439191737031) = box27686_24_gram76_run0 :=
  box27686_24_gram76_run0_eq

def box27686_24_gram76 : Tree 12 := .close 10 0x987387a19871974087a3a3414371439191737031
private theorem box27686_24_gram76_checked : box27686_24_gram76.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram75_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram76_run (by decide +kernel)

private def box27686_24_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram75_right.bind (run row27686Orientation.signs 10 0x987387a19871974087a39173a341437143707031))).map Grid.toRows)
private def box27686_24_gram77_run0 : Option (Grid 12) := box27686_24_gram77_run0Rows.map Grid.ofRows
private theorem box27686_24_gram77_run0_eq : (box27686_24_gram75_right.bind (run row27686Orientation.signs 10 0x987387a19871974087a39173a341437143707031)) = box27686_24_gram77_run0 := by decide +kernel

private theorem box27686_24_gram77_run : box27686_24_gram75_right.bind (run row27686Orientation.signs 10 0x987387a19871974087a39173a341437143707031) = box27686_24_gram77_run0 :=
  box27686_24_gram77_run0_eq

def box27686_24_gram77 : Tree 12 := .close 10 0x987387a19871974087a39173a341437143707031
private theorem box27686_24_gram77_checked : box27686_24_gram77.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram75_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram77_run (by decide +kernel)

def box27686_24_gram75 : Tree 12 := .split 4 0x9740a47197417031 3 7 (7441374756564) box27686_24_gram76 box27686_24_gram77
private theorem box27686_24_gram75_checked : box27686_24_gram75.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram73_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram75_run box27686_24_gram75_left_eq box27686_24_gram75_right_eq box27686_24_gram76_checked box27686_24_gram77_checked

def box27686_24_gram73 : Tree 12 := .split 0 0x0 1 7 (-139554158969716) box27686_24_gram74 box27686_24_gram75
private theorem box27686_24_gram73_checked : box27686_24_gram73.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram72_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram73_run box27686_24_gram73_left_eq box27686_24_gram73_right_eq box27686_24_gram74_checked box27686_24_gram75_checked

private theorem box27686_24_gram78_run : box27686_24_gram72_right.bind (run row27686Orientation.signs 0 0x0) = box27686_24_gram72_right :=
  run_from_zero row27686Orientation.signs 0 box27686_24_gram72_right

private def box27686_24_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram72_right 0 0 1 7 (-139554158969716) false).map Grid.toRows)
private def box27686_24_gram78_left : Option (Grid 12) := box27686_24_gram78_leftRows.map Grid.ofRows
private theorem box27686_24_gram78_left_eq : splitChild? row27686Orientation.signs box27686_24_gram72_right 0 0 1 7 (-139554158969716) false = box27686_24_gram78_left := by decide +kernel

private def box27686_24_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram72_right 0 0 1 7 (-139554158969716) true).map Grid.toRows)
private def box27686_24_gram78_right : Option (Grid 12) := box27686_24_gram78_rightRows.map Grid.ofRows
private theorem box27686_24_gram78_right_eq : splitChild? row27686Orientation.signs box27686_24_gram72_right 0 0 1 7 (-139554158969716) true = box27686_24_gram78_right := by decide +kernel

private def box27686_24_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram78_left.bind (run row27686Orientation.signs 15 0x987387a19870974087a380a3a0739073a34143709740a471437197417031))).map Grid.toRows)
private def box27686_24_gram79_run0 : Option (Grid 12) := box27686_24_gram79_run0Rows.map Grid.ofRows
private theorem box27686_24_gram79_run0_eq : (box27686_24_gram78_left.bind (run row27686Orientation.signs 15 0x987387a19870974087a380a3a0739073a34143709740a471437197417031)) = box27686_24_gram79_run0 := by decide +kernel

private theorem box27686_24_gram79_run : box27686_24_gram78_left.bind (run row27686Orientation.signs 15 0x987387a19870974087a380a3a0739073a34143709740a471437197417031) = box27686_24_gram79_run0 :=
  box27686_24_gram79_run0_eq

def box27686_24_gram79 : Tree 12 := .close 15 0x987387a19870974087a380a3a0739073a34143709740a471437197417031
private theorem box27686_24_gram79_checked : box27686_24_gram79.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram78_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram79_run (by decide +kernel)

private def box27686_24_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram78_right.bind (run row27686Orientation.signs 5 0x435154a1a47197417031))).map Grid.toRows)
private def box27686_24_gram80_run0 : Option (Grid 12) := box27686_24_gram80_run0Rows.map Grid.ofRows
private theorem box27686_24_gram80_run0_eq : (box27686_24_gram78_right.bind (run row27686Orientation.signs 5 0x435154a1a47197417031)) = box27686_24_gram80_run0 := by decide +kernel

private theorem box27686_24_gram80_run : box27686_24_gram78_right.bind (run row27686Orientation.signs 5 0x435154a1a47197417031) = box27686_24_gram80_run0 :=
  box27686_24_gram80_run0_eq

private def box27686_24_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram80_run0 0 0 3 7 (7441374756564) false).map Grid.toRows)
private def box27686_24_gram80_left : Option (Grid 12) := box27686_24_gram80_leftRows.map Grid.ofRows
private theorem box27686_24_gram80_left_eq : splitChild? row27686Orientation.signs box27686_24_gram80_run0 0 0 3 7 (7441374756564) false = box27686_24_gram80_left := by decide +kernel

private def box27686_24_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram80_run0 0 0 3 7 (7441374756564) true).map Grid.toRows)
private def box27686_24_gram80_right : Option (Grid 12) := box27686_24_gram80_rightRows.map Grid.ofRows
private theorem box27686_24_gram80_right_eq : splitChild? row27686Orientation.signs box27686_24_gram80_run0 0 0 3 7 (7441374756564) true = box27686_24_gram80_right := by decide +kernel

private def box27686_24_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram80_left.bind (run row27686Orientation.signs 9 0x987387a19871974087a3a341914343717031))).map Grid.toRows)
private def box27686_24_gram81_run0 : Option (Grid 12) := box27686_24_gram81_run0Rows.map Grid.ofRows
private theorem box27686_24_gram81_run0_eq : (box27686_24_gram80_left.bind (run row27686Orientation.signs 9 0x987387a19871974087a3a341914343717031)) = box27686_24_gram81_run0 := by decide +kernel

private theorem box27686_24_gram81_run : box27686_24_gram80_left.bind (run row27686Orientation.signs 9 0x987387a19871974087a3a341914343717031) = box27686_24_gram81_run0 :=
  box27686_24_gram81_run0_eq

def box27686_24_gram81 : Tree 12 := .close 9 0x987387a19871974087a3a341914343717031
private theorem box27686_24_gram81_checked : box27686_24_gram81.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram80_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram81_run (by decide +kernel)

private def box27686_24_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram80_right.bind (run row27686Orientation.signs 10 0x90839873807387a1974087a3a371a34170314370))).map Grid.toRows)
private def box27686_24_gram82_run0 : Option (Grid 12) := box27686_24_gram82_run0Rows.map Grid.ofRows
private theorem box27686_24_gram82_run0_eq : (box27686_24_gram80_right.bind (run row27686Orientation.signs 10 0x90839873807387a1974087a3a371a34170314370)) = box27686_24_gram82_run0 := by decide +kernel

private theorem box27686_24_gram82_run : box27686_24_gram80_right.bind (run row27686Orientation.signs 10 0x90839873807387a1974087a3a371a34170314370) = box27686_24_gram82_run0 :=
  box27686_24_gram82_run0_eq

def box27686_24_gram82 : Tree 12 := .close 10 0x90839873807387a1974087a3a371a34170314370
private theorem box27686_24_gram82_checked : box27686_24_gram82.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram80_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram82_run (by decide +kernel)

def box27686_24_gram80 : Tree 12 := .split 5 0x435154a1a47197417031 3 7 (7441374756564) box27686_24_gram81 box27686_24_gram82
private theorem box27686_24_gram80_checked : box27686_24_gram80.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram78_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram80_run box27686_24_gram80_left_eq box27686_24_gram80_right_eq box27686_24_gram81_checked box27686_24_gram82_checked

def box27686_24_gram78 : Tree 12 := .split 0 0x0 1 7 (-139554158969716) box27686_24_gram79 box27686_24_gram80
private theorem box27686_24_gram78_checked : box27686_24_gram78.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram72_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram78_run box27686_24_gram78_left_eq box27686_24_gram78_right_eq box27686_24_gram79_checked box27686_24_gram80_checked

def box27686_24_gram72 : Tree 12 := .split 1 0x9173 1 10 (49315370295797) box27686_24_gram73 box27686_24_gram78
private theorem box27686_24_gram72_checked : box27686_24_gram72.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram64_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram72_run box27686_24_gram72_left_eq box27686_24_gram72_right_eq box27686_24_gram73_checked box27686_24_gram78_checked

def box27686_24_gram64 : Tree 12 := .split 0 0x0 3 7 (-4380063903354) box27686_24_gram65 box27686_24_gram72
private theorem box27686_24_gram64_checked : box27686_24_gram64.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram62_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram64_run box27686_24_gram64_left_eq box27686_24_gram64_right_eq box27686_24_gram65_checked box27686_24_gram72_checked

def box27686_24_gram62 : Tree 12 := .split 0 0x0 1 7 (-161611321209616) box27686_24_gram63 box27686_24_gram64
private theorem box27686_24_gram62_checked : box27686_24_gram62.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram61_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram62_run box27686_24_gram62_left_eq box27686_24_gram62_right_eq box27686_24_gram63_checked box27686_24_gram64_checked

private theorem box27686_24_gram83_run : box27686_24_gram61_right.bind (run row27686Orientation.signs 0 0x0) = box27686_24_gram61_right :=
  run_from_zero row27686Orientation.signs 0 box27686_24_gram61_right

private def box27686_24_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram61_right 0 0 1 7 (-161611321209616) false).map Grid.toRows)
private def box27686_24_gram83_left : Option (Grid 12) := box27686_24_gram83_leftRows.map Grid.ofRows
private theorem box27686_24_gram83_left_eq : splitChild? row27686Orientation.signs box27686_24_gram61_right 0 0 1 7 (-161611321209616) false = box27686_24_gram83_left := by decide +kernel

private def box27686_24_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram61_right 0 0 1 7 (-161611321209616) true).map Grid.toRows)
private def box27686_24_gram83_right : Option (Grid 12) := box27686_24_gram83_rightRows.map Grid.ofRows
private theorem box27686_24_gram83_right_eq : splitChild? row27686Orientation.signs box27686_24_gram61_right 0 0 1 7 (-161611321209616) true = box27686_24_gram83_right := by decide +kernel

private def box27686_24_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram83_left.bind (run row27686Orientation.signs 32 0xa097a094a9839073a372a271a071a251a3419821a970a470974071302130321092739173a071a05170315031732153219740713021303210a97490737321702150219740923071302130321021a7827132717031))).map Grid.toRows)
private def box27686_24_gram84_run0 : Option (Grid 12) := box27686_24_gram84_run0Rows.map Grid.ofRows
private theorem box27686_24_gram84_run0_eq : (box27686_24_gram83_left.bind (run row27686Orientation.signs 32 0xa097a094a9839073a372a271a071a251a3419821a970a470974071302130321092739173a071a05170315031732153219740713021303210a97490737321702150219740923071302130321021a7827132717031)) = box27686_24_gram84_run0 := by decide +kernel

private def box27686_24_gram84_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram84_run0.bind (run row27686Orientation.signs 10 0xa097a094a9839073a372a271a071a251a3419821))).map Grid.toRows)
private def box27686_24_gram84_run32 : Option (Grid 12) := box27686_24_gram84_run32Rows.map Grid.ofRows
private theorem box27686_24_gram84_run32_eq : (box27686_24_gram84_run0.bind (run row27686Orientation.signs 10 0xa097a094a9839073a372a271a071a251a3419821)) = box27686_24_gram84_run32 := by decide +kernel

private theorem box27686_24_gram84_run : box27686_24_gram83_left.bind (run row27686Orientation.signs 42 0xa097a094a9839073a372a271a071a251a3419821a970a470974071302130321092739173a071a05170315031732153219740713021303210a97490737321702150219740923071302130321021a7827132717031) = box27686_24_gram84_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0xa097a094a9839073a372a271a071a251a3419821a970a470974071302130321092739173a071a05170315031732153219740713021303210a97490737321702150219740923071302130321021a7827132717031 box27686_24_gram84_run0_eq (box27686_24_gram84_run32_eq)

def box27686_24_gram84 : Tree 12 := .close 42 0xa097a094a9839073a372a271a071a251a3419821a970a470974071302130321092739173a071a05170315031732153219740713021303210a97490737321702150219740923071302130321021a7827132717031
private theorem box27686_24_gram84_checked : box27686_24_gram84.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram83_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram84_run (by decide +kernel)

private def box27686_24_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram83_right.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
private def box27686_24_gram85_run0 : Option (Grid 12) := box27686_24_gram85_run0Rows.map Grid.ofRows
private theorem box27686_24_gram85_run0_eq : (box27686_24_gram83_right.bind (run row27686Orientation.signs 1 0xa471)) = box27686_24_gram85_run0 := by decide +kernel

private theorem box27686_24_gram85_run : box27686_24_gram83_right.bind (run row27686Orientation.signs 1 0xa471) = box27686_24_gram85_run0 :=
  box27686_24_gram85_run0_eq

private def box27686_24_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram85_run0 0 0 3 7 (-4380063903354) false).map Grid.toRows)
private def box27686_24_gram85_left : Option (Grid 12) := box27686_24_gram85_leftRows.map Grid.ofRows
private theorem box27686_24_gram85_left_eq : splitChild? row27686Orientation.signs box27686_24_gram85_run0 0 0 3 7 (-4380063903354) false = box27686_24_gram85_left := by decide +kernel

private def box27686_24_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram85_run0 0 0 3 7 (-4380063903354) true).map Grid.toRows)
private def box27686_24_gram85_right : Option (Grid 12) := box27686_24_gram85_rightRows.map Grid.ofRows
private theorem box27686_24_gram85_right_eq : splitChild? row27686Orientation.signs box27686_24_gram85_run0 0 0 3 7 (-4380063903354) true = box27686_24_gram85_right := by decide +kernel

private theorem box27686_24_gram86_run : box27686_24_gram85_left.bind (run row27686Orientation.signs 0 0x0) = box27686_24_gram85_left :=
  run_from_zero row27686Orientation.signs 0 box27686_24_gram85_left

private def box27686_24_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram85_left 0 0 1 10 (94769787918475) false).map Grid.toRows)
private def box27686_24_gram86_left : Option (Grid 12) := box27686_24_gram86_leftRows.map Grid.ofRows
private theorem box27686_24_gram86_left_eq : splitChild? row27686Orientation.signs box27686_24_gram85_left 0 0 1 10 (94769787918475) false = box27686_24_gram86_left := by decide +kernel

private def box27686_24_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram85_left 0 0 1 10 (94769787918475) true).map Grid.toRows)
private def box27686_24_gram86_right : Option (Grid 12) := box27686_24_gram86_rightRows.map Grid.ofRows
private theorem box27686_24_gram86_right_eq : splitChild? row27686Orientation.signs box27686_24_gram85_left 0 0 1 10 (94769787918475) true = box27686_24_gram86_right := by decide +kernel

private def box27686_24_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram86_left.bind (run row27686Orientation.signs 4 0x435154a1a471a941))).map Grid.toRows)
private def box27686_24_gram87_run0 : Option (Grid 12) := box27686_24_gram87_run0Rows.map Grid.ofRows
private theorem box27686_24_gram87_run0_eq : (box27686_24_gram86_left.bind (run row27686Orientation.signs 4 0x435154a1a471a941)) = box27686_24_gram87_run0 := by decide +kernel

private theorem box27686_24_gram87_run : box27686_24_gram86_left.bind (run row27686Orientation.signs 4 0x435154a1a471a941) = box27686_24_gram87_run0 :=
  box27686_24_gram87_run0_eq

private def box27686_24_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram87_run0 0 0 1 7 (-139554158969716) false).map Grid.toRows)
private def box27686_24_gram87_left : Option (Grid 12) := box27686_24_gram87_leftRows.map Grid.ofRows
private theorem box27686_24_gram87_left_eq : splitChild? row27686Orientation.signs box27686_24_gram87_run0 0 0 1 7 (-139554158969716) false = box27686_24_gram87_left := by decide +kernel

private def box27686_24_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram87_run0 0 0 1 7 (-139554158969716) true).map Grid.toRows)
private def box27686_24_gram87_right : Option (Grid 12) := box27686_24_gram87_rightRows.map Grid.ofRows
private theorem box27686_24_gram87_right_eq : splitChild? row27686Orientation.signs box27686_24_gram87_run0 0 0 1 7 (-139554158969716) true = box27686_24_gram87_right := by decide +kernel

private def box27686_24_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram87_left.bind (run row27686Orientation.signs 17 0xa19791a4a98391739870a940974087a380a3a073a341a0414031a471437197417031))).map Grid.toRows)
private def box27686_24_gram88_run0 : Option (Grid 12) := box27686_24_gram88_run0Rows.map Grid.ofRows
private theorem box27686_24_gram88_run0_eq : (box27686_24_gram87_left.bind (run row27686Orientation.signs 17 0xa19791a4a98391739870a940974087a380a3a073a341a0414031a471437197417031)) = box27686_24_gram88_run0 := by decide +kernel

private theorem box27686_24_gram88_run : box27686_24_gram87_left.bind (run row27686Orientation.signs 17 0xa19791a4a98391739870a940974087a380a3a073a341a0414031a471437197417031) = box27686_24_gram88_run0 :=
  box27686_24_gram88_run0_eq

def box27686_24_gram88 : Tree 12 := .close 17 0xa19791a4a98391739870a940974087a380a3a073a341a0414031a471437197417031
private theorem box27686_24_gram88_checked : box27686_24_gram88.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram87_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram88_run (by decide +kernel)

private def box27686_24_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram87_right.bind (run row27686Orientation.signs 12 0x81748493981084a7807387a187a3a3419143a47143717031))).map Grid.toRows)
private def box27686_24_gram89_run0 : Option (Grid 12) := box27686_24_gram89_run0Rows.map Grid.ofRows
private theorem box27686_24_gram89_run0_eq : (box27686_24_gram87_right.bind (run row27686Orientation.signs 12 0x81748493981084a7807387a187a3a3419143a47143717031)) = box27686_24_gram89_run0 := by decide +kernel

private theorem box27686_24_gram89_run : box27686_24_gram87_right.bind (run row27686Orientation.signs 12 0x81748493981084a7807387a187a3a3419143a47143717031) = box27686_24_gram89_run0 :=
  box27686_24_gram89_run0_eq

def box27686_24_gram89 : Tree 12 := .close 12 0x81748493981084a7807387a187a3a3419143a47143717031
private theorem box27686_24_gram89_checked : box27686_24_gram89.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram87_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram89_run (by decide +kernel)

def box27686_24_gram87 : Tree 12 := .split 4 0x435154a1a471a941 1 7 (-139554158969716) box27686_24_gram88 box27686_24_gram89
private theorem box27686_24_gram87_checked : box27686_24_gram87.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram86_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram87_run box27686_24_gram87_left_eq box27686_24_gram87_right_eq box27686_24_gram88_checked box27686_24_gram89_checked

private def box27686_24_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram86_right.bind (run row27686Orientation.signs 4 0x437575a154a1a941))).map Grid.toRows)
private def box27686_24_gram90_run0 : Option (Grid 12) := box27686_24_gram90_run0Rows.map Grid.ofRows
private theorem box27686_24_gram90_run0_eq : (box27686_24_gram86_right.bind (run row27686Orientation.signs 4 0x437575a154a1a941)) = box27686_24_gram90_run0 := by decide +kernel

private theorem box27686_24_gram90_run : box27686_24_gram86_right.bind (run row27686Orientation.signs 4 0x437575a154a1a941) = box27686_24_gram90_run0 :=
  box27686_24_gram90_run0_eq

private def box27686_24_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram90_run0 0 0 1 7 (-139554158969716) false).map Grid.toRows)
private def box27686_24_gram90_left : Option (Grid 12) := box27686_24_gram90_leftRows.map Grid.ofRows
private theorem box27686_24_gram90_left_eq : splitChild? row27686Orientation.signs box27686_24_gram90_run0 0 0 1 7 (-139554158969716) false = box27686_24_gram90_left := by decide +kernel

private def box27686_24_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram90_run0 0 0 1 7 (-139554158969716) true).map Grid.toRows)
private def box27686_24_gram90_right : Option (Grid 12) := box27686_24_gram90_rightRows.map Grid.ofRows
private theorem box27686_24_gram90_right_eq : splitChild? row27686Orientation.signs box27686_24_gram90_run0 0 0 1 7 (-139554158969716) true = box27686_24_gram90_right := by decide +kernel

private def box27686_24_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram90_left.bind (run row27686Orientation.signs 12 0x974087a3a051a341a04150414031a4715471437197417031))).map Grid.toRows)
private def box27686_24_gram91_run0 : Option (Grid 12) := box27686_24_gram91_run0Rows.map Grid.ofRows
private theorem box27686_24_gram91_run0_eq : (box27686_24_gram90_left.bind (run row27686Orientation.signs 12 0x974087a3a051a341a04150414031a4715471437197417031)) = box27686_24_gram91_run0 := by decide +kernel

private theorem box27686_24_gram91_run : box27686_24_gram90_left.bind (run row27686Orientation.signs 12 0x974087a3a051a341a04150414031a4715471437197417031) = box27686_24_gram91_run0 :=
  box27686_24_gram91_run0_eq

private def box27686_24_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram91_run0 0 0 3 7 (-16201502563272) false).map Grid.toRows)
private def box27686_24_gram91_left : Option (Grid 12) := box27686_24_gram91_leftRows.map Grid.ofRows
private theorem box27686_24_gram91_left_eq : splitChild? row27686Orientation.signs box27686_24_gram91_run0 0 0 3 7 (-16201502563272) false = box27686_24_gram91_left := by decide +kernel

private def box27686_24_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram91_run0 0 0 3 7 (-16201502563272) true).map Grid.toRows)
private def box27686_24_gram91_right : Option (Grid 12) := box27686_24_gram91_rightRows.map Grid.ofRows
private theorem box27686_24_gram91_right_eq : splitChild? row27686Orientation.signs box27686_24_gram91_run0 0 0 3 7 (-16201502563272) true = box27686_24_gram91_right := by decide +kernel

private def box27686_24_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram91_left.bind (run row27686Orientation.signs 14 0x73a887939870974087a380a390738091a341a0414031917343717031))).map Grid.toRows)
private def box27686_24_gram92_run0 : Option (Grid 12) := box27686_24_gram92_run0Rows.map Grid.ofRows
private theorem box27686_24_gram92_run0_eq : (box27686_24_gram91_left.bind (run row27686Orientation.signs 14 0x73a887939870974087a380a390738091a341a0414031917343717031)) = box27686_24_gram92_run0 := by decide +kernel

private theorem box27686_24_gram92_run : box27686_24_gram91_left.bind (run row27686Orientation.signs 14 0x73a887939870974087a380a390738091a341a0414031917343717031) = box27686_24_gram92_run0 :=
  box27686_24_gram92_run0_eq

def box27686_24_gram92 : Tree 12 := .close 14 0x73a887939870974087a380a390738091a341a0414031917343717031
private theorem box27686_24_gram92_checked : box27686_24_gram92.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram91_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram92_run (by decide +kernel)

private def box27686_24_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram91_right.bind (run row27686Orientation.signs 22 0xa097a094a9839073a3417031a4909870a94073a88793a9839073807380919870974087a39173907380737031))).map Grid.toRows)
private def box27686_24_gram93_run0 : Option (Grid 12) := box27686_24_gram93_run0Rows.map Grid.ofRows
private theorem box27686_24_gram93_run0_eq : (box27686_24_gram91_right.bind (run row27686Orientation.signs 22 0xa097a094a9839073a3417031a4909870a94073a88793a9839073807380919870974087a39173907380737031)) = box27686_24_gram93_run0 := by decide +kernel

private theorem box27686_24_gram93_run : box27686_24_gram91_right.bind (run row27686Orientation.signs 22 0xa097a094a9839073a3417031a4909870a94073a88793a9839073807380919870974087a39173907380737031) = box27686_24_gram93_run0 :=
  box27686_24_gram93_run0_eq

def box27686_24_gram93 : Tree 12 := .close 22 0xa097a094a9839073a3417031a4909870a94073a88793a9839073807380919870974087a39173907380737031
private theorem box27686_24_gram93_checked : box27686_24_gram93.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram91_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram93_run (by decide +kernel)

def box27686_24_gram91 : Tree 12 := .split 12 0x974087a3a051a341a04150414031a4715471437197417031 3 7 (-16201502563272) box27686_24_gram92 box27686_24_gram93
private theorem box27686_24_gram91_checked : box27686_24_gram91.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram90_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram91_run box27686_24_gram91_left_eq box27686_24_gram91_right_eq box27686_24_gram92_checked box27686_24_gram93_checked

private def box27686_24_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram90_right.bind (run row27686Orientation.signs 5 0x974140319143a4714371))).map Grid.toRows)
private def box27686_24_gram94_run0 : Option (Grid 12) := box27686_24_gram94_run0Rows.map Grid.ofRows
private theorem box27686_24_gram94_run0_eq : (box27686_24_gram90_right.bind (run row27686Orientation.signs 5 0x974140319143a4714371)) = box27686_24_gram94_run0 := by decide +kernel

private theorem box27686_24_gram94_run : box27686_24_gram90_right.bind (run row27686Orientation.signs 5 0x974140319143a4714371) = box27686_24_gram94_run0 :=
  box27686_24_gram94_run0_eq

private def box27686_24_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram94_run0 0 0 3 7 (-16201502563272) false).map Grid.toRows)
private def box27686_24_gram94_left : Option (Grid 12) := box27686_24_gram94_leftRows.map Grid.ofRows
private theorem box27686_24_gram94_left_eq : splitChild? row27686Orientation.signs box27686_24_gram94_run0 0 0 3 7 (-16201502563272) false = box27686_24_gram94_left := by decide +kernel

private def box27686_24_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram94_run0 0 0 3 7 (-16201502563272) true).map Grid.toRows)
private def box27686_24_gram94_right : Option (Grid 12) := box27686_24_gram94_rightRows.map Grid.ofRows
private theorem box27686_24_gram94_right_eq : splitChild? row27686Orientation.signs box27686_24_gram94_run0 0 0 3 7 (-16201502563272) true = box27686_24_gram94_right := by decide +kernel

private def box27686_24_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram94_left.bind (run row27686Orientation.signs 5 0x80919173974043717031))).map Grid.toRows)
private def box27686_24_gram95_run0 : Option (Grid 12) := box27686_24_gram95_run0Rows.map Grid.ofRows
private theorem box27686_24_gram95_run0_eq : (box27686_24_gram94_left.bind (run row27686Orientation.signs 5 0x80919173974043717031)) = box27686_24_gram95_run0 := by decide +kernel

private theorem box27686_24_gram95_run : box27686_24_gram94_left.bind (run row27686Orientation.signs 5 0x80919173974043717031) = box27686_24_gram95_run0 :=
  box27686_24_gram95_run0_eq

private def box27686_24_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram95_run0 0 0 1 10 (106133392324145) false).map Grid.toRows)
private def box27686_24_gram95_left : Option (Grid 12) := box27686_24_gram95_leftRows.map Grid.ofRows
private theorem box27686_24_gram95_left_eq : splitChild? row27686Orientation.signs box27686_24_gram95_run0 0 0 1 10 (106133392324145) false = box27686_24_gram95_left := by decide +kernel

private def box27686_24_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram95_run0 0 0 1 10 (106133392324145) true).map Grid.toRows)
private def box27686_24_gram95_right : Option (Grid 12) := box27686_24_gram95_rightRows.map Grid.ofRows
private theorem box27686_24_gram95_right_eq : splitChild? row27686Orientation.signs box27686_24_gram95_run0 0 0 1 10 (106133392324145) true = box27686_24_gram95_right := by decide +kernel

private def box27686_24_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram95_left.bind (run row27686Orientation.signs 10 0x81748493987387a1981087a380a3a083a341a041))).map Grid.toRows)
private def box27686_24_gram96_run0 : Option (Grid 12) := box27686_24_gram96_run0Rows.map Grid.ofRows
private theorem box27686_24_gram96_run0_eq : (box27686_24_gram95_left.bind (run row27686Orientation.signs 10 0x81748493987387a1981087a380a3a083a341a041)) = box27686_24_gram96_run0 := by decide +kernel

private theorem box27686_24_gram96_run : box27686_24_gram95_left.bind (run row27686Orientation.signs 10 0x81748493987387a1981087a380a3a083a341a041) = box27686_24_gram96_run0 :=
  box27686_24_gram96_run0_eq

def box27686_24_gram96 : Tree 12 := .close 10 0x81748493987387a1981087a380a3a083a341a041
private theorem box27686_24_gram96_checked : box27686_24_gram96.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram95_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram96_run (by decide +kernel)

private def box27686_24_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram95_right.bind (run row27686Orientation.signs 15 0xa094a0848493a9839873807387a1a341987087a380a3a083a471a341a041))).map Grid.toRows)
private def box27686_24_gram97_run0 : Option (Grid 12) := box27686_24_gram97_run0Rows.map Grid.ofRows
private theorem box27686_24_gram97_run0_eq : (box27686_24_gram95_right.bind (run row27686Orientation.signs 15 0xa094a0848493a9839873807387a1a341987087a380a3a083a471a341a041)) = box27686_24_gram97_run0 := by decide +kernel

private theorem box27686_24_gram97_run : box27686_24_gram95_right.bind (run row27686Orientation.signs 15 0xa094a0848493a9839873807387a1a341987087a380a3a083a471a341a041) = box27686_24_gram97_run0 :=
  box27686_24_gram97_run0_eq

def box27686_24_gram97 : Tree 12 := .close 15 0xa094a0848493a9839873807387a1a341987087a380a3a083a471a341a041
private theorem box27686_24_gram97_checked : box27686_24_gram97.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram95_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram97_run (by decide +kernel)

def box27686_24_gram95 : Tree 12 := .split 5 0x80919173974043717031 1 10 (106133392324145) box27686_24_gram96 box27686_24_gram97
private theorem box27686_24_gram95_checked : box27686_24_gram95.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram94_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram95_run box27686_24_gram95_left_eq box27686_24_gram95_right_eq box27686_24_gram96_checked box27686_24_gram97_checked

private def box27686_24_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram94_right.bind (run row27686Orientation.signs 3 0x917397407031))).map Grid.toRows)
private def box27686_24_gram98_run0 : Option (Grid 12) := box27686_24_gram98_run0Rows.map Grid.ofRows
private theorem box27686_24_gram98_run0_eq : (box27686_24_gram94_right.bind (run row27686Orientation.signs 3 0x917397407031)) = box27686_24_gram98_run0 := by decide +kernel

private theorem box27686_24_gram98_run : box27686_24_gram94_right.bind (run row27686Orientation.signs 3 0x917397407031) = box27686_24_gram98_run0 :=
  box27686_24_gram98_run0_eq

private def box27686_24_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram98_run0 0 0 1 10 (106133392324145) false).map Grid.toRows)
private def box27686_24_gram98_left : Option (Grid 12) := box27686_24_gram98_leftRows.map Grid.ofRows
private theorem box27686_24_gram98_left_eq : splitChild? row27686Orientation.signs box27686_24_gram98_run0 0 0 1 10 (106133392324145) false = box27686_24_gram98_left := by decide +kernel

private def box27686_24_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram98_run0 0 0 1 10 (106133392324145) true).map Grid.toRows)
private def box27686_24_gram98_right : Option (Grid 12) := box27686_24_gram98_rightRows.map Grid.ofRows
private theorem box27686_24_gram98_right_eq : splitChild? row27686Orientation.signs box27686_24_gram98_run0 0 0 1 10 (106133392324145) true = box27686_24_gram98_right := by decide +kernel

private def box27686_24_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram98_left.bind (run row27686Orientation.signs 8 0x109491749783987387a1987187a3a341))).map Grid.toRows)
private def box27686_24_gram99_run0 : Option (Grid 12) := box27686_24_gram99_run0Rows.map Grid.ofRows
private theorem box27686_24_gram99_run0_eq : (box27686_24_gram98_left.bind (run row27686Orientation.signs 8 0x109491749783987387a1987187a3a341)) = box27686_24_gram99_run0 := by decide +kernel

private theorem box27686_24_gram99_run : box27686_24_gram98_left.bind (run row27686Orientation.signs 8 0x109491749783987387a1987187a3a341) = box27686_24_gram99_run0 :=
  box27686_24_gram99_run0_eq

def box27686_24_gram99 : Tree 12 := .close 8 0x109491749783987387a1987187a3a341
private theorem box27686_24_gram99_checked : box27686_24_gram99.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram98_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram99_run (by decide +kernel)

private def box27686_24_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram98_right.bind (run row27686Orientation.signs 20 0xa094a983987387a1a341a490a940981087a380a3a9839871a051a341a041504187a354a1a471a341))).map Grid.toRows)
private def box27686_24_gram100_run0 : Option (Grid 12) := box27686_24_gram100_run0Rows.map Grid.ofRows
private theorem box27686_24_gram100_run0_eq : (box27686_24_gram98_right.bind (run row27686Orientation.signs 20 0xa094a983987387a1a341a490a940981087a380a3a9839871a051a341a041504187a354a1a471a341)) = box27686_24_gram100_run0 := by decide +kernel

private theorem box27686_24_gram100_run : box27686_24_gram98_right.bind (run row27686Orientation.signs 20 0xa094a983987387a1a341a490a940981087a380a3a9839871a051a341a041504187a354a1a471a341) = box27686_24_gram100_run0 :=
  box27686_24_gram100_run0_eq

def box27686_24_gram100 : Tree 12 := .close 20 0xa094a983987387a1a341a490a940981087a380a3a9839871a051a341a041504187a354a1a471a341
private theorem box27686_24_gram100_checked : box27686_24_gram100.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram98_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram100_run (by decide +kernel)

def box27686_24_gram98 : Tree 12 := .split 3 0x917397407031 1 10 (106133392324145) box27686_24_gram99 box27686_24_gram100
private theorem box27686_24_gram98_checked : box27686_24_gram98.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram94_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram98_run box27686_24_gram98_left_eq box27686_24_gram98_right_eq box27686_24_gram99_checked box27686_24_gram100_checked

def box27686_24_gram94 : Tree 12 := .split 5 0x974140319143a4714371 3 7 (-16201502563272) box27686_24_gram95 box27686_24_gram98
private theorem box27686_24_gram94_checked : box27686_24_gram94.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram90_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram94_run box27686_24_gram94_left_eq box27686_24_gram94_right_eq box27686_24_gram95_checked box27686_24_gram98_checked

def box27686_24_gram90 : Tree 12 := .split 4 0x437575a154a1a941 1 7 (-139554158969716) box27686_24_gram91 box27686_24_gram94
private theorem box27686_24_gram90_checked : box27686_24_gram90.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram86_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram90_run box27686_24_gram90_left_eq box27686_24_gram90_right_eq box27686_24_gram91_checked box27686_24_gram94_checked

def box27686_24_gram86 : Tree 12 := .split 0 0x0 1 10 (94769787918475) box27686_24_gram87 box27686_24_gram90
private theorem box27686_24_gram86_checked : box27686_24_gram86.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram85_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram86_run box27686_24_gram86_left_eq box27686_24_gram86_right_eq box27686_24_gram87_checked box27686_24_gram90_checked

private def box27686_24_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram85_right.bind (run row27686Orientation.signs 1 0x9173))).map Grid.toRows)
private def box27686_24_gram101_run0 : Option (Grid 12) := box27686_24_gram101_run0Rows.map Grid.ofRows
private theorem box27686_24_gram101_run0_eq : (box27686_24_gram85_right.bind (run row27686Orientation.signs 1 0x9173)) = box27686_24_gram101_run0 := by decide +kernel

private theorem box27686_24_gram101_run : box27686_24_gram85_right.bind (run row27686Orientation.signs 1 0x9173) = box27686_24_gram101_run0 :=
  box27686_24_gram101_run0_eq

private def box27686_24_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram101_run0 0 0 1 10 (94769787918475) false).map Grid.toRows)
private def box27686_24_gram101_left : Option (Grid 12) := box27686_24_gram101_leftRows.map Grid.ofRows
private theorem box27686_24_gram101_left_eq : splitChild? row27686Orientation.signs box27686_24_gram101_run0 0 0 1 10 (94769787918475) false = box27686_24_gram101_left := by decide +kernel

private def box27686_24_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram101_run0 0 0 1 10 (94769787918475) true).map Grid.toRows)
private def box27686_24_gram101_right : Option (Grid 12) := box27686_24_gram101_rightRows.map Grid.ofRows
private theorem box27686_24_gram101_right_eq : splitChild? row27686Orientation.signs box27686_24_gram101_run0 0 0 1 10 (94769787918475) true = box27686_24_gram101_right := by decide +kernel

private def box27686_24_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram101_left.bind (run row27686Orientation.signs 3 0x435154a1a471))).map Grid.toRows)
private def box27686_24_gram102_run0 : Option (Grid 12) := box27686_24_gram102_run0Rows.map Grid.ofRows
private theorem box27686_24_gram102_run0_eq : (box27686_24_gram101_left.bind (run row27686Orientation.signs 3 0x435154a1a471)) = box27686_24_gram102_run0 := by decide +kernel

private theorem box27686_24_gram102_run : box27686_24_gram101_left.bind (run row27686Orientation.signs 3 0x435154a1a471) = box27686_24_gram102_run0 :=
  box27686_24_gram102_run0_eq

private def box27686_24_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram102_run0 0 0 1 7 (-139554158969716) false).map Grid.toRows)
private def box27686_24_gram102_left : Option (Grid 12) := box27686_24_gram102_leftRows.map Grid.ofRows
private theorem box27686_24_gram102_left_eq : splitChild? row27686Orientation.signs box27686_24_gram102_run0 0 0 1 7 (-139554158969716) false = box27686_24_gram102_left := by decide +kernel

private def box27686_24_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram102_run0 0 0 1 7 (-139554158969716) true).map Grid.toRows)
private def box27686_24_gram102_right : Option (Grid 12) := box27686_24_gram102_rightRows.map Grid.ofRows
private theorem box27686_24_gram102_right_eq : splitChild? row27686Orientation.signs box27686_24_gram102_run0 0 0 1 7 (-139554158969716) true = box27686_24_gram102_right := by decide +kernel

private def box27686_24_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram102_left.bind (run row27686Orientation.signs 19 0xa094a983987090738073a3414031974087a3a0734371a941a34140314370a471437197417031))).map Grid.toRows)
private def box27686_24_gram103_run0 : Option (Grid 12) := box27686_24_gram103_run0Rows.map Grid.ofRows
private theorem box27686_24_gram103_run0_eq : (box27686_24_gram102_left.bind (run row27686Orientation.signs 19 0xa094a983987090738073a3414031974087a3a0734371a941a34140314370a471437197417031)) = box27686_24_gram103_run0 := by decide +kernel

private theorem box27686_24_gram103_run : box27686_24_gram102_left.bind (run row27686Orientation.signs 19 0xa094a983987090738073a3414031974087a3a0734371a941a34140314370a471437197417031) = box27686_24_gram103_run0 :=
  box27686_24_gram103_run0_eq

def box27686_24_gram103 : Tree 12 := .close 19 0xa094a983987090738073a3414031974087a3a0734371a941a34140314370a471437197417031
private theorem box27686_24_gram103_checked : box27686_24_gram103.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram102_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram103_run (by decide +kernel)

private def box27686_24_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram102_right.bind (run row27686Orientation.signs 15 0x81748471849098708473807387a1974087a3a3418493a471437197417031))).map Grid.toRows)
private def box27686_24_gram104_run0 : Option (Grid 12) := box27686_24_gram104_run0Rows.map Grid.ofRows
private theorem box27686_24_gram104_run0_eq : (box27686_24_gram102_right.bind (run row27686Orientation.signs 15 0x81748471849098708473807387a1974087a3a3418493a471437197417031)) = box27686_24_gram104_run0 := by decide +kernel

private theorem box27686_24_gram104_run : box27686_24_gram102_right.bind (run row27686Orientation.signs 15 0x81748471849098708473807387a1974087a3a3418493a471437197417031) = box27686_24_gram104_run0 :=
  box27686_24_gram104_run0_eq

def box27686_24_gram104 : Tree 12 := .close 15 0x81748471849098708473807387a1974087a3a3418493a471437197417031
private theorem box27686_24_gram104_checked : box27686_24_gram104.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram102_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram104_run (by decide +kernel)

def box27686_24_gram102 : Tree 12 := .split 3 0x435154a1a471 1 7 (-139554158969716) box27686_24_gram103 box27686_24_gram104
private theorem box27686_24_gram102_checked : box27686_24_gram102.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram101_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram102_run box27686_24_gram102_left_eq box27686_24_gram102_right_eq box27686_24_gram103_checked box27686_24_gram104_checked

private def box27686_24_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram101_right.bind (run row27686Orientation.signs 3 0x435154a1a941))).map Grid.toRows)
private def box27686_24_gram105_run0 : Option (Grid 12) := box27686_24_gram105_run0Rows.map Grid.ofRows
private theorem box27686_24_gram105_run0_eq : (box27686_24_gram101_right.bind (run row27686Orientation.signs 3 0x435154a1a941)) = box27686_24_gram105_run0 := by decide +kernel

private theorem box27686_24_gram105_run : box27686_24_gram101_right.bind (run row27686Orientation.signs 3 0x435154a1a941) = box27686_24_gram105_run0 :=
  box27686_24_gram105_run0_eq

private def box27686_24_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram105_run0 0 0 1 7 (-139554158969716) false).map Grid.toRows)
private def box27686_24_gram105_left : Option (Grid 12) := box27686_24_gram105_leftRows.map Grid.ofRows
private theorem box27686_24_gram105_left_eq : splitChild? row27686Orientation.signs box27686_24_gram105_run0 0 0 1 7 (-139554158969716) false = box27686_24_gram105_left := by decide +kernel

private def box27686_24_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram105_run0 0 0 1 7 (-139554158969716) true).map Grid.toRows)
private def box27686_24_gram105_right : Option (Grid 12) := box27686_24_gram105_rightRows.map Grid.ofRows
private theorem box27686_24_gram105_right_eq : splitChild? row27686Orientation.signs box27686_24_gram105_run0 0 0 1 7 (-139554158969716) true = box27686_24_gram105_right := by decide +kernel

private def box27686_24_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram105_left.bind (run row27686Orientation.signs 11 0x87a3a051a34140319740507375a1a471437197417031))).map Grid.toRows)
private def box27686_24_gram106_run0 : Option (Grid 12) := box27686_24_gram106_run0Rows.map Grid.ofRows
private theorem box27686_24_gram106_run0_eq : (box27686_24_gram105_left.bind (run row27686Orientation.signs 11 0x87a3a051a34140319740507375a1a471437197417031)) = box27686_24_gram106_run0 := by decide +kernel

private theorem box27686_24_gram106_run : box27686_24_gram105_left.bind (run row27686Orientation.signs 11 0x87a3a051a34140319740507375a1a471437197417031) = box27686_24_gram106_run0 :=
  box27686_24_gram106_run0_eq

private def box27686_24_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram106_run0 0 0 3 7 (7441374756564) false).map Grid.toRows)
private def box27686_24_gram106_left : Option (Grid 12) := box27686_24_gram106_leftRows.map Grid.ofRows
private theorem box27686_24_gram106_left_eq : splitChild? row27686Orientation.signs box27686_24_gram106_run0 0 0 3 7 (7441374756564) false = box27686_24_gram106_left := by decide +kernel

private def box27686_24_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram106_run0 0 0 3 7 (7441374756564) true).map Grid.toRows)
private def box27686_24_gram106_right : Option (Grid 12) := box27686_24_gram106_rightRows.map Grid.ofRows
private theorem box27686_24_gram106_right_eq : splitChild? row27686Orientation.signs box27686_24_gram106_run0 0 0 3 7 (7441374756564) true = box27686_24_gram106_right := by decide +kernel

private def box27686_24_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram106_left.bind (run row27686Orientation.signs 20 0xa097a094a983a341a4909870a94087a3a98390738073a3419870974087a3a0739073807343717031))).map Grid.toRows)
private def box27686_24_gram107_run0 : Option (Grid 12) := box27686_24_gram107_run0Rows.map Grid.ofRows
private theorem box27686_24_gram107_run0_eq : (box27686_24_gram106_left.bind (run row27686Orientation.signs 20 0xa097a094a983a341a4909870a94087a3a98390738073a3419870974087a3a0739073807343717031)) = box27686_24_gram107_run0 := by decide +kernel

private theorem box27686_24_gram107_run : box27686_24_gram106_left.bind (run row27686Orientation.signs 20 0xa097a094a983a341a4909870a94087a3a98390738073a3419870974087a3a0739073807343717031) = box27686_24_gram107_run0 :=
  box27686_24_gram107_run0_eq

def box27686_24_gram107 : Tree 12 := .close 20 0xa097a094a983a341a4909870a94087a3a98390738073a3419870974087a3a0739073807343717031
private theorem box27686_24_gram107_checked : box27686_24_gram107.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram106_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram107_run (by decide +kernel)

private def box27686_24_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram106_right.bind (run row27686Orientation.signs 10 0x73a88793a3419870974087a39073807343717031))).map Grid.toRows)
private def box27686_24_gram108_run0 : Option (Grid 12) := box27686_24_gram108_run0Rows.map Grid.ofRows
private theorem box27686_24_gram108_run0_eq : (box27686_24_gram106_right.bind (run row27686Orientation.signs 10 0x73a88793a3419870974087a39073807343717031)) = box27686_24_gram108_run0 := by decide +kernel

private theorem box27686_24_gram108_run : box27686_24_gram106_right.bind (run row27686Orientation.signs 10 0x73a88793a3419870974087a39073807343717031) = box27686_24_gram108_run0 :=
  box27686_24_gram108_run0_eq

def box27686_24_gram108 : Tree 12 := .close 10 0x73a88793a3419870974087a39073807343717031
private theorem box27686_24_gram108_checked : box27686_24_gram108.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram106_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram108_run (by decide +kernel)

def box27686_24_gram106 : Tree 12 := .split 11 0x87a3a051a34140319740507375a1a471437197417031 3 7 (7441374756564) box27686_24_gram107 box27686_24_gram108
private theorem box27686_24_gram106_checked : box27686_24_gram106.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram105_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram106_run box27686_24_gram106_left_eq box27686_24_gram106_right_eq box27686_24_gram107_checked box27686_24_gram108_checked

private def box27686_24_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram105_right.bind (run row27686Orientation.signs 3 0x75a1a4719741))).map Grid.toRows)
private def box27686_24_gram109_run0 : Option (Grid 12) := box27686_24_gram109_run0Rows.map Grid.ofRows
private theorem box27686_24_gram109_run0_eq : (box27686_24_gram105_right.bind (run row27686Orientation.signs 3 0x75a1a4719741)) = box27686_24_gram109_run0 := by decide +kernel

private theorem box27686_24_gram109_run : box27686_24_gram105_right.bind (run row27686Orientation.signs 3 0x75a1a4719741) = box27686_24_gram109_run0 :=
  box27686_24_gram109_run0_eq

private def box27686_24_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram109_run0 0 0 3 7 (7441374756564) false).map Grid.toRows)
private def box27686_24_gram109_left : Option (Grid 12) := box27686_24_gram109_leftRows.map Grid.ofRows
private theorem box27686_24_gram109_left_eq : splitChild? row27686Orientation.signs box27686_24_gram109_run0 0 0 3 7 (7441374756564) false = box27686_24_gram109_left := by decide +kernel

private def box27686_24_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram109_run0 0 0 3 7 (7441374756564) true).map Grid.toRows)
private def box27686_24_gram109_right : Option (Grid 12) := box27686_24_gram109_rightRows.map Grid.ofRows
private theorem box27686_24_gram109_right_eq : splitChild? row27686Orientation.signs box27686_24_gram109_run0 0 0 3 7 (7441374756564) true = box27686_24_gram109_right := by decide +kernel

private def box27686_24_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram109_left.bind (run row27686Orientation.signs 4 0x9740507343717031))).map Grid.toRows)
private def box27686_24_gram110_run0 : Option (Grid 12) := box27686_24_gram110_run0Rows.map Grid.ofRows
private theorem box27686_24_gram110_run0_eq : (box27686_24_gram109_left.bind (run row27686Orientation.signs 4 0x9740507343717031)) = box27686_24_gram110_run0 := by decide +kernel

private theorem box27686_24_gram110_run : box27686_24_gram109_left.bind (run row27686Orientation.signs 4 0x9740507343717031) = box27686_24_gram110_run0 :=
  box27686_24_gram110_run0_eq

private def box27686_24_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram110_run0 0 0 1 10 (106133392324145) false).map Grid.toRows)
private def box27686_24_gram110_left : Option (Grid 12) := box27686_24_gram110_leftRows.map Grid.ofRows
private theorem box27686_24_gram110_left_eq : splitChild? row27686Orientation.signs box27686_24_gram110_run0 0 0 1 10 (106133392324145) false = box27686_24_gram110_left := by decide +kernel

private def box27686_24_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram110_run0 0 0 1 10 (106133392324145) true).map Grid.toRows)
private def box27686_24_gram110_right : Option (Grid 12) := box27686_24_gram110_rightRows.map Grid.ofRows
private theorem box27686_24_gram110_right_eq : splitChild? row27686Orientation.signs box27686_24_gram110_run0 0 0 1 10 (106133392324145) true = box27686_24_gram110_right := by decide +kernel

private def box27686_24_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram110_left.bind (run row27686Orientation.signs 9 0x91749783987387a1987087a380a3a073a341))).map Grid.toRows)
private def box27686_24_gram111_run0 : Option (Grid 12) := box27686_24_gram111_run0Rows.map Grid.ofRows
private theorem box27686_24_gram111_run0_eq : (box27686_24_gram110_left.bind (run row27686Orientation.signs 9 0x91749783987387a1987087a380a3a073a341)) = box27686_24_gram111_run0 := by decide +kernel

private theorem box27686_24_gram111_run : box27686_24_gram110_left.bind (run row27686Orientation.signs 9 0x91749783987387a1987087a380a3a073a341) = box27686_24_gram111_run0 :=
  box27686_24_gram111_run0_eq

def box27686_24_gram111 : Tree 12 := .close 9 0x91749783987387a1987087a380a3a073a341
private theorem box27686_24_gram111_checked : box27686_24_gram111.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram110_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram111_run (by decide +kernel)

private def box27686_24_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram110_right.bind (run row27686Orientation.signs 17 0xa087a09470948793a98397839873807387a1987087a38073a34187a3a471a051a341))).map Grid.toRows)
private def box27686_24_gram112_run0 : Option (Grid 12) := box27686_24_gram112_run0Rows.map Grid.ofRows
private theorem box27686_24_gram112_run0_eq : (box27686_24_gram110_right.bind (run row27686Orientation.signs 17 0xa087a09470948793a98397839873807387a1987087a38073a34187a3a471a051a341)) = box27686_24_gram112_run0 := by decide +kernel

private theorem box27686_24_gram112_run : box27686_24_gram110_right.bind (run row27686Orientation.signs 17 0xa087a09470948793a98397839873807387a1987087a38073a34187a3a471a051a341) = box27686_24_gram112_run0 :=
  box27686_24_gram112_run0_eq

def box27686_24_gram112 : Tree 12 := .close 17 0xa087a09470948793a98397839873807387a1987087a38073a34187a3a471a051a341
private theorem box27686_24_gram112_checked : box27686_24_gram112.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram110_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram112_run (by decide +kernel)

def box27686_24_gram110 : Tree 12 := .split 4 0x9740507343717031 1 10 (106133392324145) box27686_24_gram111 box27686_24_gram112
private theorem box27686_24_gram110_checked : box27686_24_gram110.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram109_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram110_run box27686_24_gram110_left_eq box27686_24_gram110_right_eq box27686_24_gram111_checked box27686_24_gram112_checked

private def box27686_24_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram109_right.bind (run row27686Orientation.signs 32 0xa094a9839873a073a341a490984084a787a3a983a073a341a490a940984084a787938493a983907398708073974087a3a0739073a051a34140319740507343717031))).map Grid.toRows)
private def box27686_24_gram113_run0 : Option (Grid 12) := box27686_24_gram113_run0Rows.map Grid.ofRows
private theorem box27686_24_gram113_run0_eq : (box27686_24_gram109_right.bind (run row27686Orientation.signs 32 0xa094a9839873a073a341a490984084a787a3a983a073a341a490a940984084a787938493a983907398708073974087a3a0739073a051a34140319740507343717031)) = box27686_24_gram113_run0 := by decide +kernel

private def box27686_24_gram113_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram113_run0.bind (run row27686Orientation.signs 1 0xa094))).map Grid.toRows)
private def box27686_24_gram113_run32 : Option (Grid 12) := box27686_24_gram113_run32Rows.map Grid.ofRows
private theorem box27686_24_gram113_run32_eq : (box27686_24_gram113_run0.bind (run row27686Orientation.signs 1 0xa094)) = box27686_24_gram113_run32 := by decide +kernel

private theorem box27686_24_gram113_run : box27686_24_gram109_right.bind (run row27686Orientation.signs 33 0xa094a9839873a073a341a490984084a787a3a983a073a341a490a940984084a787938493a983907398708073974087a3a0739073a051a34140319740507343717031) = box27686_24_gram113_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0xa094a9839873a073a341a490984084a787a3a983a073a341a490a940984084a787938493a983907398708073974087a3a0739073a051a34140319740507343717031 box27686_24_gram113_run0_eq (box27686_24_gram113_run32_eq)

def box27686_24_gram113 : Tree 12 := .close 33 0xa094a9839873a073a341a490984084a787a3a983a073a341a490a940984084a787938493a983907398708073974087a3a0739073a051a34140319740507343717031
private theorem box27686_24_gram113_checked : box27686_24_gram113.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram109_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram113_run (by decide +kernel)

def box27686_24_gram109 : Tree 12 := .split 3 0x75a1a4719741 3 7 (7441374756564) box27686_24_gram110 box27686_24_gram113
private theorem box27686_24_gram109_checked : box27686_24_gram109.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram105_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram109_run box27686_24_gram109_left_eq box27686_24_gram109_right_eq box27686_24_gram110_checked box27686_24_gram113_checked

def box27686_24_gram105 : Tree 12 := .split 3 0x435154a1a941 1 7 (-139554158969716) box27686_24_gram106 box27686_24_gram109
private theorem box27686_24_gram105_checked : box27686_24_gram105.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram101_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram105_run box27686_24_gram105_left_eq box27686_24_gram105_right_eq box27686_24_gram106_checked box27686_24_gram109_checked

def box27686_24_gram101 : Tree 12 := .split 1 0x9173 1 10 (94769787918475) box27686_24_gram102 box27686_24_gram105
private theorem box27686_24_gram101_checked : box27686_24_gram101.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram85_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram101_run box27686_24_gram101_left_eq box27686_24_gram101_right_eq box27686_24_gram102_checked box27686_24_gram105_checked

def box27686_24_gram85 : Tree 12 := .split 1 0xa471 3 7 (-4380063903354) box27686_24_gram86 box27686_24_gram101
private theorem box27686_24_gram85_checked : box27686_24_gram85.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram83_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram85_run box27686_24_gram85_left_eq box27686_24_gram85_right_eq box27686_24_gram86_checked box27686_24_gram101_checked

def box27686_24_gram83 : Tree 12 := .split 0 0x0 1 7 (-161611321209616) box27686_24_gram84 box27686_24_gram85
private theorem box27686_24_gram83_checked : box27686_24_gram83.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram61_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram83_run box27686_24_gram83_left_eq box27686_24_gram83_right_eq box27686_24_gram84_checked box27686_24_gram85_checked

def box27686_24_gram61 : Tree 12 := .split 0 0x0 1 10 (72042579107136) box27686_24_gram62 box27686_24_gram83
private theorem box27686_24_gram61_checked : box27686_24_gram61.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram31_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram61_run box27686_24_gram61_left_eq box27686_24_gram61_right_eq box27686_24_gram62_checked box27686_24_gram83_checked

def box27686_24_gram31 : Tree 12 := .split 0 0x0 3 7 (-28022941223190) box27686_24_gram32 box27686_24_gram61
theorem box27686_24_gram31_checked : box27686_24_gram31.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram30_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram31_run box27686_24_gram31_left_eq box27686_24_gram31_right_eq box27686_24_gram32_checked box27686_24_gram61_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
