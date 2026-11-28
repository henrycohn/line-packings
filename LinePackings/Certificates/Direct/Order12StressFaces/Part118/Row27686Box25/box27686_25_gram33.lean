module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box25.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box25.Bounds

/-! # Gram checks for row 27686 on coherence interval 25

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_25_gram33_run : box27686_25_gram32_left.bind (run row27686Orientation.signs 0 0x0) = box27686_25_gram32_left :=
  run_from_zero row27686Orientation.signs 0 box27686_25_gram32_left

private def box27686_25_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram32_left 0 0 3 7 (-27542125362586) false).map Grid.toRows)
private def box27686_25_gram33_left : Option (Grid 12) := box27686_25_gram33_leftRows.map Grid.ofRows
private theorem box27686_25_gram33_left_eq : splitChild? row27686Orientation.signs box27686_25_gram32_left 0 0 3 7 (-27542125362586) false = box27686_25_gram33_left := by decide +kernel

private def box27686_25_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram32_left 0 0 3 7 (-27542125362586) true).map Grid.toRows)
private def box27686_25_gram33_right : Option (Grid 12) := box27686_25_gram33_rightRows.map Grid.ofRows
private theorem box27686_25_gram33_right_eq : splitChild? row27686Orientation.signs box27686_25_gram32_left 0 0 3 7 (-27542125362586) true = box27686_25_gram33_right := by decide +kernel

private theorem box27686_25_gram34_run : box27686_25_gram33_left.bind (run row27686Orientation.signs 0 0x0) = box27686_25_gram33_left :=
  run_from_zero row27686Orientation.signs 0 box27686_25_gram33_left

private def box27686_25_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram33_left 0 0 1 7 (-163226658534250) false).map Grid.toRows)
private def box27686_25_gram34_left : Option (Grid 12) := box27686_25_gram34_leftRows.map Grid.ofRows
private theorem box27686_25_gram34_left_eq : splitChild? row27686Orientation.signs box27686_25_gram33_left 0 0 1 7 (-163226658534250) false = box27686_25_gram34_left := by decide +kernel

private def box27686_25_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram33_left 0 0 1 7 (-163226658534250) true).map Grid.toRows)
private def box27686_25_gram34_right : Option (Grid 12) := box27686_25_gram34_rightRows.map Grid.ofRows
private theorem box27686_25_gram34_right_eq : splitChild? row27686Orientation.signs box27686_25_gram33_left 0 0 1 7 (-163226658534250) true = box27686_25_gram34_right := by decide +kernel

private def box27686_25_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram34_left.bind (run row27686Orientation.signs 4 0x9740713091747031))).map Grid.toRows)
private def box27686_25_gram35_run0 : Option (Grid 12) := box27686_25_gram35_run0Rows.map Grid.ofRows
private theorem box27686_25_gram35_run0_eq : (box27686_25_gram34_left.bind (run row27686Orientation.signs 4 0x9740713091747031)) = box27686_25_gram35_run0 := by decide +kernel

private theorem box27686_25_gram35_run : box27686_25_gram34_left.bind (run row27686Orientation.signs 4 0x9740713091747031) = box27686_25_gram35_run0 :=
  box27686_25_gram35_run0_eq

private def box27686_25_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram35_run0 0 0 1 10 (72498875745468) false).map Grid.toRows)
private def box27686_25_gram35_left : Option (Grid 12) := box27686_25_gram35_leftRows.map Grid.ofRows
private theorem box27686_25_gram35_left_eq : splitChild? row27686Orientation.signs box27686_25_gram35_run0 0 0 1 10 (72498875745468) false = box27686_25_gram35_left := by decide +kernel

private def box27686_25_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram35_run0 0 0 1 10 (72498875745468) true).map Grid.toRows)
private def box27686_25_gram35_right : Option (Grid 12) := box27686_25_gram35_rightRows.map Grid.ofRows
private theorem box27686_25_gram35_right_eq : splitChild? row27686Orientation.signs box27686_25_gram35_run0 0 0 1 10 (72498875745468) true = box27686_25_gram35_right := by decide +kernel

private def box27686_25_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram35_left.bind (run row27686Orientation.signs 2 0x517275a1))).map Grid.toRows)
private def box27686_25_gram36_run0 : Option (Grid 12) := box27686_25_gram36_run0Rows.map Grid.ofRows
private theorem box27686_25_gram36_run0_eq : (box27686_25_gram35_left.bind (run row27686Orientation.signs 2 0x517275a1)) = box27686_25_gram36_run0 := by decide +kernel

private theorem box27686_25_gram36_run : box27686_25_gram35_left.bind (run row27686Orientation.signs 2 0x517275a1) = box27686_25_gram36_run0 :=
  box27686_25_gram36_run0_eq

def box27686_25_gram36 : Tree 12 := .close 2 0x517275a1
private theorem box27686_25_gram36_checked : box27686_25_gram36.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram35_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram36_run (by decide +kernel)

private def box27686_25_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram35_right.bind (run row27686Orientation.signs 6 0x43515471752121a7a97475a1))).map Grid.toRows)
private def box27686_25_gram37_run0 : Option (Grid 12) := box27686_25_gram37_run0Rows.map Grid.ofRows
private theorem box27686_25_gram37_run0_eq : (box27686_25_gram35_right.bind (run row27686Orientation.signs 6 0x43515471752121a7a97475a1)) = box27686_25_gram37_run0 := by decide +kernel

private theorem box27686_25_gram37_run : box27686_25_gram35_right.bind (run row27686Orientation.signs 6 0x43515471752121a7a97475a1) = box27686_25_gram37_run0 :=
  box27686_25_gram37_run0_eq

private def box27686_25_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram37_run0 0 0 3 7 (-51155392891709) false).map Grid.toRows)
private def box27686_25_gram37_left : Option (Grid 12) := box27686_25_gram37_leftRows.map Grid.ofRows
private theorem box27686_25_gram37_left_eq : splitChild? row27686Orientation.signs box27686_25_gram37_run0 0 0 3 7 (-51155392891709) false = box27686_25_gram37_left := by decide +kernel

private def box27686_25_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram37_run0 0 0 3 7 (-51155392891709) true).map Grid.toRows)
private def box27686_25_gram37_right : Option (Grid 12) := box27686_25_gram37_rightRows.map Grid.ofRows
private theorem box27686_25_gram37_right_eq : splitChild? row27686Orientation.signs box27686_25_gram37_run0 0 0 3 7 (-51155392891709) true = box27686_25_gram37_right := by decide +kernel

private def box27686_25_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram37_left.bind (run row27686Orientation.signs 12 0x73a88793a341734198319173a47143719740713070317130))).map Grid.toRows)
private def box27686_25_gram38_run0 : Option (Grid 12) := box27686_25_gram38_run0Rows.map Grid.ofRows
private theorem box27686_25_gram38_run0_eq : (box27686_25_gram37_left.bind (run row27686Orientation.signs 12 0x73a88793a341734198319173a47143719740713070317130)) = box27686_25_gram38_run0 := by decide +kernel

private theorem box27686_25_gram38_run : box27686_25_gram37_left.bind (run row27686Orientation.signs 12 0x73a88793a341734198319173a47143719740713070317130) = box27686_25_gram38_run0 :=
  box27686_25_gram38_run0_eq

def box27686_25_gram38 : Tree 12 := .close 12 0x73a88793a341734198319173a47143719740713070317130
private theorem box27686_25_gram38_checked : box27686_25_gram38.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram37_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram38_run (by decide +kernel)

private def box27686_25_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram37_right.bind (run row27686Orientation.signs 32 0x8091a47198314031a9709740879391734371a071a041983170319740914071309173907370314031974071309073a47143717031403171304371703143707130))).map Grid.toRows)
private def box27686_25_gram39_run0 : Option (Grid 12) := box27686_25_gram39_run0Rows.map Grid.ofRows
private theorem box27686_25_gram39_run0_eq : (box27686_25_gram37_right.bind (run row27686Orientation.signs 32 0x8091a47198314031a9709740879391734371a071a041983170319740914071309173907370314031974071309073a47143717031403171304371703143707130)) = box27686_25_gram39_run0 := by decide +kernel

private theorem box27686_25_gram39_run : box27686_25_gram37_right.bind (run row27686Orientation.signs 32 0x8091a47198314031a9709740879391734371a071a041983170319740914071309173907370314031974071309073a47143717031403171304371703143707130) = box27686_25_gram39_run0 :=
  box27686_25_gram39_run0_eq

private def box27686_25_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram39_run0 0 0 1 10 (95180821442663) false).map Grid.toRows)
private def box27686_25_gram39_left : Option (Grid 12) := box27686_25_gram39_leftRows.map Grid.ofRows
private theorem box27686_25_gram39_left_eq : splitChild? row27686Orientation.signs box27686_25_gram39_run0 0 0 1 10 (95180821442663) false = box27686_25_gram39_left := by decide +kernel

private def box27686_25_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram39_run0 0 0 1 10 (95180821442663) true).map Grid.toRows)
private def box27686_25_gram39_right : Option (Grid 12) := box27686_25_gram39_rightRows.map Grid.ofRows
private theorem box27686_25_gram39_right_eq : splitChild? row27686Orientation.signs box27686_25_gram39_run0 0 0 1 10 (95180821442663) true = box27686_25_gram39_right := by decide +kernel

private def box27686_25_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram39_left.bind (run row27686Orientation.signs 4 0x73a8a397a983a341))).map Grid.toRows)
private def box27686_25_gram40_run0 : Option (Grid 12) := box27686_25_gram40_run0Rows.map Grid.ofRows
private theorem box27686_25_gram40_run0_eq : (box27686_25_gram39_left.bind (run row27686Orientation.signs 4 0x73a8a397a983a341)) = box27686_25_gram40_run0 := by decide +kernel

private theorem box27686_25_gram40_run : box27686_25_gram39_left.bind (run row27686Orientation.signs 4 0x73a8a397a983a341) = box27686_25_gram40_run0 :=
  box27686_25_gram40_run0_eq

def box27686_25_gram40 : Tree 12 := .close 4 0x73a8a397a983a341
private theorem box27686_25_gram40_checked : box27686_25_gram40.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram39_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram40_run (by decide +kernel)

private def box27686_25_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram39_right.bind (run row27686Orientation.signs 13 0xa094a983a341a041a490a970987087a380a3a983a471a341a041))).map Grid.toRows)
private def box27686_25_gram41_run0 : Option (Grid 12) := box27686_25_gram41_run0Rows.map Grid.ofRows
private theorem box27686_25_gram41_run0_eq : (box27686_25_gram39_right.bind (run row27686Orientation.signs 13 0xa094a983a341a041a490a970987087a380a3a983a471a341a041)) = box27686_25_gram41_run0 := by decide +kernel

private theorem box27686_25_gram41_run : box27686_25_gram39_right.bind (run row27686Orientation.signs 13 0xa094a983a341a041a490a970987087a380a3a983a471a341a041) = box27686_25_gram41_run0 :=
  box27686_25_gram41_run0_eq

def box27686_25_gram41 : Tree 12 := .close 13 0xa094a983a341a041a490a970987087a380a3a983a471a341a041
private theorem box27686_25_gram41_checked : box27686_25_gram41.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram39_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram41_run (by decide +kernel)

def box27686_25_gram39 : Tree 12 := .split 32 0x8091a47198314031a9709740879391734371a071a041983170319740914071309173907370314031974071309073a47143717031403171304371703143707130 1 10 (95180821442663) box27686_25_gram40 box27686_25_gram41
private theorem box27686_25_gram39_checked : box27686_25_gram39.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram37_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram39_run box27686_25_gram39_left_eq box27686_25_gram39_right_eq box27686_25_gram40_checked box27686_25_gram41_checked

def box27686_25_gram37 : Tree 12 := .split 6 0x43515471752121a7a97475a1 3 7 (-51155392891709) box27686_25_gram38 box27686_25_gram39
private theorem box27686_25_gram37_checked : box27686_25_gram37.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram35_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram37_run box27686_25_gram37_left_eq box27686_25_gram37_right_eq box27686_25_gram38_checked box27686_25_gram39_checked

def box27686_25_gram35 : Tree 12 := .split 4 0x9740713091747031 1 10 (72498875745468) box27686_25_gram36 box27686_25_gram37
private theorem box27686_25_gram35_checked : box27686_25_gram35.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram34_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram35_run box27686_25_gram35_left_eq box27686_25_gram35_right_eq box27686_25_gram36_checked box27686_25_gram37_checked

private theorem box27686_25_gram42_run : box27686_25_gram34_right.bind (run row27686Orientation.signs 0 0x0) = box27686_25_gram34_right :=
  run_from_zero row27686Orientation.signs 0 box27686_25_gram34_right

private def box27686_25_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram34_right 0 0 1 10 (72498875745468) false).map Grid.toRows)
private def box27686_25_gram42_left : Option (Grid 12) := box27686_25_gram42_leftRows.map Grid.ofRows
private theorem box27686_25_gram42_left_eq : splitChild? row27686Orientation.signs box27686_25_gram34_right 0 0 1 10 (72498875745468) false = box27686_25_gram42_left := by decide +kernel

private def box27686_25_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram34_right 0 0 1 10 (72498875745468) true).map Grid.toRows)
private def box27686_25_gram42_right : Option (Grid 12) := box27686_25_gram42_rightRows.map Grid.ofRows
private theorem box27686_25_gram42_right_eq : splitChild? row27686Orientation.signs box27686_25_gram34_right 0 0 1 10 (72498875745468) true = box27686_25_gram42_right := by decide +kernel

private theorem box27686_25_gram43_run : box27686_25_gram42_left.bind (run row27686Orientation.signs 0 0x0) = box27686_25_gram42_left :=
  run_from_zero row27686Orientation.signs 0 box27686_25_gram42_left

private def box27686_25_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram42_left 0 0 3 7 (-51155392891709) false).map Grid.toRows)
private def box27686_25_gram43_left : Option (Grid 12) := box27686_25_gram43_leftRows.map Grid.ofRows
private theorem box27686_25_gram43_left_eq : splitChild? row27686Orientation.signs box27686_25_gram42_left 0 0 3 7 (-51155392891709) false = box27686_25_gram43_left := by decide +kernel

private def box27686_25_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram42_left 0 0 3 7 (-51155392891709) true).map Grid.toRows)
private def box27686_25_gram43_right : Option (Grid 12) := box27686_25_gram43_rightRows.map Grid.ofRows
private theorem box27686_25_gram43_right_eq : splitChild? row27686Orientation.signs box27686_25_gram42_left 0 0 3 7 (-51155392891709) true = box27686_25_gram43_right := by decide +kernel

private theorem box27686_25_gram44_run : box27686_25_gram43_left.bind (run row27686Orientation.signs 0 0x0) = box27686_25_gram43_left :=
  run_from_zero row27686Orientation.signs 0 box27686_25_gram43_left

private def box27686_25_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram43_left 0 0 1 7 (-140544712837055) false).map Grid.toRows)
private def box27686_25_gram44_left : Option (Grid 12) := box27686_25_gram44_leftRows.map Grid.ofRows
private theorem box27686_25_gram44_left_eq : splitChild? row27686Orientation.signs box27686_25_gram43_left 0 0 1 7 (-140544712837055) false = box27686_25_gram44_left := by decide +kernel

private def box27686_25_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram43_left 0 0 1 7 (-140544712837055) true).map Grid.toRows)
private def box27686_25_gram44_right : Option (Grid 12) := box27686_25_gram44_rightRows.map Grid.ofRows
private theorem box27686_25_gram44_right_eq : splitChild? row27686Orientation.signs box27686_25_gram43_left 0 0 1 7 (-140544712837055) true = box27686_25_gram44_right := by decide +kernel

private def box27686_25_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram44_left.bind (run row27686Orientation.signs 4 0x4173437143a7a471))).map Grid.toRows)
private def box27686_25_gram45_run0 : Option (Grid 12) := box27686_25_gram45_run0Rows.map Grid.ofRows
private theorem box27686_25_gram45_run0_eq : (box27686_25_gram44_left.bind (run row27686Orientation.signs 4 0x4173437143a7a471)) = box27686_25_gram45_run0 := by decide +kernel

private theorem box27686_25_gram45_run : box27686_25_gram44_left.bind (run row27686Orientation.signs 4 0x4173437143a7a471) = box27686_25_gram45_run0 :=
  box27686_25_gram45_run0_eq

def box27686_25_gram45 : Tree 12 := .close 4 0x4173437143a7a471
private theorem box27686_25_gram45_checked : box27686_25_gram45.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram44_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram45_run (by decide +kernel)

private def box27686_25_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram44_right.bind (run row27686Orientation.signs 5 0x7143437143a7a471a371))).map Grid.toRows)
private def box27686_25_gram46_run0 : Option (Grid 12) := box27686_25_gram46_run0Rows.map Grid.ofRows
private theorem box27686_25_gram46_run0_eq : (box27686_25_gram44_right.bind (run row27686Orientation.signs 5 0x7143437143a7a471a371)) = box27686_25_gram46_run0 := by decide +kernel

private theorem box27686_25_gram46_run : box27686_25_gram44_right.bind (run row27686Orientation.signs 5 0x7143437143a7a471a371) = box27686_25_gram46_run0 :=
  box27686_25_gram46_run0_eq

def box27686_25_gram46 : Tree 12 := .close 5 0x7143437143a7a471a371
private theorem box27686_25_gram46_checked : box27686_25_gram46.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram44_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram46_run (by decide +kernel)

def box27686_25_gram44 : Tree 12 := .split 0 0x0 1 7 (-140544712837055) box27686_25_gram45 box27686_25_gram46
private theorem box27686_25_gram44_checked : box27686_25_gram44.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram43_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram44_run box27686_25_gram44_left_eq box27686_25_gram44_right_eq box27686_25_gram45_checked box27686_25_gram46_checked

private theorem box27686_25_gram47_run : box27686_25_gram43_right.bind (run row27686Orientation.signs 0 0x0) = box27686_25_gram43_right :=
  run_from_zero row27686Orientation.signs 0 box27686_25_gram43_right

private def box27686_25_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram43_right 0 0 1 7 (-140544712837055) false).map Grid.toRows)
private def box27686_25_gram47_left : Option (Grid 12) := box27686_25_gram47_leftRows.map Grid.ofRows
private theorem box27686_25_gram47_left_eq : splitChild? row27686Orientation.signs box27686_25_gram43_right 0 0 1 7 (-140544712837055) false = box27686_25_gram47_left := by decide +kernel

private def box27686_25_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram43_right 0 0 1 7 (-140544712837055) true).map Grid.toRows)
private def box27686_25_gram47_right : Option (Grid 12) := box27686_25_gram47_rightRows.map Grid.ofRows
private theorem box27686_25_gram47_right_eq : splitChild? row27686Orientation.signs box27686_25_gram43_right 0 0 1 7 (-140544712837055) true = box27686_25_gram47_right := by decide +kernel

private def box27686_25_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram47_left.bind (run row27686Orientation.signs 16 0x73a88793983173a887939173a341439198319740917390739740a47197417031))).map Grid.toRows)
private def box27686_25_gram48_run0 : Option (Grid 12) := box27686_25_gram48_run0Rows.map Grid.ofRows
private theorem box27686_25_gram48_run0_eq : (box27686_25_gram47_left.bind (run row27686Orientation.signs 16 0x73a88793983173a887939173a341439198319740917390739740a47197417031)) = box27686_25_gram48_run0 := by decide +kernel

private theorem box27686_25_gram48_run : box27686_25_gram47_left.bind (run row27686Orientation.signs 16 0x73a88793983173a887939173a341439198319740917390739740a47197417031) = box27686_25_gram48_run0 :=
  box27686_25_gram48_run0_eq

def box27686_25_gram48 : Tree 12 := .close 16 0x73a88793983173a887939173a341439198319740917390739740a47197417031
private theorem box27686_25_gram48_checked : box27686_25_gram48.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram47_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram48_run (by decide +kernel)

private def box27686_25_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram47_right.bind (run row27686Orientation.signs 2 0xa4717031))).map Grid.toRows)
private def box27686_25_gram49_run0 : Option (Grid 12) := box27686_25_gram49_run0Rows.map Grid.ofRows
private theorem box27686_25_gram49_run0_eq : (box27686_25_gram47_right.bind (run row27686Orientation.signs 2 0xa4717031)) = box27686_25_gram49_run0 := by decide +kernel

private theorem box27686_25_gram49_run : box27686_25_gram47_right.bind (run row27686Orientation.signs 2 0xa4717031) = box27686_25_gram49_run0 :=
  box27686_25_gram49_run0_eq

private def box27686_25_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram49_run0 0 0 1 10 (49816930048273) false).map Grid.toRows)
private def box27686_25_gram49_left : Option (Grid 12) := box27686_25_gram49_leftRows.map Grid.ofRows
private theorem box27686_25_gram49_left_eq : splitChild? row27686Orientation.signs box27686_25_gram49_run0 0 0 1 10 (49816930048273) false = box27686_25_gram49_left := by decide +kernel

private def box27686_25_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram49_run0 0 0 1 10 (49816930048273) true).map Grid.toRows)
private def box27686_25_gram49_right : Option (Grid 12) := box27686_25_gram49_rightRows.map Grid.ofRows
private theorem box27686_25_gram49_right_eq : splitChild? row27686Orientation.signs box27686_25_gram49_run0 0 0 1 10 (49816930048273) true = box27686_25_gram49_right := by decide +kernel

private def box27686_25_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram49_left.bind (run row27686Orientation.signs 18 0x987398a187a1974087a3a9839741a34173419831403191434371437575a154a1a471a941))).map Grid.toRows)
private def box27686_25_gram50_run0 : Option (Grid 12) := box27686_25_gram50_run0Rows.map Grid.ofRows
private theorem box27686_25_gram50_run0_eq : (box27686_25_gram49_left.bind (run row27686Orientation.signs 18 0x987398a187a1974087a3a9839741a34173419831403191434371437575a154a1a471a941)) = box27686_25_gram50_run0 := by decide +kernel

private theorem box27686_25_gram50_run : box27686_25_gram49_left.bind (run row27686Orientation.signs 18 0x987398a187a1974087a3a9839741a34173419831403191434371437575a154a1a471a941) = box27686_25_gram50_run0 :=
  box27686_25_gram50_run0_eq

def box27686_25_gram50 : Tree 12 := .close 18 0x987398a187a1974087a3a9839741a34173419831403191434371437575a154a1a471a941
private theorem box27686_25_gram50_checked : box27686_25_gram50.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram49_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram50_run (by decide +kernel)

private def box27686_25_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram49_right.bind (run row27686Orientation.signs 20 0x8793987387a19740981087a380a3a08380919741a3417341a041403191434371437575a154a1a471))).map Grid.toRows)
private def box27686_25_gram51_run0 : Option (Grid 12) := box27686_25_gram51_run0Rows.map Grid.ofRows
private theorem box27686_25_gram51_run0_eq : (box27686_25_gram49_right.bind (run row27686Orientation.signs 20 0x8793987387a19740981087a380a3a08380919741a3417341a041403191434371437575a154a1a471)) = box27686_25_gram51_run0 := by decide +kernel

private theorem box27686_25_gram51_run : box27686_25_gram49_right.bind (run row27686Orientation.signs 20 0x8793987387a19740981087a380a3a08380919741a3417341a041403191434371437575a154a1a471) = box27686_25_gram51_run0 :=
  box27686_25_gram51_run0_eq

def box27686_25_gram51 : Tree 12 := .close 20 0x8793987387a19740981087a380a3a08380919741a3417341a041403191434371437575a154a1a471
private theorem box27686_25_gram51_checked : box27686_25_gram51.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram49_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram51_run (by decide +kernel)

def box27686_25_gram49 : Tree 12 := .split 2 0xa4717031 1 10 (49816930048273) box27686_25_gram50 box27686_25_gram51
private theorem box27686_25_gram49_checked : box27686_25_gram49.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram47_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram49_run box27686_25_gram49_left_eq box27686_25_gram49_right_eq box27686_25_gram50_checked box27686_25_gram51_checked

def box27686_25_gram47 : Tree 12 := .split 0 0x0 1 7 (-140544712837055) box27686_25_gram48 box27686_25_gram49
private theorem box27686_25_gram47_checked : box27686_25_gram47.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram43_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram47_run box27686_25_gram47_left_eq box27686_25_gram47_right_eq box27686_25_gram48_checked box27686_25_gram49_checked

def box27686_25_gram43 : Tree 12 := .split 0 0x0 3 7 (-51155392891709) box27686_25_gram44 box27686_25_gram47
private theorem box27686_25_gram43_checked : box27686_25_gram43.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram42_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram43_run box27686_25_gram43_left_eq box27686_25_gram43_right_eq box27686_25_gram44_checked box27686_25_gram47_checked

private theorem box27686_25_gram52_run : box27686_25_gram42_right.bind (run row27686Orientation.signs 0 0x0) = box27686_25_gram42_right :=
  run_from_zero row27686Orientation.signs 0 box27686_25_gram42_right

private def box27686_25_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram42_right 0 0 3 7 (-51155392891709) false).map Grid.toRows)
private def box27686_25_gram52_left : Option (Grid 12) := box27686_25_gram52_leftRows.map Grid.ofRows
private theorem box27686_25_gram52_left_eq : splitChild? row27686Orientation.signs box27686_25_gram42_right 0 0 3 7 (-51155392891709) false = box27686_25_gram52_left := by decide +kernel

private def box27686_25_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram42_right 0 0 3 7 (-51155392891709) true).map Grid.toRows)
private def box27686_25_gram52_right : Option (Grid 12) := box27686_25_gram52_rightRows.map Grid.ofRows
private theorem box27686_25_gram52_right_eq : splitChild? row27686Orientation.signs box27686_25_gram42_right 0 0 3 7 (-51155392891709) true = box27686_25_gram52_right := by decide +kernel

private theorem box27686_25_gram53_run : box27686_25_gram52_left.bind (run row27686Orientation.signs 0 0x0) = box27686_25_gram52_left :=
  run_from_zero row27686Orientation.signs 0 box27686_25_gram52_left

private def box27686_25_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram52_left 0 0 1 7 (-140544712837055) false).map Grid.toRows)
private def box27686_25_gram53_left : Option (Grid 12) := box27686_25_gram53_leftRows.map Grid.ofRows
private theorem box27686_25_gram53_left_eq : splitChild? row27686Orientation.signs box27686_25_gram52_left 0 0 1 7 (-140544712837055) false = box27686_25_gram53_left := by decide +kernel

private def box27686_25_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram52_left 0 0 1 7 (-140544712837055) true).map Grid.toRows)
private def box27686_25_gram53_right : Option (Grid 12) := box27686_25_gram53_rightRows.map Grid.ofRows
private theorem box27686_25_gram53_right_eq : splitChild? row27686Orientation.signs box27686_25_gram52_left 0 0 1 7 (-140544712837055) true = box27686_25_gram53_right := by decide +kernel

private def box27686_25_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram53_left.bind (run row27686Orientation.signs 5 0x41734371435154a1a471))).map Grid.toRows)
private def box27686_25_gram54_run0 : Option (Grid 12) := box27686_25_gram54_run0Rows.map Grid.ofRows
private theorem box27686_25_gram54_run0_eq : (box27686_25_gram53_left.bind (run row27686Orientation.signs 5 0x41734371435154a1a471)) = box27686_25_gram54_run0 := by decide +kernel

private theorem box27686_25_gram54_run : box27686_25_gram53_left.bind (run row27686Orientation.signs 5 0x41734371435154a1a471) = box27686_25_gram54_run0 :=
  box27686_25_gram54_run0_eq

def box27686_25_gram54 : Tree 12 := .close 5 0x41734371435154a1a471
private theorem box27686_25_gram54_checked : box27686_25_gram54.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram53_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram54_run (by decide +kernel)

private def box27686_25_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram53_right.bind (run row27686Orientation.signs 6 0x71434371437575a154a1a471))).map Grid.toRows)
private def box27686_25_gram55_run0 : Option (Grid 12) := box27686_25_gram55_run0Rows.map Grid.ofRows
private theorem box27686_25_gram55_run0_eq : (box27686_25_gram53_right.bind (run row27686Orientation.signs 6 0x71434371437575a154a1a471)) = box27686_25_gram55_run0 := by decide +kernel

private theorem box27686_25_gram55_run : box27686_25_gram53_right.bind (run row27686Orientation.signs 6 0x71434371437575a154a1a471) = box27686_25_gram55_run0 :=
  box27686_25_gram55_run0_eq

def box27686_25_gram55 : Tree 12 := .close 6 0x71434371437575a154a1a471
private theorem box27686_25_gram55_checked : box27686_25_gram55.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram53_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram55_run (by decide +kernel)

def box27686_25_gram53 : Tree 12 := .split 0 0x0 1 7 (-140544712837055) box27686_25_gram54 box27686_25_gram55
private theorem box27686_25_gram53_checked : box27686_25_gram53.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram52_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram53_run box27686_25_gram53_left_eq box27686_25_gram53_right_eq box27686_25_gram54_checked box27686_25_gram55_checked

private theorem box27686_25_gram56_run : box27686_25_gram52_right.bind (run row27686Orientation.signs 0 0x0) = box27686_25_gram52_right :=
  run_from_zero row27686Orientation.signs 0 box27686_25_gram52_right

private def box27686_25_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram52_right 0 0 1 7 (-140544712837055) false).map Grid.toRows)
private def box27686_25_gram56_left : Option (Grid 12) := box27686_25_gram56_leftRows.map Grid.ofRows
private theorem box27686_25_gram56_left_eq : splitChild? row27686Orientation.signs box27686_25_gram52_right 0 0 1 7 (-140544712837055) false = box27686_25_gram56_left := by decide +kernel

private def box27686_25_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram52_right 0 0 1 7 (-140544712837055) true).map Grid.toRows)
private def box27686_25_gram56_right : Option (Grid 12) := box27686_25_gram56_rightRows.map Grid.ofRows
private theorem box27686_25_gram56_right_eq : splitChild? row27686Orientation.signs box27686_25_gram52_right 0 0 1 7 (-140544712837055) true = box27686_25_gram56_right := by decide +kernel

private def box27686_25_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram56_left.bind (run row27686Orientation.signs 16 0x8091983191739073974091404031907343714351a941974054a1a47197417031))).map Grid.toRows)
private def box27686_25_gram57_run0 : Option (Grid 12) := box27686_25_gram57_run0Rows.map Grid.ofRows
private theorem box27686_25_gram57_run0_eq : (box27686_25_gram56_left.bind (run row27686Orientation.signs 16 0x8091983191739073974091404031907343714351a941974054a1a47197417031)) = box27686_25_gram57_run0 := by decide +kernel

private theorem box27686_25_gram57_run : box27686_25_gram56_left.bind (run row27686Orientation.signs 16 0x8091983191739073974091404031907343714351a941974054a1a47197417031) = box27686_25_gram57_run0 :=
  box27686_25_gram57_run0_eq

private def box27686_25_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram57_run0 0 0 1 10 (95180821442663) false).map Grid.toRows)
private def box27686_25_gram57_left : Option (Grid 12) := box27686_25_gram57_leftRows.map Grid.ofRows
private theorem box27686_25_gram57_left_eq : splitChild? row27686Orientation.signs box27686_25_gram57_run0 0 0 1 10 (95180821442663) false = box27686_25_gram57_left := by decide +kernel

private def box27686_25_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram57_run0 0 0 1 10 (95180821442663) true).map Grid.toRows)
private def box27686_25_gram57_right : Option (Grid 12) := box27686_25_gram57_rightRows.map Grid.ofRows
private theorem box27686_25_gram57_right_eq : splitChild? row27686Orientation.signs box27686_25_gram57_run0 0 0 1 10 (95180821442663) true = box27686_25_gram57_right := by decide +kernel

private def box27686_25_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram57_left.bind (run row27686Orientation.signs 4 0x73a88793a341a471))).map Grid.toRows)
private def box27686_25_gram58_run0 : Option (Grid 12) := box27686_25_gram58_run0Rows.map Grid.ofRows
private theorem box27686_25_gram58_run0_eq : (box27686_25_gram57_left.bind (run row27686Orientation.signs 4 0x73a88793a341a471)) = box27686_25_gram58_run0 := by decide +kernel

private theorem box27686_25_gram58_run : box27686_25_gram57_left.bind (run row27686Orientation.signs 4 0x73a88793a341a471) = box27686_25_gram58_run0 :=
  box27686_25_gram58_run0_eq

def box27686_25_gram58 : Tree 12 := .close 4 0x73a88793a341a471
private theorem box27686_25_gram58_checked : box27686_25_gram58.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram57_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram58_run (by decide +kernel)

private def box27686_25_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram57_right.bind (run row27686Orientation.signs 16 0x73a88793a341a490987087a380a3a983a341a490a940a983a083a341a041a471))).map Grid.toRows)
private def box27686_25_gram59_run0 : Option (Grid 12) := box27686_25_gram59_run0Rows.map Grid.ofRows
private theorem box27686_25_gram59_run0_eq : (box27686_25_gram57_right.bind (run row27686Orientation.signs 16 0x73a88793a341a490987087a380a3a983a341a490a940a983a083a341a041a471)) = box27686_25_gram59_run0 := by decide +kernel

private theorem box27686_25_gram59_run : box27686_25_gram57_right.bind (run row27686Orientation.signs 16 0x73a88793a341a490987087a380a3a983a341a490a940a983a083a341a041a471) = box27686_25_gram59_run0 :=
  box27686_25_gram59_run0_eq

def box27686_25_gram59 : Tree 12 := .close 16 0x73a88793a341a490987087a380a3a983a341a490a940a983a083a341a041a471
private theorem box27686_25_gram59_checked : box27686_25_gram59.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram57_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram59_run (by decide +kernel)

def box27686_25_gram57 : Tree 12 := .split 16 0x8091983191739073974091404031907343714351a941974054a1a47197417031 1 10 (95180821442663) box27686_25_gram58 box27686_25_gram59
private theorem box27686_25_gram57_checked : box27686_25_gram57.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram56_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram57_run box27686_25_gram57_left_eq box27686_25_gram57_right_eq box27686_25_gram58_checked box27686_25_gram59_checked

private def box27686_25_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram56_right.bind (run row27686Orientation.signs 16 0x80919831917397407031914097417341403191434371a941437575a154a1a471))).map Grid.toRows)
private def box27686_25_gram60_run0 : Option (Grid 12) := box27686_25_gram60_run0Rows.map Grid.ofRows
private theorem box27686_25_gram60_run0_eq : (box27686_25_gram56_right.bind (run row27686Orientation.signs 16 0x80919831917397407031914097417341403191434371a941437575a154a1a471)) = box27686_25_gram60_run0 := by decide +kernel

private theorem box27686_25_gram60_run : box27686_25_gram56_right.bind (run row27686Orientation.signs 16 0x80919831917397407031914097417341403191434371a941437575a154a1a471) = box27686_25_gram60_run0 :=
  box27686_25_gram60_run0_eq

private def box27686_25_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram60_run0 0 0 1 10 (95180821442663) false).map Grid.toRows)
private def box27686_25_gram60_left : Option (Grid 12) := box27686_25_gram60_leftRows.map Grid.ofRows
private theorem box27686_25_gram60_left_eq : splitChild? row27686Orientation.signs box27686_25_gram60_run0 0 0 1 10 (95180821442663) false = box27686_25_gram60_left := by decide +kernel

private def box27686_25_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram60_run0 0 0 1 10 (95180821442663) true).map Grid.toRows)
private def box27686_25_gram60_right : Option (Grid 12) := box27686_25_gram60_rightRows.map Grid.ofRows
private theorem box27686_25_gram60_right_eq : splitChild? row27686Orientation.signs box27686_25_gram60_run0 0 0 1 10 (95180821442663) true = box27686_25_gram60_right := by decide +kernel

private def box27686_25_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram60_left.bind (run row27686Orientation.signs 4 0x73a88793a341a471))).map Grid.toRows)
private def box27686_25_gram61_run0 : Option (Grid 12) := box27686_25_gram61_run0Rows.map Grid.ofRows
private theorem box27686_25_gram61_run0_eq : (box27686_25_gram60_left.bind (run row27686Orientation.signs 4 0x73a88793a341a471)) = box27686_25_gram61_run0 := by decide +kernel

private theorem box27686_25_gram61_run : box27686_25_gram60_left.bind (run row27686Orientation.signs 4 0x73a88793a341a471) = box27686_25_gram61_run0 :=
  box27686_25_gram61_run0_eq

def box27686_25_gram61 : Tree 12 := .close 4 0x73a88793a341a471
private theorem box27686_25_gram61_checked : box27686_25_gram61.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram60_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram61_run (by decide +kernel)

private def box27686_25_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram60_right.bind (run row27686Orientation.signs 5 0x87a3a341a041a471a371))).map Grid.toRows)
private def box27686_25_gram62_run0 : Option (Grid 12) := box27686_25_gram62_run0Rows.map Grid.ofRows
private theorem box27686_25_gram62_run0_eq : (box27686_25_gram60_right.bind (run row27686Orientation.signs 5 0x87a3a341a041a471a371)) = box27686_25_gram62_run0 := by decide +kernel

private theorem box27686_25_gram62_run : box27686_25_gram60_right.bind (run row27686Orientation.signs 5 0x87a3a341a041a471a371) = box27686_25_gram62_run0 :=
  box27686_25_gram62_run0_eq

private def box27686_25_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram62_run0 0 0 1 7 (-129203739988457) false).map Grid.toRows)
private def box27686_25_gram62_left : Option (Grid 12) := box27686_25_gram62_leftRows.map Grid.ofRows
private theorem box27686_25_gram62_left_eq : splitChild? row27686Orientation.signs box27686_25_gram62_run0 0 0 1 7 (-129203739988457) false = box27686_25_gram62_left := by decide +kernel

private def box27686_25_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram62_run0 0 0 1 7 (-129203739988457) true).map Grid.toRows)
private def box27686_25_gram62_right : Option (Grid 12) := box27686_25_gram62_rightRows.map Grid.ofRows
private theorem box27686_25_gram62_right_eq : splitChild? row27686Orientation.signs box27686_25_gram62_run0 0 0 1 7 (-129203739988457) true = box27686_25_gram62_right := by decide +kernel

private def box27686_25_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram62_left.bind (run row27686Orientation.signs 14 0x40a884a780a4a09487a380a387938493a983a083a471a37143717341))).map Grid.toRows)
private def box27686_25_gram63_run0 : Option (Grid 12) := box27686_25_gram63_run0Rows.map Grid.ofRows
private theorem box27686_25_gram63_run0_eq : (box27686_25_gram62_left.bind (run row27686Orientation.signs 14 0x40a884a780a4a09487a380a387938493a983a083a471a37143717341)) = box27686_25_gram63_run0 := by decide +kernel

private theorem box27686_25_gram63_run : box27686_25_gram62_left.bind (run row27686Orientation.signs 14 0x40a884a780a4a09487a380a387938493a983a083a471a37143717341) = box27686_25_gram63_run0 :=
  box27686_25_gram63_run0_eq

def box27686_25_gram63 : Tree 12 := .close 14 0x40a884a780a4a09487a380a387938493a983a083a471a37143717341
private theorem box27686_25_gram63_checked : box27686_25_gram63.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram62_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram63_run (by decide +kernel)

private def box27686_25_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram62_right.bind (run row27686Orientation.signs 14 0x87a38793a3719870974073a8a38787a380a387939871a37173417031))).map Grid.toRows)
private def box27686_25_gram64_run0 : Option (Grid 12) := box27686_25_gram64_run0Rows.map Grid.ofRows
private theorem box27686_25_gram64_run0_eq : (box27686_25_gram62_right.bind (run row27686Orientation.signs 14 0x87a38793a3719870974073a8a38787a380a387939871a37173417031)) = box27686_25_gram64_run0 := by decide +kernel

private theorem box27686_25_gram64_run : box27686_25_gram62_right.bind (run row27686Orientation.signs 14 0x87a38793a3719870974073a8a38787a380a387939871a37173417031) = box27686_25_gram64_run0 :=
  box27686_25_gram64_run0_eq

def box27686_25_gram64 : Tree 12 := .close 14 0x87a38793a3719870974073a8a38787a380a387939871a37173417031
private theorem box27686_25_gram64_checked : box27686_25_gram64.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram62_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram64_run (by decide +kernel)

def box27686_25_gram62 : Tree 12 := .split 5 0x87a3a341a041a471a371 1 7 (-129203739988457) box27686_25_gram63 box27686_25_gram64
private theorem box27686_25_gram62_checked : box27686_25_gram62.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram60_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram62_run box27686_25_gram62_left_eq box27686_25_gram62_right_eq box27686_25_gram63_checked box27686_25_gram64_checked

def box27686_25_gram60 : Tree 12 := .split 16 0x80919831917397407031914097417341403191434371a941437575a154a1a471 1 10 (95180821442663) box27686_25_gram61 box27686_25_gram62
private theorem box27686_25_gram60_checked : box27686_25_gram60.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram56_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram60_run box27686_25_gram60_left_eq box27686_25_gram60_right_eq box27686_25_gram61_checked box27686_25_gram62_checked

def box27686_25_gram56 : Tree 12 := .split 0 0x0 1 7 (-140544712837055) box27686_25_gram57 box27686_25_gram60
private theorem box27686_25_gram56_checked : box27686_25_gram56.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram52_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram56_run box27686_25_gram56_left_eq box27686_25_gram56_right_eq box27686_25_gram57_checked box27686_25_gram60_checked

def box27686_25_gram52 : Tree 12 := .split 0 0x0 3 7 (-51155392891709) box27686_25_gram53 box27686_25_gram56
private theorem box27686_25_gram52_checked : box27686_25_gram52.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram42_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram52_run box27686_25_gram52_left_eq box27686_25_gram52_right_eq box27686_25_gram53_checked box27686_25_gram56_checked

def box27686_25_gram42 : Tree 12 := .split 0 0x0 1 10 (72498875745468) box27686_25_gram43 box27686_25_gram52
private theorem box27686_25_gram42_checked : box27686_25_gram42.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram34_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram42_run box27686_25_gram42_left_eq box27686_25_gram42_right_eq box27686_25_gram43_checked box27686_25_gram52_checked

def box27686_25_gram34 : Tree 12 := .split 0 0x0 1 7 (-163226658534250) box27686_25_gram35 box27686_25_gram42
private theorem box27686_25_gram34_checked : box27686_25_gram34.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram33_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram34_run box27686_25_gram34_left_eq box27686_25_gram34_right_eq box27686_25_gram35_checked box27686_25_gram42_checked

private theorem box27686_25_gram65_run : box27686_25_gram33_right.bind (run row27686Orientation.signs 0 0x0) = box27686_25_gram33_right :=
  run_from_zero row27686Orientation.signs 0 box27686_25_gram33_right

private def box27686_25_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram33_right 0 0 1 10 (72498875745468) false).map Grid.toRows)
private def box27686_25_gram65_left : Option (Grid 12) := box27686_25_gram65_leftRows.map Grid.ofRows
private theorem box27686_25_gram65_left_eq : splitChild? row27686Orientation.signs box27686_25_gram33_right 0 0 1 10 (72498875745468) false = box27686_25_gram65_left := by decide +kernel

private def box27686_25_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram33_right 0 0 1 10 (72498875745468) true).map Grid.toRows)
private def box27686_25_gram65_right : Option (Grid 12) := box27686_25_gram65_rightRows.map Grid.ofRows
private theorem box27686_25_gram65_right_eq : splitChild? row27686Orientation.signs box27686_25_gram33_right 0 0 1 10 (72498875745468) true = box27686_25_gram65_right := by decide +kernel

private theorem box27686_25_gram66_run : box27686_25_gram65_left.bind (run row27686Orientation.signs 0 0x0) = box27686_25_gram65_left :=
  run_from_zero row27686Orientation.signs 0 box27686_25_gram65_left

private def box27686_25_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram65_left 0 0 1 7 (-161237282399499) false).map Grid.toRows)
private def box27686_25_gram66_left : Option (Grid 12) := box27686_25_gram66_leftRows.map Grid.ofRows
private theorem box27686_25_gram66_left_eq : splitChild? row27686Orientation.signs box27686_25_gram65_left 0 0 1 7 (-161237282399499) false = box27686_25_gram66_left := by decide +kernel

private def box27686_25_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram65_left 0 0 1 7 (-161237282399499) true).map Grid.toRows)
private def box27686_25_gram66_right : Option (Grid 12) := box27686_25_gram66_rightRows.map Grid.ofRows
private theorem box27686_25_gram66_right_eq : splitChild? row27686Orientation.signs box27686_25_gram65_left 0 0 1 7 (-161237282399499) true = box27686_25_gram66_right := by decide +kernel

private def box27686_25_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram66_left.bind (run row27686Orientation.signs 10 0xa15252a1a271a25171302130321021a732717031))).map Grid.toRows)
private def box27686_25_gram67_run0 : Option (Grid 12) := box27686_25_gram67_run0Rows.map Grid.ofRows
private theorem box27686_25_gram67_run0_eq : (box27686_25_gram66_left.bind (run row27686Orientation.signs 10 0xa15252a1a271a25171302130321021a732717031)) = box27686_25_gram67_run0 := by decide +kernel

private theorem box27686_25_gram67_run : box27686_25_gram66_left.bind (run row27686Orientation.signs 10 0xa15252a1a271a25171302130321021a732717031) = box27686_25_gram67_run0 :=
  box27686_25_gram67_run0_eq

def box27686_25_gram67 : Tree 12 := .close 10 0xa15252a1a271a25171302130321021a732717031
private theorem box27686_25_gram67_checked : box27686_25_gram67.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram66_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram67_run (by decide +kernel)

private theorem box27686_25_gram68_run : box27686_25_gram66_right.bind (run row27686Orientation.signs 0 0x0) = box27686_25_gram66_right :=
  run_from_zero row27686Orientation.signs 0 box27686_25_gram66_right

private def box27686_25_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram66_right 0 0 3 7 (-3928857833464) false).map Grid.toRows)
private def box27686_25_gram68_left : Option (Grid 12) := box27686_25_gram68_leftRows.map Grid.ofRows
private theorem box27686_25_gram68_left_eq : splitChild? row27686Orientation.signs box27686_25_gram66_right 0 0 3 7 (-3928857833464) false = box27686_25_gram68_left := by decide +kernel

private def box27686_25_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram66_right 0 0 3 7 (-3928857833464) true).map Grid.toRows)
private def box27686_25_gram68_right : Option (Grid 12) := box27686_25_gram68_rightRows.map Grid.ofRows
private theorem box27686_25_gram68_right_eq : splitChild? row27686Orientation.signs box27686_25_gram66_right 0 0 3 7 (-3928857833464) true = box27686_25_gram68_right := by decide +kernel

private theorem box27686_25_gram69_run : box27686_25_gram68_left.bind (run row27686Orientation.signs 0 0x0) = box27686_25_gram68_left :=
  run_from_zero row27686Orientation.signs 0 box27686_25_gram68_left

private def box27686_25_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram68_left 0 0 1 10 (49816930048273) false).map Grid.toRows)
private def box27686_25_gram69_left : Option (Grid 12) := box27686_25_gram69_leftRows.map Grid.ofRows
private theorem box27686_25_gram69_left_eq : splitChild? row27686Orientation.signs box27686_25_gram68_left 0 0 1 10 (49816930048273) false = box27686_25_gram69_left := by decide +kernel

private def box27686_25_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram68_left 0 0 1 10 (49816930048273) true).map Grid.toRows)
private def box27686_25_gram69_right : Option (Grid 12) := box27686_25_gram69_rightRows.map Grid.ofRows
private theorem box27686_25_gram69_right_eq : splitChild? row27686Orientation.signs box27686_25_gram68_left 0 0 1 10 (49816930048273) true = box27686_25_gram69_right := by decide +kernel

private def box27686_25_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram69_left.bind (run row27686Orientation.signs 1 0x54a1))).map Grid.toRows)
private def box27686_25_gram70_run0 : Option (Grid 12) := box27686_25_gram70_run0Rows.map Grid.ofRows
private theorem box27686_25_gram70_run0_eq : (box27686_25_gram69_left.bind (run row27686Orientation.signs 1 0x54a1)) = box27686_25_gram70_run0 := by decide +kernel

private theorem box27686_25_gram70_run : box27686_25_gram69_left.bind (run row27686Orientation.signs 1 0x54a1) = box27686_25_gram70_run0 :=
  box27686_25_gram70_run0_eq

private def box27686_25_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram70_run0 0 0 1 7 (-139550024769679) false).map Grid.toRows)
private def box27686_25_gram70_left : Option (Grid 12) := box27686_25_gram70_leftRows.map Grid.ofRows
private theorem box27686_25_gram70_left_eq : splitChild? row27686Orientation.signs box27686_25_gram70_run0 0 0 1 7 (-139550024769679) false = box27686_25_gram70_left := by decide +kernel

private def box27686_25_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram70_run0 0 0 1 7 (-139550024769679) true).map Grid.toRows)
private def box27686_25_gram70_right : Option (Grid 12) := box27686_25_gram70_rightRows.map Grid.ofRows
private theorem box27686_25_gram70_right_eq : splitChild? row27686Orientation.signs box27686_25_gram70_run0 0 0 1 7 (-139550024769679) true = box27686_25_gram70_right := by decide +kernel

private def box27686_25_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram70_left.bind (run row27686Orientation.signs 2 0x705275a1))).map Grid.toRows)
private def box27686_25_gram71_run0 : Option (Grid 12) := box27686_25_gram71_run0Rows.map Grid.ofRows
private theorem box27686_25_gram71_run0_eq : (box27686_25_gram70_left.bind (run row27686Orientation.signs 2 0x705275a1)) = box27686_25_gram71_run0 := by decide +kernel

private theorem box27686_25_gram71_run : box27686_25_gram70_left.bind (run row27686Orientation.signs 2 0x705275a1) = box27686_25_gram71_run0 :=
  box27686_25_gram71_run0_eq

def box27686_25_gram71 : Tree 12 := .close 2 0x705275a1
private theorem box27686_25_gram71_checked : box27686_25_gram71.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram70_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram71_run (by decide +kernel)

private def box27686_25_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram70_right.bind (run row27686Orientation.signs 17 0x87418490984084a78173807387a187a3a341403184934371437575a1a47154717031))).map Grid.toRows)
private def box27686_25_gram72_run0 : Option (Grid 12) := box27686_25_gram72_run0Rows.map Grid.ofRows
private theorem box27686_25_gram72_run0_eq : (box27686_25_gram70_right.bind (run row27686Orientation.signs 17 0x87418490984084a78173807387a187a3a341403184934371437575a1a47154717031)) = box27686_25_gram72_run0 := by decide +kernel

private theorem box27686_25_gram72_run : box27686_25_gram70_right.bind (run row27686Orientation.signs 17 0x87418490984084a78173807387a187a3a341403184934371437575a1a47154717031) = box27686_25_gram72_run0 :=
  box27686_25_gram72_run0_eq

def box27686_25_gram72 : Tree 12 := .close 17 0x87418490984084a78173807387a187a3a341403184934371437575a1a47154717031
private theorem box27686_25_gram72_checked : box27686_25_gram72.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram70_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram72_run (by decide +kernel)

def box27686_25_gram70 : Tree 12 := .split 1 0x54a1 1 7 (-139550024769679) box27686_25_gram71 box27686_25_gram72
private theorem box27686_25_gram70_checked : box27686_25_gram70.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram69_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram70_run box27686_25_gram70_left_eq box27686_25_gram70_right_eq box27686_25_gram71_checked box27686_25_gram72_checked

private theorem box27686_25_gram73_run : box27686_25_gram69_right.bind (run row27686Orientation.signs 0 0x0) = box27686_25_gram69_right :=
  run_from_zero row27686Orientation.signs 0 box27686_25_gram69_right

private def box27686_25_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram69_right 0 0 1 7 (-139550024769679) false).map Grid.toRows)
private def box27686_25_gram73_left : Option (Grid 12) := box27686_25_gram73_leftRows.map Grid.ofRows
private theorem box27686_25_gram73_left_eq : splitChild? row27686Orientation.signs box27686_25_gram69_right 0 0 1 7 (-139550024769679) false = box27686_25_gram73_left := by decide +kernel

private def box27686_25_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram69_right 0 0 1 7 (-139550024769679) true).map Grid.toRows)
private def box27686_25_gram73_right : Option (Grid 12) := box27686_25_gram73_rightRows.map Grid.ofRows
private theorem box27686_25_gram73_right_eq : splitChild? row27686Orientation.signs box27686_25_gram69_right 0 0 1 7 (-139550024769679) true = box27686_25_gram73_right := by decide +kernel

private def box27686_25_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram73_left.bind (run row27686Orientation.signs 16 0x987387a19870974087a380a3a341a04140314371435154a1a471a07197417031))).map Grid.toRows)
private def box27686_25_gram74_run0 : Option (Grid 12) := box27686_25_gram74_run0Rows.map Grid.ofRows
private theorem box27686_25_gram74_run0_eq : (box27686_25_gram73_left.bind (run row27686Orientation.signs 16 0x987387a19870974087a380a3a341a04140314371435154a1a471a07197417031)) = box27686_25_gram74_run0 := by decide +kernel

private theorem box27686_25_gram74_run : box27686_25_gram73_left.bind (run row27686Orientation.signs 16 0x987387a19870974087a380a3a341a04140314371435154a1a471a07197417031) = box27686_25_gram74_run0 :=
  box27686_25_gram74_run0_eq

def box27686_25_gram74 : Tree 12 := .close 16 0x987387a19870974087a380a3a341a04140314371435154a1a471a07197417031
private theorem box27686_25_gram74_checked : box27686_25_gram74.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram73_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram74_run (by decide +kernel)

private def box27686_25_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram73_right.bind (run row27686Orientation.signs 15 0x907497839810807387a187a39741a34191434371437575a154a1a4717031))).map Grid.toRows)
private def box27686_25_gram75_run0 : Option (Grid 12) := box27686_25_gram75_run0Rows.map Grid.ofRows
private theorem box27686_25_gram75_run0_eq : (box27686_25_gram73_right.bind (run row27686Orientation.signs 15 0x907497839810807387a187a39741a34191434371437575a154a1a4717031)) = box27686_25_gram75_run0 := by decide +kernel

private theorem box27686_25_gram75_run : box27686_25_gram73_right.bind (run row27686Orientation.signs 15 0x907497839810807387a187a39741a34191434371437575a154a1a4717031) = box27686_25_gram75_run0 :=
  box27686_25_gram75_run0_eq

def box27686_25_gram75 : Tree 12 := .close 15 0x907497839810807387a187a39741a34191434371437575a154a1a4717031
private theorem box27686_25_gram75_checked : box27686_25_gram75.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram73_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram75_run (by decide +kernel)

def box27686_25_gram73 : Tree 12 := .split 0 0x0 1 7 (-139550024769679) box27686_25_gram74 box27686_25_gram75
private theorem box27686_25_gram73_checked : box27686_25_gram73.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram69_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram73_run box27686_25_gram73_left_eq box27686_25_gram73_right_eq box27686_25_gram74_checked box27686_25_gram75_checked

def box27686_25_gram69 : Tree 12 := .split 0 0x0 1 10 (49816930048273) box27686_25_gram70 box27686_25_gram73
private theorem box27686_25_gram69_checked : box27686_25_gram69.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram68_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram69_run box27686_25_gram69_left_eq box27686_25_gram69_right_eq box27686_25_gram70_checked box27686_25_gram73_checked

private def box27686_25_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram68_right.bind (run row27686Orientation.signs 1 0x9173))).map Grid.toRows)
private def box27686_25_gram76_run0 : Option (Grid 12) := box27686_25_gram76_run0Rows.map Grid.ofRows
private theorem box27686_25_gram76_run0_eq : (box27686_25_gram68_right.bind (run row27686Orientation.signs 1 0x9173)) = box27686_25_gram76_run0 := by decide +kernel

private theorem box27686_25_gram76_run : box27686_25_gram68_right.bind (run row27686Orientation.signs 1 0x9173) = box27686_25_gram76_run0 :=
  box27686_25_gram76_run0_eq

private def box27686_25_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram76_run0 0 0 1 10 (49816930048273) false).map Grid.toRows)
private def box27686_25_gram76_left : Option (Grid 12) := box27686_25_gram76_leftRows.map Grid.ofRows
private theorem box27686_25_gram76_left_eq : splitChild? row27686Orientation.signs box27686_25_gram76_run0 0 0 1 10 (49816930048273) false = box27686_25_gram76_left := by decide +kernel

private def box27686_25_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram76_run0 0 0 1 10 (49816930048273) true).map Grid.toRows)
private def box27686_25_gram76_right : Option (Grid 12) := box27686_25_gram76_rightRows.map Grid.ofRows
private theorem box27686_25_gram76_right_eq : splitChild? row27686Orientation.signs box27686_25_gram76_run0 0 0 1 10 (49816930048273) true = box27686_25_gram76_right := by decide +kernel

private theorem box27686_25_gram77_run : box27686_25_gram76_left.bind (run row27686Orientation.signs 0 0x0) = box27686_25_gram76_left :=
  run_from_zero row27686Orientation.signs 0 box27686_25_gram76_left

private def box27686_25_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram76_left 0 0 1 7 (-139550024769679) false).map Grid.toRows)
private def box27686_25_gram77_left : Option (Grid 12) := box27686_25_gram77_leftRows.map Grid.ofRows
private theorem box27686_25_gram77_left_eq : splitChild? row27686Orientation.signs box27686_25_gram76_left 0 0 1 7 (-139550024769679) false = box27686_25_gram77_left := by decide +kernel

private def box27686_25_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram76_left 0 0 1 7 (-139550024769679) true).map Grid.toRows)
private def box27686_25_gram77_right : Option (Grid 12) := box27686_25_gram77_rightRows.map Grid.ofRows
private theorem box27686_25_gram77_right_eq : splitChild? row27686Orientation.signs box27686_25_gram76_left 0 0 1 7 (-139550024769679) true = box27686_25_gram77_right := by decide +kernel

private def box27686_25_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram77_left.bind (run row27686Orientation.signs 2 0x705275a1))).map Grid.toRows)
private def box27686_25_gram78_run0 : Option (Grid 12) := box27686_25_gram78_run0Rows.map Grid.ofRows
private theorem box27686_25_gram78_run0_eq : (box27686_25_gram77_left.bind (run row27686Orientation.signs 2 0x705275a1)) = box27686_25_gram78_run0 := by decide +kernel

private theorem box27686_25_gram78_run : box27686_25_gram77_left.bind (run row27686Orientation.signs 2 0x705275a1) = box27686_25_gram78_run0 :=
  box27686_25_gram78_run0_eq

def box27686_25_gram78 : Tree 12 := .close 2 0x705275a1
private theorem box27686_25_gram78_checked : box27686_25_gram78.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram77_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram78_run (by decide +kernel)

private def box27686_25_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram77_right.bind (run row27686Orientation.signs 4 0x9740a47197417031))).map Grid.toRows)
private def box27686_25_gram79_run0 : Option (Grid 12) := box27686_25_gram79_run0Rows.map Grid.ofRows
private theorem box27686_25_gram79_run0_eq : (box27686_25_gram77_right.bind (run row27686Orientation.signs 4 0x9740a47197417031)) = box27686_25_gram79_run0 := by decide +kernel

private theorem box27686_25_gram79_run : box27686_25_gram77_right.bind (run row27686Orientation.signs 4 0x9740a47197417031) = box27686_25_gram79_run0 :=
  box27686_25_gram79_run0_eq

private def box27686_25_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram79_run0 0 0 3 7 (7877775931097) false).map Grid.toRows)
private def box27686_25_gram79_left : Option (Grid 12) := box27686_25_gram79_leftRows.map Grid.ofRows
private theorem box27686_25_gram79_left_eq : splitChild? row27686Orientation.signs box27686_25_gram79_run0 0 0 3 7 (7877775931097) false = box27686_25_gram79_left := by decide +kernel

private def box27686_25_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram79_run0 0 0 3 7 (7877775931097) true).map Grid.toRows)
private def box27686_25_gram79_right : Option (Grid 12) := box27686_25_gram79_rightRows.map Grid.ofRows
private theorem box27686_25_gram79_right_eq : splitChild? row27686Orientation.signs box27686_25_gram79_run0 0 0 3 7 (7877775931097) true = box27686_25_gram79_right := by decide +kernel

private def box27686_25_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram79_left.bind (run row27686Orientation.signs 10 0x987387a19871974087a3a3414371439191737031))).map Grid.toRows)
private def box27686_25_gram80_run0 : Option (Grid 12) := box27686_25_gram80_run0Rows.map Grid.ofRows
private theorem box27686_25_gram80_run0_eq : (box27686_25_gram79_left.bind (run row27686Orientation.signs 10 0x987387a19871974087a3a3414371439191737031)) = box27686_25_gram80_run0 := by decide +kernel

private theorem box27686_25_gram80_run : box27686_25_gram79_left.bind (run row27686Orientation.signs 10 0x987387a19871974087a3a3414371439191737031) = box27686_25_gram80_run0 :=
  box27686_25_gram80_run0_eq

def box27686_25_gram80 : Tree 12 := .close 10 0x987387a19871974087a3a3414371439191737031
private theorem box27686_25_gram80_checked : box27686_25_gram80.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram79_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram80_run (by decide +kernel)

private def box27686_25_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram79_right.bind (run row27686Orientation.signs 10 0x987387a19871974087a39173a341437143707031))).map Grid.toRows)
private def box27686_25_gram81_run0 : Option (Grid 12) := box27686_25_gram81_run0Rows.map Grid.ofRows
private theorem box27686_25_gram81_run0_eq : (box27686_25_gram79_right.bind (run row27686Orientation.signs 10 0x987387a19871974087a39173a341437143707031)) = box27686_25_gram81_run0 := by decide +kernel

private theorem box27686_25_gram81_run : box27686_25_gram79_right.bind (run row27686Orientation.signs 10 0x987387a19871974087a39173a341437143707031) = box27686_25_gram81_run0 :=
  box27686_25_gram81_run0_eq

def box27686_25_gram81 : Tree 12 := .close 10 0x987387a19871974087a39173a341437143707031
private theorem box27686_25_gram81_checked : box27686_25_gram81.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram79_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram81_run (by decide +kernel)

def box27686_25_gram79 : Tree 12 := .split 4 0x9740a47197417031 3 7 (7877775931097) box27686_25_gram80 box27686_25_gram81
private theorem box27686_25_gram79_checked : box27686_25_gram79.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram77_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram79_run box27686_25_gram79_left_eq box27686_25_gram79_right_eq box27686_25_gram80_checked box27686_25_gram81_checked

def box27686_25_gram77 : Tree 12 := .split 0 0x0 1 7 (-139550024769679) box27686_25_gram78 box27686_25_gram79
private theorem box27686_25_gram77_checked : box27686_25_gram77.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram76_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram77_run box27686_25_gram77_left_eq box27686_25_gram77_right_eq box27686_25_gram78_checked box27686_25_gram79_checked

private theorem box27686_25_gram82_run : box27686_25_gram76_right.bind (run row27686Orientation.signs 0 0x0) = box27686_25_gram76_right :=
  run_from_zero row27686Orientation.signs 0 box27686_25_gram76_right

private def box27686_25_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram76_right 0 0 1 7 (-139550024769679) false).map Grid.toRows)
private def box27686_25_gram82_left : Option (Grid 12) := box27686_25_gram82_leftRows.map Grid.ofRows
private theorem box27686_25_gram82_left_eq : splitChild? row27686Orientation.signs box27686_25_gram76_right 0 0 1 7 (-139550024769679) false = box27686_25_gram82_left := by decide +kernel

private def box27686_25_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram76_right 0 0 1 7 (-139550024769679) true).map Grid.toRows)
private def box27686_25_gram82_right : Option (Grid 12) := box27686_25_gram82_rightRows.map Grid.ofRows
private theorem box27686_25_gram82_right_eq : splitChild? row27686Orientation.signs box27686_25_gram76_right 0 0 1 7 (-139550024769679) true = box27686_25_gram82_right := by decide +kernel

private def box27686_25_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram82_left.bind (run row27686Orientation.signs 14 0x987387a1987087a380a3a0739073a34143709740a471437197417031))).map Grid.toRows)
private def box27686_25_gram83_run0 : Option (Grid 12) := box27686_25_gram83_run0Rows.map Grid.ofRows
private theorem box27686_25_gram83_run0_eq : (box27686_25_gram82_left.bind (run row27686Orientation.signs 14 0x987387a1987087a380a3a0739073a34143709740a471437197417031)) = box27686_25_gram83_run0 := by decide +kernel

private theorem box27686_25_gram83_run : box27686_25_gram82_left.bind (run row27686Orientation.signs 14 0x987387a1987087a380a3a0739073a34143709740a471437197417031) = box27686_25_gram83_run0 :=
  box27686_25_gram83_run0_eq

def box27686_25_gram83 : Tree 12 := .close 14 0x987387a1987087a380a3a0739073a34143709740a471437197417031
private theorem box27686_25_gram83_checked : box27686_25_gram83.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram82_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram83_run (by decide +kernel)

private def box27686_25_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram82_right.bind (run row27686Orientation.signs 5 0x435154a1a47197417031))).map Grid.toRows)
private def box27686_25_gram84_run0 : Option (Grid 12) := box27686_25_gram84_run0Rows.map Grid.ofRows
private theorem box27686_25_gram84_run0_eq : (box27686_25_gram82_right.bind (run row27686Orientation.signs 5 0x435154a1a47197417031)) = box27686_25_gram84_run0 := by decide +kernel

private theorem box27686_25_gram84_run : box27686_25_gram82_right.bind (run row27686Orientation.signs 5 0x435154a1a47197417031) = box27686_25_gram84_run0 :=
  box27686_25_gram84_run0_eq

private def box27686_25_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram84_run0 0 0 3 7 (7877775931097) false).map Grid.toRows)
private def box27686_25_gram84_left : Option (Grid 12) := box27686_25_gram84_leftRows.map Grid.ofRows
private theorem box27686_25_gram84_left_eq : splitChild? row27686Orientation.signs box27686_25_gram84_run0 0 0 3 7 (7877775931097) false = box27686_25_gram84_left := by decide +kernel

private def box27686_25_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram84_run0 0 0 3 7 (7877775931097) true).map Grid.toRows)
private def box27686_25_gram84_right : Option (Grid 12) := box27686_25_gram84_rightRows.map Grid.ofRows
private theorem box27686_25_gram84_right_eq : splitChild? row27686Orientation.signs box27686_25_gram84_run0 0 0 3 7 (7877775931097) true = box27686_25_gram84_right := by decide +kernel

private def box27686_25_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram84_left.bind (run row27686Orientation.signs 9 0x987387a19871974087a3a341914343717031))).map Grid.toRows)
private def box27686_25_gram85_run0 : Option (Grid 12) := box27686_25_gram85_run0Rows.map Grid.ofRows
private theorem box27686_25_gram85_run0_eq : (box27686_25_gram84_left.bind (run row27686Orientation.signs 9 0x987387a19871974087a3a341914343717031)) = box27686_25_gram85_run0 := by decide +kernel

private theorem box27686_25_gram85_run : box27686_25_gram84_left.bind (run row27686Orientation.signs 9 0x987387a19871974087a3a341914343717031) = box27686_25_gram85_run0 :=
  box27686_25_gram85_run0_eq

def box27686_25_gram85 : Tree 12 := .close 9 0x987387a19871974087a3a341914343717031
private theorem box27686_25_gram85_checked : box27686_25_gram85.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram84_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram85_run (by decide +kernel)

private def box27686_25_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram84_right.bind (run row27686Orientation.signs 10 0x90839873807387a1974087a3a371a34170314370))).map Grid.toRows)
private def box27686_25_gram86_run0 : Option (Grid 12) := box27686_25_gram86_run0Rows.map Grid.ofRows
private theorem box27686_25_gram86_run0_eq : (box27686_25_gram84_right.bind (run row27686Orientation.signs 10 0x90839873807387a1974087a3a371a34170314370)) = box27686_25_gram86_run0 := by decide +kernel

private theorem box27686_25_gram86_run : box27686_25_gram84_right.bind (run row27686Orientation.signs 10 0x90839873807387a1974087a3a371a34170314370) = box27686_25_gram86_run0 :=
  box27686_25_gram86_run0_eq

def box27686_25_gram86 : Tree 12 := .close 10 0x90839873807387a1974087a3a371a34170314370
private theorem box27686_25_gram86_checked : box27686_25_gram86.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram84_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram86_run (by decide +kernel)

def box27686_25_gram84 : Tree 12 := .split 5 0x435154a1a47197417031 3 7 (7877775931097) box27686_25_gram85 box27686_25_gram86
private theorem box27686_25_gram84_checked : box27686_25_gram84.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram82_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram84_run box27686_25_gram84_left_eq box27686_25_gram84_right_eq box27686_25_gram85_checked box27686_25_gram86_checked

def box27686_25_gram82 : Tree 12 := .split 0 0x0 1 7 (-139550024769679) box27686_25_gram83 box27686_25_gram84
private theorem box27686_25_gram82_checked : box27686_25_gram82.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram76_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram82_run box27686_25_gram82_left_eq box27686_25_gram82_right_eq box27686_25_gram83_checked box27686_25_gram84_checked

def box27686_25_gram76 : Tree 12 := .split 1 0x9173 1 10 (49816930048273) box27686_25_gram77 box27686_25_gram82
private theorem box27686_25_gram76_checked : box27686_25_gram76.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram68_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram76_run box27686_25_gram76_left_eq box27686_25_gram76_right_eq box27686_25_gram77_checked box27686_25_gram82_checked

def box27686_25_gram68 : Tree 12 := .split 0 0x0 3 7 (-3928857833464) box27686_25_gram69 box27686_25_gram76
private theorem box27686_25_gram68_checked : box27686_25_gram68.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram66_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram68_run box27686_25_gram68_left_eq box27686_25_gram68_right_eq box27686_25_gram69_checked box27686_25_gram76_checked

def box27686_25_gram66 : Tree 12 := .split 0 0x0 1 7 (-161237282399499) box27686_25_gram67 box27686_25_gram68
private theorem box27686_25_gram66_checked : box27686_25_gram66.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram65_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram66_run box27686_25_gram66_left_eq box27686_25_gram66_right_eq box27686_25_gram67_checked box27686_25_gram68_checked

private theorem box27686_25_gram87_run : box27686_25_gram65_right.bind (run row27686Orientation.signs 0 0x0) = box27686_25_gram65_right :=
  run_from_zero row27686Orientation.signs 0 box27686_25_gram65_right

private def box27686_25_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram65_right 0 0 1 7 (-161237282399499) false).map Grid.toRows)
private def box27686_25_gram87_left : Option (Grid 12) := box27686_25_gram87_leftRows.map Grid.ofRows
private theorem box27686_25_gram87_left_eq : splitChild? row27686Orientation.signs box27686_25_gram65_right 0 0 1 7 (-161237282399499) false = box27686_25_gram87_left := by decide +kernel

private def box27686_25_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram65_right 0 0 1 7 (-161237282399499) true).map Grid.toRows)
private def box27686_25_gram87_right : Option (Grid 12) := box27686_25_gram87_rightRows.map Grid.ofRows
private theorem box27686_25_gram87_right_eq : splitChild? row27686Orientation.signs box27686_25_gram65_right 0 0 1 7 (-161237282399499) true = box27686_25_gram87_right := by decide +kernel

private def box27686_25_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram87_left.bind (run row27686Orientation.signs 32 0xa097a094a9839073a372a271a051a341503198215321a4709740713021303210927391739073a071a251a0517031503173219740713021303210a9745321702150219740923071302130321021a7827132717031))).map Grid.toRows)
private def box27686_25_gram88_run0 : Option (Grid 12) := box27686_25_gram88_run0Rows.map Grid.ofRows
private theorem box27686_25_gram88_run0_eq : (box27686_25_gram87_left.bind (run row27686Orientation.signs 32 0xa097a094a9839073a372a271a051a341503198215321a4709740713021303210927391739073a071a251a0517031503173219740713021303210a9745321702150219740923071302130321021a7827132717031)) = box27686_25_gram88_run0 := by decide +kernel

private def box27686_25_gram88_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram88_run0.bind (run row27686Orientation.signs 10 0xa097a094a9839073a372a271a051a34150319821))).map Grid.toRows)
private def box27686_25_gram88_run32 : Option (Grid 12) := box27686_25_gram88_run32Rows.map Grid.ofRows
private theorem box27686_25_gram88_run32_eq : (box27686_25_gram88_run0.bind (run row27686Orientation.signs 10 0xa097a094a9839073a372a271a051a34150319821)) = box27686_25_gram88_run32 := by decide +kernel

private theorem box27686_25_gram88_run : box27686_25_gram87_left.bind (run row27686Orientation.signs 42 0xa097a094a9839073a372a271a051a341503198215321a4709740713021303210927391739073a071a251a0517031503173219740713021303210a9745321702150219740923071302130321021a7827132717031) = box27686_25_gram88_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0xa097a094a9839073a372a271a051a341503198215321a4709740713021303210927391739073a071a251a0517031503173219740713021303210a9745321702150219740923071302130321021a7827132717031 box27686_25_gram88_run0_eq (box27686_25_gram88_run32_eq)

def box27686_25_gram88 : Tree 12 := .close 42 0xa097a094a9839073a372a271a051a341503198215321a4709740713021303210927391739073a071a251a0517031503173219740713021303210a9745321702150219740923071302130321021a7827132717031
private theorem box27686_25_gram88_checked : box27686_25_gram88.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram87_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram88_run (by decide +kernel)

private def box27686_25_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram87_right.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
private def box27686_25_gram89_run0 : Option (Grid 12) := box27686_25_gram89_run0Rows.map Grid.ofRows
private theorem box27686_25_gram89_run0_eq : (box27686_25_gram87_right.bind (run row27686Orientation.signs 1 0xa471)) = box27686_25_gram89_run0 := by decide +kernel

private theorem box27686_25_gram89_run : box27686_25_gram87_right.bind (run row27686Orientation.signs 1 0xa471) = box27686_25_gram89_run0 :=
  box27686_25_gram89_run0_eq

private def box27686_25_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram89_run0 0 0 3 7 (-3928857833464) false).map Grid.toRows)
private def box27686_25_gram89_left : Option (Grid 12) := box27686_25_gram89_leftRows.map Grid.ofRows
private theorem box27686_25_gram89_left_eq : splitChild? row27686Orientation.signs box27686_25_gram89_run0 0 0 3 7 (-3928857833464) false = box27686_25_gram89_left := by decide +kernel

private def box27686_25_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram89_run0 0 0 3 7 (-3928857833464) true).map Grid.toRows)
private def box27686_25_gram89_right : Option (Grid 12) := box27686_25_gram89_rightRows.map Grid.ofRows
private theorem box27686_25_gram89_right_eq : splitChild? row27686Orientation.signs box27686_25_gram89_run0 0 0 3 7 (-3928857833464) true = box27686_25_gram89_right := by decide +kernel

private theorem box27686_25_gram90_run : box27686_25_gram89_left.bind (run row27686Orientation.signs 0 0x0) = box27686_25_gram89_left :=
  run_from_zero row27686Orientation.signs 0 box27686_25_gram89_left

private def box27686_25_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram89_left 0 0 1 10 (95180821442663) false).map Grid.toRows)
private def box27686_25_gram90_left : Option (Grid 12) := box27686_25_gram90_leftRows.map Grid.ofRows
private theorem box27686_25_gram90_left_eq : splitChild? row27686Orientation.signs box27686_25_gram89_left 0 0 1 10 (95180821442663) false = box27686_25_gram90_left := by decide +kernel

private def box27686_25_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram89_left 0 0 1 10 (95180821442663) true).map Grid.toRows)
private def box27686_25_gram90_right : Option (Grid 12) := box27686_25_gram90_rightRows.map Grid.ofRows
private theorem box27686_25_gram90_right_eq : splitChild? row27686Orientation.signs box27686_25_gram89_left 0 0 1 10 (95180821442663) true = box27686_25_gram90_right := by decide +kernel

private def box27686_25_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram90_left.bind (run row27686Orientation.signs 4 0x435154a1a471a941))).map Grid.toRows)
private def box27686_25_gram91_run0 : Option (Grid 12) := box27686_25_gram91_run0Rows.map Grid.ofRows
private theorem box27686_25_gram91_run0_eq : (box27686_25_gram90_left.bind (run row27686Orientation.signs 4 0x435154a1a471a941)) = box27686_25_gram91_run0 := by decide +kernel

private theorem box27686_25_gram91_run : box27686_25_gram90_left.bind (run row27686Orientation.signs 4 0x435154a1a471a941) = box27686_25_gram91_run0 :=
  box27686_25_gram91_run0_eq

private def box27686_25_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram91_run0 0 0 1 7 (-139550024769679) false).map Grid.toRows)
private def box27686_25_gram91_left : Option (Grid 12) := box27686_25_gram91_leftRows.map Grid.ofRows
private theorem box27686_25_gram91_left_eq : splitChild? row27686Orientation.signs box27686_25_gram91_run0 0 0 1 7 (-139550024769679) false = box27686_25_gram91_left := by decide +kernel

private def box27686_25_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram91_run0 0 0 1 7 (-139550024769679) true).map Grid.toRows)
private def box27686_25_gram91_right : Option (Grid 12) := box27686_25_gram91_rightRows.map Grid.ofRows
private theorem box27686_25_gram91_right_eq : splitChild? row27686Orientation.signs box27686_25_gram91_run0 0 0 1 7 (-139550024769679) true = box27686_25_gram91_right := by decide +kernel

private def box27686_25_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram91_left.bind (run row27686Orientation.signs 19 0xa19791a4a98391739870a940974087a380a3a0739073a341a04140319740a471437197417031))).map Grid.toRows)
private def box27686_25_gram92_run0 : Option (Grid 12) := box27686_25_gram92_run0Rows.map Grid.ofRows
private theorem box27686_25_gram92_run0_eq : (box27686_25_gram91_left.bind (run row27686Orientation.signs 19 0xa19791a4a98391739870a940974087a380a3a0739073a341a04140319740a471437197417031)) = box27686_25_gram92_run0 := by decide +kernel

private theorem box27686_25_gram92_run : box27686_25_gram91_left.bind (run row27686Orientation.signs 19 0xa19791a4a98391739870a940974087a380a3a0739073a341a04140319740a471437197417031) = box27686_25_gram92_run0 :=
  box27686_25_gram92_run0_eq

def box27686_25_gram92 : Tree 12 := .close 19 0xa19791a4a98391739870a940974087a380a3a0739073a341a04140319740a471437197417031
private theorem box27686_25_gram92_checked : box27686_25_gram92.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram91_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram92_run (by decide +kernel)

private def box27686_25_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram91_right.bind (run row27686Orientation.signs 13 0x817484939873987087a1974087a39741a3419143a47143717031))).map Grid.toRows)
private def box27686_25_gram93_run0 : Option (Grid 12) := box27686_25_gram93_run0Rows.map Grid.ofRows
private theorem box27686_25_gram93_run0_eq : (box27686_25_gram91_right.bind (run row27686Orientation.signs 13 0x817484939873987087a1974087a39741a3419143a47143717031)) = box27686_25_gram93_run0 := by decide +kernel

private theorem box27686_25_gram93_run : box27686_25_gram91_right.bind (run row27686Orientation.signs 13 0x817484939873987087a1974087a39741a3419143a47143717031) = box27686_25_gram93_run0 :=
  box27686_25_gram93_run0_eq

def box27686_25_gram93 : Tree 12 := .close 13 0x817484939873987087a1974087a39741a3419143a47143717031
private theorem box27686_25_gram93_checked : box27686_25_gram93.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram91_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram93_run (by decide +kernel)

def box27686_25_gram91 : Tree 12 := .split 4 0x435154a1a471a941 1 7 (-139550024769679) box27686_25_gram92 box27686_25_gram93
private theorem box27686_25_gram91_checked : box27686_25_gram91.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram90_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram91_run box27686_25_gram91_left_eq box27686_25_gram91_right_eq box27686_25_gram92_checked box27686_25_gram93_checked

private def box27686_25_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram90_right.bind (run row27686Orientation.signs 4 0x437575a154a1a941))).map Grid.toRows)
private def box27686_25_gram94_run0 : Option (Grid 12) := box27686_25_gram94_run0Rows.map Grid.ofRows
private theorem box27686_25_gram94_run0_eq : (box27686_25_gram90_right.bind (run row27686Orientation.signs 4 0x437575a154a1a941)) = box27686_25_gram94_run0 := by decide +kernel

private theorem box27686_25_gram94_run : box27686_25_gram90_right.bind (run row27686Orientation.signs 4 0x437575a154a1a941) = box27686_25_gram94_run0 :=
  box27686_25_gram94_run0_eq

private def box27686_25_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram94_run0 0 0 1 7 (-139550024769679) false).map Grid.toRows)
private def box27686_25_gram94_left : Option (Grid 12) := box27686_25_gram94_leftRows.map Grid.ofRows
private theorem box27686_25_gram94_left_eq : splitChild? row27686Orientation.signs box27686_25_gram94_run0 0 0 1 7 (-139550024769679) false = box27686_25_gram94_left := by decide +kernel

private def box27686_25_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram94_run0 0 0 1 7 (-139550024769679) true).map Grid.toRows)
private def box27686_25_gram94_right : Option (Grid 12) := box27686_25_gram94_rightRows.map Grid.ofRows
private theorem box27686_25_gram94_right_eq : splitChild? row27686Orientation.signs box27686_25_gram94_run0 0 0 1 7 (-139550024769679) true = box27686_25_gram94_right := by decide +kernel

private def box27686_25_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram94_left.bind (run row27686Orientation.signs 11 0x974080a39073a341a04140319740a471437197417031))).map Grid.toRows)
private def box27686_25_gram95_run0 : Option (Grid 12) := box27686_25_gram95_run0Rows.map Grid.ofRows
private theorem box27686_25_gram95_run0_eq : (box27686_25_gram94_left.bind (run row27686Orientation.signs 11 0x974080a39073a341a04140319740a471437197417031)) = box27686_25_gram95_run0 := by decide +kernel

private theorem box27686_25_gram95_run : box27686_25_gram94_left.bind (run row27686Orientation.signs 11 0x974080a39073a341a04140319740a471437197417031) = box27686_25_gram95_run0 :=
  box27686_25_gram95_run0_eq

private def box27686_25_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram95_run0 0 0 3 7 (-15735491598025) false).map Grid.toRows)
private def box27686_25_gram95_left : Option (Grid 12) := box27686_25_gram95_leftRows.map Grid.ofRows
private theorem box27686_25_gram95_left_eq : splitChild? row27686Orientation.signs box27686_25_gram95_run0 0 0 3 7 (-15735491598025) false = box27686_25_gram95_left := by decide +kernel

private def box27686_25_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram95_run0 0 0 3 7 (-15735491598025) true).map Grid.toRows)
private def box27686_25_gram95_right : Option (Grid 12) := box27686_25_gram95_rightRows.map Grid.ofRows
private theorem box27686_25_gram95_right_eq : splitChild? row27686Orientation.signs box27686_25_gram95_run0 0 0 3 7 (-15735491598025) true = box27686_25_gram95_right := by decide +kernel

private def box27686_25_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram95_left.bind (run row27686Orientation.signs 32 0x30a7a397a097a387a09497a387a38793a983a3417031a4909870a94073a887a380a38793a983a0838091a341a4909870a940974087a380a3a983a083917390738091a341a04140319870974087a391739073807343717031))).map Grid.toRows)
private def box27686_25_gram96_run0 : Option (Grid 12) := box27686_25_gram96_run0Rows.map Grid.ofRows
private theorem box27686_25_gram96_run0_eq : (box27686_25_gram95_left.bind (run row27686Orientation.signs 32 0x30a7a397a097a387a09497a387a38793a983a3417031a4909870a94073a887a380a38793a983a0838091a341a4909870a940974087a380a3a983a083917390738091a341a04140319870974087a391739073807343717031)) = box27686_25_gram96_run0 := by decide +kernel

private def box27686_25_gram96_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram96_run0.bind (run row27686Orientation.signs 12 0x30a7a397a097a387a09497a387a38793a983a3417031a490))).map Grid.toRows)
private def box27686_25_gram96_run32 : Option (Grid 12) := box27686_25_gram96_run32Rows.map Grid.ofRows
private theorem box27686_25_gram96_run32_eq : (box27686_25_gram96_run0.bind (run row27686Orientation.signs 12 0x30a7a397a097a387a09497a387a38793a983a3417031a490)) = box27686_25_gram96_run32 := by decide +kernel

private theorem box27686_25_gram96_run : box27686_25_gram95_left.bind (run row27686Orientation.signs 44 0x30a7a397a097a387a09497a387a38793a983a3417031a4909870a94073a887a380a38793a983a0838091a341a4909870a940974087a380a3a983a083917390738091a341a04140319870974087a391739073807343717031) = box27686_25_gram96_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x30a7a397a097a387a09497a387a38793a983a3417031a4909870a94073a887a380a38793a983a0838091a341a4909870a940974087a380a3a983a083917390738091a341a04140319870974087a391739073807343717031 box27686_25_gram96_run0_eq (box27686_25_gram96_run32_eq)

def box27686_25_gram96 : Tree 12 := .close 44 0x30a7a397a097a387a09497a387a38793a983a3417031a4909870a94073a887a380a38793a983a0838091a341a4909870a940974087a380a3a983a083917390738091a341a04140319870974087a391739073807343717031
private theorem box27686_25_gram96_checked : box27686_25_gram96.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram95_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram96_run (by decide +kernel)

private def box27686_25_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram95_right.bind (run row27686Orientation.signs 8 0x73a88793987090738073974087a37031))).map Grid.toRows)
private def box27686_25_gram97_run0 : Option (Grid 12) := box27686_25_gram97_run0Rows.map Grid.ofRows
private theorem box27686_25_gram97_run0_eq : (box27686_25_gram95_right.bind (run row27686Orientation.signs 8 0x73a88793987090738073974087a37031)) = box27686_25_gram97_run0 := by decide +kernel

private theorem box27686_25_gram97_run : box27686_25_gram95_right.bind (run row27686Orientation.signs 8 0x73a88793987090738073974087a37031) = box27686_25_gram97_run0 :=
  box27686_25_gram97_run0_eq

def box27686_25_gram97 : Tree 12 := .close 8 0x73a88793987090738073974087a37031
private theorem box27686_25_gram97_checked : box27686_25_gram97.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram95_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram97_run (by decide +kernel)

def box27686_25_gram95 : Tree 12 := .split 11 0x974080a39073a341a04140319740a471437197417031 3 7 (-15735491598025) box27686_25_gram96 box27686_25_gram97
private theorem box27686_25_gram95_checked : box27686_25_gram95.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram94_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram95_run box27686_25_gram95_left_eq box27686_25_gram95_right_eq box27686_25_gram96_checked box27686_25_gram97_checked

private def box27686_25_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram94_right.bind (run row27686Orientation.signs 5 0x974140319143a4714371))).map Grid.toRows)
private def box27686_25_gram98_run0 : Option (Grid 12) := box27686_25_gram98_run0Rows.map Grid.ofRows
private theorem box27686_25_gram98_run0_eq : (box27686_25_gram94_right.bind (run row27686Orientation.signs 5 0x974140319143a4714371)) = box27686_25_gram98_run0 := by decide +kernel

private theorem box27686_25_gram98_run : box27686_25_gram94_right.bind (run row27686Orientation.signs 5 0x974140319143a4714371) = box27686_25_gram98_run0 :=
  box27686_25_gram98_run0_eq

private def box27686_25_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram98_run0 0 0 3 7 (-15735491598025) false).map Grid.toRows)
private def box27686_25_gram98_left : Option (Grid 12) := box27686_25_gram98_leftRows.map Grid.ofRows
private theorem box27686_25_gram98_left_eq : splitChild? row27686Orientation.signs box27686_25_gram98_run0 0 0 3 7 (-15735491598025) false = box27686_25_gram98_left := by decide +kernel

private def box27686_25_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram98_run0 0 0 3 7 (-15735491598025) true).map Grid.toRows)
private def box27686_25_gram98_right : Option (Grid 12) := box27686_25_gram98_rightRows.map Grid.ofRows
private theorem box27686_25_gram98_right_eq : splitChild? row27686Orientation.signs box27686_25_gram98_run0 0 0 3 7 (-15735491598025) true = box27686_25_gram98_right := by decide +kernel

private def box27686_25_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram98_left.bind (run row27686Orientation.signs 7 0x9740914091734031974043717031))).map Grid.toRows)
private def box27686_25_gram99_run0 : Option (Grid 12) := box27686_25_gram99_run0Rows.map Grid.ofRows
private theorem box27686_25_gram99_run0_eq : (box27686_25_gram98_left.bind (run row27686Orientation.signs 7 0x9740914091734031974043717031)) = box27686_25_gram99_run0 := by decide +kernel

private theorem box27686_25_gram99_run : box27686_25_gram98_left.bind (run row27686Orientation.signs 7 0x9740914091734031974043717031) = box27686_25_gram99_run0 :=
  box27686_25_gram99_run0_eq

private def box27686_25_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram99_run0 0 0 1 10 (106521794291261) false).map Grid.toRows)
private def box27686_25_gram99_left : Option (Grid 12) := box27686_25_gram99_leftRows.map Grid.ofRows
private theorem box27686_25_gram99_left_eq : splitChild? row27686Orientation.signs box27686_25_gram99_run0 0 0 1 10 (106521794291261) false = box27686_25_gram99_left := by decide +kernel

private def box27686_25_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram99_run0 0 0 1 10 (106521794291261) true).map Grid.toRows)
private def box27686_25_gram99_right : Option (Grid 12) := box27686_25_gram99_rightRows.map Grid.ofRows
private theorem box27686_25_gram99_right_eq : splitChild? row27686Orientation.signs box27686_25_gram99_run0 0 0 1 10 (106521794291261) true = box27686_25_gram99_right := by decide +kernel

private def box27686_25_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram99_left.bind (run row27686Orientation.signs 12 0xa094a983a083987387a1a341987087a380a3a471a341a041))).map Grid.toRows)
private def box27686_25_gram100_run0 : Option (Grid 12) := box27686_25_gram100_run0Rows.map Grid.ofRows
private theorem box27686_25_gram100_run0_eq : (box27686_25_gram99_left.bind (run row27686Orientation.signs 12 0xa094a983a083987387a1a341987087a380a3a471a341a041)) = box27686_25_gram100_run0 := by decide +kernel

private theorem box27686_25_gram100_run : box27686_25_gram99_left.bind (run row27686Orientation.signs 12 0xa094a983a083987387a1a341987087a380a3a471a341a041) = box27686_25_gram100_run0 :=
  box27686_25_gram100_run0_eq

def box27686_25_gram100 : Tree 12 := .close 12 0xa094a983a083987387a1a341987087a380a3a471a341a041
private theorem box27686_25_gram100_checked : box27686_25_gram100.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram99_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram100_run (by decide +kernel)

private def box27686_25_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram99_right.bind (run row27686Orientation.signs 7 0x73a887939871a34187a3a471a341))).map Grid.toRows)
private def box27686_25_gram101_run0 : Option (Grid 12) := box27686_25_gram101_run0Rows.map Grid.ofRows
private theorem box27686_25_gram101_run0_eq : (box27686_25_gram99_right.bind (run row27686Orientation.signs 7 0x73a887939871a34187a3a471a341)) = box27686_25_gram101_run0 := by decide +kernel

private theorem box27686_25_gram101_run : box27686_25_gram99_right.bind (run row27686Orientation.signs 7 0x73a887939871a34187a3a471a341) = box27686_25_gram101_run0 :=
  box27686_25_gram101_run0_eq

def box27686_25_gram101 : Tree 12 := .close 7 0x73a887939871a34187a3a471a341
private theorem box27686_25_gram101_checked : box27686_25_gram101.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram99_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram101_run (by decide +kernel)

def box27686_25_gram99 : Tree 12 := .split 7 0x9740914091734031974043717031 1 10 (106521794291261) box27686_25_gram100 box27686_25_gram101
private theorem box27686_25_gram99_checked : box27686_25_gram99.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram98_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram99_run box27686_25_gram99_left_eq box27686_25_gram99_right_eq box27686_25_gram100_checked box27686_25_gram101_checked

private def box27686_25_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram98_right.bind (run row27686Orientation.signs 3 0x917397407031))).map Grid.toRows)
private def box27686_25_gram102_run0 : Option (Grid 12) := box27686_25_gram102_run0Rows.map Grid.ofRows
private theorem box27686_25_gram102_run0_eq : (box27686_25_gram98_right.bind (run row27686Orientation.signs 3 0x917397407031)) = box27686_25_gram102_run0 := by decide +kernel

private theorem box27686_25_gram102_run : box27686_25_gram98_right.bind (run row27686Orientation.signs 3 0x917397407031) = box27686_25_gram102_run0 :=
  box27686_25_gram102_run0_eq

private def box27686_25_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram102_run0 0 0 1 10 (106521794291261) false).map Grid.toRows)
private def box27686_25_gram102_left : Option (Grid 12) := box27686_25_gram102_leftRows.map Grid.ofRows
private theorem box27686_25_gram102_left_eq : splitChild? row27686Orientation.signs box27686_25_gram102_run0 0 0 1 10 (106521794291261) false = box27686_25_gram102_left := by decide +kernel

private def box27686_25_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram102_run0 0 0 1 10 (106521794291261) true).map Grid.toRows)
private def box27686_25_gram102_right : Option (Grid 12) := box27686_25_gram102_rightRows.map Grid.ofRows
private theorem box27686_25_gram102_right_eq : splitChild? row27686Orientation.signs box27686_25_gram102_run0 0 0 1 10 (106521794291261) true = box27686_25_gram102_right := by decide +kernel

private def box27686_25_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram102_left.bind (run row27686Orientation.signs 10 0xa094a9839873a0739871a341a04187a3a471a341))).map Grid.toRows)
private def box27686_25_gram103_run0 : Option (Grid 12) := box27686_25_gram103_run0Rows.map Grid.ofRows
private theorem box27686_25_gram103_run0_eq : (box27686_25_gram102_left.bind (run row27686Orientation.signs 10 0xa094a9839873a0739871a341a04187a3a471a341)) = box27686_25_gram103_run0 := by decide +kernel

private theorem box27686_25_gram103_run : box27686_25_gram102_left.bind (run row27686Orientation.signs 10 0xa094a9839873a0739871a341a04187a3a471a341) = box27686_25_gram103_run0 :=
  box27686_25_gram103_run0_eq

def box27686_25_gram103 : Tree 12 := .close 10 0xa094a9839873a0739871a341a04187a3a471a341
private theorem box27686_25_gram103_checked : box27686_25_gram103.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram102_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram103_run (by decide +kernel)

private def box27686_25_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram102_right.bind (run row27686Orientation.signs 28 0xa087a09470948793a98397839873807387a1a341a490a940984084a787a380a387938493a9839871a051a341a041504187a354a1a471a341))).map Grid.toRows)
private def box27686_25_gram104_run0 : Option (Grid 12) := box27686_25_gram104_run0Rows.map Grid.ofRows
private theorem box27686_25_gram104_run0_eq : (box27686_25_gram102_right.bind (run row27686Orientation.signs 28 0xa087a09470948793a98397839873807387a1a341a490a940984084a787a380a387938493a9839871a051a341a041504187a354a1a471a341)) = box27686_25_gram104_run0 := by decide +kernel

private theorem box27686_25_gram104_run : box27686_25_gram102_right.bind (run row27686Orientation.signs 28 0xa087a09470948793a98397839873807387a1a341a490a940984084a787a380a387938493a9839871a051a341a041504187a354a1a471a341) = box27686_25_gram104_run0 :=
  box27686_25_gram104_run0_eq

def box27686_25_gram104 : Tree 12 := .close 28 0xa087a09470948793a98397839873807387a1a341a490a940984084a787a380a387938493a9839871a051a341a041504187a354a1a471a341
private theorem box27686_25_gram104_checked : box27686_25_gram104.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram102_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram104_run (by decide +kernel)

def box27686_25_gram102 : Tree 12 := .split 3 0x917397407031 1 10 (106521794291261) box27686_25_gram103 box27686_25_gram104
private theorem box27686_25_gram102_checked : box27686_25_gram102.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram98_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram102_run box27686_25_gram102_left_eq box27686_25_gram102_right_eq box27686_25_gram103_checked box27686_25_gram104_checked

def box27686_25_gram98 : Tree 12 := .split 5 0x974140319143a4714371 3 7 (-15735491598025) box27686_25_gram99 box27686_25_gram102
private theorem box27686_25_gram98_checked : box27686_25_gram98.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram94_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram98_run box27686_25_gram98_left_eq box27686_25_gram98_right_eq box27686_25_gram99_checked box27686_25_gram102_checked

def box27686_25_gram94 : Tree 12 := .split 4 0x437575a154a1a941 1 7 (-139550024769679) box27686_25_gram95 box27686_25_gram98
private theorem box27686_25_gram94_checked : box27686_25_gram94.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram90_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram94_run box27686_25_gram94_left_eq box27686_25_gram94_right_eq box27686_25_gram95_checked box27686_25_gram98_checked

def box27686_25_gram90 : Tree 12 := .split 0 0x0 1 10 (95180821442663) box27686_25_gram91 box27686_25_gram94
private theorem box27686_25_gram90_checked : box27686_25_gram90.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram89_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram90_run box27686_25_gram90_left_eq box27686_25_gram90_right_eq box27686_25_gram91_checked box27686_25_gram94_checked

private def box27686_25_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram89_right.bind (run row27686Orientation.signs 1 0x9173))).map Grid.toRows)
private def box27686_25_gram105_run0 : Option (Grid 12) := box27686_25_gram105_run0Rows.map Grid.ofRows
private theorem box27686_25_gram105_run0_eq : (box27686_25_gram89_right.bind (run row27686Orientation.signs 1 0x9173)) = box27686_25_gram105_run0 := by decide +kernel

private theorem box27686_25_gram105_run : box27686_25_gram89_right.bind (run row27686Orientation.signs 1 0x9173) = box27686_25_gram105_run0 :=
  box27686_25_gram105_run0_eq

private def box27686_25_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram105_run0 0 0 1 10 (95180821442663) false).map Grid.toRows)
private def box27686_25_gram105_left : Option (Grid 12) := box27686_25_gram105_leftRows.map Grid.ofRows
private theorem box27686_25_gram105_left_eq : splitChild? row27686Orientation.signs box27686_25_gram105_run0 0 0 1 10 (95180821442663) false = box27686_25_gram105_left := by decide +kernel

private def box27686_25_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram105_run0 0 0 1 10 (95180821442663) true).map Grid.toRows)
private def box27686_25_gram105_right : Option (Grid 12) := box27686_25_gram105_rightRows.map Grid.ofRows
private theorem box27686_25_gram105_right_eq : splitChild? row27686Orientation.signs box27686_25_gram105_run0 0 0 1 10 (95180821442663) true = box27686_25_gram105_right := by decide +kernel

private def box27686_25_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram105_left.bind (run row27686Orientation.signs 3 0x435154a1a471))).map Grid.toRows)
private def box27686_25_gram106_run0 : Option (Grid 12) := box27686_25_gram106_run0Rows.map Grid.ofRows
private theorem box27686_25_gram106_run0_eq : (box27686_25_gram105_left.bind (run row27686Orientation.signs 3 0x435154a1a471)) = box27686_25_gram106_run0 := by decide +kernel

private theorem box27686_25_gram106_run : box27686_25_gram105_left.bind (run row27686Orientation.signs 3 0x435154a1a471) = box27686_25_gram106_run0 :=
  box27686_25_gram106_run0_eq

private def box27686_25_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram106_run0 0 0 1 7 (-139550024769679) false).map Grid.toRows)
private def box27686_25_gram106_left : Option (Grid 12) := box27686_25_gram106_leftRows.map Grid.ofRows
private theorem box27686_25_gram106_left_eq : splitChild? row27686Orientation.signs box27686_25_gram106_run0 0 0 1 7 (-139550024769679) false = box27686_25_gram106_left := by decide +kernel

private def box27686_25_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram106_run0 0 0 1 7 (-139550024769679) true).map Grid.toRows)
private def box27686_25_gram106_right : Option (Grid 12) := box27686_25_gram106_rightRows.map Grid.ofRows
private theorem box27686_25_gram106_right_eq : splitChild? row27686Orientation.signs box27686_25_gram106_run0 0 0 1 7 (-139550024769679) true = box27686_25_gram106_right := by decide +kernel

private def box27686_25_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram106_left.bind (run row27686Orientation.signs 19 0xa094a983987090738073a3414031974087a3a0734371a941a34140314370a471437197417031))).map Grid.toRows)
private def box27686_25_gram107_run0 : Option (Grid 12) := box27686_25_gram107_run0Rows.map Grid.ofRows
private theorem box27686_25_gram107_run0_eq : (box27686_25_gram106_left.bind (run row27686Orientation.signs 19 0xa094a983987090738073a3414031974087a3a0734371a941a34140314370a471437197417031)) = box27686_25_gram107_run0 := by decide +kernel

private theorem box27686_25_gram107_run : box27686_25_gram106_left.bind (run row27686Orientation.signs 19 0xa094a983987090738073a3414031974087a3a0734371a941a34140314370a471437197417031) = box27686_25_gram107_run0 :=
  box27686_25_gram107_run0_eq

def box27686_25_gram107 : Tree 12 := .close 19 0xa094a983987090738073a3414031974087a3a0734371a941a34140314370a471437197417031
private theorem box27686_25_gram107_checked : box27686_25_gram107.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram106_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram107_run (by decide +kernel)

private def box27686_25_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram106_right.bind (run row27686Orientation.signs 16 0x817484718741849098708473807387a1974087a3a3418493a471437197417031))).map Grid.toRows)
private def box27686_25_gram108_run0 : Option (Grid 12) := box27686_25_gram108_run0Rows.map Grid.ofRows
private theorem box27686_25_gram108_run0_eq : (box27686_25_gram106_right.bind (run row27686Orientation.signs 16 0x817484718741849098708473807387a1974087a3a3418493a471437197417031)) = box27686_25_gram108_run0 := by decide +kernel

private theorem box27686_25_gram108_run : box27686_25_gram106_right.bind (run row27686Orientation.signs 16 0x817484718741849098708473807387a1974087a3a3418493a471437197417031) = box27686_25_gram108_run0 :=
  box27686_25_gram108_run0_eq

def box27686_25_gram108 : Tree 12 := .close 16 0x817484718741849098708473807387a1974087a3a3418493a471437197417031
private theorem box27686_25_gram108_checked : box27686_25_gram108.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram106_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram108_run (by decide +kernel)

def box27686_25_gram106 : Tree 12 := .split 3 0x435154a1a471 1 7 (-139550024769679) box27686_25_gram107 box27686_25_gram108
private theorem box27686_25_gram106_checked : box27686_25_gram106.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram105_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram106_run box27686_25_gram106_left_eq box27686_25_gram106_right_eq box27686_25_gram107_checked box27686_25_gram108_checked

private def box27686_25_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram105_right.bind (run row27686Orientation.signs 3 0x435154a1a941))).map Grid.toRows)
private def box27686_25_gram109_run0 : Option (Grid 12) := box27686_25_gram109_run0Rows.map Grid.ofRows
private theorem box27686_25_gram109_run0_eq : (box27686_25_gram105_right.bind (run row27686Orientation.signs 3 0x435154a1a941)) = box27686_25_gram109_run0 := by decide +kernel

private theorem box27686_25_gram109_run : box27686_25_gram105_right.bind (run row27686Orientation.signs 3 0x435154a1a941) = box27686_25_gram109_run0 :=
  box27686_25_gram109_run0_eq

private def box27686_25_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram109_run0 0 0 1 7 (-139550024769679) false).map Grid.toRows)
private def box27686_25_gram109_left : Option (Grid 12) := box27686_25_gram109_leftRows.map Grid.ofRows
private theorem box27686_25_gram109_left_eq : splitChild? row27686Orientation.signs box27686_25_gram109_run0 0 0 1 7 (-139550024769679) false = box27686_25_gram109_left := by decide +kernel

private def box27686_25_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram109_run0 0 0 1 7 (-139550024769679) true).map Grid.toRows)
private def box27686_25_gram109_right : Option (Grid 12) := box27686_25_gram109_rightRows.map Grid.ofRows
private theorem box27686_25_gram109_right_eq : splitChild? row27686Orientation.signs box27686_25_gram109_run0 0 0 1 7 (-139550024769679) true = box27686_25_gram109_right := by decide +kernel

private def box27686_25_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram109_left.bind (run row27686Orientation.signs 13 0x974087a39073a051a34140319740507375a1a471437197417031))).map Grid.toRows)
private def box27686_25_gram110_run0 : Option (Grid 12) := box27686_25_gram110_run0Rows.map Grid.ofRows
private theorem box27686_25_gram110_run0_eq : (box27686_25_gram109_left.bind (run row27686Orientation.signs 13 0x974087a39073a051a34140319740507375a1a471437197417031)) = box27686_25_gram110_run0 := by decide +kernel

private theorem box27686_25_gram110_run : box27686_25_gram109_left.bind (run row27686Orientation.signs 13 0x974087a39073a051a34140319740507375a1a471437197417031) = box27686_25_gram110_run0 :=
  box27686_25_gram110_run0_eq

private def box27686_25_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram110_run0 0 0 3 7 (7877775931097) false).map Grid.toRows)
private def box27686_25_gram110_left : Option (Grid 12) := box27686_25_gram110_leftRows.map Grid.ofRows
private theorem box27686_25_gram110_left_eq : splitChild? row27686Orientation.signs box27686_25_gram110_run0 0 0 3 7 (7877775931097) false = box27686_25_gram110_left := by decide +kernel

private def box27686_25_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram110_run0 0 0 3 7 (7877775931097) true).map Grid.toRows)
private def box27686_25_gram110_right : Option (Grid 12) := box27686_25_gram110_rightRows.map Grid.ofRows
private theorem box27686_25_gram110_right_eq : splitChild? row27686Orientation.signs box27686_25_gram110_run0 0 0 3 7 (7877775931097) true = box27686_25_gram110_right := by decide +kernel

private def box27686_25_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram110_left.bind (run row27686Orientation.signs 26 0xa087a09487a38793a9838073a341a4909870a940974087a38793a98390738073a34140319870974087a3a0739073807343717031))).map Grid.toRows)
private def box27686_25_gram111_run0 : Option (Grid 12) := box27686_25_gram111_run0Rows.map Grid.ofRows
private theorem box27686_25_gram111_run0_eq : (box27686_25_gram110_left.bind (run row27686Orientation.signs 26 0xa087a09487a38793a9838073a341a4909870a940974087a38793a98390738073a34140319870974087a3a0739073807343717031)) = box27686_25_gram111_run0 := by decide +kernel

private theorem box27686_25_gram111_run : box27686_25_gram110_left.bind (run row27686Orientation.signs 26 0xa087a09487a38793a9838073a341a4909870a940974087a38793a98390738073a34140319870974087a3a0739073807343717031) = box27686_25_gram111_run0 :=
  box27686_25_gram111_run0_eq

def box27686_25_gram111 : Tree 12 := .close 26 0xa087a09487a38793a9838073a341a4909870a940974087a38793a98390738073a34140319870974087a3a0739073807343717031
private theorem box27686_25_gram111_checked : box27686_25_gram111.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram110_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram111_run (by decide +kernel)

private def box27686_25_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram110_right.bind (run row27686Orientation.signs 10 0x73a88793a3419870974087a39073807343717031))).map Grid.toRows)
private def box27686_25_gram112_run0 : Option (Grid 12) := box27686_25_gram112_run0Rows.map Grid.ofRows
private theorem box27686_25_gram112_run0_eq : (box27686_25_gram110_right.bind (run row27686Orientation.signs 10 0x73a88793a3419870974087a39073807343717031)) = box27686_25_gram112_run0 := by decide +kernel

private theorem box27686_25_gram112_run : box27686_25_gram110_right.bind (run row27686Orientation.signs 10 0x73a88793a3419870974087a39073807343717031) = box27686_25_gram112_run0 :=
  box27686_25_gram112_run0_eq

def box27686_25_gram112 : Tree 12 := .close 10 0x73a88793a3419870974087a39073807343717031
private theorem box27686_25_gram112_checked : box27686_25_gram112.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram110_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram112_run (by decide +kernel)

def box27686_25_gram110 : Tree 12 := .split 13 0x974087a39073a051a34140319740507375a1a471437197417031 3 7 (7877775931097) box27686_25_gram111 box27686_25_gram112
private theorem box27686_25_gram110_checked : box27686_25_gram110.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram109_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram110_run box27686_25_gram110_left_eq box27686_25_gram110_right_eq box27686_25_gram111_checked box27686_25_gram112_checked

private def box27686_25_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram109_right.bind (run row27686Orientation.signs 4 0xa34175a1a4719741))).map Grid.toRows)
private def box27686_25_gram113_run0 : Option (Grid 12) := box27686_25_gram113_run0Rows.map Grid.ofRows
private theorem box27686_25_gram113_run0_eq : (box27686_25_gram109_right.bind (run row27686Orientation.signs 4 0xa34175a1a4719741)) = box27686_25_gram113_run0 := by decide +kernel

private theorem box27686_25_gram113_run : box27686_25_gram109_right.bind (run row27686Orientation.signs 4 0xa34175a1a4719741) = box27686_25_gram113_run0 :=
  box27686_25_gram113_run0_eq

private def box27686_25_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram113_run0 0 0 3 7 (7877775931097) false).map Grid.toRows)
private def box27686_25_gram113_left : Option (Grid 12) := box27686_25_gram113_leftRows.map Grid.ofRows
private theorem box27686_25_gram113_left_eq : splitChild? row27686Orientation.signs box27686_25_gram113_run0 0 0 3 7 (7877775931097) false = box27686_25_gram113_left := by decide +kernel

private def box27686_25_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram113_run0 0 0 3 7 (7877775931097) true).map Grid.toRows)
private def box27686_25_gram113_right : Option (Grid 12) := box27686_25_gram113_rightRows.map Grid.ofRows
private theorem box27686_25_gram113_right_eq : splitChild? row27686Orientation.signs box27686_25_gram113_run0 0 0 3 7 (7877775931097) true = box27686_25_gram113_right := by decide +kernel

private def box27686_25_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram113_left.bind (run row27686Orientation.signs 7 0x9740917390734031974043717031))).map Grid.toRows)
private def box27686_25_gram114_run0 : Option (Grid 12) := box27686_25_gram114_run0Rows.map Grid.ofRows
private theorem box27686_25_gram114_run0_eq : (box27686_25_gram113_left.bind (run row27686Orientation.signs 7 0x9740917390734031974043717031)) = box27686_25_gram114_run0 := by decide +kernel

private theorem box27686_25_gram114_run : box27686_25_gram113_left.bind (run row27686Orientation.signs 7 0x9740917390734031974043717031) = box27686_25_gram114_run0 :=
  box27686_25_gram114_run0_eq

private def box27686_25_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram114_run0 0 0 1 10 (106521794291261) false).map Grid.toRows)
private def box27686_25_gram114_left : Option (Grid 12) := box27686_25_gram114_leftRows.map Grid.ofRows
private theorem box27686_25_gram114_left_eq : splitChild? row27686Orientation.signs box27686_25_gram114_run0 0 0 1 10 (106521794291261) false = box27686_25_gram114_left := by decide +kernel

private def box27686_25_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram114_run0 0 0 1 10 (106521794291261) true).map Grid.toRows)
private def box27686_25_gram114_right : Option (Grid 12) := box27686_25_gram114_rightRows.map Grid.ofRows
private theorem box27686_25_gram114_right_eq : splitChild? row27686Orientation.signs box27686_25_gram114_run0 0 0 1 10 (106521794291261) true = box27686_25_gram114_right := by decide +kernel

private def box27686_25_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram114_left.bind (run row27686Orientation.signs 7 0x91749783987387a1987187a3a371))).map Grid.toRows)
private def box27686_25_gram115_run0 : Option (Grid 12) := box27686_25_gram115_run0Rows.map Grid.ofRows
private theorem box27686_25_gram115_run0_eq : (box27686_25_gram114_left.bind (run row27686Orientation.signs 7 0x91749783987387a1987187a3a371)) = box27686_25_gram115_run0 := by decide +kernel

private theorem box27686_25_gram115_run : box27686_25_gram114_left.bind (run row27686Orientation.signs 7 0x91749783987387a1987187a3a371) = box27686_25_gram115_run0 :=
  box27686_25_gram115_run0_eq

def box27686_25_gram115 : Tree 12 := .close 7 0x91749783987387a1987187a3a371
private theorem box27686_25_gram115_checked : box27686_25_gram115.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram114_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram115_run (by decide +kernel)

private def box27686_25_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram114_right.bind (run row27686Orientation.signs 18 0xa087a09470948793a98397839873807387a1987087a38073a341a04187a3a471a051a341))).map Grid.toRows)
private def box27686_25_gram116_run0 : Option (Grid 12) := box27686_25_gram116_run0Rows.map Grid.ofRows
private theorem box27686_25_gram116_run0_eq : (box27686_25_gram114_right.bind (run row27686Orientation.signs 18 0xa087a09470948793a98397839873807387a1987087a38073a341a04187a3a471a051a341)) = box27686_25_gram116_run0 := by decide +kernel

private theorem box27686_25_gram116_run : box27686_25_gram114_right.bind (run row27686Orientation.signs 18 0xa087a09470948793a98397839873807387a1987087a38073a341a04187a3a471a051a341) = box27686_25_gram116_run0 :=
  box27686_25_gram116_run0_eq

def box27686_25_gram116 : Tree 12 := .close 18 0xa087a09470948793a98397839873807387a1987087a38073a341a04187a3a471a051a341
private theorem box27686_25_gram116_checked : box27686_25_gram116.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram114_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram116_run (by decide +kernel)

def box27686_25_gram114 : Tree 12 := .split 7 0x9740917390734031974043717031 1 10 (106521794291261) box27686_25_gram115 box27686_25_gram116
private theorem box27686_25_gram114_checked : box27686_25_gram114.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram113_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram114_run box27686_25_gram114_left_eq box27686_25_gram114_right_eq box27686_25_gram115_checked box27686_25_gram116_checked

private def box27686_25_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram113_right.bind (run row27686Orientation.signs 32 0xa094a9839873a073a341a490a940984084a787a387938493a983a341a4909870a983907380739870974087a3a0738073a051a341403187a35073a37143717031))).map Grid.toRows)
private def box27686_25_gram117_run0 : Option (Grid 12) := box27686_25_gram117_run0Rows.map Grid.ofRows
private theorem box27686_25_gram117_run0_eq : (box27686_25_gram113_right.bind (run row27686Orientation.signs 32 0xa094a9839873a073a341a490a940984084a787a387938493a983a341a4909870a983907380739870974087a3a0738073a051a341403187a35073a37143717031)) = box27686_25_gram117_run0 := by decide +kernel

private theorem box27686_25_gram117_run : box27686_25_gram113_right.bind (run row27686Orientation.signs 32 0xa094a9839873a073a341a490a940984084a787a387938493a983a341a4909870a983907380739870974087a3a0738073a051a341403187a35073a37143717031) = box27686_25_gram117_run0 :=
  box27686_25_gram117_run0_eq

def box27686_25_gram117 : Tree 12 := .close 32 0xa094a9839873a073a341a490a940984084a787a387938493a983a341a4909870a983907380739870974087a3a0738073a051a341403187a35073a37143717031
private theorem box27686_25_gram117_checked : box27686_25_gram117.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram113_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram117_run (by decide +kernel)

def box27686_25_gram113 : Tree 12 := .split 4 0xa34175a1a4719741 3 7 (7877775931097) box27686_25_gram114 box27686_25_gram117
private theorem box27686_25_gram113_checked : box27686_25_gram113.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram109_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram113_run box27686_25_gram113_left_eq box27686_25_gram113_right_eq box27686_25_gram114_checked box27686_25_gram117_checked

def box27686_25_gram109 : Tree 12 := .split 3 0x435154a1a941 1 7 (-139550024769679) box27686_25_gram110 box27686_25_gram113
private theorem box27686_25_gram109_checked : box27686_25_gram109.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram105_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram109_run box27686_25_gram109_left_eq box27686_25_gram109_right_eq box27686_25_gram110_checked box27686_25_gram113_checked

def box27686_25_gram105 : Tree 12 := .split 1 0x9173 1 10 (95180821442663) box27686_25_gram106 box27686_25_gram109
private theorem box27686_25_gram105_checked : box27686_25_gram105.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram89_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram105_run box27686_25_gram105_left_eq box27686_25_gram105_right_eq box27686_25_gram106_checked box27686_25_gram109_checked

def box27686_25_gram89 : Tree 12 := .split 1 0xa471 3 7 (-3928857833464) box27686_25_gram90 box27686_25_gram105
private theorem box27686_25_gram89_checked : box27686_25_gram89.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram87_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram89_run box27686_25_gram89_left_eq box27686_25_gram89_right_eq box27686_25_gram90_checked box27686_25_gram105_checked

def box27686_25_gram87 : Tree 12 := .split 0 0x0 1 7 (-161237282399499) box27686_25_gram88 box27686_25_gram89
private theorem box27686_25_gram87_checked : box27686_25_gram87.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram65_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram87_run box27686_25_gram87_left_eq box27686_25_gram87_right_eq box27686_25_gram88_checked box27686_25_gram89_checked

def box27686_25_gram65 : Tree 12 := .split 0 0x0 1 10 (72498875745468) box27686_25_gram66 box27686_25_gram87
private theorem box27686_25_gram65_checked : box27686_25_gram65.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram33_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram65_run box27686_25_gram65_left_eq box27686_25_gram65_right_eq box27686_25_gram66_checked box27686_25_gram87_checked

def box27686_25_gram33 : Tree 12 := .split 0 0x0 3 7 (-27542125362586) box27686_25_gram34 box27686_25_gram65
theorem box27686_25_gram33_checked : box27686_25_gram33.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram32_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram33_run box27686_25_gram33_left_eq box27686_25_gram33_right_eq box27686_25_gram34_checked box27686_25_gram65_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
