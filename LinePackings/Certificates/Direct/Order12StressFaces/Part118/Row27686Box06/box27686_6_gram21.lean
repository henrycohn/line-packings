module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box06.Bounds

/-! # Gram checks for row 27686 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_6_gram21_run : box27686_6_gram20_left.bind (run row27686Orientation.signs 0 0x0) = box27686_6_gram20_left :=
  run_from_zero row27686Orientation.signs 0 box27686_6_gram20_left

private def box27686_6_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram20_left 0 0 3 7 (-36448912969870) false).map Grid.toRows)
private def box27686_6_gram21_left : Option (Grid 12) := box27686_6_gram21_leftRows.map Grid.ofRows
private theorem box27686_6_gram21_left_eq : splitChild? row27686Orientation.signs box27686_6_gram20_left 0 0 3 7 (-36448912969870) false = box27686_6_gram21_left := by decide +kernel

private def box27686_6_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram20_left 0 0 3 7 (-36448912969870) true).map Grid.toRows)
private def box27686_6_gram21_right : Option (Grid 12) := box27686_6_gram21_rightRows.map Grid.ofRows
private theorem box27686_6_gram21_right_eq : splitChild? row27686Orientation.signs box27686_6_gram20_left 0 0 3 7 (-36448912969870) true = box27686_6_gram21_right := by decide +kernel

private theorem box27686_6_gram22_run : box27686_6_gram21_left.bind (run row27686Orientation.signs 0 0x0) = box27686_6_gram21_left :=
  run_from_zero row27686Orientation.signs 0 box27686_6_gram21_left

private def box27686_6_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram21_left 0 0 1 7 (-158017747898744) false).map Grid.toRows)
private def box27686_6_gram22_left : Option (Grid 12) := box27686_6_gram22_leftRows.map Grid.ofRows
private theorem box27686_6_gram22_left_eq : splitChild? row27686Orientation.signs box27686_6_gram21_left 0 0 1 7 (-158017747898744) false = box27686_6_gram22_left := by decide +kernel

private def box27686_6_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram21_left 0 0 1 7 (-158017747898744) true).map Grid.toRows)
private def box27686_6_gram22_right : Option (Grid 12) := box27686_6_gram22_rightRows.map Grid.ofRows
private theorem box27686_6_gram22_right_eq : splitChild? row27686Orientation.signs box27686_6_gram21_left 0 0 1 7 (-158017747898744) true = box27686_6_gram22_right := by decide +kernel

private def box27686_6_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram22_left.bind (run row27686Orientation.signs 6 0x439191745471974075417031))).map Grid.toRows)
private def box27686_6_gram23_run0 : Option (Grid 12) := box27686_6_gram23_run0Rows.map Grid.ofRows
private theorem box27686_6_gram23_run0_eq : (box27686_6_gram22_left.bind (run row27686Orientation.signs 6 0x439191745471974075417031)) = box27686_6_gram23_run0 := by decide +kernel

private theorem box27686_6_gram23_run : box27686_6_gram22_left.bind (run row27686Orientation.signs 6 0x439191745471974075417031) = box27686_6_gram23_run0 :=
  box27686_6_gram23_run0_eq

private def box27686_6_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram23_run0 0 0 1 10 (63891426070676) false).map Grid.toRows)
private def box27686_6_gram23_left : Option (Grid 12) := box27686_6_gram23_leftRows.map Grid.ofRows
private theorem box27686_6_gram23_left_eq : splitChild? row27686Orientation.signs box27686_6_gram23_run0 0 0 1 10 (63891426070676) false = box27686_6_gram23_left := by decide +kernel

private def box27686_6_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram23_run0 0 0 1 10 (63891426070676) true).map Grid.toRows)
private def box27686_6_gram23_right : Option (Grid 12) := box27686_6_gram23_rightRows.map Grid.ofRows
private theorem box27686_6_gram23_right_eq : splitChild? row27686Orientation.signs box27686_6_gram23_run0 0 0 1 10 (63891426070676) true = box27686_6_gram23_right := by decide +kernel

private def box27686_6_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram23_left.bind (run row27686Orientation.signs 20 0x73a887937341983191734371a341734171a44391a471974071a4a1749173a471703171a4a174a451))).map Grid.toRows)
private def box27686_6_gram24_run0 : Option (Grid 12) := box27686_6_gram24_run0Rows.map Grid.ofRows
private theorem box27686_6_gram24_run0_eq : (box27686_6_gram23_left.bind (run row27686Orientation.signs 20 0x73a887937341983191734371a341734171a44391a471974071a4a1749173a471703171a4a174a451)) = box27686_6_gram24_run0 := by decide +kernel

private theorem box27686_6_gram24_run : box27686_6_gram23_left.bind (run row27686Orientation.signs 20 0x73a887937341983191734371a341734171a44391a471974071a4a1749173a471703171a4a174a451) = box27686_6_gram24_run0 :=
  box27686_6_gram24_run0_eq

def box27686_6_gram24 : Tree 12 := .close 20 0x73a887937341983191734371a341734171a44391a471974071a4a1749173a471703171a4a174a451
private theorem box27686_6_gram24_checked : box27686_6_gram24.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram23_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram24_run (by decide +kernel)

private def box27686_6_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram23_right.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
private def box27686_6_gram25_run0 : Option (Grid 12) := box27686_6_gram25_run0Rows.map Grid.ofRows
private theorem box27686_6_gram25_run0_eq : (box27686_6_gram23_right.bind (run row27686Orientation.signs 1 0xa471)) = box27686_6_gram25_run0 := by decide +kernel

private theorem box27686_6_gram25_run : box27686_6_gram23_right.bind (run row27686Orientation.signs 1 0xa471) = box27686_6_gram25_run0 :=
  box27686_6_gram25_run0_eq

private def box27686_6_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram25_run0 0 0 3 7 (-60601895148135) false).map Grid.toRows)
private def box27686_6_gram25_left : Option (Grid 12) := box27686_6_gram25_leftRows.map Grid.ofRows
private theorem box27686_6_gram25_left_eq : splitChild? row27686Orientation.signs box27686_6_gram25_run0 0 0 3 7 (-60601895148135) false = box27686_6_gram25_left := by decide +kernel

private def box27686_6_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram25_run0 0 0 3 7 (-60601895148135) true).map Grid.toRows)
private def box27686_6_gram25_right : Option (Grid 12) := box27686_6_gram25_rightRows.map Grid.ofRows
private theorem box27686_6_gram25_right_eq : splitChild? row27686Orientation.signs box27686_6_gram25_run0 0 0 3 7 (-60601895148135) true = box27686_6_gram25_right := by decide +kernel

private def box27686_6_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram25_left.bind (run row27686Orientation.signs 12 0x73a8879373a88793a3417341983191734391974091737031))).map Grid.toRows)
private def box27686_6_gram26_run0 : Option (Grid 12) := box27686_6_gram26_run0Rows.map Grid.ofRows
private theorem box27686_6_gram26_run0_eq : (box27686_6_gram25_left.bind (run row27686Orientation.signs 12 0x73a8879373a88793a3417341983191734391974091737031)) = box27686_6_gram26_run0 := by decide +kernel

private theorem box27686_6_gram26_run : box27686_6_gram25_left.bind (run row27686Orientation.signs 12 0x73a8879373a88793a3417341983191734391974091737031) = box27686_6_gram26_run0 :=
  box27686_6_gram26_run0_eq

def box27686_6_gram26 : Tree 12 := .close 12 0x73a8879373a88793a3417341983191734391974091737031
private theorem box27686_6_gram26_checked : box27686_6_gram26.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram25_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram26_run (by decide +kernel)

private theorem box27686_6_gram27_run : box27686_6_gram25_right.bind (run row27686Orientation.signs 0 0x0) = box27686_6_gram25_right :=
  run_from_zero row27686Orientation.signs 0 box27686_6_gram25_right

private def box27686_6_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram25_right 0 0 1 10 (87423006527693) false).map Grid.toRows)
private def box27686_6_gram27_left : Option (Grid 12) := box27686_6_gram27_leftRows.map Grid.ofRows
private theorem box27686_6_gram27_left_eq : splitChild? row27686Orientation.signs box27686_6_gram25_right 0 0 1 10 (87423006527693) false = box27686_6_gram27_left := by decide +kernel

private def box27686_6_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram25_right 0 0 1 10 (87423006527693) true).map Grid.toRows)
private def box27686_6_gram27_right : Option (Grid 12) := box27686_6_gram27_rightRows.map Grid.ofRows
private theorem box27686_6_gram27_right_eq : splitChild? row27686Orientation.signs box27686_6_gram25_right 0 0 1 10 (87423006527693) true = box27686_6_gram27_right := by decide +kernel

private theorem box27686_6_gram28_run : box27686_6_gram27_left.bind (run row27686Orientation.signs 0 0x0) = box27686_6_gram27_left :=
  run_from_zero row27686Orientation.signs 0 box27686_6_gram27_left

private def box27686_6_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram27_left 0 0 1 7 (-181173292010407) false).map Grid.toRows)
private def box27686_6_gram28_left : Option (Grid 12) := box27686_6_gram28_leftRows.map Grid.ofRows
private theorem box27686_6_gram28_left_eq : splitChild? row27686Orientation.signs box27686_6_gram27_left 0 0 1 7 (-181173292010407) false = box27686_6_gram28_left := by decide +kernel

private def box27686_6_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram27_left 0 0 1 7 (-181173292010407) true).map Grid.toRows)
private def box27686_6_gram28_right : Option (Grid 12) := box27686_6_gram28_rightRows.map Grid.ofRows
private theorem box27686_6_gram28_right_eq : splitChild? row27686Orientation.signs box27686_6_gram27_left 0 0 1 7 (-181173292010407) true = box27686_6_gram28_right := by decide +kernel

private def box27686_6_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram28_left.bind (run row27686Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27686_6_gram29_run0 : Option (Grid 12) := box27686_6_gram29_run0Rows.map Grid.ofRows
private theorem box27686_6_gram29_run0_eq : (box27686_6_gram28_left.bind (run row27686Orientation.signs 1 0x7210)) = box27686_6_gram29_run0 := by decide +kernel

private theorem box27686_6_gram29_run : box27686_6_gram28_left.bind (run row27686Orientation.signs 1 0x7210) = box27686_6_gram29_run0 :=
  box27686_6_gram29_run0_eq

def box27686_6_gram29 : Tree 12 := .close 1 0x7210
private theorem box27686_6_gram29_checked : box27686_6_gram29.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram28_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram29_run (by decide +kernel)

private def box27686_6_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram28_right.bind (run row27686Orientation.signs 11 0xa08480a38493a0838091a341a04198319173a4714371))).map Grid.toRows)
private def box27686_6_gram30_run0 : Option (Grid 12) := box27686_6_gram30_run0Rows.map Grid.ofRows
private theorem box27686_6_gram30_run0_eq : (box27686_6_gram28_right.bind (run row27686Orientation.signs 11 0xa08480a38493a0838091a341a04198319173a4714371)) = box27686_6_gram30_run0 := by decide +kernel

private theorem box27686_6_gram30_run : box27686_6_gram28_right.bind (run row27686Orientation.signs 11 0xa08480a38493a0838091a341a04198319173a4714371) = box27686_6_gram30_run0 :=
  box27686_6_gram30_run0_eq

def box27686_6_gram30 : Tree 12 := .close 11 0xa08480a38493a0838091a341a04198319173a4714371
private theorem box27686_6_gram30_checked : box27686_6_gram30.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram28_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram30_run (by decide +kernel)

def box27686_6_gram28 : Tree 12 := .split 0 0x0 1 7 (-181173292010407) box27686_6_gram29 box27686_6_gram30
private theorem box27686_6_gram28_checked : box27686_6_gram28.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram27_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram28_run box27686_6_gram28_left_eq box27686_6_gram28_right_eq box27686_6_gram29_checked box27686_6_gram30_checked

private theorem box27686_6_gram31_run : box27686_6_gram27_right.bind (run row27686Orientation.signs 0 0x0) = box27686_6_gram27_right :=
  run_from_zero row27686Orientation.signs 0 box27686_6_gram27_right

private def box27686_6_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram27_right 0 0 1 7 (-181173292010407) false).map Grid.toRows)
private def box27686_6_gram31_left : Option (Grid 12) := box27686_6_gram31_leftRows.map Grid.ofRows
private theorem box27686_6_gram31_left_eq : splitChild? row27686Orientation.signs box27686_6_gram27_right 0 0 1 7 (-181173292010407) false = box27686_6_gram31_left := by decide +kernel

private def box27686_6_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram27_right 0 0 1 7 (-181173292010407) true).map Grid.toRows)
private def box27686_6_gram31_right : Option (Grid 12) := box27686_6_gram31_rightRows.map Grid.ofRows
private theorem box27686_6_gram31_right_eq : splitChild? row27686Orientation.signs box27686_6_gram27_right 0 0 1 7 (-181173292010407) true = box27686_6_gram31_right := by decide +kernel

private def box27686_6_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram31_left.bind (run row27686Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27686_6_gram32_run0 : Option (Grid 12) := box27686_6_gram32_run0Rows.map Grid.ofRows
private theorem box27686_6_gram32_run0_eq : (box27686_6_gram31_left.bind (run row27686Orientation.signs 1 0x7210)) = box27686_6_gram32_run0 := by decide +kernel

private theorem box27686_6_gram32_run : box27686_6_gram31_left.bind (run row27686Orientation.signs 1 0x7210) = box27686_6_gram32_run0 :=
  box27686_6_gram32_run0_eq

def box27686_6_gram32 : Tree 12 := .close 1 0x7210
private theorem box27686_6_gram32_checked : box27686_6_gram32.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram31_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram32_run (by decide +kernel)

private def box27686_6_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram31_right.bind (run row27686Orientation.signs 11 0xa08480a38493a0838091a341a04198319173a4714371))).map Grid.toRows)
private def box27686_6_gram33_run0 : Option (Grid 12) := box27686_6_gram33_run0Rows.map Grid.ofRows
private theorem box27686_6_gram33_run0_eq : (box27686_6_gram31_right.bind (run row27686Orientation.signs 11 0xa08480a38493a0838091a341a04198319173a4714371)) = box27686_6_gram33_run0 := by decide +kernel

private theorem box27686_6_gram33_run : box27686_6_gram31_right.bind (run row27686Orientation.signs 11 0xa08480a38493a0838091a341a04198319173a4714371) = box27686_6_gram33_run0 :=
  box27686_6_gram33_run0_eq

def box27686_6_gram33 : Tree 12 := .close 11 0xa08480a38493a0838091a341a04198319173a4714371
private theorem box27686_6_gram33_checked : box27686_6_gram33.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram31_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram33_run (by decide +kernel)

def box27686_6_gram31 : Tree 12 := .split 0 0x0 1 7 (-181173292010407) box27686_6_gram32 box27686_6_gram33
private theorem box27686_6_gram31_checked : box27686_6_gram31.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram27_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram31_run box27686_6_gram31_left_eq box27686_6_gram31_right_eq box27686_6_gram32_checked box27686_6_gram33_checked

def box27686_6_gram27 : Tree 12 := .split 0 0x0 1 10 (87423006527693) box27686_6_gram28 box27686_6_gram31
private theorem box27686_6_gram27_checked : box27686_6_gram27.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram25_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram27_run box27686_6_gram27_left_eq box27686_6_gram27_right_eq box27686_6_gram28_checked box27686_6_gram31_checked

def box27686_6_gram25 : Tree 12 := .split 1 0xa471 3 7 (-60601895148135) box27686_6_gram26 box27686_6_gram27
private theorem box27686_6_gram25_checked : box27686_6_gram25.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram23_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram25_run box27686_6_gram25_left_eq box27686_6_gram25_right_eq box27686_6_gram26_checked box27686_6_gram27_checked

def box27686_6_gram23 : Tree 12 := .split 6 0x439191745471974075417031 1 10 (63891426070676) box27686_6_gram24 box27686_6_gram25
private theorem box27686_6_gram23_checked : box27686_6_gram23.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram22_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram23_run box27686_6_gram23_left_eq box27686_6_gram23_right_eq box27686_6_gram24_checked box27686_6_gram25_checked

private theorem box27686_6_gram34_run : box27686_6_gram22_right.bind (run row27686Orientation.signs 0 0x0) = box27686_6_gram22_right :=
  run_from_zero row27686Orientation.signs 0 box27686_6_gram22_right

private def box27686_6_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram22_right 0 0 1 10 (63891426070676) false).map Grid.toRows)
private def box27686_6_gram34_left : Option (Grid 12) := box27686_6_gram34_leftRows.map Grid.ofRows
private theorem box27686_6_gram34_left_eq : splitChild? row27686Orientation.signs box27686_6_gram22_right 0 0 1 10 (63891426070676) false = box27686_6_gram34_left := by decide +kernel

private def box27686_6_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram22_right 0 0 1 10 (63891426070676) true).map Grid.toRows)
private def box27686_6_gram34_right : Option (Grid 12) := box27686_6_gram34_rightRows.map Grid.ofRows
private theorem box27686_6_gram34_right_eq : splitChild? row27686Orientation.signs box27686_6_gram22_right 0 0 1 10 (63891426070676) true = box27686_6_gram34_right := by decide +kernel

private theorem box27686_6_gram35_run : box27686_6_gram34_left.bind (run row27686Orientation.signs 0 0x0) = box27686_6_gram34_left :=
  run_from_zero row27686Orientation.signs 0 box27686_6_gram34_left

private def box27686_6_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram34_left 0 0 1 7 (-134486167441727) false).map Grid.toRows)
private def box27686_6_gram35_left : Option (Grid 12) := box27686_6_gram35_leftRows.map Grid.ofRows
private theorem box27686_6_gram35_left_eq : splitChild? row27686Orientation.signs box27686_6_gram34_left 0 0 1 7 (-134486167441727) false = box27686_6_gram35_left := by decide +kernel

private def box27686_6_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram34_left 0 0 1 7 (-134486167441727) true).map Grid.toRows)
private def box27686_6_gram35_right : Option (Grid 12) := box27686_6_gram35_rightRows.map Grid.ofRows
private theorem box27686_6_gram35_right_eq : splitChild? row27686Orientation.signs box27686_6_gram34_left 0 0 1 7 (-134486167441727) true = box27686_6_gram35_right := by decide +kernel

private def box27686_6_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram35_left.bind (run row27686Orientation.signs 7 0x417373414371734143a7a471a371))).map Grid.toRows)
private def box27686_6_gram36_run0 : Option (Grid 12) := box27686_6_gram36_run0Rows.map Grid.ofRows
private theorem box27686_6_gram36_run0_eq : (box27686_6_gram35_left.bind (run row27686Orientation.signs 7 0x417373414371734143a7a471a371)) = box27686_6_gram36_run0 := by decide +kernel

private theorem box27686_6_gram36_run : box27686_6_gram35_left.bind (run row27686Orientation.signs 7 0x417373414371734143a7a471a371) = box27686_6_gram36_run0 :=
  box27686_6_gram36_run0_eq

def box27686_6_gram36 : Tree 12 := .close 7 0x417373414371734143a7a471a371
private theorem box27686_6_gram36_checked : box27686_6_gram36.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram35_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram36_run (by decide +kernel)

private def box27686_6_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram35_right.bind (run row27686Orientation.signs 6 0x71434371734143a7a471a371))).map Grid.toRows)
private def box27686_6_gram37_run0 : Option (Grid 12) := box27686_6_gram37_run0Rows.map Grid.ofRows
private theorem box27686_6_gram37_run0_eq : (box27686_6_gram35_right.bind (run row27686Orientation.signs 6 0x71434371734143a7a471a371)) = box27686_6_gram37_run0 := by decide +kernel

private theorem box27686_6_gram37_run : box27686_6_gram35_right.bind (run row27686Orientation.signs 6 0x71434371734143a7a471a371) = box27686_6_gram37_run0 :=
  box27686_6_gram37_run0_eq

def box27686_6_gram37 : Tree 12 := .close 6 0x71434371734143a7a471a371
private theorem box27686_6_gram37_checked : box27686_6_gram37.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram35_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram37_run (by decide +kernel)

def box27686_6_gram35 : Tree 12 := .split 0 0x0 1 7 (-134486167441727) box27686_6_gram36 box27686_6_gram37
private theorem box27686_6_gram35_checked : box27686_6_gram35.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram34_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram35_run box27686_6_gram35_left_eq box27686_6_gram35_right_eq box27686_6_gram36_checked box27686_6_gram37_checked

private theorem box27686_6_gram38_run : box27686_6_gram34_right.bind (run row27686Orientation.signs 0 0x0) = box27686_6_gram34_right :=
  run_from_zero row27686Orientation.signs 0 box27686_6_gram34_right

private def box27686_6_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram34_right 0 0 1 7 (-134486167441727) false).map Grid.toRows)
private def box27686_6_gram38_left : Option (Grid 12) := box27686_6_gram38_leftRows.map Grid.ofRows
private theorem box27686_6_gram38_left_eq : splitChild? row27686Orientation.signs box27686_6_gram34_right 0 0 1 7 (-134486167441727) false = box27686_6_gram38_left := by decide +kernel

private def box27686_6_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram34_right 0 0 1 7 (-134486167441727) true).map Grid.toRows)
private def box27686_6_gram38_right : Option (Grid 12) := box27686_6_gram38_rightRows.map Grid.ofRows
private theorem box27686_6_gram38_right_eq : splitChild? row27686Orientation.signs box27686_6_gram34_right 0 0 1 7 (-134486167441727) true = box27686_6_gram38_right := by decide +kernel

private def box27686_6_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram38_left.bind (run row27686Orientation.signs 7 0x4173734143717341437575a15471))).map Grid.toRows)
private def box27686_6_gram39_run0 : Option (Grid 12) := box27686_6_gram39_run0Rows.map Grid.ofRows
private theorem box27686_6_gram39_run0_eq : (box27686_6_gram38_left.bind (run row27686Orientation.signs 7 0x4173734143717341437575a15471)) = box27686_6_gram39_run0 := by decide +kernel

private theorem box27686_6_gram39_run : box27686_6_gram38_left.bind (run row27686Orientation.signs 7 0x4173734143717341437575a15471) = box27686_6_gram39_run0 :=
  box27686_6_gram39_run0_eq

def box27686_6_gram39 : Tree 12 := .close 7 0x4173734143717341437575a15471
private theorem box27686_6_gram39_checked : box27686_6_gram39.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram38_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram39_run (by decide +kernel)

private def box27686_6_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram38_right.bind (run row27686Orientation.signs 7 0x714343717341437575a154a1a471))).map Grid.toRows)
private def box27686_6_gram40_run0 : Option (Grid 12) := box27686_6_gram40_run0Rows.map Grid.ofRows
private theorem box27686_6_gram40_run0_eq : (box27686_6_gram38_right.bind (run row27686Orientation.signs 7 0x714343717341437575a154a1a471)) = box27686_6_gram40_run0 := by decide +kernel

private theorem box27686_6_gram40_run : box27686_6_gram38_right.bind (run row27686Orientation.signs 7 0x714343717341437575a154a1a471) = box27686_6_gram40_run0 :=
  box27686_6_gram40_run0_eq

def box27686_6_gram40 : Tree 12 := .close 7 0x714343717341437575a154a1a471
private theorem box27686_6_gram40_checked : box27686_6_gram40.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram38_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram40_run (by decide +kernel)

def box27686_6_gram38 : Tree 12 := .split 0 0x0 1 7 (-134486167441727) box27686_6_gram39 box27686_6_gram40
private theorem box27686_6_gram38_checked : box27686_6_gram38.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram34_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram38_run box27686_6_gram38_left_eq box27686_6_gram38_right_eq box27686_6_gram39_checked box27686_6_gram40_checked

def box27686_6_gram34 : Tree 12 := .split 0 0x0 1 10 (63891426070676) box27686_6_gram35 box27686_6_gram38
private theorem box27686_6_gram34_checked : box27686_6_gram34.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram22_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram34_run box27686_6_gram34_left_eq box27686_6_gram34_right_eq box27686_6_gram35_checked box27686_6_gram38_checked

def box27686_6_gram22 : Tree 12 := .split 0 0x0 1 7 (-158017747898744) box27686_6_gram23 box27686_6_gram34
private theorem box27686_6_gram22_checked : box27686_6_gram22.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram21_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram22_run box27686_6_gram22_left_eq box27686_6_gram22_right_eq box27686_6_gram23_checked box27686_6_gram34_checked

private theorem box27686_6_gram41_run : box27686_6_gram21_right.bind (run row27686Orientation.signs 0 0x0) = box27686_6_gram21_right :=
  run_from_zero row27686Orientation.signs 0 box27686_6_gram21_right

private def box27686_6_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram21_right 0 0 1 7 (-158017747898744) false).map Grid.toRows)
private def box27686_6_gram41_left : Option (Grid 12) := box27686_6_gram41_leftRows.map Grid.ofRows
private theorem box27686_6_gram41_left_eq : splitChild? row27686Orientation.signs box27686_6_gram21_right 0 0 1 7 (-158017747898744) false = box27686_6_gram41_left := by decide +kernel

private def box27686_6_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram21_right 0 0 1 7 (-158017747898744) true).map Grid.toRows)
private def box27686_6_gram41_right : Option (Grid 12) := box27686_6_gram41_rightRows.map Grid.ofRows
private theorem box27686_6_gram41_right_eq : splitChild? row27686Orientation.signs box27686_6_gram21_right 0 0 1 7 (-158017747898744) true = box27686_6_gram41_right := by decide +kernel

private def box27686_6_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram41_left.bind (run row27686Orientation.signs 6 0x9740321021a7547170417531))).map Grid.toRows)
private def box27686_6_gram42_run0 : Option (Grid 12) := box27686_6_gram42_run0Rows.map Grid.ofRows
private theorem box27686_6_gram42_run0_eq : (box27686_6_gram41_left.bind (run row27686Orientation.signs 6 0x9740321021a7547170417531)) = box27686_6_gram42_run0 := by decide +kernel

private theorem box27686_6_gram42_run : box27686_6_gram41_left.bind (run row27686Orientation.signs 6 0x9740321021a7547170417531) = box27686_6_gram42_run0 :=
  box27686_6_gram42_run0_eq

private def box27686_6_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram42_run0 0 0 1 10 (63891426070676) false).map Grid.toRows)
private def box27686_6_gram42_left : Option (Grid 12) := box27686_6_gram42_leftRows.map Grid.ofRows
private theorem box27686_6_gram42_left_eq : splitChild? row27686Orientation.signs box27686_6_gram42_run0 0 0 1 10 (63891426070676) false = box27686_6_gram42_left := by decide +kernel

private def box27686_6_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram42_run0 0 0 1 10 (63891426070676) true).map Grid.toRows)
private def box27686_6_gram42_right : Option (Grid 12) := box27686_6_gram42_rightRows.map Grid.ofRows
private theorem box27686_6_gram42_right_eq : splitChild? row27686Orientation.signs box27686_6_gram42_run0 0 0 1 10 (63891426070676) true = box27686_6_gram42_right := by decide +kernel

private def box27686_6_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram42_left.bind (run row27686Orientation.signs 26 0x6397765375a19740a174703171a4a47196709740609771a4a17490737653635275a1a4719670632052a771a4765375a1a271a451))).map Grid.toRows)
private def box27686_6_gram43_run0 : Option (Grid 12) := box27686_6_gram43_run0Rows.map Grid.ofRows
private theorem box27686_6_gram43_run0_eq : (box27686_6_gram42_left.bind (run row27686Orientation.signs 26 0x6397765375a19740a174703171a4a47196709740609771a4a17490737653635275a1a4719670632052a771a4765375a1a271a451)) = box27686_6_gram43_run0 := by decide +kernel

private theorem box27686_6_gram43_run : box27686_6_gram42_left.bind (run row27686Orientation.signs 26 0x6397765375a19740a174703171a4a47196709740609771a4a17490737653635275a1a4719670632052a771a4765375a1a271a451) = box27686_6_gram43_run0 :=
  box27686_6_gram43_run0_eq

private def box27686_6_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram43_run0 0 0 3 7 (-12295930791605) false).map Grid.toRows)
private def box27686_6_gram43_left : Option (Grid 12) := box27686_6_gram43_leftRows.map Grid.ofRows
private theorem box27686_6_gram43_left_eq : splitChild? row27686Orientation.signs box27686_6_gram43_run0 0 0 3 7 (-12295930791605) false = box27686_6_gram43_left := by decide +kernel

private def box27686_6_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram43_run0 0 0 3 7 (-12295930791605) true).map Grid.toRows)
private def box27686_6_gram43_right : Option (Grid 12) := box27686_6_gram43_rightRows.map Grid.ofRows
private theorem box27686_6_gram43_right_eq : splitChild? row27686Orientation.signs box27686_6_gram43_run0 0 0 3 7 (-12295930791605) true = box27686_6_gram43_right := by decide +kernel

private def box27686_6_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram43_left.bind (run row27686Orientation.signs 9 0x974071a4a471437171a4a174a47170314370))).map Grid.toRows)
private def box27686_6_gram44_run0 : Option (Grid 12) := box27686_6_gram44_run0Rows.map Grid.ofRows
private theorem box27686_6_gram44_run0_eq : (box27686_6_gram43_left.bind (run row27686Orientation.signs 9 0x974071a4a471437171a4a174a47170314370)) = box27686_6_gram44_run0 := by decide +kernel

private theorem box27686_6_gram44_run : box27686_6_gram43_left.bind (run row27686Orientation.signs 9 0x974071a4a471437171a4a174a47170314370) = box27686_6_gram44_run0 :=
  box27686_6_gram44_run0_eq

private def box27686_6_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram44_run0 0 0 1 10 (42266872279312) false).map Grid.toRows)
private def box27686_6_gram44_left : Option (Grid 12) := box27686_6_gram44_leftRows.map Grid.ofRows
private theorem box27686_6_gram44_left_eq : splitChild? row27686Orientation.signs box27686_6_gram44_run0 0 0 1 10 (42266872279312) false = box27686_6_gram44_left := by decide +kernel

private def box27686_6_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram44_run0 0 0 1 10 (42266872279312) true).map Grid.toRows)
private def box27686_6_gram44_right : Option (Grid 12) := box27686_6_gram44_rightRows.map Grid.ofRows
private theorem box27686_6_gram44_right_eq : splitChild? row27686Orientation.signs box27686_6_gram44_run0 0 0 1 10 (42266872279312) true = box27686_6_gram44_right := by decide +kernel

private def box27686_6_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram44_left.bind (run row27686Orientation.signs 2 0x705275a1))).map Grid.toRows)
private def box27686_6_gram45_run0 : Option (Grid 12) := box27686_6_gram45_run0Rows.map Grid.ofRows
private theorem box27686_6_gram45_run0_eq : (box27686_6_gram44_left.bind (run row27686Orientation.signs 2 0x705275a1)) = box27686_6_gram45_run0 := by decide +kernel

private theorem box27686_6_gram45_run : box27686_6_gram44_left.bind (run row27686Orientation.signs 2 0x705275a1) = box27686_6_gram45_run0 :=
  box27686_6_gram45_run0_eq

def box27686_6_gram45 : Tree 12 := .close 2 0x705275a1
private theorem box27686_6_gram45_checked : box27686_6_gram45.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram44_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram45_run (by decide +kernel)

private def box27686_6_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram44_right.bind (run row27686Orientation.signs 21 0xa19791a4a983a471a341a97098709740914071a4a97487a380a39073a471a071a341a041703171a4a471))).map Grid.toRows)
private def box27686_6_gram46_run0 : Option (Grid 12) := box27686_6_gram46_run0Rows.map Grid.ofRows
private theorem box27686_6_gram46_run0_eq : (box27686_6_gram44_right.bind (run row27686Orientation.signs 21 0xa19791a4a983a471a341a97098709740914071a4a97487a380a39073a471a071a341a041703171a4a471)) = box27686_6_gram46_run0 := by decide +kernel

private theorem box27686_6_gram46_run : box27686_6_gram44_right.bind (run row27686Orientation.signs 21 0xa19791a4a983a471a341a97098709740914071a4a97487a380a39073a471a071a341a041703171a4a471) = box27686_6_gram46_run0 :=
  box27686_6_gram46_run0_eq

def box27686_6_gram46 : Tree 12 := .close 21 0xa19791a4a983a471a341a97098709740914071a4a97487a380a39073a471a071a341a041703171a4a471
private theorem box27686_6_gram46_checked : box27686_6_gram46.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram44_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram46_run (by decide +kernel)

def box27686_6_gram44 : Tree 12 := .split 9 0x974071a4a471437171a4a174a47170314370 1 10 (42266872279312) box27686_6_gram45 box27686_6_gram46
private theorem box27686_6_gram44_checked : box27686_6_gram44.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram43_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram44_run box27686_6_gram44_left_eq box27686_6_gram44_right_eq box27686_6_gram45_checked box27686_6_gram46_checked

private def box27686_6_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram43_right.bind (run row27686Orientation.signs 32 0x30a880a7a397a09787a58793a98390738073986387637563a07286a1a651a251a3417031a6218521a321a9704370974071302130321082a752a76397a974a174967361737653a072615275a18791a471a271a071a25170319740713021306320321052a76397a174917491732173907360737653a47132717031))).map Grid.toRows)
private def box27686_6_gram47_run0 : Option (Grid 12) := box27686_6_gram47_run0Rows.map Grid.ofRows
private theorem box27686_6_gram47_run0_eq : (box27686_6_gram43_right.bind (run row27686Orientation.signs 32 0x30a880a7a397a09787a58793a98390738073986387637563a07286a1a651a251a3417031a6218521a321a9704370974071302130321082a752a76397a974a174967361737653a072615275a18791a471a271a071a25170319740713021306320321052a76397a174917491732173907360737653a47132717031)) = box27686_6_gram47_run0 := by decide +kernel

private def box27686_6_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram47_run0.bind (run row27686Orientation.signs 29 0x30a880a7a397a09787a58793a98390738073986387637563a07286a1a651a251a3417031a6218521a321a9704370974071302130321082a752a7))).map Grid.toRows)
private def box27686_6_gram47_run32 : Option (Grid 12) := box27686_6_gram47_run32Rows.map Grid.ofRows
private theorem box27686_6_gram47_run32_eq : (box27686_6_gram47_run0.bind (run row27686Orientation.signs 29 0x30a880a7a397a09787a58793a98390738073986387637563a07286a1a651a251a3417031a6218521a321a9704370974071302130321082a752a7)) = box27686_6_gram47_run32 := by decide +kernel

private theorem box27686_6_gram47_run : box27686_6_gram43_right.bind (run row27686Orientation.signs 61 0x30a880a7a397a09787a58793a98390738073986387637563a07286a1a651a251a3417031a6218521a321a9704370974071302130321082a752a76397a974a174967361737653a072615275a18791a471a271a071a25170319740713021306320321052a76397a174917491732173907360737653a47132717031) = box27686_6_gram47_run32 :=
  run_from_eq row27686Orientation.signs 32 29 0x30a880a7a397a09787a58793a98390738073986387637563a07286a1a651a251a3417031a6218521a321a9704370974071302130321082a752a76397a974a174967361737653a072615275a18791a471a271a071a25170319740713021306320321052a76397a174917491732173907360737653a47132717031 box27686_6_gram47_run0_eq (box27686_6_gram47_run32_eq)

def box27686_6_gram47 : Tree 12 := .close 61 0x30a880a7a397a09787a58793a98390738073986387637563a07286a1a651a251a3417031a6218521a321a9704370974071302130321082a752a76397a974a174967361737653a072615275a18791a471a271a071a25170319740713021306320321052a76397a174917491732173907360737653a47132717031
private theorem box27686_6_gram47_checked : box27686_6_gram47.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram43_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram47_run (by decide +kernel)

def box27686_6_gram43 : Tree 12 := .split 26 0x6397765375a19740a174703171a4a47196709740609771a4a17490737653635275a1a4719670632052a771a4765375a1a271a451 3 7 (-12295930791605) box27686_6_gram44 box27686_6_gram47
private theorem box27686_6_gram43_checked : box27686_6_gram43.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram42_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram43_run box27686_6_gram43_left_eq box27686_6_gram43_right_eq box27686_6_gram44_checked box27686_6_gram47_checked

private def box27686_6_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram42_right.bind (run row27686Orientation.signs 1 0xa974))).map Grid.toRows)
private def box27686_6_gram48_run0 : Option (Grid 12) := box27686_6_gram48_run0Rows.map Grid.ofRows
private theorem box27686_6_gram48_run0_eq : (box27686_6_gram42_right.bind (run row27686Orientation.signs 1 0xa974)) = box27686_6_gram48_run0 := by decide +kernel

private theorem box27686_6_gram48_run : box27686_6_gram42_right.bind (run row27686Orientation.signs 1 0xa974) = box27686_6_gram48_run0 :=
  box27686_6_gram48_run0_eq

private def box27686_6_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram48_run0 0 0 3 7 (-12295930791605) false).map Grid.toRows)
private def box27686_6_gram48_left : Option (Grid 12) := box27686_6_gram48_leftRows.map Grid.ofRows
private theorem box27686_6_gram48_left_eq : splitChild? row27686Orientation.signs box27686_6_gram48_run0 0 0 3 7 (-12295930791605) false = box27686_6_gram48_left := by decide +kernel

private def box27686_6_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram48_run0 0 0 3 7 (-12295930791605) true).map Grid.toRows)
private def box27686_6_gram48_right : Option (Grid 12) := box27686_6_gram48_rightRows.map Grid.ofRows
private theorem box27686_6_gram48_right_eq : splitChild? row27686Orientation.signs box27686_6_gram48_run0 0 0 3 7 (-12295930791605) true = box27686_6_gram48_right := by decide +kernel

private def box27686_6_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram48_left.bind (run row27686Orientation.signs 9 0x437097407130907370319740713070317130))).map Grid.toRows)
private def box27686_6_gram49_run0 : Option (Grid 12) := box27686_6_gram49_run0Rows.map Grid.ofRows
private theorem box27686_6_gram49_run0_eq : (box27686_6_gram48_left.bind (run row27686Orientation.signs 9 0x437097407130907370319740713070317130)) = box27686_6_gram49_run0 := by decide +kernel

private theorem box27686_6_gram49_run : box27686_6_gram48_left.bind (run row27686Orientation.signs 9 0x437097407130907370319740713070317130) = box27686_6_gram49_run0 :=
  box27686_6_gram49_run0_eq

private def box27686_6_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram49_run0 0 0 1 10 (87423006527693) false).map Grid.toRows)
private def box27686_6_gram49_left : Option (Grid 12) := box27686_6_gram49_leftRows.map Grid.ofRows
private theorem box27686_6_gram49_left_eq : splitChild? row27686Orientation.signs box27686_6_gram49_run0 0 0 1 10 (87423006527693) false = box27686_6_gram49_left := by decide +kernel

private def box27686_6_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram49_run0 0 0 1 10 (87423006527693) true).map Grid.toRows)
private def box27686_6_gram49_right : Option (Grid 12) := box27686_6_gram49_rightRows.map Grid.ofRows
private theorem box27686_6_gram49_right_eq : splitChild? row27686Orientation.signs box27686_6_gram49_run0 0 0 1 10 (87423006527693) true = box27686_6_gram49_right := by decide +kernel

private def box27686_6_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram49_left.bind (run row27686Orientation.signs 13 0x30a880a7a097a0948793a9838073987087a3a341a041a471a071))).map Grid.toRows)
private def box27686_6_gram50_run0 : Option (Grid 12) := box27686_6_gram50_run0Rows.map Grid.ofRows
private theorem box27686_6_gram50_run0_eq : (box27686_6_gram49_left.bind (run row27686Orientation.signs 13 0x30a880a7a097a0948793a9838073987087a3a341a041a471a071)) = box27686_6_gram50_run0 := by decide +kernel

private theorem box27686_6_gram50_run : box27686_6_gram49_left.bind (run row27686Orientation.signs 13 0x30a880a7a097a0948793a9838073987087a3a341a041a471a071) = box27686_6_gram50_run0 :=
  box27686_6_gram50_run0_eq

def box27686_6_gram50 : Tree 12 := .close 13 0x30a880a7a097a0948793a9838073987087a3a341a041a471a071
private theorem box27686_6_gram50_checked : box27686_6_gram50.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram49_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram50_run (by decide +kernel)

private def box27686_6_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram49_right.bind (run row27686Orientation.signs 19 0xa097a094a983987087a380a3a341a490a983a970987087a380a3a051a341a041504154a1a471))).map Grid.toRows)
private def box27686_6_gram51_run0 : Option (Grid 12) := box27686_6_gram51_run0Rows.map Grid.ofRows
private theorem box27686_6_gram51_run0_eq : (box27686_6_gram49_right.bind (run row27686Orientation.signs 19 0xa097a094a983987087a380a3a341a490a983a970987087a380a3a051a341a041504154a1a471)) = box27686_6_gram51_run0 := by decide +kernel

private theorem box27686_6_gram51_run : box27686_6_gram49_right.bind (run row27686Orientation.signs 19 0xa097a094a983987087a380a3a341a490a983a970987087a380a3a051a341a041504154a1a471) = box27686_6_gram51_run0 :=
  box27686_6_gram51_run0_eq

def box27686_6_gram51 : Tree 12 := .close 19 0xa097a094a983987087a380a3a341a490a983a970987087a380a3a051a341a041504154a1a471
private theorem box27686_6_gram51_checked : box27686_6_gram51.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram49_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram51_run (by decide +kernel)

def box27686_6_gram49 : Tree 12 := .split 9 0x437097407130907370319740713070317130 1 10 (87423006527693) box27686_6_gram50 box27686_6_gram51
private theorem box27686_6_gram49_checked : box27686_6_gram49.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram48_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram49_run box27686_6_gram49_left_eq box27686_6_gram49_right_eq box27686_6_gram50_checked box27686_6_gram51_checked

private def box27686_6_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram48_right.bind (run row27686Orientation.signs 14 0x502143709740213032109073a4717031974071302130327170317130))).map Grid.toRows)
private def box27686_6_gram52_run0 : Option (Grid 12) := box27686_6_gram52_run0Rows.map Grid.ofRows
private theorem box27686_6_gram52_run0_eq : (box27686_6_gram48_right.bind (run row27686Orientation.signs 14 0x502143709740213032109073a4717031974071302130327170317130)) = box27686_6_gram52_run0 := by decide +kernel

private theorem box27686_6_gram52_run : box27686_6_gram48_right.bind (run row27686Orientation.signs 14 0x502143709740213032109073a4717031974071302130327170317130) = box27686_6_gram52_run0 :=
  box27686_6_gram52_run0_eq

private def box27686_6_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram52_run0 0 0 1 10 (87423006527693) false).map Grid.toRows)
private def box27686_6_gram52_left : Option (Grid 12) := box27686_6_gram52_leftRows.map Grid.ofRows
private theorem box27686_6_gram52_left_eq : splitChild? row27686Orientation.signs box27686_6_gram52_run0 0 0 1 10 (87423006527693) false = box27686_6_gram52_left := by decide +kernel

private def box27686_6_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram52_run0 0 0 1 10 (87423006527693) true).map Grid.toRows)
private def box27686_6_gram52_right : Option (Grid 12) := box27686_6_gram52_rightRows.map Grid.ofRows
private theorem box27686_6_gram52_right_eq : splitChild? row27686Orientation.signs box27686_6_gram52_run0 0 0 1 10 (87423006527693) true = box27686_6_gram52_right := by decide +kernel

private def box27686_6_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram52_left.bind (run row27686Orientation.signs 6 0xa983a970987087a3a073a341))).map Grid.toRows)
private def box27686_6_gram53_run0 : Option (Grid 12) := box27686_6_gram53_run0Rows.map Grid.ofRows
private theorem box27686_6_gram53_run0_eq : (box27686_6_gram52_left.bind (run row27686Orientation.signs 6 0xa983a970987087a3a073a341)) = box27686_6_gram53_run0 := by decide +kernel

private theorem box27686_6_gram53_run : box27686_6_gram52_left.bind (run row27686Orientation.signs 6 0xa983a970987087a3a073a341) = box27686_6_gram53_run0 :=
  box27686_6_gram53_run0_eq

def box27686_6_gram53 : Tree 12 := .close 6 0xa983a970987087a3a073a341
private theorem box27686_6_gram53_checked : box27686_6_gram53.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram52_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram53_run (by decide +kernel)

private def box27686_6_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram52_right.bind (run row27686Orientation.signs 11 0xa097a094a983a970987087a380a3a073a471a051a341))).map Grid.toRows)
private def box27686_6_gram54_run0 : Option (Grid 12) := box27686_6_gram54_run0Rows.map Grid.ofRows
private theorem box27686_6_gram54_run0_eq : (box27686_6_gram52_right.bind (run row27686Orientation.signs 11 0xa097a094a983a970987087a380a3a073a471a051a341)) = box27686_6_gram54_run0 := by decide +kernel

private theorem box27686_6_gram54_run : box27686_6_gram52_right.bind (run row27686Orientation.signs 11 0xa097a094a983a970987087a380a3a073a471a051a341) = box27686_6_gram54_run0 :=
  box27686_6_gram54_run0_eq

def box27686_6_gram54 : Tree 12 := .close 11 0xa097a094a983a970987087a380a3a073a471a051a341
private theorem box27686_6_gram54_checked : box27686_6_gram54.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram52_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram54_run (by decide +kernel)

def box27686_6_gram52 : Tree 12 := .split 14 0x502143709740213032109073a4717031974071302130327170317130 1 10 (87423006527693) box27686_6_gram53 box27686_6_gram54
private theorem box27686_6_gram52_checked : box27686_6_gram52.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram48_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram52_run box27686_6_gram52_left_eq box27686_6_gram52_right_eq box27686_6_gram53_checked box27686_6_gram54_checked

def box27686_6_gram48 : Tree 12 := .split 1 0xa974 3 7 (-12295930791605) box27686_6_gram49 box27686_6_gram52
private theorem box27686_6_gram48_checked : box27686_6_gram48.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram42_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram48_run box27686_6_gram48_left_eq box27686_6_gram48_right_eq box27686_6_gram49_checked box27686_6_gram52_checked

def box27686_6_gram42 : Tree 12 := .split 6 0x9740321021a7547170417531 1 10 (63891426070676) box27686_6_gram43 box27686_6_gram48
private theorem box27686_6_gram42_checked : box27686_6_gram42.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram41_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram42_run box27686_6_gram42_left_eq box27686_6_gram42_right_eq box27686_6_gram43_checked box27686_6_gram48_checked

private theorem box27686_6_gram55_run : box27686_6_gram41_right.bind (run row27686Orientation.signs 0 0x0) = box27686_6_gram41_right :=
  run_from_zero row27686Orientation.signs 0 box27686_6_gram41_right

private def box27686_6_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram41_right 0 0 1 10 (63891426070676) false).map Grid.toRows)
private def box27686_6_gram55_left : Option (Grid 12) := box27686_6_gram55_leftRows.map Grid.ofRows
private theorem box27686_6_gram55_left_eq : splitChild? row27686Orientation.signs box27686_6_gram41_right 0 0 1 10 (63891426070676) false = box27686_6_gram55_left := by decide +kernel

private def box27686_6_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram41_right 0 0 1 10 (63891426070676) true).map Grid.toRows)
private def box27686_6_gram55_right : Option (Grid 12) := box27686_6_gram55_rightRows.map Grid.ofRows
private theorem box27686_6_gram55_right_eq : splitChild? row27686Orientation.signs box27686_6_gram41_right 0 0 1 10 (63891426070676) true = box27686_6_gram55_right := by decide +kernel

private theorem box27686_6_gram56_run : box27686_6_gram55_left.bind (run row27686Orientation.signs 0 0x0) = box27686_6_gram55_left :=
  run_from_zero row27686Orientation.signs 0 box27686_6_gram55_left

private def box27686_6_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram55_left 0 0 3 7 (-12295930791605) false).map Grid.toRows)
private def box27686_6_gram56_left : Option (Grid 12) := box27686_6_gram56_leftRows.map Grid.ofRows
private theorem box27686_6_gram56_left_eq : splitChild? row27686Orientation.signs box27686_6_gram55_left 0 0 3 7 (-12295930791605) false = box27686_6_gram56_left := by decide +kernel

private def box27686_6_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram55_left 0 0 3 7 (-12295930791605) true).map Grid.toRows)
private def box27686_6_gram56_right : Option (Grid 12) := box27686_6_gram56_rightRows.map Grid.ofRows
private theorem box27686_6_gram56_right_eq : splitChild? row27686Orientation.signs box27686_6_gram55_left 0 0 3 7 (-12295930791605) true = box27686_6_gram56_right := by decide +kernel

private theorem box27686_6_gram57_run : box27686_6_gram56_left.bind (run row27686Orientation.signs 0 0x0) = box27686_6_gram56_left :=
  run_from_zero row27686Orientation.signs 0 box27686_6_gram56_left

private def box27686_6_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram56_left 0 0 1 7 (-134486167441727) false).map Grid.toRows)
private def box27686_6_gram57_left : Option (Grid 12) := box27686_6_gram57_leftRows.map Grid.ofRows
private theorem box27686_6_gram57_left_eq : splitChild? row27686Orientation.signs box27686_6_gram56_left 0 0 1 7 (-134486167441727) false = box27686_6_gram57_left := by decide +kernel

private def box27686_6_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram56_left 0 0 1 7 (-134486167441727) true).map Grid.toRows)
private def box27686_6_gram57_right : Option (Grid 12) := box27686_6_gram57_rightRows.map Grid.ofRows
private theorem box27686_6_gram57_right_eq : splitChild? row27686Orientation.signs box27686_6_gram56_left 0 0 1 7 (-134486167441727) true = box27686_6_gram57_right := by decide +kernel

private def box27686_6_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram57_left.bind (run row27686Orientation.signs 8 0x73a88793983191739740a37197417031))).map Grid.toRows)
private def box27686_6_gram58_run0 : Option (Grid 12) := box27686_6_gram58_run0Rows.map Grid.ofRows
private theorem box27686_6_gram58_run0_eq : (box27686_6_gram57_left.bind (run row27686Orientation.signs 8 0x73a88793983191739740a37197417031)) = box27686_6_gram58_run0 := by decide +kernel

private theorem box27686_6_gram58_run : box27686_6_gram57_left.bind (run row27686Orientation.signs 8 0x73a88793983191739740a37197417031) = box27686_6_gram58_run0 :=
  box27686_6_gram58_run0_eq

def box27686_6_gram58 : Tree 12 := .close 8 0x73a88793983191739740a37197417031
private theorem box27686_6_gram58_checked : box27686_6_gram58.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram57_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram58_run (by decide +kernel)

private def box27686_6_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram57_right.bind (run row27686Orientation.signs 8 0x73a88793983191739740a37197417031))).map Grid.toRows)
private def box27686_6_gram59_run0 : Option (Grid 12) := box27686_6_gram59_run0Rows.map Grid.ofRows
private theorem box27686_6_gram59_run0_eq : (box27686_6_gram57_right.bind (run row27686Orientation.signs 8 0x73a88793983191739740a37197417031)) = box27686_6_gram59_run0 := by decide +kernel

private theorem box27686_6_gram59_run : box27686_6_gram57_right.bind (run row27686Orientation.signs 8 0x73a88793983191739740a37197417031) = box27686_6_gram59_run0 :=
  box27686_6_gram59_run0_eq

def box27686_6_gram59 : Tree 12 := .close 8 0x73a88793983191739740a37197417031
private theorem box27686_6_gram59_checked : box27686_6_gram59.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram57_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram59_run (by decide +kernel)

def box27686_6_gram57 : Tree 12 := .split 0 0x0 1 7 (-134486167441727) box27686_6_gram58 box27686_6_gram59
private theorem box27686_6_gram57_checked : box27686_6_gram57.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram56_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram57_run box27686_6_gram57_left_eq box27686_6_gram57_right_eq box27686_6_gram58_checked box27686_6_gram59_checked

private theorem box27686_6_gram60_run : box27686_6_gram56_right.bind (run row27686Orientation.signs 0 0x0) = box27686_6_gram56_right :=
  run_from_zero row27686Orientation.signs 0 box27686_6_gram56_right

private def box27686_6_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram56_right 0 0 1 7 (-134486167441727) false).map Grid.toRows)
private def box27686_6_gram60_left : Option (Grid 12) := box27686_6_gram60_leftRows.map Grid.ofRows
private theorem box27686_6_gram60_left_eq : splitChild? row27686Orientation.signs box27686_6_gram56_right 0 0 1 7 (-134486167441727) false = box27686_6_gram60_left := by decide +kernel

private def box27686_6_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram56_right 0 0 1 7 (-134486167441727) true).map Grid.toRows)
private def box27686_6_gram60_right : Option (Grid 12) := box27686_6_gram60_rightRows.map Grid.ofRows
private theorem box27686_6_gram60_right_eq : splitChild? row27686Orientation.signs box27686_6_gram56_right 0 0 1 7 (-134486167441727) true = box27686_6_gram60_right := by decide +kernel

private def box27686_6_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram60_left.bind (run row27686Orientation.signs 8 0x4371437097409174a471547197417031))).map Grid.toRows)
private def box27686_6_gram61_run0 : Option (Grid 12) := box27686_6_gram61_run0Rows.map Grid.ofRows
private theorem box27686_6_gram61_run0_eq : (box27686_6_gram60_left.bind (run row27686Orientation.signs 8 0x4371437097409174a471547197417031)) = box27686_6_gram61_run0 := by decide +kernel

private theorem box27686_6_gram61_run : box27686_6_gram60_left.bind (run row27686Orientation.signs 8 0x4371437097409174a471547197417031) = box27686_6_gram61_run0 :=
  box27686_6_gram61_run0_eq

private def box27686_6_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram61_run0 0 0 1 10 (40359845613659) false).map Grid.toRows)
private def box27686_6_gram61_left : Option (Grid 12) := box27686_6_gram61_leftRows.map Grid.ofRows
private theorem box27686_6_gram61_left_eq : splitChild? row27686Orientation.signs box27686_6_gram61_run0 0 0 1 10 (40359845613659) false = box27686_6_gram61_left := by decide +kernel

private def box27686_6_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram61_run0 0 0 1 10 (40359845613659) true).map Grid.toRows)
private def box27686_6_gram61_right : Option (Grid 12) := box27686_6_gram61_rightRows.map Grid.ofRows
private theorem box27686_6_gram61_right_eq : splitChild? row27686Orientation.signs box27686_6_gram61_run0 0 0 1 10 (40359845613659) true = box27686_6_gram61_right := by decide +kernel

private def box27686_6_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram61_left.bind (run row27686Orientation.signs 9 0x987387a19871874184a184a585a154a1a471))).map Grid.toRows)
private def box27686_6_gram62_run0 : Option (Grid 12) := box27686_6_gram62_run0Rows.map Grid.ofRows
private theorem box27686_6_gram62_run0_eq : (box27686_6_gram61_left.bind (run row27686Orientation.signs 9 0x987387a19871874184a184a585a154a1a471)) = box27686_6_gram62_run0 := by decide +kernel

private theorem box27686_6_gram62_run : box27686_6_gram61_left.bind (run row27686Orientation.signs 9 0x987387a19871874184a184a585a154a1a471) = box27686_6_gram62_run0 :=
  box27686_6_gram62_run0_eq

def box27686_6_gram62 : Tree 12 := .close 9 0x987387a19871874184a184a585a154a1a471
private theorem box27686_6_gram62_checked : box27686_6_gram62.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram61_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram62_run (by decide +kernel)

private def box27686_6_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram61_right.bind (run row27686Orientation.signs 5 0x987387a1987187a3a341))).map Grid.toRows)
private def box27686_6_gram63_run0 : Option (Grid 12) := box27686_6_gram63_run0Rows.map Grid.ofRows
private theorem box27686_6_gram63_run0_eq : (box27686_6_gram61_right.bind (run row27686Orientation.signs 5 0x987387a1987187a3a341)) = box27686_6_gram63_run0 := by decide +kernel

private theorem box27686_6_gram63_run : box27686_6_gram61_right.bind (run row27686Orientation.signs 5 0x987387a1987187a3a341) = box27686_6_gram63_run0 :=
  box27686_6_gram63_run0_eq

def box27686_6_gram63 : Tree 12 := .close 5 0x987387a1987187a3a341
private theorem box27686_6_gram63_checked : box27686_6_gram63.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram61_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram63_run (by decide +kernel)

def box27686_6_gram61 : Tree 12 := .split 8 0x4371437097409174a471547197417031 1 10 (40359845613659) box27686_6_gram62 box27686_6_gram63
private theorem box27686_6_gram61_checked : box27686_6_gram61.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram60_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram61_run box27686_6_gram61_left_eq box27686_6_gram61_right_eq box27686_6_gram62_checked box27686_6_gram63_checked

private def box27686_6_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram60_right.bind (run row27686Orientation.signs 2 0x54717031))).map Grid.toRows)
private def box27686_6_gram64_run0 : Option (Grid 12) := box27686_6_gram64_run0Rows.map Grid.ofRows
private theorem box27686_6_gram64_run0_eq : (box27686_6_gram60_right.bind (run row27686Orientation.signs 2 0x54717031)) = box27686_6_gram64_run0 := by decide +kernel

private theorem box27686_6_gram64_run : box27686_6_gram60_right.bind (run row27686Orientation.signs 2 0x54717031) = box27686_6_gram64_run0 :=
  box27686_6_gram64_run0_eq

private def box27686_6_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram64_run0 0 0 1 10 (40359845613659) false).map Grid.toRows)
private def box27686_6_gram64_left : Option (Grid 12) := box27686_6_gram64_leftRows.map Grid.ofRows
private theorem box27686_6_gram64_left_eq : splitChild? row27686Orientation.signs box27686_6_gram64_run0 0 0 1 10 (40359845613659) false = box27686_6_gram64_left := by decide +kernel

private def box27686_6_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram64_run0 0 0 1 10 (40359845613659) true).map Grid.toRows)
private def box27686_6_gram64_right : Option (Grid 12) := box27686_6_gram64_rightRows.map Grid.ofRows
private theorem box27686_6_gram64_right_eq : splitChild? row27686Orientation.signs box27686_6_gram64_run0 0 0 1 10 (40359845613659) true = box27686_6_gram64_right := by decide +kernel

private def box27686_6_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram64_left.bind (run row27686Orientation.signs 14 0x90839873807387a1974087a39741a34191434371437575a154a1a471))).map Grid.toRows)
private def box27686_6_gram65_run0 : Option (Grid 12) := box27686_6_gram65_run0Rows.map Grid.ofRows
private theorem box27686_6_gram65_run0_eq : (box27686_6_gram64_left.bind (run row27686Orientation.signs 14 0x90839873807387a1974087a39741a34191434371437575a154a1a471)) = box27686_6_gram65_run0 := by decide +kernel

private theorem box27686_6_gram65_run : box27686_6_gram64_left.bind (run row27686Orientation.signs 14 0x90839873807387a1974087a39741a34191434371437575a154a1a471) = box27686_6_gram65_run0 :=
  box27686_6_gram65_run0_eq

def box27686_6_gram65 : Tree 12 := .close 14 0x90839873807387a1974087a39741a34191434371437575a154a1a471
private theorem box27686_6_gram65_checked : box27686_6_gram65.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram64_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram65_run (by decide +kernel)

private def box27686_6_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram64_right.bind (run row27686Orientation.signs 13 0x987387a19871974087a39741a34191434371437575a154a1a471))).map Grid.toRows)
private def box27686_6_gram66_run0 : Option (Grid 12) := box27686_6_gram66_run0Rows.map Grid.ofRows
private theorem box27686_6_gram66_run0_eq : (box27686_6_gram64_right.bind (run row27686Orientation.signs 13 0x987387a19871974087a39741a34191434371437575a154a1a471)) = box27686_6_gram66_run0 := by decide +kernel

private theorem box27686_6_gram66_run : box27686_6_gram64_right.bind (run row27686Orientation.signs 13 0x987387a19871974087a39741a34191434371437575a154a1a471) = box27686_6_gram66_run0 :=
  box27686_6_gram66_run0_eq

def box27686_6_gram66 : Tree 12 := .close 13 0x987387a19871974087a39741a34191434371437575a154a1a471
private theorem box27686_6_gram66_checked : box27686_6_gram66.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram64_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram66_run (by decide +kernel)

def box27686_6_gram64 : Tree 12 := .split 2 0x54717031 1 10 (40359845613659) box27686_6_gram65 box27686_6_gram66
private theorem box27686_6_gram64_checked : box27686_6_gram64.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram60_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram64_run box27686_6_gram64_left_eq box27686_6_gram64_right_eq box27686_6_gram65_checked box27686_6_gram66_checked

def box27686_6_gram60 : Tree 12 := .split 0 0x0 1 7 (-134486167441727) box27686_6_gram61 box27686_6_gram64
private theorem box27686_6_gram60_checked : box27686_6_gram60.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram56_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram60_run box27686_6_gram60_left_eq box27686_6_gram60_right_eq box27686_6_gram61_checked box27686_6_gram64_checked

def box27686_6_gram56 : Tree 12 := .split 0 0x0 3 7 (-12295930791605) box27686_6_gram57 box27686_6_gram60
private theorem box27686_6_gram56_checked : box27686_6_gram56.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram55_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram56_run box27686_6_gram56_left_eq box27686_6_gram56_right_eq box27686_6_gram57_checked box27686_6_gram60_checked

private def box27686_6_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram55_right.bind (run row27686Orientation.signs 3 0xa94175a1a471))).map Grid.toRows)
private def box27686_6_gram67_run0 : Option (Grid 12) := box27686_6_gram67_run0Rows.map Grid.ofRows
private theorem box27686_6_gram67_run0_eq : (box27686_6_gram55_right.bind (run row27686Orientation.signs 3 0xa94175a1a471)) = box27686_6_gram67_run0 := by decide +kernel

private theorem box27686_6_gram67_run : box27686_6_gram55_right.bind (run row27686Orientation.signs 3 0xa94175a1a471) = box27686_6_gram67_run0 :=
  box27686_6_gram67_run0_eq

private def box27686_6_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram67_run0 0 0 3 7 (-12295930791605) false).map Grid.toRows)
private def box27686_6_gram67_left : Option (Grid 12) := box27686_6_gram67_leftRows.map Grid.ofRows
private theorem box27686_6_gram67_left_eq : splitChild? row27686Orientation.signs box27686_6_gram67_run0 0 0 3 7 (-12295930791605) false = box27686_6_gram67_left := by decide +kernel

private def box27686_6_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram67_run0 0 0 3 7 (-12295930791605) true).map Grid.toRows)
private def box27686_6_gram67_right : Option (Grid 12) := box27686_6_gram67_rightRows.map Grid.ofRows
private theorem box27686_6_gram67_right_eq : splitChild? row27686Orientation.signs box27686_6_gram67_run0 0 0 3 7 (-12295930791605) true = box27686_6_gram67_right := by decide +kernel

private theorem box27686_6_gram68_run : box27686_6_gram67_left.bind (run row27686Orientation.signs 0 0x0) = box27686_6_gram67_left :=
  run_from_zero row27686Orientation.signs 0 box27686_6_gram67_left

private def box27686_6_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram67_left 0 0 1 7 (-134486167441727) false).map Grid.toRows)
private def box27686_6_gram68_left : Option (Grid 12) := box27686_6_gram68_leftRows.map Grid.ofRows
private theorem box27686_6_gram68_left_eq : splitChild? row27686Orientation.signs box27686_6_gram67_left 0 0 1 7 (-134486167441727) false = box27686_6_gram68_left := by decide +kernel

private def box27686_6_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram67_left 0 0 1 7 (-134486167441727) true).map Grid.toRows)
private def box27686_6_gram68_right : Option (Grid 12) := box27686_6_gram68_rightRows.map Grid.ofRows
private theorem box27686_6_gram68_right_eq : splitChild? row27686Orientation.signs box27686_6_gram67_left 0 0 1 7 (-134486167441727) true = box27686_6_gram68_right := by decide +kernel

private def box27686_6_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram68_left.bind (run row27686Orientation.signs 14 0x73a88793a3419831974091739073437143519740a471547197417031))).map Grid.toRows)
private def box27686_6_gram69_run0 : Option (Grid 12) := box27686_6_gram69_run0Rows.map Grid.ofRows
private theorem box27686_6_gram69_run0_eq : (box27686_6_gram68_left.bind (run row27686Orientation.signs 14 0x73a88793a3419831974091739073437143519740a471547197417031)) = box27686_6_gram69_run0 := by decide +kernel

private theorem box27686_6_gram69_run : box27686_6_gram68_left.bind (run row27686Orientation.signs 14 0x73a88793a3419831974091739073437143519740a471547197417031) = box27686_6_gram69_run0 :=
  box27686_6_gram69_run0_eq

def box27686_6_gram69 : Tree 12 := .close 14 0x73a88793a3419831974091739073437143519740a471547197417031
private theorem box27686_6_gram69_checked : box27686_6_gram69.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram68_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram69_run (by decide +kernel)

private def box27686_6_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram68_right.bind (run row27686Orientation.signs 19 0x73a88793a37198319740914073a88793a37198314031917343719740437575a154a197417031))).map Grid.toRows)
private def box27686_6_gram70_run0 : Option (Grid 12) := box27686_6_gram70_run0Rows.map Grid.ofRows
private theorem box27686_6_gram70_run0_eq : (box27686_6_gram68_right.bind (run row27686Orientation.signs 19 0x73a88793a37198319740914073a88793a37198314031917343719740437575a154a197417031)) = box27686_6_gram70_run0 := by decide +kernel

private theorem box27686_6_gram70_run : box27686_6_gram68_right.bind (run row27686Orientation.signs 19 0x73a88793a37198319740914073a88793a37198314031917343719740437575a154a197417031) = box27686_6_gram70_run0 :=
  box27686_6_gram70_run0_eq

def box27686_6_gram70 : Tree 12 := .close 19 0x73a88793a37198319740914073a88793a37198314031917343719740437575a154a197417031
private theorem box27686_6_gram70_checked : box27686_6_gram70.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram68_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram70_run (by decide +kernel)

def box27686_6_gram68 : Tree 12 := .split 0 0x0 1 7 (-134486167441727) box27686_6_gram69 box27686_6_gram70
private theorem box27686_6_gram68_checked : box27686_6_gram68.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram67_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram68_run box27686_6_gram68_left_eq box27686_6_gram68_right_eq box27686_6_gram69_checked box27686_6_gram70_checked

private theorem box27686_6_gram71_run : box27686_6_gram67_right.bind (run row27686Orientation.signs 0 0x0) = box27686_6_gram67_right :=
  run_from_zero row27686Orientation.signs 0 box27686_6_gram67_right

private def box27686_6_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram67_right 0 0 1 7 (-134486167441727) false).map Grid.toRows)
private def box27686_6_gram71_left : Option (Grid 12) := box27686_6_gram71_leftRows.map Grid.ofRows
private theorem box27686_6_gram71_left_eq : splitChild? row27686Orientation.signs box27686_6_gram67_right 0 0 1 7 (-134486167441727) false = box27686_6_gram71_left := by decide +kernel

private def box27686_6_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram67_right 0 0 1 7 (-134486167441727) true).map Grid.toRows)
private def box27686_6_gram71_right : Option (Grid 12) := box27686_6_gram71_rightRows.map Grid.ofRows
private theorem box27686_6_gram71_right_eq : splitChild? row27686Orientation.signs box27686_6_gram67_right 0 0 1 7 (-134486167441727) true = box27686_6_gram71_right := by decide +kernel

private def box27686_6_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram71_left.bind (run row27686Orientation.signs 13 0x90739740907350414031974054714371437075a1a47197417031))).map Grid.toRows)
private def box27686_6_gram72_run0 : Option (Grid 12) := box27686_6_gram72_run0Rows.map Grid.ofRows
private theorem box27686_6_gram72_run0_eq : (box27686_6_gram71_left.bind (run row27686Orientation.signs 13 0x90739740907350414031974054714371437075a1a47197417031)) = box27686_6_gram72_run0 := by decide +kernel

private theorem box27686_6_gram72_run : box27686_6_gram71_left.bind (run row27686Orientation.signs 13 0x90739740907350414031974054714371437075a1a47197417031) = box27686_6_gram72_run0 :=
  box27686_6_gram72_run0_eq

private def box27686_6_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram72_run0 0 0 1 10 (87423006527693) false).map Grid.toRows)
private def box27686_6_gram72_left : Option (Grid 12) := box27686_6_gram72_leftRows.map Grid.ofRows
private theorem box27686_6_gram72_left_eq : splitChild? row27686Orientation.signs box27686_6_gram72_run0 0 0 1 10 (87423006527693) false = box27686_6_gram72_left := by decide +kernel

private def box27686_6_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram72_run0 0 0 1 10 (87423006527693) true).map Grid.toRows)
private def box27686_6_gram72_right : Option (Grid 12) := box27686_6_gram72_rightRows.map Grid.ofRows
private theorem box27686_6_gram72_right_eq : splitChild? row27686Orientation.signs box27686_6_gram72_run0 0 0 1 10 (87423006527693) true = box27686_6_gram72_right := by decide +kernel

private def box27686_6_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram72_left.bind (run row27686Orientation.signs 5 0x987387a1987087a3a341))).map Grid.toRows)
private def box27686_6_gram73_run0 : Option (Grid 12) := box27686_6_gram73_run0Rows.map Grid.ofRows
private theorem box27686_6_gram73_run0_eq : (box27686_6_gram72_left.bind (run row27686Orientation.signs 5 0x987387a1987087a3a341)) = box27686_6_gram73_run0 := by decide +kernel

private theorem box27686_6_gram73_run : box27686_6_gram72_left.bind (run row27686Orientation.signs 5 0x987387a1987087a3a341) = box27686_6_gram73_run0 :=
  box27686_6_gram73_run0_eq

def box27686_6_gram73 : Tree 12 := .close 5 0x987387a1987087a3a341
private theorem box27686_6_gram73_checked : box27686_6_gram73.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram72_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram73_run (by decide +kernel)

private def box27686_6_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram72_right.bind (run row27686Orientation.signs 14 0xa09790a4a094a983a341a0419870a94087a380a3a471a051a341a041))).map Grid.toRows)
private def box27686_6_gram74_run0 : Option (Grid 12) := box27686_6_gram74_run0Rows.map Grid.ofRows
private theorem box27686_6_gram74_run0_eq : (box27686_6_gram72_right.bind (run row27686Orientation.signs 14 0xa09790a4a094a983a341a0419870a94087a380a3a471a051a341a041)) = box27686_6_gram74_run0 := by decide +kernel

private theorem box27686_6_gram74_run : box27686_6_gram72_right.bind (run row27686Orientation.signs 14 0xa09790a4a094a983a341a0419870a94087a380a3a471a051a341a041) = box27686_6_gram74_run0 :=
  box27686_6_gram74_run0_eq

def box27686_6_gram74 : Tree 12 := .close 14 0xa09790a4a094a983a341a0419870a94087a380a3a471a051a341a041
private theorem box27686_6_gram74_checked : box27686_6_gram74.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram72_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram74_run (by decide +kernel)

def box27686_6_gram72 : Tree 12 := .split 13 0x90739740907350414031974054714371437075a1a47197417031 1 10 (87423006527693) box27686_6_gram73 box27686_6_gram74
private theorem box27686_6_gram72_checked : box27686_6_gram72.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram71_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram72_run box27686_6_gram72_left_eq box27686_6_gram72_right_eq box27686_6_gram73_checked box27686_6_gram74_checked

private def box27686_6_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram71_right.bind (run row27686Orientation.signs 9 0x9173974040314371435154a1a47197417031))).map Grid.toRows)
private def box27686_6_gram75_run0 : Option (Grid 12) := box27686_6_gram75_run0Rows.map Grid.ofRows
private theorem box27686_6_gram75_run0_eq : (box27686_6_gram71_right.bind (run row27686Orientation.signs 9 0x9173974040314371435154a1a47197417031)) = box27686_6_gram75_run0 := by decide +kernel

private theorem box27686_6_gram75_run : box27686_6_gram71_right.bind (run row27686Orientation.signs 9 0x9173974040314371435154a1a47197417031) = box27686_6_gram75_run0 :=
  box27686_6_gram75_run0_eq

private def box27686_6_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram75_run0 0 0 1 10 (87423006527693) false).map Grid.toRows)
private def box27686_6_gram75_left : Option (Grid 12) := box27686_6_gram75_leftRows.map Grid.ofRows
private theorem box27686_6_gram75_left_eq : splitChild? row27686Orientation.signs box27686_6_gram75_run0 0 0 1 10 (87423006527693) false = box27686_6_gram75_left := by decide +kernel

private def box27686_6_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram75_run0 0 0 1 10 (87423006527693) true).map Grid.toRows)
private def box27686_6_gram75_right : Option (Grid 12) := box27686_6_gram75_rightRows.map Grid.ofRows
private theorem box27686_6_gram75_right_eq : splitChild? row27686Orientation.signs box27686_6_gram75_run0 0 0 1 10 (87423006527693) true = box27686_6_gram75_right := by decide +kernel

private def box27686_6_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram75_left.bind (run row27686Orientation.signs 5 0x987387a1987187a3a341))).map Grid.toRows)
private def box27686_6_gram76_run0 : Option (Grid 12) := box27686_6_gram76_run0Rows.map Grid.ofRows
private theorem box27686_6_gram76_run0_eq : (box27686_6_gram75_left.bind (run row27686Orientation.signs 5 0x987387a1987187a3a341)) = box27686_6_gram76_run0 := by decide +kernel

private theorem box27686_6_gram76_run : box27686_6_gram75_left.bind (run row27686Orientation.signs 5 0x987387a1987187a3a341) = box27686_6_gram76_run0 :=
  box27686_6_gram76_run0_eq

def box27686_6_gram76 : Tree 12 := .close 5 0x987387a1987187a3a341
private theorem box27686_6_gram76_checked : box27686_6_gram76.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram75_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram76_run (by decide +kernel)

private def box27686_6_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram75_right.bind (run row27686Orientation.signs 22 0x40a8a09884a780a7a087a094709487938493a9839783807387a19871a94087a3a051a341a041504154a1a471))).map Grid.toRows)
private def box27686_6_gram77_run0 : Option (Grid 12) := box27686_6_gram77_run0Rows.map Grid.ofRows
private theorem box27686_6_gram77_run0_eq : (box27686_6_gram75_right.bind (run row27686Orientation.signs 22 0x40a8a09884a780a7a087a094709487938493a9839783807387a19871a94087a3a051a341a041504154a1a471)) = box27686_6_gram77_run0 := by decide +kernel

private theorem box27686_6_gram77_run : box27686_6_gram75_right.bind (run row27686Orientation.signs 22 0x40a8a09884a780a7a087a094709487938493a9839783807387a19871a94087a3a051a341a041504154a1a471) = box27686_6_gram77_run0 :=
  box27686_6_gram77_run0_eq

def box27686_6_gram77 : Tree 12 := .close 22 0x40a8a09884a780a7a087a094709487938493a9839783807387a19871a94087a3a051a341a041504154a1a471
private theorem box27686_6_gram77_checked : box27686_6_gram77.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram75_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram77_run (by decide +kernel)

def box27686_6_gram75 : Tree 12 := .split 9 0x9173974040314371435154a1a47197417031 1 10 (87423006527693) box27686_6_gram76 box27686_6_gram77
private theorem box27686_6_gram75_checked : box27686_6_gram75.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram71_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram75_run box27686_6_gram75_left_eq box27686_6_gram75_right_eq box27686_6_gram76_checked box27686_6_gram77_checked

def box27686_6_gram71 : Tree 12 := .split 0 0x0 1 7 (-134486167441727) box27686_6_gram72 box27686_6_gram75
private theorem box27686_6_gram71_checked : box27686_6_gram71.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram67_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram71_run box27686_6_gram71_left_eq box27686_6_gram71_right_eq box27686_6_gram72_checked box27686_6_gram75_checked

def box27686_6_gram67 : Tree 12 := .split 3 0xa94175a1a471 3 7 (-12295930791605) box27686_6_gram68 box27686_6_gram71
private theorem box27686_6_gram67_checked : box27686_6_gram67.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram55_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram67_run box27686_6_gram67_left_eq box27686_6_gram67_right_eq box27686_6_gram68_checked box27686_6_gram71_checked

def box27686_6_gram55 : Tree 12 := .split 0 0x0 1 10 (63891426070676) box27686_6_gram56 box27686_6_gram67
private theorem box27686_6_gram55_checked : box27686_6_gram55.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram41_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram55_run box27686_6_gram55_left_eq box27686_6_gram55_right_eq box27686_6_gram56_checked box27686_6_gram67_checked

def box27686_6_gram41 : Tree 12 := .split 0 0x0 1 7 (-158017747898744) box27686_6_gram42 box27686_6_gram55
private theorem box27686_6_gram41_checked : box27686_6_gram41.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram21_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram41_run box27686_6_gram41_left_eq box27686_6_gram41_right_eq box27686_6_gram42_checked box27686_6_gram55_checked

def box27686_6_gram21 : Tree 12 := .split 0 0x0 3 7 (-36448912969870) box27686_6_gram22 box27686_6_gram41
theorem box27686_6_gram21_checked : box27686_6_gram21.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram20_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram21_run box27686_6_gram21_left_eq box27686_6_gram21_right_eq box27686_6_gram22_checked box27686_6_gram41_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
