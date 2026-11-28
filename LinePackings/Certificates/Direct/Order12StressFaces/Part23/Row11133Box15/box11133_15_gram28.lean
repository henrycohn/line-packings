module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11133Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11133Box15.Bounds

/-! # Gram checks for row 11133 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box11133_15_gram28_run : box11133_15_gram2_right.bind (run row11133Orientation.signs 0 0x0) = box11133_15_gram2_right :=
  run_from_zero row11133Orientation.signs 0 box11133_15_gram2_right

private def box11133_15_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_15_gram2_right 0 0 3 4 (67497401150975) false).map Grid.toRows)
private def box11133_15_gram28_left : Option (Grid 12) := box11133_15_gram28_leftRows.map Grid.ofRows
private theorem box11133_15_gram28_left_eq : splitChild? row11133Orientation.signs box11133_15_gram2_right 0 0 3 4 (67497401150975) false = box11133_15_gram28_left := by decide +kernel

private def box11133_15_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_15_gram2_right 0 0 3 4 (67497401150975) true).map Grid.toRows)
private def box11133_15_gram28_right : Option (Grid 12) := box11133_15_gram28_rightRows.map Grid.ofRows
private theorem box11133_15_gram28_right_eq : splitChild? row11133Orientation.signs box11133_15_gram2_right 0 0 3 4 (67497401150975) true = box11133_15_gram28_right := by decide +kernel

private theorem box11133_15_gram29_run : box11133_15_gram28_left.bind (run row11133Orientation.signs 0 0x0) = box11133_15_gram28_left :=
  run_from_zero row11133Orientation.signs 0 box11133_15_gram28_left

private def box11133_15_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_15_gram28_left 0 0 3 6 (91129727896485) false).map Grid.toRows)
private def box11133_15_gram29_left : Option (Grid 12) := box11133_15_gram29_leftRows.map Grid.ofRows
private theorem box11133_15_gram29_left_eq : splitChild? row11133Orientation.signs box11133_15_gram28_left 0 0 3 6 (91129727896485) false = box11133_15_gram29_left := by decide +kernel

private def box11133_15_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_15_gram28_left 0 0 3 6 (91129727896485) true).map Grid.toRows)
private def box11133_15_gram29_right : Option (Grid 12) := box11133_15_gram29_rightRows.map Grid.ofRows
private theorem box11133_15_gram29_right_eq : splitChild? row11133Orientation.signs box11133_15_gram28_left 0 0 3 6 (91129727896485) true = box11133_15_gram29_right := by decide +kernel

private theorem box11133_15_gram30_run : box11133_15_gram29_left.bind (run row11133Orientation.signs 0 0x0) = box11133_15_gram29_left :=
  run_from_zero row11133Orientation.signs 0 box11133_15_gram29_left

private def box11133_15_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_15_gram29_left 0 0 3 4 (48686886552288) false).map Grid.toRows)
private def box11133_15_gram30_left : Option (Grid 12) := box11133_15_gram30_leftRows.map Grid.ofRows
private theorem box11133_15_gram30_left_eq : splitChild? row11133Orientation.signs box11133_15_gram29_left 0 0 3 4 (48686886552288) false = box11133_15_gram30_left := by decide +kernel

private def box11133_15_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_15_gram29_left 0 0 3 4 (48686886552288) true).map Grid.toRows)
private def box11133_15_gram30_right : Option (Grid 12) := box11133_15_gram30_rightRows.map Grid.ofRows
private theorem box11133_15_gram30_right_eq : splitChild? row11133Orientation.signs box11133_15_gram29_left 0 0 3 4 (48686886552288) true = box11133_15_gram30_right := by decide +kernel

private theorem box11133_15_gram31_run : box11133_15_gram30_left.bind (run row11133Orientation.signs 0 0x0) = box11133_15_gram30_left :=
  run_from_zero row11133Orientation.signs 0 box11133_15_gram30_left

private def box11133_15_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_15_gram30_left 0 0 3 6 (80920835239338) false).map Grid.toRows)
private def box11133_15_gram31_left : Option (Grid 12) := box11133_15_gram31_leftRows.map Grid.ofRows
private theorem box11133_15_gram31_left_eq : splitChild? row11133Orientation.signs box11133_15_gram30_left 0 0 3 6 (80920835239338) false = box11133_15_gram31_left := by decide +kernel

private def box11133_15_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_15_gram30_left 0 0 3 6 (80920835239338) true).map Grid.toRows)
private def box11133_15_gram31_right : Option (Grid 12) := box11133_15_gram31_rightRows.map Grid.ofRows
private theorem box11133_15_gram31_right_eq : splitChild? row11133Orientation.signs box11133_15_gram30_left 0 0 3 6 (80920835239338) true = box11133_15_gram31_right := by decide +kernel

private def box11133_15_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_15_gram31_left.bind (run row11133Orientation.signs 1 0x9364))).map Grid.toRows)
private def box11133_15_gram32_run0 : Option (Grid 12) := box11133_15_gram32_run0Rows.map Grid.ofRows
private theorem box11133_15_gram32_run0_eq : (box11133_15_gram31_left.bind (run row11133Orientation.signs 1 0x9364)) = box11133_15_gram32_run0 := by decide +kernel

private theorem box11133_15_gram32_run : box11133_15_gram31_left.bind (run row11133Orientation.signs 1 0x9364) = box11133_15_gram32_run0 :=
  box11133_15_gram32_run0_eq

private def box11133_15_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_15_gram32_run0 0 0 3 4 (39281629252945) false).map Grid.toRows)
private def box11133_15_gram32_left : Option (Grid 12) := box11133_15_gram32_leftRows.map Grid.ofRows
private theorem box11133_15_gram32_left_eq : splitChild? row11133Orientation.signs box11133_15_gram32_run0 0 0 3 4 (39281629252945) false = box11133_15_gram32_left := by decide +kernel

private def box11133_15_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_15_gram32_run0 0 0 3 4 (39281629252945) true).map Grid.toRows)
private def box11133_15_gram32_right : Option (Grid 12) := box11133_15_gram32_rightRows.map Grid.ofRows
private theorem box11133_15_gram32_right_eq : splitChild? row11133Orientation.signs box11133_15_gram32_run0 0 0 3 4 (39281629252945) true = box11133_15_gram32_right := by decide +kernel

private def box11133_15_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_15_gram32_left.bind (run row11133Orientation.signs 9 0x632032b4b38484936031b2a59364a2436143))).map Grid.toRows)
private def box11133_15_gram33_run0 : Option (Grid 12) := box11133_15_gram33_run0Rows.map Grid.ofRows
private theorem box11133_15_gram33_run0_eq : (box11133_15_gram32_left.bind (run row11133Orientation.signs 9 0x632032b4b38484936031b2a59364a2436143)) = box11133_15_gram33_run0 := by decide +kernel

private theorem box11133_15_gram33_run : box11133_15_gram32_left.bind (run row11133Orientation.signs 9 0x632032b4b38484936031b2a59364a2436143) = box11133_15_gram33_run0 :=
  box11133_15_gram33_run0_eq

def box11133_15_gram33 : Tree 12 := .close 9 0x632032b4b38484936031b2a59364a2436143
private theorem box11133_15_gram33_checked : box11133_15_gram33.checkToFrom row11133Orientation.signs (fun _ => false) box11133_15_gram32_left = true :=
  Tree.checkToFrom_close_eq box11133_15_gram33_run (by decide +kernel)

private def box11133_15_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_15_gram32_right.bind (run row11133Orientation.signs 11 0xb3848493b483b3423240b398b2a593648493a2434031))).map Grid.toRows)
private def box11133_15_gram34_run0 : Option (Grid 12) := box11133_15_gram34_run0Rows.map Grid.ofRows
private theorem box11133_15_gram34_run0_eq : (box11133_15_gram32_right.bind (run row11133Orientation.signs 11 0xb3848493b483b3423240b398b2a593648493a2434031)) = box11133_15_gram34_run0 := by decide +kernel

private theorem box11133_15_gram34_run : box11133_15_gram32_right.bind (run row11133Orientation.signs 11 0xb3848493b483b3423240b398b2a593648493a2434031) = box11133_15_gram34_run0 :=
  box11133_15_gram34_run0_eq

def box11133_15_gram34 : Tree 12 := .close 11 0xb3848493b483b3423240b398b2a593648493a2434031
private theorem box11133_15_gram34_checked : box11133_15_gram34.checkToFrom row11133Orientation.signs (fun _ => false) box11133_15_gram32_right = true :=
  Tree.checkToFrom_close_eq box11133_15_gram34_run (by decide +kernel)

def box11133_15_gram32 : Tree 12 := .split 1 0x9364 3 4 (39281629252945) box11133_15_gram33 box11133_15_gram34
private theorem box11133_15_gram32_checked : box11133_15_gram32.checkToFrom row11133Orientation.signs (fun _ => false) box11133_15_gram31_left = true :=
  Tree.checkToFrom_split_eq box11133_15_gram32_run box11133_15_gram32_left_eq box11133_15_gram32_right_eq box11133_15_gram33_checked box11133_15_gram34_checked

private theorem box11133_15_gram35_run : box11133_15_gram31_right.bind (run row11133Orientation.signs 0 0x0) = box11133_15_gram31_right :=
  run_from_zero row11133Orientation.signs 0 box11133_15_gram31_right

private def box11133_15_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_15_gram31_right 0 0 3 4 (39281629252945) false).map Grid.toRows)
private def box11133_15_gram35_left : Option (Grid 12) := box11133_15_gram35_leftRows.map Grid.ofRows
private theorem box11133_15_gram35_left_eq : splitChild? row11133Orientation.signs box11133_15_gram31_right 0 0 3 4 (39281629252945) false = box11133_15_gram35_left := by decide +kernel

private def box11133_15_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_15_gram31_right 0 0 3 4 (39281629252945) true).map Grid.toRows)
private def box11133_15_gram35_right : Option (Grid 12) := box11133_15_gram35_rightRows.map Grid.ofRows
private theorem box11133_15_gram35_right_eq : splitChild? row11133Orientation.signs box11133_15_gram31_right 0 0 3 4 (39281629252945) true = box11133_15_gram35_right := by decide +kernel

private def box11133_15_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_15_gram35_left.bind (run row11133Orientation.signs 29 0xb430b398b0655063b943b643b043b342653260323261603121305320321053ba32b4b384a36484932140b2a5b6a4a67493647463a24350424031))).map Grid.toRows)
private def box11133_15_gram36_run0 : Option (Grid 12) := box11133_15_gram36_run0Rows.map Grid.ofRows
private theorem box11133_15_gram36_run0_eq : (box11133_15_gram35_left.bind (run row11133Orientation.signs 29 0xb430b398b0655063b943b643b043b342653260323261603121305320321053ba32b4b384a36484932140b2a5b6a4a67493647463a24350424031)) = box11133_15_gram36_run0 := by decide +kernel

private theorem box11133_15_gram36_run : box11133_15_gram35_left.bind (run row11133Orientation.signs 29 0xb430b398b0655063b943b643b043b342653260323261603121305320321053ba32b4b384a36484932140b2a5b6a4a67493647463a24350424031) = box11133_15_gram36_run0 :=
  box11133_15_gram36_run0_eq

def box11133_15_gram36 : Tree 12 := .close 29 0xb430b398b0655063b943b643b043b342653260323261603121305320321053ba32b4b384a36484932140b2a5b6a4a67493647463a24350424031
private theorem box11133_15_gram36_checked : box11133_15_gram36.checkToFrom row11133Orientation.signs (fun _ => false) box11133_15_gram35_left = true :=
  Tree.checkToFrom_close_eq box11133_15_gram36_run (by decide +kernel)

private def box11133_15_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_15_gram35_right.bind (run row11133Orientation.signs 8 0x43b88493b3423240b2a59364a2434031))).map Grid.toRows)
private def box11133_15_gram37_run0 : Option (Grid 12) := box11133_15_gram37_run0Rows.map Grid.ofRows
private theorem box11133_15_gram37_run0_eq : (box11133_15_gram35_right.bind (run row11133Orientation.signs 8 0x43b88493b3423240b2a59364a2434031)) = box11133_15_gram37_run0 := by decide +kernel

private theorem box11133_15_gram37_run : box11133_15_gram35_right.bind (run row11133Orientation.signs 8 0x43b88493b3423240b2a59364a2434031) = box11133_15_gram37_run0 :=
  box11133_15_gram37_run0_eq

def box11133_15_gram37 : Tree 12 := .close 8 0x43b88493b3423240b2a59364a2434031
private theorem box11133_15_gram37_checked : box11133_15_gram37.checkToFrom row11133Orientation.signs (fun _ => false) box11133_15_gram35_right = true :=
  Tree.checkToFrom_close_eq box11133_15_gram37_run (by decide +kernel)

def box11133_15_gram35 : Tree 12 := .split 0 0x0 3 4 (39281629252945) box11133_15_gram36 box11133_15_gram37
private theorem box11133_15_gram35_checked : box11133_15_gram35.checkToFrom row11133Orientation.signs (fun _ => false) box11133_15_gram31_right = true :=
  Tree.checkToFrom_split_eq box11133_15_gram35_run box11133_15_gram35_left_eq box11133_15_gram35_right_eq box11133_15_gram36_checked box11133_15_gram37_checked

def box11133_15_gram31 : Tree 12 := .split 0 0x0 3 6 (80920835239338) box11133_15_gram32 box11133_15_gram35
private theorem box11133_15_gram31_checked : box11133_15_gram31.checkToFrom row11133Orientation.signs (fun _ => false) box11133_15_gram30_left = true :=
  Tree.checkToFrom_split_eq box11133_15_gram31_run box11133_15_gram31_left_eq box11133_15_gram31_right_eq box11133_15_gram32_checked box11133_15_gram35_checked

private def box11133_15_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_15_gram30_right.bind (run row11133Orientation.signs 14 0xb2a5a24392437432324072634263b043b3423240b2a59364a2434031))).map Grid.toRows)
private def box11133_15_gram38_run0 : Option (Grid 12) := box11133_15_gram38_run0Rows.map Grid.ofRows
private theorem box11133_15_gram38_run0_eq : (box11133_15_gram30_right.bind (run row11133Orientation.signs 14 0xb2a5a24392437432324072634263b043b3423240b2a59364a2434031)) = box11133_15_gram38_run0 := by decide +kernel

private theorem box11133_15_gram38_run : box11133_15_gram30_right.bind (run row11133Orientation.signs 14 0xb2a5a24392437432324072634263b043b3423240b2a59364a2434031) = box11133_15_gram38_run0 :=
  box11133_15_gram38_run0_eq

private def box11133_15_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_15_gram38_run0 0 0 3 6 (80920835239338) false).map Grid.toRows)
private def box11133_15_gram38_left : Option (Grid 12) := box11133_15_gram38_leftRows.map Grid.ofRows
private theorem box11133_15_gram38_left_eq : splitChild? row11133Orientation.signs box11133_15_gram38_run0 0 0 3 6 (80920835239338) false = box11133_15_gram38_left := by decide +kernel

private def box11133_15_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_15_gram38_run0 0 0 3 6 (80920835239338) true).map Grid.toRows)
private def box11133_15_gram38_right : Option (Grid 12) := box11133_15_gram38_rightRows.map Grid.ofRows
private theorem box11133_15_gram38_right_eq : splitChild? row11133Orientation.signs box11133_15_gram38_run0 0 0 3 6 (80920835239338) true = box11133_15_gram38_right := by decide +kernel

private def box11133_15_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_15_gram38_left.bind (run row11133Orientation.signs 32 0xba64b6a3b4a3b683b483a6738463b643a643a3b2b342a342b3984398b2a58694b24384b0b940b398b9a7a2b5b243b0438043b742b0423240b398b9a7b2a58493a24390439062b74297649364746372634263))).map Grid.toRows)
private def box11133_15_gram39_run0 : Option (Grid 12) := box11133_15_gram39_run0Rows.map Grid.ofRows
private theorem box11133_15_gram39_run0_eq : (box11133_15_gram38_left.bind (run row11133Orientation.signs 32 0xba64b6a3b4a3b683b483a6738463b643a643a3b2b342a342b3984398b2a58694b24384b0b940b398b9a7a2b5b243b0438043b742b0423240b398b9a7b2a58493a24390439062b74297649364746372634263)) = box11133_15_gram39_run0 := by decide +kernel

private def box11133_15_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_15_gram39_run0.bind (run row11133Orientation.signs 9 0xba64b6a3b4a3b683b483a6738463b643a643))).map Grid.toRows)
private def box11133_15_gram39_run32 : Option (Grid 12) := box11133_15_gram39_run32Rows.map Grid.ofRows
private theorem box11133_15_gram39_run32_eq : (box11133_15_gram39_run0.bind (run row11133Orientation.signs 9 0xba64b6a3b4a3b683b483a6738463b643a643)) = box11133_15_gram39_run32 := by decide +kernel

private theorem box11133_15_gram39_run : box11133_15_gram38_left.bind (run row11133Orientation.signs 41 0xba64b6a3b4a3b683b483a6738463b643a643a3b2b342a342b3984398b2a58694b24384b0b940b398b9a7a2b5b243b0438043b742b0423240b398b9a7b2a58493a24390439062b74297649364746372634263) = box11133_15_gram39_run32 :=
  run_from_eq row11133Orientation.signs 32 9 0xba64b6a3b4a3b683b483a6738463b643a643a3b2b342a342b3984398b2a58694b24384b0b940b398b9a7a2b5b243b0438043b742b0423240b398b9a7b2a58493a24390439062b74297649364746372634263 box11133_15_gram39_run0_eq (box11133_15_gram39_run32_eq)

def box11133_15_gram39 : Tree 12 := .close 41 0xba64b6a3b4a3b683b483a6738463b643a643a3b2b342a342b3984398b2a58694b24384b0b940b398b9a7a2b5b243b0438043b742b0423240b398b9a7b2a58493a24390439062b74297649364746372634263
private theorem box11133_15_gram39_checked : box11133_15_gram39.checkToFrom row11133Orientation.signs (fun _ => false) box11133_15_gram38_left = true :=
  Tree.checkToFrom_close_eq box11133_15_gram39_run (by decide +kernel)

private def box11133_15_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_15_gram38_right.bind (run row11133Orientation.signs 26 0xa673a643a3b2b398b2a5b940a2b5b243b043b042b398b9a7b2a5a24390439062b742a34260319764926474637263426361436043))).map Grid.toRows)
private def box11133_15_gram40_run0 : Option (Grid 12) := box11133_15_gram40_run0Rows.map Grid.ofRows
private theorem box11133_15_gram40_run0_eq : (box11133_15_gram38_right.bind (run row11133Orientation.signs 26 0xa673a643a3b2b398b2a5b940a2b5b243b043b042b398b9a7b2a5a24390439062b742a34260319764926474637263426361436043)) = box11133_15_gram40_run0 := by decide +kernel

private theorem box11133_15_gram40_run : box11133_15_gram38_right.bind (run row11133Orientation.signs 26 0xa673a643a3b2b398b2a5b940a2b5b243b043b042b398b9a7b2a5a24390439062b742a34260319764926474637263426361436043) = box11133_15_gram40_run0 :=
  box11133_15_gram40_run0_eq

def box11133_15_gram40 : Tree 12 := .close 26 0xa673a643a3b2b398b2a5b940a2b5b243b043b042b398b9a7b2a5a24390439062b742a34260319764926474637263426361436043
private theorem box11133_15_gram40_checked : box11133_15_gram40.checkToFrom row11133Orientation.signs (fun _ => false) box11133_15_gram38_right = true :=
  Tree.checkToFrom_close_eq box11133_15_gram40_run (by decide +kernel)

def box11133_15_gram38 : Tree 12 := .split 14 0xb2a5a24392437432324072634263b043b3423240b2a59364a2434031 3 6 (80920835239338) box11133_15_gram39 box11133_15_gram40
private theorem box11133_15_gram38_checked : box11133_15_gram38.checkToFrom row11133Orientation.signs (fun _ => false) box11133_15_gram30_right = true :=
  Tree.checkToFrom_split_eq box11133_15_gram38_run box11133_15_gram38_left_eq box11133_15_gram38_right_eq box11133_15_gram39_checked box11133_15_gram40_checked

def box11133_15_gram30 : Tree 12 := .split 0 0x0 3 4 (48686886552288) box11133_15_gram31 box11133_15_gram38
private theorem box11133_15_gram30_checked : box11133_15_gram30.checkToFrom row11133Orientation.signs (fun _ => false) box11133_15_gram29_left = true :=
  Tree.checkToFrom_split_eq box11133_15_gram30_run box11133_15_gram30_left_eq box11133_15_gram30_right_eq box11133_15_gram31_checked box11133_15_gram38_checked

private theorem box11133_15_gram41_run : box11133_15_gram29_right.bind (run row11133Orientation.signs 0 0x0) = box11133_15_gram29_right :=
  run_from_zero row11133Orientation.signs 0 box11133_15_gram29_right

private def box11133_15_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_15_gram29_right 0 0 3 4 (48686886552288) false).map Grid.toRows)
private def box11133_15_gram41_left : Option (Grid 12) := box11133_15_gram41_leftRows.map Grid.ofRows
private theorem box11133_15_gram41_left_eq : splitChild? row11133Orientation.signs box11133_15_gram29_right 0 0 3 4 (48686886552288) false = box11133_15_gram41_left := by decide +kernel

private def box11133_15_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_15_gram29_right 0 0 3 4 (48686886552288) true).map Grid.toRows)
private def box11133_15_gram41_right : Option (Grid 12) := box11133_15_gram41_rightRows.map Grid.ofRows
private theorem box11133_15_gram41_right_eq : splitChild? row11133Orientation.signs box11133_15_gram29_right 0 0 3 4 (48686886552288) true = box11133_15_gram41_right := by decide +kernel

private def box11133_15_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_15_gram41_left.bind (run row11133Orientation.signs 3 0xa04290414031))).map Grid.toRows)
private def box11133_15_gram42_run0 : Option (Grid 12) := box11133_15_gram42_run0Rows.map Grid.ofRows
private theorem box11133_15_gram42_run0_eq : (box11133_15_gram41_left.bind (run row11133Orientation.signs 3 0xa04290414031)) = box11133_15_gram42_run0 := by decide +kernel

private theorem box11133_15_gram42_run : box11133_15_gram41_left.bind (run row11133Orientation.signs 3 0xa04290414031) = box11133_15_gram42_run0 :=
  box11133_15_gram42_run0_eq

private def box11133_15_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_15_gram42_run0 0 0 3 6 (101338620553632) false).map Grid.toRows)
private def box11133_15_gram42_left : Option (Grid 12) := box11133_15_gram42_leftRows.map Grid.ofRows
private theorem box11133_15_gram42_left_eq : splitChild? row11133Orientation.signs box11133_15_gram42_run0 0 0 3 6 (101338620553632) false = box11133_15_gram42_left := by decide +kernel

private def box11133_15_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_15_gram42_run0 0 0 3 6 (101338620553632) true).map Grid.toRows)
private def box11133_15_gram42_right : Option (Grid 12) := box11133_15_gram42_rightRows.map Grid.ofRows
private theorem box11133_15_gram42_right_eq : splitChild? row11133Orientation.signs box11133_15_gram42_run0 0 0 3 6 (101338620553632) true = box11133_15_gram42_right := by decide +kernel

private theorem box11133_15_gram43_run : box11133_15_gram42_left.bind (run row11133Orientation.signs 0 0x0) = box11133_15_gram42_left :=
  run_from_zero row11133Orientation.signs 0 box11133_15_gram42_left

private def box11133_15_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_15_gram42_left 0 0 3 4 (39281629252945) false).map Grid.toRows)
private def box11133_15_gram43_left : Option (Grid 12) := box11133_15_gram43_leftRows.map Grid.ofRows
private theorem box11133_15_gram43_left_eq : splitChild? row11133Orientation.signs box11133_15_gram42_left 0 0 3 4 (39281629252945) false = box11133_15_gram43_left := by decide +kernel

private def box11133_15_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_15_gram42_left 0 0 3 4 (39281629252945) true).map Grid.toRows)
private def box11133_15_gram43_right : Option (Grid 12) := box11133_15_gram43_rightRows.map Grid.ofRows
private theorem box11133_15_gram43_right_eq : splitChild? row11133Orientation.signs box11133_15_gram42_left 0 0 3 4 (39281629252945) true = box11133_15_gram43_right := by decide +kernel

private def box11133_15_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_15_gram43_left.bind (run row11133Orientation.signs 7 0x2140a376b2a5a6747463a2434031))).map Grid.toRows)
private def box11133_15_gram44_run0 : Option (Grid 12) := box11133_15_gram44_run0Rows.map Grid.ofRows
private theorem box11133_15_gram44_run0_eq : (box11133_15_gram43_left.bind (run row11133Orientation.signs 7 0x2140a376b2a5a6747463a2434031)) = box11133_15_gram44_run0 := by decide +kernel

private theorem box11133_15_gram44_run : box11133_15_gram43_left.bind (run row11133Orientation.signs 7 0x2140a376b2a5a6747463a2434031) = box11133_15_gram44_run0 :=
  box11133_15_gram44_run0_eq

private def box11133_15_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_15_gram44_run0 0 0 3 6 (96234174225058) false).map Grid.toRows)
private def box11133_15_gram44_left : Option (Grid 12) := box11133_15_gram44_leftRows.map Grid.ofRows
private theorem box11133_15_gram44_left_eq : splitChild? row11133Orientation.signs box11133_15_gram44_run0 0 0 3 6 (96234174225058) false = box11133_15_gram44_left := by decide +kernel

private def box11133_15_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_15_gram44_run0 0 0 3 6 (96234174225058) true).map Grid.toRows)
private def box11133_15_gram44_right : Option (Grid 12) := box11133_15_gram44_rightRows.map Grid.ofRows
private theorem box11133_15_gram44_right_eq : splitChild? row11133Orientation.signs box11133_15_gram44_run0 0 0 3 6 (96234174225058) true = box11133_15_gram44_right := by decide +kernel

private def box11133_15_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_15_gram44_left.bind (run row11133Orientation.signs 30 0x20b55063b243b043b34265326032326121305320321053baa397509732b4b384a96484939043217095a79576a6749764936474637263706360433210))).map Grid.toRows)
private def box11133_15_gram45_run0 : Option (Grid 12) := box11133_15_gram45_run0Rows.map Grid.ofRows
private theorem box11133_15_gram45_run0_eq : (box11133_15_gram44_left.bind (run row11133Orientation.signs 30 0x20b55063b243b043b34265326032326121305320321053baa397509732b4b384a96484939043217095a79576a6749764936474637263706360433210)) = box11133_15_gram45_run0 := by decide +kernel

private theorem box11133_15_gram45_run : box11133_15_gram44_left.bind (run row11133Orientation.signs 30 0x20b55063b243b043b34265326032326121305320321053baa397509732b4b384a96484939043217095a79576a6749764936474637263706360433210) = box11133_15_gram45_run0 :=
  box11133_15_gram45_run0_eq

def box11133_15_gram45 : Tree 12 := .close 30 0x20b55063b243b043b34265326032326121305320321053baa397509732b4b384a96484939043217095a79576a6749764936474637263706360433210
private theorem box11133_15_gram45_checked : box11133_15_gram45.checkToFrom row11133Orientation.signs (fun _ => false) box11133_15_gram44_left = true :=
  Tree.checkToFrom_close_eq box11133_15_gram45_run (by decide +kernel)

private def box11133_15_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_15_gram44_right.bind (run row11133Orientation.signs 32 0xb742726332102170b2a585ba8763a2637263a843864372613261a89087903210a397a0976194a9648493914390432170a6749764936474637263706360433210))).map Grid.toRows)
private def box11133_15_gram46_run0 : Option (Grid 12) := box11133_15_gram46_run0Rows.map Grid.ofRows
private theorem box11133_15_gram46_run0_eq : (box11133_15_gram44_right.bind (run row11133Orientation.signs 32 0xb742726332102170b2a585ba8763a2637263a843864372613261a89087903210a397a0976194a9648493914390432170a6749764936474637263706360433210)) = box11133_15_gram46_run0 := by decide +kernel

private theorem box11133_15_gram46_run : box11133_15_gram44_right.bind (run row11133Orientation.signs 32 0xb742726332102170b2a585ba8763a2637263a843864372613261a89087903210a397a0976194a9648493914390432170a6749764936474637263706360433210) = box11133_15_gram46_run0 :=
  box11133_15_gram46_run0_eq

private def box11133_15_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_15_gram46_run0 0 0 3 4 (34579000603273) false).map Grid.toRows)
private def box11133_15_gram46_left : Option (Grid 12) := box11133_15_gram46_leftRows.map Grid.ofRows
private theorem box11133_15_gram46_left_eq : splitChild? row11133Orientation.signs box11133_15_gram46_run0 0 0 3 4 (34579000603273) false = box11133_15_gram46_left := by decide +kernel

private def box11133_15_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_15_gram46_run0 0 0 3 4 (34579000603273) true).map Grid.toRows)
private def box11133_15_gram46_right : Option (Grid 12) := box11133_15_gram46_rightRows.map Grid.ofRows
private theorem box11133_15_gram46_right_eq : splitChild? row11133Orientation.signs box11133_15_gram46_run0 0 0 3 4 (34579000603273) true = box11133_15_gram46_right := by decide +kernel

private def box11133_15_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_15_gram46_left.bind (run row11133Orientation.signs 17 0xb253b243532053baa397508732b4b3849764936484937463706380436043b3424031))).map Grid.toRows)
private def box11133_15_gram47_run0 : Option (Grid 12) := box11133_15_gram47_run0Rows.map Grid.ofRows
private theorem box11133_15_gram47_run0_eq : (box11133_15_gram46_left.bind (run row11133Orientation.signs 17 0xb253b243532053baa397508732b4b3849764936484937463706380436043b3424031)) = box11133_15_gram47_run0 := by decide +kernel

private theorem box11133_15_gram47_run : box11133_15_gram46_left.bind (run row11133Orientation.signs 17 0xb253b243532053baa397508732b4b3849764936484937463706380436043b3424031) = box11133_15_gram47_run0 :=
  box11133_15_gram47_run0_eq

def box11133_15_gram47 : Tree 12 := .close 17 0xb253b243532053baa397508732b4b3849764936484937463706380436043b3424031
private theorem box11133_15_gram47_checked : box11133_15_gram47.checkToFrom row11133Orientation.signs (fun _ => false) box11133_15_gram46_left = true :=
  Tree.checkToFrom_close_eq box11133_15_gram47_run (by decide +kernel)

private def box11133_15_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_15_gram46_right.bind (run row11133Orientation.signs 32 0xb084b05454a38493b4835063b043804353625062b3426532543253603240652053bab398b9a7a3975087a96497649364876374637063a6438643604353624031))).map Grid.toRows)
private def box11133_15_gram48_run0 : Option (Grid 12) := box11133_15_gram48_run0Rows.map Grid.ofRows
private theorem box11133_15_gram48_run0_eq : (box11133_15_gram46_right.bind (run row11133Orientation.signs 32 0xb084b05454a38493b4835063b043804353625062b3426532543253603240652053bab398b9a7a3975087a96497649364876374637063a6438643604353624031)) = box11133_15_gram48_run0 := by decide +kernel

private theorem box11133_15_gram48_run : box11133_15_gram46_right.bind (run row11133Orientation.signs 32 0xb084b05454a38493b4835063b043804353625062b3426532543253603240652053bab398b9a7a3975087a96497649364876374637063a6438643604353624031) = box11133_15_gram48_run0 :=
  box11133_15_gram48_run0_eq

def box11133_15_gram48 : Tree 12 := .close 32 0xb084b05454a38493b4835063b043804353625062b3426532543253603240652053bab398b9a7a3975087a96497649364876374637063a6438643604353624031
private theorem box11133_15_gram48_checked : box11133_15_gram48.checkToFrom row11133Orientation.signs (fun _ => false) box11133_15_gram46_right = true :=
  Tree.checkToFrom_close_eq box11133_15_gram48_run (by decide +kernel)

def box11133_15_gram46 : Tree 12 := .split 32 0xb742726332102170b2a585ba8763a2637263a843864372613261a89087903210a397a0976194a9648493914390432170a6749764936474637263706360433210 3 4 (34579000603273) box11133_15_gram47 box11133_15_gram48
private theorem box11133_15_gram46_checked : box11133_15_gram46.checkToFrom row11133Orientation.signs (fun _ => false) box11133_15_gram44_right = true :=
  Tree.checkToFrom_split_eq box11133_15_gram46_run box11133_15_gram46_left_eq box11133_15_gram46_right_eq box11133_15_gram47_checked box11133_15_gram48_checked

def box11133_15_gram44 : Tree 12 := .split 7 0x2140a376b2a5a6747463a2434031 3 6 (96234174225058) box11133_15_gram45 box11133_15_gram46
private theorem box11133_15_gram44_checked : box11133_15_gram44.checkToFrom row11133Orientation.signs (fun _ => false) box11133_15_gram43_left = true :=
  Tree.checkToFrom_split_eq box11133_15_gram44_run box11133_15_gram44_left_eq box11133_15_gram44_right_eq box11133_15_gram45_checked box11133_15_gram46_checked

private def box11133_15_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_15_gram43_right.bind (run row11133Orientation.signs 32 0xb450542054ba50baa0b550b4b084b4835463b04380435362b342b04265328490b39853a7a397a097b2a5a9648493a2634263b9436543b043904353625062b3423240a397a376b2a5a6749764936474637063a6436543a243604353624031))).map Grid.toRows)
private def box11133_15_gram49_run0 : Option (Grid 12) := box11133_15_gram49_run0Rows.map Grid.ofRows
private theorem box11133_15_gram49_run0_eq : (box11133_15_gram43_right.bind (run row11133Orientation.signs 32 0xb450542054ba50baa0b550b4b084b4835463b04380435362b342b04265328490b39853a7a397a097b2a5a9648493a2634263b9436543b043904353625062b3423240a397a376b2a5a6749764936474637063a6436543a243604353624031)) = box11133_15_gram49_run0 := by decide +kernel

private def box11133_15_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_15_gram49_run0.bind (run row11133Orientation.signs 15 0xb450542054ba50baa0b550b4b084b4835463b04380435362b342b0426532))).map Grid.toRows)
private def box11133_15_gram49_run32 : Option (Grid 12) := box11133_15_gram49_run32Rows.map Grid.ofRows
private theorem box11133_15_gram49_run32_eq : (box11133_15_gram49_run0.bind (run row11133Orientation.signs 15 0xb450542054ba50baa0b550b4b084b4835463b04380435362b342b0426532)) = box11133_15_gram49_run32 := by decide +kernel

private theorem box11133_15_gram49_run : box11133_15_gram43_right.bind (run row11133Orientation.signs 47 0xb450542054ba50baa0b550b4b084b4835463b04380435362b342b04265328490b39853a7a397a097b2a5a9648493a2634263b9436543b043904353625062b3423240a397a376b2a5a6749764936474637063a6436543a243604353624031) = box11133_15_gram49_run32 :=
  run_from_eq row11133Orientation.signs 32 15 0xb450542054ba50baa0b550b4b084b4835463b04380435362b342b04265328490b39853a7a397a097b2a5a9648493a2634263b9436543b043904353625062b3423240a397a376b2a5a6749764936474637063a6436543a243604353624031 box11133_15_gram49_run0_eq (box11133_15_gram49_run32_eq)

def box11133_15_gram49 : Tree 12 := .close 47 0xb450542054ba50baa0b550b4b084b4835463b04380435362b342b04265328490b39853a7a397a097b2a5a9648493a2634263b9436543b043904353625062b3423240a397a376b2a5a6749764936474637063a6436543a243604353624031
private theorem box11133_15_gram49_checked : box11133_15_gram49.checkToFrom row11133Orientation.signs (fun _ => false) box11133_15_gram43_right = true :=
  Tree.checkToFrom_close_eq box11133_15_gram49_run (by decide +kernel)

def box11133_15_gram43 : Tree 12 := .split 0 0x0 3 4 (39281629252945) box11133_15_gram44 box11133_15_gram49
private theorem box11133_15_gram43_checked : box11133_15_gram43.checkToFrom row11133Orientation.signs (fun _ => false) box11133_15_gram42_left = true :=
  Tree.checkToFrom_split_eq box11133_15_gram43_run box11133_15_gram43_left_eq box11133_15_gram43_right_eq box11133_15_gram44_checked box11133_15_gram49_checked

private theorem box11133_15_gram50_run : box11133_15_gram42_right.bind (run row11133Orientation.signs 0 0x0) = box11133_15_gram42_right :=
  run_from_zero row11133Orientation.signs 0 box11133_15_gram42_right

private def box11133_15_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_15_gram42_right 0 0 3 4 (39281629252945) false).map Grid.toRows)
private def box11133_15_gram50_left : Option (Grid 12) := box11133_15_gram50_leftRows.map Grid.ofRows
private theorem box11133_15_gram50_left_eq : splitChild? row11133Orientation.signs box11133_15_gram42_right 0 0 3 4 (39281629252945) false = box11133_15_gram50_left := by decide +kernel

private def box11133_15_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_15_gram42_right 0 0 3 4 (39281629252945) true).map Grid.toRows)
private def box11133_15_gram50_right : Option (Grid 12) := box11133_15_gram50_rightRows.map Grid.ofRows
private theorem box11133_15_gram50_right_eq : splitChild? row11133Orientation.signs box11133_15_gram42_right 0 0 3 4 (39281629252945) true = box11133_15_gram50_right := by decide +kernel

private def box11133_15_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_15_gram50_left.bind (run row11133Orientation.signs 20 0x21707263321021707263726132613210619491432140a397a376a674976493647463706360434031))).map Grid.toRows)
private def box11133_15_gram51_run0 : Option (Grid 12) := box11133_15_gram51_run0Rows.map Grid.ofRows
private theorem box11133_15_gram51_run0_eq : (box11133_15_gram50_left.bind (run row11133Orientation.signs 20 0x21707263321021707263726132613210619491432140a397a376a674976493647463706360434031)) = box11133_15_gram51_run0 := by decide +kernel

private theorem box11133_15_gram51_run : box11133_15_gram50_left.bind (run row11133Orientation.signs 20 0x21707263321021707263726132613210619491432140a397a376a674976493647463706360434031) = box11133_15_gram51_run0 :=
  box11133_15_gram51_run0_eq

private def box11133_15_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_15_gram51_run0 0 0 3 6 (106443066882206) false).map Grid.toRows)
private def box11133_15_gram51_left : Option (Grid 12) := box11133_15_gram51_leftRows.map Grid.ofRows
private theorem box11133_15_gram51_left_eq : splitChild? row11133Orientation.signs box11133_15_gram51_run0 0 0 3 6 (106443066882206) false = box11133_15_gram51_left := by decide +kernel

private def box11133_15_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_15_gram51_run0 0 0 3 6 (106443066882206) true).map Grid.toRows)
private def box11133_15_gram51_right : Option (Grid 12) := box11133_15_gram51_rightRows.map Grid.ofRows
private theorem box11133_15_gram51_right_eq : splitChild? row11133Orientation.signs box11133_15_gram51_run0 0 0 3 6 (106443066882206) true = box11133_15_gram51_right := by decide +kernel

private def box11133_15_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_15_gram51_left.bind (run row11133Orientation.signs 32 0xb043b4a2b052b4323210b398a2b5b2a55063a253b943b243b34221305320321053ba32b4b3842170b398b9a7a3975097a964849390439562b742b34295a7b2a5a674976493647463a26372637063a6436043))).map Grid.toRows)
private def box11133_15_gram52_run0 : Option (Grid 12) := box11133_15_gram52_run0Rows.map Grid.ofRows
private theorem box11133_15_gram52_run0_eq : (box11133_15_gram51_left.bind (run row11133Orientation.signs 32 0xb043b4a2b052b4323210b398a2b5b2a55063a253b943b243b34221305320321053ba32b4b3842170b398b9a7a3975097a964849390439562b742b34295a7b2a5a674976493647463a26372637063a6436043)) = box11133_15_gram52_run0 := by decide +kernel

private def box11133_15_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_15_gram52_run0.bind (run row11133Orientation.signs 9 0xb043b4a2b052b4323210b398a2b5b2a55063))).map Grid.toRows)
private def box11133_15_gram52_run32 : Option (Grid 12) := box11133_15_gram52_run32Rows.map Grid.ofRows
private theorem box11133_15_gram52_run32_eq : (box11133_15_gram52_run0.bind (run row11133Orientation.signs 9 0xb043b4a2b052b4323210b398a2b5b2a55063)) = box11133_15_gram52_run32 := by decide +kernel

private theorem box11133_15_gram52_run : box11133_15_gram51_left.bind (run row11133Orientation.signs 41 0xb043b4a2b052b4323210b398a2b5b2a55063a253b943b243b34221305320321053ba32b4b3842170b398b9a7a3975097a964849390439562b742b34295a7b2a5a674976493647463a26372637063a6436043) = box11133_15_gram52_run32 :=
  run_from_eq row11133Orientation.signs 32 9 0xb043b4a2b052b4323210b398a2b5b2a55063a253b943b243b34221305320321053ba32b4b3842170b398b9a7a3975097a964849390439562b742b34295a7b2a5a674976493647463a26372637063a6436043 box11133_15_gram52_run0_eq (box11133_15_gram52_run32_eq)

def box11133_15_gram52 : Tree 12 := .close 41 0xb043b4a2b052b4323210b398a2b5b2a55063a253b943b243b34221305320321053ba32b4b3842170b398b9a7a3975097a964849390439562b742b34295a7b2a5a674976493647463a26372637063a6436043
private theorem box11133_15_gram52_checked : box11133_15_gram52.checkToFrom row11133Orientation.signs (fun _ => false) box11133_15_gram51_left = true :=
  Tree.checkToFrom_close_eq box11133_15_gram52_run (by decide +kernel)

private def box11133_15_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_15_gram51_right.bind (run row11133Orientation.signs 32 0xb653b643b3a2a342b63265325320321053ba32bab398a2b5b2a5b943b643b243504354a2b342217053baa2b5b2a5b384a26372634263b2433210b398b9a7a397a96484935362b7422170b2a5a6749764936484637463a26372637063a643604332613210))).map Grid.toRows)
private def box11133_15_gram53_run0 : Option (Grid 12) := box11133_15_gram53_run0Rows.map Grid.ofRows
private theorem box11133_15_gram53_run0_eq : (box11133_15_gram51_right.bind (run row11133Orientation.signs 32 0xb653b643b3a2a342b63265325320321053ba32bab398a2b5b2a5b943b643b243504354a2b342217053baa2b5b2a5b384a26372634263b2433210b398b9a7a397a96484935362b7422170b2a5a6749764936484637463a26372637063a643604332613210)) = box11133_15_gram53_run0 := by decide +kernel

private def box11133_15_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_15_gram53_run0.bind (run row11133Orientation.signs 18 0xb653b643b3a2a342b63265325320321053ba32bab398a2b5b2a5b943b643b243504354a2))).map Grid.toRows)
private def box11133_15_gram53_run32 : Option (Grid 12) := box11133_15_gram53_run32Rows.map Grid.ofRows
private theorem box11133_15_gram53_run32_eq : (box11133_15_gram53_run0.bind (run row11133Orientation.signs 18 0xb653b643b3a2a342b63265325320321053ba32bab398a2b5b2a5b943b643b243504354a2)) = box11133_15_gram53_run32 := by decide +kernel

private theorem box11133_15_gram53_run : box11133_15_gram51_right.bind (run row11133Orientation.signs 50 0xb653b643b3a2a342b63265325320321053ba32bab398a2b5b2a5b943b643b243504354a2b342217053baa2b5b2a5b384a26372634263b2433210b398b9a7a397a96484935362b7422170b2a5a6749764936484637463a26372637063a643604332613210) = box11133_15_gram53_run32 :=
  run_from_eq row11133Orientation.signs 32 18 0xb653b643b3a2a342b63265325320321053ba32bab398a2b5b2a5b943b643b243504354a2b342217053baa2b5b2a5b384a26372634263b2433210b398b9a7a397a96484935362b7422170b2a5a6749764936484637463a26372637063a643604332613210 box11133_15_gram53_run0_eq (box11133_15_gram53_run32_eq)

def box11133_15_gram53 : Tree 12 := .close 50 0xb653b643b3a2a342b63265325320321053ba32bab398a2b5b2a5b943b643b243504354a2b342217053baa2b5b2a5b384a26372634263b2433210b398b9a7a397a96484935362b7422170b2a5a6749764936484637463a26372637063a643604332613210
private theorem box11133_15_gram53_checked : box11133_15_gram53.checkToFrom row11133Orientation.signs (fun _ => false) box11133_15_gram51_right = true :=
  Tree.checkToFrom_close_eq box11133_15_gram53_run (by decide +kernel)

def box11133_15_gram51 : Tree 12 := .split 20 0x21707263321021707263726132613210619491432140a397a376a674976493647463706360434031 3 6 (106443066882206) box11133_15_gram52 box11133_15_gram53
private theorem box11133_15_gram51_checked : box11133_15_gram51.checkToFrom row11133Orientation.signs (fun _ => false) box11133_15_gram50_left = true :=
  Tree.checkToFrom_split_eq box11133_15_gram51_run box11133_15_gram51_left_eq box11133_15_gram51_right_eq box11133_15_gram52_checked box11133_15_gram53_checked

private def box11133_15_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_15_gram50_right.bind (run row11133Orientation.signs 32 0x32b5b2a553b454b354a3b483a253b2435362b3426532543253bab398b9a7b2a55362b7426532a2b5b2a5a9648493a26372634263b2433240532065a753a7a397a376a6749764936432647463a64350424031))).map Grid.toRows)
private def box11133_15_gram54_run0 : Option (Grid 12) := box11133_15_gram54_run0Rows.map Grid.ofRows
private theorem box11133_15_gram54_run0_eq : (box11133_15_gram50_right.bind (run row11133Orientation.signs 32 0x32b5b2a553b454b354a3b483a253b2435362b3426532543253bab398b9a7b2a55362b7426532a2b5b2a5a9648493a26372634263b2433240532065a753a7a397a376a6749764936432647463a64350424031)) = box11133_15_gram54_run0 := by decide +kernel

private def box11133_15_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_15_gram54_run0.bind (run row11133Orientation.signs 9 0x32b5b2a553b454b354a3b483a253b2435362))).map Grid.toRows)
private def box11133_15_gram54_run32 : Option (Grid 12) := box11133_15_gram54_run32Rows.map Grid.ofRows
private theorem box11133_15_gram54_run32_eq : (box11133_15_gram54_run0.bind (run row11133Orientation.signs 9 0x32b5b2a553b454b354a3b483a253b2435362)) = box11133_15_gram54_run32 := by decide +kernel

private theorem box11133_15_gram54_run : box11133_15_gram50_right.bind (run row11133Orientation.signs 41 0x32b5b2a553b454b354a3b483a253b2435362b3426532543253bab398b9a7b2a55362b7426532a2b5b2a5a9648493a26372634263b2433240532065a753a7a397a376a6749764936432647463a64350424031) = box11133_15_gram54_run32 :=
  run_from_eq row11133Orientation.signs 32 9 0x32b5b2a553b454b354a3b483a253b2435362b3426532543253bab398b9a7b2a55362b7426532a2b5b2a5a9648493a26372634263b2433240532065a753a7a397a376a6749764936432647463a64350424031 box11133_15_gram54_run0_eq (box11133_15_gram54_run32_eq)

def box11133_15_gram54 : Tree 12 := .close 41 0x32b5b2a553b454b354a3b483a253b2435362b3426532543253bab398b9a7b2a55362b7426532a2b5b2a5a9648493a26372634263b2433240532065a753a7a397a376a6749764936432647463a64350424031
private theorem box11133_15_gram54_checked : box11133_15_gram54.checkToFrom row11133Orientation.signs (fun _ => false) box11133_15_gram50_right = true :=
  Tree.checkToFrom_close_eq box11133_15_gram54_run (by decide +kernel)

def box11133_15_gram50 : Tree 12 := .split 0 0x0 3 4 (39281629252945) box11133_15_gram51 box11133_15_gram54
private theorem box11133_15_gram50_checked : box11133_15_gram50.checkToFrom row11133Orientation.signs (fun _ => false) box11133_15_gram42_right = true :=
  Tree.checkToFrom_split_eq box11133_15_gram50_run box11133_15_gram50_left_eq box11133_15_gram50_right_eq box11133_15_gram51_checked box11133_15_gram54_checked

def box11133_15_gram42 : Tree 12 := .split 3 0xa04290414031 3 6 (101338620553632) box11133_15_gram43 box11133_15_gram50
private theorem box11133_15_gram42_checked : box11133_15_gram42.checkToFrom row11133Orientation.signs (fun _ => false) box11133_15_gram41_left = true :=
  Tree.checkToFrom_split_eq box11133_15_gram42_run box11133_15_gram42_left_eq box11133_15_gram42_right_eq box11133_15_gram43_checked box11133_15_gram50_checked

private def box11133_15_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_15_gram41_right.bind (run row11133Orientation.signs 19 0xb2a56543a24353629062604274326032926472634263924390439041324093643264a6434031))).map Grid.toRows)
private def box11133_15_gram55_run0 : Option (Grid 12) := box11133_15_gram55_run0Rows.map Grid.ofRows
private theorem box11133_15_gram55_run0_eq : (box11133_15_gram41_right.bind (run row11133Orientation.signs 19 0xb2a56543a24353629062604274326032926472634263924390439041324093643264a6434031)) = box11133_15_gram55_run0 := by decide +kernel

private theorem box11133_15_gram55_run : box11133_15_gram41_right.bind (run row11133Orientation.signs 19 0xb2a56543a24353629062604274326032926472634263924390439041324093643264a6434031) = box11133_15_gram55_run0 :=
  box11133_15_gram55_run0_eq

private def box11133_15_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_15_gram55_run0 0 0 3 6 (101338620553632) false).map Grid.toRows)
private def box11133_15_gram55_left : Option (Grid 12) := box11133_15_gram55_leftRows.map Grid.ofRows
private theorem box11133_15_gram55_left_eq : splitChild? row11133Orientation.signs box11133_15_gram55_run0 0 0 3 6 (101338620553632) false = box11133_15_gram55_left := by decide +kernel

private def box11133_15_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_15_gram55_run0 0 0 3 6 (101338620553632) true).map Grid.toRows)
private def box11133_15_gram55_right : Option (Grid 12) := box11133_15_gram55_rightRows.map Grid.ofRows
private theorem box11133_15_gram55_right_eq : splitChild? row11133Orientation.signs box11133_15_gram55_run0 0 0 3 6 (101338620553632) true = box11133_15_gram55_right := by decide +kernel

private def box11133_15_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_15_gram55_left.bind (run row11133Orientation.signs 32 0x74527542543254ba5376b483b34265328490b398b9a75376b2a5a964804353629062b742a642653260318490a2b5b2a553b454637263b243a2436143804354725362906265326031849053bab398b9a76194926442639143804353629062b742b342a3428490324097649364926474637263426380436043906260318490))).map Grid.toRows)
private def box11133_15_gram56_run0 : Option (Grid 12) := box11133_15_gram56_run0Rows.map Grid.ofRows
private theorem box11133_15_gram56_run0_eq : (box11133_15_gram55_left.bind (run row11133Orientation.signs 32 0x74527542543254ba5376b483b34265328490b398b9a75376b2a5a964804353629062b742a642653260318490a2b5b2a553b454637263b243a2436143804354725362906265326031849053bab398b9a76194926442639143804353629062b742b342a3428490324097649364926474637263426380436043906260318490)) = box11133_15_gram56_run0 := by decide +kernel

private def box11133_15_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_15_gram56_run0.bind (run row11133Orientation.signs 31 0x74527542543254ba5376b483b34265328490b398b9a75376b2a5a964804353629062b742a642653260318490a2b5b2a553b454637263b243a24361438043))).map Grid.toRows)
private def box11133_15_gram56_run32 : Option (Grid 12) := box11133_15_gram56_run32Rows.map Grid.ofRows
private theorem box11133_15_gram56_run32_eq : (box11133_15_gram56_run0.bind (run row11133Orientation.signs 31 0x74527542543254ba5376b483b34265328490b398b9a75376b2a5a964804353629062b742a642653260318490a2b5b2a553b454637263b243a24361438043)) = box11133_15_gram56_run32 := by decide +kernel

private theorem box11133_15_gram56_run : box11133_15_gram55_left.bind (run row11133Orientation.signs 63 0x74527542543254ba5376b483b34265328490b398b9a75376b2a5a964804353629062b742a642653260318490a2b5b2a553b454637263b243a2436143804354725362906265326031849053bab398b9a76194926442639143804353629062b742b342a3428490324097649364926474637263426380436043906260318490) = box11133_15_gram56_run32 :=
  run_from_eq row11133Orientation.signs 32 31 0x74527542543254ba5376b483b34265328490b398b9a75376b2a5a964804353629062b742a642653260318490a2b5b2a553b454637263b243a2436143804354725362906265326031849053bab398b9a76194926442639143804353629062b742b342a3428490324097649364926474637263426380436043906260318490 box11133_15_gram56_run0_eq (box11133_15_gram56_run32_eq)

def box11133_15_gram56 : Tree 12 := .close 63 0x74527542543254ba5376b483b34265328490b398b9a75376b2a5a964804353629062b742a642653260318490a2b5b2a553b454637263b243a2436143804354725362906265326031849053bab398b9a76194926442639143804353629062b742b342a3428490324097649364926474637263426380436043906260318490
private theorem box11133_15_gram56_checked : box11133_15_gram56.checkToFrom row11133Orientation.signs (fun _ => false) box11133_15_gram55_left = true :=
  Tree.checkToFrom_close_eq box11133_15_gram56_run (by decide +kernel)

private def box11133_15_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_15_gram55_right.bind (run row11133Orientation.signs 26 0x5372536265323240532050975376326472636592957295624362506260324032324095a797645364926432647463726342637063))).map Grid.toRows)
private def box11133_15_gram57_run0 : Option (Grid 12) := box11133_15_gram57_run0Rows.map Grid.ofRows
private theorem box11133_15_gram57_run0_eq : (box11133_15_gram55_right.bind (run row11133Orientation.signs 26 0x5372536265323240532050975376326472636592957295624362506260324032324095a797645364926432647463726342637063)) = box11133_15_gram57_run0 := by decide +kernel

private theorem box11133_15_gram57_run : box11133_15_gram55_right.bind (run row11133Orientation.signs 26 0x5372536265323240532050975376326472636592957295624362506260324032324095a797645364926432647463726342637063) = box11133_15_gram57_run0 :=
  box11133_15_gram57_run0_eq

def box11133_15_gram57 : Tree 12 := .close 26 0x5372536265323240532050975376326472636592957295624362506260324032324095a797645364926432647463726342637063
private theorem box11133_15_gram57_checked : box11133_15_gram57.checkToFrom row11133Orientation.signs (fun _ => false) box11133_15_gram55_right = true :=
  Tree.checkToFrom_close_eq box11133_15_gram57_run (by decide +kernel)

def box11133_15_gram55 : Tree 12 := .split 19 0xb2a56543a24353629062604274326032926472634263924390439041324093643264a6434031 3 6 (101338620553632) box11133_15_gram56 box11133_15_gram57
private theorem box11133_15_gram55_checked : box11133_15_gram55.checkToFrom row11133Orientation.signs (fun _ => false) box11133_15_gram41_right = true :=
  Tree.checkToFrom_split_eq box11133_15_gram55_run box11133_15_gram55_left_eq box11133_15_gram55_right_eq box11133_15_gram56_checked box11133_15_gram57_checked

def box11133_15_gram41 : Tree 12 := .split 0 0x0 3 4 (48686886552288) box11133_15_gram42 box11133_15_gram55
private theorem box11133_15_gram41_checked : box11133_15_gram41.checkToFrom row11133Orientation.signs (fun _ => false) box11133_15_gram29_right = true :=
  Tree.checkToFrom_split_eq box11133_15_gram41_run box11133_15_gram41_left_eq box11133_15_gram41_right_eq box11133_15_gram42_checked box11133_15_gram55_checked

def box11133_15_gram29 : Tree 12 := .split 0 0x0 3 6 (91129727896485) box11133_15_gram30 box11133_15_gram41
private theorem box11133_15_gram29_checked : box11133_15_gram29.checkToFrom row11133Orientation.signs (fun _ => false) box11133_15_gram28_left = true :=
  Tree.checkToFrom_split_eq box11133_15_gram29_run box11133_15_gram29_left_eq box11133_15_gram29_right_eq box11133_15_gram30_checked box11133_15_gram41_checked

private def box11133_15_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_15_gram28_right.bind (run row11133Orientation.signs 5 0x924332409364a6434031))).map Grid.toRows)
private def box11133_15_gram58_run0 : Option (Grid 12) := box11133_15_gram58_run0Rows.map Grid.ofRows
private theorem box11133_15_gram58_run0_eq : (box11133_15_gram28_right.bind (run row11133Orientation.signs 5 0x924332409364a6434031)) = box11133_15_gram58_run0 := by decide +kernel

private theorem box11133_15_gram58_run : box11133_15_gram28_right.bind (run row11133Orientation.signs 5 0x924332409364a6434031) = box11133_15_gram58_run0 :=
  box11133_15_gram58_run0_eq

private def box11133_15_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_15_gram58_run0 0 0 3 6 (91129727896485) false).map Grid.toRows)
private def box11133_15_gram58_left : Option (Grid 12) := box11133_15_gram58_leftRows.map Grid.ofRows
private theorem box11133_15_gram58_left_eq : splitChild? row11133Orientation.signs box11133_15_gram58_run0 0 0 3 6 (91129727896485) false = box11133_15_gram58_left := by decide +kernel

private def box11133_15_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_15_gram58_run0 0 0 3 6 (91129727896485) true).map Grid.toRows)
private def box11133_15_gram58_right : Option (Grid 12) := box11133_15_gram58_rightRows.map Grid.ofRows
private theorem box11133_15_gram58_right_eq : splitChild? row11133Orientation.signs box11133_15_gram58_run0 0 0 3 6 (91129727896485) true = box11133_15_gram58_right := by decide +kernel

private def box11133_15_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_15_gram58_left.bind (run row11133Orientation.signs 8 0xb043b342b2a59264a2634263a3426031))).map Grid.toRows)
private def box11133_15_gram59_run0 : Option (Grid 12) := box11133_15_gram59_run0Rows.map Grid.ofRows
private theorem box11133_15_gram59_run0_eq : (box11133_15_gram58_left.bind (run row11133Orientation.signs 8 0xb043b342b2a59264a2634263a3426031)) = box11133_15_gram59_run0 := by decide +kernel

private theorem box11133_15_gram59_run : box11133_15_gram58_left.bind (run row11133Orientation.signs 8 0xb043b342b2a59264a2634263a3426031) = box11133_15_gram59_run0 :=
  box11133_15_gram59_run0_eq

private def box11133_15_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_15_gram59_run0 0 0 3 4 (86307915749661) false).map Grid.toRows)
private def box11133_15_gram59_left : Option (Grid 12) := box11133_15_gram59_leftRows.map Grid.ofRows
private theorem box11133_15_gram59_left_eq : splitChild? row11133Orientation.signs box11133_15_gram59_run0 0 0 3 4 (86307915749661) false = box11133_15_gram59_left := by decide +kernel

private def box11133_15_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_15_gram59_run0 0 0 3 4 (86307915749661) true).map Grid.toRows)
private def box11133_15_gram59_right : Option (Grid 12) := box11133_15_gram59_rightRows.map Grid.ofRows
private theorem box11133_15_gram59_right_eq : splitChild? row11133Orientation.signs box11133_15_gram59_run0 0 0 3 4 (86307915749661) true = box11133_15_gram59_right := by decide +kernel

private def box11133_15_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_15_gram59_left.bind (run row11133Orientation.signs 32 0xb08484b08490b098b9a7a96480439062b742b0426042a63284b08490b980b94032407430b2a592647463726342637063a243b043904380439062b342a342b042743260326031849032409364926472634263614390439062603240313240))).map Grid.toRows)
private def box11133_15_gram60_run0 : Option (Grid 12) := box11133_15_gram60_run0Rows.map Grid.ofRows
private theorem box11133_15_gram60_run0_eq : (box11133_15_gram59_left.bind (run row11133Orientation.signs 32 0xb08484b08490b098b9a7a96480439062b742b0426042a63284b08490b980b94032407430b2a592647463726342637063a243b043904380439062b342a342b042743260326031849032409364926472634263614390439062603240313240)) = box11133_15_gram60_run0 := by decide +kernel

private def box11133_15_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_15_gram60_run0.bind (run row11133Orientation.signs 15 0xb08484b08490b098b9a7a96480439062b742b0426042a63284b08490b980))).map Grid.toRows)
private def box11133_15_gram60_run32 : Option (Grid 12) := box11133_15_gram60_run32Rows.map Grid.ofRows
private theorem box11133_15_gram60_run32_eq : (box11133_15_gram60_run0.bind (run row11133Orientation.signs 15 0xb08484b08490b098b9a7a96480439062b742b0426042a63284b08490b980)) = box11133_15_gram60_run32 := by decide +kernel

private theorem box11133_15_gram60_run : box11133_15_gram59_left.bind (run row11133Orientation.signs 47 0xb08484b08490b098b9a7a96480439062b742b0426042a63284b08490b980b94032407430b2a592647463726342637063a243b043904380439062b342a342b042743260326031849032409364926472634263614390439062603240313240) = box11133_15_gram60_run32 :=
  run_from_eq row11133Orientation.signs 32 15 0xb08484b08490b098b9a7a96480439062b742b0426042a63284b08490b980b94032407430b2a592647463726342637063a243b043904380439062b342a342b042743260326031849032409364926472634263614390439062603240313240 box11133_15_gram60_run0_eq (box11133_15_gram60_run32_eq)

def box11133_15_gram60 : Tree 12 := .close 47 0xb08484b08490b098b9a7a96480439062b742b0426042a63284b08490b980b94032407430b2a592647463726342637063a243b043904380439062b342a342b042743260326031849032409364926472634263614390439062603240313240
private theorem box11133_15_gram60_checked : box11133_15_gram60.checkToFrom row11133Orientation.signs (fun _ => false) box11133_15_gram59_left = true :=
  Tree.checkToFrom_close_eq box11133_15_gram60_run (by decide +kernel)

private def box11133_15_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_15_gram59_right.bind (run row11133Orientation.signs 3 0x432032644031))).map Grid.toRows)
private def box11133_15_gram61_run0 : Option (Grid 12) := box11133_15_gram61_run0Rows.map Grid.ofRows
private theorem box11133_15_gram61_run0_eq : (box11133_15_gram59_right.bind (run row11133Orientation.signs 3 0x432032644031)) = box11133_15_gram61_run0 := by decide +kernel

private theorem box11133_15_gram61_run : box11133_15_gram59_right.bind (run row11133Orientation.signs 3 0x432032644031) = box11133_15_gram61_run0 :=
  box11133_15_gram61_run0_eq

def box11133_15_gram61 : Tree 12 := .close 3 0x432032644031
private theorem box11133_15_gram61_checked : box11133_15_gram61.checkToFrom row11133Orientation.signs (fun _ => false) box11133_15_gram59_right = true :=
  Tree.checkToFrom_close_eq box11133_15_gram61_run (by decide +kernel)

def box11133_15_gram59 : Tree 12 := .split 8 0xb043b342b2a59264a2634263a3426031 3 4 (86307915749661) box11133_15_gram60 box11133_15_gram61
private theorem box11133_15_gram59_checked : box11133_15_gram59.checkToFrom row11133Orientation.signs (fun _ => false) box11133_15_gram58_left = true :=
  Tree.checkToFrom_split_eq box11133_15_gram59_run box11133_15_gram59_left_eq box11133_15_gram59_right_eq box11133_15_gram60_checked box11133_15_gram61_checked

private def box11133_15_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_15_gram58_right.bind (run row11133Orientation.signs 2 0x43203264))).map Grid.toRows)
private def box11133_15_gram62_run0 : Option (Grid 12) := box11133_15_gram62_run0Rows.map Grid.ofRows
private theorem box11133_15_gram62_run0_eq : (box11133_15_gram58_right.bind (run row11133Orientation.signs 2 0x43203264)) = box11133_15_gram62_run0 := by decide +kernel

private theorem box11133_15_gram62_run : box11133_15_gram58_right.bind (run row11133Orientation.signs 2 0x43203264) = box11133_15_gram62_run0 :=
  box11133_15_gram62_run0_eq

def box11133_15_gram62 : Tree 12 := .close 2 0x43203264
private theorem box11133_15_gram62_checked : box11133_15_gram62.checkToFrom row11133Orientation.signs (fun _ => false) box11133_15_gram58_right = true :=
  Tree.checkToFrom_close_eq box11133_15_gram62_run (by decide +kernel)

def box11133_15_gram58 : Tree 12 := .split 5 0x924332409364a6434031 3 6 (91129727896485) box11133_15_gram59 box11133_15_gram62
private theorem box11133_15_gram58_checked : box11133_15_gram58.checkToFrom row11133Orientation.signs (fun _ => false) box11133_15_gram28_right = true :=
  Tree.checkToFrom_split_eq box11133_15_gram58_run box11133_15_gram58_left_eq box11133_15_gram58_right_eq box11133_15_gram59_checked box11133_15_gram62_checked

def box11133_15_gram28 : Tree 12 := .split 0 0x0 3 4 (67497401150975) box11133_15_gram29 box11133_15_gram58
theorem box11133_15_gram28_checked : box11133_15_gram28.checkToFrom row11133Orientation.signs (fun _ => false) box11133_15_gram2_right = true :=
  Tree.checkToFrom_split_eq box11133_15_gram28_run box11133_15_gram28_left_eq box11133_15_gram28_right_eq box11133_15_gram29_checked box11133_15_gram58_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
