module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box26.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box26.Bounds

/-! # Gram checks for row 12112 on coherence interval 26

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12112_26_gram1100_run : box12112_26_gram628_right.bind (run row12112Orientation.signs 0 0x0) = box12112_26_gram628_right :=
  run_from_zero row12112Orientation.signs 0 box12112_26_gram628_right

private def box12112_26_gram1100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram628_right 0 0 2 8 (-118228779992217) false).map Grid.toRows)
private def box12112_26_gram1100_left : Option (Grid 12) := box12112_26_gram1100_leftRows.map Grid.ofRows
private theorem box12112_26_gram1100_left_eq : splitChild? row12112Orientation.signs box12112_26_gram628_right 0 0 2 8 (-118228779992217) false = box12112_26_gram1100_left := by decide +kernel

private def box12112_26_gram1100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram628_right 0 0 2 8 (-118228779992217) true).map Grid.toRows)
private def box12112_26_gram1100_right : Option (Grid 12) := box12112_26_gram1100_rightRows.map Grid.ofRows
private theorem box12112_26_gram1100_right_eq : splitChild? row12112Orientation.signs box12112_26_gram628_right 0 0 2 8 (-118228779992217) true = box12112_26_gram1100_right := by decide +kernel

private theorem box12112_26_gram1101_run : box12112_26_gram1100_left.bind (run row12112Orientation.signs 0 0x0) = box12112_26_gram1100_left :=
  run_from_zero row12112Orientation.signs 0 box12112_26_gram1100_left

private def box12112_26_gram1101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram1100_left 0 0 2 3 (77768771277367) false).map Grid.toRows)
private def box12112_26_gram1101_left : Option (Grid 12) := box12112_26_gram1101_leftRows.map Grid.ofRows
private theorem box12112_26_gram1101_left_eq : splitChild? row12112Orientation.signs box12112_26_gram1100_left 0 0 2 3 (77768771277367) false = box12112_26_gram1101_left := by decide +kernel

private def box12112_26_gram1101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram1100_left 0 0 2 3 (77768771277367) true).map Grid.toRows)
private def box12112_26_gram1101_right : Option (Grid 12) := box12112_26_gram1101_rightRows.map Grid.ofRows
private theorem box12112_26_gram1101_right_eq : splitChild? row12112Orientation.signs box12112_26_gram1100_left 0 0 2 3 (77768771277367) true = box12112_26_gram1101_right := by decide +kernel

private theorem box12112_26_gram1102_run : box12112_26_gram1101_left.bind (run row12112Orientation.signs 0 0x0) = box12112_26_gram1101_left :=
  run_from_zero row12112Orientation.signs 0 box12112_26_gram1101_left

private def box12112_26_gram1102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram1101_left 0 0 3 6 (161608221497408) false).map Grid.toRows)
private def box12112_26_gram1102_left : Option (Grid 12) := box12112_26_gram1102_leftRows.map Grid.ofRows
private theorem box12112_26_gram1102_left_eq : splitChild? row12112Orientation.signs box12112_26_gram1101_left 0 0 3 6 (161608221497408) false = box12112_26_gram1102_left := by decide +kernel

private def box12112_26_gram1102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram1101_left 0 0 3 6 (161608221497408) true).map Grid.toRows)
private def box12112_26_gram1102_right : Option (Grid 12) := box12112_26_gram1102_rightRows.map Grid.ofRows
private theorem box12112_26_gram1102_right_eq : splitChild? row12112Orientation.signs box12112_26_gram1101_left 0 0 3 6 (161608221497408) true = box12112_26_gram1102_right := by decide +kernel

private def box12112_26_gram1103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram1102_left.bind (run row12112Orientation.signs 20 0xb387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b387b873b362b2638673))).map Grid.toRows)
private def box12112_26_gram1103_run0 : Option (Grid 12) := box12112_26_gram1103_run0Rows.map Grid.ofRows
private theorem box12112_26_gram1103_run0_eq : (box12112_26_gram1102_left.bind (run row12112Orientation.signs 20 0xb387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b387b873b362b2638673)) = box12112_26_gram1103_run0 := by decide +kernel

private theorem box12112_26_gram1103_run : box12112_26_gram1102_left.bind (run row12112Orientation.signs 20 0xb387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b387b873b362b2638673) = box12112_26_gram1103_run0 :=
  box12112_26_gram1103_run0_eq

private def box12112_26_gram1103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram1103_run0 0 0 2 8 (-163502023937162) false).map Grid.toRows)
private def box12112_26_gram1103_left : Option (Grid 12) := box12112_26_gram1103_leftRows.map Grid.ofRows
private theorem box12112_26_gram1103_left_eq : splitChild? row12112Orientation.signs box12112_26_gram1103_run0 0 0 2 8 (-163502023937162) false = box12112_26_gram1103_left := by decide +kernel

private def box12112_26_gram1103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram1103_run0 0 0 2 8 (-163502023937162) true).map Grid.toRows)
private def box12112_26_gram1103_right : Option (Grid 12) := box12112_26_gram1103_rightRows.map Grid.ofRows
private theorem box12112_26_gram1103_right_eq : splitChild? row12112Orientation.signs box12112_26_gram1103_run0 0 0 2 8 (-163502023937162) true = box12112_26_gram1103_right := by decide +kernel

private def box12112_26_gram1104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram1103_left.bind (run row12112Orientation.signs 6 0x803232b6b387b873b3623280))).map Grid.toRows)
private def box12112_26_gram1104_run0 : Option (Grid 12) := box12112_26_gram1104_run0Rows.map Grid.ofRows
private theorem box12112_26_gram1104_run0_eq : (box12112_26_gram1103_left.bind (run row12112Orientation.signs 6 0x803232b6b387b873b3623280)) = box12112_26_gram1104_run0 := by decide +kernel

private theorem box12112_26_gram1104_run : box12112_26_gram1103_left.bind (run row12112Orientation.signs 6 0x803232b6b387b873b3623280) = box12112_26_gram1104_run0 :=
  box12112_26_gram1104_run0_eq

def box12112_26_gram1104 : Tree 12 := .close 6 0x803232b6b387b873b3623280
private theorem box12112_26_gram1104_checked : box12112_26_gram1104.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram1103_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram1104_run (by decide +kernel)

private def box12112_26_gram1105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram1103_right.bind (run row12112Orientation.signs 32 0xb387b873b362b387b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b387b873b263b36232b6b263b387b8736582b362))).map Grid.toRows)
private def box12112_26_gram1105_run0 : Option (Grid 12) := box12112_26_gram1105_run0Rows.map Grid.ofRows
private theorem box12112_26_gram1105_run0_eq : (box12112_26_gram1103_right.bind (run row12112Orientation.signs 32 0xb387b873b362b387b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b387b873b263b36232b6b263b387b8736582b362)) = box12112_26_gram1105_run0 := by decide +kernel

private def box12112_26_gram1105_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram1105_run0.bind (run row12112Orientation.signs 10 0xb387b873b362b387b873b263b362b38732b6b873))).map Grid.toRows)
private def box12112_26_gram1105_run32 : Option (Grid 12) := box12112_26_gram1105_run32Rows.map Grid.ofRows
private theorem box12112_26_gram1105_run32_eq : (box12112_26_gram1105_run0.bind (run row12112Orientation.signs 10 0xb387b873b362b387b873b263b362b38732b6b873)) = box12112_26_gram1105_run32 := by decide +kernel

private theorem box12112_26_gram1105_run : box12112_26_gram1103_right.bind (run row12112Orientation.signs 42 0xb387b873b362b387b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b387b873b263b36232b6b263b387b8736582b362) = box12112_26_gram1105_run32 :=
  run_from_eq row12112Orientation.signs 32 10 0xb387b873b362b387b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b387b873b263b36232b6b263b387b8736582b362 box12112_26_gram1105_run0_eq (box12112_26_gram1105_run32_eq)

private def box12112_26_gram1105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram1105_run32 0 0 3 6 (138024698305059) false).map Grid.toRows)
private def box12112_26_gram1105_left : Option (Grid 12) := box12112_26_gram1105_leftRows.map Grid.ofRows
private theorem box12112_26_gram1105_left_eq : splitChild? row12112Orientation.signs box12112_26_gram1105_run32 0 0 3 6 (138024698305059) false = box12112_26_gram1105_left := by decide +kernel

private def box12112_26_gram1105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram1105_run32 0 0 3 6 (138024698305059) true).map Grid.toRows)
private def box12112_26_gram1105_right : Option (Grid 12) := box12112_26_gram1105_rightRows.map Grid.ofRows
private theorem box12112_26_gram1105_right_eq : splitChild? row12112Orientation.signs box12112_26_gram1105_run32 0 0 3 6 (138024698305059) true = box12112_26_gram1105_right := by decide +kernel

private def box12112_26_gram1106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram1105_left.bind (run row12112Orientation.signs 32 0xb38732b6b8737563b263b3626532b38732b676b3b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b2637263b362b38732b6b873b263b387b873b362b263))).map Grid.toRows)
private def box12112_26_gram1106_run0 : Option (Grid 12) := box12112_26_gram1106_run0Rows.map Grid.ofRows
private theorem box12112_26_gram1106_run0_eq : (box12112_26_gram1105_left.bind (run row12112Orientation.signs 32 0xb38732b6b8737563b263b3626532b38732b676b3b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b2637263b362b38732b6b873b263b387b873b362b263)) = box12112_26_gram1106_run0 := by decide +kernel

private def box12112_26_gram1106_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram1106_run0.bind (run row12112Orientation.signs 15 0xb38732b6b8737563b263b3626532b38732b676b3b873b263b362b38732b6))).map Grid.toRows)
private def box12112_26_gram1106_run32 : Option (Grid 12) := box12112_26_gram1106_run32Rows.map Grid.ofRows
private theorem box12112_26_gram1106_run32_eq : (box12112_26_gram1106_run0.bind (run row12112Orientation.signs 15 0xb38732b6b8737563b263b3626532b38732b676b3b873b263b362b38732b6)) = box12112_26_gram1106_run32 := by decide +kernel

private theorem box12112_26_gram1106_run : box12112_26_gram1105_left.bind (run row12112Orientation.signs 47 0xb38732b6b8737563b263b3626532b38732b676b3b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b2637263b362b38732b6b873b263b387b873b362b263) = box12112_26_gram1106_run32 :=
  run_from_eq row12112Orientation.signs 32 15 0xb38732b6b8737563b263b3626532b38732b676b3b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b2637263b362b38732b6b873b263b387b873b362b263 box12112_26_gram1106_run0_eq (box12112_26_gram1106_run32_eq)

private def box12112_26_gram1106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram1106_run32 0 0 2 8 (-140865401964690) false).map Grid.toRows)
private def box12112_26_gram1106_left : Option (Grid 12) := box12112_26_gram1106_leftRows.map Grid.ofRows
private theorem box12112_26_gram1106_left_eq : splitChild? row12112Orientation.signs box12112_26_gram1106_run32 0 0 2 8 (-140865401964690) false = box12112_26_gram1106_left := by decide +kernel

private def box12112_26_gram1106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram1106_run32 0 0 2 8 (-140865401964690) true).map Grid.toRows)
private def box12112_26_gram1106_right : Option (Grid 12) := box12112_26_gram1106_rightRows.map Grid.ofRows
private theorem box12112_26_gram1106_right_eq : splitChild? row12112Orientation.signs box12112_26_gram1106_run32 0 0 2 8 (-140865401964690) true = box12112_26_gram1106_right := by decide +kernel

private def box12112_26_gram1107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram1106_left.bind (run row12112Orientation.signs 1 0x7285))).map Grid.toRows)
private def box12112_26_gram1107_run0 : Option (Grid 12) := box12112_26_gram1107_run0Rows.map Grid.ofRows
private theorem box12112_26_gram1107_run0_eq : (box12112_26_gram1106_left.bind (run row12112Orientation.signs 1 0x7285)) = box12112_26_gram1107_run0 := by decide +kernel

private theorem box12112_26_gram1107_run : box12112_26_gram1106_left.bind (run row12112Orientation.signs 1 0x7285) = box12112_26_gram1107_run0 :=
  box12112_26_gram1107_run0_eq

private def box12112_26_gram1107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram1107_run0 0 0 2 3 (65916181334268) false).map Grid.toRows)
private def box12112_26_gram1107_left : Option (Grid 12) := box12112_26_gram1107_leftRows.map Grid.ofRows
private theorem box12112_26_gram1107_left_eq : splitChild? row12112Orientation.signs box12112_26_gram1107_run0 0 0 2 3 (65916181334268) false = box12112_26_gram1107_left := by decide +kernel

private def box12112_26_gram1107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram1107_run0 0 0 2 3 (65916181334268) true).map Grid.toRows)
private def box12112_26_gram1107_right : Option (Grid 12) := box12112_26_gram1107_rightRows.map Grid.ofRows
private theorem box12112_26_gram1107_right_eq : splitChild? row12112Orientation.signs box12112_26_gram1107_run0 0 0 2 3 (65916181334268) true = box12112_26_gram1107_right := by decide +kernel

private def box12112_26_gram1108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram1107_left.bind (run row12112Orientation.signs 3 0x32b6b273b362))).map Grid.toRows)
private def box12112_26_gram1108_run0 : Option (Grid 12) := box12112_26_gram1108_run0Rows.map Grid.ofRows
private theorem box12112_26_gram1108_run0_eq : (box12112_26_gram1107_left.bind (run row12112Orientation.signs 3 0x32b6b273b362)) = box12112_26_gram1108_run0 := by decide +kernel

private theorem box12112_26_gram1108_run : box12112_26_gram1107_left.bind (run row12112Orientation.signs 3 0x32b6b273b362) = box12112_26_gram1108_run0 :=
  box12112_26_gram1108_run0_eq

def box12112_26_gram1108 : Tree 12 := .close 3 0x32b6b273b362
private theorem box12112_26_gram1108_checked : box12112_26_gram1108.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram1107_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram1108_run (by decide +kernel)

private def box12112_26_gram1109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram1107_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_26_gram1109_run0 : Option (Grid 12) := box12112_26_gram1109_run0Rows.map Grid.ofRows
private theorem box12112_26_gram1109_run0_eq : (box12112_26_gram1107_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_26_gram1109_run0 := by decide +kernel

private theorem box12112_26_gram1109_run : box12112_26_gram1107_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_26_gram1109_run0 :=
  box12112_26_gram1109_run0_eq

def box12112_26_gram1109 : Tree 12 := .close 1 0x8032
private theorem box12112_26_gram1109_checked : box12112_26_gram1109.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram1107_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram1109_run (by decide +kernel)

def box12112_26_gram1107 : Tree 12 := .split 1 0x7285 2 3 (65916181334268) box12112_26_gram1108 box12112_26_gram1109
private theorem box12112_26_gram1107_checked : box12112_26_gram1107.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram1106_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram1107_run box12112_26_gram1107_left_eq box12112_26_gram1107_right_eq box12112_26_gram1108_checked box12112_26_gram1109_checked

private def box12112_26_gram1110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram1106_right.bind (run row12112Orientation.signs 17 0x32b6b273b372b36232b6b263b372b36232b6b263b372b36232b6728572b3b263b362))).map Grid.toRows)
private def box12112_26_gram1110_run0 : Option (Grid 12) := box12112_26_gram1110_run0Rows.map Grid.ofRows
private theorem box12112_26_gram1110_run0_eq : (box12112_26_gram1106_right.bind (run row12112Orientation.signs 17 0x32b6b273b372b36232b6b263b372b36232b6b263b372b36232b6728572b3b263b362)) = box12112_26_gram1110_run0 := by decide +kernel

private theorem box12112_26_gram1110_run : box12112_26_gram1106_right.bind (run row12112Orientation.signs 17 0x32b6b273b372b36232b6b263b372b36232b6b263b372b36232b6728572b3b263b362) = box12112_26_gram1110_run0 :=
  box12112_26_gram1110_run0_eq

def box12112_26_gram1110 : Tree 12 := .close 17 0x32b6b273b372b36232b6b263b372b36232b6b263b372b36232b6728572b3b263b362
private theorem box12112_26_gram1110_checked : box12112_26_gram1110.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram1106_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram1110_run (by decide +kernel)

def box12112_26_gram1106 : Tree 12 := .split 47 0xb38732b6b8737563b263b3626532b38732b676b3b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b2637263b362b38732b6b873b263b387b873b362b263 2 8 (-140865401964690) box12112_26_gram1107 box12112_26_gram1110
private theorem box12112_26_gram1106_checked : box12112_26_gram1106.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram1105_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram1106_run box12112_26_gram1106_left_eq box12112_26_gram1106_right_eq box12112_26_gram1107_checked box12112_26_gram1110_checked

private def box12112_26_gram1111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram1105_right.bind (run row12112Orientation.signs 5 0x65836352653232b66583))).map Grid.toRows)
private def box12112_26_gram1111_run0 : Option (Grid 12) := box12112_26_gram1111_run0Rows.map Grid.ofRows
private theorem box12112_26_gram1111_run0_eq : (box12112_26_gram1105_right.bind (run row12112Orientation.signs 5 0x65836352653232b66583)) = box12112_26_gram1111_run0 := by decide +kernel

private theorem box12112_26_gram1111_run : box12112_26_gram1105_right.bind (run row12112Orientation.signs 5 0x65836352653232b66583) = box12112_26_gram1111_run0 :=
  box12112_26_gram1111_run0_eq

def box12112_26_gram1111 : Tree 12 := .close 5 0x65836352653232b66583
private theorem box12112_26_gram1111_checked : box12112_26_gram1111.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram1105_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram1111_run (by decide +kernel)

def box12112_26_gram1105 : Tree 12 := .split 42 0xb387b873b362b387b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b387b873b263b36232b6b263b387b8736582b362 3 6 (138024698305059) box12112_26_gram1106 box12112_26_gram1111
private theorem box12112_26_gram1105_checked : box12112_26_gram1105.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram1103_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram1105_run box12112_26_gram1105_left_eq box12112_26_gram1105_right_eq box12112_26_gram1106_checked box12112_26_gram1111_checked

def box12112_26_gram1103 : Tree 12 := .split 20 0xb387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b387b873b362b2638673 2 8 (-163502023937162) box12112_26_gram1104 box12112_26_gram1105
private theorem box12112_26_gram1103_checked : box12112_26_gram1103.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram1102_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram1103_run box12112_26_gram1103_left_eq box12112_26_gram1103_right_eq box12112_26_gram1104_checked box12112_26_gram1105_checked

private def box12112_26_gram1112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram1102_right.bind (run row12112Orientation.signs 2 0x83b7b386))).map Grid.toRows)
private def box12112_26_gram1112_run0 : Option (Grid 12) := box12112_26_gram1112_run0Rows.map Grid.ofRows
private theorem box12112_26_gram1112_run0_eq : (box12112_26_gram1102_right.bind (run row12112Orientation.signs 2 0x83b7b386)) = box12112_26_gram1112_run0 := by decide +kernel

private theorem box12112_26_gram1112_run : box12112_26_gram1102_right.bind (run row12112Orientation.signs 2 0x83b7b386) = box12112_26_gram1112_run0 :=
  box12112_26_gram1112_run0_eq

def box12112_26_gram1112 : Tree 12 := .close 2 0x83b7b386
private theorem box12112_26_gram1112_checked : box12112_26_gram1112.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram1102_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram1112_run (by decide +kernel)

def box12112_26_gram1102 : Tree 12 := .split 0 0x0 3 6 (161608221497408) box12112_26_gram1103 box12112_26_gram1112
private theorem box12112_26_gram1102_checked : box12112_26_gram1102.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram1101_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram1102_run box12112_26_gram1102_left_eq box12112_26_gram1102_right_eq box12112_26_gram1103_checked box12112_26_gram1112_checked

private def box12112_26_gram1113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram1101_right.bind (run row12112Orientation.signs 10 0x6120321072836582863221303210425382312130))).map Grid.toRows)
private def box12112_26_gram1113_run0 : Option (Grid 12) := box12112_26_gram1113_run0Rows.map Grid.ofRows
private theorem box12112_26_gram1113_run0_eq : (box12112_26_gram1101_right.bind (run row12112Orientation.signs 10 0x6120321072836582863221303210425382312130)) = box12112_26_gram1113_run0 := by decide +kernel

private theorem box12112_26_gram1113_run : box12112_26_gram1101_right.bind (run row12112Orientation.signs 10 0x6120321072836582863221303210425382312130) = box12112_26_gram1113_run0 :=
  box12112_26_gram1113_run0_eq

private def box12112_26_gram1113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram1113_run0 0 0 3 6 (161608221497408) false).map Grid.toRows)
private def box12112_26_gram1113_left : Option (Grid 12) := box12112_26_gram1113_leftRows.map Grid.ofRows
private theorem box12112_26_gram1113_left_eq : splitChild? row12112Orientation.signs box12112_26_gram1113_run0 0 0 3 6 (161608221497408) false = box12112_26_gram1113_left := by decide +kernel

private def box12112_26_gram1113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram1113_run0 0 0 3 6 (161608221497408) true).map Grid.toRows)
private def box12112_26_gram1113_right : Option (Grid 12) := box12112_26_gram1113_rightRows.map Grid.ofRows
private theorem box12112_26_gram1113_right_eq : splitChild? row12112Orientation.signs box12112_26_gram1113_run0 0 0 3 6 (161608221497408) true = box12112_26_gram1113_right := by decide +kernel

private def box12112_26_gram1114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram1113_left.bind (run row12112Orientation.signs 4 0xb387b873b362b263))).map Grid.toRows)
private def box12112_26_gram1114_run0 : Option (Grid 12) := box12112_26_gram1114_run0Rows.map Grid.ofRows
private theorem box12112_26_gram1114_run0_eq : (box12112_26_gram1113_left.bind (run row12112Orientation.signs 4 0xb387b873b362b263)) = box12112_26_gram1114_run0 := by decide +kernel

private theorem box12112_26_gram1114_run : box12112_26_gram1113_left.bind (run row12112Orientation.signs 4 0xb387b873b362b263) = box12112_26_gram1114_run0 :=
  box12112_26_gram1114_run0_eq

private def box12112_26_gram1114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram1114_run0 0 0 3 6 (138024698305059) false).map Grid.toRows)
private def box12112_26_gram1114_left : Option (Grid 12) := box12112_26_gram1114_leftRows.map Grid.ofRows
private theorem box12112_26_gram1114_left_eq : splitChild? row12112Orientation.signs box12112_26_gram1114_run0 0 0 3 6 (138024698305059) false = box12112_26_gram1114_left := by decide +kernel

private def box12112_26_gram1114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram1114_run0 0 0 3 6 (138024698305059) true).map Grid.toRows)
private def box12112_26_gram1114_right : Option (Grid 12) := box12112_26_gram1114_rightRows.map Grid.ofRows
private theorem box12112_26_gram1114_right_eq : splitChild? row12112Orientation.signs box12112_26_gram1114_run0 0 0 3 6 (138024698305059) true = box12112_26_gram1114_right := by decide +kernel

private def box12112_26_gram1115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram1114_left.bind (run row12112Orientation.signs 7 0xb1207683b0635162653261326032))).map Grid.toRows)
private def box12112_26_gram1115_run0 : Option (Grid 12) := box12112_26_gram1115_run0Rows.map Grid.ofRows
private theorem box12112_26_gram1115_run0_eq : (box12112_26_gram1114_left.bind (run row12112Orientation.signs 7 0xb1207683b0635162653261326032)) = box12112_26_gram1115_run0 := by decide +kernel

private theorem box12112_26_gram1115_run : box12112_26_gram1114_left.bind (run row12112Orientation.signs 7 0xb1207683b0635162653261326032) = box12112_26_gram1115_run0 :=
  box12112_26_gram1115_run0_eq

private def box12112_26_gram1115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram1115_run0 0 0 2 8 (-134422200835178) false).map Grid.toRows)
private def box12112_26_gram1115_left : Option (Grid 12) := box12112_26_gram1115_leftRows.map Grid.ofRows
private theorem box12112_26_gram1115_left_eq : splitChild? row12112Orientation.signs box12112_26_gram1115_run0 0 0 2 8 (-134422200835178) false = box12112_26_gram1115_left := by decide +kernel

private def box12112_26_gram1115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram1115_run0 0 0 2 8 (-134422200835178) true).map Grid.toRows)
private def box12112_26_gram1115_right : Option (Grid 12) := box12112_26_gram1115_rightRows.map Grid.ofRows
private theorem box12112_26_gram1115_right_eq : splitChild? row12112Orientation.signs box12112_26_gram1115_run0 0 0 2 8 (-134422200835178) true = box12112_26_gram1115_right := by decide +kernel

private def box12112_26_gram1116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram1115_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_26_gram1116_run0 : Option (Grid 12) := box12112_26_gram1116_run0Rows.map Grid.ofRows
private theorem box12112_26_gram1116_run0_eq : (box12112_26_gram1115_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_26_gram1116_run0 := by decide +kernel

private theorem box12112_26_gram1116_run : box12112_26_gram1115_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_26_gram1116_run0 :=
  box12112_26_gram1116_run0_eq

def box12112_26_gram1116 : Tree 12 := .close 1 0x8032
private theorem box12112_26_gram1116_checked : box12112_26_gram1116.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram1115_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram1116_run (by decide +kernel)

private def box12112_26_gram1117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram1115_right.bind (run row12112Orientation.signs 12 0x5186b3877285b8736582b387b873b36286737563b2638132))).map Grid.toRows)
private def box12112_26_gram1117_run0 : Option (Grid 12) := box12112_26_gram1117_run0Rows.map Grid.ofRows
private theorem box12112_26_gram1117_run0_eq : (box12112_26_gram1115_right.bind (run row12112Orientation.signs 12 0x5186b3877285b8736582b387b873b36286737563b2638132)) = box12112_26_gram1117_run0 := by decide +kernel

private theorem box12112_26_gram1117_run : box12112_26_gram1115_right.bind (run row12112Orientation.signs 12 0x5186b3877285b8736582b387b873b36286737563b2638132) = box12112_26_gram1117_run0 :=
  box12112_26_gram1117_run0_eq

private def box12112_26_gram1117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram1117_run0 0 0 2 3 (93037369780196) false).map Grid.toRows)
private def box12112_26_gram1117_left : Option (Grid 12) := box12112_26_gram1117_leftRows.map Grid.ofRows
private theorem box12112_26_gram1117_left_eq : splitChild? row12112Orientation.signs box12112_26_gram1117_run0 0 0 2 3 (93037369780196) false = box12112_26_gram1117_left := by decide +kernel

private def box12112_26_gram1117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram1117_run0 0 0 2 3 (93037369780196) true).map Grid.toRows)
private def box12112_26_gram1117_right : Option (Grid 12) := box12112_26_gram1117_rightRows.map Grid.ofRows
private theorem box12112_26_gram1117_right_eq : splitChild? row12112Orientation.signs box12112_26_gram1117_run0 0 0 2 3 (93037369780196) true = box12112_26_gram1117_right := by decide +kernel

private def box12112_26_gram1118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram1117_left.bind (run row12112Orientation.signs 32 0xb1a4b172a142a2b142b1b241b42142304296b194b17264514031b4214321b980423054ba4296b873b263b582b372b172b362b432b132b032645140314321423054bab873b263b582b372b362b432403143214230b873b263b372b362403143214210b263b372b362403143214210b263b372b3624391907165217285a19472837563b2637063b36293629162b0629062653261325132603292712130))).map Grid.toRows)
private def box12112_26_gram1118_run0 : Option (Grid 12) := box12112_26_gram1118_run0Rows.map Grid.ofRows
private theorem box12112_26_gram1118_run0_eq : (box12112_26_gram1117_left.bind (run row12112Orientation.signs 32 0xb1a4b172a142a2b142b1b241b42142304296b194b17264514031b4214321b980423054ba4296b873b263b582b372b172b362b432b132b032645140314321423054bab873b263b582b372b362b432403143214230b873b263b372b362403143214210b263b372b362403143214210b263b372b3624391907165217285a19472837563b2637063b36293629162b0629062653261325132603292712130)) = box12112_26_gram1118_run0 := by decide +kernel

private def box12112_26_gram1118_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram1118_run0.bind (run row12112Orientation.signs 32 0xb1a4b172a142a2b142b1b241b42142304296b194b17264514031b4214321b980423054ba4296b873b263b582b372b172b362b432b132b032645140314321423054bab873b263b582b372b362b432403143214230b873b263b372b362))).map Grid.toRows)
private def box12112_26_gram1118_run32 : Option (Grid 12) := box12112_26_gram1118_run32Rows.map Grid.ofRows
private theorem box12112_26_gram1118_run32_eq : (box12112_26_gram1118_run0.bind (run row12112Orientation.signs 32 0xb1a4b172a142a2b142b1b241b42142304296b194b17264514031b4214321b980423054ba4296b873b263b582b372b172b362b432b132b032645140314321423054bab873b263b582b372b362b432403143214230b873b263b372b362)) = box12112_26_gram1118_run32 := by decide +kernel

private def box12112_26_gram1118_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram1118_run32.bind (run row12112Orientation.signs 14 0xb1a4b172a142a2b142b1b241b42142304296b194b17264514031b421))).map Grid.toRows)
private def box12112_26_gram1118_run64 : Option (Grid 12) := box12112_26_gram1118_run64Rows.map Grid.ofRows
private theorem box12112_26_gram1118_run64_eq : (box12112_26_gram1118_run32.bind (run row12112Orientation.signs 14 0xb1a4b172a142a2b142b1b241b42142304296b194b17264514031b421)) = box12112_26_gram1118_run64 := by decide +kernel

private theorem box12112_26_gram1118_run : box12112_26_gram1117_left.bind (run row12112Orientation.signs 78 0xb1a4b172a142a2b142b1b241b42142304296b194b17264514031b4214321b980423054ba4296b873b263b582b372b172b362b432b132b032645140314321423054bab873b263b582b372b362b432403143214230b873b263b372b362403143214210b263b372b362403143214210b263b372b3624391907165217285a19472837563b2637063b36293629162b0629062653261325132603292712130) = box12112_26_gram1118_run64 :=
  run_from_eq row12112Orientation.signs 32 46 0xb1a4b172a142a2b142b1b241b42142304296b194b17264514031b4214321b980423054ba4296b873b263b582b372b172b362b432b132b032645140314321423054bab873b263b582b372b362b432403143214230b873b263b372b362403143214210b263b372b362403143214210b263b372b3624391907165217285a19472837563b2637063b36293629162b0629062653261325132603292712130 box12112_26_gram1118_run0_eq (run_from_eq row12112Orientation.signs 32 14 0xb1a4b172a142a2b142b1b241b42142304296b194b17264514031b4214321b980423054ba4296b873b263b582b372b172b362b432b132b032645140314321423054bab873b263b582b372b362b432403143214230b873b263b372b362 box12112_26_gram1118_run32_eq (box12112_26_gram1118_run64_eq))

def box12112_26_gram1118 : Tree 12 := .close 78 0xb1a4b172a142a2b142b1b241b42142304296b194b17264514031b4214321b980423054ba4296b873b263b582b372b172b362b432b132b032645140314321423054bab873b263b582b372b362b432403143214230b873b263b372b362403143214210b263b372b362403143214210b263b372b3624391907165217285a19472837563b2637063b36293629162b0629062653261325132603292712130
private theorem box12112_26_gram1118_checked : box12112_26_gram1118.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram1117_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram1118_run (by decide +kernel)

private def box12112_26_gram1119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram1117_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_26_gram1119_run0 : Option (Grid 12) := box12112_26_gram1119_run0Rows.map Grid.ofRows
private theorem box12112_26_gram1119_run0_eq : (box12112_26_gram1117_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_26_gram1119_run0 := by decide +kernel

private theorem box12112_26_gram1119_run : box12112_26_gram1117_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_26_gram1119_run0 :=
  box12112_26_gram1119_run0_eq

def box12112_26_gram1119 : Tree 12 := .close 1 0x8032
private theorem box12112_26_gram1119_checked : box12112_26_gram1119.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram1117_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram1119_run (by decide +kernel)

def box12112_26_gram1117 : Tree 12 := .split 12 0x5186b3877285b8736582b387b873b36286737563b2638132 2 3 (93037369780196) box12112_26_gram1118 box12112_26_gram1119
private theorem box12112_26_gram1117_checked : box12112_26_gram1117.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram1115_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram1117_run box12112_26_gram1117_left_eq box12112_26_gram1117_right_eq box12112_26_gram1118_checked box12112_26_gram1119_checked

def box12112_26_gram1115 : Tree 12 := .split 7 0xb1207683b0635162653261326032 2 8 (-134422200835178) box12112_26_gram1116 box12112_26_gram1117
private theorem box12112_26_gram1115_checked : box12112_26_gram1115.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram1114_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram1115_run box12112_26_gram1115_left_eq box12112_26_gram1115_right_eq box12112_26_gram1116_checked box12112_26_gram1117_checked

private def box12112_26_gram1120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram1114_right.bind (run row12112Orientation.signs 14 0x803232b6b387b873b387b386b87386737630b387b3868673b8636032))).map Grid.toRows)
private def box12112_26_gram1120_run0 : Option (Grid 12) := box12112_26_gram1120_run0Rows.map Grid.ofRows
private theorem box12112_26_gram1120_run0_eq : (box12112_26_gram1114_right.bind (run row12112Orientation.signs 14 0x803232b6b387b873b387b386b87386737630b387b3868673b8636032)) = box12112_26_gram1120_run0 := by decide +kernel

private theorem box12112_26_gram1120_run : box12112_26_gram1114_right.bind (run row12112Orientation.signs 14 0x803232b6b387b873b387b386b87386737630b387b3868673b8636032) = box12112_26_gram1120_run0 :=
  box12112_26_gram1120_run0_eq

def box12112_26_gram1120 : Tree 12 := .close 14 0x803232b6b387b873b387b386b87386737630b387b3868673b8636032
private theorem box12112_26_gram1120_checked : box12112_26_gram1120.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram1114_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram1120_run (by decide +kernel)

def box12112_26_gram1114 : Tree 12 := .split 4 0xb387b873b362b263 3 6 (138024698305059) box12112_26_gram1115 box12112_26_gram1120
private theorem box12112_26_gram1114_checked : box12112_26_gram1114.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram1113_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram1114_run box12112_26_gram1114_left_eq box12112_26_gram1114_right_eq box12112_26_gram1115_checked box12112_26_gram1120_checked

private def box12112_26_gram1121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram1113_right.bind (run row12112Orientation.signs 1 0x6283))).map Grid.toRows)
private def box12112_26_gram1121_run0 : Option (Grid 12) := box12112_26_gram1121_run0Rows.map Grid.ofRows
private theorem box12112_26_gram1121_run0_eq : (box12112_26_gram1113_right.bind (run row12112Orientation.signs 1 0x6283)) = box12112_26_gram1121_run0 := by decide +kernel

private theorem box12112_26_gram1121_run : box12112_26_gram1113_right.bind (run row12112Orientation.signs 1 0x6283) = box12112_26_gram1121_run0 :=
  box12112_26_gram1121_run0_eq

def box12112_26_gram1121 : Tree 12 := .close 1 0x6283
private theorem box12112_26_gram1121_checked : box12112_26_gram1121.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram1113_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram1121_run (by decide +kernel)

def box12112_26_gram1113 : Tree 12 := .split 10 0x6120321072836582863221303210425382312130 3 6 (161608221497408) box12112_26_gram1114 box12112_26_gram1121
private theorem box12112_26_gram1113_checked : box12112_26_gram1113.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram1101_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram1113_run box12112_26_gram1113_left_eq box12112_26_gram1113_right_eq box12112_26_gram1114_checked box12112_26_gram1121_checked

def box12112_26_gram1101 : Tree 12 := .split 0 0x0 2 3 (77768771277367) box12112_26_gram1102 box12112_26_gram1113
private theorem box12112_26_gram1101_checked : box12112_26_gram1101.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram1100_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram1101_run box12112_26_gram1101_left_eq box12112_26_gram1101_right_eq box12112_26_gram1102_checked box12112_26_gram1113_checked

private theorem box12112_26_gram1122_run : box12112_26_gram1100_right.bind (run row12112Orientation.signs 0 0x0) = box12112_26_gram1100_right :=
  run_from_zero row12112Orientation.signs 0 box12112_26_gram1100_right

private def box12112_26_gram1122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram1100_right 0 0 2 3 (91369890962789) false).map Grid.toRows)
private def box12112_26_gram1122_left : Option (Grid 12) := box12112_26_gram1122_leftRows.map Grid.ofRows
private theorem box12112_26_gram1122_left_eq : splitChild? row12112Orientation.signs box12112_26_gram1100_right 0 0 2 3 (91369890962789) false = box12112_26_gram1122_left := by decide +kernel

private def box12112_26_gram1122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram1100_right 0 0 2 3 (91369890962789) true).map Grid.toRows)
private def box12112_26_gram1122_right : Option (Grid 12) := box12112_26_gram1122_rightRows.map Grid.ofRows
private theorem box12112_26_gram1122_right_eq : splitChild? row12112Orientation.signs box12112_26_gram1100_right 0 0 2 3 (91369890962789) true = box12112_26_gram1122_right := by decide +kernel

private def box12112_26_gram1123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram1122_left.bind (run row12112Orientation.signs 1 0x6032))).map Grid.toRows)
private def box12112_26_gram1123_run0 : Option (Grid 12) := box12112_26_gram1123_run0Rows.map Grid.ofRows
private theorem box12112_26_gram1123_run0_eq : (box12112_26_gram1122_left.bind (run row12112Orientation.signs 1 0x6032)) = box12112_26_gram1123_run0 := by decide +kernel

private theorem box12112_26_gram1123_run : box12112_26_gram1122_left.bind (run row12112Orientation.signs 1 0x6032) = box12112_26_gram1123_run0 :=
  box12112_26_gram1123_run0_eq

private def box12112_26_gram1123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram1123_run0 0 0 3 6 (161608221497408) false).map Grid.toRows)
private def box12112_26_gram1123_left : Option (Grid 12) := box12112_26_gram1123_leftRows.map Grid.ofRows
private theorem box12112_26_gram1123_left_eq : splitChild? row12112Orientation.signs box12112_26_gram1123_run0 0 0 3 6 (161608221497408) false = box12112_26_gram1123_left := by decide +kernel

private def box12112_26_gram1123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram1123_run0 0 0 3 6 (161608221497408) true).map Grid.toRows)
private def box12112_26_gram1123_right : Option (Grid 12) := box12112_26_gram1123_rightRows.map Grid.ofRows
private theorem box12112_26_gram1123_right_eq : splitChild? row12112Orientation.signs box12112_26_gram1123_run0 0 0 3 6 (161608221497408) true = box12112_26_gram1123_right := by decide +kernel

private def box12112_26_gram1124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram1123_left.bind (run row12112Orientation.signs 4 0x7063768386736130))).map Grid.toRows)
private def box12112_26_gram1124_run0 : Option (Grid 12) := box12112_26_gram1124_run0Rows.map Grid.ofRows
private theorem box12112_26_gram1124_run0_eq : (box12112_26_gram1123_left.bind (run row12112Orientation.signs 4 0x7063768386736130)) = box12112_26_gram1124_run0 := by decide +kernel

private theorem box12112_26_gram1124_run : box12112_26_gram1123_left.bind (run row12112Orientation.signs 4 0x7063768386736130) = box12112_26_gram1124_run0 :=
  box12112_26_gram1124_run0_eq

private def box12112_26_gram1124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram1124_run0 0 0 2 8 (-72955536047273) false).map Grid.toRows)
private def box12112_26_gram1124_left : Option (Grid 12) := box12112_26_gram1124_leftRows.map Grid.ofRows
private theorem box12112_26_gram1124_left_eq : splitChild? row12112Orientation.signs box12112_26_gram1124_run0 0 0 2 8 (-72955536047273) false = box12112_26_gram1124_left := by decide +kernel

private def box12112_26_gram1124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram1124_run0 0 0 2 8 (-72955536047273) true).map Grid.toRows)
private def box12112_26_gram1124_right : Option (Grid 12) := box12112_26_gram1124_rightRows.map Grid.ofRows
private theorem box12112_26_gram1124_right_eq : splitChild? row12112Orientation.signs box12112_26_gram1124_run0 0 0 2 8 (-72955536047273) true = box12112_26_gram1124_right := by decide +kernel

private def box12112_26_gram1125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram1124_left.bind (run row12112Orientation.signs 2 0xb2636582))).map Grid.toRows)
private def box12112_26_gram1125_run0 : Option (Grid 12) := box12112_26_gram1125_run0Rows.map Grid.ofRows
private theorem box12112_26_gram1125_run0_eq : (box12112_26_gram1124_left.bind (run row12112Orientation.signs 2 0xb2636582)) = box12112_26_gram1125_run0 := by decide +kernel

private theorem box12112_26_gram1125_run : box12112_26_gram1124_left.bind (run row12112Orientation.signs 2 0xb2636582) = box12112_26_gram1125_run0 :=
  box12112_26_gram1125_run0_eq

private def box12112_26_gram1125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram1125_run0 0 0 2 3 (59526091532558) false).map Grid.toRows)
private def box12112_26_gram1125_left : Option (Grid 12) := box12112_26_gram1125_leftRows.map Grid.ofRows
private theorem box12112_26_gram1125_left_eq : splitChild? row12112Orientation.signs box12112_26_gram1125_run0 0 0 2 3 (59526091532558) false = box12112_26_gram1125_left := by decide +kernel

private def box12112_26_gram1125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram1125_run0 0 0 2 3 (59526091532558) true).map Grid.toRows)
private def box12112_26_gram1125_right : Option (Grid 12) := box12112_26_gram1125_rightRows.map Grid.ofRows
private theorem box12112_26_gram1125_right_eq : splitChild? row12112Orientation.signs box12112_26_gram1125_run0 0 0 2 3 (59526091532558) true = box12112_26_gram1125_right := by decide +kernel

private def box12112_26_gram1126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram1125_left.bind (run row12112Orientation.signs 12 0x32b6b283b873b362b387b873b263b362b387b873b263b362))).map Grid.toRows)
private def box12112_26_gram1126_run0 : Option (Grid 12) := box12112_26_gram1126_run0Rows.map Grid.ofRows
private theorem box12112_26_gram1126_run0_eq : (box12112_26_gram1125_left.bind (run row12112Orientation.signs 12 0x32b6b283b873b362b387b873b263b362b387b873b263b362)) = box12112_26_gram1126_run0 := by decide +kernel

private theorem box12112_26_gram1126_run : box12112_26_gram1125_left.bind (run row12112Orientation.signs 12 0x32b6b283b873b362b387b873b263b362b387b873b263b362) = box12112_26_gram1126_run0 :=
  box12112_26_gram1126_run0_eq

def box12112_26_gram1126 : Tree 12 := .close 12 0x32b6b283b873b362b387b873b263b362b387b873b263b362
private theorem box12112_26_gram1126_checked : box12112_26_gram1126.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram1125_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram1126_run (by decide +kernel)

private def box12112_26_gram1127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram1125_right.bind (run row12112Orientation.signs 21 0xb387b873b173b263b362b387b873b263b362b387b873b263b362b387b873b263b3628162613260322130))).map Grid.toRows)
private def box12112_26_gram1127_run0 : Option (Grid 12) := box12112_26_gram1127_run0Rows.map Grid.ofRows
private theorem box12112_26_gram1127_run0_eq : (box12112_26_gram1125_right.bind (run row12112Orientation.signs 21 0xb387b873b173b263b362b387b873b263b362b387b873b263b362b387b873b263b3628162613260322130)) = box12112_26_gram1127_run0 := by decide +kernel

private theorem box12112_26_gram1127_run : box12112_26_gram1125_right.bind (run row12112Orientation.signs 21 0xb387b873b173b263b362b387b873b263b362b387b873b263b362b387b873b263b3628162613260322130) = box12112_26_gram1127_run0 :=
  box12112_26_gram1127_run0_eq

private def box12112_26_gram1127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram1127_run0 0 0 3 6 (138024698305059) false).map Grid.toRows)
private def box12112_26_gram1127_left : Option (Grid 12) := box12112_26_gram1127_leftRows.map Grid.ofRows
private theorem box12112_26_gram1127_left_eq : splitChild? row12112Orientation.signs box12112_26_gram1127_run0 0 0 3 6 (138024698305059) false = box12112_26_gram1127_left := by decide +kernel

private def box12112_26_gram1127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram1127_run0 0 0 3 6 (138024698305059) true).map Grid.toRows)
private def box12112_26_gram1127_right : Option (Grid 12) := box12112_26_gram1127_rightRows.map Grid.ofRows
private theorem box12112_26_gram1127_right_eq : splitChild? row12112Orientation.signs box12112_26_gram1127_run0 0 0 3 6 (138024698305059) true = box12112_26_gram1127_right := by decide +kernel

private def box12112_26_gram1128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram1127_left.bind (run row12112Orientation.signs 6 0x756372637683516265326132))).map Grid.toRows)
private def box12112_26_gram1128_run0 : Option (Grid 12) := box12112_26_gram1128_run0Rows.map Grid.ofRows
private theorem box12112_26_gram1128_run0_eq : (box12112_26_gram1127_left.bind (run row12112Orientation.signs 6 0x756372637683516265326132)) = box12112_26_gram1128_run0 := by decide +kernel

private theorem box12112_26_gram1128_run : box12112_26_gram1127_left.bind (run row12112Orientation.signs 6 0x756372637683516265326132) = box12112_26_gram1128_run0 :=
  box12112_26_gram1128_run0_eq

private def box12112_26_gram1128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram1128_run0 0 0 2 8 (-95592158019745) false).map Grid.toRows)
private def box12112_26_gram1128_left : Option (Grid 12) := box12112_26_gram1128_leftRows.map Grid.ofRows
private theorem box12112_26_gram1128_left_eq : splitChild? row12112Orientation.signs box12112_26_gram1128_run0 0 0 2 8 (-95592158019745) false = box12112_26_gram1128_left := by decide +kernel

private def box12112_26_gram1128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram1128_run0 0 0 2 8 (-95592158019745) true).map Grid.toRows)
private def box12112_26_gram1128_right : Option (Grid 12) := box12112_26_gram1128_rightRows.map Grid.ofRows
private theorem box12112_26_gram1128_right_eq : splitChild? row12112Orientation.signs box12112_26_gram1128_run0 0 0 2 8 (-95592158019745) true = box12112_26_gram1128_right := by decide +kernel

private def box12112_26_gram1129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram1128_left.bind (run row12112Orientation.signs 29 0xb387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b387b873b3875186b87386739172b3627285b263))).map Grid.toRows)
private def box12112_26_gram1129_run0 : Option (Grid 12) := box12112_26_gram1129_run0Rows.map Grid.ofRows
private theorem box12112_26_gram1129_run0_eq : (box12112_26_gram1128_left.bind (run row12112Orientation.signs 29 0xb387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b387b873b3875186b87386739172b3627285b263)) = box12112_26_gram1129_run0 := by decide +kernel

private theorem box12112_26_gram1129_run : box12112_26_gram1128_left.bind (run row12112Orientation.signs 29 0xb387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b387b873b3875186b87386739172b3627285b263) = box12112_26_gram1129_run0 :=
  box12112_26_gram1129_run0_eq

private def box12112_26_gram1129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram1129_run0 0 0 2 3 (75447991247673) false).map Grid.toRows)
private def box12112_26_gram1129_left : Option (Grid 12) := box12112_26_gram1129_leftRows.map Grid.ofRows
private theorem box12112_26_gram1129_left_eq : splitChild? row12112Orientation.signs box12112_26_gram1129_run0 0 0 2 3 (75447991247673) false = box12112_26_gram1129_left := by decide +kernel

private def box12112_26_gram1129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram1129_run0 0 0 2 3 (75447991247673) true).map Grid.toRows)
private def box12112_26_gram1129_right : Option (Grid 12) := box12112_26_gram1129_rightRows.map Grid.ofRows
private theorem box12112_26_gram1129_right_eq : splitChild? row12112Orientation.signs box12112_26_gram1129_run0 0 0 2 3 (75447991247673) true = box12112_26_gram1129_right := by decide +kernel

private def box12112_26_gram1130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram1129_left.bind (run row12112Orientation.signs 5 0x72b37283b263b372b362))).map Grid.toRows)
private def box12112_26_gram1130_run0 : Option (Grid 12) := box12112_26_gram1130_run0Rows.map Grid.ofRows
private theorem box12112_26_gram1130_run0_eq : (box12112_26_gram1129_left.bind (run row12112Orientation.signs 5 0x72b37283b263b372b362)) = box12112_26_gram1130_run0 := by decide +kernel

private theorem box12112_26_gram1130_run : box12112_26_gram1129_left.bind (run row12112Orientation.signs 5 0x72b37283b263b372b362) = box12112_26_gram1130_run0 :=
  box12112_26_gram1130_run0_eq

def box12112_26_gram1130 : Tree 12 := .close 5 0x72b37283b263b372b362
private theorem box12112_26_gram1130_checked : box12112_26_gram1130.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram1129_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram1130_run (by decide +kernel)

private def box12112_26_gram1131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram1129_right.bind (run row12112Orientation.signs 32 0xb2412130321021b74296b1a4b172a1426432a2b142b1b241b421432142304296b194b17264514031b4214321b980423054ba4296b432b132b032645140314321423054ba4296b873b563b263b372b172b362b432645140314321423054ba72b3b563b263b372b362b432403143214230b263b372b36240314321421072b3b263b372b362403143214210b263b372b3624391403193b6b263b372b362439190716521b9807285a1947183b8737563b2637263b063706342535182b362936291628162b06290628062653261325132603292712130))).map Grid.toRows)
private def box12112_26_gram1131_run0 : Option (Grid 12) := box12112_26_gram1131_run0Rows.map Grid.ofRows
private theorem box12112_26_gram1131_run0_eq : (box12112_26_gram1129_right.bind (run row12112Orientation.signs 32 0xb2412130321021b74296b1a4b172a1426432a2b142b1b241b421432142304296b194b17264514031b4214321b980423054ba4296b432b132b032645140314321423054ba4296b873b563b263b372b172b362b432645140314321423054ba72b3b563b263b372b362b432403143214230b263b372b36240314321421072b3b263b372b362403143214210b263b372b3624391403193b6b263b372b362439190716521b9807285a1947183b8737563b2637263b063706342535182b362936291628162b06290628062653261325132603292712130)) = box12112_26_gram1131_run0 := by decide +kernel

private def box12112_26_gram1131_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram1131_run0.bind (run row12112Orientation.signs 32 0xb2412130321021b74296b1a4b172a1426432a2b142b1b241b421432142304296b194b17264514031b4214321b980423054ba4296b432b132b032645140314321423054ba4296b873b563b263b372b172b362b432645140314321423054ba72b3b563b263b372b362b432403143214230b263b372b36240314321421072b3b263b372b362403143214210b263b372b36243914031))).map Grid.toRows)
private def box12112_26_gram1131_run32 : Option (Grid 12) := box12112_26_gram1131_run32Rows.map Grid.ofRows
private theorem box12112_26_gram1131_run32_eq : (box12112_26_gram1131_run0.bind (run row12112Orientation.signs 32 0xb2412130321021b74296b1a4b172a1426432a2b142b1b241b421432142304296b194b17264514031b4214321b980423054ba4296b432b132b032645140314321423054ba4296b873b563b263b372b172b362b432645140314321423054ba72b3b563b263b372b362b432403143214230b263b372b36240314321421072b3b263b372b362403143214210b263b372b36243914031)) = box12112_26_gram1131_run32 := by decide +kernel

private def box12112_26_gram1131_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram1131_run32.bind (run row12112Orientation.signs 32 0xb2412130321021b74296b1a4b172a1426432a2b142b1b241b421432142304296b194b17264514031b4214321b980423054ba4296b432b132b032645140314321423054ba4296b873b563b263b372b172b362b432))).map Grid.toRows)
private def box12112_26_gram1131_run64 : Option (Grid 12) := box12112_26_gram1131_run64Rows.map Grid.ofRows
private theorem box12112_26_gram1131_run64_eq : (box12112_26_gram1131_run32.bind (run row12112Orientation.signs 32 0xb2412130321021b74296b1a4b172a1426432a2b142b1b241b421432142304296b194b17264514031b4214321b980423054ba4296b432b132b032645140314321423054ba4296b873b563b263b372b172b362b432)) = box12112_26_gram1131_run64 := by decide +kernel

private def box12112_26_gram1131_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram1131_run64.bind (run row12112Orientation.signs 10 0xb2412130321021b74296b1a4b172a1426432a2b1))).map Grid.toRows)
private def box12112_26_gram1131_run96 : Option (Grid 12) := box12112_26_gram1131_run96Rows.map Grid.ofRows
private theorem box12112_26_gram1131_run96_eq : (box12112_26_gram1131_run64.bind (run row12112Orientation.signs 10 0xb2412130321021b74296b1a4b172a1426432a2b1)) = box12112_26_gram1131_run96 := by decide +kernel

private theorem box12112_26_gram1131_run : box12112_26_gram1129_right.bind (run row12112Orientation.signs 106 0xb2412130321021b74296b1a4b172a1426432a2b142b1b241b421432142304296b194b17264514031b4214321b980423054ba4296b432b132b032645140314321423054ba4296b873b563b263b372b172b362b432645140314321423054ba72b3b563b263b372b362b432403143214230b263b372b36240314321421072b3b263b372b362403143214210b263b372b3624391403193b6b263b372b362439190716521b9807285a1947183b8737563b2637263b063706342535182b362936291628162b06290628062653261325132603292712130) = box12112_26_gram1131_run96 :=
  run_from_eq row12112Orientation.signs 32 74 0xb2412130321021b74296b1a4b172a1426432a2b142b1b241b421432142304296b194b17264514031b4214321b980423054ba4296b432b132b032645140314321423054ba4296b873b563b263b372b172b362b432645140314321423054ba72b3b563b263b372b362b432403143214230b263b372b36240314321421072b3b263b372b362403143214210b263b372b3624391403193b6b263b372b362439190716521b9807285a1947183b8737563b2637263b063706342535182b362936291628162b06290628062653261325132603292712130 box12112_26_gram1131_run0_eq (run_from_eq row12112Orientation.signs 32 42 0xb2412130321021b74296b1a4b172a1426432a2b142b1b241b421432142304296b194b17264514031b4214321b980423054ba4296b432b132b032645140314321423054ba4296b873b563b263b372b172b362b432645140314321423054ba72b3b563b263b372b362b432403143214230b263b372b36240314321421072b3b263b372b362403143214210b263b372b36243914031 box12112_26_gram1131_run32_eq (run_from_eq row12112Orientation.signs 32 10 0xb2412130321021b74296b1a4b172a1426432a2b142b1b241b421432142304296b194b17264514031b4214321b980423054ba4296b432b132b032645140314321423054ba4296b873b563b263b372b172b362b432 box12112_26_gram1131_run64_eq (box12112_26_gram1131_run96_eq)))

def box12112_26_gram1131 : Tree 12 := .close 106 0xb2412130321021b74296b1a4b172a1426432a2b142b1b241b421432142304296b194b17264514031b4214321b980423054ba4296b432b132b032645140314321423054ba4296b873b563b263b372b172b362b432645140314321423054ba72b3b563b263b372b362b432403143214230b263b372b36240314321421072b3b263b372b362403143214210b263b372b3624391403193b6b263b372b362439190716521b9807285a1947183b8737563b2637263b063706342535182b362936291628162b06290628062653261325132603292712130
private theorem box12112_26_gram1131_checked : box12112_26_gram1131.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram1129_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram1131_run (by decide +kernel)

def box12112_26_gram1129 : Tree 12 := .split 29 0xb387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b387b873b3875186b87386739172b3627285b263 2 3 (75447991247673) box12112_26_gram1130 box12112_26_gram1131
private theorem box12112_26_gram1129_checked : box12112_26_gram1129.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram1128_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram1129_run box12112_26_gram1129_left_eq box12112_26_gram1129_right_eq box12112_26_gram1130_checked box12112_26_gram1131_checked

private def box12112_26_gram1132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram1128_right.bind (run row12112Orientation.signs 3 0x312021838162))).map Grid.toRows)
private def box12112_26_gram1132_run0 : Option (Grid 12) := box12112_26_gram1132_run0Rows.map Grid.ofRows
private theorem box12112_26_gram1132_run0_eq : (box12112_26_gram1128_right.bind (run row12112Orientation.signs 3 0x312021838162)) = box12112_26_gram1132_run0 := by decide +kernel

private theorem box12112_26_gram1132_run : box12112_26_gram1128_right.bind (run row12112Orientation.signs 3 0x312021838162) = box12112_26_gram1132_run0 :=
  box12112_26_gram1132_run0_eq

def box12112_26_gram1132 : Tree 12 := .close 3 0x312021838162
private theorem box12112_26_gram1132_checked : box12112_26_gram1132.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram1128_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram1132_run (by decide +kernel)

def box12112_26_gram1128 : Tree 12 := .split 6 0x756372637683516265326132 2 8 (-95592158019745) box12112_26_gram1129 box12112_26_gram1132
private theorem box12112_26_gram1128_checked : box12112_26_gram1128.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram1127_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram1128_run box12112_26_gram1128_left_eq box12112_26_gram1128_right_eq box12112_26_gram1129_checked box12112_26_gram1132_checked

private def box12112_26_gram1133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram1127_right.bind (run row12112Orientation.signs 32 0xb1545493b5839583b873b172b3625162b532b432b1326132513243514251432121304210b38793b632b65386b286728582b372b354939583b973b8738673b2634253b3625162653261325132439176212130b38793b632b65386b28651867285b87386737563b36291626132927176212130b38732b6b286728576836583b873867375637263b3625162653261327630))).map Grid.toRows)
private def box12112_26_gram1133_run0 : Option (Grid 12) := box12112_26_gram1133_run0Rows.map Grid.ofRows
private theorem box12112_26_gram1133_run0_eq : (box12112_26_gram1127_right.bind (run row12112Orientation.signs 32 0xb1545493b5839583b873b172b3625162b532b432b1326132513243514251432121304210b38793b632b65386b286728582b372b354939583b973b8738673b2634253b3625162653261325132439176212130b38793b632b65386b28651867285b87386737563b36291626132927176212130b38732b6b286728576836583b873867375637263b3625162653261327630)) = box12112_26_gram1133_run0 := by decide +kernel

private def box12112_26_gram1133_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram1133_run0.bind (run row12112Orientation.signs 32 0xb1545493b5839583b873b172b3625162b532b432b1326132513243514251432121304210b38793b632b65386b286728582b372b354939583b973b8738673b2634253b362516265326132513243917621))).map Grid.toRows)
private def box12112_26_gram1133_run32 : Option (Grid 12) := box12112_26_gram1133_run32Rows.map Grid.ofRows
private theorem box12112_26_gram1133_run32_eq : (box12112_26_gram1133_run0.bind (run row12112Orientation.signs 32 0xb1545493b5839583b873b172b3625162b532b432b1326132513243514251432121304210b38793b632b65386b286728582b372b354939583b973b8738673b2634253b362516265326132513243917621)) = box12112_26_gram1133_run32 := by decide +kernel

private def box12112_26_gram1133_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram1133_run32.bind (run row12112Orientation.signs 8 0xb1545493b5839583b873b172b3625162))).map Grid.toRows)
private def box12112_26_gram1133_run64 : Option (Grid 12) := box12112_26_gram1133_run64Rows.map Grid.ofRows
private theorem box12112_26_gram1133_run64_eq : (box12112_26_gram1133_run32.bind (run row12112Orientation.signs 8 0xb1545493b5839583b873b172b3625162)) = box12112_26_gram1133_run64 := by decide +kernel

private theorem box12112_26_gram1133_run : box12112_26_gram1127_right.bind (run row12112Orientation.signs 72 0xb1545493b5839583b873b172b3625162b532b432b1326132513243514251432121304210b38793b632b65386b286728582b372b354939583b973b8738673b2634253b3625162653261325132439176212130b38793b632b65386b28651867285b87386737563b36291626132927176212130b38732b6b286728576836583b873867375637263b3625162653261327630) = box12112_26_gram1133_run64 :=
  run_from_eq row12112Orientation.signs 32 40 0xb1545493b5839583b873b172b3625162b532b432b1326132513243514251432121304210b38793b632b65386b286728582b372b354939583b973b8738673b2634253b3625162653261325132439176212130b38793b632b65386b28651867285b87386737563b36291626132927176212130b38732b6b286728576836583b873867375637263b3625162653261327630 box12112_26_gram1133_run0_eq (run_from_eq row12112Orientation.signs 32 8 0xb1545493b5839583b873b172b3625162b532b432b1326132513243514251432121304210b38793b632b65386b286728582b372b354939583b973b8738673b2634253b362516265326132513243917621 box12112_26_gram1133_run32_eq (box12112_26_gram1133_run64_eq))

def box12112_26_gram1133 : Tree 12 := .close 72 0xb1545493b5839583b873b172b3625162b532b432b1326132513243514251432121304210b38793b632b65386b286728582b372b354939583b973b8738673b2634253b3625162653261325132439176212130b38793b632b65386b28651867285b87386737563b36291626132927176212130b38732b6b286728576836583b873867375637263b3625162653261327630
private theorem box12112_26_gram1133_checked : box12112_26_gram1133.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram1127_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram1133_run (by decide +kernel)

def box12112_26_gram1127 : Tree 12 := .split 21 0xb387b873b173b263b362b387b873b263b362b387b873b263b362b387b873b263b3628162613260322130 3 6 (138024698305059) box12112_26_gram1128 box12112_26_gram1133
private theorem box12112_26_gram1127_checked : box12112_26_gram1127.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram1125_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram1127_run box12112_26_gram1127_left_eq box12112_26_gram1127_right_eq box12112_26_gram1128_checked box12112_26_gram1133_checked

def box12112_26_gram1125 : Tree 12 := .split 2 0xb2636582 2 3 (59526091532558) box12112_26_gram1126 box12112_26_gram1127
private theorem box12112_26_gram1125_checked : box12112_26_gram1125.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram1124_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram1125_run box12112_26_gram1125_left_eq box12112_26_gram1125_right_eq box12112_26_gram1126_checked box12112_26_gram1127_checked

private def box12112_26_gram1134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram1124_right.bind (run row12112Orientation.signs 7 0x80b7b0867083b863608280628620))).map Grid.toRows)
private def box12112_26_gram1134_run0 : Option (Grid 12) := box12112_26_gram1134_run0Rows.map Grid.ofRows
private theorem box12112_26_gram1134_run0_eq : (box12112_26_gram1124_right.bind (run row12112Orientation.signs 7 0x80b7b0867083b863608280628620)) = box12112_26_gram1134_run0 := by decide +kernel

private theorem box12112_26_gram1134_run : box12112_26_gram1124_right.bind (run row12112Orientation.signs 7 0x80b7b0867083b863608280628620) = box12112_26_gram1134_run0 :=
  box12112_26_gram1134_run0_eq

def box12112_26_gram1134 : Tree 12 := .close 7 0x80b7b0867083b863608280628620
private theorem box12112_26_gram1134_checked : box12112_26_gram1134.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram1124_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram1134_run (by decide +kernel)

def box12112_26_gram1124 : Tree 12 := .split 4 0x7063768386736130 2 8 (-72955536047273) box12112_26_gram1125 box12112_26_gram1134
private theorem box12112_26_gram1124_checked : box12112_26_gram1124.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram1123_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram1124_run box12112_26_gram1124_left_eq box12112_26_gram1124_right_eq box12112_26_gram1125_checked box12112_26_gram1134_checked

private def box12112_26_gram1135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram1123_right.bind (run row12112Orientation.signs 2 0x83b7b386))).map Grid.toRows)
private def box12112_26_gram1135_run0 : Option (Grid 12) := box12112_26_gram1135_run0Rows.map Grid.ofRows
private theorem box12112_26_gram1135_run0_eq : (box12112_26_gram1123_right.bind (run row12112Orientation.signs 2 0x83b7b386)) = box12112_26_gram1135_run0 := by decide +kernel

private theorem box12112_26_gram1135_run : box12112_26_gram1123_right.bind (run row12112Orientation.signs 2 0x83b7b386) = box12112_26_gram1135_run0 :=
  box12112_26_gram1135_run0_eq

def box12112_26_gram1135 : Tree 12 := .close 2 0x83b7b386
private theorem box12112_26_gram1135_checked : box12112_26_gram1135.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram1123_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram1135_run (by decide +kernel)

def box12112_26_gram1123 : Tree 12 := .split 1 0x6032 3 6 (161608221497408) box12112_26_gram1124 box12112_26_gram1135
private theorem box12112_26_gram1123_checked : box12112_26_gram1123.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram1122_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram1123_run box12112_26_gram1123_left_eq box12112_26_gram1123_right_eq box12112_26_gram1124_checked box12112_26_gram1135_checked

private def box12112_26_gram1136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram1122_right.bind (run row12112Orientation.signs 13 0x2130421032102130321021306120321021303210425372302130))).map Grid.toRows)
private def box12112_26_gram1136_run0 : Option (Grid 12) := box12112_26_gram1136_run0Rows.map Grid.ofRows
private theorem box12112_26_gram1136_run0_eq : (box12112_26_gram1122_right.bind (run row12112Orientation.signs 13 0x2130421032102130321021306120321021303210425372302130)) = box12112_26_gram1136_run0 := by decide +kernel

private theorem box12112_26_gram1136_run : box12112_26_gram1122_right.bind (run row12112Orientation.signs 13 0x2130421032102130321021306120321021303210425372302130) = box12112_26_gram1136_run0 :=
  box12112_26_gram1136_run0_eq

private def box12112_26_gram1136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram1136_run0 0 0 3 6 (161608221497408) false).map Grid.toRows)
private def box12112_26_gram1136_left : Option (Grid 12) := box12112_26_gram1136_leftRows.map Grid.ofRows
private theorem box12112_26_gram1136_left_eq : splitChild? row12112Orientation.signs box12112_26_gram1136_run0 0 0 3 6 (161608221497408) false = box12112_26_gram1136_left := by decide +kernel

private def box12112_26_gram1136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram1136_run0 0 0 3 6 (161608221497408) true).map Grid.toRows)
private def box12112_26_gram1136_right : Option (Grid 12) := box12112_26_gram1136_rightRows.map Grid.ofRows
private theorem box12112_26_gram1136_right_eq : splitChild? row12112Orientation.signs box12112_26_gram1136_run0 0 0 3 6 (161608221497408) true = box12112_26_gram1136_right := by decide +kernel

private def box12112_26_gram1137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram1136_left.bind (run row12112Orientation.signs 32 0xb432b26140314321b387b1a4b8738453b362a142b432b132425143214230b387b873b263b362513251424031432142304031432142304210b387403143214391b120a194b8738673b2637263b063b36293629162927172617621b3877683b863b263726361326032))).map Grid.toRows)
private def box12112_26_gram1137_run0 : Option (Grid 12) := box12112_26_gram1137_run0Rows.map Grid.ofRows
private theorem box12112_26_gram1137_run0_eq : (box12112_26_gram1136_left.bind (run row12112Orientation.signs 32 0xb432b26140314321b387b1a4b8738453b362a142b432b132425143214230b387b873b263b362513251424031432142304031432142304210b387403143214391b120a194b8738673b2637263b063b36293629162927172617621b3877683b863b263726361326032)) = box12112_26_gram1137_run0 := by decide +kernel

private def box12112_26_gram1137_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram1137_run0.bind (run row12112Orientation.signs 20 0xb432b26140314321b387b1a4b8738453b362a142b432b132425143214230b387b873b263b3625132))).map Grid.toRows)
private def box12112_26_gram1137_run32 : Option (Grid 12) := box12112_26_gram1137_run32Rows.map Grid.ofRows
private theorem box12112_26_gram1137_run32_eq : (box12112_26_gram1137_run0.bind (run row12112Orientation.signs 20 0xb432b26140314321b387b1a4b8738453b362a142b432b132425143214230b387b873b263b3625132)) = box12112_26_gram1137_run32 := by decide +kernel

private theorem box12112_26_gram1137_run : box12112_26_gram1136_left.bind (run row12112Orientation.signs 52 0xb432b26140314321b387b1a4b8738453b362a142b432b132425143214230b387b873b263b362513251424031432142304031432142304210b387403143214391b120a194b8738673b2637263b063b36293629162927172617621b3877683b863b263726361326032) = box12112_26_gram1137_run32 :=
  run_from_eq row12112Orientation.signs 32 20 0xb432b26140314321b387b1a4b8738453b362a142b432b132425143214230b387b873b263b362513251424031432142304031432142304210b387403143214391b120a194b8738673b2637263b063b36293629162927172617621b3877683b863b263726361326032 box12112_26_gram1137_run0_eq (box12112_26_gram1137_run32_eq)

private def box12112_26_gram1137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram1137_run32 0 0 2 8 (-86703359823768) false).map Grid.toRows)
private def box12112_26_gram1137_left : Option (Grid 12) := box12112_26_gram1137_leftRows.map Grid.ofRows
private theorem box12112_26_gram1137_left_eq : splitChild? row12112Orientation.signs box12112_26_gram1137_run32 0 0 2 8 (-86703359823768) false = box12112_26_gram1137_left := by decide +kernel

private def box12112_26_gram1137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram1137_run32 0 0 2 8 (-86703359823768) true).map Grid.toRows)
private def box12112_26_gram1137_right : Option (Grid 12) := box12112_26_gram1137_rightRows.map Grid.ofRows
private theorem box12112_26_gram1137_right_eq : splitChild? row12112Orientation.signs box12112_26_gram1137_run32 0 0 2 8 (-86703359823768) true = box12112_26_gram1137_right := by decide +kernel

private def box12112_26_gram1138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram1137_left.bind (run row12112Orientation.signs 32 0xb1a4a154548351838473817374b281b271b2b172b142a1427432a2b172b142b1b271b241b421a194b1729172b14272b1b261b42142966482b172b142b261b42142304296b1a484536482b172a142b2614031b421432142304296b1a48453b172a142b2614031b4216421432142304296b1a4b172a142b2614031b4216421432142304296b1a46482b172a1424031b42143214230429684536482b2614031432142304296b1a484536482b172a142b2614031432142304296b1a4845364824031432142968453648243214230))).map Grid.toRows)
private def box12112_26_gram1138_run0 : Option (Grid 12) := box12112_26_gram1138_run0Rows.map Grid.ofRows
private theorem box12112_26_gram1138_run0_eq : (box12112_26_gram1137_left.bind (run row12112Orientation.signs 32 0xb1a4a154548351838473817374b281b271b2b172b142a1427432a2b172b142b1b271b241b421a194b1729172b14272b1b261b42142966482b172b142b261b42142304296b1a484536482b172a142b2614031b421432142304296b1a48453b172a142b2614031b4216421432142304296b1a4b172a142b2614031b4216421432142304296b1a46482b172a1424031b42143214230429684536482b2614031432142304296b1a484536482b172a142b2614031432142304296b1a4845364824031432142968453648243214230)) = box12112_26_gram1138_run0 := by decide +kernel

private def box12112_26_gram1138_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram1138_run0.bind (run row12112Orientation.signs 32 0xb1a4a154548351838473817374b281b271b2b172b142a1427432a2b172b142b1b271b241b421a194b1729172b14272b1b261b42142966482b172b142b261b42142304296b1a484536482b172a142b2614031b421432142304296b1a48453b172a142b2614031b4216421432142304296b1a4b172a142b2614031b4216421432142304296b1a46482b172a142))).map Grid.toRows)
private def box12112_26_gram1138_run32 : Option (Grid 12) := box12112_26_gram1138_run32Rows.map Grid.ofRows
private theorem box12112_26_gram1138_run32_eq : (box12112_26_gram1138_run0.bind (run row12112Orientation.signs 32 0xb1a4a154548351838473817374b281b271b2b172b142a1427432a2b172b142b1b271b241b421a194b1729172b14272b1b261b42142966482b172b142b261b42142304296b1a484536482b172a142b2614031b421432142304296b1a48453b172a142b2614031b4216421432142304296b1a4b172a142b2614031b4216421432142304296b1a46482b172a142)) = box12112_26_gram1138_run32 := by decide +kernel

private def box12112_26_gram1138_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram1138_run32.bind (run row12112Orientation.signs 32 0xb1a4a154548351838473817374b281b271b2b172b142a1427432a2b172b142b1b271b241b421a194b1729172b14272b1b261b42142966482b172b142b261b42142304296b1a484536482b172))).map Grid.toRows)
private def box12112_26_gram1138_run64 : Option (Grid 12) := box12112_26_gram1138_run64Rows.map Grid.ofRows
private theorem box12112_26_gram1138_run64_eq : (box12112_26_gram1138_run32.bind (run row12112Orientation.signs 32 0xb1a4a154548351838473817374b281b271b2b172b142a1427432a2b172b142b1b271b241b421a194b1729172b14272b1b261b42142966482b172b142b261b42142304296b1a484536482b172)) = box12112_26_gram1138_run64 := by decide +kernel

private def box12112_26_gram1138_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram1138_run64.bind (run row12112Orientation.signs 6 0xb1a4a1545483518384738173))).map Grid.toRows)
private def box12112_26_gram1138_run96 : Option (Grid 12) := box12112_26_gram1138_run96Rows.map Grid.ofRows
private theorem box12112_26_gram1138_run96_eq : (box12112_26_gram1138_run64.bind (run row12112Orientation.signs 6 0xb1a4a1545483518384738173)) = box12112_26_gram1138_run96 := by decide +kernel

private theorem box12112_26_gram1138_run : box12112_26_gram1137_left.bind (run row12112Orientation.signs 102 0xb1a4a154548351838473817374b281b271b2b172b142a1427432a2b172b142b1b271b241b421a194b1729172b14272b1b261b42142966482b172b142b261b42142304296b1a484536482b172a142b2614031b421432142304296b1a48453b172a142b2614031b4216421432142304296b1a4b172a142b2614031b4216421432142304296b1a46482b172a1424031b42143214230429684536482b2614031432142304296b1a484536482b172a142b2614031432142304296b1a4845364824031432142968453648243214230) = box12112_26_gram1138_run96 :=
  run_from_eq row12112Orientation.signs 32 70 0xb1a4a154548351838473817374b281b271b2b172b142a1427432a2b172b142b1b271b241b421a194b1729172b14272b1b261b42142966482b172b142b261b42142304296b1a484536482b172a142b2614031b421432142304296b1a48453b172a142b2614031b4216421432142304296b1a4b172a142b2614031b4216421432142304296b1a46482b172a1424031b42143214230429684536482b2614031432142304296b1a484536482b172a142b2614031432142304296b1a4845364824031432142968453648243214230 box12112_26_gram1138_run0_eq (run_from_eq row12112Orientation.signs 32 38 0xb1a4a154548351838473817374b281b271b2b172b142a1427432a2b172b142b1b271b241b421a194b1729172b14272b1b261b42142966482b172b142b261b42142304296b1a484536482b172a142b2614031b421432142304296b1a48453b172a142b2614031b4216421432142304296b1a4b172a142b2614031b4216421432142304296b1a46482b172a142 box12112_26_gram1138_run32_eq (run_from_eq row12112Orientation.signs 32 6 0xb1a4a154548351838473817374b281b271b2b172b142a1427432a2b172b142b1b271b241b421a194b1729172b14272b1b261b42142966482b172b142b261b42142304296b1a484536482b172 box12112_26_gram1138_run64_eq (box12112_26_gram1138_run96_eq)))

def box12112_26_gram1138 : Tree 12 := .close 102 0xb1a4a154548351838473817374b281b271b2b172b142a1427432a2b172b142b1b271b241b421a194b1729172b14272b1b261b42142966482b172b142b261b42142304296b1a484536482b172a142b2614031b421432142304296b1a48453b172a142b2614031b4216421432142304296b1a4b172a142b2614031b4216421432142304296b1a46482b172a1424031b42143214230429684536482b2614031432142304296b1a484536482b172a142b2614031432142304296b1a4845364824031432142968453648243214230
private theorem box12112_26_gram1138_checked : box12112_26_gram1138.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram1137_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram1138_run (by decide +kernel)

private def box12112_26_gram1139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram1137_right.bind (run row12112Orientation.signs 2 0x21838162))).map Grid.toRows)
private def box12112_26_gram1139_run0 : Option (Grid 12) := box12112_26_gram1139_run0Rows.map Grid.ofRows
private theorem box12112_26_gram1139_run0_eq : (box12112_26_gram1137_right.bind (run row12112Orientation.signs 2 0x21838162)) = box12112_26_gram1139_run0 := by decide +kernel

private theorem box12112_26_gram1139_run : box12112_26_gram1137_right.bind (run row12112Orientation.signs 2 0x21838162) = box12112_26_gram1139_run0 :=
  box12112_26_gram1139_run0_eq

def box12112_26_gram1139 : Tree 12 := .close 2 0x21838162
private theorem box12112_26_gram1139_checked : box12112_26_gram1139.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram1137_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram1139_run (by decide +kernel)

def box12112_26_gram1137 : Tree 12 := .split 52 0xb432b26140314321b387b1a4b8738453b362a142b432b132425143214230b387b873b263b362513251424031432142304031432142304210b387403143214391b120a194b8738673b2637263b063b36293629162927172617621b3877683b863b263726361326032 2 8 (-86703359823768) box12112_26_gram1138 box12112_26_gram1139
private theorem box12112_26_gram1137_checked : box12112_26_gram1137.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram1136_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram1137_run box12112_26_gram1137_left_eq box12112_26_gram1137_right_eq box12112_26_gram1138_checked box12112_26_gram1139_checked

private def box12112_26_gram1140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram1136_right.bind (run row12112Orientation.signs 2 0x83b7b386))).map Grid.toRows)
private def box12112_26_gram1140_run0 : Option (Grid 12) := box12112_26_gram1140_run0Rows.map Grid.ofRows
private theorem box12112_26_gram1140_run0_eq : (box12112_26_gram1136_right.bind (run row12112Orientation.signs 2 0x83b7b386)) = box12112_26_gram1140_run0 := by decide +kernel

private theorem box12112_26_gram1140_run : box12112_26_gram1136_right.bind (run row12112Orientation.signs 2 0x83b7b386) = box12112_26_gram1140_run0 :=
  box12112_26_gram1140_run0_eq

def box12112_26_gram1140 : Tree 12 := .close 2 0x83b7b386
private theorem box12112_26_gram1140_checked : box12112_26_gram1140.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram1136_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram1140_run (by decide +kernel)

def box12112_26_gram1136 : Tree 12 := .split 13 0x2130421032102130321021306120321021303210425372302130 3 6 (161608221497408) box12112_26_gram1137 box12112_26_gram1140
private theorem box12112_26_gram1136_checked : box12112_26_gram1136.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram1122_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram1136_run box12112_26_gram1136_left_eq box12112_26_gram1136_right_eq box12112_26_gram1137_checked box12112_26_gram1140_checked

def box12112_26_gram1122 : Tree 12 := .split 0 0x0 2 3 (91369890962789) box12112_26_gram1123 box12112_26_gram1136
private theorem box12112_26_gram1122_checked : box12112_26_gram1122.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram1100_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram1122_run box12112_26_gram1122_left_eq box12112_26_gram1122_right_eq box12112_26_gram1123_checked box12112_26_gram1136_checked

def box12112_26_gram1100 : Tree 12 := .split 0 0x0 2 8 (-118228779992217) box12112_26_gram1101 box12112_26_gram1122
theorem box12112_26_gram1100_checked : box12112_26_gram1100.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram628_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram1100_run box12112_26_gram1100_left_eq box12112_26_gram1100_right_eq box12112_26_gram1101_checked box12112_26_gram1122_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
