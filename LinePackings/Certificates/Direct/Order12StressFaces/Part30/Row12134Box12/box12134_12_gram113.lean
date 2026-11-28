module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box12.Bounds

/-! # Gram checks for row 12134 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12134_12_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram112_left.bind (run row12134Orientation.signs 1 0xa173))).map Grid.toRows)
private def box12134_12_gram113_run0 : Option (Grid 12) := box12134_12_gram113_run0Rows.map Grid.ofRows
private theorem box12134_12_gram113_run0_eq : (box12134_12_gram112_left.bind (run row12134Orientation.signs 1 0xa173)) = box12134_12_gram113_run0 := by decide +kernel

private theorem box12134_12_gram113_run : box12134_12_gram112_left.bind (run row12134Orientation.signs 1 0xa173) = box12134_12_gram113_run0 :=
  box12134_12_gram113_run0_eq

private def box12134_12_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram113_run0 0 0 9 10 (117589355706549) false).map Grid.toRows)
private def box12134_12_gram113_left : Option (Grid 12) := box12134_12_gram113_leftRows.map Grid.ofRows
private theorem box12134_12_gram113_left_eq : splitChild? row12134Orientation.signs box12134_12_gram113_run0 0 0 9 10 (117589355706549) false = box12134_12_gram113_left := by decide +kernel

private def box12134_12_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram113_run0 0 0 9 10 (117589355706549) true).map Grid.toRows)
private def box12134_12_gram113_right : Option (Grid 12) := box12134_12_gram113_rightRows.map Grid.ofRows
private theorem box12134_12_gram113_right_eq : splitChild? row12134Orientation.signs box12134_12_gram113_run0 0 0 9 10 (117589355706549) true = box12134_12_gram113_right := by decide +kernel

private theorem box12134_12_gram114_run : box12134_12_gram113_left.bind (run row12134Orientation.signs 0 0x0) = box12134_12_gram113_left :=
  run_from_zero row12134Orientation.signs 0 box12134_12_gram113_left

private def box12134_12_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram113_left 0 0 3 9 (163089952817594) false).map Grid.toRows)
private def box12134_12_gram114_left : Option (Grid 12) := box12134_12_gram114_leftRows.map Grid.ofRows
private theorem box12134_12_gram114_left_eq : splitChild? row12134Orientation.signs box12134_12_gram113_left 0 0 3 9 (163089952817594) false = box12134_12_gram114_left := by decide +kernel

private def box12134_12_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram113_left 0 0 3 9 (163089952817594) true).map Grid.toRows)
private def box12134_12_gram114_right : Option (Grid 12) := box12134_12_gram114_rightRows.map Grid.ofRows
private theorem box12134_12_gram114_right_eq : splitChild? row12134Orientation.signs box12134_12_gram113_left 0 0 3 9 (163089952817594) true = box12134_12_gram114_right := by decide +kernel

private def box12134_12_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram114_left.bind (run row12134Orientation.signs 1 0x8193))).map Grid.toRows)
private def box12134_12_gram115_run0 : Option (Grid 12) := box12134_12_gram115_run0Rows.map Grid.ofRows
private theorem box12134_12_gram115_run0_eq : (box12134_12_gram114_left.bind (run row12134Orientation.signs 1 0x8193)) = box12134_12_gram115_run0 := by decide +kernel

private theorem box12134_12_gram115_run : box12134_12_gram114_left.bind (run row12134Orientation.signs 1 0x8193) = box12134_12_gram115_run0 :=
  box12134_12_gram115_run0_eq

private def box12134_12_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram115_run0 0 0 3 10 (-163089952817595) false).map Grid.toRows)
private def box12134_12_gram115_left : Option (Grid 12) := box12134_12_gram115_leftRows.map Grid.ofRows
private theorem box12134_12_gram115_left_eq : splitChild? row12134Orientation.signs box12134_12_gram115_run0 0 0 3 10 (-163089952817595) false = box12134_12_gram115_left := by decide +kernel

private def box12134_12_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram115_run0 0 0 3 10 (-163089952817595) true).map Grid.toRows)
private def box12134_12_gram115_right : Option (Grid 12) := box12134_12_gram115_rightRows.map Grid.ofRows
private theorem box12134_12_gram115_right_eq : splitChild? row12134Orientation.signs box12134_12_gram115_run0 0 0 3 10 (-163089952817595) true = box12134_12_gram115_right := by decide +kernel

private def box12134_12_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram115_left.bind (run row12134Orientation.signs 22 0x40314370431040877084807440738743847140317084817484938173874343a1403187a38493a873a17343a1))).map Grid.toRows)
private def box12134_12_gram116_run0 : Option (Grid 12) := box12134_12_gram116_run0Rows.map Grid.ofRows
private theorem box12134_12_gram116_run0_eq : (box12134_12_gram115_left.bind (run row12134Orientation.signs 22 0x40314370431040877084807440738743847140317084817484938173874343a1403187a38493a873a17343a1)) = box12134_12_gram116_run0 := by decide +kernel

private theorem box12134_12_gram116_run : box12134_12_gram115_left.bind (run row12134Orientation.signs 22 0x40314370431040877084807440738743847140317084817484938173874343a1403187a38493a873a17343a1) = box12134_12_gram116_run0 :=
  box12134_12_gram116_run0_eq

def box12134_12_gram116 : Tree 12 := .close 22 0x40314370431040877084807440738743847140317084817484938173874343a1403187a38493a873a17343a1
private theorem box12134_12_gram116_checked : box12134_12_gram116.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram115_left = true :=
  Tree.checkToFrom_close_eq box12134_12_gram116_run (by decide +kernel)

private theorem box12134_12_gram117_run : box12134_12_gram115_right.bind (run row12134Orientation.signs 0 0x0) = box12134_12_gram115_right :=
  run_from_zero row12134Orientation.signs 0 box12134_12_gram115_right

private def box12134_12_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram115_right 0 0 9 10 (72088758595503) false).map Grid.toRows)
private def box12134_12_gram117_left : Option (Grid 12) := box12134_12_gram117_leftRows.map Grid.ofRows
private theorem box12134_12_gram117_left_eq : splitChild? row12134Orientation.signs box12134_12_gram115_right 0 0 9 10 (72088758595503) false = box12134_12_gram117_left := by decide +kernel

private def box12134_12_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram115_right 0 0 9 10 (72088758595503) true).map Grid.toRows)
private def box12134_12_gram117_right : Option (Grid 12) := box12134_12_gram117_rightRows.map Grid.ofRows
private theorem box12134_12_gram117_right_eq : splitChild? row12134Orientation.signs box12134_12_gram115_right 0 0 9 10 (72088758595503) true = box12134_12_gram117_right := by decide +kernel

private def box12134_12_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram117_left.bind (run row12134Orientation.signs 11 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9))).map Grid.toRows)
private def box12134_12_gram118_run0 : Option (Grid 12) := box12134_12_gram118_run0Rows.map Grid.ofRows
private theorem box12134_12_gram118_run0_eq : (box12134_12_gram117_left.bind (run row12134Orientation.signs 11 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9)) = box12134_12_gram118_run0 := by decide +kernel

private theorem box12134_12_gram118_run : box12134_12_gram117_left.bind (run row12134Orientation.signs 11 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9) = box12134_12_gram118_run0 :=
  box12134_12_gram118_run0_eq

def box12134_12_gram118 : Tree 12 := .close 11 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9
private theorem box12134_12_gram118_checked : box12134_12_gram118.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram117_left = true :=
  Tree.checkToFrom_close_eq box12134_12_gram118_run (by decide +kernel)

private theorem box12134_12_gram119_run : box12134_12_gram117_right.bind (run row12134Orientation.signs 0 0x0) = box12134_12_gram117_right :=
  run_from_zero row12134Orientation.signs 0 box12134_12_gram117_right

private def box12134_12_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram117_right 0 0 3 10 (-140339654262072) false).map Grid.toRows)
private def box12134_12_gram119_left : Option (Grid 12) := box12134_12_gram119_leftRows.map Grid.ofRows
private theorem box12134_12_gram119_left_eq : splitChild? row12134Orientation.signs box12134_12_gram117_right 0 0 3 10 (-140339654262072) false = box12134_12_gram119_left := by decide +kernel

private def box12134_12_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram117_right 0 0 3 10 (-140339654262072) true).map Grid.toRows)
private def box12134_12_gram119_right : Option (Grid 12) := box12134_12_gram119_rightRows.map Grid.ofRows
private theorem box12134_12_gram119_right_eq : splitChild? row12134Orientation.signs box12134_12_gram117_right 0 0 3 10 (-140339654262072) true = box12134_12_gram119_right := by decide +kernel

private def box12134_12_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram119_left.bind (run row12134Orientation.signs 6 0x91838173403143a787a3a893))).map Grid.toRows)
private def box12134_12_gram120_run0 : Option (Grid 12) := box12134_12_gram120_run0Rows.map Grid.ofRows
private theorem box12134_12_gram120_run0_eq : (box12134_12_gram119_left.bind (run row12134Orientation.signs 6 0x91838173403143a787a3a893)) = box12134_12_gram120_run0 := by decide +kernel

private theorem box12134_12_gram120_run : box12134_12_gram119_left.bind (run row12134Orientation.signs 6 0x91838173403143a787a3a893) = box12134_12_gram120_run0 :=
  box12134_12_gram120_run0_eq

private def box12134_12_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram120_run0 0 0 9 10 (94839057151026) false).map Grid.toRows)
private def box12134_12_gram120_left : Option (Grid 12) := box12134_12_gram120_leftRows.map Grid.ofRows
private theorem box12134_12_gram120_left_eq : splitChild? row12134Orientation.signs box12134_12_gram120_run0 0 0 9 10 (94839057151026) false = box12134_12_gram120_left := by decide +kernel

private def box12134_12_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram120_run0 0 0 9 10 (94839057151026) true).map Grid.toRows)
private def box12134_12_gram120_right : Option (Grid 12) := box12134_12_gram120_rightRows.map Grid.ofRows
private theorem box12134_12_gram120_right_eq : splitChild? row12134Orientation.signs box12134_12_gram120_run0 0 0 9 10 (94839057151026) true = box12134_12_gram120_right := by decide +kernel

private def box12134_12_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram120_left.bind (run row12134Orientation.signs 2 0x974197a4))).map Grid.toRows)
private def box12134_12_gram121_run0 : Option (Grid 12) := box12134_12_gram121_run0Rows.map Grid.ofRows
private theorem box12134_12_gram121_run0_eq : (box12134_12_gram120_left.bind (run row12134Orientation.signs 2 0x974197a4)) = box12134_12_gram121_run0 := by decide +kernel

private theorem box12134_12_gram121_run : box12134_12_gram120_left.bind (run row12134Orientation.signs 2 0x974197a4) = box12134_12_gram121_run0 :=
  box12134_12_gram121_run0_eq

private def box12134_12_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram121_run0 0 0 3 9 (140339654262071) false).map Grid.toRows)
private def box12134_12_gram121_left : Option (Grid 12) := box12134_12_gram121_leftRows.map Grid.ofRows
private theorem box12134_12_gram121_left_eq : splitChild? row12134Orientation.signs box12134_12_gram121_run0 0 0 3 9 (140339654262071) false = box12134_12_gram121_left := by decide +kernel

private def box12134_12_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram121_run0 0 0 3 9 (140339654262071) true).map Grid.toRows)
private def box12134_12_gram121_right : Option (Grid 12) := box12134_12_gram121_rightRows.map Grid.ofRows
private theorem box12134_12_gram121_right_eq : splitChild? row12134Orientation.signs box12134_12_gram121_run0 0 0 3 9 (140339654262071) true = box12134_12_gram121_right := by decide +kernel

private def box12134_12_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram121_left.bind (run row12134Orientation.signs 9 0x819791879174817487a3a893849381939783))).map Grid.toRows)
private def box12134_12_gram122_run0 : Option (Grid 12) := box12134_12_gram122_run0Rows.map Grid.ofRows
private theorem box12134_12_gram122_run0_eq : (box12134_12_gram121_left.bind (run row12134Orientation.signs 9 0x819791879174817487a3a893849381939783)) = box12134_12_gram122_run0 := by decide +kernel

private theorem box12134_12_gram122_run : box12134_12_gram121_left.bind (run row12134Orientation.signs 9 0x819791879174817487a3a893849381939783) = box12134_12_gram122_run0 :=
  box12134_12_gram122_run0_eq

def box12134_12_gram122 : Tree 12 := .close 9 0x819791879174817487a3a893849381939783
private theorem box12134_12_gram122_checked : box12134_12_gram122.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram121_left = true :=
  Tree.checkToFrom_close_eq box12134_12_gram122_run (by decide +kernel)

private def box12134_12_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram121_right.bind (run row12134Orientation.signs 6 0x8741817487a3a89384938193))).map Grid.toRows)
private def box12134_12_gram123_run0 : Option (Grid 12) := box12134_12_gram123_run0Rows.map Grid.ofRows
private theorem box12134_12_gram123_run0_eq : (box12134_12_gram121_right.bind (run row12134Orientation.signs 6 0x8741817487a3a89384938193)) = box12134_12_gram123_run0 := by decide +kernel

private theorem box12134_12_gram123_run : box12134_12_gram121_right.bind (run row12134Orientation.signs 6 0x8741817487a3a89384938193) = box12134_12_gram123_run0 :=
  box12134_12_gram123_run0_eq

def box12134_12_gram123 : Tree 12 := .close 6 0x8741817487a3a89384938193
private theorem box12134_12_gram123_checked : box12134_12_gram123.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram121_right = true :=
  Tree.checkToFrom_close_eq box12134_12_gram123_run (by decide +kernel)

def box12134_12_gram121 : Tree 12 := .split 2 0x974197a4 3 9 (140339654262071) box12134_12_gram122 box12134_12_gram123
private theorem box12134_12_gram121_checked : box12134_12_gram121.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram120_left = true :=
  Tree.checkToFrom_split_eq box12134_12_gram121_run box12134_12_gram121_left_eq box12134_12_gram121_right_eq box12134_12_gram122_checked box12134_12_gram123_checked

private def box12134_12_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram120_right.bind (run row12134Orientation.signs 12 0x97ba87a3a890a09490a3a0737083a093903187a391a3a893))).map Grid.toRows)
private def box12134_12_gram124_run0 : Option (Grid 12) := box12134_12_gram124_run0Rows.map Grid.ofRows
private theorem box12134_12_gram124_run0_eq : (box12134_12_gram120_right.bind (run row12134Orientation.signs 12 0x97ba87a3a890a09490a3a0737083a093903187a391a3a893)) = box12134_12_gram124_run0 := by decide +kernel

private theorem box12134_12_gram124_run : box12134_12_gram120_right.bind (run row12134Orientation.signs 12 0x97ba87a3a890a09490a3a0737083a093903187a391a3a893) = box12134_12_gram124_run0 :=
  box12134_12_gram124_run0_eq

private def box12134_12_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram124_run0 0 0 3 9 (140339654262071) false).map Grid.toRows)
private def box12134_12_gram124_left : Option (Grid 12) := box12134_12_gram124_leftRows.map Grid.ofRows
private theorem box12134_12_gram124_left_eq : splitChild? row12134Orientation.signs box12134_12_gram124_run0 0 0 3 9 (140339654262071) false = box12134_12_gram124_left := by decide +kernel

private def box12134_12_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram124_run0 0 0 3 9 (140339654262071) true).map Grid.toRows)
private def box12134_12_gram124_right : Option (Grid 12) := box12134_12_gram124_rightRows.map Grid.ofRows
private theorem box12134_12_gram124_right_eq : splitChild? row12134Orientation.signs box12134_12_gram124_run0 0 0 3 9 (140339654262071) true = box12134_12_gram124_right := by decide +kernel

private def box12134_12_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram124_left.bind (run row12134Orientation.signs 10 0x87417194817487a3a89384938193978391838173))).map Grid.toRows)
private def box12134_12_gram125_run0 : Option (Grid 12) := box12134_12_gram125_run0Rows.map Grid.ofRows
private theorem box12134_12_gram125_run0_eq : (box12134_12_gram124_left.bind (run row12134Orientation.signs 10 0x87417194817487a3a89384938193978391838173)) = box12134_12_gram125_run0 := by decide +kernel

private theorem box12134_12_gram125_run : box12134_12_gram124_left.bind (run row12134Orientation.signs 10 0x87417194817487a3a89384938193978391838173) = box12134_12_gram125_run0 :=
  box12134_12_gram125_run0_eq

def box12134_12_gram125 : Tree 12 := .close 10 0x87417194817487a3a89384938193978391838173
private theorem box12134_12_gram125_checked : box12134_12_gram125.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram124_left = true :=
  Tree.checkToFrom_close_eq box12134_12_gram125_run (by decide +kernel)

private def box12134_12_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram124_right.bind (run row12134Orientation.signs 4 0x8741817484938193))).map Grid.toRows)
private def box12134_12_gram126_run0 : Option (Grid 12) := box12134_12_gram126_run0Rows.map Grid.ofRows
private theorem box12134_12_gram126_run0_eq : (box12134_12_gram124_right.bind (run row12134Orientation.signs 4 0x8741817484938193)) = box12134_12_gram126_run0 := by decide +kernel

private theorem box12134_12_gram126_run : box12134_12_gram124_right.bind (run row12134Orientation.signs 4 0x8741817484938193) = box12134_12_gram126_run0 :=
  box12134_12_gram126_run0_eq

def box12134_12_gram126 : Tree 12 := .close 4 0x8741817484938193
private theorem box12134_12_gram126_checked : box12134_12_gram126.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram124_right = true :=
  Tree.checkToFrom_close_eq box12134_12_gram126_run (by decide +kernel)

def box12134_12_gram124 : Tree 12 := .split 12 0x97ba87a3a890a09490a3a0737083a093903187a391a3a893 3 9 (140339654262071) box12134_12_gram125 box12134_12_gram126
private theorem box12134_12_gram124_checked : box12134_12_gram124.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram120_right = true :=
  Tree.checkToFrom_split_eq box12134_12_gram124_run box12134_12_gram124_left_eq box12134_12_gram124_right_eq box12134_12_gram125_checked box12134_12_gram126_checked

def box12134_12_gram120 : Tree 12 := .split 6 0x91838173403143a787a3a893 9 10 (94839057151026) box12134_12_gram121 box12134_12_gram124
private theorem box12134_12_gram120_checked : box12134_12_gram120.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram119_left = true :=
  Tree.checkToFrom_split_eq box12134_12_gram120_run box12134_12_gram120_left_eq box12134_12_gram120_right_eq box12134_12_gram121_checked box12134_12_gram124_checked

private def box12134_12_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram119_right.bind (run row12134Orientation.signs 2 0x817387a3))).map Grid.toRows)
private def box12134_12_gram127_run0 : Option (Grid 12) := box12134_12_gram127_run0Rows.map Grid.ofRows
private theorem box12134_12_gram127_run0_eq : (box12134_12_gram119_right.bind (run row12134Orientation.signs 2 0x817387a3)) = box12134_12_gram127_run0 := by decide +kernel

private theorem box12134_12_gram127_run : box12134_12_gram119_right.bind (run row12134Orientation.signs 2 0x817387a3) = box12134_12_gram127_run0 :=
  box12134_12_gram127_run0_eq

private def box12134_12_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram127_run0 0 0 9 10 (94839057151026) false).map Grid.toRows)
private def box12134_12_gram127_left : Option (Grid 12) := box12134_12_gram127_leftRows.map Grid.ofRows
private theorem box12134_12_gram127_left_eq : splitChild? row12134Orientation.signs box12134_12_gram127_run0 0 0 9 10 (94839057151026) false = box12134_12_gram127_left := by decide +kernel

private def box12134_12_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram127_run0 0 0 9 10 (94839057151026) true).map Grid.toRows)
private def box12134_12_gram127_right : Option (Grid 12) := box12134_12_gram127_rightRows.map Grid.ofRows
private theorem box12134_12_gram127_right_eq : splitChild? row12134Orientation.signs box12134_12_gram127_run0 0 0 9 10 (94839057151026) true = box12134_12_gram127_right := by decide +kernel

private def box12134_12_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram127_left.bind (run row12134Orientation.signs 1 0x97a4))).map Grid.toRows)
private def box12134_12_gram128_run0 : Option (Grid 12) := box12134_12_gram128_run0Rows.map Grid.ofRows
private theorem box12134_12_gram128_run0_eq : (box12134_12_gram127_left.bind (run row12134Orientation.signs 1 0x97a4)) = box12134_12_gram128_run0 := by decide +kernel

private theorem box12134_12_gram128_run : box12134_12_gram127_left.bind (run row12134Orientation.signs 1 0x97a4) = box12134_12_gram128_run0 :=
  box12134_12_gram128_run0_eq

private def box12134_12_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram128_run0 0 0 3 9 (140339654262071) false).map Grid.toRows)
private def box12134_12_gram128_left : Option (Grid 12) := box12134_12_gram128_leftRows.map Grid.ofRows
private theorem box12134_12_gram128_left_eq : splitChild? row12134Orientation.signs box12134_12_gram128_run0 0 0 3 9 (140339654262071) false = box12134_12_gram128_left := by decide +kernel

private def box12134_12_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram128_run0 0 0 3 9 (140339654262071) true).map Grid.toRows)
private def box12134_12_gram128_right : Option (Grid 12) := box12134_12_gram128_rightRows.map Grid.ofRows
private theorem box12134_12_gram128_right_eq : splitChild? row12134Orientation.signs box12134_12_gram128_run0 0 0 3 9 (140339654262071) true = box12134_12_gram128_right := by decide +kernel

private def box12134_12_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram128_left.bind (run row12134Orientation.signs 11 0x917497a39783874184939183817343a987a3a8938193))).map Grid.toRows)
private def box12134_12_gram129_run0 : Option (Grid 12) := box12134_12_gram129_run0Rows.map Grid.ofRows
private theorem box12134_12_gram129_run0_eq : (box12134_12_gram128_left.bind (run row12134Orientation.signs 11 0x917497a39783874184939183817343a987a3a8938193)) = box12134_12_gram129_run0 := by decide +kernel

private theorem box12134_12_gram129_run : box12134_12_gram128_left.bind (run row12134Orientation.signs 11 0x917497a39783874184939183817343a987a3a8938193) = box12134_12_gram129_run0 :=
  box12134_12_gram129_run0_eq

def box12134_12_gram129 : Tree 12 := .close 11 0x917497a39783874184939183817343a987a3a8938193
private theorem box12134_12_gram129_checked : box12134_12_gram129.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram128_left = true :=
  Tree.checkToFrom_close_eq box12134_12_gram129_run (by decide +kernel)

private def box12134_12_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram128_right.bind (run row12134Orientation.signs 6 0x30414398847187a3a8938193))).map Grid.toRows)
private def box12134_12_gram130_run0 : Option (Grid 12) := box12134_12_gram130_run0Rows.map Grid.ofRows
private theorem box12134_12_gram130_run0_eq : (box12134_12_gram128_right.bind (run row12134Orientation.signs 6 0x30414398847187a3a8938193)) = box12134_12_gram130_run0 := by decide +kernel

private theorem box12134_12_gram130_run : box12134_12_gram128_right.bind (run row12134Orientation.signs 6 0x30414398847187a3a8938193) = box12134_12_gram130_run0 :=
  box12134_12_gram130_run0_eq

def box12134_12_gram130 : Tree 12 := .close 6 0x30414398847187a3a8938193
private theorem box12134_12_gram130_checked : box12134_12_gram130.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram128_right = true :=
  Tree.checkToFrom_close_eq box12134_12_gram130_run (by decide +kernel)

def box12134_12_gram128 : Tree 12 := .split 1 0x97a4 3 9 (140339654262071) box12134_12_gram129 box12134_12_gram130
private theorem box12134_12_gram128_checked : box12134_12_gram128.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram127_left = true :=
  Tree.checkToFrom_split_eq box12134_12_gram128_run box12134_12_gram128_left_eq box12134_12_gram128_right_eq box12134_12_gram129_checked box12134_12_gram130_checked

private def box12134_12_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram127_right.bind (run row12134Orientation.signs 4 0x8173b4a987a3a893))).map Grid.toRows)
private def box12134_12_gram131_run0 : Option (Grid 12) := box12134_12_gram131_run0Rows.map Grid.ofRows
private theorem box12134_12_gram131_run0_eq : (box12134_12_gram127_right.bind (run row12134Orientation.signs 4 0x8173b4a987a3a893)) = box12134_12_gram131_run0 := by decide +kernel

private theorem box12134_12_gram131_run : box12134_12_gram127_right.bind (run row12134Orientation.signs 4 0x8173b4a987a3a893) = box12134_12_gram131_run0 :=
  box12134_12_gram131_run0_eq

private def box12134_12_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram131_run0 0 0 3 9 (140339654262071) false).map Grid.toRows)
private def box12134_12_gram131_left : Option (Grid 12) := box12134_12_gram131_leftRows.map Grid.ofRows
private theorem box12134_12_gram131_left_eq : splitChild? row12134Orientation.signs box12134_12_gram131_run0 0 0 3 9 (140339654262071) false = box12134_12_gram131_left := by decide +kernel

private def box12134_12_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram131_run0 0 0 3 9 (140339654262071) true).map Grid.toRows)
private def box12134_12_gram131_right : Option (Grid 12) := box12134_12_gram131_rightRows.map Grid.ofRows
private theorem box12134_12_gram131_right_eq : splitChild? row12134Orientation.signs box12134_12_gram131_run0 0 0 3 9 (140339654262071) true = box12134_12_gram131_right := by decide +kernel

private def box12134_12_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram131_left.bind (run row12134Orientation.signs 14 0x97839741874197bab794849397839183817397ba43a987a3a8938193))).map Grid.toRows)
private def box12134_12_gram132_run0 : Option (Grid 12) := box12134_12_gram132_run0Rows.map Grid.ofRows
private theorem box12134_12_gram132_run0_eq : (box12134_12_gram131_left.bind (run row12134Orientation.signs 14 0x97839741874197bab794849397839183817397ba43a987a3a8938193)) = box12134_12_gram132_run0 := by decide +kernel

private theorem box12134_12_gram132_run : box12134_12_gram131_left.bind (run row12134Orientation.signs 14 0x97839741874197bab794849397839183817397ba43a987a3a8938193) = box12134_12_gram132_run0 :=
  box12134_12_gram132_run0_eq

def box12134_12_gram132 : Tree 12 := .close 14 0x97839741874197bab794849397839183817397ba43a987a3a8938193
private theorem box12134_12_gram132_checked : box12134_12_gram132.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram131_left = true :=
  Tree.checkToFrom_close_eq box12134_12_gram132_run (by decide +kernel)

private def box12134_12_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram131_right.bind (run row12134Orientation.signs 8 0x817484938173847143a987a3a8938193))).map Grid.toRows)
private def box12134_12_gram133_run0 : Option (Grid 12) := box12134_12_gram133_run0Rows.map Grid.ofRows
private theorem box12134_12_gram133_run0_eq : (box12134_12_gram131_right.bind (run row12134Orientation.signs 8 0x817484938173847143a987a3a8938193)) = box12134_12_gram133_run0 := by decide +kernel

private theorem box12134_12_gram133_run : box12134_12_gram131_right.bind (run row12134Orientation.signs 8 0x817484938173847143a987a3a8938193) = box12134_12_gram133_run0 :=
  box12134_12_gram133_run0_eq

def box12134_12_gram133 : Tree 12 := .close 8 0x817484938173847143a987a3a8938193
private theorem box12134_12_gram133_checked : box12134_12_gram133.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram131_right = true :=
  Tree.checkToFrom_close_eq box12134_12_gram133_run (by decide +kernel)

def box12134_12_gram131 : Tree 12 := .split 4 0x8173b4a987a3a893 3 9 (140339654262071) box12134_12_gram132 box12134_12_gram133
private theorem box12134_12_gram131_checked : box12134_12_gram131.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram127_right = true :=
  Tree.checkToFrom_split_eq box12134_12_gram131_run box12134_12_gram131_left_eq box12134_12_gram131_right_eq box12134_12_gram132_checked box12134_12_gram133_checked

def box12134_12_gram127 : Tree 12 := .split 2 0x817387a3 9 10 (94839057151026) box12134_12_gram128 box12134_12_gram131
private theorem box12134_12_gram127_checked : box12134_12_gram127.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram119_right = true :=
  Tree.checkToFrom_split_eq box12134_12_gram127_run box12134_12_gram127_left_eq box12134_12_gram127_right_eq box12134_12_gram128_checked box12134_12_gram131_checked

def box12134_12_gram119 : Tree 12 := .split 0 0x0 3 10 (-140339654262072) box12134_12_gram120 box12134_12_gram127
private theorem box12134_12_gram119_checked : box12134_12_gram119.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram117_right = true :=
  Tree.checkToFrom_split_eq box12134_12_gram119_run box12134_12_gram119_left_eq box12134_12_gram119_right_eq box12134_12_gram120_checked box12134_12_gram127_checked

def box12134_12_gram117 : Tree 12 := .split 0 0x0 9 10 (72088758595503) box12134_12_gram118 box12134_12_gram119
private theorem box12134_12_gram117_checked : box12134_12_gram117.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram115_right = true :=
  Tree.checkToFrom_split_eq box12134_12_gram117_run box12134_12_gram117_left_eq box12134_12_gram117_right_eq box12134_12_gram118_checked box12134_12_gram119_checked

def box12134_12_gram115 : Tree 12 := .split 1 0x8193 3 10 (-163089952817595) box12134_12_gram116 box12134_12_gram117
private theorem box12134_12_gram115_checked : box12134_12_gram115.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram114_left = true :=
  Tree.checkToFrom_split_eq box12134_12_gram115_run box12134_12_gram115_left_eq box12134_12_gram115_right_eq box12134_12_gram116_checked box12134_12_gram117_checked

private theorem box12134_12_gram134_run : box12134_12_gram114_right.bind (run row12134Orientation.signs 0 0x0) = box12134_12_gram114_right :=
  run_from_zero row12134Orientation.signs 0 box12134_12_gram114_right

private def box12134_12_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram114_right 0 0 3 10 (-163089952817595) false).map Grid.toRows)
private def box12134_12_gram134_left : Option (Grid 12) := box12134_12_gram134_leftRows.map Grid.ofRows
private theorem box12134_12_gram134_left_eq : splitChild? row12134Orientation.signs box12134_12_gram114_right 0 0 3 10 (-163089952817595) false = box12134_12_gram134_left := by decide +kernel

private def box12134_12_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram114_right 0 0 3 10 (-163089952817595) true).map Grid.toRows)
private def box12134_12_gram134_right : Option (Grid 12) := box12134_12_gram134_rightRows.map Grid.ofRows
private theorem box12134_12_gram134_right_eq : splitChild? row12134Orientation.signs box12134_12_gram114_right 0 0 3 10 (-163089952817595) true = box12134_12_gram134_right := by decide +kernel

private def box12134_12_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram134_left.bind (run row12134Orientation.signs 14 0x874184908173874384319031403143a787a391a38193a873914343a1))).map Grid.toRows)
private def box12134_12_gram135_run0 : Option (Grid 12) := box12134_12_gram135_run0Rows.map Grid.ofRows
private theorem box12134_12_gram135_run0_eq : (box12134_12_gram134_left.bind (run row12134Orientation.signs 14 0x874184908173874384319031403143a787a391a38193a873914343a1)) = box12134_12_gram135_run0 := by decide +kernel

private theorem box12134_12_gram135_run : box12134_12_gram134_left.bind (run row12134Orientation.signs 14 0x874184908173874384319031403143a787a391a38193a873914343a1) = box12134_12_gram135_run0 :=
  box12134_12_gram135_run0_eq

def box12134_12_gram135 : Tree 12 := .close 14 0x874184908173874384319031403143a787a391a38193a873914343a1
private theorem box12134_12_gram135_checked : box12134_12_gram135.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram134_left = true :=
  Tree.checkToFrom_close_eq box12134_12_gram135_run (by decide +kernel)

private theorem box12134_12_gram136_run : box12134_12_gram134_right.bind (run row12134Orientation.signs 0 0x0) = box12134_12_gram134_right :=
  run_from_zero row12134Orientation.signs 0 box12134_12_gram134_right

private def box12134_12_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram134_right 0 0 9 10 (72088758595503) false).map Grid.toRows)
private def box12134_12_gram136_left : Option (Grid 12) := box12134_12_gram136_leftRows.map Grid.ofRows
private theorem box12134_12_gram136_left_eq : splitChild? row12134Orientation.signs box12134_12_gram134_right 0 0 9 10 (72088758595503) false = box12134_12_gram136_left := by decide +kernel

private def box12134_12_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram134_right 0 0 9 10 (72088758595503) true).map Grid.toRows)
private def box12134_12_gram136_right : Option (Grid 12) := box12134_12_gram136_rightRows.map Grid.ofRows
private theorem box12134_12_gram136_right_eq : splitChild? row12134Orientation.signs box12134_12_gram134_right 0 0 9 10 (72088758595503) true = box12134_12_gram136_right := by decide +kernel

private def box12134_12_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram136_left.bind (run row12134Orientation.signs 11 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9))).map Grid.toRows)
private def box12134_12_gram137_run0 : Option (Grid 12) := box12134_12_gram137_run0Rows.map Grid.ofRows
private theorem box12134_12_gram137_run0_eq : (box12134_12_gram136_left.bind (run row12134Orientation.signs 11 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9)) = box12134_12_gram137_run0 := by decide +kernel

private theorem box12134_12_gram137_run : box12134_12_gram136_left.bind (run row12134Orientation.signs 11 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9) = box12134_12_gram137_run0 :=
  box12134_12_gram137_run0_eq

def box12134_12_gram137 : Tree 12 := .close 11 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9
private theorem box12134_12_gram137_checked : box12134_12_gram137.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram136_left = true :=
  Tree.checkToFrom_close_eq box12134_12_gram137_run (by decide +kernel)

private def box12134_12_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram136_right.bind (run row12134Orientation.signs 1 0x91a3))).map Grid.toRows)
private def box12134_12_gram138_run0 : Option (Grid 12) := box12134_12_gram138_run0Rows.map Grid.ofRows
private theorem box12134_12_gram138_run0_eq : (box12134_12_gram136_right.bind (run row12134Orientation.signs 1 0x91a3)) = box12134_12_gram138_run0 := by decide +kernel

private theorem box12134_12_gram138_run : box12134_12_gram136_right.bind (run row12134Orientation.signs 1 0x91a3) = box12134_12_gram138_run0 :=
  box12134_12_gram138_run0_eq

private def box12134_12_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram138_run0 0 0 3 9 (185840251373117) false).map Grid.toRows)
private def box12134_12_gram138_left : Option (Grid 12) := box12134_12_gram138_leftRows.map Grid.ofRows
private theorem box12134_12_gram138_left_eq : splitChild? row12134Orientation.signs box12134_12_gram138_run0 0 0 3 9 (185840251373117) false = box12134_12_gram138_left := by decide +kernel

private def box12134_12_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram138_run0 0 0 3 9 (185840251373117) true).map Grid.toRows)
private def box12134_12_gram138_right : Option (Grid 12) := box12134_12_gram138_rightRows.map Grid.ofRows
private theorem box12134_12_gram138_right_eq : splitChild? row12134Orientation.signs box12134_12_gram138_run0 0 0 3 9 (185840251373117) true = box12134_12_gram138_right := by decide +kernel

private def box12134_12_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram138_left.bind (run row12134Orientation.signs 7 0xa04343988471817387a3a8938193))).map Grid.toRows)
private def box12134_12_gram139_run0 : Option (Grid 12) := box12134_12_gram139_run0Rows.map Grid.ofRows
private theorem box12134_12_gram139_run0_eq : (box12134_12_gram138_left.bind (run row12134Orientation.signs 7 0xa04343988471817387a3a8938193)) = box12134_12_gram139_run0 := by decide +kernel

private theorem box12134_12_gram139_run : box12134_12_gram138_left.bind (run row12134Orientation.signs 7 0xa04343988471817387a3a8938193) = box12134_12_gram139_run0 :=
  box12134_12_gram139_run0_eq

def box12134_12_gram139 : Tree 12 := .close 7 0xa04343988471817387a3a8938193
private theorem box12134_12_gram139_checked : box12134_12_gram139.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram138_left = true :=
  Tree.checkToFrom_close_eq box12134_12_gram139_run (by decide +kernel)

private def box12134_12_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram138_right.bind (run row12134Orientation.signs 12 0x819781949174978384719741873187a391a3a89381939783))).map Grid.toRows)
private def box12134_12_gram140_run0 : Option (Grid 12) := box12134_12_gram140_run0Rows.map Grid.ofRows
private theorem box12134_12_gram140_run0_eq : (box12134_12_gram138_right.bind (run row12134Orientation.signs 12 0x819781949174978384719741873187a391a3a89381939783)) = box12134_12_gram140_run0 := by decide +kernel

private theorem box12134_12_gram140_run : box12134_12_gram138_right.bind (run row12134Orientation.signs 12 0x819781949174978384719741873187a391a3a89381939783) = box12134_12_gram140_run0 :=
  box12134_12_gram140_run0_eq

def box12134_12_gram140 : Tree 12 := .close 12 0x819781949174978384719741873187a391a3a89381939783
private theorem box12134_12_gram140_checked : box12134_12_gram140.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram138_right = true :=
  Tree.checkToFrom_close_eq box12134_12_gram140_run (by decide +kernel)

def box12134_12_gram138 : Tree 12 := .split 1 0x91a3 3 9 (185840251373117) box12134_12_gram139 box12134_12_gram140
private theorem box12134_12_gram138_checked : box12134_12_gram138.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram136_right = true :=
  Tree.checkToFrom_split_eq box12134_12_gram138_run box12134_12_gram138_left_eq box12134_12_gram138_right_eq box12134_12_gram139_checked box12134_12_gram140_checked

def box12134_12_gram136 : Tree 12 := .split 0 0x0 9 10 (72088758595503) box12134_12_gram137 box12134_12_gram138
private theorem box12134_12_gram136_checked : box12134_12_gram136.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram134_right = true :=
  Tree.checkToFrom_split_eq box12134_12_gram136_run box12134_12_gram136_left_eq box12134_12_gram136_right_eq box12134_12_gram137_checked box12134_12_gram138_checked

def box12134_12_gram134 : Tree 12 := .split 0 0x0 3 10 (-163089952817595) box12134_12_gram135 box12134_12_gram136
private theorem box12134_12_gram134_checked : box12134_12_gram134.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram114_right = true :=
  Tree.checkToFrom_split_eq box12134_12_gram134_run box12134_12_gram134_left_eq box12134_12_gram134_right_eq box12134_12_gram135_checked box12134_12_gram136_checked

def box12134_12_gram114 : Tree 12 := .split 0 0x0 3 9 (163089952817594) box12134_12_gram115 box12134_12_gram134
private theorem box12134_12_gram114_checked : box12134_12_gram114.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram113_left = true :=
  Tree.checkToFrom_split_eq box12134_12_gram114_run box12134_12_gram114_left_eq box12134_12_gram114_right_eq box12134_12_gram115_checked box12134_12_gram134_checked

private def box12134_12_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram113_right.bind (run row12134Orientation.signs 5 0x95ba53a991a4a894a394))).map Grid.toRows)
private def box12134_12_gram141_run0 : Option (Grid 12) := box12134_12_gram141_run0Rows.map Grid.ofRows
private theorem box12134_12_gram141_run0_eq : (box12134_12_gram113_right.bind (run row12134Orientation.signs 5 0x95ba53a991a4a894a394)) = box12134_12_gram141_run0 := by decide +kernel

private theorem box12134_12_gram141_run : box12134_12_gram113_right.bind (run row12134Orientation.signs 5 0x95ba53a991a4a894a394) = box12134_12_gram141_run0 :=
  box12134_12_gram141_run0_eq

private def box12134_12_gram141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram141_run0 0 0 3 9 (163089952817594) false).map Grid.toRows)
private def box12134_12_gram141_left : Option (Grid 12) := box12134_12_gram141_leftRows.map Grid.ofRows
private theorem box12134_12_gram141_left_eq : splitChild? row12134Orientation.signs box12134_12_gram141_run0 0 0 3 9 (163089952817594) false = box12134_12_gram141_left := by decide +kernel

private def box12134_12_gram141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram141_run0 0 0 3 9 (163089952817594) true).map Grid.toRows)
private def box12134_12_gram141_right : Option (Grid 12) := box12134_12_gram141_rightRows.map Grid.ofRows
private theorem box12134_12_gram141_right_eq : splitChild? row12134Orientation.signs box12134_12_gram141_run0 0 0 3 9 (163089952817594) true = box12134_12_gram141_right := by decide +kernel

private def box12134_12_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram141_left.bind (run row12134Orientation.signs 2 0xa3948193))).map Grid.toRows)
private def box12134_12_gram142_run0 : Option (Grid 12) := box12134_12_gram142_run0Rows.map Grid.ofRows
private theorem box12134_12_gram142_run0_eq : (box12134_12_gram141_left.bind (run row12134Orientation.signs 2 0xa3948193)) = box12134_12_gram142_run0 := by decide +kernel

private theorem box12134_12_gram142_run : box12134_12_gram141_left.bind (run row12134Orientation.signs 2 0xa3948193) = box12134_12_gram142_run0 :=
  box12134_12_gram142_run0_eq

private def box12134_12_gram142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram142_run0 0 0 9 10 (163089952817594) false).map Grid.toRows)
private def box12134_12_gram142_left : Option (Grid 12) := box12134_12_gram142_leftRows.map Grid.ofRows
private theorem box12134_12_gram142_left_eq : splitChild? row12134Orientation.signs box12134_12_gram142_run0 0 0 9 10 (163089952817594) false = box12134_12_gram142_left := by decide +kernel

private def box12134_12_gram142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram142_run0 0 0 9 10 (163089952817594) true).map Grid.toRows)
private def box12134_12_gram142_right : Option (Grid 12) := box12134_12_gram142_rightRows.map Grid.ofRows
private theorem box12134_12_gram142_right_eq : splitChild? row12134Orientation.signs box12134_12_gram142_run0 0 0 9 10 (163089952817594) true = box12134_12_gram142_right := by decide +kernel

private def box12134_12_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram142_left.bind (run row12134Orientation.signs 2 0x97bab4a9))).map Grid.toRows)
private def box12134_12_gram143_run0 : Option (Grid 12) := box12134_12_gram143_run0Rows.map Grid.ofRows
private theorem box12134_12_gram143_run0_eq : (box12134_12_gram142_left.bind (run row12134Orientation.signs 2 0x97bab4a9)) = box12134_12_gram143_run0 := by decide +kernel

private theorem box12134_12_gram143_run : box12134_12_gram142_left.bind (run row12134Orientation.signs 2 0x97bab4a9) = box12134_12_gram143_run0 :=
  box12134_12_gram143_run0_eq

private def box12134_12_gram143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram143_run0 0 0 3 10 (-156274460642183) false).map Grid.toRows)
private def box12134_12_gram143_left : Option (Grid 12) := box12134_12_gram143_leftRows.map Grid.ofRows
private theorem box12134_12_gram143_left_eq : splitChild? row12134Orientation.signs box12134_12_gram143_run0 0 0 3 10 (-156274460642183) false = box12134_12_gram143_left := by decide +kernel

private def box12134_12_gram143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram143_run0 0 0 3 10 (-156274460642183) true).map Grid.toRows)
private def box12134_12_gram143_right : Option (Grid 12) := box12134_12_gram143_rightRows.map Grid.ofRows
private theorem box12134_12_gram143_right_eq : splitChild? row12134Orientation.signs box12134_12_gram143_run0 0 0 3 10 (-156274460642183) true = box12134_12_gram143_right := by decide +kernel

private def box12134_12_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram143_left.bind (run row12134Orientation.signs 9 0xb7a1b751b1a951a95198b194a19475a391a3))).map Grid.toRows)
private def box12134_12_gram144_run0 : Option (Grid 12) := box12134_12_gram144_run0Rows.map Grid.ofRows
private theorem box12134_12_gram144_run0_eq : (box12134_12_gram143_left.bind (run row12134Orientation.signs 9 0xb7a1b751b1a951a95198b194a19475a391a3)) = box12134_12_gram144_run0 := by decide +kernel

private theorem box12134_12_gram144_run : box12134_12_gram143_left.bind (run row12134Orientation.signs 9 0xb7a1b751b1a951a95198b194a19475a391a3) = box12134_12_gram144_run0 :=
  box12134_12_gram144_run0_eq

def box12134_12_gram144 : Tree 12 := .close 9 0xb7a1b751b1a951a95198b194a19475a391a3
private theorem box12134_12_gram144_checked : box12134_12_gram144.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram143_left = true :=
  Tree.checkToFrom_close_eq box12134_12_gram144_run (by decide +kernel)

private def box12134_12_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram143_right.bind (run row12134Orientation.signs 32 0x947197417194917497839183817387a1a871a890a19491838173a073a0819031a19487a3918370838173a871a89087a390a3a073a871a890a19490a3a093918370838173a0737081903187a391a3))).map Grid.toRows)
private def box12134_12_gram145_run0 : Option (Grid 12) := box12134_12_gram145_run0Rows.map Grid.ofRows
private theorem box12134_12_gram145_run0_eq : (box12134_12_gram143_right.bind (run row12134Orientation.signs 32 0x947197417194917497839183817387a1a871a890a19491838173a073a0819031a19487a3918370838173a871a89087a390a3a073a871a890a19490a3a093918370838173a0737081903187a391a3)) = box12134_12_gram145_run0 := by decide +kernel

private def box12134_12_gram145_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram145_run0.bind (run row12134Orientation.signs 7 0x9471974171949174978391838173))).map Grid.toRows)
private def box12134_12_gram145_run32 : Option (Grid 12) := box12134_12_gram145_run32Rows.map Grid.ofRows
private theorem box12134_12_gram145_run32_eq : (box12134_12_gram145_run0.bind (run row12134Orientation.signs 7 0x9471974171949174978391838173)) = box12134_12_gram145_run32 := by decide +kernel

private theorem box12134_12_gram145_run : box12134_12_gram143_right.bind (run row12134Orientation.signs 39 0x947197417194917497839183817387a1a871a890a19491838173a073a0819031a19487a3918370838173a871a89087a390a3a073a871a890a19490a3a093918370838173a0737081903187a391a3) = box12134_12_gram145_run32 :=
  run_from_eq row12134Orientation.signs 32 7 0x947197417194917497839183817387a1a871a890a19491838173a073a0819031a19487a3918370838173a871a89087a390a3a073a871a890a19490a3a093918370838173a0737081903187a391a3 box12134_12_gram145_run0_eq (box12134_12_gram145_run32_eq)

def box12134_12_gram145 : Tree 12 := .close 39 0x947197417194917497839183817387a1a871a890a19491838173a073a0819031a19487a3918370838173a871a89087a390a3a073a871a890a19490a3a093918370838173a0737081903187a391a3
private theorem box12134_12_gram145_checked : box12134_12_gram145.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram143_right = true :=
  Tree.checkToFrom_close_eq box12134_12_gram145_run (by decide +kernel)

def box12134_12_gram143 : Tree 12 := .split 2 0x97bab4a9 3 10 (-156274460642183) box12134_12_gram144 box12134_12_gram145
private theorem box12134_12_gram143_checked : box12134_12_gram143.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram142_left = true :=
  Tree.checkToFrom_split_eq box12134_12_gram143_run box12134_12_gram143_left_eq box12134_12_gram143_right_eq box12134_12_gram144_checked box12134_12_gram145_checked

private def box12134_12_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram142_right.bind (run row12134Orientation.signs 1 0x53a9))).map Grid.toRows)
private def box12134_12_gram146_run0 : Option (Grid 12) := box12134_12_gram146_run0Rows.map Grid.ofRows
private theorem box12134_12_gram146_run0_eq : (box12134_12_gram142_right.bind (run row12134Orientation.signs 1 0x53a9)) = box12134_12_gram146_run0 := by decide +kernel

private theorem box12134_12_gram146_run : box12134_12_gram142_right.bind (run row12134Orientation.signs 1 0x53a9) = box12134_12_gram146_run0 :=
  box12134_12_gram146_run0_eq

def box12134_12_gram146 : Tree 12 := .close 1 0x53a9
private theorem box12134_12_gram146_checked : box12134_12_gram146.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram142_right = true :=
  Tree.checkToFrom_close_eq box12134_12_gram146_run (by decide +kernel)

def box12134_12_gram142 : Tree 12 := .split 2 0xa3948193 9 10 (163089952817594) box12134_12_gram143 box12134_12_gram146
private theorem box12134_12_gram142_checked : box12134_12_gram142.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram141_left = true :=
  Tree.checkToFrom_split_eq box12134_12_gram142_run box12134_12_gram142_left_eq box12134_12_gram142_right_eq box12134_12_gram143_checked box12134_12_gram146_checked

private def box12134_12_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram141_right.bind (run row12134Orientation.signs 18 0x819797a575a38793819395838173875397a193a1a3919741973153a95398a19491a3a983))).map Grid.toRows)
private def box12134_12_gram147_run0 : Option (Grid 12) := box12134_12_gram147_run0Rows.map Grid.ofRows
private theorem box12134_12_gram147_run0_eq : (box12134_12_gram141_right.bind (run row12134Orientation.signs 18 0x819797a575a38793819395838173875397a193a1a3919741973153a95398a19491a3a983)) = box12134_12_gram147_run0 := by decide +kernel

private theorem box12134_12_gram147_run : box12134_12_gram141_right.bind (run row12134Orientation.signs 18 0x819797a575a38793819395838173875397a193a1a3919741973153a95398a19491a3a983) = box12134_12_gram147_run0 :=
  box12134_12_gram147_run0_eq

def box12134_12_gram147 : Tree 12 := .close 18 0x819797a575a38793819395838173875397a193a1a3919741973153a95398a19491a3a983
private theorem box12134_12_gram147_checked : box12134_12_gram147.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram141_right = true :=
  Tree.checkToFrom_close_eq box12134_12_gram147_run (by decide +kernel)

def box12134_12_gram141 : Tree 12 := .split 5 0x95ba53a991a4a894a394 3 9 (163089952817594) box12134_12_gram142 box12134_12_gram147
private theorem box12134_12_gram141_checked : box12134_12_gram141.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram113_right = true :=
  Tree.checkToFrom_split_eq box12134_12_gram141_run box12134_12_gram141_left_eq box12134_12_gram141_right_eq box12134_12_gram142_checked box12134_12_gram147_checked

def box12134_12_gram113 : Tree 12 := .split 1 0xa173 9 10 (117589355706549) box12134_12_gram114 box12134_12_gram141
theorem box12134_12_gram113_checked : box12134_12_gram113.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram112_left = true :=
  Tree.checkToFrom_split_eq box12134_12_gram113_run box12134_12_gram113_left_eq box12134_12_gram113_right_eq box12134_12_gram114_checked box12134_12_gram141_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
