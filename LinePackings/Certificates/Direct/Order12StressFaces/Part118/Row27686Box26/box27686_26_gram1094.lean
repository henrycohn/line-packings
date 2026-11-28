module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box26.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box26.Bounds

/-! # Gram checks for row 27686 on coherence interval 26

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_26_gram1094_run : box27686_26_gram1070_right.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram1070_right :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram1070_right

private def box27686_26_gram1094_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1070_right 0 0 1 10 (95592158019744) false).map Grid.toRows)
private def box27686_26_gram1094_left : Option (Grid 12) := box27686_26_gram1094_leftRows.map Grid.ofRows
private theorem box27686_26_gram1094_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1070_right 0 0 1 10 (95592158019744) false = box27686_26_gram1094_left := by decide +kernel

private def box27686_26_gram1094_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1070_right 0 0 1 10 (95592158019744) true).map Grid.toRows)
private def box27686_26_gram1094_right : Option (Grid 12) := box27686_26_gram1094_rightRows.map Grid.ofRows
private theorem box27686_26_gram1094_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1070_right 0 0 1 10 (95592158019744) true = box27686_26_gram1094_right := by decide +kernel

private theorem box27686_26_gram1095_run : box27686_26_gram1094_left.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram1094_left :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram1094_left

private def box27686_26_gram1095_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1094_left 0 0 1 7 (-95266550921493) false).map Grid.toRows)
private def box27686_26_gram1095_left : Option (Grid 12) := box27686_26_gram1095_leftRows.map Grid.ofRows
private theorem box27686_26_gram1095_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1094_left 0 0 1 7 (-95266550921493) false = box27686_26_gram1095_left := by decide +kernel

private def box27686_26_gram1095_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1094_left 0 0 1 7 (-95266550921493) true).map Grid.toRows)
private def box27686_26_gram1095_right : Option (Grid 12) := box27686_26_gram1095_rightRows.map Grid.ofRows
private theorem box27686_26_gram1095_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1094_left 0 0 1 7 (-95266550921493) true = box27686_26_gram1095_right := by decide +kernel

private def box27686_26_gram1096_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1095_left.bind (run row27686Orientation.signs 9 0xa34143714351a9419741917375a154a1a471))).map Grid.toRows)
private def box27686_26_gram1096_run0 : Option (Grid 12) := box27686_26_gram1096_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1096_run0_eq : (box27686_26_gram1095_left.bind (run row27686Orientation.signs 9 0xa34143714351a9419741917375a154a1a471)) = box27686_26_gram1096_run0 := by decide +kernel

private theorem box27686_26_gram1096_run : box27686_26_gram1095_left.bind (run row27686Orientation.signs 9 0xa34143714351a9419741917375a154a1a471) = box27686_26_gram1096_run0 :=
  box27686_26_gram1096_run0_eq

private def box27686_26_gram1096_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1096_run0 0 0 3 7 (55482367131839) false).map Grid.toRows)
private def box27686_26_gram1096_left : Option (Grid 12) := box27686_26_gram1096_leftRows.map Grid.ofRows
private theorem box27686_26_gram1096_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1096_run0 0 0 3 7 (55482367131839) false = box27686_26_gram1096_left := by decide +kernel

private def box27686_26_gram1096_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1096_run0 0 0 3 7 (55482367131839) true).map Grid.toRows)
private def box27686_26_gram1096_right : Option (Grid 12) := box27686_26_gram1096_rightRows.map Grid.ofRows
private theorem box27686_26_gram1096_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1096_run0 0 0 3 7 (55482367131839) true = box27686_26_gram1096_right := by decide +kernel

private def box27686_26_gram1097_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1096_left.bind (run row27686Orientation.signs 17 0x80318190981091749783807387a19870974087a38073a341403187a3a37143717031))).map Grid.toRows)
private def box27686_26_gram1097_run0 : Option (Grid 12) := box27686_26_gram1097_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1097_run0_eq : (box27686_26_gram1096_left.bind (run row27686Orientation.signs 17 0x80318190981091749783807387a19870974087a38073a341403187a3a37143717031)) = box27686_26_gram1097_run0 := by decide +kernel

private theorem box27686_26_gram1097_run : box27686_26_gram1096_left.bind (run row27686Orientation.signs 17 0x80318190981091749783807387a19870974087a38073a341403187a3a37143717031) = box27686_26_gram1097_run0 :=
  box27686_26_gram1097_run0_eq

def box27686_26_gram1097 : Tree 12 := .close 17 0x80318190981091749783807387a19870974087a38073a341403187a3a37143717031
private theorem box27686_26_gram1097_checked : box27686_26_gram1097.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1096_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1097_run (by decide +kernel)

private def box27686_26_gram1098_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1096_right.bind (run row27686Orientation.signs 6 0x974040319173507343717031))).map Grid.toRows)
private def box27686_26_gram1098_run0 : Option (Grid 12) := box27686_26_gram1098_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1098_run0_eq : (box27686_26_gram1096_right.bind (run row27686Orientation.signs 6 0x974040319173507343717031)) = box27686_26_gram1098_run0 := by decide +kernel

private theorem box27686_26_gram1098_run : box27686_26_gram1096_right.bind (run row27686Orientation.signs 6 0x974040319173507343717031) = box27686_26_gram1098_run0 :=
  box27686_26_gram1098_run0_eq

private def box27686_26_gram1098_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1098_run0 0 0 1 10 (84273847033508) false).map Grid.toRows)
private def box27686_26_gram1098_left : Option (Grid 12) := box27686_26_gram1098_leftRows.map Grid.ofRows
private theorem box27686_26_gram1098_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1098_run0 0 0 1 10 (84273847033508) false = box27686_26_gram1098_left := by decide +kernel

private def box27686_26_gram1098_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1098_run0 0 0 1 10 (84273847033508) true).map Grid.toRows)
private def box27686_26_gram1098_right : Option (Grid 12) := box27686_26_gram1098_rightRows.map Grid.ofRows
private theorem box27686_26_gram1098_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1098_run0 0 0 1 10 (84273847033508) true = box27686_26_gram1098_right := by decide +kernel

private def box27686_26_gram1099_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1098_left.bind (run row27686Orientation.signs 11 0x90a8a983807387a19871a94087a3a073a471a051a341))).map Grid.toRows)
private def box27686_26_gram1099_run0 : Option (Grid 12) := box27686_26_gram1099_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1099_run0_eq : (box27686_26_gram1098_left.bind (run row27686Orientation.signs 11 0x90a8a983807387a19871a94087a3a073a471a051a341)) = box27686_26_gram1099_run0 := by decide +kernel

private theorem box27686_26_gram1099_run : box27686_26_gram1098_left.bind (run row27686Orientation.signs 11 0x90a8a983807387a19871a94087a3a073a471a051a341) = box27686_26_gram1099_run0 :=
  box27686_26_gram1099_run0_eq

def box27686_26_gram1099 : Tree 12 := .close 11 0x90a8a983807387a19871a94087a3a073a471a051a341
private theorem box27686_26_gram1099_checked : box27686_26_gram1099.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1098_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1099_run (by decide +kernel)

private def box27686_26_gram1100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1098_right.bind (run row27686Orientation.signs 13 0x913090a89174a9839783807387a19871a94087a3a073a051a341))).map Grid.toRows)
private def box27686_26_gram1100_run0 : Option (Grid 12) := box27686_26_gram1100_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1100_run0_eq : (box27686_26_gram1098_right.bind (run row27686Orientation.signs 13 0x913090a89174a9839783807387a19871a94087a3a073a051a341)) = box27686_26_gram1100_run0 := by decide +kernel

private theorem box27686_26_gram1100_run : box27686_26_gram1098_right.bind (run row27686Orientation.signs 13 0x913090a89174a9839783807387a19871a94087a3a073a051a341) = box27686_26_gram1100_run0 :=
  box27686_26_gram1100_run0_eq

def box27686_26_gram1100 : Tree 12 := .close 13 0x913090a89174a9839783807387a19871a94087a3a073a051a341
private theorem box27686_26_gram1100_checked : box27686_26_gram1100.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1098_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1100_run (by decide +kernel)

def box27686_26_gram1098 : Tree 12 := .split 6 0x974040319173507343717031 1 10 (84273847033508) box27686_26_gram1099 box27686_26_gram1100
private theorem box27686_26_gram1098_checked : box27686_26_gram1098.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1096_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1098_run box27686_26_gram1098_left_eq box27686_26_gram1098_right_eq box27686_26_gram1099_checked box27686_26_gram1100_checked

def box27686_26_gram1096 : Tree 12 := .split 9 0xa34143714351a9419741917375a154a1a471 3 7 (55482367131839) box27686_26_gram1097 box27686_26_gram1098
private theorem box27686_26_gram1096_checked : box27686_26_gram1096.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1095_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1096_run box27686_26_gram1096_left_eq box27686_26_gram1096_right_eq box27686_26_gram1097_checked box27686_26_gram1098_checked

private def box27686_26_gram1101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1095_right.bind (run row27686Orientation.signs 3 0x435154a1a471))).map Grid.toRows)
private def box27686_26_gram1101_run0 : Option (Grid 12) := box27686_26_gram1101_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1101_run0_eq : (box27686_26_gram1095_right.bind (run row27686Orientation.signs 3 0x435154a1a471)) = box27686_26_gram1101_run0 := by decide +kernel

private theorem box27686_26_gram1101_run : box27686_26_gram1095_right.bind (run row27686Orientation.signs 3 0x435154a1a471) = box27686_26_gram1101_run0 :=
  box27686_26_gram1101_run0_eq

private def box27686_26_gram1101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1101_run0 0 0 3 7 (55482367131839) false).map Grid.toRows)
private def box27686_26_gram1101_left : Option (Grid 12) := box27686_26_gram1101_leftRows.map Grid.ofRows
private theorem box27686_26_gram1101_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1101_run0 0 0 3 7 (55482367131839) false = box27686_26_gram1101_left := by decide +kernel

private def box27686_26_gram1101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1101_run0 0 0 3 7 (55482367131839) true).map Grid.toRows)
private def box27686_26_gram1101_right : Option (Grid 12) := box27686_26_gram1101_rightRows.map Grid.ofRows
private theorem box27686_26_gram1101_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1101_run0 0 0 3 7 (55482367131839) true = box27686_26_gram1101_right := by decide +kernel

private def box27686_26_gram1102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1101_left.bind (run row27686Orientation.signs 20 0x987387a19731819091749783874184a084909830a073807387a1403184a787a38493a37143717031))).map Grid.toRows)
private def box27686_26_gram1102_run0 : Option (Grid 12) := box27686_26_gram1102_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1102_run0_eq : (box27686_26_gram1101_left.bind (run row27686Orientation.signs 20 0x987387a19731819091749783874184a084909830a073807387a1403184a787a38493a37143717031)) = box27686_26_gram1102_run0 := by decide +kernel

private theorem box27686_26_gram1102_run : box27686_26_gram1101_left.bind (run row27686Orientation.signs 20 0x987387a19731819091749783874184a084909830a073807387a1403184a787a38493a37143717031) = box27686_26_gram1102_run0 :=
  box27686_26_gram1102_run0_eq

def box27686_26_gram1102 : Tree 12 := .close 20 0x987387a19731819091749783874184a084909830a073807387a1403184a787a38493a37143717031
private theorem box27686_26_gram1102_checked : box27686_26_gram1102.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1101_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1102_run (by decide +kernel)

private def box27686_26_gram1103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1101_right.bind (run row27686Orientation.signs 11 0x973171949174978391809830807387a187a3a3717031))).map Grid.toRows)
private def box27686_26_gram1103_run0 : Option (Grid 12) := box27686_26_gram1103_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1103_run0_eq : (box27686_26_gram1101_right.bind (run row27686Orientation.signs 11 0x973171949174978391809830807387a187a3a3717031)) = box27686_26_gram1103_run0 := by decide +kernel

private theorem box27686_26_gram1103_run : box27686_26_gram1101_right.bind (run row27686Orientation.signs 11 0x973171949174978391809830807387a187a3a3717031) = box27686_26_gram1103_run0 :=
  box27686_26_gram1103_run0_eq

def box27686_26_gram1103 : Tree 12 := .close 11 0x973171949174978391809830807387a187a3a3717031
private theorem box27686_26_gram1103_checked : box27686_26_gram1103.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1101_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1103_run (by decide +kernel)

def box27686_26_gram1101 : Tree 12 := .split 3 0x435154a1a471 3 7 (55482367131839) box27686_26_gram1102 box27686_26_gram1103
private theorem box27686_26_gram1101_checked : box27686_26_gram1101.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1095_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1101_run box27686_26_gram1101_left_eq box27686_26_gram1101_right_eq box27686_26_gram1102_checked box27686_26_gram1103_checked

def box27686_26_gram1095 : Tree 12 := .split 0 0x0 1 7 (-95266550921493) box27686_26_gram1096 box27686_26_gram1101
private theorem box27686_26_gram1095_checked : box27686_26_gram1095.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1094_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1095_run box27686_26_gram1095_left_eq box27686_26_gram1095_right_eq box27686_26_gram1096_checked box27686_26_gram1101_checked

private def box27686_26_gram1104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1094_right.bind (run row27686Orientation.signs 2 0xa941a471))).map Grid.toRows)
private def box27686_26_gram1104_run0 : Option (Grid 12) := box27686_26_gram1104_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1104_run0_eq : (box27686_26_gram1094_right.bind (run row27686Orientation.signs 2 0xa941a471)) = box27686_26_gram1104_run0 := by decide +kernel

private theorem box27686_26_gram1104_run : box27686_26_gram1094_right.bind (run row27686Orientation.signs 2 0xa941a471) = box27686_26_gram1104_run0 :=
  box27686_26_gram1104_run0_eq

private def box27686_26_gram1104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1104_run0 0 0 1 7 (-95266550921493) false).map Grid.toRows)
private def box27686_26_gram1104_left : Option (Grid 12) := box27686_26_gram1104_leftRows.map Grid.ofRows
private theorem box27686_26_gram1104_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1104_run0 0 0 1 7 (-95266550921493) false = box27686_26_gram1104_left := by decide +kernel

private def box27686_26_gram1104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1104_run0 0 0 1 7 (-95266550921493) true).map Grid.toRows)
private def box27686_26_gram1104_right : Option (Grid 12) := box27686_26_gram1104_rightRows.map Grid.ofRows
private theorem box27686_26_gram1104_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1104_run0 0 0 1 7 (-95266550921493) true = box27686_26_gram1104_right := by decide +kernel

private def box27686_26_gram1105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1104_left.bind (run row27686Orientation.signs 6 0x43519741917375a154a1a471))).map Grid.toRows)
private def box27686_26_gram1105_run0 : Option (Grid 12) := box27686_26_gram1105_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1105_run0_eq : (box27686_26_gram1104_left.bind (run row27686Orientation.signs 6 0x43519741917375a154a1a471)) = box27686_26_gram1105_run0 := by decide +kernel

private theorem box27686_26_gram1105_run : box27686_26_gram1104_left.bind (run row27686Orientation.signs 6 0x43519741917375a154a1a471) = box27686_26_gram1105_run0 :=
  box27686_26_gram1105_run0_eq

private def box27686_26_gram1105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1105_run0 0 0 3 7 (55482367131839) false).map Grid.toRows)
private def box27686_26_gram1105_left : Option (Grid 12) := box27686_26_gram1105_leftRows.map Grid.ofRows
private theorem box27686_26_gram1105_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1105_run0 0 0 3 7 (55482367131839) false = box27686_26_gram1105_left := by decide +kernel

private def box27686_26_gram1105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1105_run0 0 0 3 7 (55482367131839) true).map Grid.toRows)
private def box27686_26_gram1105_right : Option (Grid 12) := box27686_26_gram1105_rightRows.map Grid.ofRows
private theorem box27686_26_gram1105_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1105_run0 0 0 3 7 (55482367131839) true = box27686_26_gram1105_right := by decide +kernel

private def box27686_26_gram1106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1105_left.bind (run row27686Orientation.signs 10 0x849398309173807387a3a3414031507343717031))).map Grid.toRows)
private def box27686_26_gram1106_run0 : Option (Grid 12) := box27686_26_gram1106_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1106_run0_eq : (box27686_26_gram1105_left.bind (run row27686Orientation.signs 10 0x849398309173807387a3a3414031507343717031)) = box27686_26_gram1106_run0 := by decide +kernel

private theorem box27686_26_gram1106_run : box27686_26_gram1105_left.bind (run row27686Orientation.signs 10 0x849398309173807387a3a3414031507343717031) = box27686_26_gram1106_run0 :=
  box27686_26_gram1106_run0_eq

private def box27686_26_gram1106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1106_run0 0 0 1 10 (106910469005980) false).map Grid.toRows)
private def box27686_26_gram1106_left : Option (Grid 12) := box27686_26_gram1106_leftRows.map Grid.ofRows
private theorem box27686_26_gram1106_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1106_run0 0 0 1 10 (106910469005980) false = box27686_26_gram1106_left := by decide +kernel

private def box27686_26_gram1106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1106_run0 0 0 1 10 (106910469005980) true).map Grid.toRows)
private def box27686_26_gram1106_right : Option (Grid 12) := box27686_26_gram1106_rightRows.map Grid.ofRows
private theorem box27686_26_gram1106_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1106_run0 0 0 1 10 (106910469005980) true = box27686_26_gram1106_right := by decide +kernel

private def box27686_26_gram1107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1106_left.bind (run row27686Orientation.signs 12 0xa094a98398a0a940984084a787a3a983a073a471a051a341))).map Grid.toRows)
private def box27686_26_gram1107_run0 : Option (Grid 12) := box27686_26_gram1107_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1107_run0_eq : (box27686_26_gram1106_left.bind (run row27686Orientation.signs 12 0xa094a98398a0a940984084a787a3a983a073a471a051a341)) = box27686_26_gram1107_run0 := by decide +kernel

private theorem box27686_26_gram1107_run : box27686_26_gram1106_left.bind (run row27686Orientation.signs 12 0xa094a98398a0a940984084a787a3a983a073a471a051a341) = box27686_26_gram1107_run0 :=
  box27686_26_gram1107_run0_eq

def box27686_26_gram1107 : Tree 12 := .close 12 0xa094a98398a0a940984084a787a3a983a073a471a051a341
private theorem box27686_26_gram1107_checked : box27686_26_gram1107.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1106_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1107_run (by decide +kernel)

private def box27686_26_gram1108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1106_right.bind (run row27686Orientation.signs 25 0x10a990a891a490a4a094a08491748493a9839783a073807387a1a34198a084a0a940984084a787a3a983a073a471a051a341))).map Grid.toRows)
private def box27686_26_gram1108_run0 : Option (Grid 12) := box27686_26_gram1108_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1108_run0_eq : (box27686_26_gram1106_right.bind (run row27686Orientation.signs 25 0x10a990a891a490a4a094a08491748493a9839783a073807387a1a34198a084a0a940984084a787a3a983a073a471a051a341)) = box27686_26_gram1108_run0 := by decide +kernel

private theorem box27686_26_gram1108_run : box27686_26_gram1106_right.bind (run row27686Orientation.signs 25 0x10a990a891a490a4a094a08491748493a9839783a073807387a1a34198a084a0a940984084a787a3a983a073a471a051a341) = box27686_26_gram1108_run0 :=
  box27686_26_gram1108_run0_eq

def box27686_26_gram1108 : Tree 12 := .close 25 0x10a990a891a490a4a094a08491748493a9839783a073807387a1a34198a084a0a940984084a787a3a983a073a471a051a341
private theorem box27686_26_gram1108_checked : box27686_26_gram1108.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1106_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1108_run (by decide +kernel)

def box27686_26_gram1106 : Tree 12 := .split 10 0x849398309173807387a3a3414031507343717031 1 10 (106910469005980) box27686_26_gram1107 box27686_26_gram1108
private theorem box27686_26_gram1106_checked : box27686_26_gram1106.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1105_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1106_run box27686_26_gram1106_left_eq box27686_26_gram1106_right_eq box27686_26_gram1107_checked box27686_26_gram1108_checked

private def box27686_26_gram1109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1105_right.bind (run row27686Orientation.signs 4 0x4031507343717031))).map Grid.toRows)
private def box27686_26_gram1109_run0 : Option (Grid 12) := box27686_26_gram1109_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1109_run0_eq : (box27686_26_gram1105_right.bind (run row27686Orientation.signs 4 0x4031507343717031)) = box27686_26_gram1109_run0 := by decide +kernel

private theorem box27686_26_gram1109_run : box27686_26_gram1105_right.bind (run row27686Orientation.signs 4 0x4031507343717031) = box27686_26_gram1109_run0 :=
  box27686_26_gram1109_run0_eq

private def box27686_26_gram1109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1109_run0 0 0 1 10 (106910469005980) false).map Grid.toRows)
private def box27686_26_gram1109_left : Option (Grid 12) := box27686_26_gram1109_leftRows.map Grid.ofRows
private theorem box27686_26_gram1109_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1109_run0 0 0 1 10 (106910469005980) false = box27686_26_gram1109_left := by decide +kernel

private def box27686_26_gram1109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1109_run0 0 0 1 10 (106910469005980) true).map Grid.toRows)
private def box27686_26_gram1109_right : Option (Grid 12) := box27686_26_gram1109_rightRows.map Grid.ofRows
private theorem box27686_26_gram1109_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1109_run0 0 0 1 10 (106910469005980) true = box27686_26_gram1109_right := by decide +kernel

private def box27686_26_gram1110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1109_left.bind (run row27686Orientation.signs 16 0xa9809870a94090a8a098a983807387a19871a940974087a3a073a341a471a051))).map Grid.toRows)
private def box27686_26_gram1110_run0 : Option (Grid 12) := box27686_26_gram1110_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1110_run0_eq : (box27686_26_gram1109_left.bind (run row27686Orientation.signs 16 0xa9809870a94090a8a098a983807387a19871a940974087a3a073a341a471a051)) = box27686_26_gram1110_run0 := by decide +kernel

private theorem box27686_26_gram1110_run : box27686_26_gram1109_left.bind (run row27686Orientation.signs 16 0xa9809870a94090a8a098a983807387a19871a940974087a3a073a341a471a051) = box27686_26_gram1110_run0 :=
  box27686_26_gram1110_run0_eq

def box27686_26_gram1110 : Tree 12 := .close 16 0xa9809870a94090a8a098a983807387a19871a940974087a3a073a341a471a051
private theorem box27686_26_gram1110_checked : box27686_26_gram1110.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1109_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1110_run (by decide +kernel)

private def box27686_26_gram1111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1109_right.bind (run row27686Orientation.signs 29 0xa094a983a341a49090a8a39898a3a9838073a34198a087a0a490a98380739870a940974087a380a3a073a34140314351705175a154a1a471a051))).map Grid.toRows)
private def box27686_26_gram1111_run0 : Option (Grid 12) := box27686_26_gram1111_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1111_run0_eq : (box27686_26_gram1109_right.bind (run row27686Orientation.signs 29 0xa094a983a341a49090a8a39898a3a9838073a34198a087a0a490a98380739870a940974087a380a3a073a34140314351705175a154a1a471a051)) = box27686_26_gram1111_run0 := by decide +kernel

private theorem box27686_26_gram1111_run : box27686_26_gram1109_right.bind (run row27686Orientation.signs 29 0xa094a983a341a49090a8a39898a3a9838073a34198a087a0a490a98380739870a940974087a380a3a073a34140314351705175a154a1a471a051) = box27686_26_gram1111_run0 :=
  box27686_26_gram1111_run0_eq

def box27686_26_gram1111 : Tree 12 := .close 29 0xa094a983a341a49090a8a39898a3a9838073a34198a087a0a490a98380739870a940974087a380a3a073a34140314351705175a154a1a471a051
private theorem box27686_26_gram1111_checked : box27686_26_gram1111.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1109_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1111_run (by decide +kernel)

def box27686_26_gram1109 : Tree 12 := .split 4 0x4031507343717031 1 10 (106910469005980) box27686_26_gram1110 box27686_26_gram1111
private theorem box27686_26_gram1109_checked : box27686_26_gram1109.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1105_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1109_run box27686_26_gram1109_left_eq box27686_26_gram1109_right_eq box27686_26_gram1110_checked box27686_26_gram1111_checked

def box27686_26_gram1105 : Tree 12 := .split 6 0x43519741917375a154a1a471 3 7 (55482367131839) box27686_26_gram1106 box27686_26_gram1109
private theorem box27686_26_gram1105_checked : box27686_26_gram1105.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1104_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1105_run box27686_26_gram1105_left_eq box27686_26_gram1105_right_eq box27686_26_gram1106_checked box27686_26_gram1109_checked

private def box27686_26_gram1112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1104_right.bind (run row27686Orientation.signs 4 0x43a775a1a471a371))).map Grid.toRows)
private def box27686_26_gram1112_run0 : Option (Grid 12) := box27686_26_gram1112_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1112_run0_eq : (box27686_26_gram1104_right.bind (run row27686Orientation.signs 4 0x43a775a1a471a371)) = box27686_26_gram1112_run0 := by decide +kernel

private theorem box27686_26_gram1112_run : box27686_26_gram1104_right.bind (run row27686Orientation.signs 4 0x43a775a1a471a371) = box27686_26_gram1112_run0 :=
  box27686_26_gram1112_run0_eq

private def box27686_26_gram1112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1112_run0 0 0 3 7 (55482367131839) false).map Grid.toRows)
private def box27686_26_gram1112_left : Option (Grid 12) := box27686_26_gram1112_leftRows.map Grid.ofRows
private theorem box27686_26_gram1112_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1112_run0 0 0 3 7 (55482367131839) false = box27686_26_gram1112_left := by decide +kernel

private def box27686_26_gram1112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1112_run0 0 0 3 7 (55482367131839) true).map Grid.toRows)
private def box27686_26_gram1112_right : Option (Grid 12) := box27686_26_gram1112_rightRows.map Grid.ofRows
private theorem box27686_26_gram1112_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1112_run0 0 0 3 7 (55482367131839) true = box27686_26_gram1112_right := by decide +kernel

private def box27686_26_gram1113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1112_left.bind (run row27686Orientation.signs 4 0x4031507343717031))).map Grid.toRows)
private def box27686_26_gram1113_run0 : Option (Grid 12) := box27686_26_gram1113_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1113_run0_eq : (box27686_26_gram1112_left.bind (run row27686Orientation.signs 4 0x4031507343717031)) = box27686_26_gram1113_run0 := by decide +kernel

private theorem box27686_26_gram1113_run : box27686_26_gram1112_left.bind (run row27686Orientation.signs 4 0x4031507343717031) = box27686_26_gram1113_run0 :=
  box27686_26_gram1113_run0_eq

private def box27686_26_gram1113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1113_run0 0 0 1 10 (106910469005980) false).map Grid.toRows)
private def box27686_26_gram1113_left : Option (Grid 12) := box27686_26_gram1113_leftRows.map Grid.ofRows
private theorem box27686_26_gram1113_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1113_run0 0 0 1 10 (106910469005980) false = box27686_26_gram1113_left := by decide +kernel

private def box27686_26_gram1113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1113_run0 0 0 1 10 (106910469005980) true).map Grid.toRows)
private def box27686_26_gram1113_right : Option (Grid 12) := box27686_26_gram1113_rightRows.map Grid.ofRows
private theorem box27686_26_gram1113_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1113_run0 0 0 1 10 (106910469005980) true = box27686_26_gram1113_right := by decide +kernel

private def box27686_26_gram1114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1113_left.bind (run row27686Orientation.signs 25 0x87a1879197317194917481939783917387a1819098109174978398a0a9409830a983a073807387a1a34187a3a471a371a051))).map Grid.toRows)
private def box27686_26_gram1114_run0 : Option (Grid 12) := box27686_26_gram1114_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1114_run0_eq : (box27686_26_gram1113_left.bind (run row27686Orientation.signs 25 0x87a1879197317194917481939783917387a1819098109174978398a0a9409830a983a073807387a1a34187a3a471a371a051)) = box27686_26_gram1114_run0 := by decide +kernel

private theorem box27686_26_gram1114_run : box27686_26_gram1113_left.bind (run row27686Orientation.signs 25 0x87a1879197317194917481939783917387a1819098109174978398a0a9409830a983a073807387a1a34187a3a471a371a051) = box27686_26_gram1114_run0 :=
  box27686_26_gram1114_run0_eq

def box27686_26_gram1114 : Tree 12 := .close 25 0x87a1879197317194917481939783917387a1819098109174978398a0a9409830a983a073807387a1a34187a3a471a371a051
private theorem box27686_26_gram1114_checked : box27686_26_gram1114.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1113_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1114_run (by decide +kernel)

private def box27686_26_gram1115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1113_right.bind (run row27686Orientation.signs 15 0x9173849397839840849384a0a94098308473a073807387a187a3a051a341))).map Grid.toRows)
private def box27686_26_gram1115_run0 : Option (Grid 12) := box27686_26_gram1115_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1115_run0_eq : (box27686_26_gram1113_right.bind (run row27686Orientation.signs 15 0x9173849397839840849384a0a94098308473a073807387a187a3a051a341)) = box27686_26_gram1115_run0 := by decide +kernel

private theorem box27686_26_gram1115_run : box27686_26_gram1113_right.bind (run row27686Orientation.signs 15 0x9173849397839840849384a0a94098308473a073807387a187a3a051a341) = box27686_26_gram1115_run0 :=
  box27686_26_gram1115_run0_eq

private def box27686_26_gram1115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1115_run0 0 0 1 7 (-84002507784966) false).map Grid.toRows)
private def box27686_26_gram1115_left : Option (Grid 12) := box27686_26_gram1115_leftRows.map Grid.ofRows
private theorem box27686_26_gram1115_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1115_run0 0 0 1 7 (-84002507784966) false = box27686_26_gram1115_left := by decide +kernel

private def box27686_26_gram1115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1115_run0 0 0 1 7 (-84002507784966) true).map Grid.toRows)
private def box27686_26_gram1115_right : Option (Grid 12) := box27686_26_gram1115_rightRows.map Grid.ofRows
private theorem box27686_26_gram1115_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1115_run0 0 0 1 7 (-84002507784966) true = box27686_26_gram1115_right := by decide +kernel

private def box27686_26_gram1116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1115_left.bind (run row27686Orientation.signs 15 0xa91091a490a4a08491748493a9839783a073807387a1a471a37143717031))).map Grid.toRows)
private def box27686_26_gram1116_run0 : Option (Grid 12) := box27686_26_gram1116_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1116_run0_eq : (box27686_26_gram1115_left.bind (run row27686Orientation.signs 15 0xa91091a490a4a08491748493a9839783a073807387a1a471a37143717031)) = box27686_26_gram1116_run0 := by decide +kernel

private theorem box27686_26_gram1116_run : box27686_26_gram1115_left.bind (run row27686Orientation.signs 15 0xa91091a490a4a08491748493a9839783a073807387a1a471a37143717031) = box27686_26_gram1116_run0 :=
  box27686_26_gram1116_run0_eq

def box27686_26_gram1116 : Tree 12 := .close 15 0xa91091a490a4a08491748493a9839783a073807387a1a471a37143717031
private theorem box27686_26_gram1116_checked : box27686_26_gram1116.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1115_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1116_run (by decide +kernel)

private def box27686_26_gram1117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1115_right.bind (run row27686Orientation.signs 31 0x91a8a974819397839873917387a1a4819731917481939783917387a1917498a38193a9839783984387a184a1a3418493819398439143a471847143718741))).map Grid.toRows)
private def box27686_26_gram1117_run0 : Option (Grid 12) := box27686_26_gram1117_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1117_run0_eq : (box27686_26_gram1115_right.bind (run row27686Orientation.signs 31 0x91a8a974819397839873917387a1a4819731917481939783917387a1917498a38193a9839783984387a184a1a3418493819398439143a471847143718741)) = box27686_26_gram1117_run0 := by decide +kernel

private theorem box27686_26_gram1117_run : box27686_26_gram1115_right.bind (run row27686Orientation.signs 31 0x91a8a974819397839873917387a1a4819731917481939783917387a1917498a38193a9839783984387a184a1a3418493819398439143a471847143718741) = box27686_26_gram1117_run0 :=
  box27686_26_gram1117_run0_eq

def box27686_26_gram1117 : Tree 12 := .close 31 0x91a8a974819397839873917387a1a4819731917481939783917387a1917498a38193a9839783984387a184a1a3418493819398439143a471847143718741
private theorem box27686_26_gram1117_checked : box27686_26_gram1117.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1115_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1117_run (by decide +kernel)

def box27686_26_gram1115 : Tree 12 := .split 15 0x9173849397839840849384a0a94098308473a073807387a187a3a051a341 1 7 (-84002507784966) box27686_26_gram1116 box27686_26_gram1117
private theorem box27686_26_gram1115_checked : box27686_26_gram1115.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1113_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1115_run box27686_26_gram1115_left_eq box27686_26_gram1115_right_eq box27686_26_gram1116_checked box27686_26_gram1117_checked

def box27686_26_gram1113 : Tree 12 := .split 4 0x4031507343717031 1 10 (106910469005980) box27686_26_gram1114 box27686_26_gram1115
private theorem box27686_26_gram1113_checked : box27686_26_gram1113.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1112_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1113_run box27686_26_gram1113_left_eq box27686_26_gram1113_right_eq box27686_26_gram1114_checked box27686_26_gram1115_checked

private def box27686_26_gram1118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1112_right.bind (run row27686Orientation.signs 5 0x40318493507343717031))).map Grid.toRows)
private def box27686_26_gram1118_run0 : Option (Grid 12) := box27686_26_gram1118_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1118_run0_eq : (box27686_26_gram1112_right.bind (run row27686Orientation.signs 5 0x40318493507343717031)) = box27686_26_gram1118_run0 := by decide +kernel

private theorem box27686_26_gram1118_run : box27686_26_gram1112_right.bind (run row27686Orientation.signs 5 0x40318493507343717031) = box27686_26_gram1118_run0 :=
  box27686_26_gram1118_run0_eq

private def box27686_26_gram1118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1118_run0 0 0 1 10 (106910469005980) false).map Grid.toRows)
private def box27686_26_gram1118_left : Option (Grid 12) := box27686_26_gram1118_leftRows.map Grid.ofRows
private theorem box27686_26_gram1118_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1118_run0 0 0 1 10 (106910469005980) false = box27686_26_gram1118_left := by decide +kernel

private def box27686_26_gram1118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1118_run0 0 0 1 10 (106910469005980) true).map Grid.toRows)
private def box27686_26_gram1118_right : Option (Grid 12) := box27686_26_gram1118_rightRows.map Grid.ofRows
private theorem box27686_26_gram1118_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1118_run0 0 0 1 10 (106910469005980) true = box27686_26_gram1118_right := by decide +kernel

private def box27686_26_gram1119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1118_left.bind (run row27686Orientation.signs 20 0x91749783917387a1819091749783874198a084a08490a9409830a073807387a187a3a471a371a051))).map Grid.toRows)
private def box27686_26_gram1119_run0 : Option (Grid 12) := box27686_26_gram1119_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1119_run0_eq : (box27686_26_gram1118_left.bind (run row27686Orientation.signs 20 0x91749783917387a1819091749783874198a084a08490a9409830a073807387a187a3a471a371a051)) = box27686_26_gram1119_run0 := by decide +kernel

private theorem box27686_26_gram1119_run : box27686_26_gram1118_left.bind (run row27686Orientation.signs 20 0x91749783917387a1819091749783874198a084a08490a9409830a073807387a187a3a471a371a051) = box27686_26_gram1119_run0 :=
  box27686_26_gram1119_run0_eq

def box27686_26_gram1119 : Tree 12 := .close 20 0x91749783917387a1819091749783874198a084a08490a9409830a073807387a187a3a471a371a051
private theorem box27686_26_gram1119_checked : box27686_26_gram1119.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1118_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1119_run (by decide +kernel)

private def box27686_26_gram1120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1118_right.bind (run row27686Orientation.signs 11 0x98408493984084a08430807387a3a073a341a471a051))).map Grid.toRows)
private def box27686_26_gram1120_run0 : Option (Grid 12) := box27686_26_gram1120_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1120_run0_eq : (box27686_26_gram1118_right.bind (run row27686Orientation.signs 11 0x98408493984084a08430807387a3a073a341a471a051)) = box27686_26_gram1120_run0 := by decide +kernel

private theorem box27686_26_gram1120_run : box27686_26_gram1118_right.bind (run row27686Orientation.signs 11 0x98408493984084a08430807387a3a073a341a471a051) = box27686_26_gram1120_run0 :=
  box27686_26_gram1120_run0_eq

private def box27686_26_gram1120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1120_run0 0 0 1 7 (-84002507784966) false).map Grid.toRows)
private def box27686_26_gram1120_left : Option (Grid 12) := box27686_26_gram1120_leftRows.map Grid.ofRows
private theorem box27686_26_gram1120_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1120_run0 0 0 1 7 (-84002507784966) false = box27686_26_gram1120_left := by decide +kernel

private def box27686_26_gram1120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1120_run0 0 0 1 7 (-84002507784966) true).map Grid.toRows)
private def box27686_26_gram1120_right : Option (Grid 12) := box27686_26_gram1120_rightRows.map Grid.ofRows
private theorem box27686_26_gram1120_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1120_run0 0 0 1 7 (-84002507784966) true = box27686_26_gram1120_right := by decide +kernel

private def box27686_26_gram1121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1120_left.bind (run row27686Orientation.signs 7 0xa094a983a3414031a940a4714371))).map Grid.toRows)
private def box27686_26_gram1121_run0 : Option (Grid 12) := box27686_26_gram1121_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1121_run0_eq : (box27686_26_gram1120_left.bind (run row27686Orientation.signs 7 0xa094a983a3414031a940a4714371)) = box27686_26_gram1121_run0 := by decide +kernel

private theorem box27686_26_gram1121_run : box27686_26_gram1120_left.bind (run row27686Orientation.signs 7 0xa094a983a3414031a940a4714371) = box27686_26_gram1121_run0 :=
  box27686_26_gram1121_run0_eq

def box27686_26_gram1121 : Tree 12 := .close 7 0xa094a983a3414031a940a4714371
private theorem box27686_26_gram1121_checked : box27686_26_gram1121.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1120_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1121_run (by decide +kernel)

private def box27686_26_gram1122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1120_right.bind (run row27686Orientation.signs 27 0xa981a9719731819091809810917490749783807387a18193917398438741403184a0917484939783a073807387a1a471a37143717031))).map Grid.toRows)
private def box27686_26_gram1122_run0 : Option (Grid 12) := box27686_26_gram1122_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1122_run0_eq : (box27686_26_gram1120_right.bind (run row27686Orientation.signs 27 0xa981a9719731819091809810917490749783807387a18193917398438741403184a0917484939783a073807387a1a471a37143717031)) = box27686_26_gram1122_run0 := by decide +kernel

private theorem box27686_26_gram1122_run : box27686_26_gram1120_right.bind (run row27686Orientation.signs 27 0xa981a9719731819091809810917490749783807387a18193917398438741403184a0917484939783a073807387a1a471a37143717031) = box27686_26_gram1122_run0 :=
  box27686_26_gram1122_run0_eq

def box27686_26_gram1122 : Tree 12 := .close 27 0xa981a9719731819091809810917490749783807387a18193917398438741403184a0917484939783a073807387a1a471a37143717031
private theorem box27686_26_gram1122_checked : box27686_26_gram1122.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1120_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1122_run (by decide +kernel)

def box27686_26_gram1120 : Tree 12 := .split 11 0x98408493984084a08430807387a3a073a341a471a051 1 7 (-84002507784966) box27686_26_gram1121 box27686_26_gram1122
private theorem box27686_26_gram1120_checked : box27686_26_gram1120.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1118_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1120_run box27686_26_gram1120_left_eq box27686_26_gram1120_right_eq box27686_26_gram1121_checked box27686_26_gram1122_checked

def box27686_26_gram1118 : Tree 12 := .split 5 0x40318493507343717031 1 10 (106910469005980) box27686_26_gram1119 box27686_26_gram1120
private theorem box27686_26_gram1118_checked : box27686_26_gram1118.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1112_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1118_run box27686_26_gram1118_left_eq box27686_26_gram1118_right_eq box27686_26_gram1119_checked box27686_26_gram1120_checked

def box27686_26_gram1112 : Tree 12 := .split 4 0x43a775a1a471a371 3 7 (55482367131839) box27686_26_gram1113 box27686_26_gram1118
private theorem box27686_26_gram1112_checked : box27686_26_gram1112.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1104_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1112_run box27686_26_gram1112_left_eq box27686_26_gram1112_right_eq box27686_26_gram1113_checked box27686_26_gram1118_checked

def box27686_26_gram1104 : Tree 12 := .split 2 0xa941a471 1 7 (-95266550921493) box27686_26_gram1105 box27686_26_gram1112
private theorem box27686_26_gram1104_checked : box27686_26_gram1104.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1094_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1104_run box27686_26_gram1104_left_eq box27686_26_gram1104_right_eq box27686_26_gram1105_checked box27686_26_gram1112_checked

def box27686_26_gram1094 : Tree 12 := .split 0 0x0 1 10 (95592158019744) box27686_26_gram1095 box27686_26_gram1104
theorem box27686_26_gram1094_checked : box27686_26_gram1094.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1070_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1094_run box27686_26_gram1094_left_eq box27686_26_gram1094_right_eq box27686_26_gram1095_checked box27686_26_gram1104_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
