module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box27.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box27.Bounds

/-! # Gram checks for row 27686 on coherence interval 27

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_27_gram1132_run : box27686_27_gram1108_right.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram1108_right :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram1108_right

private def box27686_27_gram1132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1108_right 0 0 1 10 (96003797649717) false).map Grid.toRows)
private def box27686_27_gram1132_left : Option (Grid 12) := box27686_27_gram1132_leftRows.map Grid.ofRows
private theorem box27686_27_gram1132_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1108_right 0 0 1 10 (96003797649717) false = box27686_27_gram1132_left := by decide +kernel

private def box27686_27_gram1132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1108_right 0 0 1 10 (96003797649717) true).map Grid.toRows)
private def box27686_27_gram1132_right : Option (Grid 12) := box27686_27_gram1132_rightRows.map Grid.ofRows
private theorem box27686_27_gram1132_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1108_right 0 0 1 10 (96003797649717) true = box27686_27_gram1132_right := by decide +kernel

private theorem box27686_27_gram1133_run : box27686_27_gram1132_left.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram1132_left :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram1132_left

private def box27686_27_gram1133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1132_left 0 0 1 7 (-95348848973888) false).map Grid.toRows)
private def box27686_27_gram1133_left : Option (Grid 12) := box27686_27_gram1133_leftRows.map Grid.ofRows
private theorem box27686_27_gram1133_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1132_left 0 0 1 7 (-95348848973888) false = box27686_27_gram1133_left := by decide +kernel

private def box27686_27_gram1133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1132_left 0 0 1 7 (-95348848973888) true).map Grid.toRows)
private def box27686_27_gram1133_right : Option (Grid 12) := box27686_27_gram1133_rightRows.map Grid.ofRows
private theorem box27686_27_gram1133_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1132_left 0 0 1 7 (-95348848973888) true = box27686_27_gram1133_right := by decide +kernel

private def box27686_27_gram1134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1133_left.bind (run row27686Orientation.signs 9 0xa34143714351a9419741917375a154a1a471))).map Grid.toRows)
private def box27686_27_gram1134_run0 : Option (Grid 12) := box27686_27_gram1134_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1134_run0_eq : (box27686_27_gram1133_left.bind (run row27686Orientation.signs 9 0xa34143714351a9419741917375a154a1a471)) = box27686_27_gram1134_run0 := by decide +kernel

private theorem box27686_27_gram1134_run : box27686_27_gram1133_left.bind (run row27686Orientation.signs 9 0xa34143714351a9419741917375a154a1a471) = box27686_27_gram1134_run0 :=
  box27686_27_gram1134_run0_eq

private def box27686_27_gram1134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1134_run0 0 0 3 7 (55861298599161) false).map Grid.toRows)
private def box27686_27_gram1134_left : Option (Grid 12) := box27686_27_gram1134_leftRows.map Grid.ofRows
private theorem box27686_27_gram1134_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1134_run0 0 0 3 7 (55861298599161) false = box27686_27_gram1134_left := by decide +kernel

private def box27686_27_gram1134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1134_run0 0 0 3 7 (55861298599161) true).map Grid.toRows)
private def box27686_27_gram1134_right : Option (Grid 12) := box27686_27_gram1134_rightRows.map Grid.ofRows
private theorem box27686_27_gram1134_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1134_run0 0 0 3 7 (55861298599161) true = box27686_27_gram1134_right := by decide +kernel

private def box27686_27_gram1135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1134_left.bind (run row27686Orientation.signs 20 0x8741849081908470981084a791749783807387a19870974087a38073a341403187a3a37143717031))).map Grid.toRows)
private def box27686_27_gram1135_run0 : Option (Grid 12) := box27686_27_gram1135_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1135_run0_eq : (box27686_27_gram1134_left.bind (run row27686Orientation.signs 20 0x8741849081908470981084a791749783807387a19870974087a38073a341403187a3a37143717031)) = box27686_27_gram1135_run0 := by decide +kernel

private theorem box27686_27_gram1135_run : box27686_27_gram1134_left.bind (run row27686Orientation.signs 20 0x8741849081908470981084a791749783807387a19870974087a38073a341403187a3a37143717031) = box27686_27_gram1135_run0 :=
  box27686_27_gram1135_run0_eq

def box27686_27_gram1135 : Tree 12 := .close 20 0x8741849081908470981084a791749783807387a19870974087a38073a341403187a3a37143717031
private theorem box27686_27_gram1135_checked : box27686_27_gram1135.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1134_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1135_run (by decide +kernel)

private def box27686_27_gram1136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1134_right.bind (run row27686Orientation.signs 6 0x974040319173507343717031))).map Grid.toRows)
private def box27686_27_gram1136_run0 : Option (Grid 12) := box27686_27_gram1136_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1136_run0_eq : (box27686_27_gram1134_right.bind (run row27686Orientation.signs 6 0x974040319173507343717031)) = box27686_27_gram1136_run0 := by decide +kernel

private theorem box27686_27_gram1136_run : box27686_27_gram1134_right.bind (run row27686Orientation.signs 6 0x974040319173507343717031) = box27686_27_gram1136_run0 :=
  box27686_27_gram1136_run0_eq

private def box27686_27_gram1136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1136_run0 0 0 1 10 (84708178831131) false).map Grid.toRows)
private def box27686_27_gram1136_left : Option (Grid 12) := box27686_27_gram1136_leftRows.map Grid.ofRows
private theorem box27686_27_gram1136_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1136_run0 0 0 1 10 (84708178831131) false = box27686_27_gram1136_left := by decide +kernel

private def box27686_27_gram1136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1136_run0 0 0 1 10 (84708178831131) true).map Grid.toRows)
private def box27686_27_gram1136_right : Option (Grid 12) := box27686_27_gram1136_rightRows.map Grid.ofRows
private theorem box27686_27_gram1136_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1136_run0 0 0 1 10 (84708178831131) true = box27686_27_gram1136_right := by decide +kernel

private def box27686_27_gram1137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1136_left.bind (run row27686Orientation.signs 15 0x931090a89174a9839783807387a19871a341a94087a3a073a471a051a341))).map Grid.toRows)
private def box27686_27_gram1137_run0 : Option (Grid 12) := box27686_27_gram1137_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1137_run0_eq : (box27686_27_gram1136_left.bind (run row27686Orientation.signs 15 0x931090a89174a9839783807387a19871a341a94087a3a073a471a051a341)) = box27686_27_gram1137_run0 := by decide +kernel

private theorem box27686_27_gram1137_run : box27686_27_gram1136_left.bind (run row27686Orientation.signs 15 0x931090a89174a9839783807387a19871a341a94087a3a073a471a051a341) = box27686_27_gram1137_run0 :=
  box27686_27_gram1137_run0_eq

def box27686_27_gram1137 : Tree 12 := .close 15 0x931090a89174a9839783807387a19871a341a94087a3a073a471a051a341
private theorem box27686_27_gram1137_checked : box27686_27_gram1137.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1136_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1137_run (by decide +kernel)

private def box27686_27_gram1138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1136_right.bind (run row27686Orientation.signs 10 0x84a0849098708493a073807387a187a3a051a341))).map Grid.toRows)
private def box27686_27_gram1138_run0 : Option (Grid 12) := box27686_27_gram1138_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1138_run0_eq : (box27686_27_gram1136_right.bind (run row27686Orientation.signs 10 0x84a0849098708493a073807387a187a3a051a341)) = box27686_27_gram1138_run0 := by decide +kernel

private theorem box27686_27_gram1138_run : box27686_27_gram1136_right.bind (run row27686Orientation.signs 10 0x84a0849098708493a073807387a187a3a051a341) = box27686_27_gram1138_run0 :=
  box27686_27_gram1138_run0_eq

def box27686_27_gram1138 : Tree 12 := .close 10 0x84a0849098708493a073807387a187a3a051a341
private theorem box27686_27_gram1138_checked : box27686_27_gram1138.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1136_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1138_run (by decide +kernel)

def box27686_27_gram1136 : Tree 12 := .split 6 0x974040319173507343717031 1 10 (84708178831131) box27686_27_gram1137 box27686_27_gram1138
private theorem box27686_27_gram1136_checked : box27686_27_gram1136.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1134_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1136_run box27686_27_gram1136_left_eq box27686_27_gram1136_right_eq box27686_27_gram1137_checked box27686_27_gram1138_checked

def box27686_27_gram1134 : Tree 12 := .split 9 0xa34143714351a9419741917375a154a1a471 3 7 (55861298599161) box27686_27_gram1135 box27686_27_gram1136
private theorem box27686_27_gram1134_checked : box27686_27_gram1134.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1133_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1134_run box27686_27_gram1134_left_eq box27686_27_gram1134_right_eq box27686_27_gram1135_checked box27686_27_gram1136_checked

private theorem box27686_27_gram1139_run : box27686_27_gram1133_right.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram1133_right :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram1133_right

private def box27686_27_gram1139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1133_right 0 0 3 7 (55861298599161) false).map Grid.toRows)
private def box27686_27_gram1139_left : Option (Grid 12) := box27686_27_gram1139_leftRows.map Grid.ofRows
private theorem box27686_27_gram1139_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1133_right 0 0 3 7 (55861298599161) false = box27686_27_gram1139_left := by decide +kernel

private def box27686_27_gram1139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1133_right 0 0 3 7 (55861298599161) true).map Grid.toRows)
private def box27686_27_gram1139_right : Option (Grid 12) := box27686_27_gram1139_rightRows.map Grid.ofRows
private theorem box27686_27_gram1139_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1133_right 0 0 3 7 (55861298599161) true = box27686_27_gram1139_right := by decide +kernel

private def box27686_27_gram1140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1139_left.bind (run row27686Orientation.signs 14 0x71939783987387a197318190917497839830807387a187a3a3717031))).map Grid.toRows)
private def box27686_27_gram1140_run0 : Option (Grid 12) := box27686_27_gram1140_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1140_run0_eq : (box27686_27_gram1139_left.bind (run row27686Orientation.signs 14 0x71939783987387a197318190917497839830807387a187a3a3717031)) = box27686_27_gram1140_run0 := by decide +kernel

private theorem box27686_27_gram1140_run : box27686_27_gram1139_left.bind (run row27686Orientation.signs 14 0x71939783987387a197318190917497839830807387a187a3a3717031) = box27686_27_gram1140_run0 :=
  box27686_27_gram1140_run0_eq

def box27686_27_gram1140 : Tree 12 := .close 14 0x71939783987387a197318190917497839830807387a187a3a3717031
private theorem box27686_27_gram1140_checked : box27686_27_gram1140.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1139_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1140_run (by decide +kernel)

private def box27686_27_gram1141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1139_right.bind (run row27686Orientation.signs 14 0xa981a971973181909174a983978391809830807387a187a3a3717031))).map Grid.toRows)
private def box27686_27_gram1141_run0 : Option (Grid 12) := box27686_27_gram1141_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1141_run0_eq : (box27686_27_gram1139_right.bind (run row27686Orientation.signs 14 0xa981a971973181909174a983978391809830807387a187a3a3717031)) = box27686_27_gram1141_run0 := by decide +kernel

private theorem box27686_27_gram1141_run : box27686_27_gram1139_right.bind (run row27686Orientation.signs 14 0xa981a971973181909174a983978391809830807387a187a3a3717031) = box27686_27_gram1141_run0 :=
  box27686_27_gram1141_run0_eq

def box27686_27_gram1141 : Tree 12 := .close 14 0xa981a971973181909174a983978391809830807387a187a3a3717031
private theorem box27686_27_gram1141_checked : box27686_27_gram1141.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1139_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1141_run (by decide +kernel)

def box27686_27_gram1139 : Tree 12 := .split 0 0x0 3 7 (55861298599161) box27686_27_gram1140 box27686_27_gram1141
private theorem box27686_27_gram1139_checked : box27686_27_gram1139.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1133_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1139_run box27686_27_gram1139_left_eq box27686_27_gram1139_right_eq box27686_27_gram1140_checked box27686_27_gram1141_checked

def box27686_27_gram1133 : Tree 12 := .split 0 0x0 1 7 (-95348848973888) box27686_27_gram1134 box27686_27_gram1139
private theorem box27686_27_gram1133_checked : box27686_27_gram1133.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1132_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1133_run box27686_27_gram1133_left_eq box27686_27_gram1133_right_eq box27686_27_gram1134_checked box27686_27_gram1139_checked

private theorem box27686_27_gram1142_run : box27686_27_gram1132_right.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram1132_right :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram1132_right

private def box27686_27_gram1142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1132_right 0 0 1 7 (-95348848973888) false).map Grid.toRows)
private def box27686_27_gram1142_left : Option (Grid 12) := box27686_27_gram1142_leftRows.map Grid.ofRows
private theorem box27686_27_gram1142_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1132_right 0 0 1 7 (-95348848973888) false = box27686_27_gram1142_left := by decide +kernel

private def box27686_27_gram1142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1132_right 0 0 1 7 (-95348848973888) true).map Grid.toRows)
private def box27686_27_gram1142_right : Option (Grid 12) := box27686_27_gram1142_rightRows.map Grid.ofRows
private theorem box27686_27_gram1142_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1132_right 0 0 1 7 (-95348848973888) true = box27686_27_gram1142_right := by decide +kernel

private def box27686_27_gram1143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1142_left.bind (run row27686Orientation.signs 7 0x4351a9419741917375a154a1a471))).map Grid.toRows)
private def box27686_27_gram1143_run0 : Option (Grid 12) := box27686_27_gram1143_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1143_run0_eq : (box27686_27_gram1142_left.bind (run row27686Orientation.signs 7 0x4351a9419741917375a154a1a471)) = box27686_27_gram1143_run0 := by decide +kernel

private theorem box27686_27_gram1143_run : box27686_27_gram1142_left.bind (run row27686Orientation.signs 7 0x4351a9419741917375a154a1a471) = box27686_27_gram1143_run0 :=
  box27686_27_gram1143_run0_eq

private def box27686_27_gram1143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1143_run0 0 0 3 7 (55861298599161) false).map Grid.toRows)
private def box27686_27_gram1143_left : Option (Grid 12) := box27686_27_gram1143_leftRows.map Grid.ofRows
private theorem box27686_27_gram1143_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1143_run0 0 0 3 7 (55861298599161) false = box27686_27_gram1143_left := by decide +kernel

private def box27686_27_gram1143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1143_run0 0 0 3 7 (55861298599161) true).map Grid.toRows)
private def box27686_27_gram1143_right : Option (Grid 12) := box27686_27_gram1143_rightRows.map Grid.ofRows
private theorem box27686_27_gram1143_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1143_run0 0 0 3 7 (55861298599161) true = box27686_27_gram1143_right := by decide +kernel

private def box27686_27_gram1144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1143_left.bind (run row27686Orientation.signs 5 0x97404031507343717031))).map Grid.toRows)
private def box27686_27_gram1144_run0 : Option (Grid 12) := box27686_27_gram1144_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1144_run0_eq : (box27686_27_gram1143_left.bind (run row27686Orientation.signs 5 0x97404031507343717031)) = box27686_27_gram1144_run0 := by decide +kernel

private theorem box27686_27_gram1144_run : box27686_27_gram1143_left.bind (run row27686Orientation.signs 5 0x97404031507343717031) = box27686_27_gram1144_run0 :=
  box27686_27_gram1144_run0_eq

private def box27686_27_gram1144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1144_run0 0 0 1 10 (107299416468302) false).map Grid.toRows)
private def box27686_27_gram1144_left : Option (Grid 12) := box27686_27_gram1144_leftRows.map Grid.ofRows
private theorem box27686_27_gram1144_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1144_run0 0 0 1 10 (107299416468302) false = box27686_27_gram1144_left := by decide +kernel

private def box27686_27_gram1144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1144_run0 0 0 1 10 (107299416468302) true).map Grid.toRows)
private def box27686_27_gram1144_right : Option (Grid 12) := box27686_27_gram1144_rightRows.map Grid.ofRows
private theorem box27686_27_gram1144_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1144_run0 0 0 1 10 (107299416468302) true = box27686_27_gram1144_right := by decide +kernel

private def box27686_27_gram1145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1144_left.bind (run row27686Orientation.signs 19 0x80318190981090a891a49174a9839783807387a1a3419870a94087a380a3a073a471a051a341))).map Grid.toRows)
private def box27686_27_gram1145_run0 : Option (Grid 12) := box27686_27_gram1145_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1145_run0_eq : (box27686_27_gram1144_left.bind (run row27686Orientation.signs 19 0x80318190981090a891a49174a9839783807387a1a3419870a94087a380a3a073a471a051a341)) = box27686_27_gram1145_run0 := by decide +kernel

private theorem box27686_27_gram1145_run : box27686_27_gram1144_left.bind (run row27686Orientation.signs 19 0x80318190981090a891a49174a9839783807387a1a3419870a94087a380a3a073a471a051a341) = box27686_27_gram1145_run0 :=
  box27686_27_gram1145_run0_eq

def box27686_27_gram1145 : Tree 12 := .close 19 0x80318190981090a891a49174a9839783807387a1a3419870a94087a380a3a073a471a051a341
private theorem box27686_27_gram1145_checked : box27686_27_gram1145.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1144_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1145_run (by decide +kernel)

private def box27686_27_gram1146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1144_right.bind (run row27686Orientation.signs 27 0xa84184a08490819040a9a09891a49174a98397839873807387a1a34198a0a49087a3a983a3419870a94087a380a3a073a471a051a341))).map Grid.toRows)
private def box27686_27_gram1146_run0 : Option (Grid 12) := box27686_27_gram1146_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1146_run0_eq : (box27686_27_gram1144_right.bind (run row27686Orientation.signs 27 0xa84184a08490819040a9a09891a49174a98397839873807387a1a34198a0a49087a3a983a3419870a94087a380a3a073a471a051a341)) = box27686_27_gram1146_run0 := by decide +kernel

private theorem box27686_27_gram1146_run : box27686_27_gram1144_right.bind (run row27686Orientation.signs 27 0xa84184a08490819040a9a09891a49174a98397839873807387a1a34198a0a49087a3a983a3419870a94087a380a3a073a471a051a341) = box27686_27_gram1146_run0 :=
  box27686_27_gram1146_run0_eq

def box27686_27_gram1146 : Tree 12 := .close 27 0xa84184a08490819040a9a09891a49174a98397839873807387a1a34198a0a49087a3a983a3419870a94087a380a3a073a471a051a341
private theorem box27686_27_gram1146_checked : box27686_27_gram1146.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1144_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1146_run (by decide +kernel)

def box27686_27_gram1144 : Tree 12 := .split 5 0x97404031507343717031 1 10 (107299416468302) box27686_27_gram1145 box27686_27_gram1146
private theorem box27686_27_gram1144_checked : box27686_27_gram1144.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1143_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1144_run box27686_27_gram1144_left_eq box27686_27_gram1144_right_eq box27686_27_gram1145_checked box27686_27_gram1146_checked

private def box27686_27_gram1147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1143_right.bind (run row27686Orientation.signs 4 0x9173507343717031))).map Grid.toRows)
private def box27686_27_gram1147_run0 : Option (Grid 12) := box27686_27_gram1147_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1147_run0_eq : (box27686_27_gram1143_right.bind (run row27686Orientation.signs 4 0x9173507343717031)) = box27686_27_gram1147_run0 := by decide +kernel

private theorem box27686_27_gram1147_run : box27686_27_gram1143_right.bind (run row27686Orientation.signs 4 0x9173507343717031) = box27686_27_gram1147_run0 :=
  box27686_27_gram1147_run0_eq

private def box27686_27_gram1147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1147_run0 0 0 1 10 (107299416468302) false).map Grid.toRows)
private def box27686_27_gram1147_left : Option (Grid 12) := box27686_27_gram1147_leftRows.map Grid.ofRows
private theorem box27686_27_gram1147_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1147_run0 0 0 1 10 (107299416468302) false = box27686_27_gram1147_left := by decide +kernel

private def box27686_27_gram1147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1147_run0 0 0 1 10 (107299416468302) true).map Grid.toRows)
private def box27686_27_gram1147_right : Option (Grid 12) := box27686_27_gram1147_rightRows.map Grid.ofRows
private theorem box27686_27_gram1147_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1147_run0 0 0 1 10 (107299416468302) true = box27686_27_gram1147_right := by decide +kernel

private def box27686_27_gram1148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1147_left.bind (run row27686Orientation.signs 14 0x9174978387a198a087a09830a983a073807387a3a341a940a471a051))).map Grid.toRows)
private def box27686_27_gram1148_run0 : Option (Grid 12) := box27686_27_gram1148_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1148_run0_eq : (box27686_27_gram1147_left.bind (run row27686Orientation.signs 14 0x9174978387a198a087a09830a983a073807387a3a341a940a471a051)) = box27686_27_gram1148_run0 := by decide +kernel

private theorem box27686_27_gram1148_run : box27686_27_gram1147_left.bind (run row27686Orientation.signs 14 0x9174978387a198a087a09830a983a073807387a3a341a940a471a051) = box27686_27_gram1148_run0 :=
  box27686_27_gram1148_run0_eq

def box27686_27_gram1148 : Tree 12 := .close 14 0x9174978387a198a087a09830a983a073807387a3a341a940a471a051
private theorem box27686_27_gram1148_checked : box27686_27_gram1148.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1147_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1148_run (by decide +kernel)

private def box27686_27_gram1149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1147_right.bind (run row27686Orientation.signs 32 0xa983a94040a990a8a39890a4a094a08498a3a9838073a34187a0a490a9409840a0848493a983807398a087a084a0a9838073983084a787a380a3a073a3414031435154a1a471a051))).map Grid.toRows)
private def box27686_27_gram1149_run0 : Option (Grid 12) := box27686_27_gram1149_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1149_run0_eq : (box27686_27_gram1147_right.bind (run row27686Orientation.signs 32 0xa983a94040a990a8a39890a4a094a08498a3a9838073a34187a0a490a9409840a0848493a983807398a087a084a0a9838073983084a787a380a3a073a3414031435154a1a471a051)) = box27686_27_gram1149_run0 := by decide +kernel

private def box27686_27_gram1149_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1149_run0.bind (run row27686Orientation.signs 4 0xa983a94040a990a8))).map Grid.toRows)
private def box27686_27_gram1149_run32 : Option (Grid 12) := box27686_27_gram1149_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1149_run32_eq : (box27686_27_gram1149_run0.bind (run row27686Orientation.signs 4 0xa983a94040a990a8)) = box27686_27_gram1149_run32 := by decide +kernel

private theorem box27686_27_gram1149_run : box27686_27_gram1147_right.bind (run row27686Orientation.signs 36 0xa983a94040a990a8a39890a4a094a08498a3a9838073a34187a0a490a9409840a0848493a983807398a087a084a0a9838073983084a787a380a3a073a3414031435154a1a471a051) = box27686_27_gram1149_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0xa983a94040a990a8a39890a4a094a08498a3a9838073a34187a0a490a9409840a0848493a983807398a087a084a0a9838073983084a787a380a3a073a3414031435154a1a471a051 box27686_27_gram1149_run0_eq (box27686_27_gram1149_run32_eq)

def box27686_27_gram1149 : Tree 12 := .close 36 0xa983a94040a990a8a39890a4a094a08498a3a9838073a34187a0a490a9409840a0848493a983807398a087a084a0a9838073983084a787a380a3a073a3414031435154a1a471a051
private theorem box27686_27_gram1149_checked : box27686_27_gram1149.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1147_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1149_run (by decide +kernel)

def box27686_27_gram1147 : Tree 12 := .split 4 0x9173507343717031 1 10 (107299416468302) box27686_27_gram1148 box27686_27_gram1149
private theorem box27686_27_gram1147_checked : box27686_27_gram1147.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1143_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1147_run box27686_27_gram1147_left_eq box27686_27_gram1147_right_eq box27686_27_gram1148_checked box27686_27_gram1149_checked

def box27686_27_gram1143 : Tree 12 := .split 7 0x4351a9419741917375a154a1a471 3 7 (55861298599161) box27686_27_gram1144 box27686_27_gram1147
private theorem box27686_27_gram1143_checked : box27686_27_gram1143.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1142_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1143_run box27686_27_gram1143_left_eq box27686_27_gram1143_right_eq box27686_27_gram1144_checked box27686_27_gram1147_checked

private def box27686_27_gram1150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1142_right.bind (run row27686Orientation.signs 7 0x5041403143714351a94154a1a471))).map Grid.toRows)
private def box27686_27_gram1150_run0 : Option (Grid 12) := box27686_27_gram1150_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1150_run0_eq : (box27686_27_gram1142_right.bind (run row27686Orientation.signs 7 0x5041403143714351a94154a1a471)) = box27686_27_gram1150_run0 := by decide +kernel

private theorem box27686_27_gram1150_run : box27686_27_gram1142_right.bind (run row27686Orientation.signs 7 0x5041403143714351a94154a1a471) = box27686_27_gram1150_run0 :=
  box27686_27_gram1150_run0_eq

private def box27686_27_gram1150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1150_run0 0 0 3 7 (55861298599161) false).map Grid.toRows)
private def box27686_27_gram1150_left : Option (Grid 12) := box27686_27_gram1150_leftRows.map Grid.ofRows
private theorem box27686_27_gram1150_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1150_run0 0 0 3 7 (55861298599161) false = box27686_27_gram1150_left := by decide +kernel

private def box27686_27_gram1150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1150_run0 0 0 3 7 (55861298599161) true).map Grid.toRows)
private def box27686_27_gram1150_right : Option (Grid 12) := box27686_27_gram1150_rightRows.map Grid.ofRows
private theorem box27686_27_gram1150_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1150_run0 0 0 3 7 (55861298599161) true = box27686_27_gram1150_right := by decide +kernel

private def box27686_27_gram1151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1150_left.bind (run row27686Orientation.signs 2 0x43717031))).map Grid.toRows)
private def box27686_27_gram1151_run0 : Option (Grid 12) := box27686_27_gram1151_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1151_run0_eq : (box27686_27_gram1150_left.bind (run row27686Orientation.signs 2 0x43717031)) = box27686_27_gram1151_run0 := by decide +kernel

private theorem box27686_27_gram1151_run : box27686_27_gram1150_left.bind (run row27686Orientation.signs 2 0x43717031) = box27686_27_gram1151_run0 :=
  box27686_27_gram1151_run0_eq

private def box27686_27_gram1151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1151_run0 0 0 1 10 (107299416468302) false).map Grid.toRows)
private def box27686_27_gram1151_left : Option (Grid 12) := box27686_27_gram1151_leftRows.map Grid.ofRows
private theorem box27686_27_gram1151_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1151_run0 0 0 1 10 (107299416468302) false = box27686_27_gram1151_left := by decide +kernel

private def box27686_27_gram1151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1151_run0 0 0 1 10 (107299416468302) true).map Grid.toRows)
private def box27686_27_gram1151_right : Option (Grid 12) := box27686_27_gram1151_rightRows.map Grid.ofRows
private theorem box27686_27_gram1151_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1151_run0 0 0 1 10 (107299416468302) true = box27686_27_gram1151_right := by decide +kernel

private def box27686_27_gram1152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1151_left.bind (run row27686Orientation.signs 26 0x91749783917387a18741819397839173981091748493978398a084a0a9409830a983a073807387a1a34184a787a3a471a371a051))).map Grid.toRows)
private def box27686_27_gram1152_run0 : Option (Grid 12) := box27686_27_gram1152_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1152_run0_eq : (box27686_27_gram1151_left.bind (run row27686Orientation.signs 26 0x91749783917387a18741819397839173981091748493978398a084a0a9409830a983a073807387a1a34184a787a3a471a371a051)) = box27686_27_gram1152_run0 := by decide +kernel

private theorem box27686_27_gram1152_run : box27686_27_gram1151_left.bind (run row27686Orientation.signs 26 0x91749783917387a18741819397839173981091748493978398a084a0a9409830a983a073807387a1a34184a787a3a471a371a051) = box27686_27_gram1152_run0 :=
  box27686_27_gram1152_run0_eq

def box27686_27_gram1152 : Tree 12 := .close 26 0x91749783917387a18741819397839173981091748493978398a084a0a9409830a983a073807387a1a34184a787a3a471a371a051
private theorem box27686_27_gram1152_checked : box27686_27_gram1152.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1151_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1152_run (by decide +kernel)

private def box27686_27_gram1153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1151_right.bind (run row27686Orientation.signs 5 0x9830807387a187a3a341))).map Grid.toRows)
private def box27686_27_gram1153_run0 : Option (Grid 12) := box27686_27_gram1153_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1153_run0_eq : (box27686_27_gram1151_right.bind (run row27686Orientation.signs 5 0x9830807387a187a3a341)) = box27686_27_gram1153_run0 := by decide +kernel

private theorem box27686_27_gram1153_run : box27686_27_gram1151_right.bind (run row27686Orientation.signs 5 0x9830807387a187a3a341) = box27686_27_gram1153_run0 :=
  box27686_27_gram1153_run0_eq

private def box27686_27_gram1153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1153_run0 0 0 1 7 (-84162388267941) false).map Grid.toRows)
private def box27686_27_gram1153_left : Option (Grid 12) := box27686_27_gram1153_leftRows.map Grid.ofRows
private theorem box27686_27_gram1153_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1153_run0 0 0 1 7 (-84162388267941) false = box27686_27_gram1153_left := by decide +kernel

private def box27686_27_gram1153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1153_run0 0 0 1 7 (-84162388267941) true).map Grid.toRows)
private def box27686_27_gram1153_right : Option (Grid 12) := box27686_27_gram1153_rightRows.map Grid.ofRows
private theorem box27686_27_gram1153_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1153_run0 0 0 1 7 (-84162388267941) true = box27686_27_gram1153_right := by decide +kernel

private def box27686_27_gram1154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1153_left.bind (run row27686Orientation.signs 11 0xa094a983a34198a0a940a0738073a471a37143717031))).map Grid.toRows)
private def box27686_27_gram1154_run0 : Option (Grid 12) := box27686_27_gram1154_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1154_run0_eq : (box27686_27_gram1153_left.bind (run row27686Orientation.signs 11 0xa094a983a34198a0a940a0738073a471a37143717031)) = box27686_27_gram1154_run0 := by decide +kernel

private theorem box27686_27_gram1154_run : box27686_27_gram1153_left.bind (run row27686Orientation.signs 11 0xa094a983a34198a0a940a0738073a471a37143717031) = box27686_27_gram1154_run0 :=
  box27686_27_gram1154_run0_eq

def box27686_27_gram1154 : Tree 12 := .close 11 0xa094a983a34198a0a940a0738073a471a37143717031
private theorem box27686_27_gram1154_checked : box27686_27_gram1154.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1153_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1154_run (by decide +kernel)

private def box27686_27_gram1155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1153_right.bind (run row27686Orientation.signs 32 0x7193978387a18190917497839873807387a1819391739740917498a3a98397839843847170515041403198a084a0a94087a38493a983a07375a154a1a471a37143717031))).map Grid.toRows)
private def box27686_27_gram1155_run0 : Option (Grid 12) := box27686_27_gram1155_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1155_run0_eq : (box27686_27_gram1153_right.bind (run row27686Orientation.signs 32 0x7193978387a18190917497839873807387a1819391739740917498a3a98397839843847170515041403198a084a0a94087a38493a983a07375a154a1a471a37143717031)) = box27686_27_gram1155_run0 := by decide +kernel

private def box27686_27_gram1155_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1155_run0.bind (run row27686Orientation.signs 2 0x71939783))).map Grid.toRows)
private def box27686_27_gram1155_run32 : Option (Grid 12) := box27686_27_gram1155_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1155_run32_eq : (box27686_27_gram1155_run0.bind (run row27686Orientation.signs 2 0x71939783)) = box27686_27_gram1155_run32 := by decide +kernel

private theorem box27686_27_gram1155_run : box27686_27_gram1153_right.bind (run row27686Orientation.signs 34 0x7193978387a18190917497839873807387a1819391739740917498a3a98397839843847170515041403198a084a0a94087a38493a983a07375a154a1a471a37143717031) = box27686_27_gram1155_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x7193978387a18190917497839873807387a1819391739740917498a3a98397839843847170515041403198a084a0a94087a38493a983a07375a154a1a471a37143717031 box27686_27_gram1155_run0_eq (box27686_27_gram1155_run32_eq)

def box27686_27_gram1155 : Tree 12 := .close 34 0x7193978387a18190917497839873807387a1819391739740917498a3a98397839843847170515041403198a084a0a94087a38493a983a07375a154a1a471a37143717031
private theorem box27686_27_gram1155_checked : box27686_27_gram1155.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1153_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1155_run (by decide +kernel)

def box27686_27_gram1153 : Tree 12 := .split 5 0x9830807387a187a3a341 1 7 (-84162388267941) box27686_27_gram1154 box27686_27_gram1155
private theorem box27686_27_gram1153_checked : box27686_27_gram1153.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1151_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1153_run box27686_27_gram1153_left_eq box27686_27_gram1153_right_eq box27686_27_gram1154_checked box27686_27_gram1155_checked

def box27686_27_gram1151 : Tree 12 := .split 2 0x43717031 1 10 (107299416468302) box27686_27_gram1152 box27686_27_gram1153
private theorem box27686_27_gram1151_checked : box27686_27_gram1151.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1150_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1151_run box27686_27_gram1151_left_eq box27686_27_gram1151_right_eq box27686_27_gram1152_checked box27686_27_gram1153_checked

private def box27686_27_gram1156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1150_right.bind (run row27686Orientation.signs 4 0x8493437197317031))).map Grid.toRows)
private def box27686_27_gram1156_run0 : Option (Grid 12) := box27686_27_gram1156_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1156_run0_eq : (box27686_27_gram1150_right.bind (run row27686Orientation.signs 4 0x8493437197317031)) = box27686_27_gram1156_run0 := by decide +kernel

private theorem box27686_27_gram1156_run : box27686_27_gram1150_right.bind (run row27686Orientation.signs 4 0x8493437197317031) = box27686_27_gram1156_run0 :=
  box27686_27_gram1156_run0_eq

private def box27686_27_gram1156_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1156_run0 0 0 1 10 (107299416468302) false).map Grid.toRows)
private def box27686_27_gram1156_left : Option (Grid 12) := box27686_27_gram1156_leftRows.map Grid.ofRows
private theorem box27686_27_gram1156_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1156_run0 0 0 1 10 (107299416468302) false = box27686_27_gram1156_left := by decide +kernel

private def box27686_27_gram1156_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1156_run0 0 0 1 10 (107299416468302) true).map Grid.toRows)
private def box27686_27_gram1156_right : Option (Grid 12) := box27686_27_gram1156_rightRows.map Grid.ofRows
private theorem box27686_27_gram1156_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1156_run0 0 0 1 10 (107299416468302) true = box27686_27_gram1156_right := by decide +kernel

private def box27686_27_gram1157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1156_left.bind (run row27686Orientation.signs 25 0x71a8879381939873917387a19731819091749783874198a084a08490a9409830a983a073807387a187a3a471a371a051a341))).map Grid.toRows)
private def box27686_27_gram1157_run0 : Option (Grid 12) := box27686_27_gram1157_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1157_run0_eq : (box27686_27_gram1156_left.bind (run row27686Orientation.signs 25 0x71a8879381939873917387a19731819091749783874198a084a08490a9409830a983a073807387a187a3a471a371a051a341)) = box27686_27_gram1157_run0 := by decide +kernel

private theorem box27686_27_gram1157_run : box27686_27_gram1156_left.bind (run row27686Orientation.signs 25 0x71a8879381939873917387a19731819091749783874198a084a08490a9409830a983a073807387a187a3a471a371a051a341) = box27686_27_gram1157_run0 :=
  box27686_27_gram1157_run0_eq

def box27686_27_gram1157 : Tree 12 := .close 25 0x71a8879381939873917387a19731819091749783874198a084a08490a9409830a983a073807387a187a3a471a371a051a341
private theorem box27686_27_gram1157_checked : box27686_27_gram1157.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1156_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1157_run (by decide +kernel)

private def box27686_27_gram1158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1156_right.bind (run row27686Orientation.signs 5 0x9830807387a3a051a341))).map Grid.toRows)
private def box27686_27_gram1158_run0 : Option (Grid 12) := box27686_27_gram1158_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1158_run0_eq : (box27686_27_gram1156_right.bind (run row27686Orientation.signs 5 0x9830807387a3a051a341)) = box27686_27_gram1158_run0 := by decide +kernel

private theorem box27686_27_gram1158_run : box27686_27_gram1156_right.bind (run row27686Orientation.signs 5 0x9830807387a3a051a341) = box27686_27_gram1158_run0 :=
  box27686_27_gram1158_run0_eq

private def box27686_27_gram1158_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1158_run0 0 0 1 7 (-84162388267941) false).map Grid.toRows)
private def box27686_27_gram1158_left : Option (Grid 12) := box27686_27_gram1158_leftRows.map Grid.ofRows
private theorem box27686_27_gram1158_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1158_run0 0 0 1 7 (-84162388267941) false = box27686_27_gram1158_left := by decide +kernel

private def box27686_27_gram1158_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1158_run0 0 0 1 7 (-84162388267941) true).map Grid.toRows)
private def box27686_27_gram1158_right : Option (Grid 12) := box27686_27_gram1158_rightRows.map Grid.ofRows
private theorem box27686_27_gram1158_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1158_run0 0 0 1 7 (-84162388267941) true = box27686_27_gram1158_right := by decide +kernel

private def box27686_27_gram1159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1158_left.bind (run row27686Orientation.signs 20 0xa1949174a983978387a1a34198a0a940984084a787a38493a9839173a0738073a471a37143717031))).map Grid.toRows)
private def box27686_27_gram1159_run0 : Option (Grid 12) := box27686_27_gram1159_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1159_run0_eq : (box27686_27_gram1158_left.bind (run row27686Orientation.signs 20 0xa1949174a983978387a1a34198a0a940984084a787a38493a9839173a0738073a471a37143717031)) = box27686_27_gram1159_run0 := by decide +kernel

private theorem box27686_27_gram1159_run : box27686_27_gram1158_left.bind (run row27686Orientation.signs 20 0xa1949174a983978387a1a34198a0a940984084a787a38493a9839173a0738073a471a37143717031) = box27686_27_gram1159_run0 :=
  box27686_27_gram1159_run0_eq

def box27686_27_gram1159 : Tree 12 := .close 20 0xa1949174a983978387a1a34198a0a940984084a787a38493a9839173a0738073a471a37143717031
private theorem box27686_27_gram1159_checked : box27686_27_gram1159.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1158_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1159_run (by decide +kernel)

private def box27686_27_gram1160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1158_right.bind (run row27686Orientation.signs 32 0x91749783917387a1874181939783917387a191748493819397839873874184a098409740914087a38493a0738073a3414031984084a787a38493914387a1a471a37143717031))).map Grid.toRows)
private def box27686_27_gram1160_run0 : Option (Grid 12) := box27686_27_gram1160_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1160_run0_eq : (box27686_27_gram1158_right.bind (run row27686Orientation.signs 32 0x91749783917387a1874181939783917387a191748493819397839873874184a098409740914087a38493a0738073a3414031984084a787a38493914387a1a471a37143717031)) = box27686_27_gram1160_run0 := by decide +kernel

private def box27686_27_gram1160_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1160_run0.bind (run row27686Orientation.signs 3 0x917497839173))).map Grid.toRows)
private def box27686_27_gram1160_run32 : Option (Grid 12) := box27686_27_gram1160_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1160_run32_eq : (box27686_27_gram1160_run0.bind (run row27686Orientation.signs 3 0x917497839173)) = box27686_27_gram1160_run32 := by decide +kernel

private theorem box27686_27_gram1160_run : box27686_27_gram1158_right.bind (run row27686Orientation.signs 35 0x91749783917387a1874181939783917387a191748493819397839873874184a098409740914087a38493a0738073a3414031984084a787a38493914387a1a471a37143717031) = box27686_27_gram1160_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x91749783917387a1874181939783917387a191748493819397839873874184a098409740914087a38493a0738073a3414031984084a787a38493914387a1a471a37143717031 box27686_27_gram1160_run0_eq (box27686_27_gram1160_run32_eq)

def box27686_27_gram1160 : Tree 12 := .close 35 0x91749783917387a1874181939783917387a191748493819397839873874184a098409740914087a38493a0738073a3414031984084a787a38493914387a1a471a37143717031
private theorem box27686_27_gram1160_checked : box27686_27_gram1160.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1158_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1160_run (by decide +kernel)

def box27686_27_gram1158 : Tree 12 := .split 5 0x9830807387a3a051a341 1 7 (-84162388267941) box27686_27_gram1159 box27686_27_gram1160
private theorem box27686_27_gram1158_checked : box27686_27_gram1158.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1156_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1158_run box27686_27_gram1158_left_eq box27686_27_gram1158_right_eq box27686_27_gram1159_checked box27686_27_gram1160_checked

def box27686_27_gram1156 : Tree 12 := .split 4 0x8493437197317031 1 10 (107299416468302) box27686_27_gram1157 box27686_27_gram1158
private theorem box27686_27_gram1156_checked : box27686_27_gram1156.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1150_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1156_run box27686_27_gram1156_left_eq box27686_27_gram1156_right_eq box27686_27_gram1157_checked box27686_27_gram1158_checked

def box27686_27_gram1150 : Tree 12 := .split 7 0x5041403143714351a94154a1a471 3 7 (55861298599161) box27686_27_gram1151 box27686_27_gram1156
private theorem box27686_27_gram1150_checked : box27686_27_gram1150.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1142_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1150_run box27686_27_gram1150_left_eq box27686_27_gram1150_right_eq box27686_27_gram1151_checked box27686_27_gram1156_checked

def box27686_27_gram1142 : Tree 12 := .split 0 0x0 1 7 (-95348848973888) box27686_27_gram1143 box27686_27_gram1150
private theorem box27686_27_gram1142_checked : box27686_27_gram1142.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1132_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1142_run box27686_27_gram1142_left_eq box27686_27_gram1142_right_eq box27686_27_gram1143_checked box27686_27_gram1150_checked

def box27686_27_gram1132 : Tree 12 := .split 0 0x0 1 10 (96003797649717) box27686_27_gram1133 box27686_27_gram1142
theorem box27686_27_gram1132_checked : box27686_27_gram1132.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1108_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1132_run box27686_27_gram1132_left_eq box27686_27_gram1132_right_eq box27686_27_gram1133_checked box27686_27_gram1142_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
