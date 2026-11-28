module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box28.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box28.Bounds

/-! # Gram checks for row 27686 on coherence interval 28

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_28_gram1198_run : box27686_28_gram1174_right.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram1174_right :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram1174_right

private def box27686_28_gram1198_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1174_right 0 0 1 10 (96415740332583) false).map Grid.toRows)
private def box27686_28_gram1198_left : Option (Grid 12) := box27686_28_gram1198_leftRows.map Grid.ofRows
private theorem box27686_28_gram1198_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1174_right 0 0 1 10 (96415740332583) false = box27686_28_gram1198_left := by decide +kernel

private def box27686_28_gram1198_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1174_right 0 0 1 10 (96415740332583) true).map Grid.toRows)
private def box27686_28_gram1198_right : Option (Grid 12) := box27686_28_gram1198_rightRows.map Grid.ofRows
private theorem box27686_28_gram1198_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1174_right 0 0 1 10 (96415740332583) true = box27686_28_gram1198_right := by decide +kernel

private theorem box27686_28_gram1199_run : box27686_28_gram1198_left.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram1198_left :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram1198_left

private def box27686_28_gram1199_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1198_left 0 0 1 7 (-95430533265393) false).map Grid.toRows)
private def box27686_28_gram1199_left : Option (Grid 12) := box27686_28_gram1199_leftRows.map Grid.ofRows
private theorem box27686_28_gram1199_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1198_left 0 0 1 7 (-95430533265393) false = box27686_28_gram1199_left := by decide +kernel

private def box27686_28_gram1199_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1198_left 0 0 1 7 (-95430533265393) true).map Grid.toRows)
private def box27686_28_gram1199_right : Option (Grid 12) := box27686_28_gram1199_rightRows.map Grid.ofRows
private theorem box27686_28_gram1199_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1198_left 0 0 1 7 (-95430533265393) true = box27686_28_gram1199_right := by decide +kernel

private def box27686_28_gram1200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1199_left.bind (run row27686Orientation.signs 7 0x4351a9419741917375a154a1a471))).map Grid.toRows)
private def box27686_28_gram1200_run0 : Option (Grid 12) := box27686_28_gram1200_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1200_run0_eq : (box27686_28_gram1199_left.bind (run row27686Orientation.signs 7 0x4351a9419741917375a154a1a471)) = box27686_28_gram1200_run0 := by decide +kernel

private theorem box27686_28_gram1200_run : box27686_28_gram1199_left.bind (run row27686Orientation.signs 7 0x4351a9419741917375a154a1a471) = box27686_28_gram1200_run0 :=
  box27686_28_gram1200_run0_eq

private def box27686_28_gram1200_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1200_run0 0 0 3 7 (56241106166754) false).map Grid.toRows)
private def box27686_28_gram1200_left : Option (Grid 12) := box27686_28_gram1200_leftRows.map Grid.ofRows
private theorem box27686_28_gram1200_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1200_run0 0 0 3 7 (56241106166754) false = box27686_28_gram1200_left := by decide +kernel

private def box27686_28_gram1200_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1200_run0 0 0 3 7 (56241106166754) true).map Grid.toRows)
private def box27686_28_gram1200_right : Option (Grid 12) := box27686_28_gram1200_rightRows.map Grid.ofRows
private theorem box27686_28_gram1200_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1200_run0 0 0 3 7 (56241106166754) true = box27686_28_gram1200_right := by decide +kernel

private def box27686_28_gram1201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1200_left.bind (run row27686Orientation.signs 20 0x907497834081847187908490981084a7917484939783807387a19871974087a3a341403143717031))).map Grid.toRows)
private def box27686_28_gram1201_run0 : Option (Grid 12) := box27686_28_gram1201_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1201_run0_eq : (box27686_28_gram1200_left.bind (run row27686Orientation.signs 20 0x907497834081847187908490981084a7917484939783807387a19871974087a3a341403143717031)) = box27686_28_gram1201_run0 := by decide +kernel

private theorem box27686_28_gram1201_run : box27686_28_gram1200_left.bind (run row27686Orientation.signs 20 0x907497834081847187908490981084a7917484939783807387a19871974087a3a341403143717031) = box27686_28_gram1201_run0 :=
  box27686_28_gram1201_run0_eq

def box27686_28_gram1201 : Tree 12 := .close 20 0x907497834081847187908490981084a7917484939783807387a19871974087a3a341403143717031
private theorem box27686_28_gram1201_checked : box27686_28_gram1201.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1200_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1201_run (by decide +kernel)

private def box27686_28_gram1202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1200_right.bind (run row27686Orientation.signs 6 0x974040319173507343717031))).map Grid.toRows)
private def box27686_28_gram1202_run0 : Option (Grid 12) := box27686_28_gram1202_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1202_run0_eq : (box27686_28_gram1200_right.bind (run row27686Orientation.signs 6 0x974040319173507343717031)) = box27686_28_gram1202_run0 := by decide +kernel

private theorem box27686_28_gram1202_run : box27686_28_gram1200_right.bind (run row27686Orientation.signs 6 0x974040319173507343717031) = box27686_28_gram1202_run0 :=
  box27686_28_gram1202_run0_eq

private def box27686_28_gram1202_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1202_run0 0 0 1 10 (85142843986937) false).map Grid.toRows)
private def box27686_28_gram1202_left : Option (Grid 12) := box27686_28_gram1202_leftRows.map Grid.ofRows
private theorem box27686_28_gram1202_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1202_run0 0 0 1 10 (85142843986937) false = box27686_28_gram1202_left := by decide +kernel

private def box27686_28_gram1202_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1202_run0 0 0 1 10 (85142843986937) true).map Grid.toRows)
private def box27686_28_gram1202_right : Option (Grid 12) := box27686_28_gram1202_rightRows.map Grid.ofRows
private theorem box27686_28_gram1202_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1202_run0 0 0 1 10 (85142843986937) true = box27686_28_gram1202_right := by decide +kernel

private def box27686_28_gram1203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1202_left.bind (run row27686Orientation.signs 10 0x84a084909870a073807387a187a3a471a051a341))).map Grid.toRows)
private def box27686_28_gram1203_run0 : Option (Grid 12) := box27686_28_gram1203_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1203_run0_eq : (box27686_28_gram1202_left.bind (run row27686Orientation.signs 10 0x84a084909870a073807387a187a3a471a051a341)) = box27686_28_gram1203_run0 := by decide +kernel

private theorem box27686_28_gram1203_run : box27686_28_gram1202_left.bind (run row27686Orientation.signs 10 0x84a084909870a073807387a187a3a471a051a341) = box27686_28_gram1203_run0 :=
  box27686_28_gram1203_run0_eq

def box27686_28_gram1203 : Tree 12 := .close 10 0x84a084909870a073807387a187a3a471a051a341
private theorem box27686_28_gram1203_checked : box27686_28_gram1203.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1202_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1203_run (by decide +kernel)

private def box27686_28_gram1204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1202_right.bind (run row27686Orientation.signs 15 0x9174978387a198a0983087a3a983a07380739871a34187a3a471a051a341))).map Grid.toRows)
private def box27686_28_gram1204_run0 : Option (Grid 12) := box27686_28_gram1204_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1204_run0_eq : (box27686_28_gram1202_right.bind (run row27686Orientation.signs 15 0x9174978387a198a0983087a3a983a07380739871a34187a3a471a051a341)) = box27686_28_gram1204_run0 := by decide +kernel

private theorem box27686_28_gram1204_run : box27686_28_gram1202_right.bind (run row27686Orientation.signs 15 0x9174978387a198a0983087a3a983a07380739871a34187a3a471a051a341) = box27686_28_gram1204_run0 :=
  box27686_28_gram1204_run0_eq

def box27686_28_gram1204 : Tree 12 := .close 15 0x9174978387a198a0983087a3a983a07380739871a34187a3a471a051a341
private theorem box27686_28_gram1204_checked : box27686_28_gram1204.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1202_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1204_run (by decide +kernel)

def box27686_28_gram1202 : Tree 12 := .split 6 0x974040319173507343717031 1 10 (85142843986937) box27686_28_gram1203 box27686_28_gram1204
private theorem box27686_28_gram1202_checked : box27686_28_gram1202.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1200_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1202_run box27686_28_gram1202_left_eq box27686_28_gram1202_right_eq box27686_28_gram1203_checked box27686_28_gram1204_checked

def box27686_28_gram1200 : Tree 12 := .split 7 0x4351a9419741917375a154a1a471 3 7 (56241106166754) box27686_28_gram1201 box27686_28_gram1202
private theorem box27686_28_gram1200_checked : box27686_28_gram1200.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1199_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1200_run box27686_28_gram1200_left_eq box27686_28_gram1200_right_eq box27686_28_gram1201_checked box27686_28_gram1202_checked

private def box27686_28_gram1205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1199_right.bind (run row27686Orientation.signs 3 0x435154a1a471))).map Grid.toRows)
private def box27686_28_gram1205_run0 : Option (Grid 12) := box27686_28_gram1205_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1205_run0_eq : (box27686_28_gram1199_right.bind (run row27686Orientation.signs 3 0x435154a1a471)) = box27686_28_gram1205_run0 := by decide +kernel

private theorem box27686_28_gram1205_run : box27686_28_gram1199_right.bind (run row27686Orientation.signs 3 0x435154a1a471) = box27686_28_gram1205_run0 :=
  box27686_28_gram1205_run0_eq

private def box27686_28_gram1205_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1205_run0 0 0 3 7 (56241106166754) false).map Grid.toRows)
private def box27686_28_gram1205_left : Option (Grid 12) := box27686_28_gram1205_leftRows.map Grid.ofRows
private theorem box27686_28_gram1205_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1205_run0 0 0 3 7 (56241106166754) false = box27686_28_gram1205_left := by decide +kernel

private def box27686_28_gram1205_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1205_run0 0 0 3 7 (56241106166754) true).map Grid.toRows)
private def box27686_28_gram1205_right : Option (Grid 12) := box27686_28_gram1205_rightRows.map Grid.ofRows
private theorem box27686_28_gram1205_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1205_run0 0 0 3 7 (56241106166754) true = box27686_28_gram1205_right := by decide +kernel

private def box27686_28_gram1206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1205_left.bind (run row27686Orientation.signs 14 0x91749783917387a181909810917497839830807387a187a3a3717031))).map Grid.toRows)
private def box27686_28_gram1206_run0 : Option (Grid 12) := box27686_28_gram1206_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1206_run0_eq : (box27686_28_gram1205_left.bind (run row27686Orientation.signs 14 0x91749783917387a181909810917497839830807387a187a3a3717031)) = box27686_28_gram1206_run0 := by decide +kernel

private theorem box27686_28_gram1206_run : box27686_28_gram1205_left.bind (run row27686Orientation.signs 14 0x91749783917387a181909810917497839830807387a187a3a3717031) = box27686_28_gram1206_run0 :=
  box27686_28_gram1206_run0_eq

def box27686_28_gram1206 : Tree 12 := .close 14 0x91749783917387a181909810917497839830807387a187a3a3717031
private theorem box27686_28_gram1206_checked : box27686_28_gram1206.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1205_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1206_run (by decide +kernel)

private def box27686_28_gram1207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1205_right.bind (run row27686Orientation.signs 25 0xa981a971a94197318190918098107194917481749783874184a0849091809830a073807387a1403187a38493a37143717031))).map Grid.toRows)
private def box27686_28_gram1207_run0 : Option (Grid 12) := box27686_28_gram1207_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1207_run0_eq : (box27686_28_gram1205_right.bind (run row27686Orientation.signs 25 0xa981a971a94197318190918098107194917481749783874184a0849091809830a073807387a1403187a38493a37143717031)) = box27686_28_gram1207_run0 := by decide +kernel

private theorem box27686_28_gram1207_run : box27686_28_gram1205_right.bind (run row27686Orientation.signs 25 0xa981a971a94197318190918098107194917481749783874184a0849091809830a073807387a1403187a38493a37143717031) = box27686_28_gram1207_run0 :=
  box27686_28_gram1207_run0_eq

def box27686_28_gram1207 : Tree 12 := .close 25 0xa981a971a94197318190918098107194917481749783874184a0849091809830a073807387a1403187a38493a37143717031
private theorem box27686_28_gram1207_checked : box27686_28_gram1207.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1205_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1207_run (by decide +kernel)

def box27686_28_gram1205 : Tree 12 := .split 3 0x435154a1a471 3 7 (56241106166754) box27686_28_gram1206 box27686_28_gram1207
private theorem box27686_28_gram1205_checked : box27686_28_gram1205.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1199_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1205_run box27686_28_gram1205_left_eq box27686_28_gram1205_right_eq box27686_28_gram1206_checked box27686_28_gram1207_checked

def box27686_28_gram1199 : Tree 12 := .split 0 0x0 1 7 (-95430533265393) box27686_28_gram1200 box27686_28_gram1205
private theorem box27686_28_gram1199_checked : box27686_28_gram1199.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1198_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1199_run box27686_28_gram1199_left_eq box27686_28_gram1199_right_eq box27686_28_gram1200_checked box27686_28_gram1205_checked

private theorem box27686_28_gram1208_run : box27686_28_gram1198_right.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram1198_right :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram1198_right

private def box27686_28_gram1208_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1198_right 0 0 1 7 (-95430533265393) false).map Grid.toRows)
private def box27686_28_gram1208_left : Option (Grid 12) := box27686_28_gram1208_leftRows.map Grid.ofRows
private theorem box27686_28_gram1208_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1198_right 0 0 1 7 (-95430533265393) false = box27686_28_gram1208_left := by decide +kernel

private def box27686_28_gram1208_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1198_right 0 0 1 7 (-95430533265393) true).map Grid.toRows)
private def box27686_28_gram1208_right : Option (Grid 12) := box27686_28_gram1208_rightRows.map Grid.ofRows
private theorem box27686_28_gram1208_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1198_right 0 0 1 7 (-95430533265393) true = box27686_28_gram1208_right := by decide +kernel

private def box27686_28_gram1209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1208_left.bind (run row27686Orientation.signs 7 0x4351a9419741917375a154a1a471))).map Grid.toRows)
private def box27686_28_gram1209_run0 : Option (Grid 12) := box27686_28_gram1209_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1209_run0_eq : (box27686_28_gram1208_left.bind (run row27686Orientation.signs 7 0x4351a9419741917375a154a1a471)) = box27686_28_gram1209_run0 := by decide +kernel

private theorem box27686_28_gram1209_run : box27686_28_gram1208_left.bind (run row27686Orientation.signs 7 0x4351a9419741917375a154a1a471) = box27686_28_gram1209_run0 :=
  box27686_28_gram1209_run0_eq

private def box27686_28_gram1209_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1209_run0 0 0 3 7 (56241106166754) false).map Grid.toRows)
private def box27686_28_gram1209_left : Option (Grid 12) := box27686_28_gram1209_leftRows.map Grid.ofRows
private theorem box27686_28_gram1209_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1209_run0 0 0 3 7 (56241106166754) false = box27686_28_gram1209_left := by decide +kernel

private def box27686_28_gram1209_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1209_run0 0 0 3 7 (56241106166754) true).map Grid.toRows)
private def box27686_28_gram1209_right : Option (Grid 12) := box27686_28_gram1209_rightRows.map Grid.ofRows
private theorem box27686_28_gram1209_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1209_run0 0 0 3 7 (56241106166754) true = box27686_28_gram1209_right := by decide +kernel

private def box27686_28_gram1210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1209_left.bind (run row27686Orientation.signs 5 0x97404031507343717031))).map Grid.toRows)
private def box27686_28_gram1210_run0 : Option (Grid 12) := box27686_28_gram1210_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1210_run0_eq : (box27686_28_gram1209_left.bind (run row27686Orientation.signs 5 0x97404031507343717031)) = box27686_28_gram1210_run0 := by decide +kernel

private theorem box27686_28_gram1210_run : box27686_28_gram1209_left.bind (run row27686Orientation.signs 5 0x97404031507343717031) = box27686_28_gram1210_run0 :=
  box27686_28_gram1210_run0_eq

private def box27686_28_gram1210_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1210_run0 0 0 1 10 (107688636678228) false).map Grid.toRows)
private def box27686_28_gram1210_left : Option (Grid 12) := box27686_28_gram1210_leftRows.map Grid.ofRows
private theorem box27686_28_gram1210_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1210_run0 0 0 1 10 (107688636678228) false = box27686_28_gram1210_left := by decide +kernel

private def box27686_28_gram1210_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1210_run0 0 0 1 10 (107688636678228) true).map Grid.toRows)
private def box27686_28_gram1210_right : Option (Grid 12) := box27686_28_gram1210_rightRows.map Grid.ofRows
private theorem box27686_28_gram1210_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1210_run0 0 0 1 10 (107688636678228) true = box27686_28_gram1210_right := by decide +kernel

private def box27686_28_gram1211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1210_left.bind (run row27686Orientation.signs 15 0x7193978387a18190981091749783807387a1987087a380a3a073a051a341))).map Grid.toRows)
private def box27686_28_gram1211_run0 : Option (Grid 12) := box27686_28_gram1211_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1211_run0_eq : (box27686_28_gram1210_left.bind (run row27686Orientation.signs 15 0x7193978387a18190981091749783807387a1987087a380a3a073a051a341)) = box27686_28_gram1211_run0 := by decide +kernel

private theorem box27686_28_gram1211_run : box27686_28_gram1210_left.bind (run row27686Orientation.signs 15 0x7193978387a18190981091749783807387a1987087a380a3a073a051a341) = box27686_28_gram1211_run0 :=
  box27686_28_gram1211_run0_eq

def box27686_28_gram1211 : Tree 12 := .close 15 0x7193978387a18190981091749783807387a1987087a380a3a073a051a341
private theorem box27686_28_gram1211_checked : box27686_28_gram1211.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1210_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1211_run (by decide +kernel)

private def box27686_28_gram1212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1210_right.bind (run row27686Orientation.signs 27 0xa094a084a983a091a341903184a0a490849091748493a98397839173807387a198a087a3a983a07380739871a34187a3a471a051a341))).map Grid.toRows)
private def box27686_28_gram1212_run0 : Option (Grid 12) := box27686_28_gram1212_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1212_run0_eq : (box27686_28_gram1210_right.bind (run row27686Orientation.signs 27 0xa094a084a983a091a341903184a0a490849091748493a98397839173807387a198a087a3a983a07380739871a34187a3a471a051a341)) = box27686_28_gram1212_run0 := by decide +kernel

private theorem box27686_28_gram1212_run : box27686_28_gram1210_right.bind (run row27686Orientation.signs 27 0xa094a084a983a091a341903184a0a490849091748493a98397839173807387a198a087a3a983a07380739871a34187a3a471a051a341) = box27686_28_gram1212_run0 :=
  box27686_28_gram1212_run0_eq

def box27686_28_gram1212 : Tree 12 := .close 27 0xa094a084a983a091a341903184a0a490849091748493a98397839173807387a198a087a3a983a07380739871a34187a3a471a051a341
private theorem box27686_28_gram1212_checked : box27686_28_gram1212.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1210_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1212_run (by decide +kernel)

def box27686_28_gram1210 : Tree 12 := .split 5 0x97404031507343717031 1 10 (107688636678228) box27686_28_gram1211 box27686_28_gram1212
private theorem box27686_28_gram1210_checked : box27686_28_gram1210.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1209_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1210_run box27686_28_gram1210_left_eq box27686_28_gram1210_right_eq box27686_28_gram1211_checked box27686_28_gram1212_checked

private def box27686_28_gram1213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1209_right.bind (run row27686Orientation.signs 4 0x9173507343717031))).map Grid.toRows)
private def box27686_28_gram1213_run0 : Option (Grid 12) := box27686_28_gram1213_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1213_run0_eq : (box27686_28_gram1209_right.bind (run row27686Orientation.signs 4 0x9173507343717031)) = box27686_28_gram1213_run0 := by decide +kernel

private theorem box27686_28_gram1213_run : box27686_28_gram1209_right.bind (run row27686Orientation.signs 4 0x9173507343717031) = box27686_28_gram1213_run0 :=
  box27686_28_gram1213_run0_eq

private def box27686_28_gram1213_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1213_run0 0 0 1 10 (107688636678228) false).map Grid.toRows)
private def box27686_28_gram1213_left : Option (Grid 12) := box27686_28_gram1213_leftRows.map Grid.ofRows
private theorem box27686_28_gram1213_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1213_run0 0 0 1 10 (107688636678228) false = box27686_28_gram1213_left := by decide +kernel

private def box27686_28_gram1213_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1213_run0 0 0 1 10 (107688636678228) true).map Grid.toRows)
private def box27686_28_gram1213_right : Option (Grid 12) := box27686_28_gram1213_rightRows.map Grid.ofRows
private theorem box27686_28_gram1213_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1213_run0 0 0 1 10 (107688636678228) true = box27686_28_gram1213_right := by decide +kernel

private def box27686_28_gram1214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1213_left.bind (run row27686Orientation.signs 19 0x9174978387a198a087a0a9408073983087a3a983a0738073a34187a34351a34154a1a471a051))).map Grid.toRows)
private def box27686_28_gram1214_run0 : Option (Grid 12) := box27686_28_gram1214_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1214_run0_eq : (box27686_28_gram1213_left.bind (run row27686Orientation.signs 19 0x9174978387a198a087a0a9408073983087a3a983a0738073a34187a34351a34154a1a471a051)) = box27686_28_gram1214_run0 := by decide +kernel

private theorem box27686_28_gram1214_run : box27686_28_gram1213_left.bind (run row27686Orientation.signs 19 0x9174978387a198a087a0a9408073983087a3a983a0738073a34187a34351a34154a1a471a051) = box27686_28_gram1214_run0 :=
  box27686_28_gram1214_run0_eq

def box27686_28_gram1214 : Tree 12 := .close 19 0x9174978387a198a087a0a9408073983087a3a983a0738073a34187a34351a34154a1a471a051
private theorem box27686_28_gram1214_checked : box27686_28_gram1214.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1213_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1214_run (by decide +kernel)

private def box27686_28_gram1215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1213_right.bind (run row27686Orientation.signs 28 0x93a8a39898a3a983a341a490a39898a3a983a341a49098408493a98398a084a098308073a94087a3a073a34140318451435154a1a471a051))).map Grid.toRows)
private def box27686_28_gram1215_run0 : Option (Grid 12) := box27686_28_gram1215_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1215_run0_eq : (box27686_28_gram1213_right.bind (run row27686Orientation.signs 28 0x93a8a39898a3a983a341a490a39898a3a983a341a49098408493a98398a084a098308073a94087a3a073a34140318451435154a1a471a051)) = box27686_28_gram1215_run0 := by decide +kernel

private theorem box27686_28_gram1215_run : box27686_28_gram1213_right.bind (run row27686Orientation.signs 28 0x93a8a39898a3a983a341a490a39898a3a983a341a49098408493a98398a084a098308073a94087a3a073a34140318451435154a1a471a051) = box27686_28_gram1215_run0 :=
  box27686_28_gram1215_run0_eq

def box27686_28_gram1215 : Tree 12 := .close 28 0x93a8a39898a3a983a341a490a39898a3a983a341a49098408493a98398a084a098308073a94087a3a073a34140318451435154a1a471a051
private theorem box27686_28_gram1215_checked : box27686_28_gram1215.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1213_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1215_run (by decide +kernel)

def box27686_28_gram1213 : Tree 12 := .split 4 0x9173507343717031 1 10 (107688636678228) box27686_28_gram1214 box27686_28_gram1215
private theorem box27686_28_gram1213_checked : box27686_28_gram1213.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1209_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1213_run box27686_28_gram1213_left_eq box27686_28_gram1213_right_eq box27686_28_gram1214_checked box27686_28_gram1215_checked

def box27686_28_gram1209 : Tree 12 := .split 7 0x4351a9419741917375a154a1a471 3 7 (56241106166754) box27686_28_gram1210 box27686_28_gram1213
private theorem box27686_28_gram1209_checked : box27686_28_gram1209.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1208_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1209_run box27686_28_gram1209_left_eq box27686_28_gram1209_right_eq box27686_28_gram1210_checked box27686_28_gram1213_checked

private def box27686_28_gram1216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1208_right.bind (run row27686Orientation.signs 4 0x43a775a1a471a371))).map Grid.toRows)
private def box27686_28_gram1216_run0 : Option (Grid 12) := box27686_28_gram1216_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1216_run0_eq : (box27686_28_gram1208_right.bind (run row27686Orientation.signs 4 0x43a775a1a471a371)) = box27686_28_gram1216_run0 := by decide +kernel

private theorem box27686_28_gram1216_run : box27686_28_gram1208_right.bind (run row27686Orientation.signs 4 0x43a775a1a471a371) = box27686_28_gram1216_run0 :=
  box27686_28_gram1216_run0_eq

private def box27686_28_gram1216_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1216_run0 0 0 3 7 (56241106166754) false).map Grid.toRows)
private def box27686_28_gram1216_left : Option (Grid 12) := box27686_28_gram1216_leftRows.map Grid.ofRows
private theorem box27686_28_gram1216_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1216_run0 0 0 3 7 (56241106166754) false = box27686_28_gram1216_left := by decide +kernel

private def box27686_28_gram1216_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1216_run0 0 0 3 7 (56241106166754) true).map Grid.toRows)
private def box27686_28_gram1216_right : Option (Grid 12) := box27686_28_gram1216_rightRows.map Grid.ofRows
private theorem box27686_28_gram1216_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1216_run0 0 0 3 7 (56241106166754) true = box27686_28_gram1216_right := by decide +kernel

private def box27686_28_gram1217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1216_left.bind (run row27686Orientation.signs 4 0x4031507343717031))).map Grid.toRows)
private def box27686_28_gram1217_run0 : Option (Grid 12) := box27686_28_gram1217_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1217_run0_eq : (box27686_28_gram1216_left.bind (run row27686Orientation.signs 4 0x4031507343717031)) = box27686_28_gram1217_run0 := by decide +kernel

private theorem box27686_28_gram1217_run : box27686_28_gram1216_left.bind (run row27686Orientation.signs 4 0x4031507343717031) = box27686_28_gram1217_run0 :=
  box27686_28_gram1217_run0_eq

private def box27686_28_gram1217_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1217_run0 0 0 1 10 (107688636678228) false).map Grid.toRows)
private def box27686_28_gram1217_left : Option (Grid 12) := box27686_28_gram1217_leftRows.map Grid.ofRows
private theorem box27686_28_gram1217_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1217_run0 0 0 1 10 (107688636678228) false = box27686_28_gram1217_left := by decide +kernel

private def box27686_28_gram1217_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1217_run0 0 0 1 10 (107688636678228) true).map Grid.toRows)
private def box27686_28_gram1217_right : Option (Grid 12) := box27686_28_gram1217_rightRows.map Grid.ofRows
private theorem box27686_28_gram1217_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1217_run0 0 0 1 10 (107688636678228) true = box27686_28_gram1217_right := by decide +kernel

private def box27686_28_gram1218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1217_left.bind (run row27686Orientation.signs 27 0x981091749783807387a181939173984091748493978384a1847198a084a0a9409830a9838473a073807387a1a34187a3a471a941a341))).map Grid.toRows)
private def box27686_28_gram1218_run0 : Option (Grid 12) := box27686_28_gram1218_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1218_run0_eq : (box27686_28_gram1217_left.bind (run row27686Orientation.signs 27 0x981091749783807387a181939173984091748493978384a1847198a084a0a9409830a9838473a073807387a1a34187a3a471a941a341)) = box27686_28_gram1218_run0 := by decide +kernel

private theorem box27686_28_gram1218_run : box27686_28_gram1217_left.bind (run row27686Orientation.signs 27 0x981091749783807387a181939173984091748493978384a1847198a084a0a9409830a9838473a073807387a1a34187a3a471a941a341) = box27686_28_gram1218_run0 :=
  box27686_28_gram1218_run0_eq

def box27686_28_gram1218 : Tree 12 := .close 27 0x981091749783807387a181939173984091748493978384a1847198a084a0a9409830a9838473a073807387a1a34187a3a471a941a341
private theorem box27686_28_gram1218_checked : box27686_28_gram1218.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1217_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1218_run (by decide +kernel)

private def box27686_28_gram1219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1217_right.bind (run row27686Orientation.signs 15 0x98408493984084a0807387a1843087a3a0738073a34187a3a471a051a341))).map Grid.toRows)
private def box27686_28_gram1219_run0 : Option (Grid 12) := box27686_28_gram1219_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1219_run0_eq : (box27686_28_gram1217_right.bind (run row27686Orientation.signs 15 0x98408493984084a0807387a1843087a3a0738073a34187a3a471a051a341)) = box27686_28_gram1219_run0 := by decide +kernel

private theorem box27686_28_gram1219_run : box27686_28_gram1217_right.bind (run row27686Orientation.signs 15 0x98408493984084a0807387a1843087a3a0738073a34187a3a471a051a341) = box27686_28_gram1219_run0 :=
  box27686_28_gram1219_run0_eq

private def box27686_28_gram1219_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1219_run0 0 0 1 7 (-84321838097613) false).map Grid.toRows)
private def box27686_28_gram1219_left : Option (Grid 12) := box27686_28_gram1219_leftRows.map Grid.ofRows
private theorem box27686_28_gram1219_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1219_run0 0 0 1 7 (-84321838097613) false = box27686_28_gram1219_left := by decide +kernel

private def box27686_28_gram1219_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1219_run0 0 0 1 7 (-84321838097613) true).map Grid.toRows)
private def box27686_28_gram1219_right : Option (Grid 12) := box27686_28_gram1219_rightRows.map Grid.ofRows
private theorem box27686_28_gram1219_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1219_run0 0 0 1 7 (-84321838097613) true = box27686_28_gram1219_right := by decide +kernel

private def box27686_28_gram1220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1219_left.bind (run row27686Orientation.signs 9 0xa094a084a983a3418493a073a47143717031))).map Grid.toRows)
private def box27686_28_gram1220_run0 : Option (Grid 12) := box27686_28_gram1220_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1220_run0_eq : (box27686_28_gram1219_left.bind (run row27686Orientation.signs 9 0xa094a084a983a3418493a073a47143717031)) = box27686_28_gram1220_run0 := by decide +kernel

private theorem box27686_28_gram1220_run : box27686_28_gram1219_left.bind (run row27686Orientation.signs 9 0xa094a084a983a3418493a073a47143717031) = box27686_28_gram1220_run0 :=
  box27686_28_gram1220_run0_eq

def box27686_28_gram1220 : Tree 12 := .close 9 0xa094a084a983a3418493a073a47143717031
private theorem box27686_28_gram1220_checked : box27686_28_gram1220.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1219_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1220_run (by decide +kernel)

private def box27686_28_gram1221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1219_right.bind (run row27686Orientation.signs 32 0x91a8a974819397839873917387a1a48197319174819397839873917387a197409174819397839173917498a387a397839843847170518741a34150414031a94087a38493a98375a154a1a471a3714371))).map Grid.toRows)
private def box27686_28_gram1221_run0 : Option (Grid 12) := box27686_28_gram1221_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1221_run0_eq : (box27686_28_gram1219_right.bind (run row27686Orientation.signs 32 0x91a8a974819397839873917387a1a48197319174819397839873917387a197409174819397839173917498a387a397839843847170518741a34150414031a94087a38493a98375a154a1a471a3714371)) = box27686_28_gram1221_run0 := by decide +kernel

private def box27686_28_gram1221_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1221_run0.bind (run row27686Orientation.signs 8 0x91a8a974819397839873917387a1a481))).map Grid.toRows)
private def box27686_28_gram1221_run32 : Option (Grid 12) := box27686_28_gram1221_run32Rows.map Grid.ofRows
private theorem box27686_28_gram1221_run32_eq : (box27686_28_gram1221_run0.bind (run row27686Orientation.signs 8 0x91a8a974819397839873917387a1a481)) = box27686_28_gram1221_run32 := by decide +kernel

private theorem box27686_28_gram1221_run : box27686_28_gram1219_right.bind (run row27686Orientation.signs 40 0x91a8a974819397839873917387a1a48197319174819397839873917387a197409174819397839173917498a387a397839843847170518741a34150414031a94087a38493a98375a154a1a471a3714371) = box27686_28_gram1221_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x91a8a974819397839873917387a1a48197319174819397839873917387a197409174819397839173917498a387a397839843847170518741a34150414031a94087a38493a98375a154a1a471a3714371 box27686_28_gram1221_run0_eq (box27686_28_gram1221_run32_eq)

def box27686_28_gram1221 : Tree 12 := .close 40 0x91a8a974819397839873917387a1a48197319174819397839873917387a197409174819397839173917498a387a397839843847170518741a34150414031a94087a38493a98375a154a1a471a3714371
private theorem box27686_28_gram1221_checked : box27686_28_gram1221.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1219_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1221_run (by decide +kernel)

def box27686_28_gram1219 : Tree 12 := .split 15 0x98408493984084a0807387a1843087a3a0738073a34187a3a471a051a341 1 7 (-84321838097613) box27686_28_gram1220 box27686_28_gram1221
private theorem box27686_28_gram1219_checked : box27686_28_gram1219.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1217_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1219_run box27686_28_gram1219_left_eq box27686_28_gram1219_right_eq box27686_28_gram1220_checked box27686_28_gram1221_checked

def box27686_28_gram1217 : Tree 12 := .split 4 0x4031507343717031 1 10 (107688636678228) box27686_28_gram1218 box27686_28_gram1219
private theorem box27686_28_gram1217_checked : box27686_28_gram1217.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1216_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1217_run box27686_28_gram1217_left_eq box27686_28_gram1217_right_eq box27686_28_gram1218_checked box27686_28_gram1219_checked

private def box27686_28_gram1222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1216_right.bind (run row27686Orientation.signs 5 0x40318493507343717031))).map Grid.toRows)
private def box27686_28_gram1222_run0 : Option (Grid 12) := box27686_28_gram1222_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1222_run0_eq : (box27686_28_gram1216_right.bind (run row27686Orientation.signs 5 0x40318493507343717031)) = box27686_28_gram1222_run0 := by decide +kernel

private theorem box27686_28_gram1222_run : box27686_28_gram1216_right.bind (run row27686Orientation.signs 5 0x40318493507343717031) = box27686_28_gram1222_run0 :=
  box27686_28_gram1222_run0_eq

private def box27686_28_gram1222_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1222_run0 0 0 1 10 (107688636678228) false).map Grid.toRows)
private def box27686_28_gram1222_left : Option (Grid 12) := box27686_28_gram1222_leftRows.map Grid.ofRows
private theorem box27686_28_gram1222_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1222_run0 0 0 1 10 (107688636678228) false = box27686_28_gram1222_left := by decide +kernel

private def box27686_28_gram1222_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1222_run0 0 0 1 10 (107688636678228) true).map Grid.toRows)
private def box27686_28_gram1222_right : Option (Grid 12) := box27686_28_gram1222_rightRows.map Grid.ofRows
private theorem box27686_28_gram1222_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1222_run0 0 0 1 10 (107688636678228) true = box27686_28_gram1222_right := by decide +kernel

private def box27686_28_gram1223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1222_left.bind (run row27686Orientation.signs 31 0x87a18741849071a88793819398739173807387a19731903181909180981091749783874198a084a08490a9409830a073807387a187a3a471a371a051a941))).map Grid.toRows)
private def box27686_28_gram1223_run0 : Option (Grid 12) := box27686_28_gram1223_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1223_run0_eq : (box27686_28_gram1222_left.bind (run row27686Orientation.signs 31 0x87a18741849071a88793819398739173807387a19731903181909180981091749783874198a084a08490a9409830a073807387a187a3a471a371a051a941)) = box27686_28_gram1223_run0 := by decide +kernel

private theorem box27686_28_gram1223_run : box27686_28_gram1222_left.bind (run row27686Orientation.signs 31 0x87a18741849071a88793819398739173807387a19731903181909180981091749783874198a084a08490a9409830a073807387a187a3a471a371a051a941) = box27686_28_gram1223_run0 :=
  box27686_28_gram1223_run0_eq

def box27686_28_gram1223 : Tree 12 := .close 31 0x87a18741849071a88793819398739173807387a19731903181909180981091749783874198a084a08490a9409830a073807387a187a3a471a371a051a941
private theorem box27686_28_gram1223_checked : box27686_28_gram1223.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1222_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1223_run (by decide +kernel)

private def box27686_28_gram1224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1222_right.bind (run row27686Orientation.signs 5 0x87a3a941a341a471a051))).map Grid.toRows)
private def box27686_28_gram1224_run0 : Option (Grid 12) := box27686_28_gram1224_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1224_run0_eq : (box27686_28_gram1222_right.bind (run row27686Orientation.signs 5 0x87a3a941a341a471a051)) = box27686_28_gram1224_run0 := by decide +kernel

private theorem box27686_28_gram1224_run : box27686_28_gram1222_right.bind (run row27686Orientation.signs 5 0x87a3a941a341a471a051) = box27686_28_gram1224_run0 :=
  box27686_28_gram1224_run0_eq

private def box27686_28_gram1224_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1224_run0 0 0 1 7 (-84321838097613) false).map Grid.toRows)
private def box27686_28_gram1224_left : Option (Grid 12) := box27686_28_gram1224_leftRows.map Grid.ofRows
private theorem box27686_28_gram1224_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1224_run0 0 0 1 7 (-84321838097613) false = box27686_28_gram1224_left := by decide +kernel

private def box27686_28_gram1224_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1224_run0 0 0 1 7 (-84321838097613) true).map Grid.toRows)
private def box27686_28_gram1224_right : Option (Grid 12) := box27686_28_gram1224_rightRows.map Grid.ofRows
private theorem box27686_28_gram1224_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1224_run0 0 0 1 7 (-84321838097613) true = box27686_28_gram1224_right := by decide +kernel

private def box27686_28_gram1225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1224_left.bind (run row27686Orientation.signs 19 0xa91090a4a0949174a983978387a1a34198a0a940984084a787a3a0738073a471a37143717031))).map Grid.toRows)
private def box27686_28_gram1225_run0 : Option (Grid 12) := box27686_28_gram1225_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1225_run0_eq : (box27686_28_gram1224_left.bind (run row27686Orientation.signs 19 0xa91090a4a0949174a983978387a1a34198a0a940984084a787a3a0738073a471a37143717031)) = box27686_28_gram1225_run0 := by decide +kernel

private theorem box27686_28_gram1225_run : box27686_28_gram1224_left.bind (run row27686Orientation.signs 19 0xa91090a4a0949174a983978387a1a34198a0a940984084a787a3a0738073a471a37143717031) = box27686_28_gram1225_run0 :=
  box27686_28_gram1225_run0_eq

def box27686_28_gram1225 : Tree 12 := .close 19 0xa91090a4a0949174a983978387a1a34198a0a940984084a787a3a0738073a471a37143717031
private theorem box27686_28_gram1225_checked : box27686_28_gram1225.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1224_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1225_run (by decide +kernel)

private def box27686_28_gram1226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1224_right.bind (run row27686Orientation.signs 32 0x91a8a9749174819397839873917387a1a4819731917481939783917387a184a18741917484938193a98397839843847198a084a0a940914087a38493a0738073a3414031981087a380739143a471a3714371))).map Grid.toRows)
private def box27686_28_gram1226_run0 : Option (Grid 12) := box27686_28_gram1226_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1226_run0_eq : (box27686_28_gram1224_right.bind (run row27686Orientation.signs 32 0x91a8a9749174819397839873917387a1a4819731917481939783917387a184a18741917484938193a98397839843847198a084a0a940914087a38493a0738073a3414031981087a380739143a471a3714371)) = box27686_28_gram1226_run0 := by decide +kernel

private def box27686_28_gram1226_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1226_run0.bind (run row27686Orientation.signs 9 0x91a8a9749174819397839873917387a1a481))).map Grid.toRows)
private def box27686_28_gram1226_run32 : Option (Grid 12) := box27686_28_gram1226_run32Rows.map Grid.ofRows
private theorem box27686_28_gram1226_run32_eq : (box27686_28_gram1226_run0.bind (run row27686Orientation.signs 9 0x91a8a9749174819397839873917387a1a481)) = box27686_28_gram1226_run32 := by decide +kernel

private theorem box27686_28_gram1226_run : box27686_28_gram1224_right.bind (run row27686Orientation.signs 41 0x91a8a9749174819397839873917387a1a4819731917481939783917387a184a18741917484938193a98397839843847198a084a0a940914087a38493a0738073a3414031981087a380739143a471a3714371) = box27686_28_gram1226_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x91a8a9749174819397839873917387a1a4819731917481939783917387a184a18741917484938193a98397839843847198a084a0a940914087a38493a0738073a3414031981087a380739143a471a3714371 box27686_28_gram1226_run0_eq (box27686_28_gram1226_run32_eq)

def box27686_28_gram1226 : Tree 12 := .close 41 0x91a8a9749174819397839873917387a1a4819731917481939783917387a184a18741917484938193a98397839843847198a084a0a940914087a38493a0738073a3414031981087a380739143a471a3714371
private theorem box27686_28_gram1226_checked : box27686_28_gram1226.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1224_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1226_run (by decide +kernel)

def box27686_28_gram1224 : Tree 12 := .split 5 0x87a3a941a341a471a051 1 7 (-84321838097613) box27686_28_gram1225 box27686_28_gram1226
private theorem box27686_28_gram1224_checked : box27686_28_gram1224.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1222_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1224_run box27686_28_gram1224_left_eq box27686_28_gram1224_right_eq box27686_28_gram1225_checked box27686_28_gram1226_checked

def box27686_28_gram1222 : Tree 12 := .split 5 0x40318493507343717031 1 10 (107688636678228) box27686_28_gram1223 box27686_28_gram1224
private theorem box27686_28_gram1222_checked : box27686_28_gram1222.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1216_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1222_run box27686_28_gram1222_left_eq box27686_28_gram1222_right_eq box27686_28_gram1223_checked box27686_28_gram1224_checked

def box27686_28_gram1216 : Tree 12 := .split 4 0x43a775a1a471a371 3 7 (56241106166754) box27686_28_gram1217 box27686_28_gram1222
private theorem box27686_28_gram1216_checked : box27686_28_gram1216.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1208_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1216_run box27686_28_gram1216_left_eq box27686_28_gram1216_right_eq box27686_28_gram1217_checked box27686_28_gram1222_checked

def box27686_28_gram1208 : Tree 12 := .split 0 0x0 1 7 (-95430533265393) box27686_28_gram1209 box27686_28_gram1216
private theorem box27686_28_gram1208_checked : box27686_28_gram1208.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1198_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1208_run box27686_28_gram1208_left_eq box27686_28_gram1208_right_eq box27686_28_gram1209_checked box27686_28_gram1216_checked

def box27686_28_gram1198 : Tree 12 := .split 0 0x0 1 10 (96415740332583) box27686_28_gram1199 box27686_28_gram1208
theorem box27686_28_gram1198_checked : box27686_28_gram1198.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1174_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1198_run box27686_28_gram1198_left_eq box27686_28_gram1198_right_eq box27686_28_gram1199_checked box27686_28_gram1208_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
