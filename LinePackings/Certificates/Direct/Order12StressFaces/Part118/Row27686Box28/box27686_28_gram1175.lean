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
private theorem box27686_28_gram1175_run : box27686_28_gram1174_left.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram1174_left :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram1174_left

private def box27686_28_gram1175_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1174_left 0 0 1 10 (96415740332583) false).map Grid.toRows)
private def box27686_28_gram1175_left : Option (Grid 12) := box27686_28_gram1175_leftRows.map Grid.ofRows
private theorem box27686_28_gram1175_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1174_left 0 0 1 10 (96415740332583) false = box27686_28_gram1175_left := by decide +kernel

private def box27686_28_gram1175_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1174_left 0 0 1 10 (96415740332583) true).map Grid.toRows)
private def box27686_28_gram1175_right : Option (Grid 12) := box27686_28_gram1175_rightRows.map Grid.ofRows
private theorem box27686_28_gram1175_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1174_left 0 0 1 10 (96415740332583) true = box27686_28_gram1175_right := by decide +kernel

private theorem box27686_28_gram1176_run : box27686_28_gram1175_left.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram1175_left :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram1175_left

private def box27686_28_gram1176_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1175_left 0 0 1 7 (-95430533265393) false).map Grid.toRows)
private def box27686_28_gram1176_left : Option (Grid 12) := box27686_28_gram1176_leftRows.map Grid.ofRows
private theorem box27686_28_gram1176_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1175_left 0 0 1 7 (-95430533265393) false = box27686_28_gram1176_left := by decide +kernel

private def box27686_28_gram1176_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1175_left 0 0 1 7 (-95430533265393) true).map Grid.toRows)
private def box27686_28_gram1176_right : Option (Grid 12) := box27686_28_gram1176_rightRows.map Grid.ofRows
private theorem box27686_28_gram1176_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1175_left 0 0 1 7 (-95430533265393) true = box27686_28_gram1176_right := by decide +kernel

private def box27686_28_gram1177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1176_left.bind (run row27686Orientation.signs 18 0x97317194917497839180984084a7807387a187a3a341403184934371435154a1a4717031))).map Grid.toRows)
private def box27686_28_gram1177_run0 : Option (Grid 12) := box27686_28_gram1177_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1177_run0_eq : (box27686_28_gram1176_left.bind (run row27686Orientation.signs 18 0x97317194917497839180984084a7807387a187a3a341403184934371435154a1a4717031)) = box27686_28_gram1177_run0 := by decide +kernel

private theorem box27686_28_gram1177_run : box27686_28_gram1176_left.bind (run row27686Orientation.signs 18 0x97317194917497839180984084a7807387a187a3a341403184934371435154a1a4717031) = box27686_28_gram1177_run0 :=
  box27686_28_gram1177_run0_eq

def box27686_28_gram1177 : Tree 12 := .close 18 0x97317194917497839180984084a7807387a187a3a341403184934371435154a1a4717031
private theorem box27686_28_gram1177_checked : box27686_28_gram1177.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1176_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1177_run (by decide +kernel)

private def box27686_28_gram1178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1176_right.bind (run row27686Orientation.signs 2 0x547175a1))).map Grid.toRows)
private def box27686_28_gram1178_run0 : Option (Grid 12) := box27686_28_gram1178_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1178_run0_eq : (box27686_28_gram1176_right.bind (run row27686Orientation.signs 2 0x547175a1)) = box27686_28_gram1178_run0 := by decide +kernel

private theorem box27686_28_gram1178_run : box27686_28_gram1176_right.bind (run row27686Orientation.signs 2 0x547175a1) = box27686_28_gram1178_run0 :=
  box27686_28_gram1178_run0_eq

private def box27686_28_gram1178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1178_run0 0 0 3 7 (32717475763326) false).map Grid.toRows)
private def box27686_28_gram1178_left : Option (Grid 12) := box27686_28_gram1178_leftRows.map Grid.ofRows
private theorem box27686_28_gram1178_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1178_run0 0 0 3 7 (32717475763326) false = box27686_28_gram1178_left := by decide +kernel

private def box27686_28_gram1178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1178_run0 0 0 3 7 (32717475763326) true).map Grid.toRows)
private def box27686_28_gram1178_right : Option (Grid 12) := box27686_28_gram1178_rightRows.map Grid.ofRows
private theorem box27686_28_gram1178_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1178_run0 0 0 3 7 (32717475763326) true = box27686_28_gram1178_right := by decide +kernel

private def box27686_28_gram1179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1178_left.bind (run row27686Orientation.signs 22 0x7193978387a18190981091749783807387a198408173807387a184718473817387a14371437587a3a3717031))).map Grid.toRows)
private def box27686_28_gram1179_run0 : Option (Grid 12) := box27686_28_gram1179_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1179_run0_eq : (box27686_28_gram1178_left.bind (run row27686Orientation.signs 22 0x7193978387a18190981091749783807387a198408173807387a184718473817387a14371437587a3a3717031)) = box27686_28_gram1179_run0 := by decide +kernel

private theorem box27686_28_gram1179_run : box27686_28_gram1178_left.bind (run row27686Orientation.signs 22 0x7193978387a18190981091749783807387a198408173807387a184718473817387a14371437587a3a3717031) = box27686_28_gram1179_run0 :=
  box27686_28_gram1179_run0_eq

def box27686_28_gram1179 : Tree 12 := .close 22 0x7193978387a18190981091749783807387a198408173807387a184718473817387a14371437587a3a3717031
private theorem box27686_28_gram1179_checked : box27686_28_gram1179.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1178_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1179_run (by decide +kernel)

private def box27686_28_gram1180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1178_right.bind (run row27686Orientation.signs 17 0x91749783917387a181909810917497839810917497839830807387a187a3a3717031))).map Grid.toRows)
private def box27686_28_gram1180_run0 : Option (Grid 12) := box27686_28_gram1180_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1180_run0_eq : (box27686_28_gram1178_right.bind (run row27686Orientation.signs 17 0x91749783917387a181909810917497839810917497839830807387a187a3a3717031)) = box27686_28_gram1180_run0 := by decide +kernel

private theorem box27686_28_gram1180_run : box27686_28_gram1178_right.bind (run row27686Orientation.signs 17 0x91749783917387a181909810917497839810917497839830807387a187a3a3717031) = box27686_28_gram1180_run0 :=
  box27686_28_gram1180_run0_eq

def box27686_28_gram1180 : Tree 12 := .close 17 0x91749783917387a181909810917497839810917497839830807387a187a3a3717031
private theorem box27686_28_gram1180_checked : box27686_28_gram1180.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1178_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1180_run (by decide +kernel)

def box27686_28_gram1178 : Tree 12 := .split 2 0x547175a1 3 7 (32717475763326) box27686_28_gram1179 box27686_28_gram1180
private theorem box27686_28_gram1178_checked : box27686_28_gram1178.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1176_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1178_run box27686_28_gram1178_left_eq box27686_28_gram1178_right_eq box27686_28_gram1179_checked box27686_28_gram1180_checked

def box27686_28_gram1176 : Tree 12 := .split 0 0x0 1 7 (-95430533265393) box27686_28_gram1177 box27686_28_gram1178
private theorem box27686_28_gram1176_checked : box27686_28_gram1176.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1175_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1176_run box27686_28_gram1176_left_eq box27686_28_gram1176_right_eq box27686_28_gram1177_checked box27686_28_gram1178_checked

private def box27686_28_gram1181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1175_right.bind (run row27686Orientation.signs 2 0xa941a471))).map Grid.toRows)
private def box27686_28_gram1181_run0 : Option (Grid 12) := box27686_28_gram1181_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1181_run0_eq : (box27686_28_gram1175_right.bind (run row27686Orientation.signs 2 0xa941a471)) = box27686_28_gram1181_run0 := by decide +kernel

private theorem box27686_28_gram1181_run : box27686_28_gram1175_right.bind (run row27686Orientation.signs 2 0xa941a471) = box27686_28_gram1181_run0 :=
  box27686_28_gram1181_run0_eq

private def box27686_28_gram1181_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1181_run0 0 0 1 7 (-95430533265393) false).map Grid.toRows)
private def box27686_28_gram1181_left : Option (Grid 12) := box27686_28_gram1181_leftRows.map Grid.ofRows
private theorem box27686_28_gram1181_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1181_run0 0 0 1 7 (-95430533265393) false = box27686_28_gram1181_left := by decide +kernel

private def box27686_28_gram1181_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1181_run0 0 0 1 7 (-95430533265393) true).map Grid.toRows)
private def box27686_28_gram1181_right : Option (Grid 12) := box27686_28_gram1181_rightRows.map Grid.ofRows
private theorem box27686_28_gram1181_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1181_run0 0 0 1 7 (-95430533265393) true = box27686_28_gram1181_right := by decide +kernel

private def box27686_28_gram1182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1181_left.bind (run row27686Orientation.signs 7 0xa0514375507375a154a1a4717031))).map Grid.toRows)
private def box27686_28_gram1182_run0 : Option (Grid 12) := box27686_28_gram1182_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1182_run0_eq : (box27686_28_gram1181_left.bind (run row27686Orientation.signs 7 0xa0514375507375a154a1a4717031)) = box27686_28_gram1182_run0 := by decide +kernel

private theorem box27686_28_gram1182_run : box27686_28_gram1181_left.bind (run row27686Orientation.signs 7 0xa0514375507375a154a1a4717031) = box27686_28_gram1182_run0 :=
  box27686_28_gram1182_run0_eq

private def box27686_28_gram1182_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1182_run0 0 0 3 7 (32717475763326) false).map Grid.toRows)
private def box27686_28_gram1182_left : Option (Grid 12) := box27686_28_gram1182_leftRows.map Grid.ofRows
private theorem box27686_28_gram1182_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1182_run0 0 0 3 7 (32717475763326) false = box27686_28_gram1182_left := by decide +kernel

private def box27686_28_gram1182_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1182_run0 0 0 3 7 (32717475763326) true).map Grid.toRows)
private def box27686_28_gram1182_right : Option (Grid 12) := box27686_28_gram1182_rightRows.map Grid.ofRows
private theorem box27686_28_gram1182_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1182_run0 0 0 3 7 (32717475763326) true = box27686_28_gram1182_right := by decide +kernel

private def box27686_28_gram1183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1182_left.bind (run row27686Orientation.signs 10 0x8073974087a39741a34140319173914343717031))).map Grid.toRows)
private def box27686_28_gram1183_run0 : Option (Grid 12) := box27686_28_gram1183_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1183_run0_eq : (box27686_28_gram1182_left.bind (run row27686Orientation.signs 10 0x8073974087a39741a34140319173914343717031)) = box27686_28_gram1183_run0 := by decide +kernel

private theorem box27686_28_gram1183_run : box27686_28_gram1182_left.bind (run row27686Orientation.signs 10 0x8073974087a39741a34140319173914343717031) = box27686_28_gram1183_run0 :=
  box27686_28_gram1183_run0_eq

private def box27686_28_gram1183_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1183_run0 0 0 1 10 (107688636678228) false).map Grid.toRows)
private def box27686_28_gram1183_left : Option (Grid 12) := box27686_28_gram1183_leftRows.map Grid.ofRows
private theorem box27686_28_gram1183_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1183_run0 0 0 1 10 (107688636678228) false = box27686_28_gram1183_left := by decide +kernel

private def box27686_28_gram1183_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1183_run0 0 0 1 10 (107688636678228) true).map Grid.toRows)
private def box27686_28_gram1183_right : Option (Grid 12) := box27686_28_gram1183_rightRows.map Grid.ofRows
private theorem box27686_28_gram1183_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1183_run0 0 0 1 10 (107688636678228) true = box27686_28_gram1183_right := by decide +kernel

private def box27686_28_gram1184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1183_left.bind (run row27686Orientation.signs 14 0xa094a983a073a34198a0a94098408493a9838473a073807387a1a471))).map Grid.toRows)
private def box27686_28_gram1184_run0 : Option (Grid 12) := box27686_28_gram1184_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1184_run0_eq : (box27686_28_gram1183_left.bind (run row27686Orientation.signs 14 0xa094a983a073a34198a0a94098408493a9838473a073807387a1a471)) = box27686_28_gram1184_run0 := by decide +kernel

private theorem box27686_28_gram1184_run : box27686_28_gram1183_left.bind (run row27686Orientation.signs 14 0xa094a983a073a34198a0a94098408493a9838473a073807387a1a471) = box27686_28_gram1184_run0 :=
  box27686_28_gram1184_run0_eq

def box27686_28_gram1184 : Tree 12 := .close 14 0xa094a983a073a34198a0a94098408493a9838473a073807387a1a471
private theorem box27686_28_gram1184_checked : box27686_28_gram1184.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1183_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1184_run (by decide +kernel)

private def box27686_28_gram1185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1183_right.bind (run row27686Orientation.signs 24 0x91749783917397a187a191748193a9839783987391739810917497a387a3a9838073a3419870a94087a3a471a051a341))).map Grid.toRows)
private def box27686_28_gram1185_run0 : Option (Grid 12) := box27686_28_gram1185_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1185_run0_eq : (box27686_28_gram1183_right.bind (run row27686Orientation.signs 24 0x91749783917397a187a191748193a9839783987391739810917497a387a3a9838073a3419870a94087a3a471a051a341)) = box27686_28_gram1185_run0 := by decide +kernel

private theorem box27686_28_gram1185_run : box27686_28_gram1183_right.bind (run row27686Orientation.signs 24 0x91749783917397a187a191748193a9839783987391739810917497a387a3a9838073a3419870a94087a3a471a051a341) = box27686_28_gram1185_run0 :=
  box27686_28_gram1185_run0_eq

def box27686_28_gram1185 : Tree 12 := .close 24 0x91749783917397a187a191748193a9839783987391739810917497a387a3a9838073a3419870a94087a3a471a051a341
private theorem box27686_28_gram1185_checked : box27686_28_gram1185.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1183_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1185_run (by decide +kernel)

def box27686_28_gram1183 : Tree 12 := .split 10 0x8073974087a39741a34140319173914343717031 1 10 (107688636678228) box27686_28_gram1184 box27686_28_gram1185
private theorem box27686_28_gram1183_checked : box27686_28_gram1183.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1182_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1183_run box27686_28_gram1183_left_eq box27686_28_gram1183_right_eq box27686_28_gram1184_checked box27686_28_gram1185_checked

private def box27686_28_gram1186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1182_right.bind (run row27686Orientation.signs 27 0x981091749783807387a18193917391749783987398a0984084308493a98380739871a940974087a3a073a34197314031914343717031))).map Grid.toRows)
private def box27686_28_gram1186_run0 : Option (Grid 12) := box27686_28_gram1186_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1186_run0_eq : (box27686_28_gram1182_right.bind (run row27686Orientation.signs 27 0x981091749783807387a18193917391749783987398a0984084308493a98380739871a940974087a3a073a34197314031914343717031)) = box27686_28_gram1186_run0 := by decide +kernel

private theorem box27686_28_gram1186_run : box27686_28_gram1182_right.bind (run row27686Orientation.signs 27 0x981091749783807387a18193917391749783987398a0984084308493a98380739871a940974087a3a073a34197314031914343717031) = box27686_28_gram1186_run0 :=
  box27686_28_gram1186_run0_eq

def box27686_28_gram1186 : Tree 12 := .close 27 0x981091749783807387a18193917391749783987398a0984084308493a98380739871a940974087a3a073a34197314031914343717031
private theorem box27686_28_gram1186_checked : box27686_28_gram1186.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1182_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1186_run (by decide +kernel)

def box27686_28_gram1182 : Tree 12 := .split 7 0xa0514375507375a154a1a4717031 3 7 (32717475763326) box27686_28_gram1183 box27686_28_gram1186
private theorem box27686_28_gram1182_checked : box27686_28_gram1182.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1181_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1182_run box27686_28_gram1182_left_eq box27686_28_gram1182_right_eq box27686_28_gram1183_checked box27686_28_gram1186_checked

private def box27686_28_gram1187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1181_right.bind (run row27686Orientation.signs 9 0x954191435471437143a775a1a471a3717031))).map Grid.toRows)
private def box27686_28_gram1187_run0 : Option (Grid 12) := box27686_28_gram1187_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1187_run0_eq : (box27686_28_gram1181_right.bind (run row27686Orientation.signs 9 0x954191435471437143a775a1a471a3717031)) = box27686_28_gram1187_run0 := by decide +kernel

private theorem box27686_28_gram1187_run : box27686_28_gram1181_right.bind (run row27686Orientation.signs 9 0x954191435471437143a775a1a471a3717031) = box27686_28_gram1187_run0 :=
  box27686_28_gram1187_run0_eq

private def box27686_28_gram1187_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1187_run0 0 0 3 7 (32717475763326) false).map Grid.toRows)
private def box27686_28_gram1187_left : Option (Grid 12) := box27686_28_gram1187_leftRows.map Grid.ofRows
private theorem box27686_28_gram1187_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1187_run0 0 0 3 7 (32717475763326) false = box27686_28_gram1187_left := by decide +kernel

private def box27686_28_gram1187_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1187_run0 0 0 3 7 (32717475763326) true).map Grid.toRows)
private def box27686_28_gram1187_right : Option (Grid 12) := box27686_28_gram1187_rightRows.map Grid.ofRows
private theorem box27686_28_gram1187_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1187_run0 0 0 3 7 (32717475763326) true = box27686_28_gram1187_right := by decide +kernel

private def box27686_28_gram1188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1187_left.bind (run row27686Orientation.signs 8 0x4031923087a38493a371437170313270))).map Grid.toRows)
private def box27686_28_gram1188_run0 : Option (Grid 12) := box27686_28_gram1188_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1188_run0_eq : (box27686_28_gram1187_left.bind (run row27686Orientation.signs 8 0x4031923087a38493a371437170313270)) = box27686_28_gram1188_run0 := by decide +kernel

private theorem box27686_28_gram1188_run : box27686_28_gram1187_left.bind (run row27686Orientation.signs 8 0x4031923087a38493a371437170313270) = box27686_28_gram1188_run0 :=
  box27686_28_gram1188_run0_eq

private def box27686_28_gram1188_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1188_run0 0 0 1 10 (107688636678228) false).map Grid.toRows)
private def box27686_28_gram1188_left : Option (Grid 12) := box27686_28_gram1188_leftRows.map Grid.ofRows
private theorem box27686_28_gram1188_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1188_run0 0 0 1 10 (107688636678228) false = box27686_28_gram1188_left := by decide +kernel

private def box27686_28_gram1188_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1188_run0 0 0 1 10 (107688636678228) true).map Grid.toRows)
private def box27686_28_gram1188_right : Option (Grid 12) := box27686_28_gram1188_rightRows.map Grid.ofRows
private theorem box27686_28_gram1188_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1188_run0 0 0 1 10 (107688636678228) true = box27686_28_gram1188_right := by decide +kernel

private def box27686_28_gram1189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1188_left.bind (run row27686Orientation.signs 32 0xa981a9719731819098107194917497839173807387a1819397839873917387a1809197319174819397839873917387a197319174819397839873917387a19731981091749783817387a1984084a584938173807387a185a19840857384738173807387a154a1a471))).map Grid.toRows)
private def box27686_28_gram1189_run0 : Option (Grid 12) := box27686_28_gram1189_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1189_run0_eq : (box27686_28_gram1188_left.bind (run row27686Orientation.signs 32 0xa981a9719731819098107194917497839173807387a1819397839873917387a1809197319174819397839873917387a197319174819397839873917387a19731981091749783817387a1984084a584938173807387a185a19840857384738173807387a154a1a471)) = box27686_28_gram1189_run0 := by decide +kernel

private def box27686_28_gram1189_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1189_run0.bind (run row27686Orientation.signs 20 0xa981a9719731819098107194917497839173807387a1819397839873917387a18091973191748193))).map Grid.toRows)
private def box27686_28_gram1189_run32 : Option (Grid 12) := box27686_28_gram1189_run32Rows.map Grid.ofRows
private theorem box27686_28_gram1189_run32_eq : (box27686_28_gram1189_run0.bind (run row27686Orientation.signs 20 0xa981a9719731819098107194917497839173807387a1819397839873917387a18091973191748193)) = box27686_28_gram1189_run32 := by decide +kernel

private theorem box27686_28_gram1189_run : box27686_28_gram1188_left.bind (run row27686Orientation.signs 52 0xa981a9719731819098107194917497839173807387a1819397839873917387a1809197319174819397839873917387a197319174819397839873917387a19731981091749783817387a1984084a584938173807387a185a19840857384738173807387a154a1a471) = box27686_28_gram1189_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0xa981a9719731819098107194917497839173807387a1819397839873917387a1809197319174819397839873917387a197319174819397839873917387a19731981091749783817387a1984084a584938173807387a185a19840857384738173807387a154a1a471 box27686_28_gram1189_run0_eq (box27686_28_gram1189_run32_eq)

def box27686_28_gram1189 : Tree 12 := .close 52 0xa981a9719731819098107194917497839173807387a1819397839873917387a1809197319174819397839873917387a197319174819397839873917387a19731981091749783817387a1984084a584938173807387a185a19840857384738173807387a154a1a471
private theorem box27686_28_gram1189_checked : box27686_28_gram1189.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1188_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1189_run (by decide +kernel)

private def box27686_28_gram1190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1188_right.bind (run row27686Orientation.signs 17 0x84939840849398408493847380739853857395438571537187a375a154a1a471a341))).map Grid.toRows)
private def box27686_28_gram1190_run0 : Option (Grid 12) := box27686_28_gram1190_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1190_run0_eq : (box27686_28_gram1188_right.bind (run row27686Orientation.signs 17 0x84939840849398408493847380739853857395438571537187a375a154a1a471a341)) = box27686_28_gram1190_run0 := by decide +kernel

private theorem box27686_28_gram1190_run : box27686_28_gram1188_right.bind (run row27686Orientation.signs 17 0x84939840849398408493847380739853857395438571537187a375a154a1a471a341) = box27686_28_gram1190_run0 :=
  box27686_28_gram1190_run0_eq

private def box27686_28_gram1190_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1190_run0 0 0 1 7 (-84321838097613) false).map Grid.toRows)
private def box27686_28_gram1190_left : Option (Grid 12) := box27686_28_gram1190_leftRows.map Grid.ofRows
private theorem box27686_28_gram1190_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1190_run0 0 0 1 7 (-84321838097613) false = box27686_28_gram1190_left := by decide +kernel

private def box27686_28_gram1190_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1190_run0 0 0 1 7 (-84321838097613) true).map Grid.toRows)
private def box27686_28_gram1190_right : Option (Grid 12) := box27686_28_gram1190_rightRows.map Grid.ofRows
private theorem box27686_28_gram1190_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1190_run0 0 0 1 7 (-84321838097613) true = box27686_28_gram1190_right := by decide +kernel

private def box27686_28_gram1191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1190_left.bind (run row27686Orientation.signs 20 0xa983a370a94090a4a094a9837051a34150314031a9409810a073807350739143a471537143717031))).map Grid.toRows)
private def box27686_28_gram1191_run0 : Option (Grid 12) := box27686_28_gram1191_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1191_run0_eq : (box27686_28_gram1190_left.bind (run row27686Orientation.signs 20 0xa983a370a94090a4a094a9837051a34150314031a9409810a073807350739143a471537143717031)) = box27686_28_gram1191_run0 := by decide +kernel

private theorem box27686_28_gram1191_run : box27686_28_gram1190_left.bind (run row27686Orientation.signs 20 0xa983a370a94090a4a094a9837051a34150314031a9409810a073807350739143a471537143717031) = box27686_28_gram1191_run0 :=
  box27686_28_gram1191_run0_eq

def box27686_28_gram1191 : Tree 12 := .close 20 0xa983a370a94090a4a094a9837051a34150314031a9409810a073807350739143a471537143717031
private theorem box27686_28_gram1191_checked : box27686_28_gram1191.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1190_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1191_run (by decide +kernel)

private def box27686_28_gram1192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1190_right.bind (run row27686Orientation.signs 32 0xb265b573b273b753b562b732b39852b6b265b573b273b792973192a0a9409840b785b265917492a39783b5738573807387a1a0918091b7818571847187419031b398b198b794917498a397839173817387a184a18741a940b1939783a2735273817387a187413270b39898a390a38493a9838173a073a0517051874150415031a940984087a384938173a0738471547153717051a34150414031984084a787a384938073914387a175a154a1a471a371437170319840))).map Grid.toRows)
private def box27686_28_gram1192_run0 : Option (Grid 12) := box27686_28_gram1192_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1192_run0_eq : (box27686_28_gram1190_right.bind (run row27686Orientation.signs 32 0xb265b573b273b753b562b732b39852b6b265b573b273b792973192a0a9409840b785b265917492a39783b5738573807387a1a0918091b7818571847187419031b398b198b794917498a397839173817387a184a18741a940b1939783a2735273817387a187413270b39898a390a38493a9838173a073a0517051874150415031a940984087a384938173a0738471547153717051a34150414031984084a787a384938073914387a175a154a1a471a371437170319840)) = box27686_28_gram1192_run0 := by decide +kernel

private def box27686_28_gram1192_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1192_run0.bind (run row27686Orientation.signs 32 0xb265b573b273b753b562b732b39852b6b265b573b273b792973192a0a9409840b785b265917492a39783b5738573807387a1a0918091b7818571847187419031b398b198b794917498a397839173817387a184a18741a940b1939783a2735273817387a187413270b39898a390a38493a9838173a073))).map Grid.toRows)
private def box27686_28_gram1192_run32 : Option (Grid 12) := box27686_28_gram1192_run32Rows.map Grid.ofRows
private theorem box27686_28_gram1192_run32_eq : (box27686_28_gram1192_run0.bind (run row27686Orientation.signs 32 0xb265b573b273b753b562b732b39852b6b265b573b273b792973192a0a9409840b785b265917492a39783b5738573807387a1a0918091b7818571847187419031b398b198b794917498a397839173817387a184a18741a940b1939783a2735273817387a187413270b39898a390a38493a9838173a073)) = box27686_28_gram1192_run32 := by decide +kernel

private def box27686_28_gram1192_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1192_run32.bind (run row27686Orientation.signs 27 0xb265b573b273b753b562b732b39852b6b265b573b273b792973192a0a9409840b785b265917492a39783b5738573807387a1a0918091))).map Grid.toRows)
private def box27686_28_gram1192_run64 : Option (Grid 12) := box27686_28_gram1192_run64Rows.map Grid.ofRows
private theorem box27686_28_gram1192_run64_eq : (box27686_28_gram1192_run32.bind (run row27686Orientation.signs 27 0xb265b573b273b753b562b732b39852b6b265b573b273b792973192a0a9409840b785b265917492a39783b5738573807387a1a0918091)) = box27686_28_gram1192_run64 := by decide +kernel

private theorem box27686_28_gram1192_run : box27686_28_gram1190_right.bind (run row27686Orientation.signs 91 0xb265b573b273b753b562b732b39852b6b265b573b273b792973192a0a9409840b785b265917492a39783b5738573807387a1a0918091b7818571847187419031b398b198b794917498a397839173817387a184a18741a940b1939783a2735273817387a187413270b39898a390a38493a9838173a073a0517051874150415031a940984087a384938173a0738471547153717051a34150414031984084a787a384938073914387a175a154a1a471a371437170319840) = box27686_28_gram1192_run64 :=
  run_from_eq row27686Orientation.signs 32 59 0xb265b573b273b753b562b732b39852b6b265b573b273b792973192a0a9409840b785b265917492a39783b5738573807387a1a0918091b7818571847187419031b398b198b794917498a397839173817387a184a18741a940b1939783a2735273817387a187413270b39898a390a38493a9838173a073a0517051874150415031a940984087a384938173a0738471547153717051a34150414031984084a787a384938073914387a175a154a1a471a371437170319840 box27686_28_gram1192_run0_eq (run_from_eq row27686Orientation.signs 32 27 0xb265b573b273b753b562b732b39852b6b265b573b273b792973192a0a9409840b785b265917492a39783b5738573807387a1a0918091b7818571847187419031b398b198b794917498a397839173817387a184a18741a940b1939783a2735273817387a187413270b39898a390a38493a9838173a073 box27686_28_gram1192_run32_eq (box27686_28_gram1192_run64_eq))

def box27686_28_gram1192 : Tree 12 := .close 91 0xb265b573b273b753b562b732b39852b6b265b573b273b792973192a0a9409840b785b265917492a39783b5738573807387a1a0918091b7818571847187419031b398b198b794917498a397839173817387a184a18741a940b1939783a2735273817387a187413270b39898a390a38493a9838173a073a0517051874150415031a940984087a384938173a0738471547153717051a34150414031984084a787a384938073914387a175a154a1a471a371437170319840
private theorem box27686_28_gram1192_checked : box27686_28_gram1192.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1190_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1192_run (by decide +kernel)

def box27686_28_gram1190 : Tree 12 := .split 17 0x84939840849398408493847380739853857395438571537187a375a154a1a471a341 1 7 (-84321838097613) box27686_28_gram1191 box27686_28_gram1192
private theorem box27686_28_gram1190_checked : box27686_28_gram1190.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1188_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1190_run box27686_28_gram1190_left_eq box27686_28_gram1190_right_eq box27686_28_gram1191_checked box27686_28_gram1192_checked

def box27686_28_gram1188 : Tree 12 := .split 8 0x4031923087a38493a371437170313270 1 10 (107688636678228) box27686_28_gram1189 box27686_28_gram1190
private theorem box27686_28_gram1188_checked : box27686_28_gram1188.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1187_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1188_run box27686_28_gram1188_left_eq box27686_28_gram1188_right_eq box27686_28_gram1189_checked box27686_28_gram1190_checked

private def box27686_28_gram1193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1187_right.bind (run row27686Orientation.signs 3 0x403143717031))).map Grid.toRows)
private def box27686_28_gram1193_run0 : Option (Grid 12) := box27686_28_gram1193_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1193_run0_eq : (box27686_28_gram1187_right.bind (run row27686Orientation.signs 3 0x403143717031)) = box27686_28_gram1193_run0 := by decide +kernel

private theorem box27686_28_gram1193_run : box27686_28_gram1187_right.bind (run row27686Orientation.signs 3 0x403143717031) = box27686_28_gram1193_run0 :=
  box27686_28_gram1193_run0_eq

private def box27686_28_gram1193_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1193_run0 0 0 1 10 (107688636678228) false).map Grid.toRows)
private def box27686_28_gram1193_left : Option (Grid 12) := box27686_28_gram1193_leftRows.map Grid.ofRows
private theorem box27686_28_gram1193_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1193_run0 0 0 1 10 (107688636678228) false = box27686_28_gram1193_left := by decide +kernel

private def box27686_28_gram1193_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1193_run0 0 0 1 10 (107688636678228) true).map Grid.toRows)
private def box27686_28_gram1193_right : Option (Grid 12) := box27686_28_gram1193_rightRows.map Grid.ofRows
private theorem box27686_28_gram1193_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1193_run0 0 0 1 10 (107688636678228) true = box27686_28_gram1193_right := by decide +kernel

private def box27686_28_gram1194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1193_left.bind (run row27686Orientation.signs 27 0xa981a97197318190719491749783807387a181939873917397319810917497839840849384a098308473a073807387a187a3a471a371))).map Grid.toRows)
private def box27686_28_gram1194_run0 : Option (Grid 12) := box27686_28_gram1194_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1194_run0_eq : (box27686_28_gram1193_left.bind (run row27686Orientation.signs 27 0xa981a97197318190719491749783807387a181939873917397319810917497839840849384a098308473a073807387a187a3a471a371)) = box27686_28_gram1194_run0 := by decide +kernel

private theorem box27686_28_gram1194_run : box27686_28_gram1193_left.bind (run row27686Orientation.signs 27 0xa981a97197318190719491749783807387a181939873917397319810917497839840849384a098308473a073807387a187a3a471a371) = box27686_28_gram1194_run0 :=
  box27686_28_gram1194_run0_eq

def box27686_28_gram1194 : Tree 12 := .close 27 0xa981a97197318190719491749783807387a181939873917397319810917497839840849384a098308473a073807387a187a3a471a371
private theorem box27686_28_gram1194_checked : box27686_28_gram1194.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1193_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1194_run (by decide +kernel)

private def box27686_28_gram1195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1193_right.bind (run row27686Orientation.signs 15 0x984084939840849384a08473a073807387a1a051504187a354a1a471a341))).map Grid.toRows)
private def box27686_28_gram1195_run0 : Option (Grid 12) := box27686_28_gram1195_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1195_run0_eq : (box27686_28_gram1193_right.bind (run row27686Orientation.signs 15 0x984084939840849384a08473a073807387a1a051504187a354a1a471a341)) = box27686_28_gram1195_run0 := by decide +kernel

private theorem box27686_28_gram1195_run : box27686_28_gram1193_right.bind (run row27686Orientation.signs 15 0x984084939840849384a08473a073807387a1a051504187a354a1a471a341) = box27686_28_gram1195_run0 :=
  box27686_28_gram1195_run0_eq

private def box27686_28_gram1195_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1195_run0 0 0 1 7 (-84321838097613) false).map Grid.toRows)
private def box27686_28_gram1195_left : Option (Grid 12) := box27686_28_gram1195_leftRows.map Grid.ofRows
private theorem box27686_28_gram1195_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1195_run0 0 0 1 7 (-84321838097613) false = box27686_28_gram1195_left := by decide +kernel

private def box27686_28_gram1195_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1195_run0 0 0 1 7 (-84321838097613) true).map Grid.toRows)
private def box27686_28_gram1195_right : Option (Grid 12) := box27686_28_gram1195_rightRows.map Grid.ofRows
private theorem box27686_28_gram1195_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1195_run0 0 0 1 7 (-84321838097613) true = box27686_28_gram1195_right := by decide +kernel

private def box27686_28_gram1196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1195_left.bind (run row27686Orientation.signs 11 0xa094a983a341403198a0a940a0738073a47143717031))).map Grid.toRows)
private def box27686_28_gram1196_run0 : Option (Grid 12) := box27686_28_gram1196_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1196_run0_eq : (box27686_28_gram1195_left.bind (run row27686Orientation.signs 11 0xa094a983a341403198a0a940a0738073a47143717031)) = box27686_28_gram1196_run0 := by decide +kernel

private theorem box27686_28_gram1196_run : box27686_28_gram1195_left.bind (run row27686Orientation.signs 11 0xa094a983a341403198a0a940a0738073a47143717031) = box27686_28_gram1196_run0 :=
  box27686_28_gram1196_run0_eq

def box27686_28_gram1196 : Tree 12 := .close 11 0xa094a983a341403198a0a940a0738073a47143717031
private theorem box27686_28_gram1196_checked : box27686_28_gram1196.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1195_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1196_run (by decide +kernel)

private def box27686_28_gram1197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1195_right.bind (run row27686Orientation.signs 32 0xb265b573b253b562b732b281b398b198b265b18481939873b573b2738273917387a1b781847187419731b398b198b794b184917481939783987352739173217387a184a1327097409174b19381939783705150419140b398917498a387a38493a98397839843847154715371a3414031a940984084a787a38493a073807387a175a1a471a37143717031))).map Grid.toRows)
private def box27686_28_gram1197_run0 : Option (Grid 12) := box27686_28_gram1197_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1197_run0_eq : (box27686_28_gram1195_right.bind (run row27686Orientation.signs 32 0xb265b573b253b562b732b281b398b198b265b18481939873b573b2738273917387a1b781847187419731b398b198b794b184917481939783987352739173217387a184a1327097409174b19381939783705150419140b398917498a387a38493a98397839843847154715371a3414031a940984084a787a38493a073807387a175a1a471a37143717031)) = box27686_28_gram1197_run0 := by decide +kernel

private def box27686_28_gram1197_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1197_run0.bind (run row27686Orientation.signs 32 0xb265b573b253b562b732b281b398b198b265b18481939873b573b2738273917387a1b781847187419731b398b198b794b184917481939783987352739173217387a184a1327097409174))).map Grid.toRows)
private def box27686_28_gram1197_run32 : Option (Grid 12) := box27686_28_gram1197_run32Rows.map Grid.ofRows
private theorem box27686_28_gram1197_run32_eq : (box27686_28_gram1197_run0.bind (run row27686Orientation.signs 32 0xb265b573b253b562b732b281b398b198b265b18481939873b573b2738273917387a1b781847187419731b398b198b794b184917481939783987352739173217387a184a1327097409174)) = box27686_28_gram1197_run32 := by decide +kernel

private def box27686_28_gram1197_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1197_run32.bind (run row27686Orientation.signs 5 0xb265b573b253b562b732))).map Grid.toRows)
private def box27686_28_gram1197_run64 : Option (Grid 12) := box27686_28_gram1197_run64Rows.map Grid.ofRows
private theorem box27686_28_gram1197_run64_eq : (box27686_28_gram1197_run32.bind (run row27686Orientation.signs 5 0xb265b573b253b562b732)) = box27686_28_gram1197_run64 := by decide +kernel

private theorem box27686_28_gram1197_run : box27686_28_gram1195_right.bind (run row27686Orientation.signs 69 0xb265b573b253b562b732b281b398b198b265b18481939873b573b2738273917387a1b781847187419731b398b198b794b184917481939783987352739173217387a184a1327097409174b19381939783705150419140b398917498a387a38493a98397839843847154715371a3414031a940984084a787a38493a073807387a175a1a471a37143717031) = box27686_28_gram1197_run64 :=
  run_from_eq row27686Orientation.signs 32 37 0xb265b573b253b562b732b281b398b198b265b18481939873b573b2738273917387a1b781847187419731b398b198b794b184917481939783987352739173217387a184a1327097409174b19381939783705150419140b398917498a387a38493a98397839843847154715371a3414031a940984084a787a38493a073807387a175a1a471a37143717031 box27686_28_gram1197_run0_eq (run_from_eq row27686Orientation.signs 32 5 0xb265b573b253b562b732b281b398b198b265b18481939873b573b2738273917387a1b781847187419731b398b198b794b184917481939783987352739173217387a184a1327097409174 box27686_28_gram1197_run32_eq (box27686_28_gram1197_run64_eq))

def box27686_28_gram1197 : Tree 12 := .close 69 0xb265b573b253b562b732b281b398b198b265b18481939873b573b2738273917387a1b781847187419731b398b198b794b184917481939783987352739173217387a184a1327097409174b19381939783705150419140b398917498a387a38493a98397839843847154715371a3414031a940984084a787a38493a073807387a175a1a471a37143717031
private theorem box27686_28_gram1197_checked : box27686_28_gram1197.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1195_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1197_run (by decide +kernel)

def box27686_28_gram1195 : Tree 12 := .split 15 0x984084939840849384a08473a073807387a1a051504187a354a1a471a341 1 7 (-84321838097613) box27686_28_gram1196 box27686_28_gram1197
private theorem box27686_28_gram1195_checked : box27686_28_gram1195.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1193_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1195_run box27686_28_gram1195_left_eq box27686_28_gram1195_right_eq box27686_28_gram1196_checked box27686_28_gram1197_checked

def box27686_28_gram1193 : Tree 12 := .split 3 0x403143717031 1 10 (107688636678228) box27686_28_gram1194 box27686_28_gram1195
private theorem box27686_28_gram1193_checked : box27686_28_gram1193.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1187_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1193_run box27686_28_gram1193_left_eq box27686_28_gram1193_right_eq box27686_28_gram1194_checked box27686_28_gram1195_checked

def box27686_28_gram1187 : Tree 12 := .split 9 0x954191435471437143a775a1a471a3717031 3 7 (32717475763326) box27686_28_gram1188 box27686_28_gram1193
private theorem box27686_28_gram1187_checked : box27686_28_gram1187.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1181_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1187_run box27686_28_gram1187_left_eq box27686_28_gram1187_right_eq box27686_28_gram1188_checked box27686_28_gram1193_checked

def box27686_28_gram1181 : Tree 12 := .split 2 0xa941a471 1 7 (-95430533265393) box27686_28_gram1182 box27686_28_gram1187
private theorem box27686_28_gram1181_checked : box27686_28_gram1181.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1175_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1181_run box27686_28_gram1181_left_eq box27686_28_gram1181_right_eq box27686_28_gram1182_checked box27686_28_gram1187_checked

def box27686_28_gram1175 : Tree 12 := .split 0 0x0 1 10 (96415740332583) box27686_28_gram1176 box27686_28_gram1181
theorem box27686_28_gram1175_checked : box27686_28_gram1175.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1174_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1175_run box27686_28_gram1175_left_eq box27686_28_gram1175_right_eq box27686_28_gram1176_checked box27686_28_gram1181_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
