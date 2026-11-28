module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box31.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box31.Bounds

/-! # Gram checks for row 27686 on coherence interval 31

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_31_gram1259_run : box27686_31_gram1258_left.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram1258_left :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram1258_left

private def box27686_31_gram1259_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1258_left 0 0 3 7 (45669403654382) false).map Grid.toRows)
private def box27686_31_gram1259_left : Option (Grid 12) := box27686_31_gram1259_leftRows.map Grid.ofRows
private theorem box27686_31_gram1259_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1258_left 0 0 3 7 (45669403654382) false = box27686_31_gram1259_left := by decide +kernel

private def box27686_31_gram1259_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1258_left 0 0 3 7 (45669403654382) true).map Grid.toRows)
private def box27686_31_gram1259_right : Option (Grid 12) := box27686_31_gram1259_rightRows.map Grid.ofRows
private theorem box27686_31_gram1259_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1258_left 0 0 3 7 (45669403654382) true = box27686_31_gram1259_right := by decide +kernel

private theorem box27686_31_gram1260_run : box27686_31_gram1259_left.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram1259_left :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram1259_left

private def box27686_31_gram1260_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1259_left 0 0 1 10 (52835198318171) false).map Grid.toRows)
private def box27686_31_gram1260_left : Option (Grid 12) := box27686_31_gram1260_leftRows.map Grid.ofRows
private theorem box27686_31_gram1260_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1259_left 0 0 1 10 (52835198318171) false = box27686_31_gram1260_left := by decide +kernel

private def box27686_31_gram1260_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1259_left 0 0 1 10 (52835198318171) true).map Grid.toRows)
private def box27686_31_gram1260_right : Option (Grid 12) := box27686_31_gram1260_rightRows.map Grid.ofRows
private theorem box27686_31_gram1260_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1259_left 0 0 1 10 (52835198318171) true = box27686_31_gram1260_right := by decide +kernel

private theorem box27686_31_gram1261_run : box27686_31_gram1260_left.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram1260_left :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram1260_left

private def box27686_31_gram1261_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1260_left 0 0 1 7 (-95671894793167) false).map Grid.toRows)
private def box27686_31_gram1261_left : Option (Grid 12) := box27686_31_gram1261_leftRows.map Grid.ofRows
private theorem box27686_31_gram1261_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1260_left 0 0 1 7 (-95671894793167) false = box27686_31_gram1261_left := by decide +kernel

private def box27686_31_gram1261_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1260_left 0 0 1 7 (-95671894793167) true).map Grid.toRows)
private def box27686_31_gram1261_right : Option (Grid 12) := box27686_31_gram1261_rightRows.map Grid.ofRows
private theorem box27686_31_gram1261_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1260_left 0 0 1 7 (-95671894793167) true = box27686_31_gram1261_right := by decide +kernel

private def box27686_31_gram1262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1261_left.bind (run row27686Orientation.signs 2 0xa4718471))).map Grid.toRows)
private def box27686_31_gram1262_run0 : Option (Grid 12) := box27686_31_gram1262_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1262_run0_eq : (box27686_31_gram1261_left.bind (run row27686Orientation.signs 2 0xa4718471)) = box27686_31_gram1262_run0 := by decide +kernel

private theorem box27686_31_gram1262_run : box27686_31_gram1261_left.bind (run row27686Orientation.signs 2 0xa4718471) = box27686_31_gram1262_run0 :=
  box27686_31_gram1262_run0_eq

private def box27686_31_gram1262_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1262_run0 0 0 3 7 (33953014083306) false).map Grid.toRows)
private def box27686_31_gram1262_left : Option (Grid 12) := box27686_31_gram1262_leftRows.map Grid.ofRows
private theorem box27686_31_gram1262_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1262_run0 0 0 3 7 (33953014083306) false = box27686_31_gram1262_left := by decide +kernel

private def box27686_31_gram1262_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1262_run0 0 0 3 7 (33953014083306) true).map Grid.toRows)
private def box27686_31_gram1262_right : Option (Grid 12) := box27686_31_gram1262_rightRows.map Grid.ofRows
private theorem box27686_31_gram1262_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1262_run0 0 0 3 7 (33953014083306) true = box27686_31_gram1262_right := by decide +kernel

private def box27686_31_gram1263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1262_left.bind (run row27686Orientation.signs 13 0x907497834081984184909180984084a7807387a187a3a3717031))).map Grid.toRows)
private def box27686_31_gram1263_run0 : Option (Grid 12) := box27686_31_gram1263_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1263_run0_eq : (box27686_31_gram1262_left.bind (run row27686Orientation.signs 13 0x907497834081984184909180984084a7807387a187a3a3717031)) = box27686_31_gram1263_run0 := by decide +kernel

private theorem box27686_31_gram1263_run : box27686_31_gram1262_left.bind (run row27686Orientation.signs 13 0x907497834081984184909180984084a7807387a187a3a3717031) = box27686_31_gram1263_run0 :=
  box27686_31_gram1263_run0_eq

def box27686_31_gram1263 : Tree 12 := .close 13 0x907497834081984184909180984084a7807387a187a3a3717031
private theorem box27686_31_gram1263_checked : box27686_31_gram1263.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1262_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1263_run (by decide +kernel)

private def box27686_31_gram1264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1262_right.bind (run row27686Orientation.signs 3 0x87a3a3717031))).map Grid.toRows)
private def box27686_31_gram1264_run0 : Option (Grid 12) := box27686_31_gram1264_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1264_run0_eq : (box27686_31_gram1262_right.bind (run row27686Orientation.signs 3 0x87a3a3717031)) = box27686_31_gram1264_run0 := by decide +kernel

private theorem box27686_31_gram1264_run : box27686_31_gram1262_right.bind (run row27686Orientation.signs 3 0x87a3a3717031) = box27686_31_gram1264_run0 :=
  box27686_31_gram1264_run0_eq

private def box27686_31_gram1264_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1264_run0 0 0 1 10 (41630651223080) false).map Grid.toRows)
private def box27686_31_gram1264_left : Option (Grid 12) := box27686_31_gram1264_leftRows.map Grid.ofRows
private theorem box27686_31_gram1264_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1264_run0 0 0 1 10 (41630651223080) false = box27686_31_gram1264_left := by decide +kernel

private def box27686_31_gram1264_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1264_run0 0 0 1 10 (41630651223080) true).map Grid.toRows)
private def box27686_31_gram1264_right : Option (Grid 12) := box27686_31_gram1264_rightRows.map Grid.ofRows
private theorem box27686_31_gram1264_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1264_run0 0 0 1 10 (41630651223080) true = box27686_31_gram1264_right := by decide +kernel

private def box27686_31_gram1265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1264_left.bind (run row27686Orientation.signs 6 0x87418490984084a7807387a1))).map Grid.toRows)
private def box27686_31_gram1265_run0 : Option (Grid 12) := box27686_31_gram1265_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1265_run0_eq : (box27686_31_gram1264_left.bind (run row27686Orientation.signs 6 0x87418490984084a7807387a1)) = box27686_31_gram1265_run0 := by decide +kernel

private theorem box27686_31_gram1265_run : box27686_31_gram1264_left.bind (run row27686Orientation.signs 6 0x87418490984084a7807387a1) = box27686_31_gram1265_run0 :=
  box27686_31_gram1265_run0_eq

def box27686_31_gram1265 : Tree 12 := .close 6 0x87418490984084a7807387a1
private theorem box27686_31_gram1265_checked : box27686_31_gram1265.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1264_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1265_run (by decide +kernel)

private def box27686_31_gram1266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1264_right.bind (run row27686Orientation.signs 6 0x87418490984084a7807387a1))).map Grid.toRows)
private def box27686_31_gram1266_run0 : Option (Grid 12) := box27686_31_gram1266_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1266_run0_eq : (box27686_31_gram1264_right.bind (run row27686Orientation.signs 6 0x87418490984084a7807387a1)) = box27686_31_gram1266_run0 := by decide +kernel

private theorem box27686_31_gram1266_run : box27686_31_gram1264_right.bind (run row27686Orientation.signs 6 0x87418490984084a7807387a1) = box27686_31_gram1266_run0 :=
  box27686_31_gram1266_run0_eq

def box27686_31_gram1266 : Tree 12 := .close 6 0x87418490984084a7807387a1
private theorem box27686_31_gram1266_checked : box27686_31_gram1266.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1264_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1266_run (by decide +kernel)

def box27686_31_gram1264 : Tree 12 := .split 3 0x87a3a3717031 1 10 (41630651223080) box27686_31_gram1265 box27686_31_gram1266
private theorem box27686_31_gram1264_checked : box27686_31_gram1264.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1262_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram1264_run box27686_31_gram1264_left_eq box27686_31_gram1264_right_eq box27686_31_gram1265_checked box27686_31_gram1266_checked

def box27686_31_gram1262 : Tree 12 := .split 2 0xa4718471 3 7 (33953014083306) box27686_31_gram1263 box27686_31_gram1264
private theorem box27686_31_gram1262_checked : box27686_31_gram1262.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1261_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram1262_run box27686_31_gram1262_left_eq box27686_31_gram1262_right_eq box27686_31_gram1263_checked box27686_31_gram1264_checked

private def box27686_31_gram1267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1261_right.bind (run row27686Orientation.signs 17 0x9810809491748174978384718490984084a78173807387a187a3a4718471a3717031))).map Grid.toRows)
private def box27686_31_gram1267_run0 : Option (Grid 12) := box27686_31_gram1267_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1267_run0_eq : (box27686_31_gram1261_right.bind (run row27686Orientation.signs 17 0x9810809491748174978384718490984084a78173807387a187a3a4718471a3717031)) = box27686_31_gram1267_run0 := by decide +kernel

private theorem box27686_31_gram1267_run : box27686_31_gram1261_right.bind (run row27686Orientation.signs 17 0x9810809491748174978384718490984084a78173807387a187a3a4718471a3717031) = box27686_31_gram1267_run0 :=
  box27686_31_gram1267_run0_eq

def box27686_31_gram1267 : Tree 12 := .close 17 0x9810809491748174978384718490984084a78173807387a187a3a4718471a3717031
private theorem box27686_31_gram1267_checked : box27686_31_gram1267.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1261_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1267_run (by decide +kernel)

def box27686_31_gram1261 : Tree 12 := .split 0 0x0 1 7 (-95671894793167) box27686_31_gram1262 box27686_31_gram1267
private theorem box27686_31_gram1261_checked : box27686_31_gram1261.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1260_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram1261_run box27686_31_gram1261_left_eq box27686_31_gram1261_right_eq box27686_31_gram1262_checked box27686_31_gram1267_checked

private theorem box27686_31_gram1268_run : box27686_31_gram1260_right.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram1260_right :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram1260_right

private def box27686_31_gram1268_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1260_right 0 0 1 7 (-95671894793167) false).map Grid.toRows)
private def box27686_31_gram1268_left : Option (Grid 12) := box27686_31_gram1268_leftRows.map Grid.ofRows
private theorem box27686_31_gram1268_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1260_right 0 0 1 7 (-95671894793167) false = box27686_31_gram1268_left := by decide +kernel

private def box27686_31_gram1268_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1260_right 0 0 1 7 (-95671894793167) true).map Grid.toRows)
private def box27686_31_gram1268_right : Option (Grid 12) := box27686_31_gram1268_rightRows.map Grid.ofRows
private theorem box27686_31_gram1268_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1260_right 0 0 1 7 (-95671894793167) true = box27686_31_gram1268_right := by decide +kernel

private def box27686_31_gram1269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1268_left.bind (run row27686Orientation.signs 1 0x8471))).map Grid.toRows)
private def box27686_31_gram1269_run0 : Option (Grid 12) := box27686_31_gram1269_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1269_run0_eq : (box27686_31_gram1268_left.bind (run row27686Orientation.signs 1 0x8471)) = box27686_31_gram1269_run0 := by decide +kernel

private theorem box27686_31_gram1269_run : box27686_31_gram1268_left.bind (run row27686Orientation.signs 1 0x8471) = box27686_31_gram1269_run0 :=
  box27686_31_gram1269_run0_eq

private def box27686_31_gram1269_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1269_run0 0 0 3 7 (33953014083306) false).map Grid.toRows)
private def box27686_31_gram1269_left : Option (Grid 12) := box27686_31_gram1269_leftRows.map Grid.ofRows
private theorem box27686_31_gram1269_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1269_run0 0 0 3 7 (33953014083306) false = box27686_31_gram1269_left := by decide +kernel

private def box27686_31_gram1269_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1269_run0 0 0 3 7 (33953014083306) true).map Grid.toRows)
private def box27686_31_gram1269_right : Option (Grid 12) := box27686_31_gram1269_rightRows.map Grid.ofRows
private theorem box27686_31_gram1269_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1269_run0 0 0 3 7 (33953014083306) true = box27686_31_gram1269_right := by decide +kernel

private def box27686_31_gram1270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1269_left.bind (run row27686Orientation.signs 10 0x91749783917397809830807387a187a3a3717031))).map Grid.toRows)
private def box27686_31_gram1270_run0 : Option (Grid 12) := box27686_31_gram1270_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1270_run0_eq : (box27686_31_gram1269_left.bind (run row27686Orientation.signs 10 0x91749783917397809830807387a187a3a3717031)) = box27686_31_gram1270_run0 := by decide +kernel

private theorem box27686_31_gram1270_run : box27686_31_gram1269_left.bind (run row27686Orientation.signs 10 0x91749783917397809830807387a187a3a3717031) = box27686_31_gram1270_run0 :=
  box27686_31_gram1270_run0_eq

def box27686_31_gram1270 : Tree 12 := .close 10 0x91749783917397809830807387a187a3a3717031
private theorem box27686_31_gram1270_checked : box27686_31_gram1270.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1269_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1270_run (by decide +kernel)

private def box27686_31_gram1271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1269_right.bind (run row27686Orientation.signs 3 0x87a3a3717031))).map Grid.toRows)
private def box27686_31_gram1271_run0 : Option (Grid 12) := box27686_31_gram1271_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1271_run0_eq : (box27686_31_gram1269_right.bind (run row27686Orientation.signs 3 0x87a3a3717031)) = box27686_31_gram1271_run0 := by decide +kernel

private theorem box27686_31_gram1271_run : box27686_31_gram1269_right.bind (run row27686Orientation.signs 3 0x87a3a3717031) = box27686_31_gram1271_run0 :=
  box27686_31_gram1271_run0_eq

private def box27686_31_gram1271_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1271_run0 0 0 1 10 (64039745413261) false).map Grid.toRows)
private def box27686_31_gram1271_left : Option (Grid 12) := box27686_31_gram1271_leftRows.map Grid.ofRows
private theorem box27686_31_gram1271_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1271_run0 0 0 1 10 (64039745413261) false = box27686_31_gram1271_left := by decide +kernel

private def box27686_31_gram1271_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1271_run0 0 0 1 10 (64039745413261) true).map Grid.toRows)
private def box27686_31_gram1271_right : Option (Grid 12) := box27686_31_gram1271_rightRows.map Grid.ofRows
private theorem box27686_31_gram1271_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1271_run0 0 0 1 10 (64039745413261) true = box27686_31_gram1271_right := by decide +kernel

private def box27686_31_gram1272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1271_left.bind (run row27686Orientation.signs 7 0x87418490984084a7807387a1a471))).map Grid.toRows)
private def box27686_31_gram1272_run0 : Option (Grid 12) := box27686_31_gram1272_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1272_run0_eq : (box27686_31_gram1271_left.bind (run row27686Orientation.signs 7 0x87418490984084a7807387a1a471)) = box27686_31_gram1272_run0 := by decide +kernel

private theorem box27686_31_gram1272_run : box27686_31_gram1271_left.bind (run row27686Orientation.signs 7 0x87418490984084a7807387a1a471) = box27686_31_gram1272_run0 :=
  box27686_31_gram1272_run0_eq

def box27686_31_gram1272 : Tree 12 := .close 7 0x87418490984084a7807387a1a471
private theorem box27686_31_gram1272_checked : box27686_31_gram1272.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1271_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1272_run (by decide +kernel)

private def box27686_31_gram1273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1271_right.bind (run row27686Orientation.signs 9 0x9074978340818490983084a7807387a1a471))).map Grid.toRows)
private def box27686_31_gram1273_run0 : Option (Grid 12) := box27686_31_gram1273_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1273_run0_eq : (box27686_31_gram1271_right.bind (run row27686Orientation.signs 9 0x9074978340818490983084a7807387a1a471)) = box27686_31_gram1273_run0 := by decide +kernel

private theorem box27686_31_gram1273_run : box27686_31_gram1271_right.bind (run row27686Orientation.signs 9 0x9074978340818490983084a7807387a1a471) = box27686_31_gram1273_run0 :=
  box27686_31_gram1273_run0_eq

def box27686_31_gram1273 : Tree 12 := .close 9 0x9074978340818490983084a7807387a1a471
private theorem box27686_31_gram1273_checked : box27686_31_gram1273.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1271_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1273_run (by decide +kernel)

def box27686_31_gram1271 : Tree 12 := .split 3 0x87a3a3717031 1 10 (64039745413261) box27686_31_gram1272 box27686_31_gram1273
private theorem box27686_31_gram1271_checked : box27686_31_gram1271.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1269_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram1271_run box27686_31_gram1271_left_eq box27686_31_gram1271_right_eq box27686_31_gram1272_checked box27686_31_gram1273_checked

def box27686_31_gram1269 : Tree 12 := .split 1 0x8471 3 7 (33953014083306) box27686_31_gram1270 box27686_31_gram1271
private theorem box27686_31_gram1269_checked : box27686_31_gram1269.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1268_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram1269_run box27686_31_gram1269_left_eq box27686_31_gram1269_right_eq box27686_31_gram1270_checked box27686_31_gram1271_checked

private def box27686_31_gram1274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1268_right.bind (run row27686Orientation.signs 22 0x9871973181907194917497839173807387a18190981091749783984084a7807387a187a3a4718471a3717031))).map Grid.toRows)
private def box27686_31_gram1274_run0 : Option (Grid 12) := box27686_31_gram1274_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1274_run0_eq : (box27686_31_gram1268_right.bind (run row27686Orientation.signs 22 0x9871973181907194917497839173807387a18190981091749783984084a7807387a187a3a4718471a3717031)) = box27686_31_gram1274_run0 := by decide +kernel

private theorem box27686_31_gram1274_run : box27686_31_gram1268_right.bind (run row27686Orientation.signs 22 0x9871973181907194917497839173807387a18190981091749783984084a7807387a187a3a4718471a3717031) = box27686_31_gram1274_run0 :=
  box27686_31_gram1274_run0_eq

def box27686_31_gram1274 : Tree 12 := .close 22 0x9871973181907194917497839173807387a18190981091749783984084a7807387a187a3a4718471a3717031
private theorem box27686_31_gram1274_checked : box27686_31_gram1274.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1268_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1274_run (by decide +kernel)

def box27686_31_gram1268 : Tree 12 := .split 0 0x0 1 7 (-95671894793167) box27686_31_gram1269 box27686_31_gram1274
private theorem box27686_31_gram1268_checked : box27686_31_gram1268.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1260_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram1268_run box27686_31_gram1268_left_eq box27686_31_gram1268_right_eq box27686_31_gram1269_checked box27686_31_gram1274_checked

def box27686_31_gram1260 : Tree 12 := .split 0 0x0 1 10 (52835198318171) box27686_31_gram1261 box27686_31_gram1268
private theorem box27686_31_gram1260_checked : box27686_31_gram1260.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1259_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram1260_run box27686_31_gram1260_left_eq box27686_31_gram1260_right_eq box27686_31_gram1261_checked box27686_31_gram1268_checked

private theorem box27686_31_gram1275_run : box27686_31_gram1259_right.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram1259_right :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram1259_right

private def box27686_31_gram1275_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1259_right 0 0 1 10 (52835198318171) false).map Grid.toRows)
private def box27686_31_gram1275_left : Option (Grid 12) := box27686_31_gram1275_leftRows.map Grid.ofRows
private theorem box27686_31_gram1275_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1259_right 0 0 1 10 (52835198318171) false = box27686_31_gram1275_left := by decide +kernel

private def box27686_31_gram1275_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1259_right 0 0 1 10 (52835198318171) true).map Grid.toRows)
private def box27686_31_gram1275_right : Option (Grid 12) := box27686_31_gram1275_rightRows.map Grid.ofRows
private theorem box27686_31_gram1275_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1259_right 0 0 1 10 (52835198318171) true = box27686_31_gram1275_right := by decide +kernel

private theorem box27686_31_gram1276_run : box27686_31_gram1275_left.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram1275_left :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram1275_left

private def box27686_31_gram1276_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1275_left 0 0 1 7 (-95671894793167) false).map Grid.toRows)
private def box27686_31_gram1276_left : Option (Grid 12) := box27686_31_gram1276_leftRows.map Grid.ofRows
private theorem box27686_31_gram1276_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1275_left 0 0 1 7 (-95671894793167) false = box27686_31_gram1276_left := by decide +kernel

private def box27686_31_gram1276_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1275_left 0 0 1 7 (-95671894793167) true).map Grid.toRows)
private def box27686_31_gram1276_right : Option (Grid 12) := box27686_31_gram1276_rightRows.map Grid.ofRows
private theorem box27686_31_gram1276_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1275_left 0 0 1 7 (-95671894793167) true = box27686_31_gram1276_right := by decide +kernel

private def box27686_31_gram1277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1276_left.bind (run row27686Orientation.signs 9 0x6320321060722130765375a1847132717031))).map Grid.toRows)
private def box27686_31_gram1277_run0 : Option (Grid 12) := box27686_31_gram1277_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1277_run0_eq : (box27686_31_gram1276_left.bind (run row27686Orientation.signs 9 0x6320321060722130765375a1847132717031)) = box27686_31_gram1277_run0 := by decide +kernel

private theorem box27686_31_gram1277_run : box27686_31_gram1276_left.bind (run row27686Orientation.signs 9 0x6320321060722130765375a1847132717031) = box27686_31_gram1277_run0 :=
  box27686_31_gram1277_run0_eq

private def box27686_31_gram1277_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1277_run0 0 0 3 7 (57385793225457) false).map Grid.toRows)
private def box27686_31_gram1277_left : Option (Grid 12) := box27686_31_gram1277_leftRows.map Grid.ofRows
private theorem box27686_31_gram1277_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1277_run0 0 0 3 7 (57385793225457) false = box27686_31_gram1277_left := by decide +kernel

private def box27686_31_gram1277_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1277_run0 0 0 3 7 (57385793225457) true).map Grid.toRows)
private def box27686_31_gram1277_right : Option (Grid 12) := box27686_31_gram1277_rightRows.map Grid.ofRows
private theorem box27686_31_gram1277_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1277_run0 0 0 3 7 (57385793225457) true = box27686_31_gram1277_right := by decide +kernel

private def box27686_31_gram1278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1277_left.bind (run row27686Orientation.signs 15 0x617375636370637575637653637575636375756363706073765363757031))).map Grid.toRows)
private def box27686_31_gram1278_run0 : Option (Grid 12) := box27686_31_gram1278_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1278_run0_eq : (box27686_31_gram1277_left.bind (run row27686Orientation.signs 15 0x617375636370637575637653637575636375756363706073765363757031)) = box27686_31_gram1278_run0 := by decide +kernel

private theorem box27686_31_gram1278_run : box27686_31_gram1277_left.bind (run row27686Orientation.signs 15 0x617375636370637575637653637575636375756363706073765363757031) = box27686_31_gram1278_run0 :=
  box27686_31_gram1278_run0_eq

private def box27686_31_gram1278_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1278_run0 0 0 1 10 (41630651223080) false).map Grid.toRows)
private def box27686_31_gram1278_left : Option (Grid 12) := box27686_31_gram1278_leftRows.map Grid.ofRows
private theorem box27686_31_gram1278_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1278_run0 0 0 1 10 (41630651223080) false = box27686_31_gram1278_left := by decide +kernel

private def box27686_31_gram1278_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1278_run0 0 0 1 10 (41630651223080) true).map Grid.toRows)
private def box27686_31_gram1278_right : Option (Grid 12) := box27686_31_gram1278_rightRows.map Grid.ofRows
private theorem box27686_31_gram1278_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1278_run0 0 0 1 10 (41630651223080) true = box27686_31_gram1278_right := by decide +kernel

private def box27686_31_gram1279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1278_left.bind (run row27686Orientation.signs 22 0x817484938173986387a186a184a14371a651437687a584a561a5a67564756375765385a175a154a1a4715471))).map Grid.toRows)
private def box27686_31_gram1279_run0 : Option (Grid 12) := box27686_31_gram1279_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1279_run0_eq : (box27686_31_gram1278_left.bind (run row27686Orientation.signs 22 0x817484938173986387a186a184a14371a651437687a584a561a5a67564756375765385a175a154a1a4715471)) = box27686_31_gram1279_run0 := by decide +kernel

private theorem box27686_31_gram1279_run : box27686_31_gram1278_left.bind (run row27686Orientation.signs 22 0x817484938173986387a186a184a14371a651437687a584a561a5a67564756375765385a175a154a1a4715471) = box27686_31_gram1279_run0 :=
  box27686_31_gram1279_run0_eq

def box27686_31_gram1279 : Tree 12 := .close 22 0x817484938173986387a186a184a14371a651437687a584a561a5a67564756375765385a175a154a1a4715471
private theorem box27686_31_gram1279_checked : box27686_31_gram1279.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1278_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1279_run (by decide +kernel)

private def box27686_31_gram1280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1278_right.bind (run row27686Orientation.signs 9 0x87418490984084a7807387a187a3a471a371))).map Grid.toRows)
private def box27686_31_gram1280_run0 : Option (Grid 12) := box27686_31_gram1280_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1280_run0_eq : (box27686_31_gram1278_right.bind (run row27686Orientation.signs 9 0x87418490984084a7807387a187a3a471a371)) = box27686_31_gram1280_run0 := by decide +kernel

private theorem box27686_31_gram1280_run : box27686_31_gram1278_right.bind (run row27686Orientation.signs 9 0x87418490984084a7807387a187a3a471a371) = box27686_31_gram1280_run0 :=
  box27686_31_gram1280_run0_eq

def box27686_31_gram1280 : Tree 12 := .close 9 0x87418490984084a7807387a187a3a471a371
private theorem box27686_31_gram1280_checked : box27686_31_gram1280.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1278_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1280_run (by decide +kernel)

def box27686_31_gram1278 : Tree 12 := .split 15 0x617375636370637575637653637575636375756363706073765363757031 1 10 (41630651223080) box27686_31_gram1279 box27686_31_gram1280
private theorem box27686_31_gram1278_checked : box27686_31_gram1278.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1277_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram1278_run box27686_31_gram1278_left_eq box27686_31_gram1278_right_eq box27686_31_gram1279_checked box27686_31_gram1280_checked

private def box27686_31_gram1281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1277_right.bind (run row27686Orientation.signs 22 0x9174978387a198308073873282a1a271a2512130321082732130321021303210213032109173217332717031))).map Grid.toRows)
private def box27686_31_gram1281_run0 : Option (Grid 12) := box27686_31_gram1281_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1281_run0_eq : (box27686_31_gram1277_right.bind (run row27686Orientation.signs 22 0x9174978387a198308073873282a1a271a2512130321082732130321021303210213032109173217332717031)) = box27686_31_gram1281_run0 := by decide +kernel

private theorem box27686_31_gram1281_run : box27686_31_gram1277_right.bind (run row27686Orientation.signs 22 0x9174978387a198308073873282a1a271a2512130321082732130321021303210213032109173217332717031) = box27686_31_gram1281_run0 :=
  box27686_31_gram1281_run0_eq

def box27686_31_gram1281 : Tree 12 := .close 22 0x9174978387a198308073873282a1a271a2512130321082732130321021303210213032109173217332717031
private theorem box27686_31_gram1281_checked : box27686_31_gram1281.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1277_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1281_run (by decide +kernel)

def box27686_31_gram1277 : Tree 12 := .split 9 0x6320321060722130765375a1847132717031 3 7 (57385793225457) box27686_31_gram1278 box27686_31_gram1281
private theorem box27686_31_gram1277_checked : box27686_31_gram1277.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1276_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram1277_run box27686_31_gram1277_left_eq box27686_31_gram1277_right_eq box27686_31_gram1278_checked box27686_31_gram1281_checked

private def box27686_31_gram1282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1276_right.bind (run row27686Orientation.signs 2 0xa4718471))).map Grid.toRows)
private def box27686_31_gram1282_run0 : Option (Grid 12) := box27686_31_gram1282_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1282_run0_eq : (box27686_31_gram1276_right.bind (run row27686Orientation.signs 2 0xa4718471)) = box27686_31_gram1282_run0 := by decide +kernel

private theorem box27686_31_gram1282_run : box27686_31_gram1276_right.bind (run row27686Orientation.signs 2 0xa4718471) = box27686_31_gram1282_run0 :=
  box27686_31_gram1282_run0_eq

private def box27686_31_gram1282_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1282_run0 0 0 3 7 (57385793225457) false).map Grid.toRows)
private def box27686_31_gram1282_left : Option (Grid 12) := box27686_31_gram1282_leftRows.map Grid.ofRows
private theorem box27686_31_gram1282_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1282_run0 0 0 3 7 (57385793225457) false = box27686_31_gram1282_left := by decide +kernel

private def box27686_31_gram1282_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1282_run0 0 0 3 7 (57385793225457) true).map Grid.toRows)
private def box27686_31_gram1282_right : Option (Grid 12) := box27686_31_gram1282_rightRows.map Grid.ofRows
private theorem box27686_31_gram1282_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1282_run0 0 0 3 7 (57385793225457) true = box27686_31_gram1282_right := by decide +kernel

private def box27686_31_gram1283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1282_left.bind (run row27686Orientation.signs 9 0x81748490984084a7807387a187a3a3717031))).map Grid.toRows)
private def box27686_31_gram1283_run0 : Option (Grid 12) := box27686_31_gram1283_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1283_run0_eq : (box27686_31_gram1282_left.bind (run row27686Orientation.signs 9 0x81748490984084a7807387a187a3a3717031)) = box27686_31_gram1283_run0 := by decide +kernel

private theorem box27686_31_gram1283_run : box27686_31_gram1282_left.bind (run row27686Orientation.signs 9 0x81748490984084a7807387a187a3a3717031) = box27686_31_gram1283_run0 :=
  box27686_31_gram1283_run0_eq

def box27686_31_gram1283 : Tree 12 := .close 9 0x81748490984084a7807387a187a3a3717031
private theorem box27686_31_gram1283_checked : box27686_31_gram1283.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1282_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1283_run (by decide +kernel)

private def box27686_31_gram1284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1282_right.bind (run row27686Orientation.signs 9 0x81748490983084a7807387a187a3a3717031))).map Grid.toRows)
private def box27686_31_gram1284_run0 : Option (Grid 12) := box27686_31_gram1284_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1284_run0_eq : (box27686_31_gram1282_right.bind (run row27686Orientation.signs 9 0x81748490983084a7807387a187a3a3717031)) = box27686_31_gram1284_run0 := by decide +kernel

private theorem box27686_31_gram1284_run : box27686_31_gram1282_right.bind (run row27686Orientation.signs 9 0x81748490983084a7807387a187a3a3717031) = box27686_31_gram1284_run0 :=
  box27686_31_gram1284_run0_eq

def box27686_31_gram1284 : Tree 12 := .close 9 0x81748490983084a7807387a187a3a3717031
private theorem box27686_31_gram1284_checked : box27686_31_gram1284.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1282_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1284_run (by decide +kernel)

def box27686_31_gram1282 : Tree 12 := .split 2 0xa4718471 3 7 (57385793225457) box27686_31_gram1283 box27686_31_gram1284
private theorem box27686_31_gram1282_checked : box27686_31_gram1282.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1276_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram1282_run box27686_31_gram1282_left_eq box27686_31_gram1282_right_eq box27686_31_gram1283_checked box27686_31_gram1284_checked

def box27686_31_gram1276 : Tree 12 := .split 0 0x0 1 7 (-95671894793167) box27686_31_gram1277 box27686_31_gram1282
private theorem box27686_31_gram1276_checked : box27686_31_gram1276.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1275_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram1276_run box27686_31_gram1276_left_eq box27686_31_gram1276_right_eq box27686_31_gram1277_checked box27686_31_gram1282_checked

private theorem box27686_31_gram1285_run : box27686_31_gram1275_right.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram1275_right :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram1275_right

private def box27686_31_gram1285_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1275_right 0 0 1 7 (-95671894793167) false).map Grid.toRows)
private def box27686_31_gram1285_left : Option (Grid 12) := box27686_31_gram1285_leftRows.map Grid.ofRows
private theorem box27686_31_gram1285_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1275_right 0 0 1 7 (-95671894793167) false = box27686_31_gram1285_left := by decide +kernel

private def box27686_31_gram1285_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1275_right 0 0 1 7 (-95671894793167) true).map Grid.toRows)
private def box27686_31_gram1285_right : Option (Grid 12) := box27686_31_gram1285_rightRows.map Grid.ofRows
private theorem box27686_31_gram1285_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1275_right 0 0 1 7 (-95671894793167) true = box27686_31_gram1285_right := by decide +kernel

private def box27686_31_gram1286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1285_left.bind (run row27686Orientation.signs 2 0x32102130))).map Grid.toRows)
private def box27686_31_gram1286_run0 : Option (Grid 12) := box27686_31_gram1286_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1286_run0_eq : (box27686_31_gram1285_left.bind (run row27686Orientation.signs 2 0x32102130)) = box27686_31_gram1286_run0 := by decide +kernel

private theorem box27686_31_gram1286_run : box27686_31_gram1285_left.bind (run row27686Orientation.signs 2 0x32102130) = box27686_31_gram1286_run0 :=
  box27686_31_gram1286_run0_eq

private def box27686_31_gram1286_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1286_run0 0 0 3 7 (57385793225457) false).map Grid.toRows)
private def box27686_31_gram1286_left : Option (Grid 12) := box27686_31_gram1286_leftRows.map Grid.ofRows
private theorem box27686_31_gram1286_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1286_run0 0 0 3 7 (57385793225457) false = box27686_31_gram1286_left := by decide +kernel

private def box27686_31_gram1286_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1286_run0 0 0 3 7 (57385793225457) true).map Grid.toRows)
private def box27686_31_gram1286_right : Option (Grid 12) := box27686_31_gram1286_rightRows.map Grid.ofRows
private theorem box27686_31_gram1286_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1286_run0 0 0 3 7 (57385793225457) true = box27686_31_gram1286_right := by decide +kernel

private def box27686_31_gram1287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1286_left.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_31_gram1287_run0 : Option (Grid 12) := box27686_31_gram1287_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1287_run0_eq : (box27686_31_gram1286_left.bind (run row27686Orientation.signs 1 0x7031)) = box27686_31_gram1287_run0 := by decide +kernel

private theorem box27686_31_gram1287_run : box27686_31_gram1286_left.bind (run row27686Orientation.signs 1 0x7031) = box27686_31_gram1287_run0 :=
  box27686_31_gram1287_run0_eq

private def box27686_31_gram1287_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1287_run0 0 0 1 10 (64039745413261) false).map Grid.toRows)
private def box27686_31_gram1287_left : Option (Grid 12) := box27686_31_gram1287_leftRows.map Grid.ofRows
private theorem box27686_31_gram1287_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1287_run0 0 0 1 10 (64039745413261) false = box27686_31_gram1287_left := by decide +kernel

private def box27686_31_gram1287_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1287_run0 0 0 1 10 (64039745413261) true).map Grid.toRows)
private def box27686_31_gram1287_right : Option (Grid 12) := box27686_31_gram1287_rightRows.map Grid.ofRows
private theorem box27686_31_gram1287_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1287_run0 0 0 1 10 (64039745413261) true = box27686_31_gram1287_right := by decide +kernel

private def box27686_31_gram1288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1287_left.bind (run row27686Orientation.signs 11 0x87418490984084a78493807387a1437187a3a471a371))).map Grid.toRows)
private def box27686_31_gram1288_run0 : Option (Grid 12) := box27686_31_gram1288_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1288_run0_eq : (box27686_31_gram1287_left.bind (run row27686Orientation.signs 11 0x87418490984084a78493807387a1437187a3a471a371)) = box27686_31_gram1288_run0 := by decide +kernel

private theorem box27686_31_gram1288_run : box27686_31_gram1287_left.bind (run row27686Orientation.signs 11 0x87418490984084a78493807387a1437187a3a471a371) = box27686_31_gram1288_run0 :=
  box27686_31_gram1288_run0_eq

def box27686_31_gram1288 : Tree 12 := .close 11 0x87418490984084a78493807387a1437187a3a471a371
private theorem box27686_31_gram1288_checked : box27686_31_gram1288.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1287_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1288_run (by decide +kernel)

private def box27686_31_gram1289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1287_right.bind (run row27686Orientation.signs 11 0x87418490983084a78493807387a1437187a3a471a371))).map Grid.toRows)
private def box27686_31_gram1289_run0 : Option (Grid 12) := box27686_31_gram1289_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1289_run0_eq : (box27686_31_gram1287_right.bind (run row27686Orientation.signs 11 0x87418490983084a78493807387a1437187a3a471a371)) = box27686_31_gram1289_run0 := by decide +kernel

private theorem box27686_31_gram1289_run : box27686_31_gram1287_right.bind (run row27686Orientation.signs 11 0x87418490983084a78493807387a1437187a3a471a371) = box27686_31_gram1289_run0 :=
  box27686_31_gram1289_run0_eq

def box27686_31_gram1289 : Tree 12 := .close 11 0x87418490983084a78493807387a1437187a3a471a371
private theorem box27686_31_gram1289_checked : box27686_31_gram1289.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1287_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1289_run (by decide +kernel)

def box27686_31_gram1287 : Tree 12 := .split 1 0x7031 1 10 (64039745413261) box27686_31_gram1288 box27686_31_gram1289
private theorem box27686_31_gram1287_checked : box27686_31_gram1287.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1286_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram1287_run box27686_31_gram1287_left_eq box27686_31_gram1287_right_eq box27686_31_gram1288_checked box27686_31_gram1289_checked

private def box27686_31_gram1290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1286_right.bind (run row27686Orientation.signs 11 0x213032102130321021309741a2739173a37132717031))).map Grid.toRows)
private def box27686_31_gram1290_run0 : Option (Grid 12) := box27686_31_gram1290_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1290_run0_eq : (box27686_31_gram1286_right.bind (run row27686Orientation.signs 11 0x213032102130321021309741a2739173a37132717031)) = box27686_31_gram1290_run0 := by decide +kernel

private theorem box27686_31_gram1290_run : box27686_31_gram1286_right.bind (run row27686Orientation.signs 11 0x213032102130321021309741a2739173a37132717031) = box27686_31_gram1290_run0 :=
  box27686_31_gram1290_run0_eq

private def box27686_31_gram1290_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1290_run0 0 0 1 10 (64039745413261) false).map Grid.toRows)
private def box27686_31_gram1290_left : Option (Grid 12) := box27686_31_gram1290_leftRows.map Grid.ofRows
private theorem box27686_31_gram1290_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1290_run0 0 0 1 10 (64039745413261) false = box27686_31_gram1290_left := by decide +kernel

private def box27686_31_gram1290_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1290_run0 0 0 1 10 (64039745413261) true).map Grid.toRows)
private def box27686_31_gram1290_right : Option (Grid 12) := box27686_31_gram1290_rightRows.map Grid.ofRows
private theorem box27686_31_gram1290_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1290_run0 0 0 1 10 (64039745413261) true = box27686_31_gram1290_right := by decide +kernel

private def box27686_31_gram1291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1290_left.bind (run row27686Orientation.signs 16 0x98109174978390838173807387a198308073873282a1827387a3a371a271a321))).map Grid.toRows)
private def box27686_31_gram1291_run0 : Option (Grid 12) := box27686_31_gram1291_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1291_run0_eq : (box27686_31_gram1290_left.bind (run row27686Orientation.signs 16 0x98109174978390838173807387a198308073873282a1827387a3a371a271a321)) = box27686_31_gram1291_run0 := by decide +kernel

private theorem box27686_31_gram1291_run : box27686_31_gram1290_left.bind (run row27686Orientation.signs 16 0x98109174978390838173807387a198308073873282a1827387a3a371a271a321) = box27686_31_gram1291_run0 :=
  box27686_31_gram1291_run0_eq

def box27686_31_gram1291 : Tree 12 := .close 16 0x98109174978390838173807387a198308073873282a1827387a3a371a271a321
private theorem box27686_31_gram1291_checked : box27686_31_gram1291.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1290_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1291_run (by decide +kernel)

private def box27686_31_gram1292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1290_right.bind (run row27686Orientation.signs 22 0x981090a89174a98397838173807387a19871974087a3a073a341403143714351a051a941507375a154a1a471))).map Grid.toRows)
private def box27686_31_gram1292_run0 : Option (Grid 12) := box27686_31_gram1292_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1292_run0_eq : (box27686_31_gram1290_right.bind (run row27686Orientation.signs 22 0x981090a89174a98397838173807387a19871974087a3a073a341403143714351a051a941507375a154a1a471)) = box27686_31_gram1292_run0 := by decide +kernel

private theorem box27686_31_gram1292_run : box27686_31_gram1290_right.bind (run row27686Orientation.signs 22 0x981090a89174a98397838173807387a19871974087a3a073a341403143714351a051a941507375a154a1a471) = box27686_31_gram1292_run0 :=
  box27686_31_gram1292_run0_eq

def box27686_31_gram1292 : Tree 12 := .close 22 0x981090a89174a98397838173807387a19871974087a3a073a341403143714351a051a941507375a154a1a471
private theorem box27686_31_gram1292_checked : box27686_31_gram1292.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1290_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1292_run (by decide +kernel)

def box27686_31_gram1290 : Tree 12 := .split 11 0x213032102130321021309741a2739173a37132717031 1 10 (64039745413261) box27686_31_gram1291 box27686_31_gram1292
private theorem box27686_31_gram1290_checked : box27686_31_gram1290.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1286_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram1290_run box27686_31_gram1290_left_eq box27686_31_gram1290_right_eq box27686_31_gram1291_checked box27686_31_gram1292_checked

def box27686_31_gram1286 : Tree 12 := .split 2 0x32102130 3 7 (57385793225457) box27686_31_gram1287 box27686_31_gram1290
private theorem box27686_31_gram1286_checked : box27686_31_gram1286.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1285_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram1286_run box27686_31_gram1286_left_eq box27686_31_gram1286_right_eq box27686_31_gram1287_checked box27686_31_gram1290_checked

private def box27686_31_gram1293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1285_right.bind (run row27686Orientation.signs 2 0xa4718471))).map Grid.toRows)
private def box27686_31_gram1293_run0 : Option (Grid 12) := box27686_31_gram1293_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1293_run0_eq : (box27686_31_gram1285_right.bind (run row27686Orientation.signs 2 0xa4718471)) = box27686_31_gram1293_run0 := by decide +kernel

private theorem box27686_31_gram1293_run : box27686_31_gram1285_right.bind (run row27686Orientation.signs 2 0xa4718471) = box27686_31_gram1293_run0 :=
  box27686_31_gram1293_run0_eq

private def box27686_31_gram1293_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1293_run0 0 0 3 7 (57385793225457) false).map Grid.toRows)
private def box27686_31_gram1293_left : Option (Grid 12) := box27686_31_gram1293_leftRows.map Grid.ofRows
private theorem box27686_31_gram1293_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1293_run0 0 0 3 7 (57385793225457) false = box27686_31_gram1293_left := by decide +kernel

private def box27686_31_gram1293_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1293_run0 0 0 3 7 (57385793225457) true).map Grid.toRows)
private def box27686_31_gram1293_right : Option (Grid 12) := box27686_31_gram1293_rightRows.map Grid.ofRows
private theorem box27686_31_gram1293_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1293_run0 0 0 3 7 (57385793225457) true = box27686_31_gram1293_right := by decide +kernel

private def box27686_31_gram1294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1293_left.bind (run row27686Orientation.signs 12 0x98109174817497838490983084a7807387a187a3a3717031))).map Grid.toRows)
private def box27686_31_gram1294_run0 : Option (Grid 12) := box27686_31_gram1294_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1294_run0_eq : (box27686_31_gram1293_left.bind (run row27686Orientation.signs 12 0x98109174817497838490983084a7807387a187a3a3717031)) = box27686_31_gram1294_run0 := by decide +kernel

private theorem box27686_31_gram1294_run : box27686_31_gram1293_left.bind (run row27686Orientation.signs 12 0x98109174817497838490983084a7807387a187a3a3717031) = box27686_31_gram1294_run0 :=
  box27686_31_gram1294_run0_eq

def box27686_31_gram1294 : Tree 12 := .close 12 0x98109174817497838490983084a7807387a187a3a3717031
private theorem box27686_31_gram1294_checked : box27686_31_gram1294.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1293_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1294_run (by decide +kernel)

private def box27686_31_gram1295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1293_right.bind (run row27686Orientation.signs 10 0x91749783918098308173807387a187a3a3717031))).map Grid.toRows)
private def box27686_31_gram1295_run0 : Option (Grid 12) := box27686_31_gram1295_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1295_run0_eq : (box27686_31_gram1293_right.bind (run row27686Orientation.signs 10 0x91749783918098308173807387a187a3a3717031)) = box27686_31_gram1295_run0 := by decide +kernel

private theorem box27686_31_gram1295_run : box27686_31_gram1293_right.bind (run row27686Orientation.signs 10 0x91749783918098308173807387a187a3a3717031) = box27686_31_gram1295_run0 :=
  box27686_31_gram1295_run0_eq

def box27686_31_gram1295 : Tree 12 := .close 10 0x91749783918098308173807387a187a3a3717031
private theorem box27686_31_gram1295_checked : box27686_31_gram1295.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1293_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1295_run (by decide +kernel)

def box27686_31_gram1293 : Tree 12 := .split 2 0xa4718471 3 7 (57385793225457) box27686_31_gram1294 box27686_31_gram1295
private theorem box27686_31_gram1293_checked : box27686_31_gram1293.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1285_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram1293_run box27686_31_gram1293_left_eq box27686_31_gram1293_right_eq box27686_31_gram1294_checked box27686_31_gram1295_checked

def box27686_31_gram1285 : Tree 12 := .split 0 0x0 1 7 (-95671894793167) box27686_31_gram1286 box27686_31_gram1293
private theorem box27686_31_gram1285_checked : box27686_31_gram1285.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1275_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram1285_run box27686_31_gram1285_left_eq box27686_31_gram1285_right_eq box27686_31_gram1286_checked box27686_31_gram1293_checked

def box27686_31_gram1275 : Tree 12 := .split 0 0x0 1 10 (52835198318171) box27686_31_gram1276 box27686_31_gram1285
private theorem box27686_31_gram1275_checked : box27686_31_gram1275.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1259_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram1275_run box27686_31_gram1275_left_eq box27686_31_gram1275_right_eq box27686_31_gram1276_checked box27686_31_gram1285_checked

def box27686_31_gram1259 : Tree 12 := .split 0 0x0 3 7 (45669403654382) box27686_31_gram1260 box27686_31_gram1275
theorem box27686_31_gram1259_checked : box27686_31_gram1259.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1258_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram1259_run box27686_31_gram1259_left_eq box27686_31_gram1259_right_eq box27686_31_gram1260_checked box27686_31_gram1275_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
