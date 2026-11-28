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
private def box27686_26_gram1260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1259_left.bind (run row27686Orientation.signs 9 0x321021303210213032102130321021733271))).map Grid.toRows)
private def box27686_26_gram1260_run0 : Option (Grid 12) := box27686_26_gram1260_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1260_run0_eq : (box27686_26_gram1259_left.bind (run row27686Orientation.signs 9 0x321021303210213032102130321021733271)) = box27686_26_gram1260_run0 := by decide +kernel

private theorem box27686_26_gram1260_run : box27686_26_gram1259_left.bind (run row27686Orientation.signs 9 0x321021303210213032102130321021733271) = box27686_26_gram1260_run0 :=
  box27686_26_gram1260_run0_eq

private def box27686_26_gram1260_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1260_run0 0 0 3 7 (90857651920362) false).map Grid.toRows)
private def box27686_26_gram1260_left : Option (Grid 12) := box27686_26_gram1260_leftRows.map Grid.ofRows
private theorem box27686_26_gram1260_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1260_run0 0 0 3 7 (90857651920362) false = box27686_26_gram1260_left := by decide +kernel

private def box27686_26_gram1260_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1260_run0 0 0 3 7 (90857651920362) true).map Grid.toRows)
private def box27686_26_gram1260_right : Option (Grid 12) := box27686_26_gram1260_rightRows.map Grid.ofRows
private theorem box27686_26_gram1260_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1260_run0 0 0 3 7 (90857651920362) true = box27686_26_gram1260_right := by decide +kernel

private theorem box27686_26_gram1261_run : box27686_26_gram1260_left.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram1260_left :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram1260_left

private def box27686_26_gram1261_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1260_left 0 0 1 10 (50318914074800) false).map Grid.toRows)
private def box27686_26_gram1261_left : Option (Grid 12) := box27686_26_gram1261_leftRows.map Grid.ofRows
private theorem box27686_26_gram1261_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1260_left 0 0 1 10 (50318914074800) false = box27686_26_gram1261_left := by decide +kernel

private def box27686_26_gram1261_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1260_left 0 0 1 10 (50318914074800) true).map Grid.toRows)
private def box27686_26_gram1261_right : Option (Grid 12) := box27686_26_gram1261_rightRows.map Grid.ofRows
private theorem box27686_26_gram1261_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1260_left 0 0 1 10 (50318914074800) true = box27686_26_gram1261_right := by decide +kernel

private theorem box27686_26_gram1262_run : box27686_26_gram1261_left.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram1261_left :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram1261_left

private def box27686_26_gram1262_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1261_left 0 0 1 7 (-95266550921493) false).map Grid.toRows)
private def box27686_26_gram1262_left : Option (Grid 12) := box27686_26_gram1262_leftRows.map Grid.ofRows
private theorem box27686_26_gram1262_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1261_left 0 0 1 7 (-95266550921493) false = box27686_26_gram1262_left := by decide +kernel

private def box27686_26_gram1262_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1261_left 0 0 1 7 (-95266550921493) true).map Grid.toRows)
private def box27686_26_gram1262_right : Option (Grid 12) := box27686_26_gram1262_rightRows.map Grid.ofRows
private theorem box27686_26_gram1262_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1261_left 0 0 1 7 (-95266550921493) true = box27686_26_gram1262_right := by decide +kernel

private def box27686_26_gram1263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1262_left.bind (run row27686Orientation.signs 27 0x87a1874184a08490983084a781a7a0838073873282a1a271a251a051a321502121303210a251843121308273a4714371327187317031))).map Grid.toRows)
private def box27686_26_gram1263_run0 : Option (Grid 12) := box27686_26_gram1263_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1263_run0_eq : (box27686_26_gram1262_left.bind (run row27686Orientation.signs 27 0x87a1874184a08490983084a781a7a0838073873282a1a271a251a051a321502121303210a251843121308273a4714371327187317031)) = box27686_26_gram1263_run0 := by decide +kernel

private theorem box27686_26_gram1263_run : box27686_26_gram1262_left.bind (run row27686Orientation.signs 27 0x87a1874184a08490983084a781a7a0838073873282a1a271a251a051a321502121303210a251843121308273a4714371327187317031) = box27686_26_gram1263_run0 :=
  box27686_26_gram1263_run0_eq

def box27686_26_gram1263 : Tree 12 := .close 27 0x87a1874184a08490983084a781a7a0838073873282a1a271a251a051a321502121303210a251843121308273a4714371327187317031
private theorem box27686_26_gram1263_checked : box27686_26_gram1263.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1262_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1263_run (by decide +kernel)

private def box27686_26_gram1264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1262_right.bind (run row27686Orientation.signs 10 0x87418490983084a78173807387a1a47184717031))).map Grid.toRows)
private def box27686_26_gram1264_run0 : Option (Grid 12) := box27686_26_gram1264_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1264_run0_eq : (box27686_26_gram1262_right.bind (run row27686Orientation.signs 10 0x87418490983084a78173807387a1a47184717031)) = box27686_26_gram1264_run0 := by decide +kernel

private theorem box27686_26_gram1264_run : box27686_26_gram1262_right.bind (run row27686Orientation.signs 10 0x87418490983084a78173807387a1a47184717031) = box27686_26_gram1264_run0 :=
  box27686_26_gram1264_run0_eq

def box27686_26_gram1264 : Tree 12 := .close 10 0x87418490983084a78173807387a1a47184717031
private theorem box27686_26_gram1264_checked : box27686_26_gram1264.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1262_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1264_run (by decide +kernel)

def box27686_26_gram1262 : Tree 12 := .split 0 0x0 1 7 (-95266550921493) box27686_26_gram1263 box27686_26_gram1264
private theorem box27686_26_gram1262_checked : box27686_26_gram1262.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1261_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1262_run box27686_26_gram1262_left_eq box27686_26_gram1262_right_eq box27686_26_gram1263_checked box27686_26_gram1264_checked

private theorem box27686_26_gram1265_run : box27686_26_gram1261_right.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram1261_right :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram1261_right

private def box27686_26_gram1265_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1261_right 0 0 1 7 (-95266550921493) false).map Grid.toRows)
private def box27686_26_gram1265_left : Option (Grid 12) := box27686_26_gram1265_leftRows.map Grid.ofRows
private theorem box27686_26_gram1265_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1261_right 0 0 1 7 (-95266550921493) false = box27686_26_gram1265_left := by decide +kernel

private def box27686_26_gram1265_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1261_right 0 0 1 7 (-95266550921493) true).map Grid.toRows)
private def box27686_26_gram1265_right : Option (Grid 12) := box27686_26_gram1265_rightRows.map Grid.ofRows
private theorem box27686_26_gram1265_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1261_right 0 0 1 7 (-95266550921493) true = box27686_26_gram1265_right := by decide +kernel

private def box27686_26_gram1266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1265_left.bind (run row27686Orientation.signs 31 0x817487a184a0849084a78493a083a07380739832873282a1a2719231a321213032108273a2712130321092302130321091732173a4714371327187317031))).map Grid.toRows)
private def box27686_26_gram1266_run0 : Option (Grid 12) := box27686_26_gram1266_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1266_run0_eq : (box27686_26_gram1265_left.bind (run row27686Orientation.signs 31 0x817487a184a0849084a78493a083a07380739832873282a1a2719231a321213032108273a2712130321092302130321091732173a4714371327187317031)) = box27686_26_gram1266_run0 := by decide +kernel

private theorem box27686_26_gram1266_run : box27686_26_gram1265_left.bind (run row27686Orientation.signs 31 0x817487a184a0849084a78493a083a07380739832873282a1a2719231a321213032108273a2712130321092302130321091732173a4714371327187317031) = box27686_26_gram1266_run0 :=
  box27686_26_gram1266_run0_eq

def box27686_26_gram1266 : Tree 12 := .close 31 0x817487a184a0849084a78493a083a07380739832873282a1a2719231a321213032108273a2712130321092302130321091732173a4714371327187317031
private theorem box27686_26_gram1266_checked : box27686_26_gram1266.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1265_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1266_run (by decide +kernel)

private def box27686_26_gram1267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1265_right.bind (run row27686Orientation.signs 2 0xa4718471))).map Grid.toRows)
private def box27686_26_gram1267_run0 : Option (Grid 12) := box27686_26_gram1267_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1267_run0_eq : (box27686_26_gram1265_right.bind (run row27686Orientation.signs 2 0xa4718471)) = box27686_26_gram1267_run0 := by decide +kernel

private theorem box27686_26_gram1267_run : box27686_26_gram1265_right.bind (run row27686Orientation.signs 2 0xa4718471) = box27686_26_gram1267_run0 :=
  box27686_26_gram1267_run0_eq

private def box27686_26_gram1267_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1267_run0 0 0 3 7 (79065890324188) false).map Grid.toRows)
private def box27686_26_gram1267_left : Option (Grid 12) := box27686_26_gram1267_leftRows.map Grid.ofRows
private theorem box27686_26_gram1267_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1267_run0 0 0 3 7 (79065890324188) false = box27686_26_gram1267_left := by decide +kernel

private def box27686_26_gram1267_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1267_run0 0 0 3 7 (79065890324188) true).map Grid.toRows)
private def box27686_26_gram1267_right : Option (Grid 12) := box27686_26_gram1267_rightRows.map Grid.ofRows
private theorem box27686_26_gram1267_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1267_run0 0 0 3 7 (79065890324188) true = box27686_26_gram1267_right := by decide +kernel

private def box27686_26_gram1268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1267_left.bind (run row27686Orientation.signs 9 0x81748490983084a7807387a187a3a3717031))).map Grid.toRows)
private def box27686_26_gram1268_run0 : Option (Grid 12) := box27686_26_gram1268_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1268_run0_eq : (box27686_26_gram1267_left.bind (run row27686Orientation.signs 9 0x81748490983084a7807387a187a3a3717031)) = box27686_26_gram1268_run0 := by decide +kernel

private theorem box27686_26_gram1268_run : box27686_26_gram1267_left.bind (run row27686Orientation.signs 9 0x81748490983084a7807387a187a3a3717031) = box27686_26_gram1268_run0 :=
  box27686_26_gram1268_run0_eq

def box27686_26_gram1268 : Tree 12 := .close 9 0x81748490983084a7807387a187a3a3717031
private theorem box27686_26_gram1268_checked : box27686_26_gram1268.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1267_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1268_run (by decide +kernel)

private def box27686_26_gram1269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1267_right.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_26_gram1269_run0 : Option (Grid 12) := box27686_26_gram1269_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1269_run0_eq : (box27686_26_gram1267_right.bind (run row27686Orientation.signs 1 0x7031)) = box27686_26_gram1269_run0 := by decide +kernel

private theorem box27686_26_gram1269_run : box27686_26_gram1267_right.bind (run row27686Orientation.signs 1 0x7031) = box27686_26_gram1269_run0 :=
  box27686_26_gram1269_run0_eq

private def box27686_26_gram1269_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1269_run0 0 0 1 10 (61637225061036) false).map Grid.toRows)
private def box27686_26_gram1269_left : Option (Grid 12) := box27686_26_gram1269_leftRows.map Grid.ofRows
private theorem box27686_26_gram1269_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1269_run0 0 0 1 10 (61637225061036) false = box27686_26_gram1269_left := by decide +kernel

private def box27686_26_gram1269_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1269_run0 0 0 1 10 (61637225061036) true).map Grid.toRows)
private def box27686_26_gram1269_right : Option (Grid 12) := box27686_26_gram1269_rightRows.map Grid.ofRows
private theorem box27686_26_gram1269_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1269_run0 0 0 1 10 (61637225061036) true = box27686_26_gram1269_right := by decide +kernel

private def box27686_26_gram1270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1269_left.bind (run row27686Orientation.signs 6 0x8741849098308173807387a1))).map Grid.toRows)
private def box27686_26_gram1270_run0 : Option (Grid 12) := box27686_26_gram1270_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1270_run0_eq : (box27686_26_gram1269_left.bind (run row27686Orientation.signs 6 0x8741849098308173807387a1)) = box27686_26_gram1270_run0 := by decide +kernel

private theorem box27686_26_gram1270_run : box27686_26_gram1269_left.bind (run row27686Orientation.signs 6 0x8741849098308173807387a1) = box27686_26_gram1270_run0 :=
  box27686_26_gram1270_run0_eq

def box27686_26_gram1270 : Tree 12 := .close 6 0x8741849098308173807387a1
private theorem box27686_26_gram1270_checked : box27686_26_gram1270.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1269_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1270_run (by decide +kernel)

private def box27686_26_gram1271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1269_right.bind (run row27686Orientation.signs 9 0x87418490984084a78173807387a187a3a371))).map Grid.toRows)
private def box27686_26_gram1271_run0 : Option (Grid 12) := box27686_26_gram1271_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1271_run0_eq : (box27686_26_gram1269_right.bind (run row27686Orientation.signs 9 0x87418490984084a78173807387a187a3a371)) = box27686_26_gram1271_run0 := by decide +kernel

private theorem box27686_26_gram1271_run : box27686_26_gram1269_right.bind (run row27686Orientation.signs 9 0x87418490984084a78173807387a187a3a371) = box27686_26_gram1271_run0 :=
  box27686_26_gram1271_run0_eq

def box27686_26_gram1271 : Tree 12 := .close 9 0x87418490984084a78173807387a187a3a371
private theorem box27686_26_gram1271_checked : box27686_26_gram1271.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1269_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1271_run (by decide +kernel)

def box27686_26_gram1269 : Tree 12 := .split 1 0x7031 1 10 (61637225061036) box27686_26_gram1270 box27686_26_gram1271
private theorem box27686_26_gram1269_checked : box27686_26_gram1269.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1267_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1269_run box27686_26_gram1269_left_eq box27686_26_gram1269_right_eq box27686_26_gram1270_checked box27686_26_gram1271_checked

def box27686_26_gram1267 : Tree 12 := .split 2 0xa4718471 3 7 (79065890324188) box27686_26_gram1268 box27686_26_gram1269
private theorem box27686_26_gram1267_checked : box27686_26_gram1267.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1265_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1267_run box27686_26_gram1267_left_eq box27686_26_gram1267_right_eq box27686_26_gram1268_checked box27686_26_gram1269_checked

def box27686_26_gram1265 : Tree 12 := .split 0 0x0 1 7 (-95266550921493) box27686_26_gram1266 box27686_26_gram1267
private theorem box27686_26_gram1265_checked : box27686_26_gram1265.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1261_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1265_run box27686_26_gram1265_left_eq box27686_26_gram1265_right_eq box27686_26_gram1266_checked box27686_26_gram1267_checked

def box27686_26_gram1261 : Tree 12 := .split 0 0x0 1 10 (50318914074800) box27686_26_gram1262 box27686_26_gram1265
private theorem box27686_26_gram1261_checked : box27686_26_gram1261.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1260_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1261_run box27686_26_gram1261_left_eq box27686_26_gram1261_right_eq box27686_26_gram1262_checked box27686_26_gram1265_checked

private def box27686_26_gram1272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1260_right.bind (run row27686Orientation.signs 19 0x71a881a787a187318721713282a1a27121303210827371322130321021303210a27321733271))).map Grid.toRows)
private def box27686_26_gram1272_run0 : Option (Grid 12) := box27686_26_gram1272_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1272_run0_eq : (box27686_26_gram1260_right.bind (run row27686Orientation.signs 19 0x71a881a787a187318721713282a1a27121303210827371322130321021303210a27321733271)) = box27686_26_gram1272_run0 := by decide +kernel

private theorem box27686_26_gram1272_run : box27686_26_gram1260_right.bind (run row27686Orientation.signs 19 0x71a881a787a187318721713282a1a27121303210827371322130321021303210a27321733271) = box27686_26_gram1272_run0 :=
  box27686_26_gram1272_run0_eq

def box27686_26_gram1272 : Tree 12 := .close 19 0x71a881a787a187318721713282a1a27121303210827371322130321021303210a27321733271
private theorem box27686_26_gram1272_checked : box27686_26_gram1272.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1260_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1272_run (by decide +kernel)

def box27686_26_gram1260 : Tree 12 := .split 9 0x321021303210213032102130321021733271 3 7 (90857651920362) box27686_26_gram1261 box27686_26_gram1272
theorem box27686_26_gram1260_checked : box27686_26_gram1260.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1259_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1260_run box27686_26_gram1260_left_eq box27686_26_gram1260_right_eq box27686_26_gram1261_checked box27686_26_gram1272_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
