module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box30.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box30.Bounds

/-! # Gram checks for row 27686 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_30_gram1193_run : box27686_30_gram1192_left.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram1192_left :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram1192_left

private def box27686_30_gram1193_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1192_left 0 0 3 7 (45271753705121) false).map Grid.toRows)
private def box27686_30_gram1193_left : Option (Grid 12) := box27686_30_gram1193_leftRows.map Grid.ofRows
private theorem box27686_30_gram1193_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1192_left 0 0 3 7 (45271753705121) false = box27686_30_gram1193_left := by decide +kernel

private def box27686_30_gram1193_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1192_left 0 0 3 7 (45271753705121) true).map Grid.toRows)
private def box27686_30_gram1193_right : Option (Grid 12) := box27686_30_gram1193_rightRows.map Grid.ofRows
private theorem box27686_30_gram1193_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1192_left 0 0 3 7 (45271753705121) true = box27686_30_gram1193_right := by decide +kernel

private theorem box27686_30_gram1194_run : box27686_30_gram1193_left.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram1193_left :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram1193_left

private def box27686_30_gram1194_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1193_left 0 0 1 10 (52331092921398) false).map Grid.toRows)
private def box27686_30_gram1194_left : Option (Grid 12) := box27686_30_gram1194_leftRows.map Grid.ofRows
private theorem box27686_30_gram1194_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1193_left 0 0 1 10 (52331092921398) false = box27686_30_gram1194_left := by decide +kernel

private def box27686_30_gram1194_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1193_left 0 0 1 10 (52331092921398) true).map Grid.toRows)
private def box27686_30_gram1194_right : Option (Grid 12) := box27686_30_gram1194_rightRows.map Grid.ofRows
private theorem box27686_30_gram1194_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1193_left 0 0 1 10 (52331092921398) true = box27686_30_gram1194_right := by decide +kernel

private theorem box27686_30_gram1195_run : box27686_30_gram1194_left.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram1194_left :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram1194_left

private def box27686_30_gram1195_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1194_left 0 0 1 7 (-95592057053141) false).map Grid.toRows)
private def box27686_30_gram1195_left : Option (Grid 12) := box27686_30_gram1195_leftRows.map Grid.ofRows
private theorem box27686_30_gram1195_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1194_left 0 0 1 7 (-95592057053141) false = box27686_30_gram1195_left := by decide +kernel

private def box27686_30_gram1195_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1194_left 0 0 1 7 (-95592057053141) true).map Grid.toRows)
private def box27686_30_gram1195_right : Option (Grid 12) := box27686_30_gram1195_rightRows.map Grid.ofRows
private theorem box27686_30_gram1195_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1194_left 0 0 1 7 (-95592057053141) true = box27686_30_gram1195_right := by decide +kernel

private def box27686_30_gram1196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1195_left.bind (run row27686Orientation.signs 2 0xa4718471))).map Grid.toRows)
private def box27686_30_gram1196_run0 : Option (Grid 12) := box27686_30_gram1196_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1196_run0_eq : (box27686_30_gram1195_left.bind (run row27686Orientation.signs 2 0xa4718471)) = box27686_30_gram1196_run0 := by decide +kernel

private theorem box27686_30_gram1196_run : box27686_30_gram1195_left.bind (run row27686Orientation.signs 2 0xa4718471) = box27686_30_gram1196_run0 :=
  box27686_30_gram1196_run0_eq

private def box27686_30_gram1196_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1196_run0 0 0 3 7 (33540154705774) false).map Grid.toRows)
private def box27686_30_gram1196_left : Option (Grid 12) := box27686_30_gram1196_leftRows.map Grid.ofRows
private theorem box27686_30_gram1196_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1196_run0 0 0 3 7 (33540154705774) false = box27686_30_gram1196_left := by decide +kernel

private def box27686_30_gram1196_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1196_run0 0 0 3 7 (33540154705774) true).map Grid.toRows)
private def box27686_30_gram1196_right : Option (Grid 12) := box27686_30_gram1196_rightRows.map Grid.ofRows
private theorem box27686_30_gram1196_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1196_run0 0 0 3 7 (33540154705774) true = box27686_30_gram1196_right := by decide +kernel

private def box27686_30_gram1197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1196_left.bind (run row27686Orientation.signs 11 0x9074978340818490984084a7807387a187a3a3717031))).map Grid.toRows)
private def box27686_30_gram1197_run0 : Option (Grid 12) := box27686_30_gram1197_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1197_run0_eq : (box27686_30_gram1196_left.bind (run row27686Orientation.signs 11 0x9074978340818490984084a7807387a187a3a3717031)) = box27686_30_gram1197_run0 := by decide +kernel

private theorem box27686_30_gram1197_run : box27686_30_gram1196_left.bind (run row27686Orientation.signs 11 0x9074978340818490984084a7807387a187a3a3717031) = box27686_30_gram1197_run0 :=
  box27686_30_gram1197_run0_eq

def box27686_30_gram1197 : Tree 12 := .close 11 0x9074978340818490984084a7807387a187a3a3717031
private theorem box27686_30_gram1197_checked : box27686_30_gram1197.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1196_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1197_run (by decide +kernel)

private def box27686_30_gram1198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1196_right.bind (run row27686Orientation.signs 3 0x87a3a3717031))).map Grid.toRows)
private def box27686_30_gram1198_run0 : Option (Grid 12) := box27686_30_gram1198_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1198_run0_eq : (box27686_30_gram1196_right.bind (run row27686Orientation.signs 3 0x87a3a3717031)) = box27686_30_gram1198_run0 := by decide +kernel

private theorem box27686_30_gram1198_run : box27686_30_gram1196_right.bind (run row27686Orientation.signs 3 0x87a3a3717031) = box27686_30_gram1198_run0 :=
  box27686_30_gram1198_run0_eq

private def box27686_30_gram1198_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1198_run0 0 0 1 10 (41103732437500) false).map Grid.toRows)
private def box27686_30_gram1198_left : Option (Grid 12) := box27686_30_gram1198_leftRows.map Grid.ofRows
private theorem box27686_30_gram1198_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1198_run0 0 0 1 10 (41103732437500) false = box27686_30_gram1198_left := by decide +kernel

private def box27686_30_gram1198_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1198_run0 0 0 1 10 (41103732437500) true).map Grid.toRows)
private def box27686_30_gram1198_right : Option (Grid 12) := box27686_30_gram1198_rightRows.map Grid.ofRows
private theorem box27686_30_gram1198_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1198_run0 0 0 1 10 (41103732437500) true = box27686_30_gram1198_right := by decide +kernel

private def box27686_30_gram1199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1198_left.bind (run row27686Orientation.signs 6 0x87418490984084a7807387a1))).map Grid.toRows)
private def box27686_30_gram1199_run0 : Option (Grid 12) := box27686_30_gram1199_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1199_run0_eq : (box27686_30_gram1198_left.bind (run row27686Orientation.signs 6 0x87418490984084a7807387a1)) = box27686_30_gram1199_run0 := by decide +kernel

private theorem box27686_30_gram1199_run : box27686_30_gram1198_left.bind (run row27686Orientation.signs 6 0x87418490984084a7807387a1) = box27686_30_gram1199_run0 :=
  box27686_30_gram1199_run0_eq

def box27686_30_gram1199 : Tree 12 := .close 6 0x87418490984084a7807387a1
private theorem box27686_30_gram1199_checked : box27686_30_gram1199.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1198_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1199_run (by decide +kernel)

private def box27686_30_gram1200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1198_right.bind (run row27686Orientation.signs 6 0x87418490984084a7807387a1))).map Grid.toRows)
private def box27686_30_gram1200_run0 : Option (Grid 12) := box27686_30_gram1200_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1200_run0_eq : (box27686_30_gram1198_right.bind (run row27686Orientation.signs 6 0x87418490984084a7807387a1)) = box27686_30_gram1200_run0 := by decide +kernel

private theorem box27686_30_gram1200_run : box27686_30_gram1198_right.bind (run row27686Orientation.signs 6 0x87418490984084a7807387a1) = box27686_30_gram1200_run0 :=
  box27686_30_gram1200_run0_eq

def box27686_30_gram1200 : Tree 12 := .close 6 0x87418490984084a7807387a1
private theorem box27686_30_gram1200_checked : box27686_30_gram1200.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1198_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1200_run (by decide +kernel)

def box27686_30_gram1198 : Tree 12 := .split 3 0x87a3a3717031 1 10 (41103732437500) box27686_30_gram1199 box27686_30_gram1200
private theorem box27686_30_gram1198_checked : box27686_30_gram1198.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1196_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1198_run box27686_30_gram1198_left_eq box27686_30_gram1198_right_eq box27686_30_gram1199_checked box27686_30_gram1200_checked

def box27686_30_gram1196 : Tree 12 := .split 2 0xa4718471 3 7 (33540154705774) box27686_30_gram1197 box27686_30_gram1198
private theorem box27686_30_gram1196_checked : box27686_30_gram1196.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1195_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1196_run box27686_30_gram1196_left_eq box27686_30_gram1196_right_eq box27686_30_gram1197_checked box27686_30_gram1198_checked

private def box27686_30_gram1201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1195_right.bind (run row27686Orientation.signs 15 0x981091749783807387a1984084a78173807387a187a3a4718471a3717031))).map Grid.toRows)
private def box27686_30_gram1201_run0 : Option (Grid 12) := box27686_30_gram1201_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1201_run0_eq : (box27686_30_gram1195_right.bind (run row27686Orientation.signs 15 0x981091749783807387a1984084a78173807387a187a3a4718471a3717031)) = box27686_30_gram1201_run0 := by decide +kernel

private theorem box27686_30_gram1201_run : box27686_30_gram1195_right.bind (run row27686Orientation.signs 15 0x981091749783807387a1984084a78173807387a187a3a4718471a3717031) = box27686_30_gram1201_run0 :=
  box27686_30_gram1201_run0_eq

def box27686_30_gram1201 : Tree 12 := .close 15 0x981091749783807387a1984084a78173807387a187a3a4718471a3717031
private theorem box27686_30_gram1201_checked : box27686_30_gram1201.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1195_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1201_run (by decide +kernel)

def box27686_30_gram1195 : Tree 12 := .split 0 0x0 1 7 (-95592057053141) box27686_30_gram1196 box27686_30_gram1201
private theorem box27686_30_gram1195_checked : box27686_30_gram1195.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1194_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1195_run box27686_30_gram1195_left_eq box27686_30_gram1195_right_eq box27686_30_gram1196_checked box27686_30_gram1201_checked

private theorem box27686_30_gram1202_run : box27686_30_gram1194_right.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram1194_right :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram1194_right

private def box27686_30_gram1202_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1194_right 0 0 1 7 (-95592057053141) false).map Grid.toRows)
private def box27686_30_gram1202_left : Option (Grid 12) := box27686_30_gram1202_leftRows.map Grid.ofRows
private theorem box27686_30_gram1202_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1194_right 0 0 1 7 (-95592057053141) false = box27686_30_gram1202_left := by decide +kernel

private def box27686_30_gram1202_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1194_right 0 0 1 7 (-95592057053141) true).map Grid.toRows)
private def box27686_30_gram1202_right : Option (Grid 12) := box27686_30_gram1202_rightRows.map Grid.ofRows
private theorem box27686_30_gram1202_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1194_right 0 0 1 7 (-95592057053141) true = box27686_30_gram1202_right := by decide +kernel

private def box27686_30_gram1203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1202_left.bind (run row27686Orientation.signs 2 0xa4718471))).map Grid.toRows)
private def box27686_30_gram1203_run0 : Option (Grid 12) := box27686_30_gram1203_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1203_run0_eq : (box27686_30_gram1202_left.bind (run row27686Orientation.signs 2 0xa4718471)) = box27686_30_gram1203_run0 := by decide +kernel

private theorem box27686_30_gram1203_run : box27686_30_gram1202_left.bind (run row27686Orientation.signs 2 0xa4718471) = box27686_30_gram1203_run0 :=
  box27686_30_gram1203_run0_eq

private def box27686_30_gram1203_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1203_run0 0 0 3 7 (33540154705774) false).map Grid.toRows)
private def box27686_30_gram1203_left : Option (Grid 12) := box27686_30_gram1203_leftRows.map Grid.ofRows
private theorem box27686_30_gram1203_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1203_run0 0 0 3 7 (33540154705774) false = box27686_30_gram1203_left := by decide +kernel

private def box27686_30_gram1203_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1203_run0 0 0 3 7 (33540154705774) true).map Grid.toRows)
private def box27686_30_gram1203_right : Option (Grid 12) := box27686_30_gram1203_rightRows.map Grid.ofRows
private theorem box27686_30_gram1203_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1203_run0 0 0 3 7 (33540154705774) true = box27686_30_gram1203_right := by decide +kernel

private def box27686_30_gram1204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1203_left.bind (run row27686Orientation.signs 10 0x91749783917397809830807387a187a3a3717031))).map Grid.toRows)
private def box27686_30_gram1204_run0 : Option (Grid 12) := box27686_30_gram1204_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1204_run0_eq : (box27686_30_gram1203_left.bind (run row27686Orientation.signs 10 0x91749783917397809830807387a187a3a3717031)) = box27686_30_gram1204_run0 := by decide +kernel

private theorem box27686_30_gram1204_run : box27686_30_gram1203_left.bind (run row27686Orientation.signs 10 0x91749783917397809830807387a187a3a3717031) = box27686_30_gram1204_run0 :=
  box27686_30_gram1204_run0_eq

def box27686_30_gram1204 : Tree 12 := .close 10 0x91749783917397809830807387a187a3a3717031
private theorem box27686_30_gram1204_checked : box27686_30_gram1204.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1203_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1204_run (by decide +kernel)

private def box27686_30_gram1205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1203_right.bind (run row27686Orientation.signs 11 0x9074978340818490983084a7807387a187a3a3717031))).map Grid.toRows)
private def box27686_30_gram1205_run0 : Option (Grid 12) := box27686_30_gram1205_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1205_run0_eq : (box27686_30_gram1203_right.bind (run row27686Orientation.signs 11 0x9074978340818490983084a7807387a187a3a3717031)) = box27686_30_gram1205_run0 := by decide +kernel

private theorem box27686_30_gram1205_run : box27686_30_gram1203_right.bind (run row27686Orientation.signs 11 0x9074978340818490983084a7807387a187a3a3717031) = box27686_30_gram1205_run0 :=
  box27686_30_gram1205_run0_eq

def box27686_30_gram1205 : Tree 12 := .close 11 0x9074978340818490983084a7807387a187a3a3717031
private theorem box27686_30_gram1205_checked : box27686_30_gram1205.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1203_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1205_run (by decide +kernel)

def box27686_30_gram1203 : Tree 12 := .split 2 0xa4718471 3 7 (33540154705774) box27686_30_gram1204 box27686_30_gram1205
private theorem box27686_30_gram1203_checked : box27686_30_gram1203.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1202_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1203_run box27686_30_gram1203_left_eq box27686_30_gram1203_right_eq box27686_30_gram1204_checked box27686_30_gram1205_checked

private def box27686_30_gram1206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1202_right.bind (run row27686Orientation.signs 20 0x8197917471939783917387a197318190981091749783984084a7807387a187a3a4718471a3717031))).map Grid.toRows)
private def box27686_30_gram1206_run0 : Option (Grid 12) := box27686_30_gram1206_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1206_run0_eq : (box27686_30_gram1202_right.bind (run row27686Orientation.signs 20 0x8197917471939783917387a197318190981091749783984084a7807387a187a3a4718471a3717031)) = box27686_30_gram1206_run0 := by decide +kernel

private theorem box27686_30_gram1206_run : box27686_30_gram1202_right.bind (run row27686Orientation.signs 20 0x8197917471939783917387a197318190981091749783984084a7807387a187a3a4718471a3717031) = box27686_30_gram1206_run0 :=
  box27686_30_gram1206_run0_eq

def box27686_30_gram1206 : Tree 12 := .close 20 0x8197917471939783917387a197318190981091749783984084a7807387a187a3a4718471a3717031
private theorem box27686_30_gram1206_checked : box27686_30_gram1206.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1202_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1206_run (by decide +kernel)

def box27686_30_gram1202 : Tree 12 := .split 0 0x0 1 7 (-95592057053141) box27686_30_gram1203 box27686_30_gram1206
private theorem box27686_30_gram1202_checked : box27686_30_gram1202.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1194_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1202_run box27686_30_gram1202_left_eq box27686_30_gram1202_right_eq box27686_30_gram1203_checked box27686_30_gram1206_checked

def box27686_30_gram1194 : Tree 12 := .split 0 0x0 1 10 (52331092921398) box27686_30_gram1195 box27686_30_gram1202
private theorem box27686_30_gram1194_checked : box27686_30_gram1194.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1193_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1194_run box27686_30_gram1194_left_eq box27686_30_gram1194_right_eq box27686_30_gram1195_checked box27686_30_gram1202_checked

private theorem box27686_30_gram1207_run : box27686_30_gram1193_right.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram1193_right :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram1193_right

private def box27686_30_gram1207_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1193_right 0 0 1 10 (52331092921398) false).map Grid.toRows)
private def box27686_30_gram1207_left : Option (Grid 12) := box27686_30_gram1207_leftRows.map Grid.ofRows
private theorem box27686_30_gram1207_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1193_right 0 0 1 10 (52331092921398) false = box27686_30_gram1207_left := by decide +kernel

private def box27686_30_gram1207_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1193_right 0 0 1 10 (52331092921398) true).map Grid.toRows)
private def box27686_30_gram1207_right : Option (Grid 12) := box27686_30_gram1207_rightRows.map Grid.ofRows
private theorem box27686_30_gram1207_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1193_right 0 0 1 10 (52331092921398) true = box27686_30_gram1207_right := by decide +kernel

private def box27686_30_gram1208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1207_left.bind (run row27686Orientation.signs 1 0x54a1))).map Grid.toRows)
private def box27686_30_gram1208_run0 : Option (Grid 12) := box27686_30_gram1208_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1208_run0_eq : (box27686_30_gram1207_left.bind (run row27686Orientation.signs 1 0x54a1)) = box27686_30_gram1208_run0 := by decide +kernel

private theorem box27686_30_gram1208_run : box27686_30_gram1207_left.bind (run row27686Orientation.signs 1 0x54a1) = box27686_30_gram1208_run0 :=
  box27686_30_gram1208_run0_eq

private def box27686_30_gram1208_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1208_run0 0 0 1 7 (-95592057053141) false).map Grid.toRows)
private def box27686_30_gram1208_left : Option (Grid 12) := box27686_30_gram1208_leftRows.map Grid.ofRows
private theorem box27686_30_gram1208_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1208_run0 0 0 1 7 (-95592057053141) false = box27686_30_gram1208_left := by decide +kernel

private def box27686_30_gram1208_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1208_run0 0 0 1 7 (-95592057053141) true).map Grid.toRows)
private def box27686_30_gram1208_right : Option (Grid 12) := box27686_30_gram1208_rightRows.map Grid.ofRows
private theorem box27686_30_gram1208_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1208_run0 0 0 1 7 (-95592057053141) true = box27686_30_gram1208_right := by decide +kernel

private def box27686_30_gram1209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1208_left.bind (run row27686Orientation.signs 10 0x92306320321060722130765375a1847132717031))).map Grid.toRows)
private def box27686_30_gram1209_run0 : Option (Grid 12) := box27686_30_gram1209_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1209_run0_eq : (box27686_30_gram1208_left.bind (run row27686Orientation.signs 10 0x92306320321060722130765375a1847132717031)) = box27686_30_gram1209_run0 := by decide +kernel

private theorem box27686_30_gram1209_run : box27686_30_gram1208_left.bind (run row27686Orientation.signs 10 0x92306320321060722130765375a1847132717031) = box27686_30_gram1209_run0 :=
  box27686_30_gram1209_run0_eq

private def box27686_30_gram1209_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1209_run0 0 0 3 7 (57003352704467) false).map Grid.toRows)
private def box27686_30_gram1209_left : Option (Grid 12) := box27686_30_gram1209_leftRows.map Grid.ofRows
private theorem box27686_30_gram1209_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1209_run0 0 0 3 7 (57003352704467) false = box27686_30_gram1209_left := by decide +kernel

private def box27686_30_gram1209_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1209_run0 0 0 3 7 (57003352704467) true).map Grid.toRows)
private def box27686_30_gram1209_right : Option (Grid 12) := box27686_30_gram1209_rightRows.map Grid.ofRows
private theorem box27686_30_gram1209_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1209_run0 0 0 3 7 (57003352704467) true = box27686_30_gram1209_right := by decide +kernel

private def box27686_30_gram1210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1209_left.bind (run row27686Orientation.signs 16 0x7563765363756073756363706375756376536375756363706073765363757031))).map Grid.toRows)
private def box27686_30_gram1210_run0 : Option (Grid 12) := box27686_30_gram1210_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1210_run0_eq : (box27686_30_gram1209_left.bind (run row27686Orientation.signs 16 0x7563765363756073756363706375756376536375756363706073765363757031)) = box27686_30_gram1210_run0 := by decide +kernel

private theorem box27686_30_gram1210_run : box27686_30_gram1209_left.bind (run row27686Orientation.signs 16 0x7563765363756073756363706375756376536375756363706073765363757031) = box27686_30_gram1210_run0 :=
  box27686_30_gram1210_run0_eq

private def box27686_30_gram1210_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1210_run0 0 0 1 10 (41103732437500) false).map Grid.toRows)
private def box27686_30_gram1210_left : Option (Grid 12) := box27686_30_gram1210_leftRows.map Grid.ofRows
private theorem box27686_30_gram1210_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1210_run0 0 0 1 10 (41103732437500) false = box27686_30_gram1210_left := by decide +kernel

private def box27686_30_gram1210_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1210_run0 0 0 1 10 (41103732437500) true).map Grid.toRows)
private def box27686_30_gram1210_right : Option (Grid 12) := box27686_30_gram1210_rightRows.map Grid.ofRows
private theorem box27686_30_gram1210_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1210_run0 0 0 1 10 (41103732437500) true = box27686_30_gram1210_right := by decide +kernel

private def box27686_30_gram1211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1210_left.bind (run row27686Orientation.signs 26 0x817484938173986387a186a184a14371a6516370437687a584a564a561a5a675647563756173765385a175a154a1a47154716370))).map Grid.toRows)
private def box27686_30_gram1211_run0 : Option (Grid 12) := box27686_30_gram1211_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1211_run0_eq : (box27686_30_gram1210_left.bind (run row27686Orientation.signs 26 0x817484938173986387a186a184a14371a6516370437687a584a564a561a5a675647563756173765385a175a154a1a47154716370)) = box27686_30_gram1211_run0 := by decide +kernel

private theorem box27686_30_gram1211_run : box27686_30_gram1210_left.bind (run row27686Orientation.signs 26 0x817484938173986387a186a184a14371a6516370437687a584a564a561a5a675647563756173765385a175a154a1a47154716370) = box27686_30_gram1211_run0 :=
  box27686_30_gram1211_run0_eq

def box27686_30_gram1211 : Tree 12 := .close 26 0x817484938173986387a186a184a14371a6516370437687a584a564a561a5a675647563756173765385a175a154a1a47154716370
private theorem box27686_30_gram1211_checked : box27686_30_gram1211.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1210_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1211_run (by decide +kernel)

private def box27686_30_gram1212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1210_right.bind (run row27686Orientation.signs 9 0x87418490984084a7807387a187a3a471a371))).map Grid.toRows)
private def box27686_30_gram1212_run0 : Option (Grid 12) := box27686_30_gram1212_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1212_run0_eq : (box27686_30_gram1210_right.bind (run row27686Orientation.signs 9 0x87418490984084a7807387a187a3a471a371)) = box27686_30_gram1212_run0 := by decide +kernel

private theorem box27686_30_gram1212_run : box27686_30_gram1210_right.bind (run row27686Orientation.signs 9 0x87418490984084a7807387a187a3a471a371) = box27686_30_gram1212_run0 :=
  box27686_30_gram1212_run0_eq

def box27686_30_gram1212 : Tree 12 := .close 9 0x87418490984084a7807387a187a3a471a371
private theorem box27686_30_gram1212_checked : box27686_30_gram1212.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1210_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1212_run (by decide +kernel)

def box27686_30_gram1210 : Tree 12 := .split 16 0x7563765363756073756363706375756376536375756363706073765363757031 1 10 (41103732437500) box27686_30_gram1211 box27686_30_gram1212
private theorem box27686_30_gram1210_checked : box27686_30_gram1210.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1209_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1210_run box27686_30_gram1210_left_eq box27686_30_gram1210_right_eq box27686_30_gram1211_checked box27686_30_gram1212_checked

private def box27686_30_gram1213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1209_right.bind (run row27686Orientation.signs 32 0x9541a36582735471a651a251923121306320321061a5617360737563a27121306320a6756375607375637653632032106375607375637653213063203210637560737563765382302130632063759573917360737653637132717031))).map Grid.toRows)
private def box27686_30_gram1213_run0 : Option (Grid 12) := box27686_30_gram1213_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1213_run0_eq : (box27686_30_gram1209_right.bind (run row27686Orientation.signs 32 0x9541a36582735471a651a251923121306320321061a5617360737563a27121306320a6756375607375637653632032106375607375637653213063203210637560737563765382302130632063759573917360737653637132717031)) = box27686_30_gram1213_run0 := by decide +kernel

private def box27686_30_gram1213_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1213_run0.bind (run row27686Orientation.signs 14 0x9541a36582735471a651a251923121306320321061a5617360737563))).map Grid.toRows)
private def box27686_30_gram1213_run32 : Option (Grid 12) := box27686_30_gram1213_run32Rows.map Grid.ofRows
private theorem box27686_30_gram1213_run32_eq : (box27686_30_gram1213_run0.bind (run row27686Orientation.signs 14 0x9541a36582735471a651a251923121306320321061a5617360737563)) = box27686_30_gram1213_run32 := by decide +kernel

private theorem box27686_30_gram1213_run : box27686_30_gram1209_right.bind (run row27686Orientation.signs 46 0x9541a36582735471a651a251923121306320321061a5617360737563a27121306320a6756375607375637653632032106375607375637653213063203210637560737563765382302130632063759573917360737653637132717031) = box27686_30_gram1213_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x9541a36582735471a651a251923121306320321061a5617360737563a27121306320a6756375607375637653632032106375607375637653213063203210637560737563765382302130632063759573917360737653637132717031 box27686_30_gram1213_run0_eq (box27686_30_gram1213_run32_eq)

private def box27686_30_gram1213_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1213_run32 0 0 1 10 (41103732437500) false).map Grid.toRows)
private def box27686_30_gram1213_left : Option (Grid 12) := box27686_30_gram1213_leftRows.map Grid.ofRows
private theorem box27686_30_gram1213_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1213_run32 0 0 1 10 (41103732437500) false = box27686_30_gram1213_left := by decide +kernel

private def box27686_30_gram1213_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1213_run32 0 0 1 10 (41103732437500) true).map Grid.toRows)
private def box27686_30_gram1213_right : Option (Grid 12) := box27686_30_gram1213_rightRows.map Grid.ofRows
private theorem box27686_30_gram1213_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1213_run32 0 0 1 10 (41103732437500) true = box27686_30_gram1213_right := by decide +kernel

private def box27686_30_gram1214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1213_left.bind (run row27686Orientation.signs 15 0x21a5a1949174a983978387a2985285a182a152a1a471a371a271a251a321))).map Grid.toRows)
private def box27686_30_gram1214_run0 : Option (Grid 12) := box27686_30_gram1214_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1214_run0_eq : (box27686_30_gram1213_left.bind (run row27686Orientation.signs 15 0x21a5a1949174a983978387a2985285a182a152a1a471a371a271a251a321)) = box27686_30_gram1214_run0 := by decide +kernel

private theorem box27686_30_gram1214_run : box27686_30_gram1213_left.bind (run row27686Orientation.signs 15 0x21a5a1949174a983978387a2985285a182a152a1a471a371a271a251a321) = box27686_30_gram1214_run0 :=
  box27686_30_gram1214_run0_eq

def box27686_30_gram1214 : Tree 12 := .close 15 0x21a5a1949174a983978387a2985285a182a152a1a471a371a271a251a321
private theorem box27686_30_gram1214_checked : box27686_30_gram1214.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1213_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1214_run (by decide +kernel)

private def box27686_30_gram1215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1213_right.bind (run row27686Orientation.signs 8 0x9174978387a198308073873282a1a251))).map Grid.toRows)
private def box27686_30_gram1215_run0 : Option (Grid 12) := box27686_30_gram1215_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1215_run0_eq : (box27686_30_gram1213_right.bind (run row27686Orientation.signs 8 0x9174978387a198308073873282a1a251)) = box27686_30_gram1215_run0 := by decide +kernel

private theorem box27686_30_gram1215_run : box27686_30_gram1213_right.bind (run row27686Orientation.signs 8 0x9174978387a198308073873282a1a251) = box27686_30_gram1215_run0 :=
  box27686_30_gram1215_run0_eq

def box27686_30_gram1215 : Tree 12 := .close 8 0x9174978387a198308073873282a1a251
private theorem box27686_30_gram1215_checked : box27686_30_gram1215.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1213_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1215_run (by decide +kernel)

def box27686_30_gram1213 : Tree 12 := .split 46 0x9541a36582735471a651a251923121306320321061a5617360737563a27121306320a6756375607375637653632032106375607375637653213063203210637560737563765382302130632063759573917360737653637132717031 1 10 (41103732437500) box27686_30_gram1214 box27686_30_gram1215
private theorem box27686_30_gram1213_checked : box27686_30_gram1213.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1209_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1213_run box27686_30_gram1213_left_eq box27686_30_gram1213_right_eq box27686_30_gram1214_checked box27686_30_gram1215_checked

def box27686_30_gram1209 : Tree 12 := .split 10 0x92306320321060722130765375a1847132717031 3 7 (57003352704467) box27686_30_gram1210 box27686_30_gram1213
private theorem box27686_30_gram1209_checked : box27686_30_gram1209.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1208_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1209_run box27686_30_gram1209_left_eq box27686_30_gram1209_right_eq box27686_30_gram1210_checked box27686_30_gram1213_checked

private def box27686_30_gram1216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1208_right.bind (run row27686Orientation.signs 2 0xa4718471))).map Grid.toRows)
private def box27686_30_gram1216_run0 : Option (Grid 12) := box27686_30_gram1216_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1216_run0_eq : (box27686_30_gram1208_right.bind (run row27686Orientation.signs 2 0xa4718471)) = box27686_30_gram1216_run0 := by decide +kernel

private theorem box27686_30_gram1216_run : box27686_30_gram1208_right.bind (run row27686Orientation.signs 2 0xa4718471) = box27686_30_gram1216_run0 :=
  box27686_30_gram1216_run0_eq

private def box27686_30_gram1216_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1216_run0 0 0 3 7 (57003352704467) false).map Grid.toRows)
private def box27686_30_gram1216_left : Option (Grid 12) := box27686_30_gram1216_leftRows.map Grid.ofRows
private theorem box27686_30_gram1216_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1216_run0 0 0 3 7 (57003352704467) false = box27686_30_gram1216_left := by decide +kernel

private def box27686_30_gram1216_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1216_run0 0 0 3 7 (57003352704467) true).map Grid.toRows)
private def box27686_30_gram1216_right : Option (Grid 12) := box27686_30_gram1216_rightRows.map Grid.ofRows
private theorem box27686_30_gram1216_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1216_run0 0 0 3 7 (57003352704467) true = box27686_30_gram1216_right := by decide +kernel

private def box27686_30_gram1217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1216_left.bind (run row27686Orientation.signs 9 0x81748490984084a7807387a187a3a3717031))).map Grid.toRows)
private def box27686_30_gram1217_run0 : Option (Grid 12) := box27686_30_gram1217_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1217_run0_eq : (box27686_30_gram1216_left.bind (run row27686Orientation.signs 9 0x81748490984084a7807387a187a3a3717031)) = box27686_30_gram1217_run0 := by decide +kernel

private theorem box27686_30_gram1217_run : box27686_30_gram1216_left.bind (run row27686Orientation.signs 9 0x81748490984084a7807387a187a3a3717031) = box27686_30_gram1217_run0 :=
  box27686_30_gram1217_run0_eq

def box27686_30_gram1217 : Tree 12 := .close 9 0x81748490984084a7807387a187a3a3717031
private theorem box27686_30_gram1217_checked : box27686_30_gram1217.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1216_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1217_run (by decide +kernel)

private def box27686_30_gram1218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1216_right.bind (run row27686Orientation.signs 11 0x87a187418490983084a78173807387a187a3a3717031))).map Grid.toRows)
private def box27686_30_gram1218_run0 : Option (Grid 12) := box27686_30_gram1218_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1218_run0_eq : (box27686_30_gram1216_right.bind (run row27686Orientation.signs 11 0x87a187418490983084a78173807387a187a3a3717031)) = box27686_30_gram1218_run0 := by decide +kernel

private theorem box27686_30_gram1218_run : box27686_30_gram1216_right.bind (run row27686Orientation.signs 11 0x87a187418490983084a78173807387a187a3a3717031) = box27686_30_gram1218_run0 :=
  box27686_30_gram1218_run0_eq

def box27686_30_gram1218 : Tree 12 := .close 11 0x87a187418490983084a78173807387a187a3a3717031
private theorem box27686_30_gram1218_checked : box27686_30_gram1218.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1216_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1218_run (by decide +kernel)

def box27686_30_gram1216 : Tree 12 := .split 2 0xa4718471 3 7 (57003352704467) box27686_30_gram1217 box27686_30_gram1218
private theorem box27686_30_gram1216_checked : box27686_30_gram1216.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1208_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1216_run box27686_30_gram1216_left_eq box27686_30_gram1216_right_eq box27686_30_gram1217_checked box27686_30_gram1218_checked

def box27686_30_gram1208 : Tree 12 := .split 1 0x54a1 1 7 (-95592057053141) box27686_30_gram1209 box27686_30_gram1216
private theorem box27686_30_gram1208_checked : box27686_30_gram1208.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1207_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1208_run box27686_30_gram1208_left_eq box27686_30_gram1208_right_eq box27686_30_gram1209_checked box27686_30_gram1216_checked

private theorem box27686_30_gram1219_run : box27686_30_gram1207_right.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram1207_right :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram1207_right

private def box27686_30_gram1219_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1207_right 0 0 1 7 (-95592057053141) false).map Grid.toRows)
private def box27686_30_gram1219_left : Option (Grid 12) := box27686_30_gram1219_leftRows.map Grid.ofRows
private theorem box27686_30_gram1219_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1207_right 0 0 1 7 (-95592057053141) false = box27686_30_gram1219_left := by decide +kernel

private def box27686_30_gram1219_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1207_right 0 0 1 7 (-95592057053141) true).map Grid.toRows)
private def box27686_30_gram1219_right : Option (Grid 12) := box27686_30_gram1219_rightRows.map Grid.ofRows
private theorem box27686_30_gram1219_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1207_right 0 0 1 7 (-95592057053141) true = box27686_30_gram1219_right := by decide +kernel

private def box27686_30_gram1220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1219_left.bind (run row27686Orientation.signs 2 0x32102130))).map Grid.toRows)
private def box27686_30_gram1220_run0 : Option (Grid 12) := box27686_30_gram1220_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1220_run0_eq : (box27686_30_gram1219_left.bind (run row27686Orientation.signs 2 0x32102130)) = box27686_30_gram1220_run0 := by decide +kernel

private theorem box27686_30_gram1220_run : box27686_30_gram1219_left.bind (run row27686Orientation.signs 2 0x32102130) = box27686_30_gram1220_run0 :=
  box27686_30_gram1220_run0_eq

private def box27686_30_gram1220_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1220_run0 0 0 3 7 (57003352704467) false).map Grid.toRows)
private def box27686_30_gram1220_left : Option (Grid 12) := box27686_30_gram1220_leftRows.map Grid.ofRows
private theorem box27686_30_gram1220_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1220_run0 0 0 3 7 (57003352704467) false = box27686_30_gram1220_left := by decide +kernel

private def box27686_30_gram1220_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1220_run0 0 0 3 7 (57003352704467) true).map Grid.toRows)
private def box27686_30_gram1220_right : Option (Grid 12) := box27686_30_gram1220_rightRows.map Grid.ofRows
private theorem box27686_30_gram1220_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1220_run0 0 0 3 7 (57003352704467) true = box27686_30_gram1220_right := by decide +kernel

private def box27686_30_gram1221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1220_left.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_30_gram1221_run0 : Option (Grid 12) := box27686_30_gram1221_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1221_run0_eq : (box27686_30_gram1220_left.bind (run row27686Orientation.signs 1 0x7031)) = box27686_30_gram1221_run0 := by decide +kernel

private theorem box27686_30_gram1221_run : box27686_30_gram1220_left.bind (run row27686Orientation.signs 1 0x7031) = box27686_30_gram1221_run0 :=
  box27686_30_gram1221_run0_eq

private def box27686_30_gram1221_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1221_run0 0 0 1 10 (63558453405296) false).map Grid.toRows)
private def box27686_30_gram1221_left : Option (Grid 12) := box27686_30_gram1221_leftRows.map Grid.ofRows
private theorem box27686_30_gram1221_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1221_run0 0 0 1 10 (63558453405296) false = box27686_30_gram1221_left := by decide +kernel

private def box27686_30_gram1221_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1221_run0 0 0 1 10 (63558453405296) true).map Grid.toRows)
private def box27686_30_gram1221_right : Option (Grid 12) := box27686_30_gram1221_rightRows.map Grid.ofRows
private theorem box27686_30_gram1221_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1221_run0 0 0 1 10 (63558453405296) true = box27686_30_gram1221_right := by decide +kernel

private def box27686_30_gram1222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1221_left.bind (run row27686Orientation.signs 11 0x87418490984084a78493807387a1437187a3a471a371))).map Grid.toRows)
private def box27686_30_gram1222_run0 : Option (Grid 12) := box27686_30_gram1222_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1222_run0_eq : (box27686_30_gram1221_left.bind (run row27686Orientation.signs 11 0x87418490984084a78493807387a1437187a3a471a371)) = box27686_30_gram1222_run0 := by decide +kernel

private theorem box27686_30_gram1222_run : box27686_30_gram1221_left.bind (run row27686Orientation.signs 11 0x87418490984084a78493807387a1437187a3a471a371) = box27686_30_gram1222_run0 :=
  box27686_30_gram1222_run0_eq

def box27686_30_gram1222 : Tree 12 := .close 11 0x87418490984084a78493807387a1437187a3a471a371
private theorem box27686_30_gram1222_checked : box27686_30_gram1222.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1221_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1222_run (by decide +kernel)

private def box27686_30_gram1223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1221_right.bind (run row27686Orientation.signs 11 0x87418490983084a78493807387a1437187a3a471a371))).map Grid.toRows)
private def box27686_30_gram1223_run0 : Option (Grid 12) := box27686_30_gram1223_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1223_run0_eq : (box27686_30_gram1221_right.bind (run row27686Orientation.signs 11 0x87418490983084a78493807387a1437187a3a471a371)) = box27686_30_gram1223_run0 := by decide +kernel

private theorem box27686_30_gram1223_run : box27686_30_gram1221_right.bind (run row27686Orientation.signs 11 0x87418490983084a78493807387a1437187a3a471a371) = box27686_30_gram1223_run0 :=
  box27686_30_gram1223_run0_eq

def box27686_30_gram1223 : Tree 12 := .close 11 0x87418490983084a78493807387a1437187a3a471a371
private theorem box27686_30_gram1223_checked : box27686_30_gram1223.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1221_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1223_run (by decide +kernel)

def box27686_30_gram1221 : Tree 12 := .split 1 0x7031 1 10 (63558453405296) box27686_30_gram1222 box27686_30_gram1223
private theorem box27686_30_gram1221_checked : box27686_30_gram1221.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1220_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1221_run box27686_30_gram1221_left_eq box27686_30_gram1221_right_eq box27686_30_gram1222_checked box27686_30_gram1223_checked

private def box27686_30_gram1224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1220_right.bind (run row27686Orientation.signs 13 0x2130321021303210974121303210a27391732173a37132717031))).map Grid.toRows)
private def box27686_30_gram1224_run0 : Option (Grid 12) := box27686_30_gram1224_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1224_run0_eq : (box27686_30_gram1220_right.bind (run row27686Orientation.signs 13 0x2130321021303210974121303210a27391732173a37132717031)) = box27686_30_gram1224_run0 := by decide +kernel

private theorem box27686_30_gram1224_run : box27686_30_gram1220_right.bind (run row27686Orientation.signs 13 0x2130321021303210974121303210a27391732173a37132717031) = box27686_30_gram1224_run0 :=
  box27686_30_gram1224_run0_eq

private def box27686_30_gram1224_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1224_run0 0 0 1 10 (63558453405296) false).map Grid.toRows)
private def box27686_30_gram1224_left : Option (Grid 12) := box27686_30_gram1224_leftRows.map Grid.ofRows
private theorem box27686_30_gram1224_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1224_run0 0 0 1 10 (63558453405296) false = box27686_30_gram1224_left := by decide +kernel

private def box27686_30_gram1224_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1224_run0 0 0 1 10 (63558453405296) true).map Grid.toRows)
private def box27686_30_gram1224_right : Option (Grid 12) := box27686_30_gram1224_rightRows.map Grid.ofRows
private theorem box27686_30_gram1224_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1224_run0 0 0 1 10 (63558453405296) true = box27686_30_gram1224_right := by decide +kernel

private def box27686_30_gram1225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1224_left.bind (run row27686Orientation.signs 21 0x981090a89174a98397838173807387a198308073873282a18273a94187a3a083a073a471a371a271a321))).map Grid.toRows)
private def box27686_30_gram1225_run0 : Option (Grid 12) := box27686_30_gram1225_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1225_run0_eq : (box27686_30_gram1224_left.bind (run row27686Orientation.signs 21 0x981090a89174a98397838173807387a198308073873282a18273a94187a3a083a073a471a371a271a321)) = box27686_30_gram1225_run0 := by decide +kernel

private theorem box27686_30_gram1225_run : box27686_30_gram1224_left.bind (run row27686Orientation.signs 21 0x981090a89174a98397838173807387a198308073873282a18273a94187a3a083a073a471a371a271a321) = box27686_30_gram1225_run0 :=
  box27686_30_gram1225_run0_eq

def box27686_30_gram1225 : Tree 12 := .close 21 0x981090a89174a98397838173807387a198308073873282a18273a94187a3a083a073a471a371a271a321
private theorem box27686_30_gram1225_checked : box27686_30_gram1225.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1224_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1225_run (by decide +kernel)

private def box27686_30_gram1226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1224_right.bind (run row27686Orientation.signs 22 0x931090a89174a9839783807387a19871a940974087a3a073a341403143714351a051507375a154a1a471a941))).map Grid.toRows)
private def box27686_30_gram1226_run0 : Option (Grid 12) := box27686_30_gram1226_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1226_run0_eq : (box27686_30_gram1224_right.bind (run row27686Orientation.signs 22 0x931090a89174a9839783807387a19871a940974087a3a073a341403143714351a051507375a154a1a471a941)) = box27686_30_gram1226_run0 := by decide +kernel

private theorem box27686_30_gram1226_run : box27686_30_gram1224_right.bind (run row27686Orientation.signs 22 0x931090a89174a9839783807387a19871a940974087a3a073a341403143714351a051507375a154a1a471a941) = box27686_30_gram1226_run0 :=
  box27686_30_gram1226_run0_eq

def box27686_30_gram1226 : Tree 12 := .close 22 0x931090a89174a9839783807387a19871a940974087a3a073a341403143714351a051507375a154a1a471a941
private theorem box27686_30_gram1226_checked : box27686_30_gram1226.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1224_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1226_run (by decide +kernel)

def box27686_30_gram1224 : Tree 12 := .split 13 0x2130321021303210974121303210a27391732173a37132717031 1 10 (63558453405296) box27686_30_gram1225 box27686_30_gram1226
private theorem box27686_30_gram1224_checked : box27686_30_gram1224.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1220_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1224_run box27686_30_gram1224_left_eq box27686_30_gram1224_right_eq box27686_30_gram1225_checked box27686_30_gram1226_checked

def box27686_30_gram1220 : Tree 12 := .split 2 0x32102130 3 7 (57003352704467) box27686_30_gram1221 box27686_30_gram1224
private theorem box27686_30_gram1220_checked : box27686_30_gram1220.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1219_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1220_run box27686_30_gram1220_left_eq box27686_30_gram1220_right_eq box27686_30_gram1221_checked box27686_30_gram1224_checked

private theorem box27686_30_gram1227_run : box27686_30_gram1219_right.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram1219_right :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram1219_right

private def box27686_30_gram1227_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1219_right 0 0 3 7 (57003352704467) false).map Grid.toRows)
private def box27686_30_gram1227_left : Option (Grid 12) := box27686_30_gram1227_leftRows.map Grid.ofRows
private theorem box27686_30_gram1227_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1219_right 0 0 3 7 (57003352704467) false = box27686_30_gram1227_left := by decide +kernel

private def box27686_30_gram1227_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1219_right 0 0 3 7 (57003352704467) true).map Grid.toRows)
private def box27686_30_gram1227_right : Option (Grid 12) := box27686_30_gram1227_rightRows.map Grid.ofRows
private theorem box27686_30_gram1227_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1219_right 0 0 3 7 (57003352704467) true = box27686_30_gram1227_right := by decide +kernel

private def box27686_30_gram1228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1227_left.bind (run row27686Orientation.signs 9 0x9810917497839830807387a187a3a3717031))).map Grid.toRows)
private def box27686_30_gram1228_run0 : Option (Grid 12) := box27686_30_gram1228_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1228_run0_eq : (box27686_30_gram1227_left.bind (run row27686Orientation.signs 9 0x9810917497839830807387a187a3a3717031)) = box27686_30_gram1228_run0 := by decide +kernel

private theorem box27686_30_gram1228_run : box27686_30_gram1227_left.bind (run row27686Orientation.signs 9 0x9810917497839830807387a187a3a3717031) = box27686_30_gram1228_run0 :=
  box27686_30_gram1228_run0_eq

def box27686_30_gram1228 : Tree 12 := .close 9 0x9810917497839830807387a187a3a3717031
private theorem box27686_30_gram1228_checked : box27686_30_gram1228.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1227_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1228_run (by decide +kernel)

private def box27686_30_gram1229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1227_right.bind (run row27686Orientation.signs 9 0x9174978391809830807387a187a3a3717031))).map Grid.toRows)
private def box27686_30_gram1229_run0 : Option (Grid 12) := box27686_30_gram1229_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1229_run0_eq : (box27686_30_gram1227_right.bind (run row27686Orientation.signs 9 0x9174978391809830807387a187a3a3717031)) = box27686_30_gram1229_run0 := by decide +kernel

private theorem box27686_30_gram1229_run : box27686_30_gram1227_right.bind (run row27686Orientation.signs 9 0x9174978391809830807387a187a3a3717031) = box27686_30_gram1229_run0 :=
  box27686_30_gram1229_run0_eq

def box27686_30_gram1229 : Tree 12 := .close 9 0x9174978391809830807387a187a3a3717031
private theorem box27686_30_gram1229_checked : box27686_30_gram1229.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1227_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1229_run (by decide +kernel)

def box27686_30_gram1227 : Tree 12 := .split 0 0x0 3 7 (57003352704467) box27686_30_gram1228 box27686_30_gram1229
private theorem box27686_30_gram1227_checked : box27686_30_gram1227.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1219_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1227_run box27686_30_gram1227_left_eq box27686_30_gram1227_right_eq box27686_30_gram1228_checked box27686_30_gram1229_checked

def box27686_30_gram1219 : Tree 12 := .split 0 0x0 1 7 (-95592057053141) box27686_30_gram1220 box27686_30_gram1227
private theorem box27686_30_gram1219_checked : box27686_30_gram1219.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1207_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1219_run box27686_30_gram1219_left_eq box27686_30_gram1219_right_eq box27686_30_gram1220_checked box27686_30_gram1227_checked

def box27686_30_gram1207 : Tree 12 := .split 0 0x0 1 10 (52331092921398) box27686_30_gram1208 box27686_30_gram1219
private theorem box27686_30_gram1207_checked : box27686_30_gram1207.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1193_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1207_run box27686_30_gram1207_left_eq box27686_30_gram1207_right_eq box27686_30_gram1208_checked box27686_30_gram1219_checked

def box27686_30_gram1193 : Tree 12 := .split 0 0x0 3 7 (45271753705121) box27686_30_gram1194 box27686_30_gram1207
theorem box27686_30_gram1193_checked : box27686_30_gram1193.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1192_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1193_run box27686_30_gram1193_left_eq box27686_30_gram1193_right_eq box27686_30_gram1194_checked box27686_30_gram1207_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
