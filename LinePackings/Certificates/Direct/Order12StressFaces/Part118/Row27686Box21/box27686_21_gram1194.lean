module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box21.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box21.Bounds

/-! # Gram checks for row 27686 on coherence interval 21

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_21_gram1194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1193_left.bind (run row27686Orientation.signs 6 0x43714351a941a47154717031))).map Grid.toRows)
private def box27686_21_gram1194_run0 : Option (Grid 12) := box27686_21_gram1194_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1194_run0_eq : (box27686_21_gram1193_left.bind (run row27686Orientation.signs 6 0x43714351a941a47154717031)) = box27686_21_gram1194_run0 := by decide +kernel

private theorem box27686_21_gram1194_run : box27686_21_gram1193_left.bind (run row27686Orientation.signs 6 0x43714351a941a47154717031) = box27686_21_gram1194_run0 :=
  box27686_21_gram1194_run0_eq

private def box27686_21_gram1194_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1194_run0 0 0 1 10 (139263774643868) false).map Grid.toRows)
private def box27686_21_gram1194_left : Option (Grid 12) := box27686_21_gram1194_leftRows.map Grid.ofRows
private theorem box27686_21_gram1194_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1194_run0 0 0 1 10 (139263774643868) false = box27686_21_gram1194_left := by decide +kernel

private def box27686_21_gram1194_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1194_run0 0 0 1 10 (139263774643868) true).map Grid.toRows)
private def box27686_21_gram1194_right : Option (Grid 12) := box27686_21_gram1194_rightRows.map Grid.ofRows
private theorem box27686_21_gram1194_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1194_run0 0 0 1 10 (139263774643868) true = box27686_21_gram1194_right := by decide +kernel

private def box27686_21_gram1195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1194_left.bind (run row27686Orientation.signs 5 0xa051a341507375a1a471))).map Grid.toRows)
private def box27686_21_gram1195_run0 : Option (Grid 12) := box27686_21_gram1195_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1195_run0_eq : (box27686_21_gram1194_left.bind (run row27686Orientation.signs 5 0xa051a341507375a1a471)) = box27686_21_gram1195_run0 := by decide +kernel

private theorem box27686_21_gram1195_run : box27686_21_gram1194_left.bind (run row27686Orientation.signs 5 0xa051a341507375a1a471) = box27686_21_gram1195_run0 :=
  box27686_21_gram1195_run0_eq

private def box27686_21_gram1195_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1195_run0 0 0 3 7 (29869923550216) false).map Grid.toRows)
private def box27686_21_gram1195_left : Option (Grid 12) := box27686_21_gram1195_leftRows.map Grid.ofRows
private theorem box27686_21_gram1195_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1195_run0 0 0 3 7 (29869923550216) false = box27686_21_gram1195_left := by decide +kernel

private def box27686_21_gram1195_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1195_run0 0 0 3 7 (29869923550216) true).map Grid.toRows)
private def box27686_21_gram1195_right : Option (Grid 12) := box27686_21_gram1195_rightRows.map Grid.ofRows
private theorem box27686_21_gram1195_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1195_run0 0 0 3 7 (29869923550216) true = box27686_21_gram1195_right := by decide +kernel

private def box27686_21_gram1196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1195_left.bind (run row27686Orientation.signs 2 0x40319173))).map Grid.toRows)
private def box27686_21_gram1196_run0 : Option (Grid 12) := box27686_21_gram1196_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1196_run0_eq : (box27686_21_gram1195_left.bind (run row27686Orientation.signs 2 0x40319173)) = box27686_21_gram1196_run0 := by decide +kernel

private theorem box27686_21_gram1196_run : box27686_21_gram1195_left.bind (run row27686Orientation.signs 2 0x40319173) = box27686_21_gram1196_run0 :=
  box27686_21_gram1196_run0_eq

private def box27686_21_gram1196_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1196_run0 0 0 1 7 (-104969822908417) false).map Grid.toRows)
private def box27686_21_gram1196_left : Option (Grid 12) := box27686_21_gram1196_leftRows.map Grid.ofRows
private theorem box27686_21_gram1196_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1196_run0 0 0 1 7 (-104969822908417) false = box27686_21_gram1196_left := by decide +kernel

private def box27686_21_gram1196_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1196_run0 0 0 1 7 (-104969822908417) true).map Grid.toRows)
private def box27686_21_gram1196_right : Option (Grid 12) := box27686_21_gram1196_rightRows.map Grid.ofRows
private theorem box27686_21_gram1196_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1196_run0 0 0 1 7 (-104969822908417) true = box27686_21_gram1196_right := by decide +kernel

private def box27686_21_gram1197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1196_left.bind (run row27686Orientation.signs 28 0xa094a0848493a983987390738073a341a490974097a387a38793a983a07390739871a3414031a940974087a39143a471a371437197417031))).map Grid.toRows)
private def box27686_21_gram1197_run0 : Option (Grid 12) := box27686_21_gram1197_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1197_run0_eq : (box27686_21_gram1196_left.bind (run row27686Orientation.signs 28 0xa094a0848493a983987390738073a341a490974097a387a38793a983a07390739871a3414031a940974087a39143a471a371437197417031)) = box27686_21_gram1197_run0 := by decide +kernel

private theorem box27686_21_gram1197_run : box27686_21_gram1196_left.bind (run row27686Orientation.signs 28 0xa094a0848493a983987390738073a341a490974097a387a38793a983a07390739871a3414031a940974087a39143a471a371437197417031) = box27686_21_gram1197_run0 :=
  box27686_21_gram1197_run0_eq

def box27686_21_gram1197 : Tree 12 := .close 28 0xa094a0848493a983987390738073a341a490974097a387a38793a983a07390739871a3414031a940974087a39143a471a371437197417031
private theorem box27686_21_gram1197_checked : box27686_21_gram1197.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1196_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1197_run (by decide +kernel)

private def box27686_21_gram1198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1196_right.bind (run row27686Orientation.signs 14 0x8493978398739871974087a3a34140319143a471a371437197417031))).map Grid.toRows)
private def box27686_21_gram1198_run0 : Option (Grid 12) := box27686_21_gram1198_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1198_run0_eq : (box27686_21_gram1196_right.bind (run row27686Orientation.signs 14 0x8493978398739871974087a3a34140319143a471a371437197417031)) = box27686_21_gram1198_run0 := by decide +kernel

private theorem box27686_21_gram1198_run : box27686_21_gram1196_right.bind (run row27686Orientation.signs 14 0x8493978398739871974087a3a34140319143a471a371437197417031) = box27686_21_gram1198_run0 :=
  box27686_21_gram1198_run0_eq

private def box27686_21_gram1198_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1198_run0 0 0 1 10 (127832457398717) false).map Grid.toRows)
private def box27686_21_gram1198_left : Option (Grid 12) := box27686_21_gram1198_leftRows.map Grid.ofRows
private theorem box27686_21_gram1198_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1198_run0 0 0 1 10 (127832457398717) false = box27686_21_gram1198_left := by decide +kernel

private def box27686_21_gram1198_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1198_run0 0 0 1 10 (127832457398717) true).map Grid.toRows)
private def box27686_21_gram1198_right : Option (Grid 12) := box27686_21_gram1198_rightRows.map Grid.ofRows
private theorem box27686_21_gram1198_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1198_run0 0 0 1 10 (127832457398717) true = box27686_21_gram1198_right := by decide +kernel

private def box27686_21_gram1199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1198_left.bind (run row27686Orientation.signs 5 0xa094a983a073a471a371))).map Grid.toRows)
private def box27686_21_gram1199_run0 : Option (Grid 12) := box27686_21_gram1199_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1199_run0_eq : (box27686_21_gram1198_left.bind (run row27686Orientation.signs 5 0xa094a983a073a471a371)) = box27686_21_gram1199_run0 := by decide +kernel

private theorem box27686_21_gram1199_run : box27686_21_gram1198_left.bind (run row27686Orientation.signs 5 0xa094a983a073a471a371) = box27686_21_gram1199_run0 :=
  box27686_21_gram1199_run0_eq

def box27686_21_gram1199 : Tree 12 := .close 5 0xa094a983a073a471a371
private theorem box27686_21_gram1199_checked : box27686_21_gram1199.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1198_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1199_run (by decide +kernel)

private def box27686_21_gram1200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1198_right.bind (run row27686Orientation.signs 21 0xa094a08490a3a9838073a091a341a490a94084a7917497a387a38793a983a0739073a471a051a341a940))).map Grid.toRows)
private def box27686_21_gram1200_run0 : Option (Grid 12) := box27686_21_gram1200_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1200_run0_eq : (box27686_21_gram1198_right.bind (run row27686Orientation.signs 21 0xa094a08490a3a9838073a091a341a490a94084a7917497a387a38793a983a0739073a471a051a341a940)) = box27686_21_gram1200_run0 := by decide +kernel

private theorem box27686_21_gram1200_run : box27686_21_gram1198_right.bind (run row27686Orientation.signs 21 0xa094a08490a3a9838073a091a341a490a94084a7917497a387a38793a983a0739073a471a051a341a940) = box27686_21_gram1200_run0 :=
  box27686_21_gram1200_run0_eq

def box27686_21_gram1200 : Tree 12 := .close 21 0xa094a08490a3a9838073a091a341a490a94084a7917497a387a38793a983a0739073a471a051a341a940
private theorem box27686_21_gram1200_checked : box27686_21_gram1200.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1198_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1200_run (by decide +kernel)

def box27686_21_gram1198 : Tree 12 := .split 14 0x8493978398739871974087a3a34140319143a471a371437197417031 1 10 (127832457398717) box27686_21_gram1199 box27686_21_gram1200
private theorem box27686_21_gram1198_checked : box27686_21_gram1198.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1196_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1198_run box27686_21_gram1198_left_eq box27686_21_gram1198_right_eq box27686_21_gram1199_checked box27686_21_gram1200_checked

def box27686_21_gram1196 : Tree 12 := .split 2 0x40319173 1 7 (-104969822908417) box27686_21_gram1197 box27686_21_gram1198
private theorem box27686_21_gram1196_checked : box27686_21_gram1196.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1195_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1196_run box27686_21_gram1196_left_eq box27686_21_gram1196_right_eq box27686_21_gram1197_checked box27686_21_gram1198_checked

private def box27686_21_gram1201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1195_right.bind (run row27686Orientation.signs 5 0x9741a341403191734371))).map Grid.toRows)
private def box27686_21_gram1201_run0 : Option (Grid 12) := box27686_21_gram1201_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1201_run0_eq : (box27686_21_gram1195_right.bind (run row27686Orientation.signs 5 0x9741a341403191734371)) = box27686_21_gram1201_run0 := by decide +kernel

private theorem box27686_21_gram1201_run : box27686_21_gram1195_right.bind (run row27686Orientation.signs 5 0x9741a341403191734371) = box27686_21_gram1201_run0 :=
  box27686_21_gram1201_run0_eq

private def box27686_21_gram1201_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1201_run0 0 0 1 7 (-104969822908417) false).map Grid.toRows)
private def box27686_21_gram1201_left : Option (Grid 12) := box27686_21_gram1201_leftRows.map Grid.ofRows
private theorem box27686_21_gram1201_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1201_run0 0 0 1 7 (-104969822908417) false = box27686_21_gram1201_left := by decide +kernel

private def box27686_21_gram1201_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1201_run0 0 0 1 7 (-104969822908417) true).map Grid.toRows)
private def box27686_21_gram1201_right : Option (Grid 12) := box27686_21_gram1201_rightRows.map Grid.ofRows
private theorem box27686_21_gram1201_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1201_run0 0 0 1 7 (-104969822908417) true = box27686_21_gram1201_right := by decide +kernel

private def box27686_21_gram1202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1201_left.bind (run row27686Orientation.signs 15 0xa094a983a07390739871a3414031974087a391739143a471a37143717031))).map Grid.toRows)
private def box27686_21_gram1202_run0 : Option (Grid 12) := box27686_21_gram1202_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1202_run0_eq : (box27686_21_gram1201_left.bind (run row27686Orientation.signs 15 0xa094a983a07390739871a3414031974087a391739143a471a37143717031)) = box27686_21_gram1202_run0 := by decide +kernel

private theorem box27686_21_gram1202_run : box27686_21_gram1201_left.bind (run row27686Orientation.signs 15 0xa094a983a07390739871a3414031974087a391739143a471a37143717031) = box27686_21_gram1202_run0 :=
  box27686_21_gram1202_run0_eq

def box27686_21_gram1202 : Tree 12 := .close 15 0xa094a983a07390739871a3414031974087a391739143a471a37143717031
private theorem box27686_21_gram1202_checked : box27686_21_gram1202.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1201_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1202_run (by decide +kernel)

private def box27686_21_gram1203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1201_right.bind (run row27686Orientation.signs 31 0x93a8a387a983987387a18741a940974084a7879381939873917390739740917484939783987387a3a0739871a3414031974087a39143a471a37143717031))).map Grid.toRows)
private def box27686_21_gram1203_run0 : Option (Grid 12) := box27686_21_gram1203_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1203_run0_eq : (box27686_21_gram1201_right.bind (run row27686Orientation.signs 31 0x93a8a387a983987387a18741a940974084a7879381939873917390739740917484939783987387a3a0739871a3414031974087a39143a471a37143717031)) = box27686_21_gram1203_run0 := by decide +kernel

private theorem box27686_21_gram1203_run : box27686_21_gram1201_right.bind (run row27686Orientation.signs 31 0x93a8a387a983987387a18741a940974084a7879381939873917390739740917484939783987387a3a0739871a3414031974087a39143a471a37143717031) = box27686_21_gram1203_run0 :=
  box27686_21_gram1203_run0_eq

def box27686_21_gram1203 : Tree 12 := .close 31 0x93a8a387a983987387a18741a940974084a7879381939873917390739740917484939783987387a3a0739871a3414031974087a39143a471a37143717031
private theorem box27686_21_gram1203_checked : box27686_21_gram1203.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1201_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1203_run (by decide +kernel)

def box27686_21_gram1201 : Tree 12 := .split 5 0x9741a341403191734371 1 7 (-104969822908417) box27686_21_gram1202 box27686_21_gram1203
private theorem box27686_21_gram1201_checked : box27686_21_gram1201.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1195_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1201_run box27686_21_gram1201_left_eq box27686_21_gram1201_right_eq box27686_21_gram1202_checked box27686_21_gram1203_checked

def box27686_21_gram1195 : Tree 12 := .split 5 0xa051a341507375a1a471 3 7 (29869923550216) box27686_21_gram1196 box27686_21_gram1201
private theorem box27686_21_gram1195_checked : box27686_21_gram1195.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1194_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1195_run box27686_21_gram1195_left_eq box27686_21_gram1195_right_eq box27686_21_gram1196_checked box27686_21_gram1201_checked

private def box27686_21_gram1204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1194_right.bind (run row27686Orientation.signs 6 0xa940a051a341507375a1a471))).map Grid.toRows)
private def box27686_21_gram1204_run0 : Option (Grid 12) := box27686_21_gram1204_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1204_run0_eq : (box27686_21_gram1194_right.bind (run row27686Orientation.signs 6 0xa940a051a341507375a1a471)) = box27686_21_gram1204_run0 := by decide +kernel

private theorem box27686_21_gram1204_run : box27686_21_gram1194_right.bind (run row27686Orientation.signs 6 0xa940a051a341507375a1a471) = box27686_21_gram1204_run0 :=
  box27686_21_gram1204_run0_eq

private def box27686_21_gram1204_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1204_run0 0 0 3 7 (29869923550216) false).map Grid.toRows)
private def box27686_21_gram1204_left : Option (Grid 12) := box27686_21_gram1204_leftRows.map Grid.ofRows
private theorem box27686_21_gram1204_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1204_run0 0 0 3 7 (29869923550216) false = box27686_21_gram1204_left := by decide +kernel

private def box27686_21_gram1204_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1204_run0 0 0 3 7 (29869923550216) true).map Grid.toRows)
private def box27686_21_gram1204_right : Option (Grid 12) := box27686_21_gram1204_rightRows.map Grid.ofRows
private theorem box27686_21_gram1204_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1204_run0 0 0 3 7 (29869923550216) true = box27686_21_gram1204_right := by decide +kernel

private def box27686_21_gram1205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1204_left.bind (run row27686Orientation.signs 8 0x98a3a940923097a34031a07370313270))).map Grid.toRows)
private def box27686_21_gram1205_run0 : Option (Grid 12) := box27686_21_gram1205_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1205_run0_eq : (box27686_21_gram1204_left.bind (run row27686Orientation.signs 8 0x98a3a940923097a34031a07370313270)) = box27686_21_gram1205_run0 := by decide +kernel

private theorem box27686_21_gram1205_run : box27686_21_gram1204_left.bind (run row27686Orientation.signs 8 0x98a3a940923097a34031a07370313270) = box27686_21_gram1205_run0 :=
  box27686_21_gram1205_run0_eq

private def box27686_21_gram1205_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1205_run0 0 0 1 10 (150695091889019) false).map Grid.toRows)
private def box27686_21_gram1205_left : Option (Grid 12) := box27686_21_gram1205_leftRows.map Grid.ofRows
private theorem box27686_21_gram1205_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1205_run0 0 0 1 10 (150695091889019) false = box27686_21_gram1205_left := by decide +kernel

private def box27686_21_gram1205_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1205_run0 0 0 1 10 (150695091889019) true).map Grid.toRows)
private def box27686_21_gram1205_right : Option (Grid 12) := box27686_21_gram1205_rightRows.map Grid.ofRows
private theorem box27686_21_gram1205_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1205_run0 0 0 1 10 (150695091889019) true = box27686_21_gram1205_right := by decide +kernel

private def box27686_21_gram1206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1205_left.bind (run row27686Orientation.signs 9 0x849398408493807384a787a3a471a051a341))).map Grid.toRows)
private def box27686_21_gram1206_run0 : Option (Grid 12) := box27686_21_gram1206_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1206_run0_eq : (box27686_21_gram1205_left.bind (run row27686Orientation.signs 9 0x849398408493807384a787a3a471a051a341)) = box27686_21_gram1206_run0 := by decide +kernel

private theorem box27686_21_gram1206_run : box27686_21_gram1205_left.bind (run row27686Orientation.signs 9 0x849398408493807384a787a3a471a051a341) = box27686_21_gram1206_run0 :=
  box27686_21_gram1206_run0_eq

private def box27686_21_gram1206_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1206_run0 0 0 1 7 (-104969822908417) false).map Grid.toRows)
private def box27686_21_gram1206_left : Option (Grid 12) := box27686_21_gram1206_leftRows.map Grid.ofRows
private theorem box27686_21_gram1206_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1206_run0 0 0 1 7 (-104969822908417) false = box27686_21_gram1206_left := by decide +kernel

private def box27686_21_gram1206_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1206_run0 0 0 1 7 (-104969822908417) true).map Grid.toRows)
private def box27686_21_gram1206_right : Option (Grid 12) := box27686_21_gram1206_rightRows.map Grid.ofRows
private theorem box27686_21_gram1206_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1206_run0 0 0 1 7 (-104969822908417) true = box27686_21_gram1206_right := by decide +kernel

private def box27686_21_gram1207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1206_left.bind (run row27686Orientation.signs 25 0xa09490a3a983a341a490a940984090a380a3a983a073a3414031a940984084a787a38493a0738073a471a371437170319840))).map Grid.toRows)
private def box27686_21_gram1207_run0 : Option (Grid 12) := box27686_21_gram1207_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1207_run0_eq : (box27686_21_gram1206_left.bind (run row27686Orientation.signs 25 0xa09490a3a983a341a490a940984090a380a3a983a073a3414031a940984084a787a38493a0738073a471a371437170319840)) = box27686_21_gram1207_run0 := by decide +kernel

private theorem box27686_21_gram1207_run : box27686_21_gram1206_left.bind (run row27686Orientation.signs 25 0xa09490a3a983a341a490a940984090a380a3a983a073a3414031a940984084a787a38493a0738073a471a371437170319840) = box27686_21_gram1207_run0 :=
  box27686_21_gram1207_run0_eq

def box27686_21_gram1207 : Tree 12 := .close 25 0xa09490a3a983a341a490a940984090a380a3a983a073a3414031a940984084a787a38493a0738073a471a371437170319840
private theorem box27686_21_gram1207_checked : box27686_21_gram1207.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1206_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1207_run (by decide +kernel)

private def box27686_21_gram1208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1206_right.bind (run row27686Orientation.signs 24 0x9740914097a390a38793a983a9409840974087a390a380a38493a983a073a3414031a94075a1a4715371437170319840))).map Grid.toRows)
private def box27686_21_gram1208_run0 : Option (Grid 12) := box27686_21_gram1208_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1208_run0_eq : (box27686_21_gram1206_right.bind (run row27686Orientation.signs 24 0x9740914097a390a38793a983a9409840974087a390a380a38493a983a073a3414031a94075a1a4715371437170319840)) = box27686_21_gram1208_run0 := by decide +kernel

private theorem box27686_21_gram1208_run : box27686_21_gram1206_right.bind (run row27686Orientation.signs 24 0x9740914097a390a38793a983a9409840974087a390a380a38493a983a073a3414031a94075a1a4715371437170319840) = box27686_21_gram1208_run0 :=
  box27686_21_gram1208_run0_eq

private def box27686_21_gram1208_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1208_run0 0 0 3 7 (23937198398064) false).map Grid.toRows)
private def box27686_21_gram1208_left : Option (Grid 12) := box27686_21_gram1208_leftRows.map Grid.ofRows
private theorem box27686_21_gram1208_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1208_run0 0 0 3 7 (23937198398064) false = box27686_21_gram1208_left := by decide +kernel

private def box27686_21_gram1208_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1208_run0 0 0 3 7 (23937198398064) true).map Grid.toRows)
private def box27686_21_gram1208_right : Option (Grid 12) := box27686_21_gram1208_rightRows.map Grid.ofRows
private theorem box27686_21_gram1208_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1208_run0 0 0 3 7 (23937198398064) true = box27686_21_gram1208_right := by decide +kernel

private def box27686_21_gram1209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1208_left.bind (run row27686Orientation.signs 28 0x52b6b2a3b573ba81b781b3a9b198b79497a38793b193a9839873a273527391738173a3413270a9409740b39887a387939873a07343717031))).map Grid.toRows)
private def box27686_21_gram1209_run0 : Option (Grid 12) := box27686_21_gram1209_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1209_run0_eq : (box27686_21_gram1208_left.bind (run row27686Orientation.signs 28 0x52b6b2a3b573ba81b781b3a9b198b79497a38793b193a9839873a273527391738173a3413270a9409740b39887a387939873a07343717031)) = box27686_21_gram1209_run0 := by decide +kernel

private theorem box27686_21_gram1209_run : box27686_21_gram1208_left.bind (run row27686Orientation.signs 28 0x52b6b2a3b573ba81b781b3a9b198b79497a38793b193a9839873a273527391738173a3413270a9409740b39887a387939873a07343717031) = box27686_21_gram1209_run0 :=
  box27686_21_gram1209_run0_eq

def box27686_21_gram1209 : Tree 12 := .close 28 0x52b6b2a3b573ba81b781b3a9b198b79497a38793b193a9839873a273527391738173a3413270a9409740b39887a387939873a07343717031
private theorem box27686_21_gram1209_checked : box27686_21_gram1209.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1208_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1209_run (by decide +kernel)

private def box27686_21_gram1210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1208_right.bind (run row27686Orientation.signs 21 0x52b6b2a3b573a273b3a9b79497a3a983b783a3413270a940b398879398735273a0735371437170313270))).map Grid.toRows)
private def box27686_21_gram1210_run0 : Option (Grid 12) := box27686_21_gram1210_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1210_run0_eq : (box27686_21_gram1208_right.bind (run row27686Orientation.signs 21 0x52b6b2a3b573a273b3a9b79497a3a983b783a3413270a940b398879398735273a0735371437170313270)) = box27686_21_gram1210_run0 := by decide +kernel

private theorem box27686_21_gram1210_run : box27686_21_gram1208_right.bind (run row27686Orientation.signs 21 0x52b6b2a3b573a273b3a9b79497a3a983b783a3413270a940b398879398735273a0735371437170313270) = box27686_21_gram1210_run0 :=
  box27686_21_gram1210_run0_eq

def box27686_21_gram1210 : Tree 12 := .close 21 0x52b6b2a3b573a273b3a9b79497a3a983b783a3413270a940b398879398735273a0735371437170313270
private theorem box27686_21_gram1210_checked : box27686_21_gram1210.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1208_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1210_run (by decide +kernel)

def box27686_21_gram1208 : Tree 12 := .split 24 0x9740914097a390a38793a983a9409840974087a390a380a38493a983a073a3414031a94075a1a4715371437170319840 3 7 (23937198398064) box27686_21_gram1209 box27686_21_gram1210
private theorem box27686_21_gram1208_checked : box27686_21_gram1208.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1206_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1208_run box27686_21_gram1208_left_eq box27686_21_gram1208_right_eq box27686_21_gram1209_checked box27686_21_gram1210_checked

def box27686_21_gram1206 : Tree 12 := .split 9 0x849398408493807384a787a3a471a051a341 1 7 (-104969822908417) box27686_21_gram1207 box27686_21_gram1208
private theorem box27686_21_gram1206_checked : box27686_21_gram1206.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1205_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1206_run box27686_21_gram1206_left_eq box27686_21_gram1206_right_eq box27686_21_gram1207_checked box27686_21_gram1208_checked

private def box27686_21_gram1211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1205_right.bind (run row27686Orientation.signs 4 0x84a787a3a051a341))).map Grid.toRows)
private def box27686_21_gram1211_run0 : Option (Grid 12) := box27686_21_gram1211_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1211_run0_eq : (box27686_21_gram1205_right.bind (run row27686Orientation.signs 4 0x84a787a3a051a341)) = box27686_21_gram1211_run0 := by decide +kernel

private theorem box27686_21_gram1211_run : box27686_21_gram1205_right.bind (run row27686Orientation.signs 4 0x84a787a3a051a341) = box27686_21_gram1211_run0 :=
  box27686_21_gram1211_run0_eq

private def box27686_21_gram1211_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1211_run0 0 0 1 7 (-104969822908417) false).map Grid.toRows)
private def box27686_21_gram1211_left : Option (Grid 12) := box27686_21_gram1211_leftRows.map Grid.ofRows
private theorem box27686_21_gram1211_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1211_run0 0 0 1 7 (-104969822908417) false = box27686_21_gram1211_left := by decide +kernel

private def box27686_21_gram1211_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1211_run0 0 0 1 7 (-104969822908417) true).map Grid.toRows)
private def box27686_21_gram1211_right : Option (Grid 12) := box27686_21_gram1211_rightRows.map Grid.ofRows
private theorem box27686_21_gram1211_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1211_run0 0 0 1 7 (-104969822908417) true = box27686_21_gram1211_right := by decide +kernel

private def box27686_21_gram1212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1211_left.bind (run row27686Orientation.signs 28 0xba83a27332a0b39887939873a27332a09740a273907332a0974087a375a390a3a3414031a94098408493a273a0738073a471847143717031))).map Grid.toRows)
private def box27686_21_gram1212_run0 : Option (Grid 12) := box27686_21_gram1212_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1212_run0_eq : (box27686_21_gram1211_left.bind (run row27686Orientation.signs 28 0xba83a27332a0b39887939873a27332a09740a273907332a0974087a375a390a3a3414031a94098408493a273a0738073a471847143717031)) = box27686_21_gram1212_run0 := by decide +kernel

private theorem box27686_21_gram1212_run : box27686_21_gram1211_left.bind (run row27686Orientation.signs 28 0xba83a27332a0b39887939873a27332a09740a273907332a0974087a375a390a3a3414031a94098408493a273a0738073a471847143717031) = box27686_21_gram1212_run0 :=
  box27686_21_gram1212_run0_eq

private def box27686_21_gram1212_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1212_run0 0 0 3 7 (23937198398064) false).map Grid.toRows)
private def box27686_21_gram1212_left : Option (Grid 12) := box27686_21_gram1212_leftRows.map Grid.ofRows
private theorem box27686_21_gram1212_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1212_run0 0 0 3 7 (23937198398064) false = box27686_21_gram1212_left := by decide +kernel

private def box27686_21_gram1212_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1212_run0 0 0 3 7 (23937198398064) true).map Grid.toRows)
private def box27686_21_gram1212_right : Option (Grid 12) := box27686_21_gram1212_rightRows.map Grid.ofRows
private theorem box27686_21_gram1212_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1212_run0 0 0 3 7 (23937198398064) true = box27686_21_gram1212_right := by decide +kernel

private def box27686_21_gram1213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1212_left.bind (run row27686Orientation.signs 32 0xa15252b6b265b2a3b573ba81b781b7a8b398b19875a38793b1938193ba839873a273527391732173a34132a0327097409140b39887a39873a073907343717031))).map Grid.toRows)
private def box27686_21_gram1213_run0 : Option (Grid 12) := box27686_21_gram1213_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1213_run0_eq : (box27686_21_gram1212_left.bind (run row27686Orientation.signs 32 0xa15252b6b265b2a3b573ba81b781b7a8b398b19875a38793b1938193ba839873a273527391732173a34132a0327097409140b39887a39873a073907343717031)) = box27686_21_gram1213_run0 := by decide +kernel

private theorem box27686_21_gram1213_run : box27686_21_gram1212_left.bind (run row27686Orientation.signs 32 0xa15252b6b265b2a3b573ba81b781b7a8b398b19875a38793b1938193ba839873a273527391732173a34132a0327097409140b39887a39873a073907343717031) = box27686_21_gram1213_run0 :=
  box27686_21_gram1213_run0_eq

def box27686_21_gram1213 : Tree 12 := .close 32 0xa15252b6b265b2a3b573ba81b781b7a8b398b19875a38793b1938193ba839873a273527391732173a34132a0327097409140b39887a39873a073907343717031
private theorem box27686_21_gram1213_checked : box27686_21_gram1213.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1212_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1213_run (by decide +kernel)

private def box27686_21_gram1214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1212_right.bind (run row27686Orientation.signs 32 0xb162b132b26132a0b3a9a9b8b2a8b198b1a561a5a675ba6581939873b573a273827391732173b7928271a62192a032a0a94097409140b7a8b39861a5b26587a375a392a38793ba83a9839873b573a27352732173a07390735371a3414031a62132a09740b7a8b39861a5a67587a375a38793b7839873a2732173a0739073537143717531703132a0))).map Grid.toRows)
private def box27686_21_gram1214_run0 : Option (Grid 12) := box27686_21_gram1214_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1214_run0_eq : (box27686_21_gram1212_right.bind (run row27686Orientation.signs 32 0xb162b132b26132a0b3a9a9b8b2a8b198b1a561a5a675ba6581939873b573a273827391732173b7928271a62192a032a0a94097409140b7a8b39861a5b26587a375a392a38793ba83a9839873b573a27352732173a07390735371a3414031a62132a09740b7a8b39861a5a67587a375a38793b7839873a2732173a0739073537143717531703132a0)) = box27686_21_gram1214_run0 := by decide +kernel

private def box27686_21_gram1214_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1214_run0.bind (run row27686Orientation.signs 32 0xb162b132b26132a0b3a9a9b8b2a8b198b1a561a5a675ba6581939873b573a273827391732173b7928271a62192a032a0a94097409140b7a8b39861a5b26587a375a392a38793ba83))).map Grid.toRows)
private def box27686_21_gram1214_run32 : Option (Grid 12) := box27686_21_gram1214_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1214_run32_eq : (box27686_21_gram1214_run0.bind (run row27686Orientation.signs 32 0xb162b132b26132a0b3a9a9b8b2a8b198b1a561a5a675ba6581939873b573a273827391732173b7928271a62192a032a0a94097409140b7a8b39861a5b26587a375a392a38793ba83)) = box27686_21_gram1214_run32 := by decide +kernel

private def box27686_21_gram1214_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1214_run32.bind (run row27686Orientation.signs 4 0xb162b132b26132a0))).map Grid.toRows)
private def box27686_21_gram1214_run64 : Option (Grid 12) := box27686_21_gram1214_run64Rows.map Grid.ofRows
private theorem box27686_21_gram1214_run64_eq : (box27686_21_gram1214_run32.bind (run row27686Orientation.signs 4 0xb162b132b26132a0)) = box27686_21_gram1214_run64 := by decide +kernel

private theorem box27686_21_gram1214_run : box27686_21_gram1212_right.bind (run row27686Orientation.signs 68 0xb162b132b26132a0b3a9a9b8b2a8b198b1a561a5a675ba6581939873b573a273827391732173b7928271a62192a032a0a94097409140b7a8b39861a5b26587a375a392a38793ba83a9839873b573a27352732173a07390735371a3414031a62132a09740b7a8b39861a5a67587a375a38793b7839873a2732173a0739073537143717531703132a0) = box27686_21_gram1214_run64 :=
  run_from_eq row27686Orientation.signs 32 36 0xb162b132b26132a0b3a9a9b8b2a8b198b1a561a5a675ba6581939873b573a273827391732173b7928271a62192a032a0a94097409140b7a8b39861a5b26587a375a392a38793ba83a9839873b573a27352732173a07390735371a3414031a62132a09740b7a8b39861a5a67587a375a38793b7839873a2732173a0739073537143717531703132a0 box27686_21_gram1214_run0_eq (run_from_eq row27686Orientation.signs 32 4 0xb162b132b26132a0b3a9a9b8b2a8b198b1a561a5a675ba6581939873b573a273827391732173b7928271a62192a032a0a94097409140b7a8b39861a5b26587a375a392a38793ba83 box27686_21_gram1214_run32_eq (box27686_21_gram1214_run64_eq))

def box27686_21_gram1214 : Tree 12 := .close 68 0xb162b132b26132a0b3a9a9b8b2a8b198b1a561a5a675ba6581939873b573a273827391732173b7928271a62192a032a0a94097409140b7a8b39861a5b26587a375a392a38793ba83a9839873b573a27352732173a07390735371a3414031a62132a09740b7a8b39861a5a67587a375a38793b7839873a2732173a0739073537143717531703132a0
private theorem box27686_21_gram1214_checked : box27686_21_gram1214.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1212_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1214_run (by decide +kernel)

def box27686_21_gram1212 : Tree 12 := .split 28 0xba83a27332a0b39887939873a27332a09740a273907332a0974087a375a390a3a3414031a94098408493a273a0738073a471847143717031 3 7 (23937198398064) box27686_21_gram1213 box27686_21_gram1214
private theorem box27686_21_gram1212_checked : box27686_21_gram1212.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1211_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1212_run box27686_21_gram1212_left_eq box27686_21_gram1212_right_eq box27686_21_gram1213_checked box27686_21_gram1214_checked

private def box27686_21_gram1215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1211_right.bind (run row27686Orientation.signs 7 0x98408493807375a1a47184714371))).map Grid.toRows)
private def box27686_21_gram1215_run0 : Option (Grid 12) := box27686_21_gram1215_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1215_run0_eq : (box27686_21_gram1211_right.bind (run row27686Orientation.signs 7 0x98408493807375a1a47184714371)) = box27686_21_gram1215_run0 := by decide +kernel

private theorem box27686_21_gram1215_run : box27686_21_gram1211_right.bind (run row27686Orientation.signs 7 0x98408493807375a1a47184714371) = box27686_21_gram1215_run0 :=
  box27686_21_gram1215_run0_eq

private def box27686_21_gram1215_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1215_run0 0 0 3 7 (23937198398064) false).map Grid.toRows)
private def box27686_21_gram1215_left : Option (Grid 12) := box27686_21_gram1215_leftRows.map Grid.ofRows
private theorem box27686_21_gram1215_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1215_run0 0 0 3 7 (23937198398064) false = box27686_21_gram1215_left := by decide +kernel

private def box27686_21_gram1215_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1215_run0 0 0 3 7 (23937198398064) true).map Grid.toRows)
private def box27686_21_gram1215_right : Option (Grid 12) := box27686_21_gram1215_rightRows.map Grid.ofRows
private theorem box27686_21_gram1215_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1215_run0 0 0 3 7 (23937198398064) true = box27686_21_gram1215_right := by decide +kernel

private def box27686_21_gram1216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1215_left.bind (run row27686Orientation.signs 32 0x976276919671976192619621762196b861a592a39671a621862161a5819398738273917376a2a6219740914061a590a3a62192a0a94087a3a2732173a073a3414031327061a5a67543717031))).map Grid.toRows)
private def box27686_21_gram1216_run0 : Option (Grid 12) := box27686_21_gram1216_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1216_run0_eq : (box27686_21_gram1215_left.bind (run row27686Orientation.signs 32 0x976276919671976192619621762196b861a592a39671a621862161a5819398738273917376a2a6219740914061a590a3a62192a0a94087a3a2732173a073a3414031327061a5a67543717031)) = box27686_21_gram1216_run0 := by decide +kernel

private def box27686_21_gram1216_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1216_run0.bind (run row27686Orientation.signs 6 0x976276919671976192619621))).map Grid.toRows)
private def box27686_21_gram1216_run32 : Option (Grid 12) := box27686_21_gram1216_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1216_run32_eq : (box27686_21_gram1216_run0.bind (run row27686Orientation.signs 6 0x976276919671976192619621)) = box27686_21_gram1216_run32 := by decide +kernel

private theorem box27686_21_gram1216_run : box27686_21_gram1215_left.bind (run row27686Orientation.signs 38 0x976276919671976192619621762196b861a592a39671a621862161a5819398738273917376a2a6219740914061a590a3a62192a0a94087a3a2732173a073a3414031327061a5a67543717031) = box27686_21_gram1216_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x976276919671976192619621762196b861a592a39671a621862161a5819398738273917376a2a6219740914061a590a3a62192a0a94087a3a2732173a073a3414031327061a5a67543717031 box27686_21_gram1216_run0_eq (box27686_21_gram1216_run32_eq)

def box27686_21_gram1216 : Tree 12 := .close 38 0x976276919671976192619621762196b861a592a39671a621862161a5819398738273917376a2a6219740914061a590a3a62192a0a94087a3a2732173a073a3414031327061a5a67543717031
private theorem box27686_21_gram1216_checked : box27686_21_gram1216.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1215_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1216_run (by decide +kernel)

private def box27686_21_gram1217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1215_right.bind (run row27686Orientation.signs 32 0x869186b996b898b661a591739671a621862176219740914061a590a3819398738273917376a2a621a9409740914061a5a62161a5a67587a390a3a2732173a073a34140313270a94043717031))).map Grid.toRows)
private def box27686_21_gram1217_run0 : Option (Grid 12) := box27686_21_gram1217_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1217_run0_eq : (box27686_21_gram1215_right.bind (run row27686Orientation.signs 32 0x869186b996b898b661a591739671a621862176219740914061a590a3819398738273917376a2a621a9409740914061a5a62161a5a67587a390a3a2732173a073a34140313270a94043717031)) = box27686_21_gram1217_run0 := by decide +kernel

private def box27686_21_gram1217_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1217_run0.bind (run row27686Orientation.signs 6 0x869186b996b898b661a59173))).map Grid.toRows)
private def box27686_21_gram1217_run32 : Option (Grid 12) := box27686_21_gram1217_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1217_run32_eq : (box27686_21_gram1217_run0.bind (run row27686Orientation.signs 6 0x869186b996b898b661a59173)) = box27686_21_gram1217_run32 := by decide +kernel

private theorem box27686_21_gram1217_run : box27686_21_gram1215_right.bind (run row27686Orientation.signs 38 0x869186b996b898b661a591739671a621862176219740914061a590a3819398738273917376a2a621a9409740914061a5a62161a5a67587a390a3a2732173a073a34140313270a94043717031) = box27686_21_gram1217_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x869186b996b898b661a591739671a621862176219740914061a590a3819398738273917376a2a621a9409740914061a5a62161a5a67587a390a3a2732173a073a34140313270a94043717031 box27686_21_gram1217_run0_eq (box27686_21_gram1217_run32_eq)

def box27686_21_gram1217 : Tree 12 := .close 38 0x869186b996b898b661a591739671a621862176219740914061a590a3819398738273917376a2a621a9409740914061a5a62161a5a67587a390a3a2732173a073a34140313270a94043717031
private theorem box27686_21_gram1217_checked : box27686_21_gram1217.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1215_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1217_run (by decide +kernel)

def box27686_21_gram1215 : Tree 12 := .split 7 0x98408493807375a1a47184714371 3 7 (23937198398064) box27686_21_gram1216 box27686_21_gram1217
private theorem box27686_21_gram1215_checked : box27686_21_gram1215.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1211_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1215_run box27686_21_gram1215_left_eq box27686_21_gram1215_right_eq box27686_21_gram1216_checked box27686_21_gram1217_checked

def box27686_21_gram1211 : Tree 12 := .split 4 0x84a787a3a051a341 1 7 (-104969822908417) box27686_21_gram1212 box27686_21_gram1215
private theorem box27686_21_gram1211_checked : box27686_21_gram1211.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1205_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1211_run box27686_21_gram1211_left_eq box27686_21_gram1211_right_eq box27686_21_gram1212_checked box27686_21_gram1215_checked

def box27686_21_gram1205 : Tree 12 := .split 8 0x98a3a940923097a34031a07370313270 1 10 (150695091889019) box27686_21_gram1206 box27686_21_gram1211
private theorem box27686_21_gram1205_checked : box27686_21_gram1205.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1204_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1205_run box27686_21_gram1205_left_eq box27686_21_gram1205_right_eq box27686_21_gram1206_checked box27686_21_gram1211_checked

private def box27686_21_gram1218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1204_right.bind (run row27686Orientation.signs 7 0x98a3a341403197a3437170313270))).map Grid.toRows)
private def box27686_21_gram1218_run0 : Option (Grid 12) := box27686_21_gram1218_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1218_run0_eq : (box27686_21_gram1204_right.bind (run row27686Orientation.signs 7 0x98a3a341403197a3437170313270)) = box27686_21_gram1218_run0 := by decide +kernel

private theorem box27686_21_gram1218_run : box27686_21_gram1204_right.bind (run row27686Orientation.signs 7 0x98a3a341403197a3437170313270) = box27686_21_gram1218_run0 :=
  box27686_21_gram1218_run0_eq

private def box27686_21_gram1218_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1218_run0 0 0 1 10 (150695091889019) false).map Grid.toRows)
private def box27686_21_gram1218_left : Option (Grid 12) := box27686_21_gram1218_leftRows.map Grid.ofRows
private theorem box27686_21_gram1218_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1218_run0 0 0 1 10 (150695091889019) false = box27686_21_gram1218_left := by decide +kernel

private def box27686_21_gram1218_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1218_run0 0 0 1 10 (150695091889019) true).map Grid.toRows)
private def box27686_21_gram1218_right : Option (Grid 12) := box27686_21_gram1218_rightRows.map Grid.ofRows
private theorem box27686_21_gram1218_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1218_run0 0 0 1 10 (150695091889019) true = box27686_21_gram1218_right := by decide +kernel

private def box27686_21_gram1219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1218_left.bind (run row27686Orientation.signs 13 0x84a787a3849392738073a34132a087a3a273a073a471a051a341))).map Grid.toRows)
private def box27686_21_gram1219_run0 : Option (Grid 12) := box27686_21_gram1219_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1219_run0_eq : (box27686_21_gram1218_left.bind (run row27686Orientation.signs 13 0x84a787a3849392738073a34132a087a3a273a073a471a051a341)) = box27686_21_gram1219_run0 := by decide +kernel

private theorem box27686_21_gram1219_run : box27686_21_gram1218_left.bind (run row27686Orientation.signs 13 0x84a787a3849392738073a34132a087a3a273a073a471a051a341) = box27686_21_gram1219_run0 :=
  box27686_21_gram1219_run0_eq

private def box27686_21_gram1219_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1219_run0 0 0 1 7 (-104969822908417) false).map Grid.toRows)
private def box27686_21_gram1219_left : Option (Grid 12) := box27686_21_gram1219_leftRows.map Grid.ofRows
private theorem box27686_21_gram1219_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1219_run0 0 0 1 7 (-104969822908417) false = box27686_21_gram1219_left := by decide +kernel

private def box27686_21_gram1219_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1219_run0 0 0 1 7 (-104969822908417) true).map Grid.toRows)
private def box27686_21_gram1219_right : Option (Grid 12) := box27686_21_gram1219_rightRows.map Grid.ofRows
private theorem box27686_21_gram1219_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1219_run0 0 0 1 7 (-104969822908417) true = box27686_21_gram1219_right := by decide +kernel

private def box27686_21_gram1220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1219_left.bind (run row27686Orientation.signs 13 0xa09490a3a493a983a3414031a940984084a784938073a4714371))).map Grid.toRows)
private def box27686_21_gram1220_run0 : Option (Grid 12) := box27686_21_gram1220_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1220_run0_eq : (box27686_21_gram1219_left.bind (run row27686Orientation.signs 13 0xa09490a3a493a983a3414031a940984084a784938073a4714371)) = box27686_21_gram1220_run0 := by decide +kernel

private theorem box27686_21_gram1220_run : box27686_21_gram1219_left.bind (run row27686Orientation.signs 13 0xa09490a3a493a983a3414031a940984084a784938073a4714371) = box27686_21_gram1220_run0 :=
  box27686_21_gram1220_run0_eq

def box27686_21_gram1220 : Tree 12 := .close 13 0xa09490a3a493a983a3414031a940984084a784938073a4714371
private theorem box27686_21_gram1220_checked : box27686_21_gram1220.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1219_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1220_run (by decide +kernel)

private def box27686_21_gram1221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1219_right.bind (run row27686Orientation.signs 32 0x52b6b2a3ba93ba83b573a2735273b79292a032a09740b39898a390a39873a27332a0a940b79497a387a392a390a3a983a273a0735371a34140313270a9409840974084a790a38493a983a073807375a1a47143717031a9409840))).map Grid.toRows)
private def box27686_21_gram1221_run0 : Option (Grid 12) := box27686_21_gram1221_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1221_run0_eq : (box27686_21_gram1219_right.bind (run row27686Orientation.signs 32 0x52b6b2a3ba93ba83b573a2735273b79292a032a09740b39898a390a39873a27332a0a940b79497a387a392a390a3a983a273a0735371a34140313270a9409840974084a790a38493a983a073807375a1a47143717031a9409840)) = box27686_21_gram1221_run0 := by decide +kernel

private def box27686_21_gram1221_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1221_run0.bind (run row27686Orientation.signs 13 0x52b6b2a3ba93ba83b573a2735273b79292a032a09740b39898a3))).map Grid.toRows)
private def box27686_21_gram1221_run32 : Option (Grid 12) := box27686_21_gram1221_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1221_run32_eq : (box27686_21_gram1221_run0.bind (run row27686Orientation.signs 13 0x52b6b2a3ba93ba83b573a2735273b79292a032a09740b39898a3)) = box27686_21_gram1221_run32 := by decide +kernel

private theorem box27686_21_gram1221_run : box27686_21_gram1219_right.bind (run row27686Orientation.signs 45 0x52b6b2a3ba93ba83b573a2735273b79292a032a09740b39898a390a39873a27332a0a940b79497a387a392a390a3a983a273a0735371a34140313270a9409840974084a790a38493a983a073807375a1a47143717031a9409840) = box27686_21_gram1221_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x52b6b2a3ba93ba83b573a2735273b79292a032a09740b39898a390a39873a27332a0a940b79497a387a392a390a3a983a273a0735371a34140313270a9409840974084a790a38493a983a073807375a1a47143717031a9409840 box27686_21_gram1221_run0_eq (box27686_21_gram1221_run32_eq)

def box27686_21_gram1221 : Tree 12 := .close 45 0x52b6b2a3ba93ba83b573a2735273b79292a032a09740b39898a390a39873a27332a0a940b79497a387a392a390a3a983a273a0735371a34140313270a9409840974084a790a38493a983a073807375a1a47143717031a9409840
private theorem box27686_21_gram1221_checked : box27686_21_gram1221.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1219_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1221_run (by decide +kernel)

def box27686_21_gram1219 : Tree 12 := .split 13 0x84a787a3849392738073a34132a087a3a273a073a471a051a341 1 7 (-104969822908417) box27686_21_gram1220 box27686_21_gram1221
private theorem box27686_21_gram1219_checked : box27686_21_gram1219.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1218_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1219_run box27686_21_gram1219_left_eq box27686_21_gram1219_right_eq box27686_21_gram1220_checked box27686_21_gram1221_checked

private def box27686_21_gram1222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1218_right.bind (run row27686Orientation.signs 21 0xa27332a0a27332a0a273a34132a0984043a78493a273a3413270984084a787a380a3a073a471a051a341))).map Grid.toRows)
private def box27686_21_gram1222_run0 : Option (Grid 12) := box27686_21_gram1222_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1222_run0_eq : (box27686_21_gram1218_right.bind (run row27686Orientation.signs 21 0xa27332a0a27332a0a273a34132a0984043a78493a273a3413270984084a787a380a3a073a471a051a341)) = box27686_21_gram1222_run0 := by decide +kernel

private theorem box27686_21_gram1222_run : box27686_21_gram1218_right.bind (run row27686Orientation.signs 21 0xa27332a0a27332a0a273a34132a0984043a78493a273a3413270984084a787a380a3a073a471a051a341) = box27686_21_gram1222_run0 :=
  box27686_21_gram1222_run0_eq

private def box27686_21_gram1222_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1222_run0 0 0 1 7 (-104969822908417) false).map Grid.toRows)
private def box27686_21_gram1222_left : Option (Grid 12) := box27686_21_gram1222_leftRows.map Grid.ofRows
private theorem box27686_21_gram1222_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1222_run0 0 0 1 7 (-104969822908417) false = box27686_21_gram1222_left := by decide +kernel

private def box27686_21_gram1222_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1222_run0 0 0 1 7 (-104969822908417) true).map Grid.toRows)
private def box27686_21_gram1222_right : Option (Grid 12) := box27686_21_gram1222_rightRows.map Grid.ofRows
private theorem box27686_21_gram1222_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1222_run0 0 0 1 7 (-104969822908417) true = box27686_21_gram1222_right := by decide +kernel

private def box27686_21_gram1223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1222_left.bind (run row27686Orientation.signs 32 0x21b661a5b2a3b183b162a62132a0b3a9b39861a581939873a27391732173a62132a0a9409740914061a5a67587a375a390a3a983a273a3414031a621a94061a52173a073a471437132717531703132a0))).map Grid.toRows)
private def box27686_21_gram1223_run0 : Option (Grid 12) := box27686_21_gram1223_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1223_run0_eq : (box27686_21_gram1222_left.bind (run row27686Orientation.signs 32 0x21b661a5b2a3b183b162a62132a0b3a9b39861a581939873a27391732173a62132a0a9409740914061a5a67587a375a390a3a983a273a3414031a621a94061a52173a073a471437132717531703132a0)) = box27686_21_gram1223_run0 := by decide +kernel

private def box27686_21_gram1223_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1223_run0.bind (run row27686Orientation.signs 8 0x21b661a5b2a3b183b162a62132a0b3a9))).map Grid.toRows)
private def box27686_21_gram1223_run32 : Option (Grid 12) := box27686_21_gram1223_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1223_run32_eq : (box27686_21_gram1223_run0.bind (run row27686Orientation.signs 8 0x21b661a5b2a3b183b162a62132a0b3a9)) = box27686_21_gram1223_run32 := by decide +kernel

private theorem box27686_21_gram1223_run : box27686_21_gram1222_left.bind (run row27686Orientation.signs 40 0x21b661a5b2a3b183b162a62132a0b3a9b39861a581939873a27391732173a62132a0a9409740914061a5a67587a375a390a3a983a273a3414031a621a94061a52173a073a471437132717531703132a0) = box27686_21_gram1223_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x21b661a5b2a3b183b162a62132a0b3a9b39861a581939873a27391732173a62132a0a9409740914061a5a67587a375a390a3a983a273a3414031a621a94061a52173a073a471437132717531703132a0 box27686_21_gram1223_run0_eq (box27686_21_gram1223_run32_eq)

def box27686_21_gram1223 : Tree 12 := .close 40 0x21b661a5b2a3b183b162a62132a0b3a9b39861a581939873a27391732173a62132a0a9409740914061a5a67587a375a390a3a983a273a3414031a621a94061a52173a073a471437132717531703132a0
private theorem box27686_21_gram1223_checked : box27686_21_gram1223.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1222_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1223_run (by decide +kernel)

private def box27686_21_gram1224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1222_right.bind (run row27686Orientation.signs 32 0x98b696838621632132a086b996b861a581939873a273827321739671a6218621762132a09740914061a590a381939873a27382739173217376a2a62132a0914061a58793a2736372a62132a0a940974061a5a67575a390a3a27321735371a62132a0a94061a5a67587a375a3a2732173a073a341403132a0a273a471637153714371703132a0))).map Grid.toRows)
private def box27686_21_gram1224_run0 : Option (Grid 12) := box27686_21_gram1224_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1224_run0_eq : (box27686_21_gram1222_right.bind (run row27686Orientation.signs 32 0x98b696838621632132a086b996b861a581939873a273827321739671a6218621762132a09740914061a590a381939873a27382739173217376a2a62132a0914061a58793a2736372a62132a0a940974061a5a67575a390a3a27321735371a62132a0a94061a5a67587a375a3a2732173a073a341403132a0a273a471637153714371703132a0)) = box27686_21_gram1224_run0 := by decide +kernel

private def box27686_21_gram1224_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1224_run0.bind (run row27686Orientation.signs 32 0x98b696838621632132a086b996b861a581939873a273827321739671a6218621762132a09740914061a590a381939873a27382739173217376a2a62132a0914061a58793a273))).map Grid.toRows)
private def box27686_21_gram1224_run32 : Option (Grid 12) := box27686_21_gram1224_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1224_run32_eq : (box27686_21_gram1224_run0.bind (run row27686Orientation.signs 32 0x98b696838621632132a086b996b861a581939873a273827321739671a6218621762132a09740914061a590a381939873a27382739173217376a2a62132a0914061a58793a273)) = box27686_21_gram1224_run32 := by decide +kernel

private def box27686_21_gram1224_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1224_run32.bind (run row27686Orientation.signs 3 0x98b696838621))).map Grid.toRows)
private def box27686_21_gram1224_run64 : Option (Grid 12) := box27686_21_gram1224_run64Rows.map Grid.ofRows
private theorem box27686_21_gram1224_run64_eq : (box27686_21_gram1224_run32.bind (run row27686Orientation.signs 3 0x98b696838621)) = box27686_21_gram1224_run64 := by decide +kernel

private theorem box27686_21_gram1224_run : box27686_21_gram1222_right.bind (run row27686Orientation.signs 67 0x98b696838621632132a086b996b861a581939873a273827321739671a6218621762132a09740914061a590a381939873a27382739173217376a2a62132a0914061a58793a2736372a62132a0a940974061a5a67575a390a3a27321735371a62132a0a94061a5a67587a375a3a2732173a073a341403132a0a273a471637153714371703132a0) = box27686_21_gram1224_run64 :=
  run_from_eq row27686Orientation.signs 32 35 0x98b696838621632132a086b996b861a581939873a273827321739671a6218621762132a09740914061a590a381939873a27382739173217376a2a62132a0914061a58793a2736372a62132a0a940974061a5a67575a390a3a27321735371a62132a0a94061a5a67587a375a3a2732173a073a341403132a0a273a471637153714371703132a0 box27686_21_gram1224_run0_eq (run_from_eq row27686Orientation.signs 32 3 0x98b696838621632132a086b996b861a581939873a273827321739671a6218621762132a09740914061a590a381939873a27382739173217376a2a62132a0914061a58793a273 box27686_21_gram1224_run32_eq (box27686_21_gram1224_run64_eq))

def box27686_21_gram1224 : Tree 12 := .close 67 0x98b696838621632132a086b996b861a581939873a273827321739671a6218621762132a09740914061a590a381939873a27382739173217376a2a62132a0914061a58793a2736372a62132a0a940974061a5a67575a390a3a27321735371a62132a0a94061a5a67587a375a3a2732173a073a341403132a0a273a471637153714371703132a0
private theorem box27686_21_gram1224_checked : box27686_21_gram1224.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1222_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1224_run (by decide +kernel)

def box27686_21_gram1222 : Tree 12 := .split 21 0xa27332a0a27332a0a273a34132a0984043a78493a273a3413270984084a787a380a3a073a471a051a341 1 7 (-104969822908417) box27686_21_gram1223 box27686_21_gram1224
private theorem box27686_21_gram1222_checked : box27686_21_gram1222.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1218_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1222_run box27686_21_gram1222_left_eq box27686_21_gram1222_right_eq box27686_21_gram1223_checked box27686_21_gram1224_checked

def box27686_21_gram1218 : Tree 12 := .split 7 0x98a3a341403197a3437170313270 1 10 (150695091889019) box27686_21_gram1219 box27686_21_gram1222
private theorem box27686_21_gram1218_checked : box27686_21_gram1218.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1204_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1218_run box27686_21_gram1218_left_eq box27686_21_gram1218_right_eq box27686_21_gram1219_checked box27686_21_gram1222_checked

def box27686_21_gram1204 : Tree 12 := .split 6 0xa940a051a341507375a1a471 3 7 (29869923550216) box27686_21_gram1205 box27686_21_gram1218
private theorem box27686_21_gram1204_checked : box27686_21_gram1204.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1194_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1204_run box27686_21_gram1204_left_eq box27686_21_gram1204_right_eq box27686_21_gram1205_checked box27686_21_gram1218_checked

def box27686_21_gram1194 : Tree 12 := .split 6 0x43714351a941a47154717031 1 10 (139263774643868) box27686_21_gram1195 box27686_21_gram1204
theorem box27686_21_gram1194_checked : box27686_21_gram1194.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1193_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1194_run box27686_21_gram1194_left_eq box27686_21_gram1194_right_eq box27686_21_gram1195_checked box27686_21_gram1204_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
