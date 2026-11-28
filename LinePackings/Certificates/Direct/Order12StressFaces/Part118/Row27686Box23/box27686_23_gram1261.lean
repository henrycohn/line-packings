module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box23.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box23.Bounds

/-! # Gram checks for row 27686 on coherence interval 23

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_23_gram1261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1260_left.bind (run row27686Orientation.signs 2 0x32107031))).map Grid.toRows)
private def box27686_23_gram1261_run0 : Option (Grid 12) := box27686_23_gram1261_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1261_run0_eq : (box27686_23_gram1260_left.bind (run row27686Orientation.signs 2 0x32107031)) = box27686_23_gram1261_run0 := by decide +kernel

private theorem box27686_23_gram1261_run : box27686_23_gram1260_left.bind (run row27686Orientation.signs 2 0x32107031) = box27686_23_gram1261_run0 :=
  box27686_23_gram1261_run0_eq

private def box27686_23_gram1261_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1261_run0 0 0 1 10 (94359057447178) false).map Grid.toRows)
private def box27686_23_gram1261_left : Option (Grid 12) := box27686_23_gram1261_leftRows.map Grid.ofRows
private theorem box27686_23_gram1261_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1261_run0 0 0 1 10 (94359057447178) false = box27686_23_gram1261_left := by decide +kernel

private def box27686_23_gram1261_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1261_run0 0 0 1 10 (94359057447178) true).map Grid.toRows)
private def box27686_23_gram1261_right : Option (Grid 12) := box27686_23_gram1261_rightRows.map Grid.ofRows
private theorem box27686_23_gram1261_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1261_run0 0 0 1 10 (94359057447178) true = box27686_23_gram1261_right := by decide +kernel

private theorem box27686_23_gram1262_run : box27686_23_gram1261_left.bind (run row27686Orientation.signs 0 0x0) = box27686_23_gram1261_left :=
  run_from_zero row27686Orientation.signs 0 box27686_23_gram1261_left

private def box27686_23_gram1262_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1261_left 0 0 3 7 (101695526944653) false).map Grid.toRows)
private def box27686_23_gram1262_left : Option (Grid 12) := box27686_23_gram1262_leftRows.map Grid.ofRows
private theorem box27686_23_gram1262_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1261_left 0 0 3 7 (101695526944653) false = box27686_23_gram1262_left := by decide +kernel

private def box27686_23_gram1262_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1261_left 0 0 3 7 (101695526944653) true).map Grid.toRows)
private def box27686_23_gram1262_right : Option (Grid 12) := box27686_23_gram1262_rightRows.map Grid.ofRows
private theorem box27686_23_gram1262_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1261_left 0 0 3 7 (101695526944653) true = box27686_23_gram1262_right := by decide +kernel

private def box27686_23_gram1263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1262_left.bind (run row27686Orientation.signs 17 0x9174978391839173817387a1873181939180917497839830807387a187a3a3717031))).map Grid.toRows)
private def box27686_23_gram1263_run0 : Option (Grid 12) := box27686_23_gram1263_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1263_run0_eq : (box27686_23_gram1262_left.bind (run row27686Orientation.signs 17 0x9174978391839173817387a1873181939180917497839830807387a187a3a3717031)) = box27686_23_gram1263_run0 := by decide +kernel

private theorem box27686_23_gram1263_run : box27686_23_gram1262_left.bind (run row27686Orientation.signs 17 0x9174978391839173817387a1873181939180917497839830807387a187a3a3717031) = box27686_23_gram1263_run0 :=
  box27686_23_gram1263_run0_eq

def box27686_23_gram1263 : Tree 12 := .close 17 0x9174978391839173817387a1873181939180917497839830807387a187a3a3717031
private theorem box27686_23_gram1263_checked : box27686_23_gram1263.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1262_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1263_run (by decide +kernel)

private def box27686_23_gram1264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1262_right.bind (run row27686Orientation.signs 25 0x87a1873181939174978398308173807387a187a282a1a2712130827332102130321021303210a27391732173a37132718731))).map Grid.toRows)
private def box27686_23_gram1264_run0 : Option (Grid 12) := box27686_23_gram1264_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1264_run0_eq : (box27686_23_gram1262_right.bind (run row27686Orientation.signs 25 0x87a1873181939174978398308173807387a187a282a1a2712130827332102130321021303210a27391732173a37132718731)) = box27686_23_gram1264_run0 := by decide +kernel

private theorem box27686_23_gram1264_run : box27686_23_gram1262_right.bind (run row27686Orientation.signs 25 0x87a1873181939174978398308173807387a187a282a1a2712130827332102130321021303210a27391732173a37132718731) = box27686_23_gram1264_run0 :=
  box27686_23_gram1264_run0_eq

def box27686_23_gram1264 : Tree 12 := .close 25 0x87a1873181939174978398308173807387a187a282a1a2712130827332102130321021303210a27391732173a37132718731
private theorem box27686_23_gram1264_checked : box27686_23_gram1264.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1262_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1264_run (by decide +kernel)

def box27686_23_gram1262 : Tree 12 := .split 0 0x0 3 7 (101695526944653) box27686_23_gram1263 box27686_23_gram1264
private theorem box27686_23_gram1262_checked : box27686_23_gram1262.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1261_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1262_run box27686_23_gram1262_left_eq box27686_23_gram1262_right_eq box27686_23_gram1263_checked box27686_23_gram1264_checked

private def box27686_23_gram1265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1261_right.bind (run row27686Orientation.signs 4 0xa051507375a1a471))).map Grid.toRows)
private def box27686_23_gram1265_run0 : Option (Grid 12) := box27686_23_gram1265_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1265_run0_eq : (box27686_23_gram1261_right.bind (run row27686Orientation.signs 4 0xa051507375a1a471)) = box27686_23_gram1265_run0 := by decide +kernel

private theorem box27686_23_gram1265_run : box27686_23_gram1261_right.bind (run row27686Orientation.signs 4 0xa051507375a1a471) = box27686_23_gram1265_run0 :=
  box27686_23_gram1265_run0_eq

private def box27686_23_gram1265_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1265_run0 0 0 3 7 (101695526944653) false).map Grid.toRows)
private def box27686_23_gram1265_left : Option (Grid 12) := box27686_23_gram1265_leftRows.map Grid.ofRows
private theorem box27686_23_gram1265_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1265_run0 0 0 3 7 (101695526944653) false = box27686_23_gram1265_left := by decide +kernel

private def box27686_23_gram1265_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1265_run0 0 0 3 7 (101695526944653) true).map Grid.toRows)
private def box27686_23_gram1265_right : Option (Grid 12) := box27686_23_gram1265_rightRows.map Grid.ofRows
private theorem box27686_23_gram1265_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1265_run0 0 0 3 7 (101695526944653) true = box27686_23_gram1265_right := by decide +kernel

private def box27686_23_gram1266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1265_left.bind (run row27686Orientation.signs 3 0xa94143a7a371))).map Grid.toRows)
private def box27686_23_gram1266_run0 : Option (Grid 12) := box27686_23_gram1266_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1266_run0_eq : (box27686_23_gram1265_left.bind (run row27686Orientation.signs 3 0xa94143a7a371)) = box27686_23_gram1266_run0 := by decide +kernel

private theorem box27686_23_gram1266_run : box27686_23_gram1265_left.bind (run row27686Orientation.signs 3 0xa94143a7a371) = box27686_23_gram1266_run0 :=
  box27686_23_gram1266_run0_eq

private def box27686_23_gram1266_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1266_run0 0 0 1 7 (-60200440474821) false).map Grid.toRows)
private def box27686_23_gram1266_left : Option (Grid 12) := box27686_23_gram1266_leftRows.map Grid.ofRows
private theorem box27686_23_gram1266_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1266_run0 0 0 1 7 (-60200440474821) false = box27686_23_gram1266_left := by decide +kernel

private def box27686_23_gram1266_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1266_run0 0 0 1 7 (-60200440474821) true).map Grid.toRows)
private def box27686_23_gram1266_right : Option (Grid 12) := box27686_23_gram1266_rightRows.map Grid.ofRows
private theorem box27686_23_gram1266_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1266_run0 0 0 1 7 (-60200440474821) true = box27686_23_gram1266_right := by decide +kernel

private def box27686_23_gram1267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1266_left.bind (run row27686Orientation.signs 21 0x87a1873181939174978387a1819391739174978387a181939173917497839830807387a187a3a3717031))).map Grid.toRows)
private def box27686_23_gram1267_run0 : Option (Grid 12) := box27686_23_gram1267_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1267_run0_eq : (box27686_23_gram1266_left.bind (run row27686Orientation.signs 21 0x87a1873181939174978387a1819391739174978387a181939173917497839830807387a187a3a3717031)) = box27686_23_gram1267_run0 := by decide +kernel

private theorem box27686_23_gram1267_run : box27686_23_gram1266_left.bind (run row27686Orientation.signs 21 0x87a1873181939174978387a1819391739174978387a181939173917497839830807387a187a3a3717031) = box27686_23_gram1267_run0 :=
  box27686_23_gram1267_run0_eq

def box27686_23_gram1267 : Tree 12 := .close 21 0x87a1873181939174978387a1819391739174978387a181939173917497839830807387a187a3a3717031
private theorem box27686_23_gram1267_checked : box27686_23_gram1267.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1266_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1267_run (by decide +kernel)

private def box27686_23_gram1268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1266_right.bind (run row27686Orientation.signs 16 0x819398a0a980a94098309230807387a14031327087a3a0739143a37143717031))).map Grid.toRows)
private def box27686_23_gram1268_run0 : Option (Grid 12) := box27686_23_gram1268_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1268_run0_eq : (box27686_23_gram1266_right.bind (run row27686Orientation.signs 16 0x819398a0a980a94098309230807387a14031327087a3a0739143a37143717031)) = box27686_23_gram1268_run0 := by decide +kernel

private theorem box27686_23_gram1268_run : box27686_23_gram1266_right.bind (run row27686Orientation.signs 16 0x819398a0a980a94098309230807387a14031327087a3a0739143a37143717031) = box27686_23_gram1268_run0 :=
  box27686_23_gram1268_run0_eq

private def box27686_23_gram1268_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1268_run0 0 0 1 10 (105745263104631) false).map Grid.toRows)
private def box27686_23_gram1268_left : Option (Grid 12) := box27686_23_gram1268_leftRows.map Grid.ofRows
private theorem box27686_23_gram1268_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1268_run0 0 0 1 10 (105745263104631) false = box27686_23_gram1268_left := by decide +kernel

private def box27686_23_gram1268_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1268_run0 0 0 1 10 (105745263104631) true).map Grid.toRows)
private def box27686_23_gram1268_right : Option (Grid 12) := box27686_23_gram1268_rightRows.map Grid.ofRows
private theorem box27686_23_gram1268_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1268_run0 0 0 1 10 (105745263104631) true = box27686_23_gram1268_right := by decide +kernel

private def box27686_23_gram1269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1268_left.bind (run row27686Orientation.signs 32 0x81a771949174817497839183817387a187318490984081938173807387a140818471973190319174978391838173807387a187319840819384a0849091749783807387a1))).map Grid.toRows)
private def box27686_23_gram1269_run0 : Option (Grid 12) := box27686_23_gram1269_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1269_run0_eq : (box27686_23_gram1268_left.bind (run row27686Orientation.signs 32 0x81a771949174817497839183817387a187318490984081938173807387a140818471973190319174978391838173807387a187319840819384a0849091749783807387a1)) = box27686_23_gram1269_run0 := by decide +kernel

private def box27686_23_gram1269_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1269_run0.bind (run row27686Orientation.signs 2 0x81a77194))).map Grid.toRows)
private def box27686_23_gram1269_run32 : Option (Grid 12) := box27686_23_gram1269_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1269_run32_eq : (box27686_23_gram1269_run0.bind (run row27686Orientation.signs 2 0x81a77194)) = box27686_23_gram1269_run32 := by decide +kernel

private theorem box27686_23_gram1269_run : box27686_23_gram1268_left.bind (run row27686Orientation.signs 34 0x81a771949174817497839183817387a187318490984081938173807387a140818471973190319174978391838173807387a187319840819384a0849091749783807387a1) = box27686_23_gram1269_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x81a771949174817497839183817387a187318490984081938173807387a140818471973190319174978391838173807387a187319840819384a0849091749783807387a1 box27686_23_gram1269_run0_eq (box27686_23_gram1269_run32_eq)

def box27686_23_gram1269 : Tree 12 := .close 34 0x81a771949174817497839183817387a187318490984081938173807387a140818471973190319174978391838173807387a187319840819384a0849091749783807387a1
private theorem box27686_23_gram1269_checked : box27686_23_gram1269.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1268_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1269_run (by decide +kernel)

private def box27686_23_gram1270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1268_right.bind (run row27686Orientation.signs 3 0x75a1a471a051))).map Grid.toRows)
private def box27686_23_gram1270_run0 : Option (Grid 12) := box27686_23_gram1270_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1270_run0_eq : (box27686_23_gram1268_right.bind (run row27686Orientation.signs 3 0x75a1a471a051)) = box27686_23_gram1270_run0 := by decide +kernel

private theorem box27686_23_gram1270_run : box27686_23_gram1268_right.bind (run row27686Orientation.signs 3 0x75a1a471a051) = box27686_23_gram1270_run0 :=
  box27686_23_gram1270_run0_eq

private def box27686_23_gram1270_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1270_run0 0 0 3 7 (95777438773705) false).map Grid.toRows)
private def box27686_23_gram1270_left : Option (Grid 12) := box27686_23_gram1270_leftRows.map Grid.ofRows
private theorem box27686_23_gram1270_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1270_run0 0 0 3 7 (95777438773705) false = box27686_23_gram1270_left := by decide +kernel

private def box27686_23_gram1270_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1270_run0 0 0 3 7 (95777438773705) true).map Grid.toRows)
private def box27686_23_gram1270_right : Option (Grid 12) := box27686_23_gram1270_rightRows.map Grid.ofRows
private theorem box27686_23_gram1270_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1270_run0 0 0 3 7 (95777438773705) true = box27686_23_gram1270_right := by decide +kernel

private def box27686_23_gram1271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1270_left.bind (run row27686Orientation.signs 32 0x52b6b28182718731b198b597b297b19791748193978382739173817387a1b7819571973187319840b184917481939783b18391738173807387a1903184a092a08490b39891748193978391738173807387a1903198409174b7938193978387a184a0b39891748193978387a1917481939783a2735273217380739843914387a1403184a03270a94043a784938193a983a07380739143a072a371537143717031))).map Grid.toRows)
private def box27686_23_gram1271_run0 : Option (Grid 12) := box27686_23_gram1271_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1271_run0_eq : (box27686_23_gram1270_left.bind (run row27686Orientation.signs 32 0x52b6b28182718731b198b597b297b19791748193978382739173817387a1b7819571973187319840b184917481939783b18391738173807387a1903184a092a08490b39891748193978391738173807387a1903198409174b7938193978387a184a0b39891748193978387a1917481939783a2735273217380739843914387a1403184a03270a94043a784938193a983a07380739143a072a371537143717031)) = box27686_23_gram1271_run0 := by decide +kernel

private def box27686_23_gram1271_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1271_run0.bind (run row27686Orientation.signs 32 0x52b6b28182718731b198b597b297b19791748193978382739173817387a1b7819571973187319840b184917481939783b18391738173807387a1903184a092a08490b39891748193978391738173807387a1903198409174b7938193978387a1))).map Grid.toRows)
private def box27686_23_gram1271_run32 : Option (Grid 12) := box27686_23_gram1271_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1271_run32_eq : (box27686_23_gram1271_run0.bind (run row27686Orientation.signs 32 0x52b6b28182718731b198b597b297b19791748193978382739173817387a1b7819571973187319840b184917481939783b18391738173807387a1903184a092a08490b39891748193978391738173807387a1903198409174b7938193978387a1)) = box27686_23_gram1271_run32 := by decide +kernel

private def box27686_23_gram1271_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1271_run32.bind (run row27686Orientation.signs 16 0x52b6b28182718731b198b597b297b19791748193978382739173817387a1b781))).map Grid.toRows)
private def box27686_23_gram1271_run64 : Option (Grid 12) := box27686_23_gram1271_run64Rows.map Grid.ofRows
private theorem box27686_23_gram1271_run64_eq : (box27686_23_gram1271_run32.bind (run row27686Orientation.signs 16 0x52b6b28182718731b198b597b297b19791748193978382739173817387a1b781)) = box27686_23_gram1271_run64 := by decide +kernel

private theorem box27686_23_gram1271_run : box27686_23_gram1270_left.bind (run row27686Orientation.signs 80 0x52b6b28182718731b198b597b297b19791748193978382739173817387a1b7819571973187319840b184917481939783b18391738173807387a1903184a092a08490b39891748193978391738173807387a1903198409174b7938193978387a184a0b39891748193978387a1917481939783a2735273217380739843914387a1403184a03270a94043a784938193a983a07380739143a072a371537143717031) = box27686_23_gram1271_run64 :=
  run_from_eq row27686Orientation.signs 32 48 0x52b6b28182718731b198b597b297b19791748193978382739173817387a1b7819571973187319840b184917481939783b18391738173807387a1903184a092a08490b39891748193978391738173807387a1903198409174b7938193978387a184a0b39891748193978387a1917481939783a2735273217380739843914387a1403184a03270a94043a784938193a983a07380739143a072a371537143717031 box27686_23_gram1271_run0_eq (run_from_eq row27686Orientation.signs 32 16 0x52b6b28182718731b198b597b297b19791748193978382739173817387a1b7819571973187319840b184917481939783b18391738173807387a1903184a092a08490b39891748193978391738173807387a1903198409174b7938193978387a1 box27686_23_gram1271_run32_eq (box27686_23_gram1271_run64_eq))

def box27686_23_gram1271 : Tree 12 := .close 80 0x52b6b28182718731b198b597b297b19791748193978382739173817387a1b7819571973187319840b184917481939783b18391738173807387a1903184a092a08490b39891748193978391738173807387a1903198409174b7938193978387a184a0b39891748193978387a1917481939783a2735273217380739843914387a1403184a03270a94043a784938193a983a07380739143a072a371537143717031
private theorem box27686_23_gram1271_checked : box27686_23_gram1271.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1270_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1271_run (by decide +kernel)

private def box27686_23_gram1272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1270_right.bind (run row27686Orientation.signs 32 0x7653637276536372b793b18376536372b3989840819397838073914387a1403184a021a0327043a784938193a2732173a0738073765391436372a3715371437132717031))).map Grid.toRows)
private def box27686_23_gram1272_run0 : Option (Grid 12) := box27686_23_gram1272_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1272_run0_eq : (box27686_23_gram1270_right.bind (run row27686Orientation.signs 32 0x7653637276536372b793b18376536372b3989840819397838073914387a1403184a021a0327043a784938193a2732173a0738073765391436372a3715371437132717031)) = box27686_23_gram1272_run0 := by decide +kernel

private def box27686_23_gram1272_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1272_run0.bind (run row27686Orientation.signs 2 0x76536372))).map Grid.toRows)
private def box27686_23_gram1272_run32 : Option (Grid 12) := box27686_23_gram1272_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1272_run32_eq : (box27686_23_gram1272_run0.bind (run row27686Orientation.signs 2 0x76536372)) = box27686_23_gram1272_run32 := by decide +kernel

private theorem box27686_23_gram1272_run : box27686_23_gram1270_right.bind (run row27686Orientation.signs 34 0x7653637276536372b793b18376536372b3989840819397838073914387a1403184a021a0327043a784938193a2732173a0738073765391436372a3715371437132717031) = box27686_23_gram1272_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x7653637276536372b793b18376536372b3989840819397838073914387a1403184a021a0327043a784938193a2732173a0738073765391436372a3715371437132717031 box27686_23_gram1272_run0_eq (box27686_23_gram1272_run32_eq)

private def box27686_23_gram1272_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1272_run32 0 0 1 7 (-54507337646095) false).map Grid.toRows)
private def box27686_23_gram1272_left : Option (Grid 12) := box27686_23_gram1272_leftRows.map Grid.ofRows
private theorem box27686_23_gram1272_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1272_run32 0 0 1 7 (-54507337646095) false = box27686_23_gram1272_left := by decide +kernel

private def box27686_23_gram1272_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1272_run32 0 0 1 7 (-54507337646095) true).map Grid.toRows)
private def box27686_23_gram1272_right : Option (Grid 12) := box27686_23_gram1272_rightRows.map Grid.ofRows
private theorem box27686_23_gram1272_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1272_run32 0 0 1 7 (-54507337646095) true = box27686_23_gram1272_right := by decide +kernel

private def box27686_23_gram1273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1272_left.bind (run row27686Orientation.signs 32 0x86b996b89675867595749783867385739843763287a185a19571857154715371974184a0327081938173a073807376539143637287a175a1a471a371637153714371327187317031))).map Grid.toRows)
private def box27686_23_gram1273_run0 : Option (Grid 12) := box27686_23_gram1273_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1273_run0_eq : (box27686_23_gram1272_left.bind (run row27686Orientation.signs 32 0x86b996b89675867595749783867385739843763287a185a19571857154715371974184a0327081938173a073807376539143637287a175a1a471a371637153714371327187317031)) = box27686_23_gram1273_run0 := by decide +kernel

private def box27686_23_gram1273_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1273_run0.bind (run row27686Orientation.signs 4 0x86b996b896758675))).map Grid.toRows)
private def box27686_23_gram1273_run32 : Option (Grid 12) := box27686_23_gram1273_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1273_run32_eq : (box27686_23_gram1273_run0.bind (run row27686Orientation.signs 4 0x86b996b896758675)) = box27686_23_gram1273_run32 := by decide +kernel

private theorem box27686_23_gram1273_run : box27686_23_gram1272_left.bind (run row27686Orientation.signs 36 0x86b996b89675867595749783867385739843763287a185a19571857154715371974184a0327081938173a073807376539143637287a175a1a471a371637153714371327187317031) = box27686_23_gram1273_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x86b996b89675867595749783867385739843763287a185a19571857154715371974184a0327081938173a073807376539143637287a175a1a471a371637153714371327187317031 box27686_23_gram1273_run0_eq (box27686_23_gram1273_run32_eq)

def box27686_23_gram1273 : Tree 12 := .close 36 0x86b996b89675867595749783867385739843763287a185a19571857154715371974184a0327081938173a073807376539143637287a175a1a471a371637153714371327187317031
private theorem box27686_23_gram1273_checked : box27686_23_gram1273.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1272_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1273_run (by decide +kernel)

private def box27686_23_gram1274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1272_right.bind (run row27686Orientation.signs 32 0x21b66175b2817621b198b19782738173217398439143b79276929672615287a1b7819731873184a092a082a021a03270a94043a787a3b1938193a9835273a07391439043a07275a1a471a3714371a2717031))).map Grid.toRows)
private def box27686_23_gram1274_run0 : Option (Grid 12) := box27686_23_gram1274_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1274_run0_eq : (box27686_23_gram1272_right.bind (run row27686Orientation.signs 32 0x21b66175b2817621b198b19782738173217398439143b79276929672615287a1b7819731873184a092a082a021a03270a94043a787a3b1938193a9835273a07391439043a07275a1a471a3714371a2717031)) = box27686_23_gram1274_run0 := by decide +kernel

private def box27686_23_gram1274_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1274_run0.bind (run row27686Orientation.signs 9 0x21b66175b2817621b198b197827381732173))).map Grid.toRows)
private def box27686_23_gram1274_run32 : Option (Grid 12) := box27686_23_gram1274_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1274_run32_eq : (box27686_23_gram1274_run0.bind (run row27686Orientation.signs 9 0x21b66175b2817621b198b197827381732173)) = box27686_23_gram1274_run32 := by decide +kernel

private theorem box27686_23_gram1274_run : box27686_23_gram1272_right.bind (run row27686Orientation.signs 41 0x21b66175b2817621b198b19782738173217398439143b79276929672615287a1b7819731873184a092a082a021a03270a94043a787a3b1938193a9835273a07391439043a07275a1a471a3714371a2717031) = box27686_23_gram1274_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x21b66175b2817621b198b19782738173217398439143b79276929672615287a1b7819731873184a092a082a021a03270a94043a787a3b1938193a9835273a07391439043a07275a1a471a3714371a2717031 box27686_23_gram1274_run0_eq (box27686_23_gram1274_run32_eq)

def box27686_23_gram1274 : Tree 12 := .close 41 0x21b66175b2817621b198b19782738173217398439143b79276929672615287a1b7819731873184a092a082a021a03270a94043a787a3b1938193a9835273a07391439043a07275a1a471a3714371a2717031
private theorem box27686_23_gram1274_checked : box27686_23_gram1274.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1272_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1274_run (by decide +kernel)

def box27686_23_gram1272 : Tree 12 := .split 34 0x7653637276536372b793b18376536372b3989840819397838073914387a1403184a021a0327043a784938193a2732173a0738073765391436372a3715371437132717031 1 7 (-54507337646095) box27686_23_gram1273 box27686_23_gram1274
private theorem box27686_23_gram1272_checked : box27686_23_gram1272.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1270_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1272_run box27686_23_gram1272_left_eq box27686_23_gram1272_right_eq box27686_23_gram1273_checked box27686_23_gram1274_checked

def box27686_23_gram1270 : Tree 12 := .split 3 0x75a1a471a051 3 7 (95777438773705) box27686_23_gram1271 box27686_23_gram1272
private theorem box27686_23_gram1270_checked : box27686_23_gram1270.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1268_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1270_run box27686_23_gram1270_left_eq box27686_23_gram1270_right_eq box27686_23_gram1271_checked box27686_23_gram1272_checked

def box27686_23_gram1268 : Tree 12 := .split 16 0x819398a0a980a94098309230807387a14031327087a3a0739143a37143717031 1 10 (105745263104631) box27686_23_gram1269 box27686_23_gram1270
private theorem box27686_23_gram1268_checked : box27686_23_gram1268.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1266_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1268_run box27686_23_gram1268_left_eq box27686_23_gram1268_right_eq box27686_23_gram1269_checked box27686_23_gram1270_checked

def box27686_23_gram1266 : Tree 12 := .split 3 0xa94143a7a371 1 7 (-60200440474821) box27686_23_gram1267 box27686_23_gram1268
private theorem box27686_23_gram1266_checked : box27686_23_gram1266.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1265_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1266_run box27686_23_gram1266_left_eq box27686_23_gram1266_right_eq box27686_23_gram1267_checked box27686_23_gram1268_checked

private def box27686_23_gram1275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1265_right.bind (run row27686Orientation.signs 3 0xa273a3713271))).map Grid.toRows)
private def box27686_23_gram1275_run0 : Option (Grid 12) := box27686_23_gram1275_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1275_run0_eq : (box27686_23_gram1265_right.bind (run row27686Orientation.signs 3 0xa273a3713271)) = box27686_23_gram1275_run0 := by decide +kernel

private theorem box27686_23_gram1275_run : box27686_23_gram1265_right.bind (run row27686Orientation.signs 3 0xa273a3713271) = box27686_23_gram1275_run0 :=
  box27686_23_gram1275_run0_eq

private def box27686_23_gram1275_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1275_run0 0 0 1 7 (-60200440474821) false).map Grid.toRows)
private def box27686_23_gram1275_left : Option (Grid 12) := box27686_23_gram1275_leftRows.map Grid.ofRows
private theorem box27686_23_gram1275_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1275_run0 0 0 1 7 (-60200440474821) false = box27686_23_gram1275_left := by decide +kernel

private def box27686_23_gram1275_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1275_run0 0 0 1 7 (-60200440474821) true).map Grid.toRows)
private def box27686_23_gram1275_right : Option (Grid 12) := box27686_23_gram1275_rightRows.map Grid.ofRows
private theorem box27686_23_gram1275_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1275_run0 0 0 1 7 (-60200440474821) true = box27686_23_gram1275_right := by decide +kernel

private def box27686_23_gram1276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1275_left.bind (run row27686Orientation.signs 32 0x8490a480984021306320321091734081602184a08490408184a084909840213032108173807387a187a084a08490984021303210804384a080439541403184a0213084a7a07380735073a4715471a371537143713271873175317031))).map Grid.toRows)
private def box27686_23_gram1276_run0 : Option (Grid 12) := box27686_23_gram1276_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1276_run0_eq : (box27686_23_gram1275_left.bind (run row27686Orientation.signs 32 0x8490a480984021306320321091734081602184a08490408184a084909840213032108173807387a187a084a08490984021303210804384a080439541403184a0213084a7a07380735073a4715471a371537143713271873175317031)) = box27686_23_gram1276_run0 := by decide +kernel

private def box27686_23_gram1276_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1276_run0.bind (run row27686Orientation.signs 14 0x8490a480984021306320321091734081602184a08490408184a08490))).map Grid.toRows)
private def box27686_23_gram1276_run32 : Option (Grid 12) := box27686_23_gram1276_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1276_run32_eq : (box27686_23_gram1276_run0.bind (run row27686Orientation.signs 14 0x8490a480984021306320321091734081602184a08490408184a08490)) = box27686_23_gram1276_run32 := by decide +kernel

private theorem box27686_23_gram1276_run : box27686_23_gram1275_left.bind (run row27686Orientation.signs 46 0x8490a480984021306320321091734081602184a08490408184a084909840213032108173807387a187a084a08490984021303210804384a080439541403184a0213084a7a07380735073a4715471a371537143713271873175317031) = box27686_23_gram1276_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x8490a480984021306320321091734081602184a08490408184a084909840213032108173807387a187a084a08490984021303210804384a080439541403184a0213084a7a07380735073a4715471a371537143713271873175317031 box27686_23_gram1276_run0_eq (box27686_23_gram1276_run32_eq)

private def box27686_23_gram1276_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1276_run32 0 0 1 10 (105745263104631) false).map Grid.toRows)
private def box27686_23_gram1276_left : Option (Grid 12) := box27686_23_gram1276_leftRows.map Grid.ofRows
private theorem box27686_23_gram1276_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1276_run32 0 0 1 10 (105745263104631) false = box27686_23_gram1276_left := by decide +kernel

private def box27686_23_gram1276_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1276_run32 0 0 1 10 (105745263104631) true).map Grid.toRows)
private def box27686_23_gram1276_right : Option (Grid 12) := box27686_23_gram1276_rightRows.map Grid.ofRows
private theorem box27686_23_gram1276_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1276_run32 0 0 1 10 (105745263104631) true = box27686_23_gram1276_right := by decide +kernel

private def box27686_23_gram1277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1276_left.bind (run row27686Orientation.signs 9 0xa81080a4a08481748173807387a1a471a051))).map Grid.toRows)
private def box27686_23_gram1277_run0 : Option (Grid 12) := box27686_23_gram1277_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1277_run0_eq : (box27686_23_gram1276_left.bind (run row27686Orientation.signs 9 0xa81080a4a08481748173807387a1a471a051)) = box27686_23_gram1277_run0 := by decide +kernel

private theorem box27686_23_gram1277_run : box27686_23_gram1276_left.bind (run row27686Orientation.signs 9 0xa81080a4a08481748173807387a1a471a051) = box27686_23_gram1277_run0 :=
  box27686_23_gram1277_run0_eq

def box27686_23_gram1277 : Tree 12 := .close 9 0xa81080a4a08481748173807387a1a471a051
private theorem box27686_23_gram1277_checked : box27686_23_gram1277.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1276_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1277_run (by decide +kernel)

private def box27686_23_gram1278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1276_right.bind (run row27686Orientation.signs 27 0x862182a086b996b896758675617597838573a073957153718621762182a0954076536352615287a175a154a152a1a471a371a271a051))).map Grid.toRows)
private def box27686_23_gram1278_run0 : Option (Grid 12) := box27686_23_gram1278_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1278_run0_eq : (box27686_23_gram1276_right.bind (run row27686Orientation.signs 27 0x862182a086b996b896758675617597838573a073957153718621762182a0954076536352615287a175a154a152a1a471a371a271a051)) = box27686_23_gram1278_run0 := by decide +kernel

private theorem box27686_23_gram1278_run : box27686_23_gram1276_right.bind (run row27686Orientation.signs 27 0x862182a086b996b896758675617597838573a073957153718621762182a0954076536352615287a175a154a152a1a471a371a271a051) = box27686_23_gram1278_run0 :=
  box27686_23_gram1278_run0_eq

def box27686_23_gram1278 : Tree 12 := .close 27 0x862182a086b996b896758675617597838573a073957153718621762182a0954076536352615287a175a154a152a1a471a371a271a051
private theorem box27686_23_gram1278_checked : box27686_23_gram1278.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1276_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1278_run (by decide +kernel)

def box27686_23_gram1276 : Tree 12 := .split 46 0x8490a480984021306320321091734081602184a08490408184a084909840213032108173807387a187a084a08490984021303210804384a080439541403184a0213084a7a07380735073a4715471a371537143713271873175317031 1 10 (105745263104631) box27686_23_gram1277 box27686_23_gram1278
private theorem box27686_23_gram1276_checked : box27686_23_gram1276.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1275_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1276_run box27686_23_gram1276_left_eq box27686_23_gram1276_right_eq box27686_23_gram1277_checked box27686_23_gram1278_checked

private def box27686_23_gram1279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1275_right.bind (run row27686Orientation.signs 14 0x984084908073507387a1403184a787a3a4718471a371437187317031))).map Grid.toRows)
private def box27686_23_gram1279_run0 : Option (Grid 12) := box27686_23_gram1279_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1279_run0_eq : (box27686_23_gram1275_right.bind (run row27686Orientation.signs 14 0x984084908073507387a1403184a787a3a4718471a371437187317031)) = box27686_23_gram1279_run0 := by decide +kernel

private theorem box27686_23_gram1279_run : box27686_23_gram1275_right.bind (run row27686Orientation.signs 14 0x984084908073507387a1403184a787a3a4718471a371437187317031) = box27686_23_gram1279_run0 :=
  box27686_23_gram1279_run0_eq

private def box27686_23_gram1279_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1279_run0 0 0 1 10 (105745263104631) false).map Grid.toRows)
private def box27686_23_gram1279_left : Option (Grid 12) := box27686_23_gram1279_leftRows.map Grid.ofRows
private theorem box27686_23_gram1279_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1279_run0 0 0 1 10 (105745263104631) false = box27686_23_gram1279_left := by decide +kernel

private def box27686_23_gram1279_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1279_run0 0 0 1 10 (105745263104631) true).map Grid.toRows)
private def box27686_23_gram1279_right : Option (Grid 12) := box27686_23_gram1279_rightRows.map Grid.ofRows
private theorem box27686_23_gram1279_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1279_run0 0 0 1 10 (105745263104631) true = box27686_23_gram1279_right := by decide +kernel

private def box27686_23_gram1280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1279_left.bind (run row27686Orientation.signs 32 0xb562b281b57182715271b7212180b19882a7b19752b6917481939783918382738173807387a1b781b28182719731873121a032709840b19882a7b597b1979174819397839173817387a1b781a081708140819571a27197318731903184a08490984021309174b793b19381939783b18391838173807387a1a081408184a0b398917481939783917381738073984387a1408184a08490917497838173a073807387a175a1a471a371a051))).map Grid.toRows)
private def box27686_23_gram1280_run0 : Option (Grid 12) := box27686_23_gram1280_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1280_run0_eq : (box27686_23_gram1279_left.bind (run row27686Orientation.signs 32 0xb562b281b57182715271b7212180b19882a7b19752b6917481939783918382738173807387a1b781b28182719731873121a032709840b19882a7b597b1979174819397839173817387a1b781a081708140819571a27197318731903184a08490984021309174b793b19381939783b18391838173807387a1a081408184a0b398917481939783917381738073984387a1408184a08490917497838173a073807387a175a1a471a371a051)) = box27686_23_gram1280_run0 := by decide +kernel

private def box27686_23_gram1280_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1280_run0.bind (run row27686Orientation.signs 32 0xb562b281b57182715271b7212180b19882a7b19752b6917481939783918382738173807387a1b781b28182719731873121a032709840b19882a7b597b1979174819397839173817387a1b781a081708140819571a27197318731903184a08490984021309174b793b193))).map Grid.toRows)
private def box27686_23_gram1280_run32 : Option (Grid 12) := box27686_23_gram1280_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1280_run32_eq : (box27686_23_gram1280_run0.bind (run row27686Orientation.signs 32 0xb562b281b57182715271b7212180b19882a7b19752b6917481939783918382738173807387a1b781b28182719731873121a032709840b19882a7b597b1979174819397839173817387a1b781a081708140819571a27197318731903184a08490984021309174b793b193)) = box27686_23_gram1280_run32 := by decide +kernel

private def box27686_23_gram1280_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1280_run32.bind (run row27686Orientation.signs 21 0xb562b281b57182715271b7212180b19882a7b19752b6917481939783918382738173807387a1b781b281))).map Grid.toRows)
private def box27686_23_gram1280_run64 : Option (Grid 12) := box27686_23_gram1280_run64Rows.map Grid.ofRows
private theorem box27686_23_gram1280_run64_eq : (box27686_23_gram1280_run32.bind (run row27686Orientation.signs 21 0xb562b281b57182715271b7212180b19882a7b19752b6917481939783918382738173807387a1b781b281)) = box27686_23_gram1280_run64 := by decide +kernel

private theorem box27686_23_gram1280_run : box27686_23_gram1279_left.bind (run row27686Orientation.signs 85 0xb562b281b57182715271b7212180b19882a7b19752b6917481939783918382738173807387a1b781b28182719731873121a032709840b19882a7b597b1979174819397839173817387a1b781a081708140819571a27197318731903184a08490984021309174b793b19381939783b18391838173807387a1a081408184a0b398917481939783917381738073984387a1408184a08490917497838173a073807387a175a1a471a371a051) = box27686_23_gram1280_run64 :=
  run_from_eq row27686Orientation.signs 32 53 0xb562b281b57182715271b7212180b19882a7b19752b6917481939783918382738173807387a1b781b28182719731873121a032709840b19882a7b597b1979174819397839173817387a1b781a081708140819571a27197318731903184a08490984021309174b793b19381939783b18391838173807387a1a081408184a0b398917481939783917381738073984387a1408184a08490917497838173a073807387a175a1a471a371a051 box27686_23_gram1280_run0_eq (run_from_eq row27686Orientation.signs 32 21 0xb562b281b57182715271b7212180b19882a7b19752b6917481939783918382738173807387a1b781b28182719731873121a032709840b19882a7b597b1979174819397839173817387a1b781a081708140819571a27197318731903184a08490984021309174b793b193 box27686_23_gram1280_run32_eq (box27686_23_gram1280_run64_eq))

def box27686_23_gram1280 : Tree 12 := .close 85 0xb562b281b57182715271b7212180b19882a7b19752b6917481939783918382738173807387a1b781b28182719731873121a032709840b19882a7b597b1979174819397839173817387a1b781a081708140819571a27197318731903184a08490984021309174b793b19381939783b18391838173807387a1a081408184a0b398917481939783917381738073984387a1408184a08490917497838173a073807387a175a1a471a371a051
private theorem box27686_23_gram1280_checked : box27686_23_gram1280.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1279_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1280_run (by decide +kernel)

private def box27686_23_gram1281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1279_right.bind (run row27686Orientation.signs 7 0x3270705187a175a154a1a471a051))).map Grid.toRows)
private def box27686_23_gram1281_run0 : Option (Grid 12) := box27686_23_gram1281_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1281_run0_eq : (box27686_23_gram1279_right.bind (run row27686Orientation.signs 7 0x3270705187a175a154a1a471a051)) = box27686_23_gram1281_run0 := by decide +kernel

private theorem box27686_23_gram1281_run : box27686_23_gram1279_right.bind (run row27686Orientation.signs 7 0x3270705187a175a154a1a471a051) = box27686_23_gram1281_run0 :=
  box27686_23_gram1281_run0_eq

private def box27686_23_gram1281_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1281_run0 0 0 3 7 (107613615115600) false).map Grid.toRows)
private def box27686_23_gram1281_left : Option (Grid 12) := box27686_23_gram1281_leftRows.map Grid.ofRows
private theorem box27686_23_gram1281_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1281_run0 0 0 3 7 (107613615115600) false = box27686_23_gram1281_left := by decide +kernel

private def box27686_23_gram1281_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1281_run0 0 0 3 7 (107613615115600) true).map Grid.toRows)
private def box27686_23_gram1281_right : Option (Grid 12) := box27686_23_gram1281_rightRows.map Grid.ofRows
private theorem box27686_23_gram1281_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1281_run0 0 0 3 7 (107613615115600) true = box27686_23_gram1281_right := by decide +kernel

private def box27686_23_gram1282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1281_left.bind (run row27686Orientation.signs 27 0x7653b398b793b183637284a09840978380737653637287a1b39884938193984391435031403184a0327043a7a0738073a37153717031))).map Grid.toRows)
private def box27686_23_gram1282_run0 : Option (Grid 12) := box27686_23_gram1282_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1282_run0_eq : (box27686_23_gram1281_left.bind (run row27686Orientation.signs 27 0x7653b398b793b183637284a09840978380737653637287a1b39884938193984391435031403184a0327043a7a0738073a37153717031)) = box27686_23_gram1282_run0 := by decide +kernel

private theorem box27686_23_gram1282_run : box27686_23_gram1281_left.bind (run row27686Orientation.signs 27 0x7653b398b793b183637284a09840978380737653637287a1b39884938193984391435031403184a0327043a7a0738073a37153717031) = box27686_23_gram1282_run0 :=
  box27686_23_gram1282_run0_eq

private def box27686_23_gram1282_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1282_run0 0 0 1 7 (-54507337646095) false).map Grid.toRows)
private def box27686_23_gram1282_left : Option (Grid 12) := box27686_23_gram1282_leftRows.map Grid.ofRows
private theorem box27686_23_gram1282_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1282_run0 0 0 1 7 (-54507337646095) false = box27686_23_gram1282_left := by decide +kernel

private def box27686_23_gram1282_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1282_run0 0 0 1 7 (-54507337646095) true).map Grid.toRows)
private def box27686_23_gram1282_right : Option (Grid 12) := box27686_23_gram1282_rightRows.map Grid.ofRows
private theorem box27686_23_gram1282_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1282_run0 0 0 1 7 (-54507337646095) true = box27686_23_gram1282_right := by decide +kernel

private def box27686_23_gram1283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1282_left.bind (run row27686Orientation.signs 32 0x862086b960a996b8967586738273807398436352763287a184a082a03270a940a6758193a9835273a07397537653954391436372607275a19571a4715471a37163715371437132717031))).map Grid.toRows)
private def box27686_23_gram1283_run0 : Option (Grid 12) := box27686_23_gram1283_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1283_run0_eq : (box27686_23_gram1282_left.bind (run row27686Orientation.signs 32 0x862086b960a996b8967586738273807398436352763287a184a082a03270a940a6758193a9835273a07397537653954391436372607275a19571a4715471a37163715371437132717031)) = box27686_23_gram1283_run0 := by decide +kernel

private def box27686_23_gram1283_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1283_run0.bind (run row27686Orientation.signs 5 0x862086b960a996b89675))).map Grid.toRows)
private def box27686_23_gram1283_run32 : Option (Grid 12) := box27686_23_gram1283_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1283_run32_eq : (box27686_23_gram1283_run0.bind (run row27686Orientation.signs 5 0x862086b960a996b89675)) = box27686_23_gram1283_run32 := by decide +kernel

private theorem box27686_23_gram1283_run : box27686_23_gram1282_left.bind (run row27686Orientation.signs 37 0x862086b960a996b8967586738273807398436352763287a184a082a03270a940a6758193a9835273a07397537653954391436372607275a19571a4715471a37163715371437132717031) = box27686_23_gram1283_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x862086b960a996b8967586738273807398436352763287a184a082a03270a940a6758193a9835273a07397537653954391436372607275a19571a4715471a37163715371437132717031 box27686_23_gram1283_run0_eq (box27686_23_gram1283_run32_eq)

def box27686_23_gram1283 : Tree 12 := .close 37 0x862086b960a996b8967586738273807398436352763287a184a082a03270a940a6758193a9835273a07397537653954391436372607275a19571a4715471a37163715371437132717031
private theorem box27686_23_gram1283_checked : box27686_23_gram1283.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1282_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1283_run (by decide +kernel)

private def box27686_23_gram1284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1282_right.bind (run row27686Orientation.signs 32 0x21b66175b28176212130b198b19761a58193978382738173a65398439143635287a1b7819741873184a03270632043a7607587a3b19381935273a073807398439143a072607275a1a471a371537143717031))).map Grid.toRows)
private def box27686_23_gram1284_run0 : Option (Grid 12) := box27686_23_gram1284_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1284_run0_eq : (box27686_23_gram1282_right.bind (run row27686Orientation.signs 32 0x21b66175b28176212130b198b19761a58193978382738173a65398439143635287a1b7819741873184a03270632043a7607587a3b19381935273a073807398439143a072607275a1a471a371537143717031)) = box27686_23_gram1284_run0 := by decide +kernel

private def box27686_23_gram1284_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1284_run0.bind (run row27686Orientation.signs 9 0x21b66175b28176212130b198b19761a58193))).map Grid.toRows)
private def box27686_23_gram1284_run32 : Option (Grid 12) := box27686_23_gram1284_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1284_run32_eq : (box27686_23_gram1284_run0.bind (run row27686Orientation.signs 9 0x21b66175b28176212130b198b19761a58193)) = box27686_23_gram1284_run32 := by decide +kernel

private theorem box27686_23_gram1284_run : box27686_23_gram1282_right.bind (run row27686Orientation.signs 41 0x21b66175b28176212130b198b19761a58193978382738173a65398439143635287a1b7819741873184a03270632043a7607587a3b19381935273a073807398439143a072607275a1a471a371537143717031) = box27686_23_gram1284_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x21b66175b28176212130b198b19761a58193978382738173a65398439143635287a1b7819741873184a03270632043a7607587a3b19381935273a073807398439143a072607275a1a471a371537143717031 box27686_23_gram1284_run0_eq (box27686_23_gram1284_run32_eq)

def box27686_23_gram1284 : Tree 12 := .close 41 0x21b66175b28176212130b198b19761a58193978382738173a65398439143635287a1b7819741873184a03270632043a7607587a3b19381935273a073807398439143a072607275a1a471a371537143717031
private theorem box27686_23_gram1284_checked : box27686_23_gram1284.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1282_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1284_run (by decide +kernel)

def box27686_23_gram1282 : Tree 12 := .split 27 0x7653b398b793b183637284a09840978380737653637287a1b39884938193984391435031403184a0327043a7a0738073a37153717031 1 7 (-54507337646095) box27686_23_gram1283 box27686_23_gram1284
private theorem box27686_23_gram1282_checked : box27686_23_gram1282.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1281_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1282_run box27686_23_gram1282_left_eq box27686_23_gram1282_right_eq box27686_23_gram1283_checked box27686_23_gram1284_checked

private def box27686_23_gram1285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1281_right.bind (run row27686Orientation.signs 32 0x409898b6967597838621762184a082a096b861a58193807387a19571a271a621862182a098402130849381939753765398439543914390436372615252a1a27195415431403184a03270213043a75273a0738073a371537132717031))).map Grid.toRows)
private def box27686_23_gram1285_run0 : Option (Grid 12) := box27686_23_gram1285_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1285_run0_eq : (box27686_23_gram1281_right.bind (run row27686Orientation.signs 32 0x409898b6967597838621762184a082a096b861a58193807387a19571a271a621862182a098402130849381939753765398439543914390436372615252a1a27195415431403184a03270213043a75273a0738073a371537132717031)) = box27686_23_gram1285_run0 := by decide +kernel

private def box27686_23_gram1285_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1285_run0.bind (run row27686Orientation.signs 14 0x409898b6967597838621762184a082a096b861a58193807387a19571))).map Grid.toRows)
private def box27686_23_gram1285_run32 : Option (Grid 12) := box27686_23_gram1285_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1285_run32_eq : (box27686_23_gram1285_run0.bind (run row27686Orientation.signs 14 0x409898b6967597838621762184a082a096b861a58193807387a19571)) = box27686_23_gram1285_run32 := by decide +kernel

private theorem box27686_23_gram1285_run : box27686_23_gram1281_right.bind (run row27686Orientation.signs 46 0x409898b6967597838621762184a082a096b861a58193807387a19571a271a621862182a098402130849381939753765398439543914390436372615252a1a27195415431403184a03270213043a75273a0738073a371537132717031) = box27686_23_gram1285_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x409898b6967597838621762184a082a096b861a58193807387a19571a271a621862182a098402130849381939753765398439543914390436372615252a1a27195415431403184a03270213043a75273a0738073a371537132717031 box27686_23_gram1285_run0_eq (box27686_23_gram1285_run32_eq)

def box27686_23_gram1285 : Tree 12 := .close 46 0x409898b6967597838621762184a082a096b861a58193807387a19571a271a621862182a098402130849381939753765398439543914390436372615252a1a27195415431403184a03270213043a75273a0738073a371537132717031
private theorem box27686_23_gram1285_checked : box27686_23_gram1285.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1281_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1285_run (by decide +kernel)

def box27686_23_gram1281 : Tree 12 := .split 7 0x3270705187a175a154a1a471a051 3 7 (107613615115600) box27686_23_gram1282 box27686_23_gram1285
private theorem box27686_23_gram1281_checked : box27686_23_gram1281.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1279_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1281_run box27686_23_gram1281_left_eq box27686_23_gram1281_right_eq box27686_23_gram1282_checked box27686_23_gram1285_checked

def box27686_23_gram1279 : Tree 12 := .split 14 0x984084908073507387a1403184a787a3a4718471a371437187317031 1 10 (105745263104631) box27686_23_gram1280 box27686_23_gram1281
private theorem box27686_23_gram1279_checked : box27686_23_gram1279.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1275_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1279_run box27686_23_gram1279_left_eq box27686_23_gram1279_right_eq box27686_23_gram1280_checked box27686_23_gram1281_checked

def box27686_23_gram1275 : Tree 12 := .split 3 0xa273a3713271 1 7 (-60200440474821) box27686_23_gram1276 box27686_23_gram1279
private theorem box27686_23_gram1275_checked : box27686_23_gram1275.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1265_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1275_run box27686_23_gram1275_left_eq box27686_23_gram1275_right_eq box27686_23_gram1276_checked box27686_23_gram1279_checked

def box27686_23_gram1265 : Tree 12 := .split 4 0xa051507375a1a471 3 7 (101695526944653) box27686_23_gram1266 box27686_23_gram1275
private theorem box27686_23_gram1265_checked : box27686_23_gram1265.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1261_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1265_run box27686_23_gram1265_left_eq box27686_23_gram1265_right_eq box27686_23_gram1266_checked box27686_23_gram1275_checked

def box27686_23_gram1261 : Tree 12 := .split 2 0x32107031 1 10 (94359057447178) box27686_23_gram1262 box27686_23_gram1265
theorem box27686_23_gram1261_checked : box27686_23_gram1261.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1260_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1261_run box27686_23_gram1261_left_eq box27686_23_gram1261_right_eq box27686_23_gram1262_checked box27686_23_gram1265_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
