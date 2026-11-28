module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box22.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box22.Bounds

/-! # Gram checks for row 27686 on coherence interval 22

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_22_gram1387_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1386_left.bind (run row27686Orientation.signs 10 0x4351a94195415073a47154716371327197317031))).map Grid.toRows)
private def box27686_22_gram1387_run0 : Option (Grid 12) := box27686_22_gram1387_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1387_run0_eq : (box27686_22_gram1386_left.bind (run row27686Orientation.signs 10 0x4351a94195415073a47154716371327197317031)) = box27686_22_gram1387_run0 := by decide +kernel

private theorem box27686_22_gram1387_run : box27686_22_gram1386_left.bind (run row27686Orientation.signs 10 0x4351a94195415073a47154716371327197317031) = box27686_22_gram1387_run0 :=
  box27686_22_gram1387_run0_eq

private def box27686_22_gram1387_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1387_run0 0 0 1 10 (139583736444561) false).map Grid.toRows)
private def box27686_22_gram1387_left : Option (Grid 12) := box27686_22_gram1387_leftRows.map Grid.ofRows
private theorem box27686_22_gram1387_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1387_run0 0 0 1 10 (139583736444561) false = box27686_22_gram1387_left := by decide +kernel

private def box27686_22_gram1387_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1387_run0 0 0 1 10 (139583736444561) true).map Grid.toRows)
private def box27686_22_gram1387_right : Option (Grid 12) := box27686_22_gram1387_rightRows.map Grid.ofRows
private theorem box27686_22_gram1387_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1387_run0 0 0 1 10 (139583736444561) true = box27686_22_gram1387_right := by decide +kernel

private def box27686_22_gram1388_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1387_left.bind (run row27686Orientation.signs 3 0x75a1a471a051))).map Grid.toRows)
private def box27686_22_gram1388_run0 : Option (Grid 12) := box27686_22_gram1388_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1388_run0_eq : (box27686_22_gram1387_left.bind (run row27686Orientation.signs 3 0x75a1a471a051)) = box27686_22_gram1388_run0 := by decide +kernel

private theorem box27686_22_gram1388_run : box27686_22_gram1387_left.bind (run row27686Orientation.signs 3 0x75a1a471a051) = box27686_22_gram1388_run0 :=
  box27686_22_gram1388_run0_eq

private def box27686_22_gram1388_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1388_run0 0 0 3 7 (53975386756422) false).map Grid.toRows)
private def box27686_22_gram1388_left : Option (Grid 12) := box27686_22_gram1388_leftRows.map Grid.ofRows
private theorem box27686_22_gram1388_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1388_run0 0 0 3 7 (53975386756422) false = box27686_22_gram1388_left := by decide +kernel

private def box27686_22_gram1388_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1388_run0 0 0 3 7 (53975386756422) true).map Grid.toRows)
private def box27686_22_gram1388_right : Option (Grid 12) := box27686_22_gram1388_rightRows.map Grid.ofRows
private theorem box27686_22_gram1388_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1388_run0 0 0 3 7 (53975386756422) true = box27686_22_gram1388_right := by decide +kernel

private def box27686_22_gram1389_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1388_left.bind (run row27686Orientation.signs 4 0x87a3a34140314371))).map Grid.toRows)
private def box27686_22_gram1389_run0 : Option (Grid 12) := box27686_22_gram1389_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1389_run0_eq : (box27686_22_gram1388_left.bind (run row27686Orientation.signs 4 0x87a3a34140314371)) = box27686_22_gram1389_run0 := by decide +kernel

private theorem box27686_22_gram1389_run : box27686_22_gram1388_left.bind (run row27686Orientation.signs 4 0x87a3a34140314371) = box27686_22_gram1389_run0 :=
  box27686_22_gram1389_run0_eq

private def box27686_22_gram1389_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1389_run0 0 0 1 7 (-105357406632723) false).map Grid.toRows)
private def box27686_22_gram1389_left : Option (Grid 12) := box27686_22_gram1389_leftRows.map Grid.ofRows
private theorem box27686_22_gram1389_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1389_run0 0 0 1 7 (-105357406632723) false = box27686_22_gram1389_left := by decide +kernel

private def box27686_22_gram1389_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1389_run0 0 0 1 7 (-105357406632723) true).map Grid.toRows)
private def box27686_22_gram1389_right : Option (Grid 12) := box27686_22_gram1389_rightRows.map Grid.ofRows
private theorem box27686_22_gram1389_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1389_run0 0 0 1 7 (-105357406632723) true = box27686_22_gram1389_right := by decide +kernel

private def box27686_22_gram1390_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1389_left.bind (run row27686Orientation.signs 30 0x91a4a194917497a3a983a34198a0a490a940a983a07390739841a341403184a09740843084939173a073807398539543a47154715371437175317031))).map Grid.toRows)
private def box27686_22_gram1390_run0 : Option (Grid 12) := box27686_22_gram1390_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1390_run0_eq : (box27686_22_gram1389_left.bind (run row27686Orientation.signs 30 0x91a4a194917497a3a983a34198a0a490a940a983a07390739841a341403184a09740843084939173a073807398539543a47154715371437175317031)) = box27686_22_gram1390_run0 := by decide +kernel

private theorem box27686_22_gram1390_run : box27686_22_gram1389_left.bind (run row27686Orientation.signs 30 0x91a4a194917497a3a983a34198a0a490a940a983a07390739841a341403184a09740843084939173a073807398539543a47154715371437175317031) = box27686_22_gram1390_run0 :=
  box27686_22_gram1390_run0_eq

def box27686_22_gram1390 : Tree 12 := .close 30 0x91a4a194917497a3a983a34198a0a490a940a983a07390739841a341403184a09740843084939173a073807398539543a47154715371437175317031
private theorem box27686_22_gram1390_checked : box27686_22_gram1390.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1389_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1390_run (by decide +kernel)

private def box27686_22_gram1391_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1389_right.bind (run row27686Orientation.signs 32 0x41a884a781a7a197a487719491748174a983978387a187419740a3988193a983987391739073a940974084a7a084917487938493978398739073807398719740914087a3a073a3414031a47143717031))).map Grid.toRows)
private def box27686_22_gram1391_run0 : Option (Grid 12) := box27686_22_gram1391_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1391_run0_eq : (box27686_22_gram1389_right.bind (run row27686Orientation.signs 32 0x41a884a781a7a197a487719491748174a983978387a187419740a3988193a983987391739073a940974084a7a084917487938493978398739073807398719740914087a3a073a3414031a47143717031)) = box27686_22_gram1391_run0 := by decide +kernel

private def box27686_22_gram1391_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1391_run0.bind (run row27686Orientation.signs 8 0x41a884a781a7a197a487719491748174))).map Grid.toRows)
private def box27686_22_gram1391_run32 : Option (Grid 12) := box27686_22_gram1391_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1391_run32_eq : (box27686_22_gram1391_run0.bind (run row27686Orientation.signs 8 0x41a884a781a7a197a487719491748174)) = box27686_22_gram1391_run32 := by decide +kernel

private theorem box27686_22_gram1391_run : box27686_22_gram1389_right.bind (run row27686Orientation.signs 40 0x41a884a781a7a197a487719491748174a983978387a187419740a3988193a983987391739073a940974084a7a084917487938493978398739073807398719740914087a3a073a3414031a47143717031) = box27686_22_gram1391_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x41a884a781a7a197a487719491748174a983978387a187419740a3988193a983987391739073a940974084a7a084917487938493978398739073807398719740914087a3a073a3414031a47143717031 box27686_22_gram1391_run0_eq (box27686_22_gram1391_run32_eq)

def box27686_22_gram1391 : Tree 12 := .close 40 0x41a884a781a7a197a487719491748174a983978387a187419740a3988193a983987391739073a940974084a7a084917487938493978398739073807398719740914087a3a073a3414031a47143717031
private theorem box27686_22_gram1391_checked : box27686_22_gram1391.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1389_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1391_run (by decide +kernel)

def box27686_22_gram1389 : Tree 12 := .split 4 0x87a3a34140314371 1 7 (-105357406632723) box27686_22_gram1390 box27686_22_gram1391
private theorem box27686_22_gram1389_checked : box27686_22_gram1389.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1388_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1389_run box27686_22_gram1389_left_eq box27686_22_gram1389_right_eq box27686_22_gram1390_checked box27686_22_gram1391_checked

private def box27686_22_gram1392_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1388_right.bind (run row27686Orientation.signs 3 0x403191734371))).map Grid.toRows)
private def box27686_22_gram1392_run0 : Option (Grid 12) := box27686_22_gram1392_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1392_run0_eq : (box27686_22_gram1388_right.bind (run row27686Orientation.signs 3 0x403191734371)) = box27686_22_gram1392_run0 := by decide +kernel

private theorem box27686_22_gram1392_run : box27686_22_gram1388_right.bind (run row27686Orientation.signs 3 0x403191734371) = box27686_22_gram1392_run0 :=
  box27686_22_gram1392_run0_eq

private def box27686_22_gram1392_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1392_run0 0 0 1 7 (-105357406632723) false).map Grid.toRows)
private def box27686_22_gram1392_left : Option (Grid 12) := box27686_22_gram1392_leftRows.map Grid.ofRows
private theorem box27686_22_gram1392_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1392_run0 0 0 1 7 (-105357406632723) false = box27686_22_gram1392_left := by decide +kernel

private def box27686_22_gram1392_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1392_run0 0 0 1 7 (-105357406632723) true).map Grid.toRows)
private def box27686_22_gram1392_right : Option (Grid 12) := box27686_22_gram1392_rightRows.map Grid.ofRows
private theorem box27686_22_gram1392_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1392_run0 0 0 1 7 (-105357406632723) true = box27686_22_gram1392_right := by decide +kernel

private def box27686_22_gram1393_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1392_left.bind (run row27686Orientation.signs 23 0xa983a34198a0a9409840a37580a38493a983a073907375a1974084a7a375a471a371537143717051873175317031))).map Grid.toRows)
private def box27686_22_gram1393_run0 : Option (Grid 12) := box27686_22_gram1393_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1393_run0_eq : (box27686_22_gram1392_left.bind (run row27686Orientation.signs 23 0xa983a34198a0a9409840a37580a38493a983a073907375a1974084a7a375a471a371537143717051873175317031)) = box27686_22_gram1393_run0 := by decide +kernel

private theorem box27686_22_gram1393_run : box27686_22_gram1392_left.bind (run row27686Orientation.signs 23 0xa983a34198a0a9409840a37580a38493a983a073907375a1974084a7a375a471a371537143717051873175317031) = box27686_22_gram1393_run0 :=
  box27686_22_gram1393_run0_eq

def box27686_22_gram1393 : Tree 12 := .close 23 0xa983a34198a0a9409840a37580a38493a983a073907375a1974084a7a375a471a371537143717051873175317031
private theorem box27686_22_gram1393_checked : box27686_22_gram1393.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1392_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1393_run (by decide +kernel)

private def box27686_22_gram1394_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1392_right.bind (run row27686Orientation.signs 32 0xa084a9838073a34184a0a490a08487a3a9838073a34184a0a49087a3a9838073a341a490a983a341a490a9839073a341a490974084938193a9839873907398a0a9409840974084a787a38493a983a073807398717051a34150314031974087a3914375a1a471a371537143717031))).map Grid.toRows)
private def box27686_22_gram1394_run0 : Option (Grid 12) := box27686_22_gram1394_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1394_run0_eq : (box27686_22_gram1392_right.bind (run row27686Orientation.signs 32 0xa084a9838073a34184a0a490a08487a3a9838073a34184a0a49087a3a9838073a341a490a983a341a490a9839073a341a490974084938193a9839873907398a0a9409840974084a787a38493a983a073807398717051a34150314031974087a3914375a1a471a371537143717031)) = box27686_22_gram1394_run0 := by decide +kernel

private def box27686_22_gram1394_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1394_run0.bind (run row27686Orientation.signs 23 0xa084a9838073a34184a0a490a08487a3a9838073a34184a0a49087a3a9838073a341a490a983a341a490a9839073))).map Grid.toRows)
private def box27686_22_gram1394_run32 : Option (Grid 12) := box27686_22_gram1394_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1394_run32_eq : (box27686_22_gram1394_run0.bind (run row27686Orientation.signs 23 0xa084a9838073a34184a0a490a08487a3a9838073a34184a0a49087a3a9838073a341a490a983a341a490a9839073)) = box27686_22_gram1394_run32 := by decide +kernel

private theorem box27686_22_gram1394_run : box27686_22_gram1392_right.bind (run row27686Orientation.signs 55 0xa084a9838073a34184a0a490a08487a3a9838073a34184a0a49087a3a9838073a341a490a983a341a490a9839073a341a490974084938193a9839873907398a0a9409840974084a787a38493a983a073807398717051a34150314031974087a3914375a1a471a371537143717031) = box27686_22_gram1394_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0xa084a9838073a34184a0a490a08487a3a9838073a34184a0a49087a3a9838073a341a490a983a341a490a9839073a341a490974084938193a9839873907398a0a9409840974084a787a38493a983a073807398717051a34150314031974087a3914375a1a471a371537143717031 box27686_22_gram1394_run0_eq (box27686_22_gram1394_run32_eq)

private def box27686_22_gram1394_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1394_run32 0 0 1 10 (128174959840615) false).map Grid.toRows)
private def box27686_22_gram1394_left : Option (Grid 12) := box27686_22_gram1394_leftRows.map Grid.ofRows
private theorem box27686_22_gram1394_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1394_run32 0 0 1 10 (128174959840615) false = box27686_22_gram1394_left := by decide +kernel

private def box27686_22_gram1394_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1394_run32 0 0 1 10 (128174959840615) true).map Grid.toRows)
private def box27686_22_gram1394_right : Option (Grid 12) := box27686_22_gram1394_rightRows.map Grid.ofRows
private theorem box27686_22_gram1394_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1394_run32 0 0 1 10 (128174959840615) true = box27686_22_gram1394_right := by decide +kernel

private def box27686_22_gram1395_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1394_left.bind (run row27686Orientation.signs 7 0xa974a983978387a1a481a471a341))).map Grid.toRows)
private def box27686_22_gram1395_run0 : Option (Grid 12) := box27686_22_gram1395_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1395_run0_eq : (box27686_22_gram1394_left.bind (run row27686Orientation.signs 7 0xa974a983978387a1a481a471a341)) = box27686_22_gram1395_run0 := by decide +kernel

private theorem box27686_22_gram1395_run : box27686_22_gram1394_left.bind (run row27686Orientation.signs 7 0xa974a983978387a1a481a471a341) = box27686_22_gram1395_run0 :=
  box27686_22_gram1395_run0_eq

def box27686_22_gram1395 : Tree 12 := .close 7 0xa974a983978387a1a481a471a341
private theorem box27686_22_gram1395_checked : box27686_22_gram1395.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1394_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1395_run (by decide +kernel)

private def box27686_22_gram1396_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1394_right.bind (run row27686Orientation.signs 7 0x93a898a3a983a341a490a9409840))).map Grid.toRows)
private def box27686_22_gram1396_run0 : Option (Grid 12) := box27686_22_gram1396_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1396_run0_eq : (box27686_22_gram1394_right.bind (run row27686Orientation.signs 7 0x93a898a3a983a341a490a9409840)) = box27686_22_gram1396_run0 := by decide +kernel

private theorem box27686_22_gram1396_run : box27686_22_gram1394_right.bind (run row27686Orientation.signs 7 0x93a898a3a983a341a490a9409840) = box27686_22_gram1396_run0 :=
  box27686_22_gram1396_run0_eq

def box27686_22_gram1396 : Tree 12 := .close 7 0x93a898a3a983a341a490a9409840
private theorem box27686_22_gram1396_checked : box27686_22_gram1396.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1394_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1396_run (by decide +kernel)

def box27686_22_gram1394 : Tree 12 := .split 55 0xa084a9838073a34184a0a490a08487a3a9838073a34184a0a49087a3a9838073a341a490a983a341a490a9839073a341a490974084938193a9839873907398a0a9409840974084a787a38493a983a073807398717051a34150314031974087a3914375a1a471a371537143717031 1 10 (128174959840615) box27686_22_gram1395 box27686_22_gram1396
private theorem box27686_22_gram1394_checked : box27686_22_gram1394.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1392_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1394_run box27686_22_gram1394_left_eq box27686_22_gram1394_right_eq box27686_22_gram1395_checked box27686_22_gram1396_checked

def box27686_22_gram1392 : Tree 12 := .split 3 0x403191734371 1 7 (-105357406632723) box27686_22_gram1393 box27686_22_gram1394
private theorem box27686_22_gram1392_checked : box27686_22_gram1392.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1388_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1392_run box27686_22_gram1392_left_eq box27686_22_gram1392_right_eq box27686_22_gram1393_checked box27686_22_gram1394_checked

def box27686_22_gram1388 : Tree 12 := .split 3 0x75a1a471a051 3 7 (53975386756422) box27686_22_gram1389 box27686_22_gram1392
private theorem box27686_22_gram1388_checked : box27686_22_gram1388.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1387_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1388_run box27686_22_gram1388_left_eq box27686_22_gram1388_right_eq box27686_22_gram1389_checked box27686_22_gram1392_checked

private def box27686_22_gram1397_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1387_right.bind (run row27686Orientation.signs 3 0x75a1a471a051))).map Grid.toRows)
private def box27686_22_gram1397_run0 : Option (Grid 12) := box27686_22_gram1397_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1397_run0_eq : (box27686_22_gram1387_right.bind (run row27686Orientation.signs 3 0x75a1a471a051)) = box27686_22_gram1397_run0 := by decide +kernel

private theorem box27686_22_gram1397_run : box27686_22_gram1387_right.bind (run row27686Orientation.signs 3 0x75a1a471a051) = box27686_22_gram1397_run0 :=
  box27686_22_gram1397_run0_eq

private def box27686_22_gram1397_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1397_run0 0 0 3 7 (53975386756422) false).map Grid.toRows)
private def box27686_22_gram1397_left : Option (Grid 12) := box27686_22_gram1397_leftRows.map Grid.ofRows
private theorem box27686_22_gram1397_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1397_run0 0 0 3 7 (53975386756422) false = box27686_22_gram1397_left := by decide +kernel

private def box27686_22_gram1397_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1397_run0 0 0 3 7 (53975386756422) true).map Grid.toRows)
private def box27686_22_gram1397_right : Option (Grid 12) := box27686_22_gram1397_rightRows.map Grid.ofRows
private theorem box27686_22_gram1397_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1397_run0 0 0 3 7 (53975386756422) true = box27686_22_gram1397_right := by decide +kernel

private def box27686_22_gram1398_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1397_left.bind (run row27686Orientation.signs 10 0xa27332a0a2739173a073a3414031327043717031))).map Grid.toRows)
private def box27686_22_gram1398_run0 : Option (Grid 12) := box27686_22_gram1398_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1398_run0_eq : (box27686_22_gram1397_left.bind (run row27686Orientation.signs 10 0xa27332a0a2739173a073a3414031327043717031)) = box27686_22_gram1398_run0 := by decide +kernel

private theorem box27686_22_gram1398_run : box27686_22_gram1397_left.bind (run row27686Orientation.signs 10 0xa27332a0a2739173a073a3414031327043717031) = box27686_22_gram1398_run0 :=
  box27686_22_gram1398_run0_eq

private def box27686_22_gram1398_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1398_run0 0 0 1 10 (150992513048507) false).map Grid.toRows)
private def box27686_22_gram1398_left : Option (Grid 12) := box27686_22_gram1398_leftRows.map Grid.ofRows
private theorem box27686_22_gram1398_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1398_run0 0 0 1 10 (150992513048507) false = box27686_22_gram1398_left := by decide +kernel

private def box27686_22_gram1398_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1398_run0 0 0 1 10 (150992513048507) true).map Grid.toRows)
private def box27686_22_gram1398_right : Option (Grid 12) := box27686_22_gram1398_rightRows.map Grid.ofRows
private theorem box27686_22_gram1398_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1398_run0 0 0 1 10 (150992513048507) true = box27686_22_gram1398_right := by decide +kernel

private def box27686_22_gram1399_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1398_left.bind (run row27686Orientation.signs 13 0x8493a273927332a09840974084a7807387a38493a341a471a051))).map Grid.toRows)
private def box27686_22_gram1399_run0 : Option (Grid 12) := box27686_22_gram1399_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1399_run0_eq : (box27686_22_gram1398_left.bind (run row27686Orientation.signs 13 0x8493a273927332a09840974084a7807387a38493a341a471a051)) = box27686_22_gram1399_run0 := by decide +kernel

private theorem box27686_22_gram1399_run : box27686_22_gram1398_left.bind (run row27686Orientation.signs 13 0x8493a273927332a09840974084a7807387a38493a341a471a051) = box27686_22_gram1399_run0 :=
  box27686_22_gram1399_run0_eq

private def box27686_22_gram1399_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1399_run0 0 0 1 7 (-105357406632723) false).map Grid.toRows)
private def box27686_22_gram1399_left : Option (Grid 12) := box27686_22_gram1399_leftRows.map Grid.ofRows
private theorem box27686_22_gram1399_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1399_run0 0 0 1 7 (-105357406632723) false = box27686_22_gram1399_left := by decide +kernel

private def box27686_22_gram1399_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1399_run0 0 0 1 7 (-105357406632723) true).map Grid.toRows)
private def box27686_22_gram1399_right : Option (Grid 12) := box27686_22_gram1399_rightRows.map Grid.ofRows
private theorem box27686_22_gram1399_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1399_run0 0 0 1 7 (-105357406632723) true = box27686_22_gram1399_right := by decide +kernel

private def box27686_22_gram1400_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1399_left.bind (run row27686Orientation.signs 13 0xa09490a3a493a983a940984084a7a37575a1a471537143717531))).map Grid.toRows)
private def box27686_22_gram1400_run0 : Option (Grid 12) := box27686_22_gram1400_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1400_run0_eq : (box27686_22_gram1399_left.bind (run row27686Orientation.signs 13 0xa09490a3a493a983a940984084a7a37575a1a471537143717531)) = box27686_22_gram1400_run0 := by decide +kernel

private theorem box27686_22_gram1400_run : box27686_22_gram1399_left.bind (run row27686Orientation.signs 13 0xa09490a3a493a983a940984084a7a37575a1a471537143717531) = box27686_22_gram1400_run0 :=
  box27686_22_gram1400_run0_eq

def box27686_22_gram1400 : Tree 12 := .close 13 0xa09490a3a493a983a940984084a7a37575a1a471537143717531
private theorem box27686_22_gram1400_checked : box27686_22_gram1400.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1399_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1400_run (by decide +kernel)

private def box27686_22_gram1401_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1399_right.bind (run row27686Orientation.signs 32 0x7052753252b6b2a3ba93ba83b573a2735273b792a34192a032a0a9409740b39843a798a390a39873a27332a0a490a9409740b79497a387a390a3a983a273a07353717051a3415031403132a0a940984084a787938493a273a073807375a1a471a37153714371703132a09840))).map Grid.toRows)
private def box27686_22_gram1401_run0 : Option (Grid 12) := box27686_22_gram1401_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1401_run0_eq : (box27686_22_gram1399_right.bind (run row27686Orientation.signs 32 0x7052753252b6b2a3ba93ba83b573a2735273b792a34192a032a0a9409740b39843a798a390a39873a27332a0a490a9409740b79497a387a390a3a983a273a07353717051a3415031403132a0a940984084a787938493a273a073807375a1a471a37153714371703132a09840)) = box27686_22_gram1401_run0 := by decide +kernel

private def box27686_22_gram1401_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1401_run0.bind (run row27686Orientation.signs 22 0x7052753252b6b2a3ba93ba83b573a2735273b792a34192a032a0a9409740b39843a798a390a39873a27332a0))).map Grid.toRows)
private def box27686_22_gram1401_run32 : Option (Grid 12) := box27686_22_gram1401_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1401_run32_eq : (box27686_22_gram1401_run0.bind (run row27686Orientation.signs 22 0x7052753252b6b2a3ba93ba83b573a2735273b792a34192a032a0a9409740b39843a798a390a39873a27332a0)) = box27686_22_gram1401_run32 := by decide +kernel

private theorem box27686_22_gram1401_run : box27686_22_gram1399_right.bind (run row27686Orientation.signs 54 0x7052753252b6b2a3ba93ba83b573a2735273b792a34192a032a0a9409740b39843a798a390a39873a27332a0a490a9409740b79497a387a390a3a983a273a07353717051a3415031403132a0a940984084a787938493a273a073807375a1a471a37153714371703132a09840) = box27686_22_gram1401_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x7052753252b6b2a3ba93ba83b573a2735273b792a34192a032a0a9409740b39843a798a390a39873a27332a0a490a9409740b79497a387a390a3a983a273a07353717051a3415031403132a0a940984084a787938493a273a073807375a1a471a37153714371703132a09840 box27686_22_gram1401_run0_eq (box27686_22_gram1401_run32_eq)

def box27686_22_gram1401 : Tree 12 := .close 54 0x7052753252b6b2a3ba93ba83b573a2735273b792a34192a032a0a9409740b39843a798a390a39873a27332a0a490a9409740b79497a387a390a3a983a273a07353717051a3415031403132a0a940984084a787938493a273a073807375a1a471a37153714371703132a09840
private theorem box27686_22_gram1401_checked : box27686_22_gram1401.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1399_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1401_run (by decide +kernel)

def box27686_22_gram1399 : Tree 12 := .split 13 0x8493a273927332a09840974084a7807387a38493a341a471a051 1 7 (-105357406632723) box27686_22_gram1400 box27686_22_gram1401
private theorem box27686_22_gram1399_checked : box27686_22_gram1399.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1398_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1399_run box27686_22_gram1399_left_eq box27686_22_gram1399_right_eq box27686_22_gram1400_checked box27686_22_gram1401_checked

private def box27686_22_gram1402_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1398_right.bind (run row27686Orientation.signs 32 0xa39696a563a5a965a693a9839562a621632196b898b661a592a396739573a62186217621632192a032a086b996b861a5819398739673a273827352732173a62186217621632132a0a940974086b961a596a390a3a2738273217396715371a6217621632132a0a94061a590a381939873a273217376a2a62132a0a940974091a561a5a67575a390a3a27321735371a62132a0a94061a5a67575a39573a273217363725371a62132a0a27392732173403132a0974043a761a5a67587a375a370a3a273a34132a0984084a787a38493a273a073807353714351a341403132a0984084a743a787a375a380a3a273a07354a1a471a051a34132a0))).map Grid.toRows)
private def box27686_22_gram1402_run0 : Option (Grid 12) := box27686_22_gram1402_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1402_run0_eq : (box27686_22_gram1398_right.bind (run row27686Orientation.signs 32 0xa39696a563a5a965a693a9839562a621632196b898b661a592a396739573a62186217621632192a032a086b996b861a5819398739673a273827352732173a62186217621632132a0a940974086b961a596a390a3a2738273217396715371a6217621632132a0a94061a590a381939873a273217376a2a62132a0a940974091a561a5a67575a390a3a27321735371a62132a0a94061a5a67575a39573a273217363725371a62132a0a27392732173403132a0974043a761a5a67587a375a370a3a273a34132a0984084a787a38493a273a073807353714351a341403132a0984084a743a787a375a380a3a273a07354a1a471a051a34132a0)) = box27686_22_gram1402_run0 := by decide +kernel

private def box27686_22_gram1402_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1402_run0.bind (run row27686Orientation.signs 32 0xa39696a563a5a965a693a9839562a621632196b898b661a592a396739573a62186217621632192a032a086b996b861a5819398739673a273827352732173a62186217621632132a0a940974086b961a596a390a3a2738273217396715371a6217621632132a0a94061a590a381939873a273217376a2a62132a0a940974091a561a5a67575a390a3a27321735371a62132a0a94061a5a67575a39573a273217363725371a62132a0a27392732173403132a0974043a761a5))).map Grid.toRows)
private def box27686_22_gram1402_run32 : Option (Grid 12) := box27686_22_gram1402_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1402_run32_eq : (box27686_22_gram1402_run0.bind (run row27686Orientation.signs 32 0xa39696a563a5a965a693a9839562a621632196b898b661a592a396739573a62186217621632192a032a086b996b861a5819398739673a273827352732173a62186217621632132a0a940974086b961a596a390a3a2738273217396715371a6217621632132a0a94061a590a381939873a273217376a2a62132a0a940974091a561a5a67575a390a3a27321735371a62132a0a94061a5a67575a39573a273217363725371a62132a0a27392732173403132a0974043a761a5)) = box27686_22_gram1402_run32 := by decide +kernel

private def box27686_22_gram1402_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1402_run32.bind (run row27686Orientation.signs 32 0xa39696a563a5a965a693a9839562a621632196b898b661a592a396739573a62186217621632192a032a086b996b861a5819398739673a273827352732173a62186217621632132a0a940974086b961a596a390a3a2738273217396715371a6217621632132a0a94061a590a381939873a273217376a2a621))).map Grid.toRows)
private def box27686_22_gram1402_run64 : Option (Grid 12) := box27686_22_gram1402_run64Rows.map Grid.ofRows
private theorem box27686_22_gram1402_run64_eq : (box27686_22_gram1402_run32.bind (run row27686Orientation.signs 32 0xa39696a563a5a965a693a9839562a621632196b898b661a592a396739573a62186217621632192a032a086b996b861a5819398739673a273827352732173a62186217621632132a0a940974086b961a596a390a3a2738273217396715371a6217621632132a0a94061a590a381939873a273217376a2a621)) = box27686_22_gram1402_run64 := by decide +kernel

private def box27686_22_gram1402_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1402_run64.bind (run row27686Orientation.signs 28 0xa39696a563a5a965a693a9839562a621632196b898b661a592a396739573a62186217621632192a032a086b996b861a5819398739673a273))).map Grid.toRows)
private def box27686_22_gram1402_run96 : Option (Grid 12) := box27686_22_gram1402_run96Rows.map Grid.ofRows
private theorem box27686_22_gram1402_run96_eq : (box27686_22_gram1402_run64.bind (run row27686Orientation.signs 28 0xa39696a563a5a965a693a9839562a621632196b898b661a592a396739573a62186217621632192a032a086b996b861a5819398739673a273)) = box27686_22_gram1402_run96 := by decide +kernel

private theorem box27686_22_gram1402_run : box27686_22_gram1398_right.bind (run row27686Orientation.signs 124 0xa39696a563a5a965a693a9839562a621632196b898b661a592a396739573a62186217621632192a032a086b996b861a5819398739673a273827352732173a62186217621632132a0a940974086b961a596a390a3a2738273217396715371a6217621632132a0a94061a590a381939873a273217376a2a62132a0a940974091a561a5a67575a390a3a27321735371a62132a0a94061a5a67575a39573a273217363725371a62132a0a27392732173403132a0974043a761a5a67587a375a370a3a273a34132a0984084a787a38493a273a073807353714351a341403132a0984084a743a787a375a380a3a273a07354a1a471a051a34132a0) = box27686_22_gram1402_run96 :=
  run_from_eq row27686Orientation.signs 32 92 0xa39696a563a5a965a693a9839562a621632196b898b661a592a396739573a62186217621632192a032a086b996b861a5819398739673a273827352732173a62186217621632132a0a940974086b961a596a390a3a2738273217396715371a6217621632132a0a94061a590a381939873a273217376a2a62132a0a940974091a561a5a67575a390a3a27321735371a62132a0a94061a5a67575a39573a273217363725371a62132a0a27392732173403132a0974043a761a5a67587a375a370a3a273a34132a0984084a787a38493a273a073807353714351a341403132a0984084a743a787a375a380a3a273a07354a1a471a051a34132a0 box27686_22_gram1402_run0_eq (run_from_eq row27686Orientation.signs 32 60 0xa39696a563a5a965a693a9839562a621632196b898b661a592a396739573a62186217621632192a032a086b996b861a5819398739673a273827352732173a62186217621632132a0a940974086b961a596a390a3a2738273217396715371a6217621632132a0a94061a590a381939873a273217376a2a62132a0a940974091a561a5a67575a390a3a27321735371a62132a0a94061a5a67575a39573a273217363725371a62132a0a27392732173403132a0974043a761a5 box27686_22_gram1402_run32_eq (run_from_eq row27686Orientation.signs 32 28 0xa39696a563a5a965a693a9839562a621632196b898b661a592a396739573a62186217621632192a032a086b996b861a5819398739673a273827352732173a62186217621632132a0a940974086b961a596a390a3a2738273217396715371a6217621632132a0a94061a590a381939873a273217376a2a621 box27686_22_gram1402_run64_eq (box27686_22_gram1402_run96_eq)))

def box27686_22_gram1402 : Tree 12 := .close 124 0xa39696a563a5a965a693a9839562a621632196b898b661a592a396739573a62186217621632192a032a086b996b861a5819398739673a273827352732173a62186217621632132a0a940974086b961a596a390a3a2738273217396715371a6217621632132a0a94061a590a381939873a273217376a2a62132a0a940974091a561a5a67575a390a3a27321735371a62132a0a94061a5a67575a39573a273217363725371a62132a0a27392732173403132a0974043a761a5a67587a375a370a3a273a34132a0984084a787a38493a273a073807353714351a341403132a0984084a743a787a375a380a3a273a07354a1a471a051a34132a0
private theorem box27686_22_gram1402_checked : box27686_22_gram1402.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1398_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1402_run (by decide +kernel)

def box27686_22_gram1398 : Tree 12 := .split 10 0xa27332a0a2739173a073a3414031327043717031 1 10 (150992513048507) box27686_22_gram1399 box27686_22_gram1402
private theorem box27686_22_gram1398_checked : box27686_22_gram1398.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1397_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1398_run box27686_22_gram1398_left_eq box27686_22_gram1398_right_eq box27686_22_gram1399_checked box27686_22_gram1402_checked

private def box27686_22_gram1403_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1397_right.bind (run row27686Orientation.signs 21 0xa273321087a3a34140312130321043512130321091732173807350735471637153714371327175317031))).map Grid.toRows)
private def box27686_22_gram1403_run0 : Option (Grid 12) := box27686_22_gram1403_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1403_run0_eq : (box27686_22_gram1397_right.bind (run row27686Orientation.signs 21 0xa273321087a3a34140312130321043512130321091732173807350735471637153714371327175317031)) = box27686_22_gram1403_run0 := by decide +kernel

private theorem box27686_22_gram1403_run : box27686_22_gram1397_right.bind (run row27686Orientation.signs 21 0xa273321087a3a34140312130321043512130321091732173807350735471637153714371327175317031) = box27686_22_gram1403_run0 :=
  box27686_22_gram1403_run0_eq

private def box27686_22_gram1403_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1403_run0 0 0 1 10 (150992513048507) false).map Grid.toRows)
private def box27686_22_gram1403_left : Option (Grid 12) := box27686_22_gram1403_leftRows.map Grid.ofRows
private theorem box27686_22_gram1403_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1403_run0 0 0 1 10 (150992513048507) false = box27686_22_gram1403_left := by decide +kernel

private def box27686_22_gram1403_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1403_run0 0 0 1 10 (150992513048507) true).map Grid.toRows)
private def box27686_22_gram1403_right : Option (Grid 12) := box27686_22_gram1403_rightRows.map Grid.ofRows
private theorem box27686_22_gram1403_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1403_run0 0 0 1 10 (150992513048507) true = box27686_22_gram1403_right := by decide +kernel

private def box27686_22_gram1404_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1403_left.bind (run row27686Orientation.signs 32 0xa963a653a3828261a621632182a032a0a940213086b963a996b896a561a5a2738073a653a6218621632198a082a032a0a490a940213086b961a587a396a395a390a38193a983a2738273a073807363524031a62198a032a0a940213043a791a561a5a675a37587a395a375a390a38793a9839573a273527380735371a62132a0a490a94097402130a37587a375a390a38793a983a27363726152537198a032a0a94097402130a37575a390a370a3a983a2735273a0738073a341403132a0a9409840a37587a38493a27353714351a34132a084a7a37575a154a1a471a051))).map Grid.toRows)
private def box27686_22_gram1404_run0 : Option (Grid 12) := box27686_22_gram1404_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1404_run0_eq : (box27686_22_gram1403_left.bind (run row27686Orientation.signs 32 0xa963a653a3828261a621632182a032a0a940213086b963a996b896a561a5a2738073a653a6218621632198a082a032a0a490a940213086b961a587a396a395a390a38193a983a2738273a073807363524031a62198a032a0a940213043a791a561a5a675a37587a395a375a390a38793a9839573a273527380735371a62132a0a490a94097402130a37587a375a390a38793a983a27363726152537198a032a0a94097402130a37575a390a370a3a983a2735273a0738073a341403132a0a9409840a37587a38493a27353714351a34132a084a7a37575a154a1a471a051)) = box27686_22_gram1404_run0 := by decide +kernel

private def box27686_22_gram1404_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1404_run0.bind (run row27686Orientation.signs 32 0xa963a653a3828261a621632182a032a0a940213086b963a996b896a561a5a2738073a653a6218621632198a082a032a0a490a940213086b961a587a396a395a390a38193a983a2738273a073807363524031a62198a032a0a940213043a791a561a5a675a37587a395a375a390a38793a9839573a273527380735371a62132a0a490a94097402130a37587a375a390a38793a983a27363726152537198a0))).map Grid.toRows)
private def box27686_22_gram1404_run32 : Option (Grid 12) := box27686_22_gram1404_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1404_run32_eq : (box27686_22_gram1404_run0.bind (run row27686Orientation.signs 32 0xa963a653a3828261a621632182a032a0a940213086b963a996b896a561a5a2738073a653a6218621632198a082a032a0a490a940213086b961a587a396a395a390a38193a983a2738273a073807363524031a62198a032a0a940213043a791a561a5a675a37587a395a375a390a38793a9839573a273527380735371a62132a0a490a94097402130a37587a375a390a38793a983a27363726152537198a0)) = box27686_22_gram1404_run32 := by decide +kernel

private def box27686_22_gram1404_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1404_run32.bind (run row27686Orientation.signs 32 0xa963a653a3828261a621632182a032a0a940213086b963a996b896a561a5a2738073a653a6218621632198a082a032a0a490a940213086b961a587a396a395a390a38193a983a2738273a073807363524031a62198a032a0a940213043a7))).map Grid.toRows)
private def box27686_22_gram1404_run64 : Option (Grid 12) := box27686_22_gram1404_run64Rows.map Grid.ofRows
private theorem box27686_22_gram1404_run64_eq : (box27686_22_gram1404_run32.bind (run row27686Orientation.signs 32 0xa963a653a3828261a621632182a032a0a940213086b963a996b896a561a5a2738073a653a6218621632198a082a032a0a490a940213086b961a587a396a395a390a38193a983a2738273a073807363524031a62198a032a0a940213043a7)) = box27686_22_gram1404_run64 := by decide +kernel

private def box27686_22_gram1404_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1404_run64.bind (run row27686Orientation.signs 15 0xa963a653a3828261a621632182a032a0a940213086b963a996b896a561a5))).map Grid.toRows)
private def box27686_22_gram1404_run96 : Option (Grid 12) := box27686_22_gram1404_run96Rows.map Grid.ofRows
private theorem box27686_22_gram1404_run96_eq : (box27686_22_gram1404_run64.bind (run row27686Orientation.signs 15 0xa963a653a3828261a621632182a032a0a940213086b963a996b896a561a5)) = box27686_22_gram1404_run96 := by decide +kernel

private theorem box27686_22_gram1404_run : box27686_22_gram1403_left.bind (run row27686Orientation.signs 111 0xa963a653a3828261a621632182a032a0a940213086b963a996b896a561a5a2738073a653a6218621632198a082a032a0a490a940213086b961a587a396a395a390a38193a983a2738273a073807363524031a62198a032a0a940213043a791a561a5a675a37587a395a375a390a38793a9839573a273527380735371a62132a0a490a94097402130a37587a375a390a38793a983a27363726152537198a032a0a94097402130a37575a390a370a3a983a2735273a0738073a341403132a0a9409840a37587a38493a27353714351a34132a084a7a37575a154a1a471a051) = box27686_22_gram1404_run96 :=
  run_from_eq row27686Orientation.signs 32 79 0xa963a653a3828261a621632182a032a0a940213086b963a996b896a561a5a2738073a653a6218621632198a082a032a0a490a940213086b961a587a396a395a390a38193a983a2738273a073807363524031a62198a032a0a940213043a791a561a5a675a37587a395a375a390a38793a9839573a273527380735371a62132a0a490a94097402130a37587a375a390a38793a983a27363726152537198a032a0a94097402130a37575a390a370a3a983a2735273a0738073a341403132a0a9409840a37587a38493a27353714351a34132a084a7a37575a154a1a471a051 box27686_22_gram1404_run0_eq (run_from_eq row27686Orientation.signs 32 47 0xa963a653a3828261a621632182a032a0a940213086b963a996b896a561a5a2738073a653a6218621632198a082a032a0a490a940213086b961a587a396a395a390a38193a983a2738273a073807363524031a62198a032a0a940213043a791a561a5a675a37587a395a375a390a38793a9839573a273527380735371a62132a0a490a94097402130a37587a375a390a38793a983a27363726152537198a0 box27686_22_gram1404_run32_eq (run_from_eq row27686Orientation.signs 32 15 0xa963a653a3828261a621632182a032a0a940213086b963a996b896a561a5a2738073a653a6218621632198a082a032a0a490a940213086b961a587a396a395a390a38193a983a2738273a073807363524031a62198a032a0a940213043a7 box27686_22_gram1404_run64_eq (box27686_22_gram1404_run96_eq)))

def box27686_22_gram1404 : Tree 12 := .close 111 0xa963a653a3828261a621632182a032a0a940213086b963a996b896a561a5a2738073a653a6218621632198a082a032a0a490a940213086b961a587a396a395a390a38193a983a2738273a073807363524031a62198a032a0a940213043a791a561a5a675a37587a395a375a390a38793a9839573a273527380735371a62132a0a490a94097402130a37587a375a390a38793a983a27363726152537198a032a0a94097402130a37575a390a370a3a983a2735273a0738073a341403132a0a9409840a37587a38493a27353714351a34132a084a7a37575a154a1a471a051
private theorem box27686_22_gram1404_checked : box27686_22_gram1404.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1403_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1404_run (by decide +kernel)

private def box27686_22_gram1405_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1403_right.bind (run row27686Orientation.signs 3 0xa751753171a5))).map Grid.toRows)
private def box27686_22_gram1405_run0 : Option (Grid 12) := box27686_22_gram1405_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1405_run0_eq : (box27686_22_gram1403_right.bind (run row27686Orientation.signs 3 0xa751753171a5)) = box27686_22_gram1405_run0 := by decide +kernel

private theorem box27686_22_gram1405_run : box27686_22_gram1403_right.bind (run row27686Orientation.signs 3 0xa751753171a5) = box27686_22_gram1405_run0 :=
  box27686_22_gram1405_run0_eq

def box27686_22_gram1405 : Tree 12 := .close 3 0xa751753171a5
private theorem box27686_22_gram1405_checked : box27686_22_gram1405.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1403_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1405_run (by decide +kernel)

def box27686_22_gram1403 : Tree 12 := .split 21 0xa273321087a3a34140312130321043512130321091732173807350735471637153714371327175317031 1 10 (150992513048507) box27686_22_gram1404 box27686_22_gram1405
private theorem box27686_22_gram1403_checked : box27686_22_gram1403.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1397_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1403_run box27686_22_gram1403_left_eq box27686_22_gram1403_right_eq box27686_22_gram1404_checked box27686_22_gram1405_checked

def box27686_22_gram1397 : Tree 12 := .split 3 0x75a1a471a051 3 7 (53975386756422) box27686_22_gram1398 box27686_22_gram1403
private theorem box27686_22_gram1397_checked : box27686_22_gram1397.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1387_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1397_run box27686_22_gram1397_left_eq box27686_22_gram1397_right_eq box27686_22_gram1398_checked box27686_22_gram1403_checked

def box27686_22_gram1387 : Tree 12 := .split 10 0x4351a94195415073a47154716371327197317031 1 10 (139583736444561) box27686_22_gram1388 box27686_22_gram1397
theorem box27686_22_gram1387_checked : box27686_22_gram1387.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1386_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1387_run box27686_22_gram1387_left_eq box27686_22_gram1387_right_eq box27686_22_gram1388_checked box27686_22_gram1397_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
