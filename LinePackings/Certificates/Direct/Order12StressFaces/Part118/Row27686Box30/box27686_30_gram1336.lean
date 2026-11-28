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
private theorem box27686_30_gram1336_run : box27686_30_gram1306_right.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram1306_right :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram1306_right

private def box27686_30_gram1336_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1306_right 0 0 1 10 (97240534856990) false).map Grid.toRows)
private def box27686_30_gram1336_left : Option (Grid 12) := box27686_30_gram1336_leftRows.map Grid.ofRows
private theorem box27686_30_gram1336_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1306_right 0 0 1 10 (97240534856990) false = box27686_30_gram1336_left := by decide +kernel

private def box27686_30_gram1336_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1306_right 0 0 1 10 (97240534856990) true).map Grid.toRows)
private def box27686_30_gram1336_right : Option (Grid 12) := box27686_30_gram1336_rightRows.map Grid.ofRows
private theorem box27686_30_gram1336_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1306_right 0 0 1 10 (97240534856990) true = box27686_30_gram1336_right := by decide +kernel

private theorem box27686_30_gram1337_run : box27686_30_gram1336_left.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram1336_left :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram1336_left

private def box27686_30_gram1337_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1336_left 0 0 1 7 (-95592057053141) false).map Grid.toRows)
private def box27686_30_gram1337_left : Option (Grid 12) := box27686_30_gram1337_leftRows.map Grid.ofRows
private theorem box27686_30_gram1337_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1336_left 0 0 1 7 (-95592057053141) false = box27686_30_gram1337_left := by decide +kernel

private def box27686_30_gram1337_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1336_left 0 0 1 7 (-95592057053141) true).map Grid.toRows)
private def box27686_30_gram1337_right : Option (Grid 12) := box27686_30_gram1337_rightRows.map Grid.ofRows
private theorem box27686_30_gram1337_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1336_left 0 0 1 7 (-95592057053141) true = box27686_30_gram1337_right := by decide +kernel

private def box27686_30_gram1338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1337_left.bind (run row27686Orientation.signs 8 0x4351a94197419541917375a154a1a471))).map Grid.toRows)
private def box27686_30_gram1338_run0 : Option (Grid 12) := box27686_30_gram1338_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1338_run0_eq : (box27686_30_gram1337_left.bind (run row27686Orientation.signs 8 0x4351a94197419541917375a154a1a471)) = box27686_30_gram1338_run0 := by decide +kernel

private theorem box27686_30_gram1338_run : box27686_30_gram1337_left.bind (run row27686Orientation.signs 8 0x4351a94197419541917375a154a1a471) = box27686_30_gram1338_run0 :=
  box27686_30_gram1338_run0_eq

private def box27686_30_gram1338_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1338_run0 0 0 3 7 (57003352704467) false).map Grid.toRows)
private def box27686_30_gram1338_left : Option (Grid 12) := box27686_30_gram1338_leftRows.map Grid.ofRows
private theorem box27686_30_gram1338_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1338_run0 0 0 3 7 (57003352704467) false = box27686_30_gram1338_left := by decide +kernel

private def box27686_30_gram1338_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1338_run0 0 0 3 7 (57003352704467) true).map Grid.toRows)
private def box27686_30_gram1338_right : Option (Grid 12) := box27686_30_gram1338_rightRows.map Grid.ofRows
private theorem box27686_30_gram1338_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1338_run0 0 0 3 7 (57003352704467) true = box27686_30_gram1338_right := by decide +kernel

private def box27686_30_gram1339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1338_left.bind (run row27686Orientation.signs 12 0x81748490983084a78493807387a187a3a341403143717031))).map Grid.toRows)
private def box27686_30_gram1339_run0 : Option (Grid 12) := box27686_30_gram1339_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1339_run0_eq : (box27686_30_gram1338_left.bind (run row27686Orientation.signs 12 0x81748490983084a78493807387a187a3a341403143717031)) = box27686_30_gram1339_run0 := by decide +kernel

private theorem box27686_30_gram1339_run : box27686_30_gram1338_left.bind (run row27686Orientation.signs 12 0x81748490983084a78493807387a187a3a341403143717031) = box27686_30_gram1339_run0 :=
  box27686_30_gram1339_run0_eq

def box27686_30_gram1339 : Tree 12 := .close 12 0x81748490983084a78493807387a187a3a341403143717031
private theorem box27686_30_gram1339_checked : box27686_30_gram1339.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1338_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1339_run (by decide +kernel)

private def box27686_30_gram1340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1338_right.bind (run row27686Orientation.signs 5 0x40319173507343717031))).map Grid.toRows)
private def box27686_30_gram1340_run0 : Option (Grid 12) := box27686_30_gram1340_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1340_run0_eq : (box27686_30_gram1338_right.bind (run row27686Orientation.signs 5 0x40319173507343717031)) = box27686_30_gram1340_run0 := by decide +kernel

private theorem box27686_30_gram1340_run : box27686_30_gram1338_right.bind (run row27686Orientation.signs 5 0x40319173507343717031) = box27686_30_gram1340_run0 :=
  box27686_30_gram1340_run0_eq

private def box27686_30_gram1340_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1340_run0 0 0 1 10 (86013174373092) false).map Grid.toRows)
private def box27686_30_gram1340_left : Option (Grid 12) := box27686_30_gram1340_leftRows.map Grid.ofRows
private theorem box27686_30_gram1340_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1340_run0 0 0 1 10 (86013174373092) false = box27686_30_gram1340_left := by decide +kernel

private def box27686_30_gram1340_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1340_run0 0 0 1 10 (86013174373092) true).map Grid.toRows)
private def box27686_30_gram1340_right : Option (Grid 12) := box27686_30_gram1340_rightRows.map Grid.ofRows
private theorem box27686_30_gram1340_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1340_run0 0 0 1 10 (86013174373092) true = box27686_30_gram1340_right := by decide +kernel

private def box27686_30_gram1341_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1340_left.bind (run row27686Orientation.signs 11 0x84a084909830a073807387a1a34187a3a471a051a341))).map Grid.toRows)
private def box27686_30_gram1341_run0 : Option (Grid 12) := box27686_30_gram1341_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1341_run0_eq : (box27686_30_gram1340_left.bind (run row27686Orientation.signs 11 0x84a084909830a073807387a1a34187a3a471a051a341)) = box27686_30_gram1341_run0 := by decide +kernel

private theorem box27686_30_gram1341_run : box27686_30_gram1340_left.bind (run row27686Orientation.signs 11 0x84a084909830a073807387a1a34187a3a471a051a341) = box27686_30_gram1341_run0 :=
  box27686_30_gram1341_run0_eq

def box27686_30_gram1341 : Tree 12 := .close 11 0x84a084909830a073807387a1a34187a3a471a051a341
private theorem box27686_30_gram1341_checked : box27686_30_gram1341.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1340_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1341_run (by decide +kernel)

private def box27686_30_gram1342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1340_right.bind (run row27686Orientation.signs 23 0x84a08490987090a898758493a9838573807387a19871a9409740954087a3a0739571a341534175a154a1a471a051))).map Grid.toRows)
private def box27686_30_gram1342_run0 : Option (Grid 12) := box27686_30_gram1342_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1342_run0_eq : (box27686_30_gram1340_right.bind (run row27686Orientation.signs 23 0x84a08490987090a898758493a9838573807387a19871a9409740954087a3a0739571a341534175a154a1a471a051)) = box27686_30_gram1342_run0 := by decide +kernel

private theorem box27686_30_gram1342_run : box27686_30_gram1340_right.bind (run row27686Orientation.signs 23 0x84a08490987090a898758493a9838573807387a19871a9409740954087a3a0739571a341534175a154a1a471a051) = box27686_30_gram1342_run0 :=
  box27686_30_gram1342_run0_eq

def box27686_30_gram1342 : Tree 12 := .close 23 0x84a08490987090a898758493a9838573807387a19871a9409740954087a3a0739571a341534175a154a1a471a051
private theorem box27686_30_gram1342_checked : box27686_30_gram1342.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1340_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1342_run (by decide +kernel)

def box27686_30_gram1340 : Tree 12 := .split 5 0x40319173507343717031 1 10 (86013174373092) box27686_30_gram1341 box27686_30_gram1342
private theorem box27686_30_gram1340_checked : box27686_30_gram1340.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1338_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1340_run box27686_30_gram1340_left_eq box27686_30_gram1340_right_eq box27686_30_gram1341_checked box27686_30_gram1342_checked

def box27686_30_gram1338 : Tree 12 := .split 8 0x4351a94197419541917375a154a1a471 3 7 (57003352704467) box27686_30_gram1339 box27686_30_gram1340
private theorem box27686_30_gram1338_checked : box27686_30_gram1338.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1337_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1338_run box27686_30_gram1338_left_eq box27686_30_gram1338_right_eq box27686_30_gram1339_checked box27686_30_gram1340_checked

private def box27686_30_gram1343_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1337_right.bind (run row27686Orientation.signs 3 0x4351547175a1))).map Grid.toRows)
private def box27686_30_gram1343_run0 : Option (Grid 12) := box27686_30_gram1343_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1343_run0_eq : (box27686_30_gram1337_right.bind (run row27686Orientation.signs 3 0x4351547175a1)) = box27686_30_gram1343_run0 := by decide +kernel

private theorem box27686_30_gram1343_run : box27686_30_gram1337_right.bind (run row27686Orientation.signs 3 0x4351547175a1) = box27686_30_gram1343_run0 :=
  box27686_30_gram1343_run0_eq

private def box27686_30_gram1343_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1343_run0 0 0 3 7 (57003352704467) false).map Grid.toRows)
private def box27686_30_gram1343_left : Option (Grid 12) := box27686_30_gram1343_leftRows.map Grid.ofRows
private theorem box27686_30_gram1343_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1343_run0 0 0 3 7 (57003352704467) false = box27686_30_gram1343_left := by decide +kernel

private def box27686_30_gram1343_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1343_run0 0 0 3 7 (57003352704467) true).map Grid.toRows)
private def box27686_30_gram1343_right : Option (Grid 12) := box27686_30_gram1343_rightRows.map Grid.ofRows
private theorem box27686_30_gram1343_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1343_run0 0 0 3 7 (57003352704467) true = box27686_30_gram1343_right := by decide +kernel

private def box27686_30_gram1344_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1343_left.bind (run row27686Orientation.signs 21 0xa981a9719871973181907194917497839173807387a181909810917497839830807387a187a3a3717031))).map Grid.toRows)
private def box27686_30_gram1344_run0 : Option (Grid 12) := box27686_30_gram1344_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1344_run0_eq : (box27686_30_gram1343_left.bind (run row27686Orientation.signs 21 0xa981a9719871973181907194917497839173807387a181909810917497839830807387a187a3a3717031)) = box27686_30_gram1344_run0 := by decide +kernel

private theorem box27686_30_gram1344_run : box27686_30_gram1343_left.bind (run row27686Orientation.signs 21 0xa981a9719871973181907194917497839173807387a181909810917497839830807387a187a3a3717031) = box27686_30_gram1344_run0 :=
  box27686_30_gram1344_run0_eq

def box27686_30_gram1344 : Tree 12 := .close 21 0xa981a9719871973181907194917497839173807387a181909810917497839830807387a187a3a3717031
private theorem box27686_30_gram1344_checked : box27686_30_gram1344.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1343_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1344_run (by decide +kernel)

private def box27686_30_gram1345_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1343_right.bind (run row27686Orientation.signs 6 0x403187a38493a37143717031))).map Grid.toRows)
private def box27686_30_gram1345_run0 : Option (Grid 12) := box27686_30_gram1345_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1345_run0_eq : (box27686_30_gram1343_right.bind (run row27686Orientation.signs 6 0x403187a38493a37143717031)) = box27686_30_gram1345_run0 := by decide +kernel

private theorem box27686_30_gram1345_run : box27686_30_gram1343_right.bind (run row27686Orientation.signs 6 0x403187a38493a37143717031) = box27686_30_gram1345_run0 :=
  box27686_30_gram1345_run0_eq

private def box27686_30_gram1345_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1345_run0 0 0 1 10 (86013174373092) false).map Grid.toRows)
private def box27686_30_gram1345_left : Option (Grid 12) := box27686_30_gram1345_leftRows.map Grid.ofRows
private theorem box27686_30_gram1345_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1345_run0 0 0 1 10 (86013174373092) false = box27686_30_gram1345_left := by decide +kernel

private def box27686_30_gram1345_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1345_run0 0 0 1 10 (86013174373092) true).map Grid.toRows)
private def box27686_30_gram1345_right : Option (Grid 12) := box27686_30_gram1345_rightRows.map Grid.ofRows
private theorem box27686_30_gram1345_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1345_run0 0 0 1 10 (86013174373092) true = box27686_30_gram1345_right := by decide +kernel

private def box27686_30_gram1346_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1345_left.bind (run row27686Orientation.signs 9 0xa184817484718490983084a7807387a1a471))).map Grid.toRows)
private def box27686_30_gram1346_run0 : Option (Grid 12) := box27686_30_gram1346_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1346_run0_eq : (box27686_30_gram1345_left.bind (run row27686Orientation.signs 9 0xa184817484718490983084a7807387a1a471)) = box27686_30_gram1346_run0 := by decide +kernel

private theorem box27686_30_gram1346_run : box27686_30_gram1345_left.bind (run row27686Orientation.signs 9 0xa184817484718490983084a7807387a1a471) = box27686_30_gram1346_run0 :=
  box27686_30_gram1346_run0_eq

def box27686_30_gram1346 : Tree 12 := .close 9 0xa184817484718490983084a7807387a1a471
private theorem box27686_30_gram1346_checked : box27686_30_gram1346.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1345_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1346_run (by decide +kernel)

private def box27686_30_gram1347_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1345_right.bind (run row27686Orientation.signs 17 0x87a187919731819091809810917481749783847184a084909830a073807387a1a471))).map Grid.toRows)
private def box27686_30_gram1347_run0 : Option (Grid 12) := box27686_30_gram1347_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1347_run0_eq : (box27686_30_gram1345_right.bind (run row27686Orientation.signs 17 0x87a187919731819091809810917481749783847184a084909830a073807387a1a471)) = box27686_30_gram1347_run0 := by decide +kernel

private theorem box27686_30_gram1347_run : box27686_30_gram1345_right.bind (run row27686Orientation.signs 17 0x87a187919731819091809810917481749783847184a084909830a073807387a1a471) = box27686_30_gram1347_run0 :=
  box27686_30_gram1347_run0_eq

def box27686_30_gram1347 : Tree 12 := .close 17 0x87a187919731819091809810917481749783847184a084909830a073807387a1a471
private theorem box27686_30_gram1347_checked : box27686_30_gram1347.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1345_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1347_run (by decide +kernel)

def box27686_30_gram1345 : Tree 12 := .split 6 0x403187a38493a37143717031 1 10 (86013174373092) box27686_30_gram1346 box27686_30_gram1347
private theorem box27686_30_gram1345_checked : box27686_30_gram1345.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1343_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1345_run box27686_30_gram1345_left_eq box27686_30_gram1345_right_eq box27686_30_gram1346_checked box27686_30_gram1347_checked

def box27686_30_gram1343 : Tree 12 := .split 3 0x4351547175a1 3 7 (57003352704467) box27686_30_gram1344 box27686_30_gram1345
private theorem box27686_30_gram1343_checked : box27686_30_gram1343.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1337_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1343_run box27686_30_gram1343_left_eq box27686_30_gram1343_right_eq box27686_30_gram1344_checked box27686_30_gram1345_checked

def box27686_30_gram1337 : Tree 12 := .split 0 0x0 1 7 (-95592057053141) box27686_30_gram1338 box27686_30_gram1343
private theorem box27686_30_gram1337_checked : box27686_30_gram1337.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1336_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1337_run box27686_30_gram1337_left_eq box27686_30_gram1337_right_eq box27686_30_gram1338_checked box27686_30_gram1343_checked

private theorem box27686_30_gram1348_run : box27686_30_gram1336_right.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram1336_right :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram1336_right

private def box27686_30_gram1348_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1336_right 0 0 1 7 (-95592057053141) false).map Grid.toRows)
private def box27686_30_gram1348_left : Option (Grid 12) := box27686_30_gram1348_leftRows.map Grid.ofRows
private theorem box27686_30_gram1348_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1336_right 0 0 1 7 (-95592057053141) false = box27686_30_gram1348_left := by decide +kernel

private def box27686_30_gram1348_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1336_right 0 0 1 7 (-95592057053141) true).map Grid.toRows)
private def box27686_30_gram1348_right : Option (Grid 12) := box27686_30_gram1348_rightRows.map Grid.ofRows
private theorem box27686_30_gram1348_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1336_right 0 0 1 7 (-95592057053141) true = box27686_30_gram1348_right := by decide +kernel

private def box27686_30_gram1349_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1348_left.bind (run row27686Orientation.signs 7 0x4351a9419741917375a154a1a471))).map Grid.toRows)
private def box27686_30_gram1349_run0 : Option (Grid 12) := box27686_30_gram1349_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1349_run0_eq : (box27686_30_gram1348_left.bind (run row27686Orientation.signs 7 0x4351a9419741917375a154a1a471)) = box27686_30_gram1349_run0 := by decide +kernel

private theorem box27686_30_gram1349_run : box27686_30_gram1348_left.bind (run row27686Orientation.signs 7 0x4351a9419741917375a154a1a471) = box27686_30_gram1349_run0 :=
  box27686_30_gram1349_run0_eq

private def box27686_30_gram1349_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1349_run0 0 0 3 7 (57003352704467) false).map Grid.toRows)
private def box27686_30_gram1349_left : Option (Grid 12) := box27686_30_gram1349_leftRows.map Grid.ofRows
private theorem box27686_30_gram1349_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1349_run0 0 0 3 7 (57003352704467) false = box27686_30_gram1349_left := by decide +kernel

private def box27686_30_gram1349_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1349_run0 0 0 3 7 (57003352704467) true).map Grid.toRows)
private def box27686_30_gram1349_right : Option (Grid 12) := box27686_30_gram1349_rightRows.map Grid.ofRows
private theorem box27686_30_gram1349_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1349_run0 0 0 3 7 (57003352704467) true = box27686_30_gram1349_right := by decide +kernel

private def box27686_30_gram1350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1349_left.bind (run row27686Orientation.signs 4 0x4031507343717031))).map Grid.toRows)
private def box27686_30_gram1350_run0 : Option (Grid 12) := box27686_30_gram1350_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1350_run0_eq : (box27686_30_gram1349_left.bind (run row27686Orientation.signs 4 0x4031507343717031)) = box27686_30_gram1350_run0 := by decide +kernel

private theorem box27686_30_gram1350_run : box27686_30_gram1349_left.bind (run row27686Orientation.signs 4 0x4031507343717031) = box27686_30_gram1350_run0 :=
  box27686_30_gram1350_run0_eq

private def box27686_30_gram1350_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1350_run0 0 0 1 10 (108467895340888) false).map Grid.toRows)
private def box27686_30_gram1350_left : Option (Grid 12) := box27686_30_gram1350_leftRows.map Grid.ofRows
private theorem box27686_30_gram1350_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1350_run0 0 0 1 10 (108467895340888) false = box27686_30_gram1350_left := by decide +kernel

private def box27686_30_gram1350_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1350_run0 0 0 1 10 (108467895340888) true).map Grid.toRows)
private def box27686_30_gram1350_right : Option (Grid 12) := box27686_30_gram1350_rightRows.map Grid.ofRows
private theorem box27686_30_gram1350_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1350_run0 0 0 1 10 (108467895340888) true = box27686_30_gram1350_right := by decide +kernel

private def box27686_30_gram1351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1350_left.bind (run row27686Orientation.signs 16 0xa0949074a9839783a341a490a9809830a073807387a187a3a983a471a051a341))).map Grid.toRows)
private def box27686_30_gram1351_run0 : Option (Grid 12) := box27686_30_gram1351_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1351_run0_eq : (box27686_30_gram1350_left.bind (run row27686Orientation.signs 16 0xa0949074a9839783a341a490a9809830a073807387a187a3a983a471a051a341)) = box27686_30_gram1351_run0 := by decide +kernel

private theorem box27686_30_gram1351_run : box27686_30_gram1350_left.bind (run row27686Orientation.signs 16 0xa0949074a9839783a341a490a9809830a073807387a187a3a983a471a051a341) = box27686_30_gram1351_run0 :=
  box27686_30_gram1351_run0_eq

def box27686_30_gram1351 : Tree 12 := .close 16 0xa0949074a9839783a341a490a9809830a073807387a187a3a983a471a051a341
private theorem box27686_30_gram1351_checked : box27686_30_gram1351.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1350_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1351_run (by decide +kernel)

private def box27686_30_gram1352_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1350_right.bind (run row27686Orientation.signs 22 0x97319174978387a18193917391749783987398a09870a940974087a3a983a0738073a34187a3a471a051a341))).map Grid.toRows)
private def box27686_30_gram1352_run0 : Option (Grid 12) := box27686_30_gram1352_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1352_run0_eq : (box27686_30_gram1350_right.bind (run row27686Orientation.signs 22 0x97319174978387a18193917391749783987398a09870a940974087a3a983a0738073a34187a3a471a051a341)) = box27686_30_gram1352_run0 := by decide +kernel

private theorem box27686_30_gram1352_run : box27686_30_gram1350_right.bind (run row27686Orientation.signs 22 0x97319174978387a18193917391749783987398a09870a940974087a3a983a0738073a34187a3a471a051a341) = box27686_30_gram1352_run0 :=
  box27686_30_gram1352_run0_eq

def box27686_30_gram1352 : Tree 12 := .close 22 0x97319174978387a18193917391749783987398a09870a940974087a3a983a0738073a34187a3a471a051a341
private theorem box27686_30_gram1352_checked : box27686_30_gram1352.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1350_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1352_run (by decide +kernel)

def box27686_30_gram1350 : Tree 12 := .split 4 0x4031507343717031 1 10 (108467895340888) box27686_30_gram1351 box27686_30_gram1352
private theorem box27686_30_gram1350_checked : box27686_30_gram1350.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1349_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1350_run box27686_30_gram1350_left_eq box27686_30_gram1350_right_eq box27686_30_gram1351_checked box27686_30_gram1352_checked

private def box27686_30_gram1353_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1349_right.bind (run row27686Orientation.signs 4 0x9173507343717031))).map Grid.toRows)
private def box27686_30_gram1353_run0 : Option (Grid 12) := box27686_30_gram1353_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1353_run0_eq : (box27686_30_gram1349_right.bind (run row27686Orientation.signs 4 0x9173507343717031)) = box27686_30_gram1353_run0 := by decide +kernel

private theorem box27686_30_gram1353_run : box27686_30_gram1349_right.bind (run row27686Orientation.signs 4 0x9173507343717031) = box27686_30_gram1353_run0 :=
  box27686_30_gram1353_run0_eq

private def box27686_30_gram1353_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1353_run0 0 0 1 10 (108467895340888) false).map Grid.toRows)
private def box27686_30_gram1353_left : Option (Grid 12) := box27686_30_gram1353_leftRows.map Grid.ofRows
private theorem box27686_30_gram1353_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1353_run0 0 0 1 10 (108467895340888) false = box27686_30_gram1353_left := by decide +kernel

private def box27686_30_gram1353_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1353_run0 0 0 1 10 (108467895340888) true).map Grid.toRows)
private def box27686_30_gram1353_right : Option (Grid 12) := box27686_30_gram1353_rightRows.map Grid.ofRows
private theorem box27686_30_gram1353_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1353_run0 0 0 1 10 (108467895340888) true = box27686_30_gram1353_right := by decide +kernel

private def box27686_30_gram1354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1353_left.bind (run row27686Orientation.signs 19 0x31949174978387a187a098408493807387a084a0807384a787a3a073a341435154a1a471a051))).map Grid.toRows)
private def box27686_30_gram1354_run0 : Option (Grid 12) := box27686_30_gram1354_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1354_run0_eq : (box27686_30_gram1353_left.bind (run row27686Orientation.signs 19 0x31949174978387a187a098408493807387a084a0807384a787a3a073a341435154a1a471a051)) = box27686_30_gram1354_run0 := by decide +kernel

private theorem box27686_30_gram1354_run : box27686_30_gram1353_left.bind (run row27686Orientation.signs 19 0x31949174978387a187a098408493807387a084a0807384a787a3a073a341435154a1a471a051) = box27686_30_gram1354_run0 :=
  box27686_30_gram1354_run0_eq

def box27686_30_gram1354 : Tree 12 := .close 19 0x31949174978387a187a098408493807387a084a0807384a787a3a073a341435154a1a471a051
private theorem box27686_30_gram1354_checked : box27686_30_gram1354.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1353_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1354_run (by decide +kernel)

private def box27686_30_gram1355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1353_right.bind (run row27686Orientation.signs 32 0x10a990a8a0849174a98397839173807387a18741a34184a0a4908490a940984090a8a398a08498a38193a983978391738073a34187a0a4908490a940a0849174a98397838073a34187a084a0a49084909840a9838073a34187a084a0a490a9838073a34187a0a4908493a983807398a087a09830a98380739871a940974087a3a073a34140314351705154a1a471a051))).map Grid.toRows)
private def box27686_30_gram1355_run0 : Option (Grid 12) := box27686_30_gram1355_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1355_run0_eq : (box27686_30_gram1353_right.bind (run row27686Orientation.signs 32 0x10a990a8a0849174a98397839173807387a18741a34184a0a4908490a940984090a8a398a08498a38193a983978391738073a34187a0a4908490a940a0849174a98397838073a34187a084a0a49084909840a9838073a34187a084a0a490a9838073a34187a0a4908493a983807398a087a09830a98380739871a940974087a3a073a34140314351705154a1a471a051)) = box27686_30_gram1355_run0 := by decide +kernel

private def box27686_30_gram1355_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1355_run0.bind (run row27686Orientation.signs 32 0x10a990a8a0849174a98397839173807387a18741a34184a0a4908490a940984090a8a398a08498a38193a983978391738073a34187a0a4908490a940a0849174a98397838073a34187a084a0a4908490))).map Grid.toRows)
private def box27686_30_gram1355_run32 : Option (Grid 12) := box27686_30_gram1355_run32Rows.map Grid.ofRows
private theorem box27686_30_gram1355_run32_eq : (box27686_30_gram1355_run0.bind (run row27686Orientation.signs 32 0x10a990a8a0849174a98397839173807387a18741a34184a0a4908490a940984090a8a398a08498a38193a983978391738073a34187a0a4908490a940a0849174a98397838073a34187a084a0a4908490)) = box27686_30_gram1355_run32 := by decide +kernel

private def box27686_30_gram1355_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1355_run32.bind (run row27686Orientation.signs 8 0x10a990a8a0849174a983978391738073))).map Grid.toRows)
private def box27686_30_gram1355_run64 : Option (Grid 12) := box27686_30_gram1355_run64Rows.map Grid.ofRows
private theorem box27686_30_gram1355_run64_eq : (box27686_30_gram1355_run32.bind (run row27686Orientation.signs 8 0x10a990a8a0849174a983978391738073)) = box27686_30_gram1355_run64 := by decide +kernel

private theorem box27686_30_gram1355_run : box27686_30_gram1353_right.bind (run row27686Orientation.signs 72 0x10a990a8a0849174a98397839173807387a18741a34184a0a4908490a940984090a8a398a08498a38193a983978391738073a34187a0a4908490a940a0849174a98397838073a34187a084a0a49084909840a9838073a34187a084a0a490a9838073a34187a0a4908493a983807398a087a09830a98380739871a940974087a3a073a34140314351705154a1a471a051) = box27686_30_gram1355_run64 :=
  run_from_eq row27686Orientation.signs 32 40 0x10a990a8a0849174a98397839173807387a18741a34184a0a4908490a940984090a8a398a08498a38193a983978391738073a34187a0a4908490a940a0849174a98397838073a34187a084a0a49084909840a9838073a34187a084a0a490a9838073a34187a0a4908493a983807398a087a09830a98380739871a940974087a3a073a34140314351705154a1a471a051 box27686_30_gram1355_run0_eq (run_from_eq row27686Orientation.signs 32 8 0x10a990a8a0849174a98397839173807387a18741a34184a0a4908490a940984090a8a398a08498a38193a983978391738073a34187a0a4908490a940a0849174a98397838073a34187a084a0a4908490 box27686_30_gram1355_run32_eq (box27686_30_gram1355_run64_eq))

def box27686_30_gram1355 : Tree 12 := .close 72 0x10a990a8a0849174a98397839173807387a18741a34184a0a4908490a940984090a8a398a08498a38193a983978391738073a34187a0a4908490a940a0849174a98397838073a34187a084a0a49084909840a9838073a34187a084a0a490a9838073a34187a0a4908493a983807398a087a09830a98380739871a940974087a3a073a34140314351705154a1a471a051
private theorem box27686_30_gram1355_checked : box27686_30_gram1355.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1353_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1355_run (by decide +kernel)

def box27686_30_gram1353 : Tree 12 := .split 4 0x9173507343717031 1 10 (108467895340888) box27686_30_gram1354 box27686_30_gram1355
private theorem box27686_30_gram1353_checked : box27686_30_gram1353.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1349_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1353_run box27686_30_gram1353_left_eq box27686_30_gram1353_right_eq box27686_30_gram1354_checked box27686_30_gram1355_checked

def box27686_30_gram1349 : Tree 12 := .split 7 0x4351a9419741917375a154a1a471 3 7 (57003352704467) box27686_30_gram1350 box27686_30_gram1353
private theorem box27686_30_gram1349_checked : box27686_30_gram1349.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1348_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1349_run box27686_30_gram1349_left_eq box27686_30_gram1349_right_eq box27686_30_gram1350_checked box27686_30_gram1353_checked

private def box27686_30_gram1356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1348_right.bind (run row27686Orientation.signs 6 0x954143a775a154a1a471a371))).map Grid.toRows)
private def box27686_30_gram1356_run0 : Option (Grid 12) := box27686_30_gram1356_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1356_run0_eq : (box27686_30_gram1348_right.bind (run row27686Orientation.signs 6 0x954143a775a154a1a471a371)) = box27686_30_gram1356_run0 := by decide +kernel

private theorem box27686_30_gram1356_run : box27686_30_gram1348_right.bind (run row27686Orientation.signs 6 0x954143a775a154a1a471a371) = box27686_30_gram1356_run0 :=
  box27686_30_gram1356_run0_eq

private def box27686_30_gram1356_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1356_run0 0 0 3 7 (57003352704467) false).map Grid.toRows)
private def box27686_30_gram1356_left : Option (Grid 12) := box27686_30_gram1356_leftRows.map Grid.ofRows
private theorem box27686_30_gram1356_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1356_run0 0 0 3 7 (57003352704467) false = box27686_30_gram1356_left := by decide +kernel

private def box27686_30_gram1356_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1356_run0 0 0 3 7 (57003352704467) true).map Grid.toRows)
private def box27686_30_gram1356_right : Option (Grid 12) := box27686_30_gram1356_rightRows.map Grid.ofRows
private theorem box27686_30_gram1356_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1356_run0 0 0 3 7 (57003352704467) true = box27686_30_gram1356_right := by decide +kernel

private def box27686_30_gram1357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1356_left.bind (run row27686Orientation.signs 4 0x4031507343717031))).map Grid.toRows)
private def box27686_30_gram1357_run0 : Option (Grid 12) := box27686_30_gram1357_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1357_run0_eq : (box27686_30_gram1356_left.bind (run row27686Orientation.signs 4 0x4031507343717031)) = box27686_30_gram1357_run0 := by decide +kernel

private theorem box27686_30_gram1357_run : box27686_30_gram1356_left.bind (run row27686Orientation.signs 4 0x4031507343717031) = box27686_30_gram1357_run0 :=
  box27686_30_gram1357_run0_eq

private def box27686_30_gram1357_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1357_run0 0 0 1 10 (108467895340888) false).map Grid.toRows)
private def box27686_30_gram1357_left : Option (Grid 12) := box27686_30_gram1357_leftRows.map Grid.ofRows
private theorem box27686_30_gram1357_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1357_run0 0 0 1 10 (108467895340888) false = box27686_30_gram1357_left := by decide +kernel

private def box27686_30_gram1357_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1357_run0 0 0 1 10 (108467895340888) true).map Grid.toRows)
private def box27686_30_gram1357_right : Option (Grid 12) := box27686_30_gram1357_rightRows.map Grid.ofRows
private theorem box27686_30_gram1357_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1357_run0 0 0 1 10 (108467895340888) true = box27686_30_gram1357_right := by decide +kernel

private def box27686_30_gram1358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1357_left.bind (run row27686Orientation.signs 30 0x9731719491749783917387a181939783917387419840917484939783847198a084a0a9409830a9838473a073807387a1a34187a3a471a371a051a941))).map Grid.toRows)
private def box27686_30_gram1358_run0 : Option (Grid 12) := box27686_30_gram1358_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1358_run0_eq : (box27686_30_gram1357_left.bind (run row27686Orientation.signs 30 0x9731719491749783917387a181939783917387419840917484939783847198a084a0a9409830a9838473a073807387a1a34187a3a471a371a051a941)) = box27686_30_gram1358_run0 := by decide +kernel

private theorem box27686_30_gram1358_run : box27686_30_gram1357_left.bind (run row27686Orientation.signs 30 0x9731719491749783917387a181939783917387419840917484939783847198a084a0a9409830a9838473a073807387a1a34187a3a471a371a051a941) = box27686_30_gram1358_run0 :=
  box27686_30_gram1358_run0_eq

def box27686_30_gram1358 : Tree 12 := .close 30 0x9731719491749783917387a181939783917387419840917484939783847198a084a0a9409830a9838473a073807387a1a34187a3a471a371a051a941
private theorem box27686_30_gram1358_checked : box27686_30_gram1358.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1357_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1358_run (by decide +kernel)

private def box27686_30_gram1359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1357_right.bind (run row27686Orientation.signs 1 0xa941))).map Grid.toRows)
private def box27686_30_gram1359_run0 : Option (Grid 12) := box27686_30_gram1359_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1359_run0_eq : (box27686_30_gram1357_right.bind (run row27686Orientation.signs 1 0xa941)) = box27686_30_gram1359_run0 := by decide +kernel

private theorem box27686_30_gram1359_run : box27686_30_gram1357_right.bind (run row27686Orientation.signs 1 0xa941) = box27686_30_gram1359_run0 :=
  box27686_30_gram1359_run0_eq

private def box27686_30_gram1359_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1359_run0 0 0 1 7 (-84639442869885) false).map Grid.toRows)
private def box27686_30_gram1359_left : Option (Grid 12) := box27686_30_gram1359_leftRows.map Grid.ofRows
private theorem box27686_30_gram1359_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1359_run0 0 0 1 7 (-84639442869885) false = box27686_30_gram1359_left := by decide +kernel

private def box27686_30_gram1359_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1359_run0 0 0 1 7 (-84639442869885) true).map Grid.toRows)
private def box27686_30_gram1359_right : Option (Grid 12) := box27686_30_gram1359_rightRows.map Grid.ofRows
private theorem box27686_30_gram1359_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1359_run0 0 0 1 7 (-84639442869885) true = box27686_30_gram1359_right := by decide +kernel

private def box27686_30_gram1360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1359_left.bind (run row27686Orientation.signs 21 0x10a991a490a4a094917497a3a983a0739871a3414031a940974087a3a0739143a471a371437197317031))).map Grid.toRows)
private def box27686_30_gram1360_run0 : Option (Grid 12) := box27686_30_gram1360_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1360_run0_eq : (box27686_30_gram1359_left.bind (run row27686Orientation.signs 21 0x10a991a490a4a094917497a3a983a0739871a3414031a940974087a3a0739143a471a371437197317031)) = box27686_30_gram1360_run0 := by decide +kernel

private theorem box27686_30_gram1360_run : box27686_30_gram1359_left.bind (run row27686Orientation.signs 21 0x10a991a490a4a094917497a3a983a0739871a3414031a940974087a3a0739143a471a371437197317031) = box27686_30_gram1360_run0 :=
  box27686_30_gram1360_run0_eq

def box27686_30_gram1360 : Tree 12 := .close 21 0x10a991a490a4a094917497a3a983a0739871a3414031a940974087a3a0739143a471a371437197317031
private theorem box27686_30_gram1360_checked : box27686_30_gram1360.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1359_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1360_run (by decide +kernel)

private def box27686_30_gram1361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1359_right.bind (run row27686Orientation.signs 32 0x93a8a398a9749783987387a1a48197319174819397839873917387a19174819397839873917387a1917484938193a983978398739843847198409740914084a787a384937051a34197314031984084a787a380a38493a0735073914387a175a1a471a3714371))).map Grid.toRows)
private def box27686_30_gram1361_run0 : Option (Grid 12) := box27686_30_gram1361_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1361_run0_eq : (box27686_30_gram1359_right.bind (run row27686Orientation.signs 32 0x93a8a398a9749783987387a1a48197319174819397839873917387a19174819397839873917387a1917484938193a983978398739843847198409740914084a787a384937051a34197314031984084a787a380a38493a0735073914387a175a1a471a3714371)) = box27686_30_gram1361_run0 := by decide +kernel

private def box27686_30_gram1361_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1361_run0.bind (run row27686Orientation.signs 19 0x93a8a398a9749783987387a1a48197319174819397839873917387a191748193978398739173))).map Grid.toRows)
private def box27686_30_gram1361_run32 : Option (Grid 12) := box27686_30_gram1361_run32Rows.map Grid.ofRows
private theorem box27686_30_gram1361_run32_eq : (box27686_30_gram1361_run0.bind (run row27686Orientation.signs 19 0x93a8a398a9749783987387a1a48197319174819397839873917387a191748193978398739173)) = box27686_30_gram1361_run32 := by decide +kernel

private theorem box27686_30_gram1361_run : box27686_30_gram1359_right.bind (run row27686Orientation.signs 51 0x93a8a398a9749783987387a1a48197319174819397839873917387a19174819397839873917387a1917484938193a983978398739843847198409740914084a787a384937051a34197314031984084a787a380a38493a0735073914387a175a1a471a3714371) = box27686_30_gram1361_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x93a8a398a9749783987387a1a48197319174819397839873917387a19174819397839873917387a1917484938193a983978398739843847198409740914084a787a384937051a34197314031984084a787a380a38493a0735073914387a175a1a471a3714371 box27686_30_gram1361_run0_eq (box27686_30_gram1361_run32_eq)

def box27686_30_gram1361 : Tree 12 := .close 51 0x93a8a398a9749783987387a1a48197319174819397839873917387a19174819397839873917387a1917484938193a983978398739843847198409740914084a787a384937051a34197314031984084a787a380a38493a0735073914387a175a1a471a3714371
private theorem box27686_30_gram1361_checked : box27686_30_gram1361.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1359_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1361_run (by decide +kernel)

def box27686_30_gram1359 : Tree 12 := .split 1 0xa941 1 7 (-84639442869885) box27686_30_gram1360 box27686_30_gram1361
private theorem box27686_30_gram1359_checked : box27686_30_gram1359.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1357_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1359_run box27686_30_gram1359_left_eq box27686_30_gram1359_right_eq box27686_30_gram1360_checked box27686_30_gram1361_checked

def box27686_30_gram1357 : Tree 12 := .split 4 0x4031507343717031 1 10 (108467895340888) box27686_30_gram1358 box27686_30_gram1359
private theorem box27686_30_gram1357_checked : box27686_30_gram1357.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1356_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1357_run box27686_30_gram1357_left_eq box27686_30_gram1357_right_eq box27686_30_gram1358_checked box27686_30_gram1359_checked

private def box27686_30_gram1362_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1356_right.bind (run row27686Orientation.signs 4 0x4031507343717031))).map Grid.toRows)
private def box27686_30_gram1362_run0 : Option (Grid 12) := box27686_30_gram1362_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1362_run0_eq : (box27686_30_gram1356_right.bind (run row27686Orientation.signs 4 0x4031507343717031)) = box27686_30_gram1362_run0 := by decide +kernel

private theorem box27686_30_gram1362_run : box27686_30_gram1356_right.bind (run row27686Orientation.signs 4 0x4031507343717031) = box27686_30_gram1362_run0 :=
  box27686_30_gram1362_run0_eq

private def box27686_30_gram1362_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1362_run0 0 0 1 10 (108467895340888) false).map Grid.toRows)
private def box27686_30_gram1362_left : Option (Grid 12) := box27686_30_gram1362_leftRows.map Grid.ofRows
private theorem box27686_30_gram1362_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1362_run0 0 0 1 10 (108467895340888) false = box27686_30_gram1362_left := by decide +kernel

private def box27686_30_gram1362_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1362_run0 0 0 1 10 (108467895340888) true).map Grid.toRows)
private def box27686_30_gram1362_right : Option (Grid 12) := box27686_30_gram1362_rightRows.map Grid.ofRows
private theorem box27686_30_gram1362_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1362_run0 0 0 1 10 (108467895340888) true = box27686_30_gram1362_right := by decide +kernel

private def box27686_30_gram1363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1362_left.bind (run row27686Orientation.signs 24 0x91749783917387a18193978398739173874197318490981091749783847184a098308473807387a187a3a073a341a471))).map Grid.toRows)
private def box27686_30_gram1363_run0 : Option (Grid 12) := box27686_30_gram1363_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1363_run0_eq : (box27686_30_gram1362_left.bind (run row27686Orientation.signs 24 0x91749783917387a18193978398739173874197318490981091749783847184a098308473807387a187a3a073a341a471)) = box27686_30_gram1363_run0 := by decide +kernel

private theorem box27686_30_gram1363_run : box27686_30_gram1362_left.bind (run row27686Orientation.signs 24 0x91749783917387a18193978398739173874197318490981091749783847184a098308473807387a187a3a073a341a471) = box27686_30_gram1363_run0 :=
  box27686_30_gram1363_run0_eq

def box27686_30_gram1363 : Tree 12 := .close 24 0x91749783917387a18193978398739173874197318490981091749783847184a098308473807387a187a3a073a341a471
private theorem box27686_30_gram1363_checked : box27686_30_gram1363.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1362_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1363_run (by decide +kernel)

private def box27686_30_gram1364_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1362_right.bind (run row27686Orientation.signs 3 0x75a1a051a941))).map Grid.toRows)
private def box27686_30_gram1364_run0 : Option (Grid 12) := box27686_30_gram1364_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1364_run0_eq : (box27686_30_gram1362_right.bind (run row27686Orientation.signs 3 0x75a1a051a941)) = box27686_30_gram1364_run0 := by decide +kernel

private theorem box27686_30_gram1364_run : box27686_30_gram1362_right.bind (run row27686Orientation.signs 3 0x75a1a051a941) = box27686_30_gram1364_run0 :=
  box27686_30_gram1364_run0_eq

private def box27686_30_gram1364_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1364_run0 0 0 1 7 (-84639442869885) false).map Grid.toRows)
private def box27686_30_gram1364_left : Option (Grid 12) := box27686_30_gram1364_leftRows.map Grid.ofRows
private theorem box27686_30_gram1364_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1364_run0 0 0 1 7 (-84639442869885) false = box27686_30_gram1364_left := by decide +kernel

private def box27686_30_gram1364_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1364_run0 0 0 1 7 (-84639442869885) true).map Grid.toRows)
private def box27686_30_gram1364_right : Option (Grid 12) := box27686_30_gram1364_rightRows.map Grid.ofRows
private theorem box27686_30_gram1364_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1364_run0 0 0 1 7 (-84639442869885) true = box27686_30_gram1364_right := by decide +kernel

private def box27686_30_gram1365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1364_left.bind (run row27686Orientation.signs 28 0x93a8a39898a3a983a34198a0a940a0848493807387a1403198a0a940984084a787a380a38493a07398539543a4715471a371537143717031))).map Grid.toRows)
private def box27686_30_gram1365_run0 : Option (Grid 12) := box27686_30_gram1365_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1365_run0_eq : (box27686_30_gram1364_left.bind (run row27686Orientation.signs 28 0x93a8a39898a3a983a34198a0a940a0848493807387a1403198a0a940984084a787a380a38493a07398539543a4715471a371537143717031)) = box27686_30_gram1365_run0 := by decide +kernel

private theorem box27686_30_gram1365_run : box27686_30_gram1364_left.bind (run row27686Orientation.signs 28 0x93a8a39898a3a983a34198a0a940a0848493807387a1403198a0a940984084a787a380a38493a07398539543a4715471a371537143717031) = box27686_30_gram1365_run0 :=
  box27686_30_gram1365_run0_eq

def box27686_30_gram1365 : Tree 12 := .close 28 0x93a8a39898a3a983a34198a0a940a0848493807387a1403198a0a940984084a787a380a38493a07398539543a4715471a371537143717031
private theorem box27686_30_gram1365_checked : box27686_30_gram1365.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1364_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1365_run (by decide +kernel)

private def box27686_30_gram1366_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1364_right.bind (run row27686Orientation.signs 32 0x719881a77194917497839873917387a1874197319174819397839873917387a184a187419731917481939783917387a1849381939783984398a084a0a94087a38493a0738073a3414031984084a787a380a39143a4718471a37143717031))).map Grid.toRows)
private def box27686_30_gram1366_run0 : Option (Grid 12) := box27686_30_gram1366_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1366_run0_eq : (box27686_30_gram1364_right.bind (run row27686Orientation.signs 32 0x719881a77194917497839873917387a1874197319174819397839873917387a184a187419731917481939783917387a1849381939783984398a084a0a94087a38493a0738073a3414031984084a787a380a39143a4718471a37143717031)) = box27686_30_gram1366_run0 := by decide +kernel

private def box27686_30_gram1366_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1366_run0.bind (run row27686Orientation.signs 15 0x719881a77194917497839873917387a18741973191748193978398739173))).map Grid.toRows)
private def box27686_30_gram1366_run32 : Option (Grid 12) := box27686_30_gram1366_run32Rows.map Grid.ofRows
private theorem box27686_30_gram1366_run32_eq : (box27686_30_gram1366_run0.bind (run row27686Orientation.signs 15 0x719881a77194917497839873917387a18741973191748193978398739173)) = box27686_30_gram1366_run32 := by decide +kernel

private theorem box27686_30_gram1366_run : box27686_30_gram1364_right.bind (run row27686Orientation.signs 47 0x719881a77194917497839873917387a1874197319174819397839873917387a184a187419731917481939783917387a1849381939783984398a084a0a94087a38493a0738073a3414031984084a787a380a39143a4718471a37143717031) = box27686_30_gram1366_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x719881a77194917497839873917387a1874197319174819397839873917387a184a187419731917481939783917387a1849381939783984398a084a0a94087a38493a0738073a3414031984084a787a380a39143a4718471a37143717031 box27686_30_gram1366_run0_eq (box27686_30_gram1366_run32_eq)

def box27686_30_gram1366 : Tree 12 := .close 47 0x719881a77194917497839873917387a1874197319174819397839873917387a184a187419731917481939783917387a1849381939783984398a084a0a94087a38493a0738073a3414031984084a787a380a39143a4718471a37143717031
private theorem box27686_30_gram1366_checked : box27686_30_gram1366.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1364_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1366_run (by decide +kernel)

def box27686_30_gram1364 : Tree 12 := .split 3 0x75a1a051a941 1 7 (-84639442869885) box27686_30_gram1365 box27686_30_gram1366
private theorem box27686_30_gram1364_checked : box27686_30_gram1364.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1362_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1364_run box27686_30_gram1364_left_eq box27686_30_gram1364_right_eq box27686_30_gram1365_checked box27686_30_gram1366_checked

def box27686_30_gram1362 : Tree 12 := .split 4 0x4031507343717031 1 10 (108467895340888) box27686_30_gram1363 box27686_30_gram1364
private theorem box27686_30_gram1362_checked : box27686_30_gram1362.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1356_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1362_run box27686_30_gram1362_left_eq box27686_30_gram1362_right_eq box27686_30_gram1363_checked box27686_30_gram1364_checked

def box27686_30_gram1356 : Tree 12 := .split 6 0x954143a775a154a1a471a371 3 7 (57003352704467) box27686_30_gram1357 box27686_30_gram1362
private theorem box27686_30_gram1356_checked : box27686_30_gram1356.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1348_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1356_run box27686_30_gram1356_left_eq box27686_30_gram1356_right_eq box27686_30_gram1357_checked box27686_30_gram1362_checked

def box27686_30_gram1348 : Tree 12 := .split 0 0x0 1 7 (-95592057053141) box27686_30_gram1349 box27686_30_gram1356
private theorem box27686_30_gram1348_checked : box27686_30_gram1348.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1336_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1348_run box27686_30_gram1348_left_eq box27686_30_gram1348_right_eq box27686_30_gram1349_checked box27686_30_gram1356_checked

def box27686_30_gram1336 : Tree 12 := .split 0 0x0 1 10 (97240534856990) box27686_30_gram1337 box27686_30_gram1348
theorem box27686_30_gram1336_checked : box27686_30_gram1336.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1306_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1336_run box27686_30_gram1336_left_eq box27686_30_gram1336_right_eq box27686_30_gram1337_checked box27686_30_gram1348_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
