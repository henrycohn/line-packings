module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box29.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box29.Bounds

/-! # Gram checks for row 27686 on coherence interval 29

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_29_gram1276_run : box27686_29_gram1252_right.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram1252_right :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram1252_right

private def box27686_29_gram1276_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1252_right 0 0 1 10 (96827986068339) false).map Grid.toRows)
private def box27686_29_gram1276_left : Option (Grid 12) := box27686_29_gram1276_leftRows.map Grid.ofRows
private theorem box27686_29_gram1276_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1252_right 0 0 1 10 (96827986068339) false = box27686_29_gram1276_left := by decide +kernel

private def box27686_29_gram1276_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1252_right 0 0 1 10 (96827986068339) true).map Grid.toRows)
private def box27686_29_gram1276_right : Option (Grid 12) := box27686_29_gram1276_rightRows.map Grid.ofRows
private theorem box27686_29_gram1276_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1252_right 0 0 1 10 (96827986068339) true = box27686_29_gram1276_right := by decide +kernel

private theorem box27686_29_gram1277_run : box27686_29_gram1276_left.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram1276_left :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram1276_left

private def box27686_29_gram1277_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1276_left 0 0 1 7 (-95511602917857) false).map Grid.toRows)
private def box27686_29_gram1277_left : Option (Grid 12) := box27686_29_gram1277_leftRows.map Grid.ofRows
private theorem box27686_29_gram1277_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1276_left 0 0 1 7 (-95511602917857) false = box27686_29_gram1277_left := by decide +kernel

private def box27686_29_gram1277_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1276_left 0 0 1 7 (-95511602917857) true).map Grid.toRows)
private def box27686_29_gram1277_right : Option (Grid 12) := box27686_29_gram1277_rightRows.map Grid.ofRows
private theorem box27686_29_gram1277_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1276_left 0 0 1 7 (-95511602917857) true = box27686_29_gram1277_right := by decide +kernel

private def box27686_29_gram1278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1277_left.bind (run row27686Orientation.signs 7 0x4351a9419741917375a154a1a471))).map Grid.toRows)
private def box27686_29_gram1278_run0 : Option (Grid 12) := box27686_29_gram1278_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1278_run0_eq : (box27686_29_gram1277_left.bind (run row27686Orientation.signs 7 0x4351a9419741917375a154a1a471)) = box27686_29_gram1278_run0 := by decide +kernel

private theorem box27686_29_gram1278_run : box27686_29_gram1277_left.bind (run row27686Orientation.signs 7 0x4351a9419741917375a154a1a471) = box27686_29_gram1278_run0 :=
  box27686_29_gram1278_run0_eq

private def box27686_29_gram1278_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1278_run0 0 0 3 7 (56621790610040) false).map Grid.toRows)
private def box27686_29_gram1278_left : Option (Grid 12) := box27686_29_gram1278_leftRows.map Grid.ofRows
private theorem box27686_29_gram1278_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1278_run0 0 0 3 7 (56621790610040) false = box27686_29_gram1278_left := by decide +kernel

private def box27686_29_gram1278_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1278_run0 0 0 3 7 (56621790610040) true).map Grid.toRows)
private def box27686_29_gram1278_right : Option (Grid 12) := box27686_29_gram1278_rightRows.map Grid.ofRows
private theorem box27686_29_gram1278_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1278_run0 0 0 3 7 (56621790610040) true = box27686_29_gram1278_right := by decide +kernel

private def box27686_29_gram1279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1278_left.bind (run row27686Orientation.signs 12 0x81748490983084a78493807387a187a3a341403143717031))).map Grid.toRows)
private def box27686_29_gram1279_run0 : Option (Grid 12) := box27686_29_gram1279_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1279_run0_eq : (box27686_29_gram1278_left.bind (run row27686Orientation.signs 12 0x81748490983084a78493807387a187a3a341403143717031)) = box27686_29_gram1279_run0 := by decide +kernel

private theorem box27686_29_gram1279_run : box27686_29_gram1278_left.bind (run row27686Orientation.signs 12 0x81748490983084a78493807387a187a3a341403143717031) = box27686_29_gram1279_run0 :=
  box27686_29_gram1279_run0_eq

def box27686_29_gram1279 : Tree 12 := .close 12 0x81748490983084a78493807387a187a3a341403143717031
private theorem box27686_29_gram1279_checked : box27686_29_gram1279.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1278_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1279_run (by decide +kernel)

private def box27686_29_gram1280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1278_right.bind (run row27686Orientation.signs 4 0x4031507343717031))).map Grid.toRows)
private def box27686_29_gram1280_run0 : Option (Grid 12) := box27686_29_gram1280_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1280_run0_eq : (box27686_29_gram1278_right.bind (run row27686Orientation.signs 4 0x4031507343717031)) = box27686_29_gram1280_run0 := by decide +kernel

private theorem box27686_29_gram1280_run : box27686_29_gram1278_right.bind (run row27686Orientation.signs 4 0x4031507343717031) = box27686_29_gram1280_run0 :=
  box27686_29_gram1280_run0_eq

private def box27686_29_gram1280_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1280_run0 0 0 1 10 (85577842500922) false).map Grid.toRows)
private def box27686_29_gram1280_left : Option (Grid 12) := box27686_29_gram1280_leftRows.map Grid.ofRows
private theorem box27686_29_gram1280_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1280_run0 0 0 1 10 (85577842500922) false = box27686_29_gram1280_left := by decide +kernel

private def box27686_29_gram1280_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1280_run0 0 0 1 10 (85577842500922) true).map Grid.toRows)
private def box27686_29_gram1280_right : Option (Grid 12) := box27686_29_gram1280_rightRows.map Grid.ofRows
private theorem box27686_29_gram1280_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1280_run0 0 0 1 10 (85577842500922) true = box27686_29_gram1280_right := by decide +kernel

private def box27686_29_gram1281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1280_left.bind (run row27686Orientation.signs 10 0x84a084909830a073807387a187a3a471a051a341))).map Grid.toRows)
private def box27686_29_gram1281_run0 : Option (Grid 12) := box27686_29_gram1281_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1281_run0_eq : (box27686_29_gram1280_left.bind (run row27686Orientation.signs 10 0x84a084909830a073807387a187a3a471a051a341)) = box27686_29_gram1281_run0 := by decide +kernel

private theorem box27686_29_gram1281_run : box27686_29_gram1280_left.bind (run row27686Orientation.signs 10 0x84a084909830a073807387a187a3a471a051a341) = box27686_29_gram1281_run0 :=
  box27686_29_gram1281_run0_eq

def box27686_29_gram1281 : Tree 12 := .close 10 0x84a084909830a073807387a187a3a471a051a341
private theorem box27686_29_gram1281_checked : box27686_29_gram1281.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1280_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1281_run (by decide +kernel)

private def box27686_29_gram1282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1280_right.bind (run row27686Orientation.signs 20 0x913090a89174a9839783807387a19870a940974087a3a07380737051a34187a375a1a471a051a341))).map Grid.toRows)
private def box27686_29_gram1282_run0 : Option (Grid 12) := box27686_29_gram1282_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1282_run0_eq : (box27686_29_gram1280_right.bind (run row27686Orientation.signs 20 0x913090a89174a9839783807387a19870a940974087a3a07380737051a34187a375a1a471a051a341)) = box27686_29_gram1282_run0 := by decide +kernel

private theorem box27686_29_gram1282_run : box27686_29_gram1280_right.bind (run row27686Orientation.signs 20 0x913090a89174a9839783807387a19870a940974087a3a07380737051a34187a375a1a471a051a341) = box27686_29_gram1282_run0 :=
  box27686_29_gram1282_run0_eq

def box27686_29_gram1282 : Tree 12 := .close 20 0x913090a89174a9839783807387a19870a940974087a3a07380737051a34187a375a1a471a051a341
private theorem box27686_29_gram1282_checked : box27686_29_gram1282.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1280_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1282_run (by decide +kernel)

def box27686_29_gram1280 : Tree 12 := .split 4 0x4031507343717031 1 10 (85577842500922) box27686_29_gram1281 box27686_29_gram1282
private theorem box27686_29_gram1280_checked : box27686_29_gram1280.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1278_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1280_run box27686_29_gram1280_left_eq box27686_29_gram1280_right_eq box27686_29_gram1281_checked box27686_29_gram1282_checked

def box27686_29_gram1278 : Tree 12 := .split 7 0x4351a9419741917375a154a1a471 3 7 (56621790610040) box27686_29_gram1279 box27686_29_gram1280
private theorem box27686_29_gram1278_checked : box27686_29_gram1278.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1277_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1278_run box27686_29_gram1278_left_eq box27686_29_gram1278_right_eq box27686_29_gram1279_checked box27686_29_gram1280_checked

private theorem box27686_29_gram1283_run : box27686_29_gram1277_right.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram1277_right :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram1277_right

private def box27686_29_gram1283_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1277_right 0 0 3 7 (56621790610040) false).map Grid.toRows)
private def box27686_29_gram1283_left : Option (Grid 12) := box27686_29_gram1283_leftRows.map Grid.ofRows
private theorem box27686_29_gram1283_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1277_right 0 0 3 7 (56621790610040) false = box27686_29_gram1283_left := by decide +kernel

private def box27686_29_gram1283_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1277_right 0 0 3 7 (56621790610040) true).map Grid.toRows)
private def box27686_29_gram1283_right : Option (Grid 12) := box27686_29_gram1283_rightRows.map Grid.ofRows
private theorem box27686_29_gram1283_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1277_right 0 0 3 7 (56621790610040) true = box27686_29_gram1283_right := by decide +kernel

private def box27686_29_gram1284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1283_left.bind (run row27686Orientation.signs 17 0x71a8879381939873917387a1973181909810917497839830807387a187a3a3717031))).map Grid.toRows)
private def box27686_29_gram1284_run0 : Option (Grid 12) := box27686_29_gram1284_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1284_run0_eq : (box27686_29_gram1283_left.bind (run row27686Orientation.signs 17 0x71a8879381939873917387a1973181909810917497839830807387a187a3a3717031)) = box27686_29_gram1284_run0 := by decide +kernel

private theorem box27686_29_gram1284_run : box27686_29_gram1283_left.bind (run row27686Orientation.signs 17 0x71a8879381939873917387a1973181909810917497839830807387a187a3a3717031) = box27686_29_gram1284_run0 :=
  box27686_29_gram1284_run0_eq

def box27686_29_gram1284 : Tree 12 := .close 17 0x71a8879381939873917387a1973181909810917497839830807387a187a3a3717031
private theorem box27686_29_gram1284_checked : box27686_29_gram1284.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1283_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1284_run (by decide +kernel)

private def box27686_29_gram1285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1283_right.bind (run row27686Orientation.signs 5 0x87a38493a37143717031))).map Grid.toRows)
private def box27686_29_gram1285_run0 : Option (Grid 12) := box27686_29_gram1285_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1285_run0_eq : (box27686_29_gram1283_right.bind (run row27686Orientation.signs 5 0x87a38493a37143717031)) = box27686_29_gram1285_run0 := by decide +kernel

private theorem box27686_29_gram1285_run : box27686_29_gram1283_right.bind (run row27686Orientation.signs 5 0x87a38493a37143717031) = box27686_29_gram1285_run0 :=
  box27686_29_gram1285_run0_eq

private def box27686_29_gram1285_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1285_run0 0 0 1 10 (85577842500922) false).map Grid.toRows)
private def box27686_29_gram1285_left : Option (Grid 12) := box27686_29_gram1285_leftRows.map Grid.ofRows
private theorem box27686_29_gram1285_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1285_run0 0 0 1 10 (85577842500922) false = box27686_29_gram1285_left := by decide +kernel

private def box27686_29_gram1285_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1285_run0 0 0 1 10 (85577842500922) true).map Grid.toRows)
private def box27686_29_gram1285_right : Option (Grid 12) := box27686_29_gram1285_rightRows.map Grid.ofRows
private theorem box27686_29_gram1285_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1285_run0 0 0 1 10 (85577842500922) true = box27686_29_gram1285_right := by decide +kernel

private def box27686_29_gram1286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1285_left.bind (run row27686Orientation.signs 11 0xa184817484a1a48184718490983084a7807387a1a471))).map Grid.toRows)
private def box27686_29_gram1286_run0 : Option (Grid 12) := box27686_29_gram1286_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1286_run0_eq : (box27686_29_gram1285_left.bind (run row27686Orientation.signs 11 0xa184817484a1a48184718490983084a7807387a1a471)) = box27686_29_gram1286_run0 := by decide +kernel

private theorem box27686_29_gram1286_run : box27686_29_gram1285_left.bind (run row27686Orientation.signs 11 0xa184817484a1a48184718490983084a7807387a1a471) = box27686_29_gram1286_run0 :=
  box27686_29_gram1286_run0_eq

def box27686_29_gram1286 : Tree 12 := .close 11 0xa184817484a1a48184718490983084a7807387a1a471
private theorem box27686_29_gram1286_checked : box27686_29_gram1286.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1285_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1286_run (by decide +kernel)

private def box27686_29_gram1287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1285_right.bind (run row27686Orientation.signs 12 0xa981a971a9419731819091809810917497839830807387a1))).map Grid.toRows)
private def box27686_29_gram1287_run0 : Option (Grid 12) := box27686_29_gram1287_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1287_run0_eq : (box27686_29_gram1285_right.bind (run row27686Orientation.signs 12 0xa981a971a9419731819091809810917497839830807387a1)) = box27686_29_gram1287_run0 := by decide +kernel

private theorem box27686_29_gram1287_run : box27686_29_gram1285_right.bind (run row27686Orientation.signs 12 0xa981a971a9419731819091809810917497839830807387a1) = box27686_29_gram1287_run0 :=
  box27686_29_gram1287_run0_eq

def box27686_29_gram1287 : Tree 12 := .close 12 0xa981a971a9419731819091809810917497839830807387a1
private theorem box27686_29_gram1287_checked : box27686_29_gram1287.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1285_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1287_run (by decide +kernel)

def box27686_29_gram1285 : Tree 12 := .split 5 0x87a38493a37143717031 1 10 (85577842500922) box27686_29_gram1286 box27686_29_gram1287
private theorem box27686_29_gram1285_checked : box27686_29_gram1285.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1283_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1285_run box27686_29_gram1285_left_eq box27686_29_gram1285_right_eq box27686_29_gram1286_checked box27686_29_gram1287_checked

def box27686_29_gram1283 : Tree 12 := .split 0 0x0 3 7 (56621790610040) box27686_29_gram1284 box27686_29_gram1285
private theorem box27686_29_gram1283_checked : box27686_29_gram1283.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1277_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1283_run box27686_29_gram1283_left_eq box27686_29_gram1283_right_eq box27686_29_gram1284_checked box27686_29_gram1285_checked

def box27686_29_gram1277 : Tree 12 := .split 0 0x0 1 7 (-95511602917857) box27686_29_gram1278 box27686_29_gram1283
private theorem box27686_29_gram1277_checked : box27686_29_gram1277.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1276_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1277_run box27686_29_gram1277_left_eq box27686_29_gram1277_right_eq box27686_29_gram1278_checked box27686_29_gram1283_checked

private theorem box27686_29_gram1288_run : box27686_29_gram1276_right.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram1276_right :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram1276_right

private def box27686_29_gram1288_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1276_right 0 0 1 7 (-95511602917857) false).map Grid.toRows)
private def box27686_29_gram1288_left : Option (Grid 12) := box27686_29_gram1288_leftRows.map Grid.ofRows
private theorem box27686_29_gram1288_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1276_right 0 0 1 7 (-95511602917857) false = box27686_29_gram1288_left := by decide +kernel

private def box27686_29_gram1288_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1276_right 0 0 1 7 (-95511602917857) true).map Grid.toRows)
private def box27686_29_gram1288_right : Option (Grid 12) := box27686_29_gram1288_rightRows.map Grid.ofRows
private theorem box27686_29_gram1288_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1276_right 0 0 1 7 (-95511602917857) true = box27686_29_gram1288_right := by decide +kernel

private def box27686_29_gram1289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1288_left.bind (run row27686Orientation.signs 7 0x4351a9419741917375a154a1a471))).map Grid.toRows)
private def box27686_29_gram1289_run0 : Option (Grid 12) := box27686_29_gram1289_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1289_run0_eq : (box27686_29_gram1288_left.bind (run row27686Orientation.signs 7 0x4351a9419741917375a154a1a471)) = box27686_29_gram1289_run0 := by decide +kernel

private theorem box27686_29_gram1289_run : box27686_29_gram1288_left.bind (run row27686Orientation.signs 7 0x4351a9419741917375a154a1a471) = box27686_29_gram1289_run0 :=
  box27686_29_gram1289_run0_eq

private def box27686_29_gram1289_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1289_run0 0 0 3 7 (56621790610040) false).map Grid.toRows)
private def box27686_29_gram1289_left : Option (Grid 12) := box27686_29_gram1289_leftRows.map Grid.ofRows
private theorem box27686_29_gram1289_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1289_run0 0 0 3 7 (56621790610040) false = box27686_29_gram1289_left := by decide +kernel

private def box27686_29_gram1289_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1289_run0 0 0 3 7 (56621790610040) true).map Grid.toRows)
private def box27686_29_gram1289_right : Option (Grid 12) := box27686_29_gram1289_rightRows.map Grid.ofRows
private theorem box27686_29_gram1289_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1289_run0 0 0 3 7 (56621790610040) true = box27686_29_gram1289_right := by decide +kernel

private def box27686_29_gram1290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1289_left.bind (run row27686Orientation.signs 5 0x97404031507343717031))).map Grid.toRows)
private def box27686_29_gram1290_run0 : Option (Grid 12) := box27686_29_gram1290_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1290_run0_eq : (box27686_29_gram1289_left.bind (run row27686Orientation.signs 5 0x97404031507343717031)) = box27686_29_gram1290_run0 := by decide +kernel

private theorem box27686_29_gram1290_run : box27686_29_gram1289_left.bind (run row27686Orientation.signs 5 0x97404031507343717031) = box27686_29_gram1290_run0 :=
  box27686_29_gram1290_run0_eq

private def box27686_29_gram1290_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1290_run0 0 0 1 10 (108078129635756) false).map Grid.toRows)
private def box27686_29_gram1290_left : Option (Grid 12) := box27686_29_gram1290_leftRows.map Grid.ofRows
private theorem box27686_29_gram1290_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1290_run0 0 0 1 10 (108078129635756) false = box27686_29_gram1290_left := by decide +kernel

private def box27686_29_gram1290_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1290_run0 0 0 1 10 (108078129635756) true).map Grid.toRows)
private def box27686_29_gram1290_right : Option (Grid 12) := box27686_29_gram1290_rightRows.map Grid.ofRows
private theorem box27686_29_gram1290_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1290_run0 0 0 1 10 (108078129635756) true = box27686_29_gram1290_right := by decide +kernel

private def box27686_29_gram1291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1290_left.bind (run row27686Orientation.signs 22 0xa184817484a0a4908490a980a9409810917484939783a073807387a1a341987087a380a3a073a471a051a341))).map Grid.toRows)
private def box27686_29_gram1291_run0 : Option (Grid 12) := box27686_29_gram1291_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1291_run0_eq : (box27686_29_gram1290_left.bind (run row27686Orientation.signs 22 0xa184817484a0a4908490a980a9409810917484939783a073807387a1a341987087a380a3a073a471a051a341)) = box27686_29_gram1291_run0 := by decide +kernel

private theorem box27686_29_gram1291_run : box27686_29_gram1290_left.bind (run row27686Orientation.signs 22 0xa184817484a0a4908490a980a9409810917484939783a073807387a1a341987087a380a3a073a471a051a341) = box27686_29_gram1291_run0 :=
  box27686_29_gram1291_run0_eq

def box27686_29_gram1291 : Tree 12 := .close 22 0xa184817484a0a4908490a980a9409810917484939783a073807387a1a341987087a380a3a073a471a051a341
private theorem box27686_29_gram1291_checked : box27686_29_gram1291.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1290_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1291_run (by decide +kernel)

private def box27686_29_gram1292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1290_right.bind (run row27686Orientation.signs 19 0x9174978387a1819391739174978398a0a94087a3a983a07380739871a34187a3a471a051a341))).map Grid.toRows)
private def box27686_29_gram1292_run0 : Option (Grid 12) := box27686_29_gram1292_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1292_run0_eq : (box27686_29_gram1290_right.bind (run row27686Orientation.signs 19 0x9174978387a1819391739174978398a0a94087a3a983a07380739871a34187a3a471a051a341)) = box27686_29_gram1292_run0 := by decide +kernel

private theorem box27686_29_gram1292_run : box27686_29_gram1290_right.bind (run row27686Orientation.signs 19 0x9174978387a1819391739174978398a0a94087a3a983a07380739871a34187a3a471a051a341) = box27686_29_gram1292_run0 :=
  box27686_29_gram1292_run0_eq

def box27686_29_gram1292 : Tree 12 := .close 19 0x9174978387a1819391739174978398a0a94087a3a983a07380739871a34187a3a471a051a341
private theorem box27686_29_gram1292_checked : box27686_29_gram1292.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1290_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1292_run (by decide +kernel)

def box27686_29_gram1290 : Tree 12 := .split 5 0x97404031507343717031 1 10 (108078129635756) box27686_29_gram1291 box27686_29_gram1292
private theorem box27686_29_gram1290_checked : box27686_29_gram1290.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1289_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1290_run box27686_29_gram1290_left_eq box27686_29_gram1290_right_eq box27686_29_gram1291_checked box27686_29_gram1292_checked

private def box27686_29_gram1293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1289_right.bind (run row27686Orientation.signs 4 0x9173507343717031))).map Grid.toRows)
private def box27686_29_gram1293_run0 : Option (Grid 12) := box27686_29_gram1293_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1293_run0_eq : (box27686_29_gram1289_right.bind (run row27686Orientation.signs 4 0x9173507343717031)) = box27686_29_gram1293_run0 := by decide +kernel

private theorem box27686_29_gram1293_run : box27686_29_gram1289_right.bind (run row27686Orientation.signs 4 0x9173507343717031) = box27686_29_gram1293_run0 :=
  box27686_29_gram1293_run0_eq

private def box27686_29_gram1293_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1293_run0 0 0 1 10 (108078129635756) false).map Grid.toRows)
private def box27686_29_gram1293_left : Option (Grid 12) := box27686_29_gram1293_leftRows.map Grid.ofRows
private theorem box27686_29_gram1293_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1293_run0 0 0 1 10 (108078129635756) false = box27686_29_gram1293_left := by decide +kernel

private def box27686_29_gram1293_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1293_run0 0 0 1 10 (108078129635756) true).map Grid.toRows)
private def box27686_29_gram1293_right : Option (Grid 12) := box27686_29_gram1293_rightRows.map Grid.ofRows
private theorem box27686_29_gram1293_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1293_run0 0 0 1 10 (108078129635756) true = box27686_29_gram1293_right := by decide +kernel

private def box27686_29_gram1294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1293_left.bind (run row27686Orientation.signs 27 0x91749783987387a1874198a087a084a0849098308493a98380739870974084a787a3a0738073a341403187a34351a34154a1a471a051))).map Grid.toRows)
private def box27686_29_gram1294_run0 : Option (Grid 12) := box27686_29_gram1294_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1294_run0_eq : (box27686_29_gram1293_left.bind (run row27686Orientation.signs 27 0x91749783987387a1874198a087a084a0849098308493a98380739870974084a787a3a0738073a341403187a34351a34154a1a471a051)) = box27686_29_gram1294_run0 := by decide +kernel

private theorem box27686_29_gram1294_run : box27686_29_gram1293_left.bind (run row27686Orientation.signs 27 0x91749783987387a1874198a087a084a0849098308493a98380739870974084a787a3a0738073a341403187a34351a34154a1a471a051) = box27686_29_gram1294_run0 :=
  box27686_29_gram1294_run0_eq

def box27686_29_gram1294 : Tree 12 := .close 27 0x91749783987387a1874198a087a084a0849098308493a98380739870974084a787a3a0738073a341403187a34351a34154a1a471a051
private theorem box27686_29_gram1294_checked : box27686_29_gram1294.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1293_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1294_run (by decide +kernel)

private def box27686_29_gram1295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1293_right.bind (run row27686Orientation.signs 32 0x987387a19741913090a890a4a094917497a38193a98391738073a34187a0a490a940a398a084917498a3a98397838073a34187a0a4908490a9409840a9838073a34187a084a0a4908493a983807398a087a09830a983807387a3a073a3414031a940435154a1a471a051))).map Grid.toRows)
private def box27686_29_gram1295_run0 : Option (Grid 12) := box27686_29_gram1295_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1295_run0_eq : (box27686_29_gram1293_right.bind (run row27686Orientation.signs 32 0x987387a19741913090a890a4a094917497a38193a98391738073a34187a0a490a940a398a084917498a3a98397838073a34187a0a4908490a9409840a9838073a34187a084a0a4908493a983807398a087a09830a983807387a3a073a3414031a940435154a1a471a051)) = box27686_29_gram1295_run0 := by decide +kernel

private def box27686_29_gram1295_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1295_run0.bind (run row27686Orientation.signs 21 0x987387a19741913090a890a4a094917497a38193a98391738073a34187a0a490a940a398a084917498a3))).map Grid.toRows)
private def box27686_29_gram1295_run32 : Option (Grid 12) := box27686_29_gram1295_run32Rows.map Grid.ofRows
private theorem box27686_29_gram1295_run32_eq : (box27686_29_gram1295_run0.bind (run row27686Orientation.signs 21 0x987387a19741913090a890a4a094917497a38193a98391738073a34187a0a490a940a398a084917498a3)) = box27686_29_gram1295_run32 := by decide +kernel

private theorem box27686_29_gram1295_run : box27686_29_gram1293_right.bind (run row27686Orientation.signs 53 0x987387a19741913090a890a4a094917497a38193a98391738073a34187a0a490a940a398a084917498a3a98397838073a34187a0a4908490a9409840a9838073a34187a084a0a4908493a983807398a087a09830a983807387a3a073a3414031a940435154a1a471a051) = box27686_29_gram1295_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x987387a19741913090a890a4a094917497a38193a98391738073a34187a0a490a940a398a084917498a3a98397838073a34187a0a4908490a9409840a9838073a34187a084a0a4908493a983807398a087a09830a983807387a3a073a3414031a940435154a1a471a051 box27686_29_gram1295_run0_eq (box27686_29_gram1295_run32_eq)

def box27686_29_gram1295 : Tree 12 := .close 53 0x987387a19741913090a890a4a094917497a38193a98391738073a34187a0a490a940a398a084917498a3a98397838073a34187a0a4908490a9409840a9838073a34187a084a0a4908493a983807398a087a09830a983807387a3a073a3414031a940435154a1a471a051
private theorem box27686_29_gram1295_checked : box27686_29_gram1295.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1293_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1295_run (by decide +kernel)

def box27686_29_gram1293 : Tree 12 := .split 4 0x9173507343717031 1 10 (108078129635756) box27686_29_gram1294 box27686_29_gram1295
private theorem box27686_29_gram1293_checked : box27686_29_gram1293.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1289_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1293_run box27686_29_gram1293_left_eq box27686_29_gram1293_right_eq box27686_29_gram1294_checked box27686_29_gram1295_checked

def box27686_29_gram1289 : Tree 12 := .split 7 0x4351a9419741917375a154a1a471 3 7 (56621790610040) box27686_29_gram1290 box27686_29_gram1293
private theorem box27686_29_gram1289_checked : box27686_29_gram1289.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1288_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1289_run box27686_29_gram1289_left_eq box27686_29_gram1289_right_eq box27686_29_gram1290_checked box27686_29_gram1293_checked

private def box27686_29_gram1296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1288_right.bind (run row27686Orientation.signs 6 0x4351a941954175a154a1a471))).map Grid.toRows)
private def box27686_29_gram1296_run0 : Option (Grid 12) := box27686_29_gram1296_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1296_run0_eq : (box27686_29_gram1288_right.bind (run row27686Orientation.signs 6 0x4351a941954175a154a1a471)) = box27686_29_gram1296_run0 := by decide +kernel

private theorem box27686_29_gram1296_run : box27686_29_gram1288_right.bind (run row27686Orientation.signs 6 0x4351a941954175a154a1a471) = box27686_29_gram1296_run0 :=
  box27686_29_gram1296_run0_eq

private def box27686_29_gram1296_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1296_run0 0 0 3 7 (56621790610040) false).map Grid.toRows)
private def box27686_29_gram1296_left : Option (Grid 12) := box27686_29_gram1296_leftRows.map Grid.ofRows
private theorem box27686_29_gram1296_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1296_run0 0 0 3 7 (56621790610040) false = box27686_29_gram1296_left := by decide +kernel

private def box27686_29_gram1296_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1296_run0 0 0 3 7 (56621790610040) true).map Grid.toRows)
private def box27686_29_gram1296_right : Option (Grid 12) := box27686_29_gram1296_rightRows.map Grid.ofRows
private theorem box27686_29_gram1296_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1296_run0 0 0 3 7 (56621790610040) true = box27686_29_gram1296_right := by decide +kernel

private def box27686_29_gram1297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1296_left.bind (run row27686Orientation.signs 4 0x4031507343717031))).map Grid.toRows)
private def box27686_29_gram1297_run0 : Option (Grid 12) := box27686_29_gram1297_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1297_run0_eq : (box27686_29_gram1296_left.bind (run row27686Orientation.signs 4 0x4031507343717031)) = box27686_29_gram1297_run0 := by decide +kernel

private theorem box27686_29_gram1297_run : box27686_29_gram1296_left.bind (run row27686Orientation.signs 4 0x4031507343717031) = box27686_29_gram1297_run0 :=
  box27686_29_gram1297_run0_eq

private def box27686_29_gram1297_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1297_run0 0 0 1 10 (108078129635756) false).map Grid.toRows)
private def box27686_29_gram1297_left : Option (Grid 12) := box27686_29_gram1297_leftRows.map Grid.ofRows
private theorem box27686_29_gram1297_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1297_run0 0 0 1 10 (108078129635756) false = box27686_29_gram1297_left := by decide +kernel

private def box27686_29_gram1297_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1297_run0 0 0 1 10 (108078129635756) true).map Grid.toRows)
private def box27686_29_gram1297_right : Option (Grid 12) := box27686_29_gram1297_rightRows.map Grid.ofRows
private theorem box27686_29_gram1297_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1297_run0 0 0 1 10 (108078129635756) true = box27686_29_gram1297_right := by decide +kernel

private def box27686_29_gram1298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1297_left.bind (run row27686Orientation.signs 31 0x981091749783807387a180919174819397839173874184909840917484939783847198a084a0a9409830a9838473a073807387a1a34187a3a471a371a051))).map Grid.toRows)
private def box27686_29_gram1298_run0 : Option (Grid 12) := box27686_29_gram1298_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1298_run0_eq : (box27686_29_gram1297_left.bind (run row27686Orientation.signs 31 0x981091749783807387a180919174819397839173874184909840917484939783847198a084a0a9409830a9838473a073807387a1a34187a3a471a371a051)) = box27686_29_gram1298_run0 := by decide +kernel

private theorem box27686_29_gram1298_run : box27686_29_gram1297_left.bind (run row27686Orientation.signs 31 0x981091749783807387a180919174819397839173874184909840917484939783847198a084a0a9409830a9838473a073807387a1a34187a3a471a371a051) = box27686_29_gram1298_run0 :=
  box27686_29_gram1298_run0_eq

def box27686_29_gram1298 : Tree 12 := .close 31 0x981091749783807387a180919174819397839173874184909840917484939783847198a084a0a9409830a9838473a073807387a1a34187a3a471a371a051
private theorem box27686_29_gram1298_checked : box27686_29_gram1298.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1297_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1298_run (by decide +kernel)

private def box27686_29_gram1299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1297_right.bind (run row27686Orientation.signs 4 0x87a3a341a471a051))).map Grid.toRows)
private def box27686_29_gram1299_run0 : Option (Grid 12) := box27686_29_gram1299_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1299_run0_eq : (box27686_29_gram1297_right.bind (run row27686Orientation.signs 4 0x87a3a341a471a051)) = box27686_29_gram1299_run0 := by decide +kernel

private theorem box27686_29_gram1299_run : box27686_29_gram1297_right.bind (run row27686Orientation.signs 4 0x87a3a341a471a051) = box27686_29_gram1299_run0 :=
  box27686_29_gram1299_run0_eq

private def box27686_29_gram1299_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1299_run0 0 0 1 7 (-84480856542188) false).map Grid.toRows)
private def box27686_29_gram1299_left : Option (Grid 12) := box27686_29_gram1299_leftRows.map Grid.ofRows
private theorem box27686_29_gram1299_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1299_run0 0 0 1 7 (-84480856542188) false = box27686_29_gram1299_left := by decide +kernel

private def box27686_29_gram1299_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1299_run0 0 0 1 7 (-84480856542188) true).map Grid.toRows)
private def box27686_29_gram1299_right : Option (Grid 12) := box27686_29_gram1299_rightRows.map Grid.ofRows
private theorem box27686_29_gram1299_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1299_run0 0 0 1 7 (-84480856542188) true = box27686_29_gram1299_right := by decide +kernel

private def box27686_29_gram1300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1299_left.bind (run row27686Orientation.signs 17 0x10a991a4a094917497a3a983a341403198a0a9409810a07380739143a47143717031))).map Grid.toRows)
private def box27686_29_gram1300_run0 : Option (Grid 12) := box27686_29_gram1300_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1300_run0_eq : (box27686_29_gram1299_left.bind (run row27686Orientation.signs 17 0x10a991a4a094917497a3a983a341403198a0a9409810a07380739143a47143717031)) = box27686_29_gram1300_run0 := by decide +kernel

private theorem box27686_29_gram1300_run : box27686_29_gram1299_left.bind (run row27686Orientation.signs 17 0x10a991a4a094917497a3a983a341403198a0a9409810a07380739143a47143717031) = box27686_29_gram1300_run0 :=
  box27686_29_gram1300_run0_eq

def box27686_29_gram1300 : Tree 12 := .close 17 0x10a991a4a094917497a3a983a341403198a0a9409810a07380739143a47143717031
private theorem box27686_29_gram1300_checked : box27686_29_gram1300.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1299_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1300_run (by decide +kernel)

private def box27686_29_gram1301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1299_right.bind (run row27686Orientation.signs 32 0x7193978387a19174819397839873917387a197319174819397839873917387a1917481939783987398409740914087a384937051a341403184a0981084a7a0738073507397539543914387a175a1a4714371))).map Grid.toRows)
private def box27686_29_gram1301_run0 : Option (Grid 12) := box27686_29_gram1301_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1301_run0_eq : (box27686_29_gram1299_right.bind (run row27686Orientation.signs 32 0x7193978387a19174819397839873917387a197319174819397839873917387a1917481939783987398409740914087a384937051a341403184a0981084a7a0738073507397539543914387a175a1a4714371)) = box27686_29_gram1301_run0 := by decide +kernel

private def box27686_29_gram1301_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1301_run0.bind (run row27686Orientation.signs 9 0x7193978387a19174819397839873917387a1))).map Grid.toRows)
private def box27686_29_gram1301_run32 : Option (Grid 12) := box27686_29_gram1301_run32Rows.map Grid.ofRows
private theorem box27686_29_gram1301_run32_eq : (box27686_29_gram1301_run0.bind (run row27686Orientation.signs 9 0x7193978387a19174819397839873917387a1)) = box27686_29_gram1301_run32 := by decide +kernel

private theorem box27686_29_gram1301_run : box27686_29_gram1299_right.bind (run row27686Orientation.signs 41 0x7193978387a19174819397839873917387a197319174819397839873917387a1917481939783987398409740914087a384937051a341403184a0981084a7a0738073507397539543914387a175a1a4714371) = box27686_29_gram1301_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x7193978387a19174819397839873917387a197319174819397839873917387a1917481939783987398409740914087a384937051a341403184a0981084a7a0738073507397539543914387a175a1a4714371 box27686_29_gram1301_run0_eq (box27686_29_gram1301_run32_eq)

def box27686_29_gram1301 : Tree 12 := .close 41 0x7193978387a19174819397839873917387a197319174819397839873917387a1917481939783987398409740914087a384937051a341403184a0981084a7a0738073507397539543914387a175a1a4714371
private theorem box27686_29_gram1301_checked : box27686_29_gram1301.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1299_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1301_run (by decide +kernel)

def box27686_29_gram1299 : Tree 12 := .split 4 0x87a3a341a471a051 1 7 (-84480856542188) box27686_29_gram1300 box27686_29_gram1301
private theorem box27686_29_gram1299_checked : box27686_29_gram1299.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1297_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1299_run box27686_29_gram1299_left_eq box27686_29_gram1299_right_eq box27686_29_gram1300_checked box27686_29_gram1301_checked

def box27686_29_gram1297 : Tree 12 := .split 4 0x4031507343717031 1 10 (108078129635756) box27686_29_gram1298 box27686_29_gram1299
private theorem box27686_29_gram1297_checked : box27686_29_gram1297.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1296_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1297_run box27686_29_gram1297_left_eq box27686_29_gram1297_right_eq box27686_29_gram1298_checked box27686_29_gram1299_checked

private def box27686_29_gram1302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1296_right.bind (run row27686Orientation.signs 5 0x40318493507343717031))).map Grid.toRows)
private def box27686_29_gram1302_run0 : Option (Grid 12) := box27686_29_gram1302_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1302_run0_eq : (box27686_29_gram1296_right.bind (run row27686Orientation.signs 5 0x40318493507343717031)) = box27686_29_gram1302_run0 := by decide +kernel

private theorem box27686_29_gram1302_run : box27686_29_gram1296_right.bind (run row27686Orientation.signs 5 0x40318493507343717031) = box27686_29_gram1302_run0 :=
  box27686_29_gram1302_run0_eq

private def box27686_29_gram1302_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1302_run0 0 0 1 10 (108078129635756) false).map Grid.toRows)
private def box27686_29_gram1302_left : Option (Grid 12) := box27686_29_gram1302_leftRows.map Grid.ofRows
private theorem box27686_29_gram1302_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1302_run0 0 0 1 10 (108078129635756) false = box27686_29_gram1302_left := by decide +kernel

private def box27686_29_gram1302_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1302_run0 0 0 1 10 (108078129635756) true).map Grid.toRows)
private def box27686_29_gram1302_right : Option (Grid 12) := box27686_29_gram1302_rightRows.map Grid.ofRows
private theorem box27686_29_gram1302_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1302_run0 0 0 1 10 (108078129635756) true = box27686_29_gram1302_right := by decide +kernel

private def box27686_29_gram1303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1302_left.bind (run row27686Orientation.signs 31 0x7193978387a18741849091748193978398739173874197319031917497838471874198a084a084909180a9409830a073807387a187a3a471a371a051a341))).map Grid.toRows)
private def box27686_29_gram1303_run0 : Option (Grid 12) := box27686_29_gram1303_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1303_run0_eq : (box27686_29_gram1302_left.bind (run row27686Orientation.signs 31 0x7193978387a18741849091748193978398739173874197319031917497838471874198a084a084909180a9409830a073807387a187a3a471a371a051a341)) = box27686_29_gram1303_run0 := by decide +kernel

private theorem box27686_29_gram1303_run : box27686_29_gram1302_left.bind (run row27686Orientation.signs 31 0x7193978387a18741849091748193978398739173874197319031917497838471874198a084a084909180a9409830a073807387a187a3a471a371a051a341) = box27686_29_gram1303_run0 :=
  box27686_29_gram1303_run0_eq

def box27686_29_gram1303 : Tree 12 := .close 31 0x7193978387a18741849091748193978398739173874197319031917497838471874198a084a084909180a9409830a073807387a187a3a471a371a051a341
private theorem box27686_29_gram1303_checked : box27686_29_gram1303.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1302_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1303_run (by decide +kernel)

private def box27686_29_gram1304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1302_right.bind (run row27686Orientation.signs 2 0x75a1a051))).map Grid.toRows)
private def box27686_29_gram1304_run0 : Option (Grid 12) := box27686_29_gram1304_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1304_run0_eq : (box27686_29_gram1302_right.bind (run row27686Orientation.signs 2 0x75a1a051)) = box27686_29_gram1304_run0 := by decide +kernel

private theorem box27686_29_gram1304_run : box27686_29_gram1302_right.bind (run row27686Orientation.signs 2 0x75a1a051) = box27686_29_gram1304_run0 :=
  box27686_29_gram1304_run0_eq

private def box27686_29_gram1304_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1304_run0 0 0 1 7 (-84480856542188) false).map Grid.toRows)
private def box27686_29_gram1304_left : Option (Grid 12) := box27686_29_gram1304_leftRows.map Grid.ofRows
private theorem box27686_29_gram1304_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1304_run0 0 0 1 7 (-84480856542188) false = box27686_29_gram1304_left := by decide +kernel

private def box27686_29_gram1304_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1304_run0 0 0 1 7 (-84480856542188) true).map Grid.toRows)
private def box27686_29_gram1304_right : Option (Grid 12) := box27686_29_gram1304_rightRows.map Grid.ofRows
private theorem box27686_29_gram1304_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1304_run0 0 0 1 7 (-84480856542188) true = box27686_29_gram1304_right := by decide +kernel

private def box27686_29_gram1305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1304_left.bind (run row27686Orientation.signs 25 0x9431913090a4917497a3a983a341403198a0a940984084a787a380a384939173a07398539543a4715471a371537143717031))).map Grid.toRows)
private def box27686_29_gram1305_run0 : Option (Grid 12) := box27686_29_gram1305_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1305_run0_eq : (box27686_29_gram1304_left.bind (run row27686Orientation.signs 25 0x9431913090a4917497a3a983a341403198a0a940984084a787a380a384939173a07398539543a4715471a371537143717031)) = box27686_29_gram1305_run0 := by decide +kernel

private theorem box27686_29_gram1305_run : box27686_29_gram1304_left.bind (run row27686Orientation.signs 25 0x9431913090a4917497a3a983a341403198a0a940984084a787a380a384939173a07398539543a4715471a371537143717031) = box27686_29_gram1305_run0 :=
  box27686_29_gram1305_run0_eq

def box27686_29_gram1305 : Tree 12 := .close 25 0x9431913090a4917497a3a983a341403198a0a940984084a787a380a384939173a07398539543a4715471a371537143717031
private theorem box27686_29_gram1305_checked : box27686_29_gram1305.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1304_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1305_run (by decide +kernel)

private def box27686_29_gram1306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1304_right.bind (run row27686Orientation.signs 32 0x7193978387a19174819397839873917387a1917481939783917387a1874184a09174849381939783987398a0a940974087a38073a341403187a3a073975395439143a471a37143717031))).map Grid.toRows)
private def box27686_29_gram1306_run0 : Option (Grid 12) := box27686_29_gram1306_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1306_run0_eq : (box27686_29_gram1304_right.bind (run row27686Orientation.signs 32 0x7193978387a19174819397839873917387a1917481939783917387a1874184a09174849381939783987398a0a940974087a38073a341403187a3a073975395439143a471a37143717031)) = box27686_29_gram1306_run0 := by decide +kernel

private def box27686_29_gram1306_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1306_run0.bind (run row27686Orientation.signs 5 0x7193978387a191748193))).map Grid.toRows)
private def box27686_29_gram1306_run32 : Option (Grid 12) := box27686_29_gram1306_run32Rows.map Grid.ofRows
private theorem box27686_29_gram1306_run32_eq : (box27686_29_gram1306_run0.bind (run row27686Orientation.signs 5 0x7193978387a191748193)) = box27686_29_gram1306_run32 := by decide +kernel

private theorem box27686_29_gram1306_run : box27686_29_gram1304_right.bind (run row27686Orientation.signs 37 0x7193978387a19174819397839873917387a1917481939783917387a1874184a09174849381939783987398a0a940974087a38073a341403187a3a073975395439143a471a37143717031) = box27686_29_gram1306_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x7193978387a19174819397839873917387a1917481939783917387a1874184a09174849381939783987398a0a940974087a38073a341403187a3a073975395439143a471a37143717031 box27686_29_gram1306_run0_eq (box27686_29_gram1306_run32_eq)

def box27686_29_gram1306 : Tree 12 := .close 37 0x7193978387a19174819397839873917387a1917481939783917387a1874184a09174849381939783987398a0a940974087a38073a341403187a3a073975395439143a471a37143717031
private theorem box27686_29_gram1306_checked : box27686_29_gram1306.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1304_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1306_run (by decide +kernel)

def box27686_29_gram1304 : Tree 12 := .split 2 0x75a1a051 1 7 (-84480856542188) box27686_29_gram1305 box27686_29_gram1306
private theorem box27686_29_gram1304_checked : box27686_29_gram1304.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1302_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1304_run box27686_29_gram1304_left_eq box27686_29_gram1304_right_eq box27686_29_gram1305_checked box27686_29_gram1306_checked

def box27686_29_gram1302 : Tree 12 := .split 5 0x40318493507343717031 1 10 (108078129635756) box27686_29_gram1303 box27686_29_gram1304
private theorem box27686_29_gram1302_checked : box27686_29_gram1302.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1296_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1302_run box27686_29_gram1302_left_eq box27686_29_gram1302_right_eq box27686_29_gram1303_checked box27686_29_gram1304_checked

def box27686_29_gram1296 : Tree 12 := .split 6 0x4351a941954175a154a1a471 3 7 (56621790610040) box27686_29_gram1297 box27686_29_gram1302
private theorem box27686_29_gram1296_checked : box27686_29_gram1296.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1288_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1296_run box27686_29_gram1296_left_eq box27686_29_gram1296_right_eq box27686_29_gram1297_checked box27686_29_gram1302_checked

def box27686_29_gram1288 : Tree 12 := .split 0 0x0 1 7 (-95511602917857) box27686_29_gram1289 box27686_29_gram1296
private theorem box27686_29_gram1288_checked : box27686_29_gram1288.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1276_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1288_run box27686_29_gram1288_left_eq box27686_29_gram1288_right_eq box27686_29_gram1289_checked box27686_29_gram1296_checked

def box27686_29_gram1276 : Tree 12 := .split 0 0x0 1 10 (96827986068339) box27686_29_gram1277 box27686_29_gram1288
theorem box27686_29_gram1276_checked : box27686_29_gram1276.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1252_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1276_run box27686_29_gram1276_left_eq box27686_29_gram1276_right_eq box27686_29_gram1277_checked box27686_29_gram1288_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
