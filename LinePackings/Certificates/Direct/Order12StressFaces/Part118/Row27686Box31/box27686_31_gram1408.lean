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
private theorem box27686_31_gram1408_run : box27686_31_gram1378_right.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram1378_right :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram1378_right

private def box27686_31_gram1408_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1378_right 0 0 1 10 (97653386698533) false).map Grid.toRows)
private def box27686_31_gram1408_left : Option (Grid 12) := box27686_31_gram1408_leftRows.map Grid.ofRows
private theorem box27686_31_gram1408_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1378_right 0 0 1 10 (97653386698533) false = box27686_31_gram1408_left := by decide +kernel

private def box27686_31_gram1408_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1378_right 0 0 1 10 (97653386698533) true).map Grid.toRows)
private def box27686_31_gram1408_right : Option (Grid 12) := box27686_31_gram1408_rightRows.map Grid.ofRows
private theorem box27686_31_gram1408_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1378_right 0 0 1 10 (97653386698533) true = box27686_31_gram1408_right := by decide +kernel

private theorem box27686_31_gram1409_run : box27686_31_gram1408_left.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram1408_left :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram1408_left

private def box27686_31_gram1409_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1408_left 0 0 1 7 (-95671894793167) false).map Grid.toRows)
private def box27686_31_gram1409_left : Option (Grid 12) := box27686_31_gram1409_leftRows.map Grid.ofRows
private theorem box27686_31_gram1409_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1408_left 0 0 1 7 (-95671894793167) false = box27686_31_gram1409_left := by decide +kernel

private def box27686_31_gram1409_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1408_left 0 0 1 7 (-95671894793167) true).map Grid.toRows)
private def box27686_31_gram1409_right : Option (Grid 12) := box27686_31_gram1409_rightRows.map Grid.ofRows
private theorem box27686_31_gram1409_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1408_left 0 0 1 7 (-95671894793167) true = box27686_31_gram1409_right := by decide +kernel

private def box27686_31_gram1410_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1409_left.bind (run row27686Orientation.signs 7 0x4351a9419741917375a154a1a471))).map Grid.toRows)
private def box27686_31_gram1410_run0 : Option (Grid 12) := box27686_31_gram1410_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1410_run0_eq : (box27686_31_gram1409_left.bind (run row27686Orientation.signs 7 0x4351a9419741917375a154a1a471)) = box27686_31_gram1410_run0 := by decide +kernel

private theorem box27686_31_gram1410_run : box27686_31_gram1409_left.bind (run row27686Orientation.signs 7 0x4351a9419741917375a154a1a471) = box27686_31_gram1410_run0 :=
  box27686_31_gram1410_run0_eq

private def box27686_31_gram1410_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1410_run0 0 0 3 7 (57385793225457) false).map Grid.toRows)
private def box27686_31_gram1410_left : Option (Grid 12) := box27686_31_gram1410_leftRows.map Grid.ofRows
private theorem box27686_31_gram1410_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1410_run0 0 0 3 7 (57385793225457) false = box27686_31_gram1410_left := by decide +kernel

private def box27686_31_gram1410_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1410_run0 0 0 3 7 (57385793225457) true).map Grid.toRows)
private def box27686_31_gram1410_right : Option (Grid 12) := box27686_31_gram1410_rightRows.map Grid.ofRows
private theorem box27686_31_gram1410_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1410_run0 0 0 3 7 (57385793225457) true = box27686_31_gram1410_right := by decide +kernel

private def box27686_31_gram1411_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1410_left.bind (run row27686Orientation.signs 13 0x817484909870847084938473807387a187a3a341403143717031))).map Grid.toRows)
private def box27686_31_gram1411_run0 : Option (Grid 12) := box27686_31_gram1411_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1411_run0_eq : (box27686_31_gram1410_left.bind (run row27686Orientation.signs 13 0x817484909870847084938473807387a187a3a341403143717031)) = box27686_31_gram1411_run0 := by decide +kernel

private theorem box27686_31_gram1411_run : box27686_31_gram1410_left.bind (run row27686Orientation.signs 13 0x817484909870847084938473807387a187a3a341403143717031) = box27686_31_gram1411_run0 :=
  box27686_31_gram1411_run0_eq

def box27686_31_gram1411 : Tree 12 := .close 13 0x817484909870847084938473807387a187a3a341403143717031
private theorem box27686_31_gram1411_checked : box27686_31_gram1411.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1410_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1411_run (by decide +kernel)

private def box27686_31_gram1412_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1410_right.bind (run row27686Orientation.signs 6 0x974040319173507343717031))).map Grid.toRows)
private def box27686_31_gram1412_run0 : Option (Grid 12) := box27686_31_gram1412_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1412_run0_eq : (box27686_31_gram1410_right.bind (run row27686Orientation.signs 6 0x974040319173507343717031)) = box27686_31_gram1412_run0 := by decide +kernel

private theorem box27686_31_gram1412_run : box27686_31_gram1410_right.bind (run row27686Orientation.signs 6 0x974040319173507343717031) = box27686_31_gram1412_run0 :=
  box27686_31_gram1412_run0_eq

private def box27686_31_gram1412_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1412_run0 0 0 1 10 (86448839603442) false).map Grid.toRows)
private def box27686_31_gram1412_left : Option (Grid 12) := box27686_31_gram1412_leftRows.map Grid.ofRows
private theorem box27686_31_gram1412_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1412_run0 0 0 1 10 (86448839603442) false = box27686_31_gram1412_left := by decide +kernel

private def box27686_31_gram1412_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1412_run0 0 0 1 10 (86448839603442) true).map Grid.toRows)
private def box27686_31_gram1412_right : Option (Grid 12) := box27686_31_gram1412_rightRows.map Grid.ofRows
private theorem box27686_31_gram1412_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1412_run0 0 0 1 10 (86448839603442) true = box27686_31_gram1412_right := by decide +kernel

private def box27686_31_gram1413_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1412_left.bind (run row27686Orientation.signs 17 0x913090a89174a9839783807387a19870a94087a3a0738073a34187a3a471a051a341))).map Grid.toRows)
private def box27686_31_gram1413_run0 : Option (Grid 12) := box27686_31_gram1413_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1413_run0_eq : (box27686_31_gram1412_left.bind (run row27686Orientation.signs 17 0x913090a89174a9839783807387a19870a94087a3a0738073a34187a3a471a051a341)) = box27686_31_gram1413_run0 := by decide +kernel

private theorem box27686_31_gram1413_run : box27686_31_gram1412_left.bind (run row27686Orientation.signs 17 0x913090a89174a9839783807387a19870a94087a3a0738073a34187a3a471a051a341) = box27686_31_gram1413_run0 :=
  box27686_31_gram1413_run0_eq

def box27686_31_gram1413 : Tree 12 := .close 17 0x913090a89174a9839783807387a19870a94087a3a0738073a34187a3a471a051a341
private theorem box27686_31_gram1413_checked : box27686_31_gram1413.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1412_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1413_run (by decide +kernel)

private def box27686_31_gram1414_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1412_right.bind (run row27686Orientation.signs 18 0x9174978387a187a08073984187a084a0983084938073987184a787a3a073a341a471a051))).map Grid.toRows)
private def box27686_31_gram1414_run0 : Option (Grid 12) := box27686_31_gram1414_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1414_run0_eq : (box27686_31_gram1412_right.bind (run row27686Orientation.signs 18 0x9174978387a187a08073984187a084a0983084938073987184a787a3a073a341a471a051)) = box27686_31_gram1414_run0 := by decide +kernel

private theorem box27686_31_gram1414_run : box27686_31_gram1412_right.bind (run row27686Orientation.signs 18 0x9174978387a187a08073984187a084a0983084938073987184a787a3a073a341a471a051) = box27686_31_gram1414_run0 :=
  box27686_31_gram1414_run0_eq

def box27686_31_gram1414 : Tree 12 := .close 18 0x9174978387a187a08073984187a084a0983084938073987184a787a3a073a341a471a051
private theorem box27686_31_gram1414_checked : box27686_31_gram1414.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1412_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1414_run (by decide +kernel)

def box27686_31_gram1412 : Tree 12 := .split 6 0x974040319173507343717031 1 10 (86448839603442) box27686_31_gram1413 box27686_31_gram1414
private theorem box27686_31_gram1412_checked : box27686_31_gram1412.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1410_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram1412_run box27686_31_gram1412_left_eq box27686_31_gram1412_right_eq box27686_31_gram1413_checked box27686_31_gram1414_checked

def box27686_31_gram1410 : Tree 12 := .split 7 0x4351a9419741917375a154a1a471 3 7 (57385793225457) box27686_31_gram1411 box27686_31_gram1412
private theorem box27686_31_gram1410_checked : box27686_31_gram1410.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1409_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram1410_run box27686_31_gram1410_left_eq box27686_31_gram1410_right_eq box27686_31_gram1411_checked box27686_31_gram1412_checked

private def box27686_31_gram1415_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1409_right.bind (run row27686Orientation.signs 3 0x435154a1a471))).map Grid.toRows)
private def box27686_31_gram1415_run0 : Option (Grid 12) := box27686_31_gram1415_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1415_run0_eq : (box27686_31_gram1409_right.bind (run row27686Orientation.signs 3 0x435154a1a471)) = box27686_31_gram1415_run0 := by decide +kernel

private theorem box27686_31_gram1415_run : box27686_31_gram1409_right.bind (run row27686Orientation.signs 3 0x435154a1a471) = box27686_31_gram1415_run0 :=
  box27686_31_gram1415_run0_eq

private def box27686_31_gram1415_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1415_run0 0 0 3 7 (57385793225457) false).map Grid.toRows)
private def box27686_31_gram1415_left : Option (Grid 12) := box27686_31_gram1415_leftRows.map Grid.ofRows
private theorem box27686_31_gram1415_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1415_run0 0 0 3 7 (57385793225457) false = box27686_31_gram1415_left := by decide +kernel

private def box27686_31_gram1415_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1415_run0 0 0 3 7 (57385793225457) true).map Grid.toRows)
private def box27686_31_gram1415_right : Option (Grid 12) := box27686_31_gram1415_rightRows.map Grid.ofRows
private theorem box27686_31_gram1415_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1415_run0 0 0 3 7 (57385793225457) true = box27686_31_gram1415_right := by decide +kernel

private def box27686_31_gram1416_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1415_left.bind (run row27686Orientation.signs 16 0x7193978387a191748193978391739810917497839830807387a187a3a3717031))).map Grid.toRows)
private def box27686_31_gram1416_run0 : Option (Grid 12) := box27686_31_gram1416_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1416_run0_eq : (box27686_31_gram1415_left.bind (run row27686Orientation.signs 16 0x7193978387a191748193978391739810917497839830807387a187a3a3717031)) = box27686_31_gram1416_run0 := by decide +kernel

private theorem box27686_31_gram1416_run : box27686_31_gram1415_left.bind (run row27686Orientation.signs 16 0x7193978387a191748193978391739810917497839830807387a187a3a3717031) = box27686_31_gram1416_run0 :=
  box27686_31_gram1416_run0_eq

def box27686_31_gram1416 : Tree 12 := .close 16 0x7193978387a191748193978391739810917497839830807387a187a3a3717031
private theorem box27686_31_gram1416_checked : box27686_31_gram1416.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1415_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1416_run (by decide +kernel)

private def box27686_31_gram1417_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1415_right.bind (run row27686Orientation.signs 6 0x403187a38493a37143717031))).map Grid.toRows)
private def box27686_31_gram1417_run0 : Option (Grid 12) := box27686_31_gram1417_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1417_run0_eq : (box27686_31_gram1415_right.bind (run row27686Orientation.signs 6 0x403187a38493a37143717031)) = box27686_31_gram1417_run0 := by decide +kernel

private theorem box27686_31_gram1417_run : box27686_31_gram1415_right.bind (run row27686Orientation.signs 6 0x403187a38493a37143717031) = box27686_31_gram1417_run0 :=
  box27686_31_gram1417_run0_eq

private def box27686_31_gram1417_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1417_run0 0 0 1 10 (86448839603442) false).map Grid.toRows)
private def box27686_31_gram1417_left : Option (Grid 12) := box27686_31_gram1417_leftRows.map Grid.ofRows
private theorem box27686_31_gram1417_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1417_run0 0 0 1 10 (86448839603442) false = box27686_31_gram1417_left := by decide +kernel

private def box27686_31_gram1417_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1417_run0 0 0 1 10 (86448839603442) true).map Grid.toRows)
private def box27686_31_gram1417_right : Option (Grid 12) := box27686_31_gram1417_rightRows.map Grid.ofRows
private theorem box27686_31_gram1417_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1417_run0 0 0 1 10 (86448839603442) true = box27686_31_gram1417_right := by decide +kernel

private def box27686_31_gram1418_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1417_left.bind (run row27686Orientation.signs 10 0xa184817484a184718490983084a7807387a1a471))).map Grid.toRows)
private def box27686_31_gram1418_run0 : Option (Grid 12) := box27686_31_gram1418_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1418_run0_eq : (box27686_31_gram1417_left.bind (run row27686Orientation.signs 10 0xa184817484a184718490983084a7807387a1a471)) = box27686_31_gram1418_run0 := by decide +kernel

private theorem box27686_31_gram1418_run : box27686_31_gram1417_left.bind (run row27686Orientation.signs 10 0xa184817484a184718490983084a7807387a1a471) = box27686_31_gram1418_run0 :=
  box27686_31_gram1418_run0_eq

def box27686_31_gram1418 : Tree 12 := .close 10 0xa184817484a184718490983084a7807387a1a471
private theorem box27686_31_gram1418_checked : box27686_31_gram1418.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1417_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1418_run (by decide +kernel)

private def box27686_31_gram1419_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1417_right.bind (run row27686Orientation.signs 12 0x987387a1973181909810917497839830807387a187a3a341))).map Grid.toRows)
private def box27686_31_gram1419_run0 : Option (Grid 12) := box27686_31_gram1419_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1419_run0_eq : (box27686_31_gram1417_right.bind (run row27686Orientation.signs 12 0x987387a1973181909810917497839830807387a187a3a341)) = box27686_31_gram1419_run0 := by decide +kernel

private theorem box27686_31_gram1419_run : box27686_31_gram1417_right.bind (run row27686Orientation.signs 12 0x987387a1973181909810917497839830807387a187a3a341) = box27686_31_gram1419_run0 :=
  box27686_31_gram1419_run0_eq

def box27686_31_gram1419 : Tree 12 := .close 12 0x987387a1973181909810917497839830807387a187a3a341
private theorem box27686_31_gram1419_checked : box27686_31_gram1419.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1417_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1419_run (by decide +kernel)

def box27686_31_gram1417 : Tree 12 := .split 6 0x403187a38493a37143717031 1 10 (86448839603442) box27686_31_gram1418 box27686_31_gram1419
private theorem box27686_31_gram1417_checked : box27686_31_gram1417.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1415_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram1417_run box27686_31_gram1417_left_eq box27686_31_gram1417_right_eq box27686_31_gram1418_checked box27686_31_gram1419_checked

def box27686_31_gram1415 : Tree 12 := .split 3 0x435154a1a471 3 7 (57385793225457) box27686_31_gram1416 box27686_31_gram1417
private theorem box27686_31_gram1415_checked : box27686_31_gram1415.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1409_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram1415_run box27686_31_gram1415_left_eq box27686_31_gram1415_right_eq box27686_31_gram1416_checked box27686_31_gram1417_checked

def box27686_31_gram1409 : Tree 12 := .split 0 0x0 1 7 (-95671894793167) box27686_31_gram1410 box27686_31_gram1415
private theorem box27686_31_gram1409_checked : box27686_31_gram1409.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1408_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram1409_run box27686_31_gram1409_left_eq box27686_31_gram1409_right_eq box27686_31_gram1410_checked box27686_31_gram1415_checked

private theorem box27686_31_gram1420_run : box27686_31_gram1408_right.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram1408_right :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram1408_right

private def box27686_31_gram1420_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1408_right 0 0 1 7 (-95671894793167) false).map Grid.toRows)
private def box27686_31_gram1420_left : Option (Grid 12) := box27686_31_gram1420_leftRows.map Grid.ofRows
private theorem box27686_31_gram1420_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1408_right 0 0 1 7 (-95671894793167) false = box27686_31_gram1420_left := by decide +kernel

private def box27686_31_gram1420_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1408_right 0 0 1 7 (-95671894793167) true).map Grid.toRows)
private def box27686_31_gram1420_right : Option (Grid 12) := box27686_31_gram1420_rightRows.map Grid.ofRows
private theorem box27686_31_gram1420_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1408_right 0 0 1 7 (-95671894793167) true = box27686_31_gram1420_right := by decide +kernel

private def box27686_31_gram1421_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1420_left.bind (run row27686Orientation.signs 5 0x4351a94175a154a1a471))).map Grid.toRows)
private def box27686_31_gram1421_run0 : Option (Grid 12) := box27686_31_gram1421_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1421_run0_eq : (box27686_31_gram1420_left.bind (run row27686Orientation.signs 5 0x4351a94175a154a1a471)) = box27686_31_gram1421_run0 := by decide +kernel

private theorem box27686_31_gram1421_run : box27686_31_gram1420_left.bind (run row27686Orientation.signs 5 0x4351a94175a154a1a471) = box27686_31_gram1421_run0 :=
  box27686_31_gram1421_run0_eq

private def box27686_31_gram1421_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1421_run0 0 0 3 7 (57385793225457) false).map Grid.toRows)
private def box27686_31_gram1421_left : Option (Grid 12) := box27686_31_gram1421_leftRows.map Grid.ofRows
private theorem box27686_31_gram1421_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1421_run0 0 0 3 7 (57385793225457) false = box27686_31_gram1421_left := by decide +kernel

private def box27686_31_gram1421_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1421_run0 0 0 3 7 (57385793225457) true).map Grid.toRows)
private def box27686_31_gram1421_right : Option (Grid 12) := box27686_31_gram1421_rightRows.map Grid.ofRows
private theorem box27686_31_gram1421_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1421_run0 0 0 3 7 (57385793225457) true = box27686_31_gram1421_right := by decide +kernel

private def box27686_31_gram1422_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1421_left.bind (run row27686Orientation.signs 4 0x4031507343717031))).map Grid.toRows)
private def box27686_31_gram1422_run0 : Option (Grid 12) := box27686_31_gram1422_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1422_run0_eq : (box27686_31_gram1421_left.bind (run row27686Orientation.signs 4 0x4031507343717031)) = box27686_31_gram1422_run0 := by decide +kernel

private theorem box27686_31_gram1422_run : box27686_31_gram1421_left.bind (run row27686Orientation.signs 4 0x4031507343717031) = box27686_31_gram1422_run0 :=
  box27686_31_gram1422_run0_eq

private def box27686_31_gram1422_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1422_run0 0 0 1 10 (108857933793623) false).map Grid.toRows)
private def box27686_31_gram1422_left : Option (Grid 12) := box27686_31_gram1422_leftRows.map Grid.ofRows
private theorem box27686_31_gram1422_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1422_run0 0 0 1 10 (108857933793623) false = box27686_31_gram1422_left := by decide +kernel

private def box27686_31_gram1422_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1422_run0 0 0 1 10 (108857933793623) true).map Grid.toRows)
private def box27686_31_gram1422_right : Option (Grid 12) := box27686_31_gram1422_rightRows.map Grid.ofRows
private theorem box27686_31_gram1422_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1422_run0 0 0 1 10 (108857933793623) true = box27686_31_gram1422_right := by decide +kernel

private def box27686_31_gram1423_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1422_left.bind (run row27686Orientation.signs 22 0xa1949174a9839783a481a34184a0a4908490a980918098308493a983a073807387a1a34187a3a471a051a341))).map Grid.toRows)
private def box27686_31_gram1423_run0 : Option (Grid 12) := box27686_31_gram1423_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1423_run0_eq : (box27686_31_gram1422_left.bind (run row27686Orientation.signs 22 0xa1949174a9839783a481a34184a0a4908490a980918098308493a983a073807387a1a34187a3a471a051a341)) = box27686_31_gram1423_run0 := by decide +kernel

private theorem box27686_31_gram1423_run : box27686_31_gram1422_left.bind (run row27686Orientation.signs 22 0xa1949174a9839783a481a34184a0a4908490a980918098308493a983a073807387a1a34187a3a471a051a341) = box27686_31_gram1423_run0 :=
  box27686_31_gram1423_run0_eq

def box27686_31_gram1423 : Tree 12 := .close 22 0xa1949174a9839783a481a34184a0a4908490a980918098308493a983a073807387a1a34187a3a471a051a341
private theorem box27686_31_gram1423_checked : box27686_31_gram1423.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1422_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1423_run (by decide +kernel)

private def box27686_31_gram1424_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1422_right.bind (run row27686Orientation.signs 26 0x9731719491749783917387a181939783917497a387a3a983a341a490a98398a0983091738073a94087a3a983a073a341a471a051))).map Grid.toRows)
private def box27686_31_gram1424_run0 : Option (Grid 12) := box27686_31_gram1424_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1424_run0_eq : (box27686_31_gram1422_right.bind (run row27686Orientation.signs 26 0x9731719491749783917387a181939783917497a387a3a983a341a490a98398a0983091738073a94087a3a983a073a341a471a051)) = box27686_31_gram1424_run0 := by decide +kernel

private theorem box27686_31_gram1424_run : box27686_31_gram1422_right.bind (run row27686Orientation.signs 26 0x9731719491749783917387a181939783917497a387a3a983a341a490a98398a0983091738073a94087a3a983a073a341a471a051) = box27686_31_gram1424_run0 :=
  box27686_31_gram1424_run0_eq

def box27686_31_gram1424 : Tree 12 := .close 26 0x9731719491749783917387a181939783917497a387a3a983a341a490a98398a0983091738073a94087a3a983a073a341a471a051
private theorem box27686_31_gram1424_checked : box27686_31_gram1424.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1422_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1424_run (by decide +kernel)

def box27686_31_gram1422 : Tree 12 := .split 4 0x4031507343717031 1 10 (108857933793623) box27686_31_gram1423 box27686_31_gram1424
private theorem box27686_31_gram1422_checked : box27686_31_gram1422.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1421_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram1422_run box27686_31_gram1422_left_eq box27686_31_gram1422_right_eq box27686_31_gram1423_checked box27686_31_gram1424_checked

private def box27686_31_gram1425_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1421_right.bind (run row27686Orientation.signs 3 0x507343717031))).map Grid.toRows)
private def box27686_31_gram1425_run0 : Option (Grid 12) := box27686_31_gram1425_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1425_run0_eq : (box27686_31_gram1421_right.bind (run row27686Orientation.signs 3 0x507343717031)) = box27686_31_gram1425_run0 := by decide +kernel

private theorem box27686_31_gram1425_run : box27686_31_gram1421_right.bind (run row27686Orientation.signs 3 0x507343717031) = box27686_31_gram1425_run0 :=
  box27686_31_gram1425_run0_eq

private def box27686_31_gram1425_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1425_run0 0 0 1 10 (108857933793623) false).map Grid.toRows)
private def box27686_31_gram1425_left : Option (Grid 12) := box27686_31_gram1425_leftRows.map Grid.ofRows
private theorem box27686_31_gram1425_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1425_run0 0 0 1 10 (108857933793623) false = box27686_31_gram1425_left := by decide +kernel

private def box27686_31_gram1425_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1425_run0 0 0 1 10 (108857933793623) true).map Grid.toRows)
private def box27686_31_gram1425_right : Option (Grid 12) := box27686_31_gram1425_rightRows.map Grid.ofRows
private theorem box27686_31_gram1425_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1425_run0 0 0 1 10 (108857933793623) true = box27686_31_gram1425_right := by decide +kernel

private def box27686_31_gram1426_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1425_left.bind (run row27686Orientation.signs 24 0x31949174978387a187a08073874187a084909840807387a084a084308493807387a3a073a3414031435154a1a471a051))).map Grid.toRows)
private def box27686_31_gram1426_run0 : Option (Grid 12) := box27686_31_gram1426_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1426_run0_eq : (box27686_31_gram1425_left.bind (run row27686Orientation.signs 24 0x31949174978387a187a08073874187a084909840807387a084a084308493807387a3a073a3414031435154a1a471a051)) = box27686_31_gram1426_run0 := by decide +kernel

private theorem box27686_31_gram1426_run : box27686_31_gram1425_left.bind (run row27686Orientation.signs 24 0x31949174978387a187a08073874187a084909840807387a084a084308493807387a3a073a3414031435154a1a471a051) = box27686_31_gram1426_run0 :=
  box27686_31_gram1426_run0_eq

def box27686_31_gram1426 : Tree 12 := .close 24 0x31949174978387a187a08073874187a084909840807387a084a084308493807387a3a073a3414031435154a1a471a051
private theorem box27686_31_gram1426_checked : box27686_31_gram1426.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1425_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1426_run (by decide +kernel)

private def box27686_31_gram1427_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1425_right.bind (run row27686Orientation.signs 30 0x819391739174978387a0807387a0807387a0807387a0807387a09840807387a084a084a7807387a0807387a38493a073a3414031435154a1a471a051))).map Grid.toRows)
private def box27686_31_gram1427_run0 : Option (Grid 12) := box27686_31_gram1427_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1427_run0_eq : (box27686_31_gram1425_right.bind (run row27686Orientation.signs 30 0x819391739174978387a0807387a0807387a0807387a0807387a09840807387a084a084a7807387a0807387a38493a073a3414031435154a1a471a051)) = box27686_31_gram1427_run0 := by decide +kernel

private theorem box27686_31_gram1427_run : box27686_31_gram1425_right.bind (run row27686Orientation.signs 30 0x819391739174978387a0807387a0807387a0807387a0807387a09840807387a084a084a7807387a0807387a38493a073a3414031435154a1a471a051) = box27686_31_gram1427_run0 :=
  box27686_31_gram1427_run0_eq

private def box27686_31_gram1427_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1427_run0 0 0 1 7 (-106546193237363) false).map Grid.toRows)
private def box27686_31_gram1427_left : Option (Grid 12) := box27686_31_gram1427_leftRows.map Grid.ofRows
private theorem box27686_31_gram1427_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1427_run0 0 0 1 7 (-106546193237363) false = box27686_31_gram1427_left := by decide +kernel

private def box27686_31_gram1427_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1427_run0 0 0 1 7 (-106546193237363) true).map Grid.toRows)
private def box27686_31_gram1427_right : Option (Grid 12) := box27686_31_gram1427_rightRows.map Grid.ofRows
private theorem box27686_31_gram1427_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1427_run0 0 0 1 7 (-106546193237363) true = box27686_31_gram1427_right := by decide +kernel

private def box27686_31_gram1428_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1427_left.bind (run row27686Orientation.signs 4 0x9074978387a17031))).map Grid.toRows)
private def box27686_31_gram1428_run0 : Option (Grid 12) := box27686_31_gram1428_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1428_run0_eq : (box27686_31_gram1427_left.bind (run row27686Orientation.signs 4 0x9074978387a17031)) = box27686_31_gram1428_run0 := by decide +kernel

private theorem box27686_31_gram1428_run : box27686_31_gram1427_left.bind (run row27686Orientation.signs 4 0x9074978387a17031) = box27686_31_gram1428_run0 :=
  box27686_31_gram1428_run0_eq

def box27686_31_gram1428 : Tree 12 := .close 4 0x9074978387a17031
private theorem box27686_31_gram1428_checked : box27686_31_gram1428.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1427_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1428_run (by decide +kernel)

private def box27686_31_gram1429_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1427_right.bind (run row27686Orientation.signs 5 0x9174978387a187418490))).map Grid.toRows)
private def box27686_31_gram1429_run0 : Option (Grid 12) := box27686_31_gram1429_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1429_run0_eq : (box27686_31_gram1427_right.bind (run row27686Orientation.signs 5 0x9174978387a187418490)) = box27686_31_gram1429_run0 := by decide +kernel

private theorem box27686_31_gram1429_run : box27686_31_gram1427_right.bind (run row27686Orientation.signs 5 0x9174978387a187418490) = box27686_31_gram1429_run0 :=
  box27686_31_gram1429_run0_eq

def box27686_31_gram1429 : Tree 12 := .close 5 0x9174978387a187418490
private theorem box27686_31_gram1429_checked : box27686_31_gram1429.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1427_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1429_run (by decide +kernel)

def box27686_31_gram1427 : Tree 12 := .split 30 0x819391739174978387a0807387a0807387a0807387a0807387a09840807387a084a084a7807387a0807387a38493a073a3414031435154a1a471a051 1 7 (-106546193237363) box27686_31_gram1428 box27686_31_gram1429
private theorem box27686_31_gram1427_checked : box27686_31_gram1427.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1425_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram1427_run box27686_31_gram1427_left_eq box27686_31_gram1427_right_eq box27686_31_gram1428_checked box27686_31_gram1429_checked

def box27686_31_gram1425 : Tree 12 := .split 3 0x507343717031 1 10 (108857933793623) box27686_31_gram1426 box27686_31_gram1427
private theorem box27686_31_gram1425_checked : box27686_31_gram1425.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1421_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram1425_run box27686_31_gram1425_left_eq box27686_31_gram1425_right_eq box27686_31_gram1426_checked box27686_31_gram1427_checked

def box27686_31_gram1421 : Tree 12 := .split 5 0x4351a94175a154a1a471 3 7 (57385793225457) box27686_31_gram1422 box27686_31_gram1425
private theorem box27686_31_gram1421_checked : box27686_31_gram1421.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1420_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram1421_run box27686_31_gram1421_left_eq box27686_31_gram1421_right_eq box27686_31_gram1422_checked box27686_31_gram1425_checked

private def box27686_31_gram1430_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1420_right.bind (run row27686Orientation.signs 6 0x954143a775a154a1a471a371))).map Grid.toRows)
private def box27686_31_gram1430_run0 : Option (Grid 12) := box27686_31_gram1430_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1430_run0_eq : (box27686_31_gram1420_right.bind (run row27686Orientation.signs 6 0x954143a775a154a1a471a371)) = box27686_31_gram1430_run0 := by decide +kernel

private theorem box27686_31_gram1430_run : box27686_31_gram1420_right.bind (run row27686Orientation.signs 6 0x954143a775a154a1a471a371) = box27686_31_gram1430_run0 :=
  box27686_31_gram1430_run0_eq

private def box27686_31_gram1430_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1430_run0 0 0 3 7 (57385793225457) false).map Grid.toRows)
private def box27686_31_gram1430_left : Option (Grid 12) := box27686_31_gram1430_leftRows.map Grid.ofRows
private theorem box27686_31_gram1430_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1430_run0 0 0 3 7 (57385793225457) false = box27686_31_gram1430_left := by decide +kernel

private def box27686_31_gram1430_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1430_run0 0 0 3 7 (57385793225457) true).map Grid.toRows)
private def box27686_31_gram1430_right : Option (Grid 12) := box27686_31_gram1430_rightRows.map Grid.ofRows
private theorem box27686_31_gram1430_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1430_run0 0 0 3 7 (57385793225457) true = box27686_31_gram1430_right := by decide +kernel

private def box27686_31_gram1431_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1430_left.bind (run row27686Orientation.signs 4 0x4031507343717031))).map Grid.toRows)
private def box27686_31_gram1431_run0 : Option (Grid 12) := box27686_31_gram1431_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1431_run0_eq : (box27686_31_gram1430_left.bind (run row27686Orientation.signs 4 0x4031507343717031)) = box27686_31_gram1431_run0 := by decide +kernel

private theorem box27686_31_gram1431_run : box27686_31_gram1430_left.bind (run row27686Orientation.signs 4 0x4031507343717031) = box27686_31_gram1431_run0 :=
  box27686_31_gram1431_run0_eq

private def box27686_31_gram1431_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1431_run0 0 0 1 10 (108857933793623) false).map Grid.toRows)
private def box27686_31_gram1431_left : Option (Grid 12) := box27686_31_gram1431_leftRows.map Grid.ofRows
private theorem box27686_31_gram1431_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1431_run0 0 0 1 10 (108857933793623) false = box27686_31_gram1431_left := by decide +kernel

private def box27686_31_gram1431_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1431_run0 0 0 1 10 (108857933793623) true).map Grid.toRows)
private def box27686_31_gram1431_right : Option (Grid 12) := box27686_31_gram1431_rightRows.map Grid.ofRows
private theorem box27686_31_gram1431_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1431_run0 0 0 1 10 (108857933793623) true = box27686_31_gram1431_right := by decide +kernel

private def box27686_31_gram1432_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1431_left.bind (run row27686Orientation.signs 32 0x978387a19731819098107194917497839173807387a1874184938193978391739840917484939783847198a084a0a9409830a9838473a073807387a1a34187a3a471a371a051a941))).map Grid.toRows)
private def box27686_31_gram1432_run0 : Option (Grid 12) := box27686_31_gram1432_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1432_run0_eq : (box27686_31_gram1431_left.bind (run row27686Orientation.signs 32 0x978387a19731819098107194917497839173807387a1874184938193978391739840917484939783847198a084a0a9409830a9838473a073807387a1a34187a3a471a371a051a941)) = box27686_31_gram1432_run0 := by decide +kernel

private def box27686_31_gram1432_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1432_run0.bind (run row27686Orientation.signs 4 0x978387a197318190))).map Grid.toRows)
private def box27686_31_gram1432_run32 : Option (Grid 12) := box27686_31_gram1432_run32Rows.map Grid.ofRows
private theorem box27686_31_gram1432_run32_eq : (box27686_31_gram1432_run0.bind (run row27686Orientation.signs 4 0x978387a197318190)) = box27686_31_gram1432_run32 := by decide +kernel

private theorem box27686_31_gram1432_run : box27686_31_gram1431_left.bind (run row27686Orientation.signs 36 0x978387a19731819098107194917497839173807387a1874184938193978391739840917484939783847198a084a0a9409830a9838473a073807387a1a34187a3a471a371a051a941) = box27686_31_gram1432_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x978387a19731819098107194917497839173807387a1874184938193978391739840917484939783847198a084a0a9409830a9838473a073807387a1a34187a3a471a371a051a941 box27686_31_gram1432_run0_eq (box27686_31_gram1432_run32_eq)

def box27686_31_gram1432 : Tree 12 := .close 36 0x978387a19731819098107194917497839173807387a1874184938193978391739840917484939783847198a084a0a9409830a9838473a073807387a1a34187a3a471a371a051a941
private theorem box27686_31_gram1432_checked : box27686_31_gram1432.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1431_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1432_run (by decide +kernel)

private def box27686_31_gram1433_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1431_right.bind (run row27686Orientation.signs 2 0xa051a941))).map Grid.toRows)
private def box27686_31_gram1433_run0 : Option (Grid 12) := box27686_31_gram1433_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1433_run0_eq : (box27686_31_gram1431_right.bind (run row27686Orientation.signs 2 0xa051a941)) = box27686_31_gram1433_run0 := by decide +kernel

private theorem box27686_31_gram1433_run : box27686_31_gram1431_right.bind (run row27686Orientation.signs 2 0xa051a941) = box27686_31_gram1433_run0 :=
  box27686_31_gram1433_run0_eq

private def box27686_31_gram1433_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1433_run0 0 0 1 7 (-84797596348971) false).map Grid.toRows)
private def box27686_31_gram1433_left : Option (Grid 12) := box27686_31_gram1433_leftRows.map Grid.ofRows
private theorem box27686_31_gram1433_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1433_run0 0 0 1 7 (-84797596348971) false = box27686_31_gram1433_left := by decide +kernel

private def box27686_31_gram1433_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1433_run0 0 0 1 7 (-84797596348971) true).map Grid.toRows)
private def box27686_31_gram1433_right : Option (Grid 12) := box27686_31_gram1433_rightRows.map Grid.ofRows
private theorem box27686_31_gram1433_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1433_run0 0 0 1 7 (-84797596348971) true = box27686_31_gram1433_right := by decide +kernel

private def box27686_31_gram1434_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1433_left.bind (run row27686Orientation.signs 26 0x9031913090a4a094a084917497a38493a98380739871a341403184a0a940974084a787a380a3a0739143a471a371437197317031))).map Grid.toRows)
private def box27686_31_gram1434_run0 : Option (Grid 12) := box27686_31_gram1434_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1434_run0_eq : (box27686_31_gram1433_left.bind (run row27686Orientation.signs 26 0x9031913090a4a094a084917497a38493a98380739871a341403184a0a940974084a787a380a3a0739143a471a371437197317031)) = box27686_31_gram1434_run0 := by decide +kernel

private theorem box27686_31_gram1434_run : box27686_31_gram1433_left.bind (run row27686Orientation.signs 26 0x9031913090a4a094a084917497a38493a98380739871a341403184a0a940974084a787a380a3a0739143a471a371437197317031) = box27686_31_gram1434_run0 :=
  box27686_31_gram1434_run0_eq

def box27686_31_gram1434 : Tree 12 := .close 26 0x9031913090a4a094a084917497a38493a98380739871a341403184a0a940974084a787a380a3a0739143a471a371437197317031
private theorem box27686_31_gram1434_checked : box27686_31_gram1434.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1433_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1434_run (by decide +kernel)

private def box27686_31_gram1435_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1433_right.bind (run row27686Orientation.signs 32 0x91749783917387a18190981091749783807387a180919031917481939783917387a198409174819397839173807387a184a1917484938193978398737051503198a084a0a94098409740914084a787a3a073807353717051a34150419731403187a3914375a154a1a471a3714371))).map Grid.toRows)
private def box27686_31_gram1435_run0 : Option (Grid 12) := box27686_31_gram1435_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1435_run0_eq : (box27686_31_gram1433_right.bind (run row27686Orientation.signs 32 0x91749783917387a18190981091749783807387a180919031917481939783917387a198409174819397839173807387a184a1917484938193978398737051503198a084a0a94098409740914084a787a3a073807353717051a34150419731403187a3914375a154a1a471a3714371)) = box27686_31_gram1435_run0 := by decide +kernel

private def box27686_31_gram1435_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1435_run0.bind (run row27686Orientation.signs 23 0x91749783917387a18190981091749783807387a180919031917481939783917387a1984091748193978391738073))).map Grid.toRows)
private def box27686_31_gram1435_run32 : Option (Grid 12) := box27686_31_gram1435_run32Rows.map Grid.ofRows
private theorem box27686_31_gram1435_run32_eq : (box27686_31_gram1435_run0.bind (run row27686Orientation.signs 23 0x91749783917387a18190981091749783807387a180919031917481939783917387a1984091748193978391738073)) = box27686_31_gram1435_run32 := by decide +kernel

private theorem box27686_31_gram1435_run : box27686_31_gram1433_right.bind (run row27686Orientation.signs 55 0x91749783917387a18190981091749783807387a180919031917481939783917387a198409174819397839173807387a184a1917484938193978398737051503198a084a0a94098409740914084a787a3a073807353717051a34150419731403187a3914375a154a1a471a3714371) = box27686_31_gram1435_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x91749783917387a18190981091749783807387a180919031917481939783917387a198409174819397839173807387a184a1917484938193978398737051503198a084a0a94098409740914084a787a3a073807353717051a34150419731403187a3914375a154a1a471a3714371 box27686_31_gram1435_run0_eq (box27686_31_gram1435_run32_eq)

def box27686_31_gram1435 : Tree 12 := .close 55 0x91749783917387a18190981091749783807387a180919031917481939783917387a198409174819397839173807387a184a1917484938193978398737051503198a084a0a94098409740914084a787a3a073807353717051a34150419731403187a3914375a154a1a471a3714371
private theorem box27686_31_gram1435_checked : box27686_31_gram1435.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1433_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1435_run (by decide +kernel)

def box27686_31_gram1433 : Tree 12 := .split 2 0xa051a941 1 7 (-84797596348971) box27686_31_gram1434 box27686_31_gram1435
private theorem box27686_31_gram1433_checked : box27686_31_gram1433.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1431_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram1433_run box27686_31_gram1433_left_eq box27686_31_gram1433_right_eq box27686_31_gram1434_checked box27686_31_gram1435_checked

def box27686_31_gram1431 : Tree 12 := .split 4 0x4031507343717031 1 10 (108857933793623) box27686_31_gram1432 box27686_31_gram1433
private theorem box27686_31_gram1431_checked : box27686_31_gram1431.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1430_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram1431_run box27686_31_gram1431_left_eq box27686_31_gram1431_right_eq box27686_31_gram1432_checked box27686_31_gram1433_checked

private def box27686_31_gram1436_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1430_right.bind (run row27686Orientation.signs 4 0x4031507343717031))).map Grid.toRows)
private def box27686_31_gram1436_run0 : Option (Grid 12) := box27686_31_gram1436_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1436_run0_eq : (box27686_31_gram1430_right.bind (run row27686Orientation.signs 4 0x4031507343717031)) = box27686_31_gram1436_run0 := by decide +kernel

private theorem box27686_31_gram1436_run : box27686_31_gram1430_right.bind (run row27686Orientation.signs 4 0x4031507343717031) = box27686_31_gram1436_run0 :=
  box27686_31_gram1436_run0_eq

private def box27686_31_gram1436_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1436_run0 0 0 1 10 (108857933793623) false).map Grid.toRows)
private def box27686_31_gram1436_left : Option (Grid 12) := box27686_31_gram1436_leftRows.map Grid.ofRows
private theorem box27686_31_gram1436_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1436_run0 0 0 1 10 (108857933793623) false = box27686_31_gram1436_left := by decide +kernel

private def box27686_31_gram1436_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1436_run0 0 0 1 10 (108857933793623) true).map Grid.toRows)
private def box27686_31_gram1436_right : Option (Grid 12) := box27686_31_gram1436_rightRows.map Grid.ofRows
private theorem box27686_31_gram1436_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1436_run0 0 0 1 10 (108857933793623) true = box27686_31_gram1436_right := by decide +kernel

private def box27686_31_gram1437_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1436_left.bind (run row27686Orientation.signs 28 0x9174978391839873817387a18193987391739731984091749783874198a084a0849098308493807387a1a94087a3a073a941a341a471a051))).map Grid.toRows)
private def box27686_31_gram1437_run0 : Option (Grid 12) := box27686_31_gram1437_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1437_run0_eq : (box27686_31_gram1436_left.bind (run row27686Orientation.signs 28 0x9174978391839873817387a18193987391739731984091749783874198a084a0849098308493807387a1a94087a3a073a941a341a471a051)) = box27686_31_gram1437_run0 := by decide +kernel

private theorem box27686_31_gram1437_run : box27686_31_gram1436_left.bind (run row27686Orientation.signs 28 0x9174978391839873817387a18193987391739731984091749783874198a084a0849098308493807387a1a94087a3a073a941a341a471a051) = box27686_31_gram1437_run0 :=
  box27686_31_gram1437_run0_eq

def box27686_31_gram1437 : Tree 12 := .close 28 0x9174978391839873817387a18193987391739731984091749783874198a084a0849098308493807387a1a94087a3a073a941a341a471a051
private theorem box27686_31_gram1437_checked : box27686_31_gram1437.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1436_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1437_run (by decide +kernel)

private def box27686_31_gram1438_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1436_right.bind (run row27686Orientation.signs 3 0x75a1a051a941))).map Grid.toRows)
private def box27686_31_gram1438_run0 : Option (Grid 12) := box27686_31_gram1438_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1438_run0_eq : (box27686_31_gram1436_right.bind (run row27686Orientation.signs 3 0x75a1a051a941)) = box27686_31_gram1438_run0 := by decide +kernel

private theorem box27686_31_gram1438_run : box27686_31_gram1436_right.bind (run row27686Orientation.signs 3 0x75a1a051a941) = box27686_31_gram1438_run0 :=
  box27686_31_gram1438_run0_eq

private def box27686_31_gram1438_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1438_run0 0 0 1 7 (-84797596348971) false).map Grid.toRows)
private def box27686_31_gram1438_left : Option (Grid 12) := box27686_31_gram1438_leftRows.map Grid.ofRows
private theorem box27686_31_gram1438_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1438_run0 0 0 1 7 (-84797596348971) false = box27686_31_gram1438_left := by decide +kernel

private def box27686_31_gram1438_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1438_run0 0 0 1 7 (-84797596348971) true).map Grid.toRows)
private def box27686_31_gram1438_right : Option (Grid 12) := box27686_31_gram1438_rightRows.map Grid.ofRows
private theorem box27686_31_gram1438_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1438_run0 0 0 1 7 (-84797596348971) true = box27686_31_gram1438_right := by decide +kernel

private def box27686_31_gram1439_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1438_left.bind (run row27686Orientation.signs 32 0xa1949174a9839783917387a1a490a39898a38193a983978398739173a9409740a08497a387a38493807387a1a341403198a084a0a940984084a787a380a38493a983a07398539543a4715471a371537143717031))).map Grid.toRows)
private def box27686_31_gram1439_run0 : Option (Grid 12) := box27686_31_gram1439_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1439_run0_eq : (box27686_31_gram1438_left.bind (run row27686Orientation.signs 32 0xa1949174a9839783917387a1a490a39898a38193a983978398739173a9409740a08497a387a38493807387a1a341403198a084a0a940984084a787a380a38493a983a07398539543a4715471a371537143717031)) = box27686_31_gram1439_run0 := by decide +kernel

private def box27686_31_gram1439_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1439_run0.bind (run row27686Orientation.signs 10 0xa1949174a9839783917387a1a490a39898a38193))).map Grid.toRows)
private def box27686_31_gram1439_run32 : Option (Grid 12) := box27686_31_gram1439_run32Rows.map Grid.ofRows
private theorem box27686_31_gram1439_run32_eq : (box27686_31_gram1439_run0.bind (run row27686Orientation.signs 10 0xa1949174a9839783917387a1a490a39898a38193)) = box27686_31_gram1439_run32 := by decide +kernel

private theorem box27686_31_gram1439_run : box27686_31_gram1438_left.bind (run row27686Orientation.signs 42 0xa1949174a9839783917387a1a490a39898a38193a983978398739173a9409740a08497a387a38493807387a1a341403198a084a0a940984084a787a380a38493a983a07398539543a4715471a371537143717031) = box27686_31_gram1439_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0xa1949174a9839783917387a1a490a39898a38193a983978398739173a9409740a08497a387a38493807387a1a341403198a084a0a940984084a787a380a38493a983a07398539543a4715471a371537143717031 box27686_31_gram1439_run0_eq (box27686_31_gram1439_run32_eq)

def box27686_31_gram1439 : Tree 12 := .close 42 0xa1949174a9839783917387a1a490a39898a38193a983978398739173a9409740a08497a387a38493807387a1a341403198a084a0a940984084a787a380a38493a983a07398539543a4715471a371537143717031
private theorem box27686_31_gram1439_checked : box27686_31_gram1439.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1438_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1439_run (by decide +kernel)

private def box27686_31_gram1440_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1438_right.bind (run row27686Orientation.signs 32 0x87318190981091749783807387a1874190318193917398409174978387a184a184938193987398a084a0a94097408493a0738073403187a3975395439143a471a37143717031))).map Grid.toRows)
private def box27686_31_gram1440_run0 : Option (Grid 12) := box27686_31_gram1440_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1440_run0_eq : (box27686_31_gram1438_right.bind (run row27686Orientation.signs 32 0x87318190981091749783807387a1874190318193917398409174978387a184a184938193987398a084a0a94097408493a0738073403187a3975395439143a471a37143717031)) = box27686_31_gram1440_run0 := by decide +kernel

private def box27686_31_gram1440_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1440_run0.bind (run row27686Orientation.signs 3 0x873181909810))).map Grid.toRows)
private def box27686_31_gram1440_run32 : Option (Grid 12) := box27686_31_gram1440_run32Rows.map Grid.ofRows
private theorem box27686_31_gram1440_run32_eq : (box27686_31_gram1440_run0.bind (run row27686Orientation.signs 3 0x873181909810)) = box27686_31_gram1440_run32 := by decide +kernel

private theorem box27686_31_gram1440_run : box27686_31_gram1438_right.bind (run row27686Orientation.signs 35 0x87318190981091749783807387a1874190318193917398409174978387a184a184938193987398a084a0a94097408493a0738073403187a3975395439143a471a37143717031) = box27686_31_gram1440_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x87318190981091749783807387a1874190318193917398409174978387a184a184938193987398a084a0a94097408493a0738073403187a3975395439143a471a37143717031 box27686_31_gram1440_run0_eq (box27686_31_gram1440_run32_eq)

def box27686_31_gram1440 : Tree 12 := .close 35 0x87318190981091749783807387a1874190318193917398409174978387a184a184938193987398a084a0a94097408493a0738073403187a3975395439143a471a37143717031
private theorem box27686_31_gram1440_checked : box27686_31_gram1440.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1438_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1440_run (by decide +kernel)

def box27686_31_gram1438 : Tree 12 := .split 3 0x75a1a051a941 1 7 (-84797596348971) box27686_31_gram1439 box27686_31_gram1440
private theorem box27686_31_gram1438_checked : box27686_31_gram1438.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1436_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram1438_run box27686_31_gram1438_left_eq box27686_31_gram1438_right_eq box27686_31_gram1439_checked box27686_31_gram1440_checked

def box27686_31_gram1436 : Tree 12 := .split 4 0x4031507343717031 1 10 (108857933793623) box27686_31_gram1437 box27686_31_gram1438
private theorem box27686_31_gram1436_checked : box27686_31_gram1436.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1430_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram1436_run box27686_31_gram1436_left_eq box27686_31_gram1436_right_eq box27686_31_gram1437_checked box27686_31_gram1438_checked

def box27686_31_gram1430 : Tree 12 := .split 6 0x954143a775a154a1a471a371 3 7 (57385793225457) box27686_31_gram1431 box27686_31_gram1436
private theorem box27686_31_gram1430_checked : box27686_31_gram1430.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1420_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram1430_run box27686_31_gram1430_left_eq box27686_31_gram1430_right_eq box27686_31_gram1431_checked box27686_31_gram1436_checked

def box27686_31_gram1420 : Tree 12 := .split 0 0x0 1 7 (-95671894793167) box27686_31_gram1421 box27686_31_gram1430
private theorem box27686_31_gram1420_checked : box27686_31_gram1420.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1408_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram1420_run box27686_31_gram1420_left_eq box27686_31_gram1420_right_eq box27686_31_gram1421_checked box27686_31_gram1430_checked

def box27686_31_gram1408 : Tree 12 := .split 0 0x0 1 10 (97653386698533) box27686_31_gram1409 box27686_31_gram1420
theorem box27686_31_gram1408_checked : box27686_31_gram1408.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1378_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram1408_run box27686_31_gram1408_left_eq box27686_31_gram1408_right_eq box27686_31_gram1409_checked box27686_31_gram1420_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
