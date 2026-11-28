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
private def box27686_28_gram1396_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1395_left.bind (run row27686Orientation.signs 6 0x321021303210213032103271))).map Grid.toRows)
private def box27686_28_gram1396_run0 : Option (Grid 12) := box27686_28_gram1396_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1396_run0_eq : (box27686_28_gram1395_left.bind (run row27686Orientation.signs 6 0x321021303210213032103271)) = box27686_28_gram1396_run0 := by decide +kernel

private theorem box27686_28_gram1396_run : box27686_28_gram1395_left.bind (run row27686Orientation.signs 6 0x321021303210213032103271) = box27686_28_gram1396_run0 :=
  box27686_28_gram1396_run0_eq

private def box27686_28_gram1396_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1396_run0 0 0 3 7 (91526551771896) false).map Grid.toRows)
private def box27686_28_gram1396_left : Option (Grid 12) := box27686_28_gram1396_leftRows.map Grid.ofRows
private theorem box27686_28_gram1396_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1396_run0 0 0 3 7 (91526551771896) false = box27686_28_gram1396_left := by decide +kernel

private def box27686_28_gram1396_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1396_run0 0 0 3 7 (91526551771896) true).map Grid.toRows)
private def box27686_28_gram1396_right : Option (Grid 12) := box27686_28_gram1396_rightRows.map Grid.ofRows
private theorem box27686_28_gram1396_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1396_run0 0 0 3 7 (91526551771896) true = box27686_28_gram1396_right := by decide +kernel

private theorem box27686_28_gram1397_run : box27686_28_gram1396_left.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram1396_left :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram1396_left

private def box27686_28_gram1397_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1396_left 0 0 1 10 (51324154950001) false).map Grid.toRows)
private def box27686_28_gram1397_left : Option (Grid 12) := box27686_28_gram1397_leftRows.map Grid.ofRows
private theorem box27686_28_gram1397_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1396_left 0 0 1 10 (51324154950001) false = box27686_28_gram1397_left := by decide +kernel

private def box27686_28_gram1397_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1396_left 0 0 1 10 (51324154950001) true).map Grid.toRows)
private def box27686_28_gram1397_right : Option (Grid 12) := box27686_28_gram1397_rightRows.map Grid.ofRows
private theorem box27686_28_gram1397_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1396_left 0 0 1 10 (51324154950001) true = box27686_28_gram1397_right := by decide +kernel

private theorem box27686_28_gram1398_run : box27686_28_gram1397_left.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram1397_left :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram1397_left

private def box27686_28_gram1398_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1397_left 0 0 1 7 (-95430533265393) false).map Grid.toRows)
private def box27686_28_gram1398_left : Option (Grid 12) := box27686_28_gram1398_leftRows.map Grid.ofRows
private theorem box27686_28_gram1398_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1397_left 0 0 1 7 (-95430533265393) false = box27686_28_gram1398_left := by decide +kernel

private def box27686_28_gram1398_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1397_left 0 0 1 7 (-95430533265393) true).map Grid.toRows)
private def box27686_28_gram1398_right : Option (Grid 12) := box27686_28_gram1398_rightRows.map Grid.ofRows
private theorem box27686_28_gram1398_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1397_left 0 0 1 7 (-95430533265393) true = box27686_28_gram1398_right := by decide +kernel

private def box27686_28_gram1399_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1398_left.bind (run row27686Orientation.signs 23 0x8174847287a14251849098308073873282a152a15471a271a2518431213032108273217375a14371327187317031))).map Grid.toRows)
private def box27686_28_gram1399_run0 : Option (Grid 12) := box27686_28_gram1399_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1399_run0_eq : (box27686_28_gram1398_left.bind (run row27686Orientation.signs 23 0x8174847287a14251849098308073873282a152a15471a271a2518431213032108273217375a14371327187317031)) = box27686_28_gram1399_run0 := by decide +kernel

private theorem box27686_28_gram1399_run : box27686_28_gram1398_left.bind (run row27686Orientation.signs 23 0x8174847287a14251849098308073873282a152a15471a271a2518431213032108273217375a14371327187317031) = box27686_28_gram1399_run0 :=
  box27686_28_gram1399_run0_eq

def box27686_28_gram1399 : Tree 12 := .close 23 0x8174847287a14251849098308073873282a152a15471a271a2518431213032108273217375a14371327187317031
private theorem box27686_28_gram1399_checked : box27686_28_gram1399.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1398_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1399_run (by decide +kernel)

private def box27686_28_gram1400_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1398_right.bind (run row27686Orientation.signs 10 0x87418490983084a78173807387a1a47184717031))).map Grid.toRows)
private def box27686_28_gram1400_run0 : Option (Grid 12) := box27686_28_gram1400_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1400_run0_eq : (box27686_28_gram1398_right.bind (run row27686Orientation.signs 10 0x87418490983084a78173807387a1a47184717031)) = box27686_28_gram1400_run0 := by decide +kernel

private theorem box27686_28_gram1400_run : box27686_28_gram1398_right.bind (run row27686Orientation.signs 10 0x87418490983084a78173807387a1a47184717031) = box27686_28_gram1400_run0 :=
  box27686_28_gram1400_run0_eq

def box27686_28_gram1400 : Tree 12 := .close 10 0x87418490983084a78173807387a1a47184717031
private theorem box27686_28_gram1400_checked : box27686_28_gram1400.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1398_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1400_run (by decide +kernel)

def box27686_28_gram1398 : Tree 12 := .split 0 0x0 1 7 (-95430533265393) box27686_28_gram1399 box27686_28_gram1400
private theorem box27686_28_gram1398_checked : box27686_28_gram1398.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1397_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1398_run box27686_28_gram1398_left_eq box27686_28_gram1398_right_eq box27686_28_gram1399_checked box27686_28_gram1400_checked

private theorem box27686_28_gram1401_run : box27686_28_gram1397_right.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram1397_right :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram1397_right

private def box27686_28_gram1401_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1397_right 0 0 1 7 (-95430533265393) false).map Grid.toRows)
private def box27686_28_gram1401_left : Option (Grid 12) := box27686_28_gram1401_leftRows.map Grid.ofRows
private theorem box27686_28_gram1401_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1397_right 0 0 1 7 (-95430533265393) false = box27686_28_gram1401_left := by decide +kernel

private def box27686_28_gram1401_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1397_right 0 0 1 7 (-95430533265393) true).map Grid.toRows)
private def box27686_28_gram1401_right : Option (Grid 12) := box27686_28_gram1401_rightRows.map Grid.ofRows
private theorem box27686_28_gram1401_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1397_right 0 0 1 7 (-95430533265393) true = box27686_28_gram1401_right := by decide +kernel

private def box27686_28_gram1402_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1401_left.bind (run row27686Orientation.signs 28 0x817487a184a0849084a78493a083a07380739832873282a19231a3218273a2712130321092302130321091732173a4714371327187317031))).map Grid.toRows)
private def box27686_28_gram1402_run0 : Option (Grid 12) := box27686_28_gram1402_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1402_run0_eq : (box27686_28_gram1401_left.bind (run row27686Orientation.signs 28 0x817487a184a0849084a78493a083a07380739832873282a19231a3218273a2712130321092302130321091732173a4714371327187317031)) = box27686_28_gram1402_run0 := by decide +kernel

private theorem box27686_28_gram1402_run : box27686_28_gram1401_left.bind (run row27686Orientation.signs 28 0x817487a184a0849084a78493a083a07380739832873282a19231a3218273a2712130321092302130321091732173a4714371327187317031) = box27686_28_gram1402_run0 :=
  box27686_28_gram1402_run0_eq

def box27686_28_gram1402 : Tree 12 := .close 28 0x817487a184a0849084a78493a083a07380739832873282a19231a3218273a2712130321092302130321091732173a4714371327187317031
private theorem box27686_28_gram1402_checked : box27686_28_gram1402.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1401_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1402_run (by decide +kernel)

private def box27686_28_gram1403_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1401_right.bind (run row27686Orientation.signs 2 0xa4718471))).map Grid.toRows)
private def box27686_28_gram1403_run0 : Option (Grid 12) := box27686_28_gram1403_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1403_run0_eq : (box27686_28_gram1401_right.bind (run row27686Orientation.signs 2 0xa4718471)) = box27686_28_gram1403_run0 := by decide +kernel

private theorem box27686_28_gram1403_run : box27686_28_gram1401_right.bind (run row27686Orientation.signs 2 0xa4718471) = box27686_28_gram1403_run0 :=
  box27686_28_gram1403_run0_eq

private def box27686_28_gram1403_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1403_run0 0 0 3 7 (79764736570182) false).map Grid.toRows)
private def box27686_28_gram1403_left : Option (Grid 12) := box27686_28_gram1403_leftRows.map Grid.ofRows
private theorem box27686_28_gram1403_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1403_run0 0 0 3 7 (79764736570182) false = box27686_28_gram1403_left := by decide +kernel

private def box27686_28_gram1403_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1403_run0 0 0 3 7 (79764736570182) true).map Grid.toRows)
private def box27686_28_gram1403_right : Option (Grid 12) := box27686_28_gram1403_rightRows.map Grid.ofRows
private theorem box27686_28_gram1403_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1403_run0 0 0 3 7 (79764736570182) true = box27686_28_gram1403_right := by decide +kernel

private def box27686_28_gram1404_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1403_left.bind (run row27686Orientation.signs 9 0x81748490983084a7807387a187a3a3717031))).map Grid.toRows)
private def box27686_28_gram1404_run0 : Option (Grid 12) := box27686_28_gram1404_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1404_run0_eq : (box27686_28_gram1403_left.bind (run row27686Orientation.signs 9 0x81748490983084a7807387a187a3a3717031)) = box27686_28_gram1404_run0 := by decide +kernel

private theorem box27686_28_gram1404_run : box27686_28_gram1403_left.bind (run row27686Orientation.signs 9 0x81748490983084a7807387a187a3a3717031) = box27686_28_gram1404_run0 :=
  box27686_28_gram1404_run0_eq

def box27686_28_gram1404 : Tree 12 := .close 9 0x81748490983084a7807387a187a3a3717031
private theorem box27686_28_gram1404_checked : box27686_28_gram1404.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1403_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1404_run (by decide +kernel)

private def box27686_28_gram1405_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1403_right.bind (run row27686Orientation.signs 7 0x2130827332102130a27332717031))).map Grid.toRows)
private def box27686_28_gram1405_run0 : Option (Grid 12) := box27686_28_gram1405_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1405_run0_eq : (box27686_28_gram1403_right.bind (run row27686Orientation.signs 7 0x2130827332102130a27332717031)) = box27686_28_gram1405_run0 := by decide +kernel

private theorem box27686_28_gram1405_run : box27686_28_gram1403_right.bind (run row27686Orientation.signs 7 0x2130827332102130a27332717031) = box27686_28_gram1405_run0 :=
  box27686_28_gram1405_run0_eq

private def box27686_28_gram1405_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1405_run0 0 0 1 10 (62597051295646) false).map Grid.toRows)
private def box27686_28_gram1405_left : Option (Grid 12) := box27686_28_gram1405_leftRows.map Grid.ofRows
private theorem box27686_28_gram1405_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1405_run0 0 0 1 10 (62597051295646) false = box27686_28_gram1405_left := by decide +kernel

private def box27686_28_gram1405_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1405_run0 0 0 1 10 (62597051295646) true).map Grid.toRows)
private def box27686_28_gram1405_right : Option (Grid 12) := box27686_28_gram1405_rightRows.map Grid.ofRows
private theorem box27686_28_gram1405_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1405_run0 0 0 1 10 (62597051295646) true = box27686_28_gram1405_right := by decide +kernel

private def box27686_28_gram1406_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1405_left.bind (run row27686Orientation.signs 6 0x8741849098308173807387a1))).map Grid.toRows)
private def box27686_28_gram1406_run0 : Option (Grid 12) := box27686_28_gram1406_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1406_run0_eq : (box27686_28_gram1405_left.bind (run row27686Orientation.signs 6 0x8741849098308173807387a1)) = box27686_28_gram1406_run0 := by decide +kernel

private theorem box27686_28_gram1406_run : box27686_28_gram1405_left.bind (run row27686Orientation.signs 6 0x8741849098308173807387a1) = box27686_28_gram1406_run0 :=
  box27686_28_gram1406_run0_eq

def box27686_28_gram1406 : Tree 12 := .close 6 0x8741849098308173807387a1
private theorem box27686_28_gram1406_checked : box27686_28_gram1406.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1405_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1406_run (by decide +kernel)

private def box27686_28_gram1407_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1405_right.bind (run row27686Orientation.signs 10 0x87418490984084a78173807387a1872182a1a271))).map Grid.toRows)
private def box27686_28_gram1407_run0 : Option (Grid 12) := box27686_28_gram1407_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1407_run0_eq : (box27686_28_gram1405_right.bind (run row27686Orientation.signs 10 0x87418490984084a78173807387a1872182a1a271)) = box27686_28_gram1407_run0 := by decide +kernel

private theorem box27686_28_gram1407_run : box27686_28_gram1405_right.bind (run row27686Orientation.signs 10 0x87418490984084a78173807387a1872182a1a271) = box27686_28_gram1407_run0 :=
  box27686_28_gram1407_run0_eq

def box27686_28_gram1407 : Tree 12 := .close 10 0x87418490984084a78173807387a1872182a1a271
private theorem box27686_28_gram1407_checked : box27686_28_gram1407.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1405_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1407_run (by decide +kernel)

def box27686_28_gram1405 : Tree 12 := .split 7 0x2130827332102130a27332717031 1 10 (62597051295646) box27686_28_gram1406 box27686_28_gram1407
private theorem box27686_28_gram1405_checked : box27686_28_gram1405.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1403_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1405_run box27686_28_gram1405_left_eq box27686_28_gram1405_right_eq box27686_28_gram1406_checked box27686_28_gram1407_checked

def box27686_28_gram1403 : Tree 12 := .split 2 0xa4718471 3 7 (79764736570182) box27686_28_gram1404 box27686_28_gram1405
private theorem box27686_28_gram1403_checked : box27686_28_gram1403.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1401_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1403_run box27686_28_gram1403_left_eq box27686_28_gram1403_right_eq box27686_28_gram1404_checked box27686_28_gram1405_checked

def box27686_28_gram1401 : Tree 12 := .split 0 0x0 1 7 (-95430533265393) box27686_28_gram1402 box27686_28_gram1403
private theorem box27686_28_gram1401_checked : box27686_28_gram1401.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1397_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1401_run box27686_28_gram1401_left_eq box27686_28_gram1401_right_eq box27686_28_gram1402_checked box27686_28_gram1403_checked

def box27686_28_gram1397 : Tree 12 := .split 0 0x0 1 10 (51324154950001) box27686_28_gram1398 box27686_28_gram1401
private theorem box27686_28_gram1397_checked : box27686_28_gram1397.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1396_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1397_run box27686_28_gram1397_left_eq box27686_28_gram1397_right_eq box27686_28_gram1398_checked box27686_28_gram1401_checked

private def box27686_28_gram1408_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1396_right.bind (run row27686Orientation.signs 15 0x71a881a787a187318721713282a1a2713210827321303210a25121303271))).map Grid.toRows)
private def box27686_28_gram1408_run0 : Option (Grid 12) := box27686_28_gram1408_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1408_run0_eq : (box27686_28_gram1396_right.bind (run row27686Orientation.signs 15 0x71a881a787a187318721713282a1a2713210827321303210a25121303271)) = box27686_28_gram1408_run0 := by decide +kernel

private theorem box27686_28_gram1408_run : box27686_28_gram1396_right.bind (run row27686Orientation.signs 15 0x71a881a787a187318721713282a1a2713210827321303210a25121303271) = box27686_28_gram1408_run0 :=
  box27686_28_gram1408_run0_eq

def box27686_28_gram1408 : Tree 12 := .close 15 0x71a881a787a187318721713282a1a2713210827321303210a25121303271
private theorem box27686_28_gram1408_checked : box27686_28_gram1408.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1396_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1408_run (by decide +kernel)

def box27686_28_gram1396 : Tree 12 := .split 6 0x321021303210213032103271 3 7 (91526551771896) box27686_28_gram1397 box27686_28_gram1408
theorem box27686_28_gram1396_checked : box27686_28_gram1396.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1395_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1396_run box27686_28_gram1396_left_eq box27686_28_gram1396_right_eq box27686_28_gram1397_checked box27686_28_gram1408_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
