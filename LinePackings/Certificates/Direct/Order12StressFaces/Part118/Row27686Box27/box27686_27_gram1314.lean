module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box27.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box27.Bounds

/-! # Gram checks for row 27686 on coherence interval 27

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_27_gram1314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1313_left.bind (run row27686Orientation.signs 6 0x321021303210213032103271))).map Grid.toRows)
private def box27686_27_gram1314_run0 : Option (Grid 12) := box27686_27_gram1314_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1314_run0_eq : (box27686_27_gram1313_left.bind (run row27686Orientation.signs 6 0x321021303210213032103271)) = box27686_27_gram1314_run0 := by decide +kernel

private theorem box27686_27_gram1314_run : box27686_27_gram1313_left.bind (run row27686Orientation.signs 6 0x321021303210213032103271) = box27686_27_gram1314_run0 :=
  box27686_27_gram1314_run0_eq

private def box27686_27_gram1314_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1314_run0 0 0 3 7 (91191764884487) false).map Grid.toRows)
private def box27686_27_gram1314_left : Option (Grid 12) := box27686_27_gram1314_leftRows.map Grid.ofRows
private theorem box27686_27_gram1314_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1314_run0 0 0 3 7 (91191764884487) false = box27686_27_gram1314_left := by decide +kernel

private def box27686_27_gram1314_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1314_run0 0 0 3 7 (91191764884487) true).map Grid.toRows)
private def box27686_27_gram1314_right : Option (Grid 12) := box27686_27_gram1314_rightRows.map Grid.ofRows
private theorem box27686_27_gram1314_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1314_run0 0 0 3 7 (91191764884487) true = box27686_27_gram1314_right := by decide +kernel

private theorem box27686_27_gram1315_run : box27686_27_gram1314_left.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram1314_left :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram1314_left

private def box27686_27_gram1315_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1314_left 0 0 1 10 (50821322375375) false).map Grid.toRows)
private def box27686_27_gram1315_left : Option (Grid 12) := box27686_27_gram1315_leftRows.map Grid.ofRows
private theorem box27686_27_gram1315_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1314_left 0 0 1 10 (50821322375375) false = box27686_27_gram1315_left := by decide +kernel

private def box27686_27_gram1315_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1314_left 0 0 1 10 (50821322375375) true).map Grid.toRows)
private def box27686_27_gram1315_right : Option (Grid 12) := box27686_27_gram1315_rightRows.map Grid.ofRows
private theorem box27686_27_gram1315_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1314_left 0 0 1 10 (50821322375375) true = box27686_27_gram1315_right := by decide +kernel

private theorem box27686_27_gram1316_run : box27686_27_gram1315_left.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram1315_left :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram1315_left

private def box27686_27_gram1316_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1315_left 0 0 1 7 (-95348848973888) false).map Grid.toRows)
private def box27686_27_gram1316_left : Option (Grid 12) := box27686_27_gram1316_leftRows.map Grid.ofRows
private theorem box27686_27_gram1316_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1315_left 0 0 1 7 (-95348848973888) false = box27686_27_gram1316_left := by decide +kernel

private def box27686_27_gram1316_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1315_left 0 0 1 7 (-95348848973888) true).map Grid.toRows)
private def box27686_27_gram1316_right : Option (Grid 12) := box27686_27_gram1316_rightRows.map Grid.ofRows
private theorem box27686_27_gram1316_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1315_left 0 0 1 7 (-95348848973888) true = box27686_27_gram1316_right := by decide +kernel

private def box27686_27_gram1317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1316_left.bind (run row27686Orientation.signs 29 0xa84184a08490983084a781a7a0838073873282a1a251a051a32150212130321082a78273a271a2518431213032102173a4714371327187317031))).map Grid.toRows)
private def box27686_27_gram1317_run0 : Option (Grid 12) := box27686_27_gram1317_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1317_run0_eq : (box27686_27_gram1316_left.bind (run row27686Orientation.signs 29 0xa84184a08490983084a781a7a0838073873282a1a251a051a32150212130321082a78273a271a2518431213032102173a4714371327187317031)) = box27686_27_gram1317_run0 := by decide +kernel

private theorem box27686_27_gram1317_run : box27686_27_gram1316_left.bind (run row27686Orientation.signs 29 0xa84184a08490983084a781a7a0838073873282a1a251a051a32150212130321082a78273a271a2518431213032102173a4714371327187317031) = box27686_27_gram1317_run0 :=
  box27686_27_gram1317_run0_eq

def box27686_27_gram1317 : Tree 12 := .close 29 0xa84184a08490983084a781a7a0838073873282a1a251a051a32150212130321082a78273a271a2518431213032102173a4714371327187317031
private theorem box27686_27_gram1317_checked : box27686_27_gram1317.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1316_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1317_run (by decide +kernel)

private def box27686_27_gram1318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1316_right.bind (run row27686Orientation.signs 10 0x87418490983084a78173807387a1a47184717031))).map Grid.toRows)
private def box27686_27_gram1318_run0 : Option (Grid 12) := box27686_27_gram1318_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1318_run0_eq : (box27686_27_gram1316_right.bind (run row27686Orientation.signs 10 0x87418490983084a78173807387a1a47184717031)) = box27686_27_gram1318_run0 := by decide +kernel

private theorem box27686_27_gram1318_run : box27686_27_gram1316_right.bind (run row27686Orientation.signs 10 0x87418490983084a78173807387a1a47184717031) = box27686_27_gram1318_run0 :=
  box27686_27_gram1318_run0_eq

def box27686_27_gram1318 : Tree 12 := .close 10 0x87418490983084a78173807387a1a47184717031
private theorem box27686_27_gram1318_checked : box27686_27_gram1318.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1316_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1318_run (by decide +kernel)

def box27686_27_gram1316 : Tree 12 := .split 0 0x0 1 7 (-95348848973888) box27686_27_gram1317 box27686_27_gram1318
private theorem box27686_27_gram1316_checked : box27686_27_gram1316.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1315_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1316_run box27686_27_gram1316_left_eq box27686_27_gram1316_right_eq box27686_27_gram1317_checked box27686_27_gram1318_checked

private theorem box27686_27_gram1319_run : box27686_27_gram1315_right.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram1315_right :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram1315_right

private def box27686_27_gram1319_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1315_right 0 0 1 7 (-95348848973888) false).map Grid.toRows)
private def box27686_27_gram1319_left : Option (Grid 12) := box27686_27_gram1319_leftRows.map Grid.ofRows
private theorem box27686_27_gram1319_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1315_right 0 0 1 7 (-95348848973888) false = box27686_27_gram1319_left := by decide +kernel

private def box27686_27_gram1319_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1315_right 0 0 1 7 (-95348848973888) true).map Grid.toRows)
private def box27686_27_gram1319_right : Option (Grid 12) := box27686_27_gram1319_rightRows.map Grid.ofRows
private theorem box27686_27_gram1319_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1315_right 0 0 1 7 (-95348848973888) true = box27686_27_gram1319_right := by decide +kernel

private def box27686_27_gram1320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1319_left.bind (run row27686Orientation.signs 31 0x817487a184a0849084a78493a083a07380739832873282a1a2719231a321213032108273a2712130321092302130321091732173a4714371327187317031))).map Grid.toRows)
private def box27686_27_gram1320_run0 : Option (Grid 12) := box27686_27_gram1320_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1320_run0_eq : (box27686_27_gram1319_left.bind (run row27686Orientation.signs 31 0x817487a184a0849084a78493a083a07380739832873282a1a2719231a321213032108273a2712130321092302130321091732173a4714371327187317031)) = box27686_27_gram1320_run0 := by decide +kernel

private theorem box27686_27_gram1320_run : box27686_27_gram1319_left.bind (run row27686Orientation.signs 31 0x817487a184a0849084a78493a083a07380739832873282a1a2719231a321213032108273a2712130321092302130321091732173a4714371327187317031) = box27686_27_gram1320_run0 :=
  box27686_27_gram1320_run0_eq

def box27686_27_gram1320 : Tree 12 := .close 31 0x817487a184a0849084a78493a083a07380739832873282a1a2719231a321213032108273a2712130321092302130321091732173a4714371327187317031
private theorem box27686_27_gram1320_checked : box27686_27_gram1320.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1319_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1320_run (by decide +kernel)

private def box27686_27_gram1321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1319_right.bind (run row27686Orientation.signs 2 0xa4718471))).map Grid.toRows)
private def box27686_27_gram1321_run0 : Option (Grid 12) := box27686_27_gram1321_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1321_run0_eq : (box27686_27_gram1319_right.bind (run row27686Orientation.signs 2 0xa4718471)) = box27686_27_gram1321_run0 := by decide +kernel

private theorem box27686_27_gram1321_run : box27686_27_gram1319_right.bind (run row27686Orientation.signs 2 0xa4718471) = box27686_27_gram1321_run0 :=
  box27686_27_gram1321_run0_eq

private def box27686_27_gram1321_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1321_run0 0 0 3 7 (79414942789378) false).map Grid.toRows)
private def box27686_27_gram1321_left : Option (Grid 12) := box27686_27_gram1321_leftRows.map Grid.ofRows
private theorem box27686_27_gram1321_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1321_run0 0 0 3 7 (79414942789378) false = box27686_27_gram1321_left := by decide +kernel

private def box27686_27_gram1321_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1321_run0 0 0 3 7 (79414942789378) true).map Grid.toRows)
private def box27686_27_gram1321_right : Option (Grid 12) := box27686_27_gram1321_rightRows.map Grid.ofRows
private theorem box27686_27_gram1321_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1321_run0 0 0 3 7 (79414942789378) true = box27686_27_gram1321_right := by decide +kernel

private def box27686_27_gram1322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1321_left.bind (run row27686Orientation.signs 9 0x81748490983084a7807387a187a3a3717031))).map Grid.toRows)
private def box27686_27_gram1322_run0 : Option (Grid 12) := box27686_27_gram1322_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1322_run0_eq : (box27686_27_gram1321_left.bind (run row27686Orientation.signs 9 0x81748490983084a7807387a187a3a3717031)) = box27686_27_gram1322_run0 := by decide +kernel

private theorem box27686_27_gram1322_run : box27686_27_gram1321_left.bind (run row27686Orientation.signs 9 0x81748490983084a7807387a187a3a3717031) = box27686_27_gram1322_run0 :=
  box27686_27_gram1322_run0_eq

def box27686_27_gram1322 : Tree 12 := .close 9 0x81748490983084a7807387a187a3a3717031
private theorem box27686_27_gram1322_checked : box27686_27_gram1322.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1321_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1322_run (by decide +kernel)

private def box27686_27_gram1323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1321_right.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_27_gram1323_run0 : Option (Grid 12) := box27686_27_gram1323_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1323_run0_eq : (box27686_27_gram1321_right.bind (run row27686Orientation.signs 1 0x7031)) = box27686_27_gram1323_run0 := by decide +kernel

private theorem box27686_27_gram1323_run : box27686_27_gram1321_right.bind (run row27686Orientation.signs 1 0x7031) = box27686_27_gram1323_run0 :=
  box27686_27_gram1323_run0_eq

private def box27686_27_gram1323_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1323_run0 0 0 1 10 (62116941193960) false).map Grid.toRows)
private def box27686_27_gram1323_left : Option (Grid 12) := box27686_27_gram1323_leftRows.map Grid.ofRows
private theorem box27686_27_gram1323_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1323_run0 0 0 1 10 (62116941193960) false = box27686_27_gram1323_left := by decide +kernel

private def box27686_27_gram1323_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1323_run0 0 0 1 10 (62116941193960) true).map Grid.toRows)
private def box27686_27_gram1323_right : Option (Grid 12) := box27686_27_gram1323_rightRows.map Grid.ofRows
private theorem box27686_27_gram1323_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1323_run0 0 0 1 10 (62116941193960) true = box27686_27_gram1323_right := by decide +kernel

private def box27686_27_gram1324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1323_left.bind (run row27686Orientation.signs 6 0x8741849098308173807387a1))).map Grid.toRows)
private def box27686_27_gram1324_run0 : Option (Grid 12) := box27686_27_gram1324_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1324_run0_eq : (box27686_27_gram1323_left.bind (run row27686Orientation.signs 6 0x8741849098308173807387a1)) = box27686_27_gram1324_run0 := by decide +kernel

private theorem box27686_27_gram1324_run : box27686_27_gram1323_left.bind (run row27686Orientation.signs 6 0x8741849098308173807387a1) = box27686_27_gram1324_run0 :=
  box27686_27_gram1324_run0_eq

def box27686_27_gram1324 : Tree 12 := .close 6 0x8741849098308173807387a1
private theorem box27686_27_gram1324_checked : box27686_27_gram1324.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1323_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1324_run (by decide +kernel)

private def box27686_27_gram1325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1323_right.bind (run row27686Orientation.signs 9 0x87418490984084a78173807387a187a3a371))).map Grid.toRows)
private def box27686_27_gram1325_run0 : Option (Grid 12) := box27686_27_gram1325_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1325_run0_eq : (box27686_27_gram1323_right.bind (run row27686Orientation.signs 9 0x87418490984084a78173807387a187a3a371)) = box27686_27_gram1325_run0 := by decide +kernel

private theorem box27686_27_gram1325_run : box27686_27_gram1323_right.bind (run row27686Orientation.signs 9 0x87418490984084a78173807387a187a3a371) = box27686_27_gram1325_run0 :=
  box27686_27_gram1325_run0_eq

def box27686_27_gram1325 : Tree 12 := .close 9 0x87418490984084a78173807387a187a3a371
private theorem box27686_27_gram1325_checked : box27686_27_gram1325.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1323_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1325_run (by decide +kernel)

def box27686_27_gram1323 : Tree 12 := .split 1 0x7031 1 10 (62116941193960) box27686_27_gram1324 box27686_27_gram1325
private theorem box27686_27_gram1323_checked : box27686_27_gram1323.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1321_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1323_run box27686_27_gram1323_left_eq box27686_27_gram1323_right_eq box27686_27_gram1324_checked box27686_27_gram1325_checked

def box27686_27_gram1321 : Tree 12 := .split 2 0xa4718471 3 7 (79414942789378) box27686_27_gram1322 box27686_27_gram1323
private theorem box27686_27_gram1321_checked : box27686_27_gram1321.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1319_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1321_run box27686_27_gram1321_left_eq box27686_27_gram1321_right_eq box27686_27_gram1322_checked box27686_27_gram1323_checked

def box27686_27_gram1319 : Tree 12 := .split 0 0x0 1 7 (-95348848973888) box27686_27_gram1320 box27686_27_gram1321
private theorem box27686_27_gram1319_checked : box27686_27_gram1319.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1315_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1319_run box27686_27_gram1319_left_eq box27686_27_gram1319_right_eq box27686_27_gram1320_checked box27686_27_gram1321_checked

def box27686_27_gram1315 : Tree 12 := .split 0 0x0 1 10 (50821322375375) box27686_27_gram1316 box27686_27_gram1319
private theorem box27686_27_gram1315_checked : box27686_27_gram1315.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1314_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1315_run box27686_27_gram1315_left_eq box27686_27_gram1315_right_eq box27686_27_gram1316_checked box27686_27_gram1319_checked

private def box27686_27_gram1326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1314_right.bind (run row27686Orientation.signs 16 0x71a881a787a187318721713282a1a271213032108273213032102130a2733271))).map Grid.toRows)
private def box27686_27_gram1326_run0 : Option (Grid 12) := box27686_27_gram1326_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1326_run0_eq : (box27686_27_gram1314_right.bind (run row27686Orientation.signs 16 0x71a881a787a187318721713282a1a271213032108273213032102130a2733271)) = box27686_27_gram1326_run0 := by decide +kernel

private theorem box27686_27_gram1326_run : box27686_27_gram1314_right.bind (run row27686Orientation.signs 16 0x71a881a787a187318721713282a1a271213032108273213032102130a2733271) = box27686_27_gram1326_run0 :=
  box27686_27_gram1326_run0_eq

def box27686_27_gram1326 : Tree 12 := .close 16 0x71a881a787a187318721713282a1a271213032108273213032102130a2733271
private theorem box27686_27_gram1326_checked : box27686_27_gram1326.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1314_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1326_run (by decide +kernel)

def box27686_27_gram1314 : Tree 12 := .split 6 0x321021303210213032103271 3 7 (91191764884487) box27686_27_gram1315 box27686_27_gram1326
theorem box27686_27_gram1314_checked : box27686_27_gram1314.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1313_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1314_run box27686_27_gram1314_left_eq box27686_27_gram1314_right_eq box27686_27_gram1315_checked box27686_27_gram1326_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
