module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box16.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box16.Bounds

/-! # Gram checks for row 27686 on coherence interval 16

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_16_gram1405_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1281_right.bind (run row27686Orientation.signs 2 0x75a1a351))).map Grid.toRows)
private def box27686_16_gram1405_run0 : Option (Grid 12) := box27686_16_gram1405_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1405_run0_eq : (box27686_16_gram1281_right.bind (run row27686Orientation.signs 2 0x75a1a351)) = box27686_16_gram1405_run0 := by decide +kernel

private theorem box27686_16_gram1405_run : box27686_16_gram1281_right.bind (run row27686Orientation.signs 2 0x75a1a351) = box27686_16_gram1405_run0 :=
  box27686_16_gram1405_run0_eq

private def box27686_16_gram1405_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1405_run0 0 0 3 7 (87553456830974) false).map Grid.toRows)
private def box27686_16_gram1405_left : Option (Grid 12) := box27686_16_gram1405_leftRows.map Grid.ofRows
private theorem box27686_16_gram1405_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1405_run0 0 0 3 7 (87553456830974) false = box27686_16_gram1405_left := by decide +kernel

private def box27686_16_gram1405_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1405_run0 0 0 3 7 (87553456830974) true).map Grid.toRows)
private def box27686_16_gram1405_right : Option (Grid 12) := box27686_16_gram1405_rightRows.map Grid.ofRows
private theorem box27686_16_gram1405_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1405_run0 0 0 3 7 (87553456830974) true = box27686_16_gram1405_right := by decide +kernel

private def box27686_16_gram1406_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1405_left.bind (run row27686Orientation.signs 6 0x2130327070a2a0317031a273))).map Grid.toRows)
private def box27686_16_gram1406_run0 : Option (Grid 12) := box27686_16_gram1406_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1406_run0_eq : (box27686_16_gram1405_left.bind (run row27686Orientation.signs 6 0x2130327070a2a0317031a273)) = box27686_16_gram1406_run0 := by decide +kernel

private theorem box27686_16_gram1406_run : box27686_16_gram1405_left.bind (run row27686Orientation.signs 6 0x2130327070a2a0317031a273) = box27686_16_gram1406_run0 :=
  box27686_16_gram1406_run0_eq

private def box27686_16_gram1406_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1406_run0 0 0 1 7 (-47365805197444) false).map Grid.toRows)
private def box27686_16_gram1406_left : Option (Grid 12) := box27686_16_gram1406_leftRows.map Grid.ofRows
private theorem box27686_16_gram1406_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1406_run0 0 0 1 7 (-47365805197444) false = box27686_16_gram1406_left := by decide +kernel

private def box27686_16_gram1406_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1406_run0 0 0 1 7 (-47365805197444) true).map Grid.toRows)
private def box27686_16_gram1406_right : Option (Grid 12) := box27686_16_gram1406_rightRows.map Grid.ofRows
private theorem box27686_16_gram1406_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1406_run0 0 0 1 7 (-47365805197444) true = box27686_16_gram1406_right := by decide +kernel

private def box27686_16_gram1407_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1406_left.bind (run row27686Orientation.signs 2 0x32a7a371))).map Grid.toRows)
private def box27686_16_gram1407_run0 : Option (Grid 12) := box27686_16_gram1407_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1407_run0_eq : (box27686_16_gram1406_left.bind (run row27686Orientation.signs 2 0x32a7a371)) = box27686_16_gram1407_run0 := by decide +kernel

private theorem box27686_16_gram1407_run : box27686_16_gram1406_left.bind (run row27686Orientation.signs 2 0x32a7a371) = box27686_16_gram1407_run0 :=
  box27686_16_gram1407_run0_eq

private def box27686_16_gram1407_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1407_run0 0 0 1 10 (175376597148404) false).map Grid.toRows)
private def box27686_16_gram1407_left : Option (Grid 12) := box27686_16_gram1407_leftRows.map Grid.ofRows
private theorem box27686_16_gram1407_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1407_run0 0 0 1 10 (175376597148404) false = box27686_16_gram1407_left := by decide +kernel

private def box27686_16_gram1407_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1407_run0 0 0 1 10 (175376597148404) true).map Grid.toRows)
private def box27686_16_gram1407_right : Option (Grid 12) := box27686_16_gram1407_rightRows.map Grid.ofRows
private theorem box27686_16_gram1407_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1407_run0 0 0 1 10 (175376597148404) true = box27686_16_gram1407_right := by decide +kernel

private def box27686_16_gram1408_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1407_left.bind (run row27686Orientation.signs 6 0x21307051507370a275a1a031))).map Grid.toRows)
private def box27686_16_gram1408_run0 : Option (Grid 12) := box27686_16_gram1408_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1408_run0_eq : (box27686_16_gram1407_left.bind (run row27686Orientation.signs 6 0x21307051507370a275a1a031)) = box27686_16_gram1408_run0 := by decide +kernel

private theorem box27686_16_gram1408_run : box27686_16_gram1407_left.bind (run row27686Orientation.signs 6 0x21307051507370a275a1a031) = box27686_16_gram1408_run0 :=
  box27686_16_gram1408_run0_eq

private def box27686_16_gram1408_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1408_run0 0 0 3 7 (75615993679327) false).map Grid.toRows)
private def box27686_16_gram1408_left : Option (Grid 12) := box27686_16_gram1408_leftRows.map Grid.ofRows
private theorem box27686_16_gram1408_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1408_run0 0 0 3 7 (75615993679327) false = box27686_16_gram1408_left := by decide +kernel

private def box27686_16_gram1408_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1408_run0 0 0 3 7 (75615993679327) true).map Grid.toRows)
private def box27686_16_gram1408_right : Option (Grid 12) := box27686_16_gram1408_rightRows.map Grid.ofRows
private theorem box27686_16_gram1408_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1408_run0 0 0 3 7 (75615993679327) true = box27686_16_gram1408_right := by decide +kernel

private def box27686_16_gram1409_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1408_left.bind (run row27686Orientation.signs 20 0x312032a721a7a273a372a3212130321021a7a27332a02130321032a721a7a273a072a37170313270))).map Grid.toRows)
private def box27686_16_gram1409_run0 : Option (Grid 12) := box27686_16_gram1409_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1409_run0_eq : (box27686_16_gram1408_left.bind (run row27686Orientation.signs 20 0x312032a721a7a273a372a3212130321021a7a27332a02130321032a721a7a273a072a37170313270)) = box27686_16_gram1409_run0 := by decide +kernel

private theorem box27686_16_gram1409_run : box27686_16_gram1408_left.bind (run row27686Orientation.signs 20 0x312032a721a7a273a372a3212130321021a7a27332a02130321032a721a7a273a072a37170313270) = box27686_16_gram1409_run0 :=
  box27686_16_gram1409_run0_eq

def box27686_16_gram1409 : Tree 12 := .close 20 0x312032a721a7a273a372a3212130321021a7a27332a02130321032a721a7a273a072a37170313270
private theorem box27686_16_gram1409_checked : box27686_16_gram1409.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1408_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1409_run (by decide +kernel)

private def box27686_16_gram1410_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1408_right.bind (run row27686Orientation.signs 13 0x10a3a372321021a7a27332a0213032a7a273a072a37170313270))).map Grid.toRows)
private def box27686_16_gram1410_run0 : Option (Grid 12) := box27686_16_gram1410_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1410_run0_eq : (box27686_16_gram1408_right.bind (run row27686Orientation.signs 13 0x10a3a372321021a7a27332a0213032a7a273a072a37170313270)) = box27686_16_gram1410_run0 := by decide +kernel

private theorem box27686_16_gram1410_run : box27686_16_gram1408_right.bind (run row27686Orientation.signs 13 0x10a3a372321021a7a27332a0213032a7a273a072a37170313270) = box27686_16_gram1410_run0 :=
  box27686_16_gram1410_run0_eq

def box27686_16_gram1410 : Tree 12 := .close 13 0x10a3a372321021a7a27332a0213032a7a273a072a37170313270
private theorem box27686_16_gram1410_checked : box27686_16_gram1410.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1408_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1410_run (by decide +kernel)

def box27686_16_gram1408 : Tree 12 := .split 6 0x21307051507370a275a1a031 3 7 (75615993679327) box27686_16_gram1409 box27686_16_gram1410
private theorem box27686_16_gram1408_checked : box27686_16_gram1408.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1407_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1408_run box27686_16_gram1408_left_eq box27686_16_gram1408_right_eq box27686_16_gram1409_checked box27686_16_gram1410_checked

private def box27686_16_gram1411_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1407_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_16_gram1411_run0 : Option (Grid 12) := box27686_16_gram1411_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1411_run0_eq : (box27686_16_gram1407_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_16_gram1411_run0 := by decide +kernel

private theorem box27686_16_gram1411_run : box27686_16_gram1407_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_16_gram1411_run0 :=
  box27686_16_gram1411_run0_eq

def box27686_16_gram1411 : Tree 12 := .close 1 0xa031
private theorem box27686_16_gram1411_checked : box27686_16_gram1411.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1407_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1411_run (by decide +kernel)

def box27686_16_gram1407 : Tree 12 := .split 2 0x32a7a371 1 10 (175376597148404) box27686_16_gram1408 box27686_16_gram1411
private theorem box27686_16_gram1407_checked : box27686_16_gram1407.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1406_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1407_run box27686_16_gram1407_left_eq box27686_16_gram1407_right_eq box27686_16_gram1408_checked box27686_16_gram1411_checked

private def box27686_16_gram1412_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1406_right.bind (run row27686Orientation.signs 12 0x321021a7a27332a02130321032a721a7a273a072a3717031))).map Grid.toRows)
private def box27686_16_gram1412_run0 : Option (Grid 12) := box27686_16_gram1412_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1412_run0_eq : (box27686_16_gram1406_right.bind (run row27686Orientation.signs 12 0x321021a7a27332a02130321032a721a7a273a072a3717031)) = box27686_16_gram1412_run0 := by decide +kernel

private theorem box27686_16_gram1412_run : box27686_16_gram1406_right.bind (run row27686Orientation.signs 12 0x321021a7a27332a02130321032a721a7a273a072a3717031) = box27686_16_gram1412_run0 :=
  box27686_16_gram1412_run0_eq

def box27686_16_gram1412 : Tree 12 := .close 12 0x321021a7a27332a02130321032a721a7a273a072a3717031
private theorem box27686_16_gram1412_checked : box27686_16_gram1412.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1406_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1412_run (by decide +kernel)

def box27686_16_gram1406 : Tree 12 := .split 6 0x2130327070a2a0317031a273 1 7 (-47365805197444) box27686_16_gram1407 box27686_16_gram1412
private theorem box27686_16_gram1406_checked : box27686_16_gram1406.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1405_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1406_run box27686_16_gram1406_left_eq box27686_16_gram1406_right_eq box27686_16_gram1407_checked box27686_16_gram1412_checked

private def box27686_16_gram1413_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1405_right.bind (run row27686Orientation.signs 24 0x21303210213032102130321054a12130321032a7a17575a3a273a35153412130321054a1a471213043a732a7a17575a3))).map Grid.toRows)
private def box27686_16_gram1413_run0 : Option (Grid 12) := box27686_16_gram1413_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1413_run0_eq : (box27686_16_gram1405_right.bind (run row27686Orientation.signs 24 0x21303210213032102130321054a12130321032a7a17575a3a273a35153412130321054a1a471213043a732a7a17575a3)) = box27686_16_gram1413_run0 := by decide +kernel

private theorem box27686_16_gram1413_run : box27686_16_gram1405_right.bind (run row27686Orientation.signs 24 0x21303210213032102130321054a12130321032a7a17575a3a273a35153412130321054a1a471213043a732a7a17575a3) = box27686_16_gram1413_run0 :=
  box27686_16_gram1413_run0_eq

private def box27686_16_gram1413_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1413_run0 0 0 1 7 (-47369959473807) false).map Grid.toRows)
private def box27686_16_gram1413_left : Option (Grid 12) := box27686_16_gram1413_leftRows.map Grid.ofRows
private theorem box27686_16_gram1413_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1413_run0 0 0 1 7 (-47369959473807) false = box27686_16_gram1413_left := by decide +kernel

private def box27686_16_gram1413_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1413_run0 0 0 1 7 (-47369959473807) true).map Grid.toRows)
private def box27686_16_gram1413_right : Option (Grid 12) := box27686_16_gram1413_rightRows.map Grid.ofRows
private theorem box27686_16_gram1413_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1413_run0 0 0 1 7 (-47369959473807) true = box27686_16_gram1413_right := by decide +kernel

private def box27686_16_gram1414_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1413_left.bind (run row27686Orientation.signs 32 0x321032a721a7a273a372a35153212130321032a721a7a2735271a35153212130321032a721a775a3a273a35153212130321032a721a7a2735271a35153212130321032a721a775a3a2735271a35153212130321032a775a35271a35153212130321032a775a35271a35153212130321032a775a35271a3515321213032a775a3a351534143715271))).map Grid.toRows)
private def box27686_16_gram1414_run0 : Option (Grid 12) := box27686_16_gram1414_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1414_run0_eq : (box27686_16_gram1413_left.bind (run row27686Orientation.signs 32 0x321032a721a7a273a372a35153212130321032a721a7a2735271a35153212130321032a721a775a3a273a35153212130321032a721a7a2735271a35153212130321032a721a775a3a2735271a35153212130321032a775a35271a35153212130321032a775a35271a35153212130321032a775a35271a3515321213032a775a3a351534143715271)) = box27686_16_gram1414_run0 := by decide +kernel

private def box27686_16_gram1414_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1414_run0.bind (run row27686Orientation.signs 32 0x321032a721a7a273a372a35153212130321032a721a7a2735271a35153212130321032a721a775a3a273a35153212130321032a721a7a2735271a35153212130321032a721a775a3))).map Grid.toRows)
private def box27686_16_gram1414_run32 : Option (Grid 12) := box27686_16_gram1414_run32Rows.map Grid.ofRows
private theorem box27686_16_gram1414_run32_eq : (box27686_16_gram1414_run0.bind (run row27686Orientation.signs 32 0x321032a721a7a273a372a35153212130321032a721a7a2735271a35153212130321032a721a775a3a273a35153212130321032a721a7a2735271a35153212130321032a721a775a3)) = box27686_16_gram1414_run32 := by decide +kernel

private def box27686_16_gram1414_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1414_run32.bind (run row27686Orientation.signs 4 0x321032a721a7a273))).map Grid.toRows)
private def box27686_16_gram1414_run64 : Option (Grid 12) := box27686_16_gram1414_run64Rows.map Grid.ofRows
private theorem box27686_16_gram1414_run64_eq : (box27686_16_gram1414_run32.bind (run row27686Orientation.signs 4 0x321032a721a7a273)) = box27686_16_gram1414_run64 := by decide +kernel

private theorem box27686_16_gram1414_run : box27686_16_gram1413_left.bind (run row27686Orientation.signs 68 0x321032a721a7a273a372a35153212130321032a721a7a2735271a35153212130321032a721a775a3a273a35153212130321032a721a7a2735271a35153212130321032a721a775a3a2735271a35153212130321032a775a35271a35153212130321032a775a35271a35153212130321032a775a35271a3515321213032a775a3a351534143715271) = box27686_16_gram1414_run64 :=
  run_from_eq row27686Orientation.signs 32 36 0x321032a721a7a273a372a35153212130321032a721a7a2735271a35153212130321032a721a775a3a273a35153212130321032a721a7a2735271a35153212130321032a721a775a3a2735271a35153212130321032a775a35271a35153212130321032a775a35271a35153212130321032a775a35271a3515321213032a775a3a351534143715271 box27686_16_gram1414_run0_eq (run_from_eq row27686Orientation.signs 32 4 0x321032a721a7a273a372a35153212130321032a721a7a2735271a35153212130321032a721a775a3a273a35153212130321032a721a7a2735271a35153212130321032a721a775a3 box27686_16_gram1414_run32_eq (box27686_16_gram1414_run64_eq))

def box27686_16_gram1414 : Tree 12 := .close 68 0x321032a721a7a273a372a35153212130321032a721a7a2735271a35153212130321032a721a775a3a273a35153212130321032a721a7a2735271a35153212130321032a721a775a3a2735271a35153212130321032a775a35271a35153212130321032a775a35271a35153212130321032a775a35271a3515321213032a775a3a351534143715271
private theorem box27686_16_gram1414_checked : box27686_16_gram1414.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1413_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1414_run (by decide +kernel)

private def box27686_16_gram1415_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1413_right.bind (run row27686Orientation.signs 3 0x21a7a2733271))).map Grid.toRows)
private def box27686_16_gram1415_run0 : Option (Grid 12) := box27686_16_gram1415_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1415_run0_eq : (box27686_16_gram1413_right.bind (run row27686Orientation.signs 3 0x21a7a2733271)) = box27686_16_gram1415_run0 := by decide +kernel

private theorem box27686_16_gram1415_run : box27686_16_gram1413_right.bind (run row27686Orientation.signs 3 0x21a7a2733271) = box27686_16_gram1415_run0 :=
  box27686_16_gram1415_run0_eq

def box27686_16_gram1415 : Tree 12 := .close 3 0x21a7a2733271
private theorem box27686_16_gram1415_checked : box27686_16_gram1415.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1413_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1415_run (by decide +kernel)

def box27686_16_gram1413 : Tree 12 := .split 24 0x21303210213032102130321054a12130321032a7a17575a3a273a35153412130321054a1a471213043a732a7a17575a3 1 7 (-47369959473807) box27686_16_gram1414 box27686_16_gram1415
private theorem box27686_16_gram1413_checked : box27686_16_gram1413.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1405_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1413_run box27686_16_gram1413_left_eq box27686_16_gram1413_right_eq box27686_16_gram1414_checked box27686_16_gram1415_checked

def box27686_16_gram1405 : Tree 12 := .split 2 0x75a1a351 3 7 (87553456830974) box27686_16_gram1406 box27686_16_gram1413
theorem box27686_16_gram1405_checked : box27686_16_gram1405.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1281_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1405_run box27686_16_gram1405_left_eq box27686_16_gram1405_right_eq box27686_16_gram1406_checked box27686_16_gram1413_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
