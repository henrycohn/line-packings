module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box14.Bounds

/-! # Gram checks for row 27686 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_14_gram1271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1159_right.bind (run row27686Orientation.signs 2 0x75a1a351))).map Grid.toRows)
private def box27686_14_gram1271_run0 : Option (Grid 12) := box27686_14_gram1271_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1271_run0_eq : (box27686_14_gram1159_right.bind (run row27686Orientation.signs 2 0x75a1a351)) = box27686_14_gram1271_run0 := by decide +kernel

private theorem box27686_14_gram1271_run : box27686_14_gram1159_right.bind (run row27686Orientation.signs 2 0x75a1a351) = box27686_14_gram1271_run0 :=
  box27686_14_gram1271_run0_eq

private def box27686_14_gram1271_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1271_run0 0 0 3 7 (86900645242856) false).map Grid.toRows)
private def box27686_14_gram1271_left : Option (Grid 12) := box27686_14_gram1271_leftRows.map Grid.ofRows
private theorem box27686_14_gram1271_left_eq : splitChild? row27686Orientation.signs box27686_14_gram1271_run0 0 0 3 7 (86900645242856) false = box27686_14_gram1271_left := by decide +kernel

private def box27686_14_gram1271_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1271_run0 0 0 3 7 (86900645242856) true).map Grid.toRows)
private def box27686_14_gram1271_right : Option (Grid 12) := box27686_14_gram1271_rightRows.map Grid.ofRows
private theorem box27686_14_gram1271_right_eq : splitChild? row27686Orientation.signs box27686_14_gram1271_run0 0 0 3 7 (86900645242856) true = box27686_14_gram1271_right := by decide +kernel

private def box27686_14_gram1272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1271_left.bind (run row27686Orientation.signs 9 0x2130327070a2a031703171a5a17575a3a273))).map Grid.toRows)
private def box27686_14_gram1272_run0 : Option (Grid 12) := box27686_14_gram1272_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1272_run0_eq : (box27686_14_gram1271_left.bind (run row27686Orientation.signs 9 0x2130327070a2a031703171a5a17575a3a273)) = box27686_14_gram1272_run0 := by decide +kernel

private theorem box27686_14_gram1272_run : box27686_14_gram1271_left.bind (run row27686Orientation.signs 9 0x2130327070a2a031703171a5a17575a3a273) = box27686_14_gram1272_run0 :=
  box27686_14_gram1272_run0_eq

private def box27686_14_gram1272_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1272_run0 0 0 1 7 (-46471656749340) false).map Grid.toRows)
private def box27686_14_gram1272_left : Option (Grid 12) := box27686_14_gram1272_leftRows.map Grid.ofRows
private theorem box27686_14_gram1272_left_eq : splitChild? row27686Orientation.signs box27686_14_gram1272_run0 0 0 1 7 (-46471656749340) false = box27686_14_gram1272_left := by decide +kernel

private def box27686_14_gram1272_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1272_run0 0 0 1 7 (-46471656749340) true).map Grid.toRows)
private def box27686_14_gram1272_right : Option (Grid 12) := box27686_14_gram1272_rightRows.map Grid.ofRows
private theorem box27686_14_gram1272_right_eq : splitChild? row27686Orientation.signs box27686_14_gram1272_run0 0 0 1 7 (-46471656749340) true = box27686_14_gram1272_right := by decide +kernel

private def box27686_14_gram1273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1272_left.bind (run row27686Orientation.signs 2 0x32a7a371))).map Grid.toRows)
private def box27686_14_gram1273_run0 : Option (Grid 12) := box27686_14_gram1273_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1273_run0_eq : (box27686_14_gram1272_left.bind (run row27686Orientation.signs 2 0x32a7a371)) = box27686_14_gram1273_run0 := by decide +kernel

private theorem box27686_14_gram1273_run : box27686_14_gram1272_left.bind (run row27686Orientation.signs 2 0x32a7a371) = box27686_14_gram1273_run0 :=
  box27686_14_gram1273_run0_eq

private def box27686_14_gram1273_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1273_run0 0 0 1 10 (174818250494023) false).map Grid.toRows)
private def box27686_14_gram1273_left : Option (Grid 12) := box27686_14_gram1273_leftRows.map Grid.ofRows
private theorem box27686_14_gram1273_left_eq : splitChild? row27686Orientation.signs box27686_14_gram1273_run0 0 0 1 10 (174818250494023) false = box27686_14_gram1273_left := by decide +kernel

private def box27686_14_gram1273_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1273_run0 0 0 1 10 (174818250494023) true).map Grid.toRows)
private def box27686_14_gram1273_right : Option (Grid 12) := box27686_14_gram1273_rightRows.map Grid.ofRows
private theorem box27686_14_gram1273_right_eq : splitChild? row27686Orientation.signs box27686_14_gram1273_run0 0 0 1 10 (174818250494023) true = box27686_14_gram1273_right := by decide +kernel

private def box27686_14_gram1274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1273_left.bind (run row27686Orientation.signs 11 0x32a0a27370a232a0a0517051a273507370a275a1a031))).map Grid.toRows)
private def box27686_14_gram1274_run0 : Option (Grid 12) := box27686_14_gram1274_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1274_run0_eq : (box27686_14_gram1273_left.bind (run row27686Orientation.signs 11 0x32a0a27370a232a0a0517051a273507370a275a1a031)) = box27686_14_gram1274_run0 := by decide +kernel

private theorem box27686_14_gram1274_run : box27686_14_gram1273_left.bind (run row27686Orientation.signs 11 0x32a0a27370a232a0a0517051a273507370a275a1a031) = box27686_14_gram1274_run0 :=
  box27686_14_gram1274_run0_eq

private def box27686_14_gram1274_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1274_run0 0 0 3 7 (74934844523091) false).map Grid.toRows)
private def box27686_14_gram1274_left : Option (Grid 12) := box27686_14_gram1274_leftRows.map Grid.ofRows
private theorem box27686_14_gram1274_left_eq : splitChild? row27686Orientation.signs box27686_14_gram1274_run0 0 0 3 7 (74934844523091) false = box27686_14_gram1274_left := by decide +kernel

private def box27686_14_gram1274_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1274_run0 0 0 3 7 (74934844523091) true).map Grid.toRows)
private def box27686_14_gram1274_right : Option (Grid 12) := box27686_14_gram1274_rightRows.map Grid.ofRows
private theorem box27686_14_gram1274_right_eq : splitChild? row27686Orientation.signs box27686_14_gram1274_run0 0 0 3 7 (74934844523091) true = box27686_14_gram1274_right := by decide +kernel

private def box27686_14_gram1275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1274_left.bind (run row27686Orientation.signs 16 0x312032a721a7a273a3212130321021a7a27332a0213032a7a273a072a3717031))).map Grid.toRows)
private def box27686_14_gram1275_run0 : Option (Grid 12) := box27686_14_gram1275_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1275_run0_eq : (box27686_14_gram1274_left.bind (run row27686Orientation.signs 16 0x312032a721a7a273a3212130321021a7a27332a0213032a7a273a072a3717031)) = box27686_14_gram1275_run0 := by decide +kernel

private theorem box27686_14_gram1275_run : box27686_14_gram1274_left.bind (run row27686Orientation.signs 16 0x312032a721a7a273a3212130321021a7a27332a0213032a7a273a072a3717031) = box27686_14_gram1275_run0 :=
  box27686_14_gram1275_run0_eq

def box27686_14_gram1275 : Tree 12 := .close 16 0x312032a721a7a273a3212130321021a7a27332a0213032a7a273a072a3717031
private theorem box27686_14_gram1275_checked : box27686_14_gram1275.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1274_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram1275_run (by decide +kernel)

private def box27686_14_gram1276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1274_right.bind (run row27686Orientation.signs 15 0xa372a3212130321021a7a27332712130321032a721a7a273a37132702130))).map Grid.toRows)
private def box27686_14_gram1276_run0 : Option (Grid 12) := box27686_14_gram1276_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1276_run0_eq : (box27686_14_gram1274_right.bind (run row27686Orientation.signs 15 0xa372a3212130321021a7a27332712130321032a721a7a273a37132702130)) = box27686_14_gram1276_run0 := by decide +kernel

private theorem box27686_14_gram1276_run : box27686_14_gram1274_right.bind (run row27686Orientation.signs 15 0xa372a3212130321021a7a27332712130321032a721a7a273a37132702130) = box27686_14_gram1276_run0 :=
  box27686_14_gram1276_run0_eq

def box27686_14_gram1276 : Tree 12 := .close 15 0xa372a3212130321021a7a27332712130321032a721a7a273a37132702130
private theorem box27686_14_gram1276_checked : box27686_14_gram1276.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1274_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram1276_run (by decide +kernel)

def box27686_14_gram1274 : Tree 12 := .split 11 0x32a0a27370a232a0a0517051a273507370a275a1a031 3 7 (74934844523091) box27686_14_gram1275 box27686_14_gram1276
private theorem box27686_14_gram1274_checked : box27686_14_gram1274.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1273_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram1274_run box27686_14_gram1274_left_eq box27686_14_gram1274_right_eq box27686_14_gram1275_checked box27686_14_gram1276_checked

private def box27686_14_gram1277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1273_right.bind (run row27686Orientation.signs 1 0xa531))).map Grid.toRows)
private def box27686_14_gram1277_run0 : Option (Grid 12) := box27686_14_gram1277_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1277_run0_eq : (box27686_14_gram1273_right.bind (run row27686Orientation.signs 1 0xa531)) = box27686_14_gram1277_run0 := by decide +kernel

private theorem box27686_14_gram1277_run : box27686_14_gram1273_right.bind (run row27686Orientation.signs 1 0xa531) = box27686_14_gram1277_run0 :=
  box27686_14_gram1277_run0_eq

def box27686_14_gram1277 : Tree 12 := .close 1 0xa531
private theorem box27686_14_gram1277_checked : box27686_14_gram1277.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1273_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram1277_run (by decide +kernel)

def box27686_14_gram1273 : Tree 12 := .split 2 0x32a7a371 1 10 (174818250494023) box27686_14_gram1274 box27686_14_gram1277
private theorem box27686_14_gram1273_checked : box27686_14_gram1273.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1272_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram1273_run box27686_14_gram1273_left_eq box27686_14_gram1273_right_eq box27686_14_gram1274_checked box27686_14_gram1277_checked

private def box27686_14_gram1278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1272_right.bind (run row27686Orientation.signs 16 0x21a7a273a372a271a32132a02130321032a721a7a17575a3a273a072a3717031))).map Grid.toRows)
private def box27686_14_gram1278_run0 : Option (Grid 12) := box27686_14_gram1278_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1278_run0_eq : (box27686_14_gram1272_right.bind (run row27686Orientation.signs 16 0x21a7a273a372a271a32132a02130321032a721a7a17575a3a273a072a3717031)) = box27686_14_gram1278_run0 := by decide +kernel

private theorem box27686_14_gram1278_run : box27686_14_gram1272_right.bind (run row27686Orientation.signs 16 0x21a7a273a372a271a32132a02130321032a721a7a17575a3a273a072a3717031) = box27686_14_gram1278_run0 :=
  box27686_14_gram1278_run0_eq

def box27686_14_gram1278 : Tree 12 := .close 16 0x21a7a273a372a271a32132a02130321032a721a7a17575a3a273a072a3717031
private theorem box27686_14_gram1278_checked : box27686_14_gram1278.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1272_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram1278_run (by decide +kernel)

def box27686_14_gram1272 : Tree 12 := .split 9 0x2130327070a2a031703171a5a17575a3a273 1 7 (-46471656749340) box27686_14_gram1273 box27686_14_gram1278
private theorem box27686_14_gram1272_checked : box27686_14_gram1272.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1271_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram1272_run box27686_14_gram1272_left_eq box27686_14_gram1272_right_eq box27686_14_gram1273_checked box27686_14_gram1278_checked

private def box27686_14_gram1279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1271_right.bind (run row27686Orientation.signs 16 0x2130321032a7a351435153412130321054a1a471213043a732a7a17575a3a273))).map Grid.toRows)
private def box27686_14_gram1279_run0 : Option (Grid 12) := box27686_14_gram1279_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1279_run0_eq : (box27686_14_gram1271_right.bind (run row27686Orientation.signs 16 0x2130321032a7a351435153412130321054a1a471213043a732a7a17575a3a273)) = box27686_14_gram1279_run0 := by decide +kernel

private theorem box27686_14_gram1279_run : box27686_14_gram1271_right.bind (run row27686Orientation.signs 16 0x2130321032a7a351435153412130321054a1a471213043a732a7a17575a3a273) = box27686_14_gram1279_run0 :=
  box27686_14_gram1279_run0_eq

private def box27686_14_gram1279_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1279_run0 0 0 1 7 (-46462294838495) false).map Grid.toRows)
private def box27686_14_gram1279_left : Option (Grid 12) := box27686_14_gram1279_leftRows.map Grid.ofRows
private theorem box27686_14_gram1279_left_eq : splitChild? row27686Orientation.signs box27686_14_gram1279_run0 0 0 1 7 (-46462294838495) false = box27686_14_gram1279_left := by decide +kernel

private def box27686_14_gram1279_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1279_run0 0 0 1 7 (-46462294838495) true).map Grid.toRows)
private def box27686_14_gram1279_right : Option (Grid 12) := box27686_14_gram1279_rightRows.map Grid.ofRows
private theorem box27686_14_gram1279_right_eq : splitChild? row27686Orientation.signs box27686_14_gram1279_run0 0 0 1 7 (-46462294838495) true = box27686_14_gram1279_right := by decide +kernel

private def box27686_14_gram1280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1279_left.bind (run row27686Orientation.signs 21 0x7241423143212130321032a721a7a273a372a3515321213032102174a2734271423142a7a47143715271))).map Grid.toRows)
private def box27686_14_gram1280_run0 : Option (Grid 12) := box27686_14_gram1280_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1280_run0_eq : (box27686_14_gram1279_left.bind (run row27686Orientation.signs 21 0x7241423143212130321032a721a7a273a372a3515321213032102174a2734271423142a7a47143715271)) = box27686_14_gram1280_run0 := by decide +kernel

private theorem box27686_14_gram1280_run : box27686_14_gram1279_left.bind (run row27686Orientation.signs 21 0x7241423143212130321032a721a7a273a372a3515321213032102174a2734271423142a7a47143715271) = box27686_14_gram1280_run0 :=
  box27686_14_gram1280_run0_eq

def box27686_14_gram1280 : Tree 12 := .close 21 0x7241423143212130321032a721a7a273a372a3515321213032102174a2734271423142a7a47143715271
private theorem box27686_14_gram1280_checked : box27686_14_gram1280.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1279_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram1280_run (by decide +kernel)

private def box27686_14_gram1281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1279_right.bind (run row27686Orientation.signs 3 0x21a7a2733271))).map Grid.toRows)
private def box27686_14_gram1281_run0 : Option (Grid 12) := box27686_14_gram1281_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1281_run0_eq : (box27686_14_gram1279_right.bind (run row27686Orientation.signs 3 0x21a7a2733271)) = box27686_14_gram1281_run0 := by decide +kernel

private theorem box27686_14_gram1281_run : box27686_14_gram1279_right.bind (run row27686Orientation.signs 3 0x21a7a2733271) = box27686_14_gram1281_run0 :=
  box27686_14_gram1281_run0_eq

def box27686_14_gram1281 : Tree 12 := .close 3 0x21a7a2733271
private theorem box27686_14_gram1281_checked : box27686_14_gram1281.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1279_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram1281_run (by decide +kernel)

def box27686_14_gram1279 : Tree 12 := .split 16 0x2130321032a7a351435153412130321054a1a471213043a732a7a17575a3a273 1 7 (-46462294838495) box27686_14_gram1280 box27686_14_gram1281
private theorem box27686_14_gram1279_checked : box27686_14_gram1279.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1271_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram1279_run box27686_14_gram1279_left_eq box27686_14_gram1279_right_eq box27686_14_gram1280_checked box27686_14_gram1281_checked

def box27686_14_gram1271 : Tree 12 := .split 2 0x75a1a351 3 7 (86900645242856) box27686_14_gram1272 box27686_14_gram1279
theorem box27686_14_gram1271_checked : box27686_14_gram1271.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1159_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram1271_run box27686_14_gram1271_left_eq box27686_14_gram1271_right_eq box27686_14_gram1272_checked box27686_14_gram1279_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
