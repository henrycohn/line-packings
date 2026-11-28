module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box15.Bounds

/-! # Gram checks for row 27686 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_15_gram1329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1213_right.bind (run row27686Orientation.signs 2 0x75a1a351))).map Grid.toRows)
private def box27686_15_gram1329_run0 : Option (Grid 12) := box27686_15_gram1329_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1329_run0_eq : (box27686_15_gram1213_right.bind (run row27686Orientation.signs 2 0x75a1a351)) = box27686_15_gram1329_run0 := by decide +kernel

private theorem box27686_15_gram1329_run : box27686_15_gram1213_right.bind (run row27686Orientation.signs 2 0x75a1a351) = box27686_15_gram1329_run0 :=
  box27686_15_gram1329_run0_eq

private def box27686_15_gram1329_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1329_run0 0 0 3 7 (87226717654262) false).map Grid.toRows)
private def box27686_15_gram1329_left : Option (Grid 12) := box27686_15_gram1329_leftRows.map Grid.ofRows
private theorem box27686_15_gram1329_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1329_run0 0 0 3 7 (87226717654262) false = box27686_15_gram1329_left := by decide +kernel

private def box27686_15_gram1329_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1329_run0 0 0 3 7 (87226717654262) true).map Grid.toRows)
private def box27686_15_gram1329_right : Option (Grid 12) := box27686_15_gram1329_rightRows.map Grid.ofRows
private theorem box27686_15_gram1329_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1329_run0 0 0 3 7 (87226717654262) true = box27686_15_gram1329_right := by decide +kernel

private def box27686_15_gram1330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1329_left.bind (run row27686Orientation.signs 6 0x2130327070a2a273a0317031))).map Grid.toRows)
private def box27686_15_gram1330_run0 : Option (Grid 12) := box27686_15_gram1330_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1330_run0_eq : (box27686_15_gram1329_left.bind (run row27686Orientation.signs 6 0x2130327070a2a273a0317031)) = box27686_15_gram1330_run0 := by decide +kernel

private theorem box27686_15_gram1330_run : box27686_15_gram1329_left.bind (run row27686Orientation.signs 6 0x2130327070a2a273a0317031) = box27686_15_gram1330_run0 :=
  box27686_15_gram1330_run0_eq

private def box27686_15_gram1330_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1330_run0 0 0 1 7 (-46918331195927) false).map Grid.toRows)
private def box27686_15_gram1330_left : Option (Grid 12) := box27686_15_gram1330_leftRows.map Grid.ofRows
private theorem box27686_15_gram1330_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1330_run0 0 0 1 7 (-46918331195927) false = box27686_15_gram1330_left := by decide +kernel

private def box27686_15_gram1330_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1330_run0 0 0 1 7 (-46918331195927) true).map Grid.toRows)
private def box27686_15_gram1330_right : Option (Grid 12) := box27686_15_gram1330_rightRows.map Grid.ofRows
private theorem box27686_15_gram1330_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1330_run0 0 0 1 7 (-46918331195927) true = box27686_15_gram1330_right := by decide +kernel

private def box27686_15_gram1331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1330_left.bind (run row27686Orientation.signs 2 0x32a7a371))).map Grid.toRows)
private def box27686_15_gram1331_run0 : Option (Grid 12) := box27686_15_gram1331_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1331_run0_eq : (box27686_15_gram1330_left.bind (run row27686Orientation.signs 2 0x32a7a371)) = box27686_15_gram1331_run0 := by decide +kernel

private theorem box27686_15_gram1331_run : box27686_15_gram1330_left.bind (run row27686Orientation.signs 2 0x32a7a371) = box27686_15_gram1331_run0 :=
  box27686_15_gram1331_run0_eq

private def box27686_15_gram1331_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1331_run0 0 0 1 10 (175097592801792) false).map Grid.toRows)
private def box27686_15_gram1331_left : Option (Grid 12) := box27686_15_gram1331_leftRows.map Grid.ofRows
private theorem box27686_15_gram1331_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1331_run0 0 0 1 10 (175097592801792) false = box27686_15_gram1331_left := by decide +kernel

private def box27686_15_gram1331_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1331_run0 0 0 1 10 (175097592801792) true).map Grid.toRows)
private def box27686_15_gram1331_right : Option (Grid 12) := box27686_15_gram1331_rightRows.map Grid.ofRows
private theorem box27686_15_gram1331_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1331_run0 0 0 1 10 (175097592801792) true = box27686_15_gram1331_right := by decide +kernel

private def box27686_15_gram1332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1331_left.bind (run row27686Orientation.signs 13 0x2130327070a2a0515031a27353717051507370a275a1a471a031))).map Grid.toRows)
private def box27686_15_gram1332_run0 : Option (Grid 12) := box27686_15_gram1332_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1332_run0_eq : (box27686_15_gram1331_left.bind (run row27686Orientation.signs 13 0x2130327070a2a0515031a27353717051507370a275a1a471a031)) = box27686_15_gram1332_run0 := by decide +kernel

private theorem box27686_15_gram1332_run : box27686_15_gram1331_left.bind (run row27686Orientation.signs 13 0x2130327070a2a0515031a27353717051507370a275a1a471a031) = box27686_15_gram1332_run0 :=
  box27686_15_gram1332_run0_eq

private def box27686_15_gram1332_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1332_run0 0 0 3 7 (75275052380290) false).map Grid.toRows)
private def box27686_15_gram1332_left : Option (Grid 12) := box27686_15_gram1332_leftRows.map Grid.ofRows
private theorem box27686_15_gram1332_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1332_run0 0 0 3 7 (75275052380290) false = box27686_15_gram1332_left := by decide +kernel

private def box27686_15_gram1332_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1332_run0 0 0 3 7 (75275052380290) true).map Grid.toRows)
private def box27686_15_gram1332_right : Option (Grid 12) := box27686_15_gram1332_rightRows.map Grid.ofRows
private theorem box27686_15_gram1332_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1332_run0 0 0 3 7 (75275052380290) true = box27686_15_gram1332_right := by decide +kernel

private def box27686_15_gram1333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1332_left.bind (run row27686Orientation.signs 18 0x312032a721a7a273a3212130321021a7a27332a02130321032a721a7a273a072a3717031))).map Grid.toRows)
private def box27686_15_gram1333_run0 : Option (Grid 12) := box27686_15_gram1333_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1333_run0_eq : (box27686_15_gram1332_left.bind (run row27686Orientation.signs 18 0x312032a721a7a273a3212130321021a7a27332a02130321032a721a7a273a072a3717031)) = box27686_15_gram1333_run0 := by decide +kernel

private theorem box27686_15_gram1333_run : box27686_15_gram1332_left.bind (run row27686Orientation.signs 18 0x312032a721a7a273a3212130321021a7a27332a02130321032a721a7a273a072a3717031) = box27686_15_gram1333_run0 :=
  box27686_15_gram1333_run0_eq

def box27686_15_gram1333 : Tree 12 := .close 18 0x312032a721a7a273a3212130321021a7a27332a02130321032a721a7a273a072a3717031
private theorem box27686_15_gram1333_checked : box27686_15_gram1333.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1332_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1333_run (by decide +kernel)

private def box27686_15_gram1334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1332_right.bind (run row27686Orientation.signs 24 0xa743a472a37243724231a421a32143212130321042a721a7a2734271327142312130321043a732a721a7a273a3713270))).map Grid.toRows)
private def box27686_15_gram1334_run0 : Option (Grid 12) := box27686_15_gram1334_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1334_run0_eq : (box27686_15_gram1332_right.bind (run row27686Orientation.signs 24 0xa743a472a37243724231a421a32143212130321042a721a7a2734271327142312130321043a732a721a7a273a3713270)) = box27686_15_gram1334_run0 := by decide +kernel

private theorem box27686_15_gram1334_run : box27686_15_gram1332_right.bind (run row27686Orientation.signs 24 0xa743a472a37243724231a421a32143212130321042a721a7a2734271327142312130321043a732a721a7a273a3713270) = box27686_15_gram1334_run0 :=
  box27686_15_gram1334_run0_eq

def box27686_15_gram1334 : Tree 12 := .close 24 0xa743a472a37243724231a421a32143212130321042a721a7a2734271327142312130321043a732a721a7a273a3713270
private theorem box27686_15_gram1334_checked : box27686_15_gram1334.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1332_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1334_run (by decide +kernel)

def box27686_15_gram1332 : Tree 12 := .split 13 0x2130327070a2a0515031a27353717051507370a275a1a471a031 3 7 (75275052380290) box27686_15_gram1333 box27686_15_gram1334
private theorem box27686_15_gram1332_checked : box27686_15_gram1332.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1331_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram1332_run box27686_15_gram1332_left_eq box27686_15_gram1332_right_eq box27686_15_gram1333_checked box27686_15_gram1334_checked

private def box27686_15_gram1335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1331_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_15_gram1335_run0 : Option (Grid 12) := box27686_15_gram1335_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1335_run0_eq : (box27686_15_gram1331_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_15_gram1335_run0 := by decide +kernel

private theorem box27686_15_gram1335_run : box27686_15_gram1331_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_15_gram1335_run0 :=
  box27686_15_gram1335_run0_eq

def box27686_15_gram1335 : Tree 12 := .close 1 0xa031
private theorem box27686_15_gram1335_checked : box27686_15_gram1335.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1331_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1335_run (by decide +kernel)

def box27686_15_gram1331 : Tree 12 := .split 2 0x32a7a371 1 10 (175097592801792) box27686_15_gram1332 box27686_15_gram1335
private theorem box27686_15_gram1331_checked : box27686_15_gram1331.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1330_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram1331_run box27686_15_gram1331_left_eq box27686_15_gram1331_right_eq box27686_15_gram1332_checked box27686_15_gram1335_checked

private def box27686_15_gram1336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1330_right.bind (run row27686Orientation.signs 12 0x321021a7a27332a02130321032a721a7a273a072a3717031))).map Grid.toRows)
private def box27686_15_gram1336_run0 : Option (Grid 12) := box27686_15_gram1336_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1336_run0_eq : (box27686_15_gram1330_right.bind (run row27686Orientation.signs 12 0x321021a7a27332a02130321032a721a7a273a072a3717031)) = box27686_15_gram1336_run0 := by decide +kernel

private theorem box27686_15_gram1336_run : box27686_15_gram1330_right.bind (run row27686Orientation.signs 12 0x321021a7a27332a02130321032a721a7a273a072a3717031) = box27686_15_gram1336_run0 :=
  box27686_15_gram1336_run0_eq

def box27686_15_gram1336 : Tree 12 := .close 12 0x321021a7a27332a02130321032a721a7a273a072a3717031
private theorem box27686_15_gram1336_checked : box27686_15_gram1336.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1330_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1336_run (by decide +kernel)

def box27686_15_gram1330 : Tree 12 := .split 6 0x2130327070a2a273a0317031 1 7 (-46918331195927) box27686_15_gram1331 box27686_15_gram1336
private theorem box27686_15_gram1330_checked : box27686_15_gram1330.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1329_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram1330_run box27686_15_gram1330_left_eq box27686_15_gram1330_right_eq box27686_15_gram1331_checked box27686_15_gram1336_checked

private def box27686_15_gram1337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1329_right.bind (run row27686Orientation.signs 19 0x213032102130321021303210213032a7a17575a3a273a3514351534154a1a47143a7a17575a3))).map Grid.toRows)
private def box27686_15_gram1337_run0 : Option (Grid 12) := box27686_15_gram1337_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1337_run0_eq : (box27686_15_gram1329_right.bind (run row27686Orientation.signs 19 0x213032102130321021303210213032a7a17575a3a273a3514351534154a1a47143a7a17575a3)) = box27686_15_gram1337_run0 := by decide +kernel

private theorem box27686_15_gram1337_run : box27686_15_gram1329_right.bind (run row27686Orientation.signs 19 0x213032102130321021303210213032a7a17575a3a273a3514351534154a1a47143a7a17575a3) = box27686_15_gram1337_run0 :=
  box27686_15_gram1337_run0_eq

private def box27686_15_gram1337_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1337_run0 0 0 1 7 (-46915642648664) false).map Grid.toRows)
private def box27686_15_gram1337_left : Option (Grid 12) := box27686_15_gram1337_leftRows.map Grid.ofRows
private theorem box27686_15_gram1337_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1337_run0 0 0 1 7 (-46915642648664) false = box27686_15_gram1337_left := by decide +kernel

private def box27686_15_gram1337_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1337_run0 0 0 1 7 (-46915642648664) true).map Grid.toRows)
private def box27686_15_gram1337_right : Option (Grid 12) := box27686_15_gram1337_rightRows.map Grid.ofRows
private theorem box27686_15_gram1337_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1337_run0 0 0 1 7 (-46915642648664) true = box27686_15_gram1337_right := by decide +kernel

private def box27686_15_gram1338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1337_left.bind (run row27686Orientation.signs 24 0x312032a721a7a273a372a3212130321021a7a273a35153212130321032a721744271a3515341423142a7a47143715271))).map Grid.toRows)
private def box27686_15_gram1338_run0 : Option (Grid 12) := box27686_15_gram1338_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1338_run0_eq : (box27686_15_gram1337_left.bind (run row27686Orientation.signs 24 0x312032a721a7a273a372a3212130321021a7a273a35153212130321032a721744271a3515341423142a7a47143715271)) = box27686_15_gram1338_run0 := by decide +kernel

private theorem box27686_15_gram1338_run : box27686_15_gram1337_left.bind (run row27686Orientation.signs 24 0x312032a721a7a273a372a3212130321021a7a273a35153212130321032a721744271a3515341423142a7a47143715271) = box27686_15_gram1338_run0 :=
  box27686_15_gram1338_run0_eq

def box27686_15_gram1338 : Tree 12 := .close 24 0x312032a721a7a273a372a3212130321021a7a273a35153212130321032a721744271a3515341423142a7a47143715271
private theorem box27686_15_gram1338_checked : box27686_15_gram1338.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1337_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1338_run (by decide +kernel)

private def box27686_15_gram1339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1337_right.bind (run row27686Orientation.signs 3 0x21a7a2733271))).map Grid.toRows)
private def box27686_15_gram1339_run0 : Option (Grid 12) := box27686_15_gram1339_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1339_run0_eq : (box27686_15_gram1337_right.bind (run row27686Orientation.signs 3 0x21a7a2733271)) = box27686_15_gram1339_run0 := by decide +kernel

private theorem box27686_15_gram1339_run : box27686_15_gram1337_right.bind (run row27686Orientation.signs 3 0x21a7a2733271) = box27686_15_gram1339_run0 :=
  box27686_15_gram1339_run0_eq

def box27686_15_gram1339 : Tree 12 := .close 3 0x21a7a2733271
private theorem box27686_15_gram1339_checked : box27686_15_gram1339.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1337_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1339_run (by decide +kernel)

def box27686_15_gram1337 : Tree 12 := .split 19 0x213032102130321021303210213032a7a17575a3a273a3514351534154a1a47143a7a17575a3 1 7 (-46915642648664) box27686_15_gram1338 box27686_15_gram1339
private theorem box27686_15_gram1337_checked : box27686_15_gram1337.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1329_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram1337_run box27686_15_gram1337_left_eq box27686_15_gram1337_right_eq box27686_15_gram1338_checked box27686_15_gram1339_checked

def box27686_15_gram1329 : Tree 12 := .split 2 0x75a1a351 3 7 (87226717654262) box27686_15_gram1330 box27686_15_gram1337
theorem box27686_15_gram1329_checked : box27686_15_gram1329.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1213_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram1329_run box27686_15_gram1329_left_eq box27686_15_gram1329_right_eq box27686_15_gram1330_checked box27686_15_gram1337_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
