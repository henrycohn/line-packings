module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box15.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box15.Bounds

/-! # Gram checks for row 36647 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36647_15_gram1326_run : box36647_15_gram1294_right.bind (run row36647Orientation.signs 0 0x0) = box36647_15_gram1294_right :=
  run_from_zero row36647Orientation.signs 0 box36647_15_gram1294_right

private def box36647_15_gram1326_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1294_right 0 0 5 6 (151981013213558) false).map Grid.toRows)
private def box36647_15_gram1326_left : Option (Grid 11) := box36647_15_gram1326_leftRows.map Grid.ofRows
private theorem box36647_15_gram1326_left_eq : splitChild? row36647Orientation.signs box36647_15_gram1294_right 0 0 5 6 (151981013213558) false = box36647_15_gram1326_left := by decide +kernel

private def box36647_15_gram1326_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1294_right 0 0 5 6 (151981013213558) true).map Grid.toRows)
private def box36647_15_gram1326_right : Option (Grid 11) := box36647_15_gram1326_rightRows.map Grid.ofRows
private theorem box36647_15_gram1326_right_eq : splitChild? row36647Orientation.signs box36647_15_gram1294_right 0 0 5 6 (151981013213558) true = box36647_15_gram1326_right := by decide +kernel

private def box36647_15_gram1327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1326_left.bind (run row36647Orientation.signs 1 0xa265))).map Grid.toRows)
private def box36647_15_gram1327_run0 : Option (Grid 11) := box36647_15_gram1327_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1327_run0_eq : (box36647_15_gram1326_left.bind (run row36647Orientation.signs 1 0xa265)) = box36647_15_gram1327_run0 := by decide +kernel

private theorem box36647_15_gram1327_run : box36647_15_gram1326_left.bind (run row36647Orientation.signs 1 0xa265) = box36647_15_gram1327_run0 :=
  box36647_15_gram1327_run0_eq

private def box36647_15_gram1327_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1327_run0 0 0 4 5 (127423732327198) false).map Grid.toRows)
private def box36647_15_gram1327_left : Option (Grid 11) := box36647_15_gram1327_leftRows.map Grid.ofRows
private theorem box36647_15_gram1327_left_eq : splitChild? row36647Orientation.signs box36647_15_gram1327_run0 0 0 4 5 (127423732327198) false = box36647_15_gram1327_left := by decide +kernel

private def box36647_15_gram1327_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1327_run0 0 0 4 5 (127423732327198) true).map Grid.toRows)
private def box36647_15_gram1327_right : Option (Grid 11) := box36647_15_gram1327_rightRows.map Grid.ofRows
private theorem box36647_15_gram1327_right_eq : splitChild? row36647Orientation.signs box36647_15_gram1327_run0 0 0 4 5 (127423732327198) true = box36647_15_gram1327_right := by decide +kernel

private theorem box36647_15_gram1328_run : box36647_15_gram1327_left.bind (run row36647Orientation.signs 0 0x0) = box36647_15_gram1327_left :=
  run_from_zero row36647Orientation.signs 0 box36647_15_gram1327_left

private def box36647_15_gram1328_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1327_left 0 0 4 6 (-127423732327198) false).map Grid.toRows)
private def box36647_15_gram1328_left : Option (Grid 11) := box36647_15_gram1328_leftRows.map Grid.ofRows
private theorem box36647_15_gram1328_left_eq : splitChild? row36647Orientation.signs box36647_15_gram1327_left 0 0 4 6 (-127423732327198) false = box36647_15_gram1328_left := by decide +kernel

private def box36647_15_gram1328_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1327_left 0 0 4 6 (-127423732327198) true).map Grid.toRows)
private def box36647_15_gram1328_right : Option (Grid 11) := box36647_15_gram1328_rightRows.map Grid.ofRows
private theorem box36647_15_gram1328_right_eq : splitChild? row36647Orientation.signs box36647_15_gram1327_left 0 0 4 6 (-127423732327198) true = box36647_15_gram1328_right := by decide +kernel

private def box36647_15_gram1329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1328_left.bind (run row36647Orientation.signs 3 0x9154a9649564))).map Grid.toRows)
private def box36647_15_gram1329_run0 : Option (Grid 11) := box36647_15_gram1329_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1329_run0_eq : (box36647_15_gram1328_left.bind (run row36647Orientation.signs 3 0x9154a9649564)) = box36647_15_gram1329_run0 := by decide +kernel

private theorem box36647_15_gram1329_run : box36647_15_gram1328_left.bind (run row36647Orientation.signs 3 0x9154a9649564) = box36647_15_gram1329_run0 :=
  box36647_15_gram1329_run0_eq

private def box36647_15_gram1329_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1329_run0 0 0 5 6 (127423732327198) false).map Grid.toRows)
private def box36647_15_gram1329_left : Option (Grid 11) := box36647_15_gram1329_leftRows.map Grid.ofRows
private theorem box36647_15_gram1329_left_eq : splitChild? row36647Orientation.signs box36647_15_gram1329_run0 0 0 5 6 (127423732327198) false = box36647_15_gram1329_left := by decide +kernel

private def box36647_15_gram1329_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1329_run0 0 0 5 6 (127423732327198) true).map Grid.toRows)
private def box36647_15_gram1329_right : Option (Grid 11) := box36647_15_gram1329_rightRows.map Grid.ofRows
private theorem box36647_15_gram1329_right_eq : splitChild? row36647Orientation.signs box36647_15_gram1329_run0 0 0 5 6 (127423732327198) true = box36647_15_gram1329_right := by decide +kernel

private def box36647_15_gram1330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1329_left.bind (run row36647Orientation.signs 8 0x42514296216592a461a46194a964a462425121a9a964a4526152425121a942a6a465a265))).map Grid.toRows)
private def box36647_15_gram1330_run0 : Option (Grid 11) := box36647_15_gram1330_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1330_run0_eq : (box36647_15_gram1329_left.bind (run row36647Orientation.signs 8 0x42514296216592a461a46194a964a462425121a9a964a4526152425121a942a6a465a265)) = box36647_15_gram1330_run0 := by decide +kernel

private def box36647_15_gram1330_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1330_run0.bind (run row36647Orientation.signs 8 0x42514296216592a461a46194a964a462425121a9))).map Grid.toRows)
private def box36647_15_gram1330_run8 : Option (Grid 11) := box36647_15_gram1330_run8Rows.map Grid.ofRows
private theorem box36647_15_gram1330_run8_eq : (box36647_15_gram1330_run0.bind (run row36647Orientation.signs 8 0x42514296216592a461a46194a964a462425121a9)) = box36647_15_gram1330_run8 := by decide +kernel

private def box36647_15_gram1330_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1330_run8.bind (run row36647Orientation.signs 2 0x42514296))).map Grid.toRows)
private def box36647_15_gram1330_run16 : Option (Grid 11) := box36647_15_gram1330_run16Rows.map Grid.ofRows
private theorem box36647_15_gram1330_run16_eq : (box36647_15_gram1330_run8.bind (run row36647Orientation.signs 2 0x42514296)) = box36647_15_gram1330_run16 := by decide +kernel

private theorem box36647_15_gram1330_run : box36647_15_gram1329_left.bind (run row36647Orientation.signs 18 0x42514296216592a461a46194a964a462425121a9a964a4526152425121a942a6a465a265) = box36647_15_gram1330_run16 :=
  run_from_eq row36647Orientation.signs 8 10 0x42514296216592a461a46194a964a462425121a9a964a4526152425121a942a6a465a265 box36647_15_gram1330_run0_eq (run_from_eq row36647Orientation.signs 8 2 0x42514296216592a461a46194a964a462425121a9 box36647_15_gram1330_run8_eq (box36647_15_gram1330_run16_eq))

def box36647_15_gram1330 : Tree 11 := .close 18 0x42514296216592a461a46194a964a462425121a9a964a4526152425121a942a6a465a265
private theorem box36647_15_gram1330_checked : box36647_15_gram1330.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1329_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram1330_run (by decide +kernel)

private def box36647_15_gram1331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1329_right.bind (run row36647Orientation.signs 8 0x62949264425121a9429692a4a492a46292a1a961425121a96194a9649154a4526152425121a942a69276a26595647652))).map Grid.toRows)
private def box36647_15_gram1331_run0 : Option (Grid 11) := box36647_15_gram1331_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1331_run0_eq : (box36647_15_gram1329_right.bind (run row36647Orientation.signs 8 0x62949264425121a9429692a4a492a46292a1a961425121a96194a9649154a4526152425121a942a69276a26595647652)) = box36647_15_gram1331_run0 := by decide +kernel

private def box36647_15_gram1331_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1331_run0.bind (run row36647Orientation.signs 8 0x62949264425121a9429692a4a492a46292a1a961425121a96194a9649154a452))).map Grid.toRows)
private def box36647_15_gram1331_run8 : Option (Grid 11) := box36647_15_gram1331_run8Rows.map Grid.ofRows
private theorem box36647_15_gram1331_run8_eq : (box36647_15_gram1331_run0.bind (run row36647Orientation.signs 8 0x62949264425121a9429692a4a492a46292a1a961425121a96194a9649154a452)) = box36647_15_gram1331_run8 := by decide +kernel

private def box36647_15_gram1331_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1331_run8.bind (run row36647Orientation.signs 8 0x62949264425121a9429692a4a492a462))).map Grid.toRows)
private def box36647_15_gram1331_run16 : Option (Grid 11) := box36647_15_gram1331_run16Rows.map Grid.ofRows
private theorem box36647_15_gram1331_run16_eq : (box36647_15_gram1331_run8.bind (run row36647Orientation.signs 8 0x62949264425121a9429692a4a492a462)) = box36647_15_gram1331_run16 := by decide +kernel

private theorem box36647_15_gram1331_run : box36647_15_gram1329_right.bind (run row36647Orientation.signs 24 0x62949264425121a9429692a4a492a46292a1a961425121a96194a9649154a4526152425121a942a69276a26595647652) = box36647_15_gram1331_run16 :=
  run_from_eq row36647Orientation.signs 8 16 0x62949264425121a9429692a4a492a46292a1a961425121a96194a9649154a4526152425121a942a69276a26595647652 box36647_15_gram1331_run0_eq (run_from_eq row36647Orientation.signs 8 8 0x62949264425121a9429692a4a492a46292a1a961425121a96194a9649154a452 box36647_15_gram1331_run8_eq (box36647_15_gram1331_run16_eq))

def box36647_15_gram1331 : Tree 11 := .close 24 0x62949264425121a9429692a4a492a46292a1a961425121a96194a9649154a4526152425121a942a69276a26595647652
private theorem box36647_15_gram1331_checked : box36647_15_gram1331.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1329_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram1331_run (by decide +kernel)

def box36647_15_gram1329 : Tree 11 := .split 3 0x9154a9649564 5 6 (127423732327198) box36647_15_gram1330 box36647_15_gram1331
private theorem box36647_15_gram1329_checked : box36647_15_gram1329.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1328_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram1329_run box36647_15_gram1329_left_eq box36647_15_gram1329_right_eq box36647_15_gram1330_checked box36647_15_gram1331_checked

private def box36647_15_gram1332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1328_right.bind (run row36647Orientation.signs 5 0x6194915442a6a9649564))).map Grid.toRows)
private def box36647_15_gram1332_run0 : Option (Grid 11) := box36647_15_gram1332_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1332_run0_eq : (box36647_15_gram1328_right.bind (run row36647Orientation.signs 5 0x6194915442a6a9649564)) = box36647_15_gram1332_run0 := by decide +kernel

private theorem box36647_15_gram1332_run : box36647_15_gram1328_right.bind (run row36647Orientation.signs 5 0x6194915442a6a9649564) = box36647_15_gram1332_run0 :=
  box36647_15_gram1332_run0_eq

private def box36647_15_gram1332_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1332_run0 0 0 5 6 (127423732327198) false).map Grid.toRows)
private def box36647_15_gram1332_left : Option (Grid 11) := box36647_15_gram1332_leftRows.map Grid.ofRows
private theorem box36647_15_gram1332_left_eq : splitChild? row36647Orientation.signs box36647_15_gram1332_run0 0 0 5 6 (127423732327198) false = box36647_15_gram1332_left := by decide +kernel

private def box36647_15_gram1332_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1332_run0 0 0 5 6 (127423732327198) true).map Grid.toRows)
private def box36647_15_gram1332_right : Option (Grid 11) := box36647_15_gram1332_rightRows.map Grid.ofRows
private theorem box36647_15_gram1332_right_eq : splitChild? row36647Orientation.signs box36647_15_gram1332_run0 0 0 5 6 (127423732327198) true = box36647_15_gram1332_right := by decide +kernel

private def box36647_15_gram1333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1332_left.bind (run row36647Orientation.signs 5 0x425121a6a26542656152))).map Grid.toRows)
private def box36647_15_gram1333_run0 : Option (Grid 11) := box36647_15_gram1333_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1333_run0_eq : (box36647_15_gram1332_left.bind (run row36647Orientation.signs 5 0x425121a6a26542656152)) = box36647_15_gram1333_run0 := by decide +kernel

private theorem box36647_15_gram1333_run : box36647_15_gram1332_left.bind (run row36647Orientation.signs 5 0x425121a6a26542656152) = box36647_15_gram1333_run0 :=
  box36647_15_gram1333_run0_eq

def box36647_15_gram1333 : Tree 11 := .close 5 0x425121a6a26542656152
private theorem box36647_15_gram1333_checked : box36647_15_gram1333.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1332_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram1333_run (by decide +kernel)

private def box36647_15_gram1334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1332_right.bind (run row36647Orientation.signs 8 0x429692a4a964a4626452425121a942a69276a2657652))).map Grid.toRows)
private def box36647_15_gram1334_run0 : Option (Grid 11) := box36647_15_gram1334_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1334_run0_eq : (box36647_15_gram1332_right.bind (run row36647Orientation.signs 8 0x429692a4a964a4626452425121a942a69276a2657652)) = box36647_15_gram1334_run0 := by decide +kernel

private def box36647_15_gram1334_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1334_run0.bind (run row36647Orientation.signs 3 0x429692a4a964))).map Grid.toRows)
private def box36647_15_gram1334_run8 : Option (Grid 11) := box36647_15_gram1334_run8Rows.map Grid.ofRows
private theorem box36647_15_gram1334_run8_eq : (box36647_15_gram1334_run0.bind (run row36647Orientation.signs 3 0x429692a4a964)) = box36647_15_gram1334_run8 := by decide +kernel

private theorem box36647_15_gram1334_run : box36647_15_gram1332_right.bind (run row36647Orientation.signs 11 0x429692a4a964a4626452425121a942a69276a2657652) = box36647_15_gram1334_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x429692a4a964a4626452425121a942a69276a2657652 box36647_15_gram1334_run0_eq (box36647_15_gram1334_run8_eq)

def box36647_15_gram1334 : Tree 11 := .close 11 0x429692a4a964a4626452425121a942a69276a2657652
private theorem box36647_15_gram1334_checked : box36647_15_gram1334.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1332_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram1334_run (by decide +kernel)

def box36647_15_gram1332 : Tree 11 := .split 5 0x6194915442a6a9649564 5 6 (127423732327198) box36647_15_gram1333 box36647_15_gram1334
private theorem box36647_15_gram1332_checked : box36647_15_gram1332.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1328_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram1332_run box36647_15_gram1332_left_eq box36647_15_gram1332_right_eq box36647_15_gram1333_checked box36647_15_gram1334_checked

def box36647_15_gram1328 : Tree 11 := .split 0 0x0 4 6 (-127423732327198) box36647_15_gram1329 box36647_15_gram1332
private theorem box36647_15_gram1328_checked : box36647_15_gram1328.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1327_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram1328_run box36647_15_gram1328_left_eq box36647_15_gram1328_right_eq box36647_15_gram1329_checked box36647_15_gram1332_checked

private def box36647_15_gram1335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1327_right.bind (run row36647Orientation.signs 3 0x91549564a451))).map Grid.toRows)
private def box36647_15_gram1335_run0 : Option (Grid 11) := box36647_15_gram1335_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1335_run0_eq : (box36647_15_gram1327_right.bind (run row36647Orientation.signs 3 0x91549564a451)) = box36647_15_gram1335_run0 := by decide +kernel

private theorem box36647_15_gram1335_run : box36647_15_gram1327_right.bind (run row36647Orientation.signs 3 0x91549564a451) = box36647_15_gram1335_run0 :=
  box36647_15_gram1335_run0_eq

private def box36647_15_gram1335_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1335_run0 0 0 4 6 (-127423732327198) false).map Grid.toRows)
private def box36647_15_gram1335_left : Option (Grid 11) := box36647_15_gram1335_leftRows.map Grid.ofRows
private theorem box36647_15_gram1335_left_eq : splitChild? row36647Orientation.signs box36647_15_gram1335_run0 0 0 4 6 (-127423732327198) false = box36647_15_gram1335_left := by decide +kernel

private def box36647_15_gram1335_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1335_run0 0 0 4 6 (-127423732327198) true).map Grid.toRows)
private def box36647_15_gram1335_right : Option (Grid 11) := box36647_15_gram1335_rightRows.map Grid.ofRows
private theorem box36647_15_gram1335_right_eq : splitChild? row36647Orientation.signs box36647_15_gram1335_run0 0 0 4 6 (-127423732327198) true = box36647_15_gram1335_right := by decide +kernel

private def box36647_15_gram1336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1335_left.bind (run row36647Orientation.signs 8 0x21a9618491646152a96181a921a961849164a96181a961849164a96181a9618491646152a96181a921a9618491646152a96181a921a961849164615281a921a9618491646152a96181a921a961846152a96181a921a96152a96121a96152a96121a961949154615221a9a964986495648654))).map Grid.toRows)
private def box36647_15_gram1336_run0 : Option (Grid 11) := box36647_15_gram1336_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1336_run0_eq : (box36647_15_gram1335_left.bind (run row36647Orientation.signs 8 0x21a9618491646152a96181a921a961849164a96181a961849164a96181a9618491646152a96181a921a9618491646152a96181a921a961849164615281a921a9618491646152a96181a921a961846152a96181a921a96152a96121a96152a96121a961949154615221a9a964986495648654)) = box36647_15_gram1336_run0 := by decide +kernel

private def box36647_15_gram1336_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1336_run0.bind (run row36647Orientation.signs 8 0x21a9618491646152a96181a921a961849164a96181a961849164a96181a9618491646152a96181a921a9618491646152a96181a921a961849164615281a921a9618491646152a96181a921a961846152a96181a921a96152a96121a96152a96121a9))).map Grid.toRows)
private def box36647_15_gram1336_run8 : Option (Grid 11) := box36647_15_gram1336_run8Rows.map Grid.ofRows
private theorem box36647_15_gram1336_run8_eq : (box36647_15_gram1336_run0.bind (run row36647Orientation.signs 8 0x21a9618491646152a96181a921a961849164a96181a961849164a96181a9618491646152a96181a921a9618491646152a96181a921a961849164615281a921a9618491646152a96181a921a961846152a96181a921a96152a96121a96152a96121a9)) = box36647_15_gram1336_run8 := by decide +kernel

private def box36647_15_gram1336_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1336_run8.bind (run row36647Orientation.signs 8 0x21a9618491646152a96181a921a961849164a96181a961849164a96181a9618491646152a96181a921a9618491646152a96181a921a961849164615281a921a9618491646152a96181a921a961846152a961))).map Grid.toRows)
private def box36647_15_gram1336_run16 : Option (Grid 11) := box36647_15_gram1336_run16Rows.map Grid.ofRows
private theorem box36647_15_gram1336_run16_eq : (box36647_15_gram1336_run8.bind (run row36647Orientation.signs 8 0x21a9618491646152a96181a921a961849164a96181a961849164a96181a9618491646152a96181a921a9618491646152a96181a921a961849164615281a921a9618491646152a96181a921a961846152a961)) = box36647_15_gram1336_run16 := by decide +kernel

private def box36647_15_gram1336_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1336_run16.bind (run row36647Orientation.signs 8 0x21a9618491646152a96181a921a961849164a96181a961849164a96181a9618491646152a96181a921a9618491646152a96181a921a961849164615281a921a96184))).map Grid.toRows)
private def box36647_15_gram1336_run24 : Option (Grid 11) := box36647_15_gram1336_run24Rows.map Grid.ofRows
private theorem box36647_15_gram1336_run24_eq : (box36647_15_gram1336_run16.bind (run row36647Orientation.signs 8 0x21a9618491646152a96181a921a961849164a96181a961849164a96181a9618491646152a96181a921a9618491646152a96181a921a961849164615281a921a96184)) = box36647_15_gram1336_run24 := by decide +kernel

private def box36647_15_gram1336_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1336_run24.bind (run row36647Orientation.signs 8 0x21a9618491646152a96181a921a961849164a96181a961849164a96181a9618491646152a96181a921a9618491646152a961))).map Grid.toRows)
private def box36647_15_gram1336_run32 : Option (Grid 11) := box36647_15_gram1336_run32Rows.map Grid.ofRows
private theorem box36647_15_gram1336_run32_eq : (box36647_15_gram1336_run24.bind (run row36647Orientation.signs 8 0x21a9618491646152a96181a921a961849164a96181a961849164a96181a9618491646152a96181a921a9618491646152a961)) = box36647_15_gram1336_run32 := by decide +kernel

private def box36647_15_gram1336_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1336_run32.bind (run row36647Orientation.signs 8 0x21a9618491646152a96181a921a961849164a96181a961849164a96181a961849164))).map Grid.toRows)
private def box36647_15_gram1336_run40 : Option (Grid 11) := box36647_15_gram1336_run40Rows.map Grid.ofRows
private theorem box36647_15_gram1336_run40_eq : (box36647_15_gram1336_run32.bind (run row36647Orientation.signs 8 0x21a9618491646152a96181a921a961849164a96181a961849164a96181a961849164)) = box36647_15_gram1336_run40 := by decide +kernel

private def box36647_15_gram1336_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1336_run40.bind (run row36647Orientation.signs 8 0x21a9618491646152a96181a921a961849164))).map Grid.toRows)
private def box36647_15_gram1336_run48 : Option (Grid 11) := box36647_15_gram1336_run48Rows.map Grid.ofRows
private theorem box36647_15_gram1336_run48_eq : (box36647_15_gram1336_run40.bind (run row36647Orientation.signs 8 0x21a9618491646152a96181a921a961849164)) = box36647_15_gram1336_run48 := by decide +kernel

private def box36647_15_gram1336_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1336_run48.bind (run row36647Orientation.signs 1 0x21a9))).map Grid.toRows)
private def box36647_15_gram1336_run56 : Option (Grid 11) := box36647_15_gram1336_run56Rows.map Grid.ofRows
private theorem box36647_15_gram1336_run56_eq : (box36647_15_gram1336_run48.bind (run row36647Orientation.signs 1 0x21a9)) = box36647_15_gram1336_run56 := by decide +kernel

private theorem box36647_15_gram1336_run : box36647_15_gram1335_left.bind (run row36647Orientation.signs 57 0x21a9618491646152a96181a921a961849164a96181a961849164a96181a9618491646152a96181a921a9618491646152a96181a921a961849164615281a921a9618491646152a96181a921a961846152a96181a921a96152a96121a96152a96121a961949154615221a9a964986495648654) = box36647_15_gram1336_run56 :=
  run_from_eq row36647Orientation.signs 8 49 0x21a9618491646152a96181a921a961849164a96181a961849164a96181a9618491646152a96181a921a9618491646152a96181a921a961849164615281a921a9618491646152a96181a921a961846152a96181a921a96152a96121a96152a96121a961949154615221a9a964986495648654 box36647_15_gram1336_run0_eq (run_from_eq row36647Orientation.signs 8 41 0x21a9618491646152a96181a921a961849164a96181a961849164a96181a9618491646152a96181a921a9618491646152a96181a921a961849164615281a921a9618491646152a96181a921a961846152a96181a921a96152a96121a96152a96121a9 box36647_15_gram1336_run8_eq (run_from_eq row36647Orientation.signs 8 33 0x21a9618491646152a96181a921a961849164a96181a961849164a96181a9618491646152a96181a921a9618491646152a96181a921a961849164615281a921a9618491646152a96181a921a961846152a961 box36647_15_gram1336_run16_eq (run_from_eq row36647Orientation.signs 8 25 0x21a9618491646152a96181a921a961849164a96181a961849164a96181a9618491646152a96181a921a9618491646152a96181a921a961849164615281a921a96184 box36647_15_gram1336_run24_eq (run_from_eq row36647Orientation.signs 8 17 0x21a9618491646152a96181a921a961849164a96181a961849164a96181a9618491646152a96181a921a9618491646152a961 box36647_15_gram1336_run32_eq (run_from_eq row36647Orientation.signs 8 9 0x21a9618491646152a96181a921a961849164a96181a961849164a96181a961849164 box36647_15_gram1336_run40_eq (run_from_eq row36647Orientation.signs 8 1 0x21a9618491646152a96181a921a961849164 box36647_15_gram1336_run48_eq (box36647_15_gram1336_run56_eq)))))))

private def box36647_15_gram1336_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1336_run56 0 0 5 6 (127423732327198) false).map Grid.toRows)
private def box36647_15_gram1336_left : Option (Grid 11) := box36647_15_gram1336_leftRows.map Grid.ofRows
private theorem box36647_15_gram1336_left_eq : splitChild? row36647Orientation.signs box36647_15_gram1336_run56 0 0 5 6 (127423732327198) false = box36647_15_gram1336_left := by decide +kernel

private def box36647_15_gram1336_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1336_run56 0 0 5 6 (127423732327198) true).map Grid.toRows)
private def box36647_15_gram1336_right : Option (Grid 11) := box36647_15_gram1336_rightRows.map Grid.ofRows
private theorem box36647_15_gram1336_right_eq : splitChild? row36647Orientation.signs box36647_15_gram1336_run56 0 0 5 6 (127423732327198) true = box36647_15_gram1336_right := by decide +kernel

private def box36647_15_gram1337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1336_left.bind (run row36647Orientation.signs 8 0x9642429692a4a462425121a942a6a265))).map Grid.toRows)
private def box36647_15_gram1337_run0 : Option (Grid 11) := box36647_15_gram1337_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1337_run0_eq : (box36647_15_gram1336_left.bind (run row36647Orientation.signs 8 0x9642429692a4a462425121a942a6a265)) = box36647_15_gram1337_run0 := by decide +kernel

private theorem box36647_15_gram1337_run : box36647_15_gram1336_left.bind (run row36647Orientation.signs 8 0x9642429692a4a462425121a942a6a265) = box36647_15_gram1337_run0 :=
  box36647_15_gram1337_run0_eq

def box36647_15_gram1337 : Tree 11 := .close 8 0x9642429692a4a462425121a942a6a265
private theorem box36647_15_gram1337_checked : box36647_15_gram1337.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1336_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram1337_run (by decide +kernel)

private def box36647_15_gram1338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1336_right.bind (run row36647Orientation.signs 8 0x429692767694926492a17451425121a942969276a265716591647652615292a1a961))).map Grid.toRows)
private def box36647_15_gram1338_run0 : Option (Grid 11) := box36647_15_gram1338_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1338_run0_eq : (box36647_15_gram1336_right.bind (run row36647Orientation.signs 8 0x429692767694926492a17451425121a942969276a265716591647652615292a1a961)) = box36647_15_gram1338_run0 := by decide +kernel

private def box36647_15_gram1338_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1338_run0.bind (run row36647Orientation.signs 8 0x429692767694926492a17451425121a94296))).map Grid.toRows)
private def box36647_15_gram1338_run8 : Option (Grid 11) := box36647_15_gram1338_run8Rows.map Grid.ofRows
private theorem box36647_15_gram1338_run8_eq : (box36647_15_gram1338_run0.bind (run row36647Orientation.signs 8 0x429692767694926492a17451425121a94296)) = box36647_15_gram1338_run8 := by decide +kernel

private def box36647_15_gram1338_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1338_run8.bind (run row36647Orientation.signs 1 0x4296))).map Grid.toRows)
private def box36647_15_gram1338_run16 : Option (Grid 11) := box36647_15_gram1338_run16Rows.map Grid.ofRows
private theorem box36647_15_gram1338_run16_eq : (box36647_15_gram1338_run8.bind (run row36647Orientation.signs 1 0x4296)) = box36647_15_gram1338_run16 := by decide +kernel

private theorem box36647_15_gram1338_run : box36647_15_gram1336_right.bind (run row36647Orientation.signs 17 0x429692767694926492a17451425121a942969276a265716591647652615292a1a961) = box36647_15_gram1338_run16 :=
  run_from_eq row36647Orientation.signs 8 9 0x429692767694926492a17451425121a942969276a265716591647652615292a1a961 box36647_15_gram1338_run0_eq (run_from_eq row36647Orientation.signs 8 1 0x429692767694926492a17451425121a94296 box36647_15_gram1338_run8_eq (box36647_15_gram1338_run16_eq))

def box36647_15_gram1338 : Tree 11 := .close 17 0x429692767694926492a17451425121a942969276a265716591647652615292a1a961
private theorem box36647_15_gram1338_checked : box36647_15_gram1338.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1336_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram1338_run (by decide +kernel)

def box36647_15_gram1336 : Tree 11 := .split 57 0x21a9618491646152a96181a921a961849164a96181a961849164a96181a9618491646152a96181a921a9618491646152a96181a921a961849164615281a921a9618491646152a96181a921a961846152a96181a921a96152a96121a96152a96121a961949154615221a9a964986495648654 5 6 (127423732327198) box36647_15_gram1337 box36647_15_gram1338
private theorem box36647_15_gram1336_checked : box36647_15_gram1336.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1335_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram1336_run box36647_15_gram1336_left_eq box36647_15_gram1336_right_eq box36647_15_gram1337_checked box36647_15_gram1338_checked

private def box36647_15_gram1339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1335_right.bind (run row36647Orientation.signs 8 0x429692a4a264a462a961425121a99164a96161949154615221a942a6a9649564))).map Grid.toRows)
private def box36647_15_gram1339_run0 : Option (Grid 11) := box36647_15_gram1339_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1339_run0_eq : (box36647_15_gram1335_right.bind (run row36647Orientation.signs 8 0x429692a4a264a462a961425121a99164a96161949154615221a942a6a9649564)) = box36647_15_gram1339_run0 := by decide +kernel

private def box36647_15_gram1339_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1339_run0.bind (run row36647Orientation.signs 8 0x429692a4a264a462a961425121a99164))).map Grid.toRows)
private def box36647_15_gram1339_run8 : Option (Grid 11) := box36647_15_gram1339_run8Rows.map Grid.ofRows
private theorem box36647_15_gram1339_run8_eq : (box36647_15_gram1339_run0.bind (run row36647Orientation.signs 8 0x429692a4a264a462a961425121a99164)) = box36647_15_gram1339_run8 := by decide +kernel

private theorem box36647_15_gram1339_run : box36647_15_gram1335_right.bind (run row36647Orientation.signs 16 0x429692a4a264a462a961425121a99164a96161949154615221a942a6a9649564) = box36647_15_gram1339_run8 :=
  run_from_eq row36647Orientation.signs 8 8 0x429692a4a264a462a961425121a99164a96161949154615221a942a6a9649564 box36647_15_gram1339_run0_eq (box36647_15_gram1339_run8_eq)

def box36647_15_gram1339 : Tree 11 := .close 16 0x429692a4a264a462a961425121a99164a96161949154615221a942a6a9649564
private theorem box36647_15_gram1339_checked : box36647_15_gram1339.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1335_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram1339_run (by decide +kernel)

def box36647_15_gram1335 : Tree 11 := .split 3 0x91549564a451 4 6 (-127423732327198) box36647_15_gram1336 box36647_15_gram1339
private theorem box36647_15_gram1335_checked : box36647_15_gram1335.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1327_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram1335_run box36647_15_gram1335_left_eq box36647_15_gram1335_right_eq box36647_15_gram1336_checked box36647_15_gram1339_checked

def box36647_15_gram1327 : Tree 11 := .split 1 0xa265 4 5 (127423732327198) box36647_15_gram1328 box36647_15_gram1335
private theorem box36647_15_gram1327_checked : box36647_15_gram1327.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1326_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram1327_run box36647_15_gram1327_left_eq box36647_15_gram1327_right_eq box36647_15_gram1328_checked box36647_15_gram1335_checked

private def box36647_15_gram1340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1326_right.bind (run row36647Orientation.signs 8 0x2150506260525062605295a692767465a265506276526052))).map Grid.toRows)
private def box36647_15_gram1340_run0 : Option (Grid 11) := box36647_15_gram1340_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1340_run0_eq : (box36647_15_gram1326_right.bind (run row36647Orientation.signs 8 0x2150506260525062605295a692767465a265506276526052)) = box36647_15_gram1340_run0 := by decide +kernel

private def box36647_15_gram1340_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1340_run0.bind (run row36647Orientation.signs 4 0x2150506260525062))).map Grid.toRows)
private def box36647_15_gram1340_run8 : Option (Grid 11) := box36647_15_gram1340_run8Rows.map Grid.ofRows
private theorem box36647_15_gram1340_run8_eq : (box36647_15_gram1340_run0.bind (run row36647Orientation.signs 4 0x2150506260525062)) = box36647_15_gram1340_run8 := by decide +kernel

private theorem box36647_15_gram1340_run : box36647_15_gram1326_right.bind (run row36647Orientation.signs 12 0x2150506260525062605295a692767465a265506276526052) = box36647_15_gram1340_run8 :=
  run_from_eq row36647Orientation.signs 8 4 0x2150506260525062605295a692767465a265506276526052 box36647_15_gram1340_run0_eq (box36647_15_gram1340_run8_eq)

private def box36647_15_gram1340_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1340_run8 0 0 4 5 (127423732327198) false).map Grid.toRows)
private def box36647_15_gram1340_left : Option (Grid 11) := box36647_15_gram1340_leftRows.map Grid.ofRows
private theorem box36647_15_gram1340_left_eq : splitChild? row36647Orientation.signs box36647_15_gram1340_run8 0 0 4 5 (127423732327198) false = box36647_15_gram1340_left := by decide +kernel

private def box36647_15_gram1340_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1340_run8 0 0 4 5 (127423732327198) true).map Grid.toRows)
private def box36647_15_gram1340_right : Option (Grid 11) := box36647_15_gram1340_rightRows.map Grid.ofRows
private theorem box36647_15_gram1340_right_eq : splitChild? row36647Orientation.signs box36647_15_gram1340_run8 0 0 4 5 (127423732327198) true = box36647_15_gram1340_right := by decide +kernel

private def box36647_15_gram1341_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1340_left.bind (run row36647Orientation.signs 1 0x9154))).map Grid.toRows)
private def box36647_15_gram1341_run0 : Option (Grid 11) := box36647_15_gram1341_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1341_run0_eq : (box36647_15_gram1340_left.bind (run row36647Orientation.signs 1 0x9154)) = box36647_15_gram1341_run0 := by decide +kernel

private theorem box36647_15_gram1341_run : box36647_15_gram1340_left.bind (run row36647Orientation.signs 1 0x9154) = box36647_15_gram1341_run0 :=
  box36647_15_gram1341_run0_eq

private def box36647_15_gram1341_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1341_run0 0 0 4 6 (-127423732327198) false).map Grid.toRows)
private def box36647_15_gram1341_left : Option (Grid 11) := box36647_15_gram1341_leftRows.map Grid.ofRows
private theorem box36647_15_gram1341_left_eq : splitChild? row36647Orientation.signs box36647_15_gram1341_run0 0 0 4 6 (-127423732327198) false = box36647_15_gram1341_left := by decide +kernel

private def box36647_15_gram1341_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1341_run0 0 0 4 6 (-127423732327198) true).map Grid.toRows)
private def box36647_15_gram1341_right : Option (Grid 11) := box36647_15_gram1341_rightRows.map Grid.ofRows
private theorem box36647_15_gram1341_right_eq : splitChild? row36647Orientation.signs box36647_15_gram1341_run0 0 0 4 6 (-127423732327198) true = box36647_15_gram1341_right := by decide +kernel

private def box36647_15_gram1342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1341_left.bind (run row36647Orientation.signs 8 0x42969264925442969254425121a94296a964a254a45292a1425121a94296915492a1a9649564))).map Grid.toRows)
private def box36647_15_gram1342_run0 : Option (Grid 11) := box36647_15_gram1342_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1342_run0_eq : (box36647_15_gram1341_left.bind (run row36647Orientation.signs 8 0x42969264925442969254425121a94296a964a254a45292a1425121a94296915492a1a9649564)) = box36647_15_gram1342_run0 := by decide +kernel

private def box36647_15_gram1342_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1342_run0.bind (run row36647Orientation.signs 8 0x42969264925442969254425121a94296a964a254a452))).map Grid.toRows)
private def box36647_15_gram1342_run8 : Option (Grid 11) := box36647_15_gram1342_run8Rows.map Grid.ofRows
private theorem box36647_15_gram1342_run8_eq : (box36647_15_gram1342_run0.bind (run row36647Orientation.signs 8 0x42969264925442969254425121a94296a964a254a452)) = box36647_15_gram1342_run8 := by decide +kernel

private def box36647_15_gram1342_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1342_run8.bind (run row36647Orientation.signs 3 0x429692649254))).map Grid.toRows)
private def box36647_15_gram1342_run16 : Option (Grid 11) := box36647_15_gram1342_run16Rows.map Grid.ofRows
private theorem box36647_15_gram1342_run16_eq : (box36647_15_gram1342_run8.bind (run row36647Orientation.signs 3 0x429692649254)) = box36647_15_gram1342_run16 := by decide +kernel

private theorem box36647_15_gram1342_run : box36647_15_gram1341_left.bind (run row36647Orientation.signs 19 0x42969264925442969254425121a94296a964a254a45292a1425121a94296915492a1a9649564) = box36647_15_gram1342_run16 :=
  run_from_eq row36647Orientation.signs 8 11 0x42969264925442969254425121a94296a964a254a45292a1425121a94296915492a1a9649564 box36647_15_gram1342_run0_eq (run_from_eq row36647Orientation.signs 8 3 0x42969264925442969254425121a94296a964a254a452 box36647_15_gram1342_run8_eq (box36647_15_gram1342_run16_eq))

def box36647_15_gram1342 : Tree 11 := .close 19 0x42969264925442969254425121a94296a964a254a45292a1425121a94296915492a1a9649564
private theorem box36647_15_gram1342_checked : box36647_15_gram1342.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1341_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram1342_run (by decide +kernel)

private def box36647_15_gram1343_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1341_right.bind (run row36647Orientation.signs 8 0x92649254647274627642425121a942767694a964a2647462a452425121a94296915492a1a9649564))).map Grid.toRows)
private def box36647_15_gram1343_run0 : Option (Grid 11) := box36647_15_gram1343_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1343_run0_eq : (box36647_15_gram1341_right.bind (run row36647Orientation.signs 8 0x92649254647274627642425121a942767694a964a2647462a452425121a94296915492a1a9649564)) = box36647_15_gram1343_run0 := by decide +kernel

private def box36647_15_gram1343_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1343_run0.bind (run row36647Orientation.signs 8 0x92649254647274627642425121a942767694a964a2647462))).map Grid.toRows)
private def box36647_15_gram1343_run8 : Option (Grid 11) := box36647_15_gram1343_run8Rows.map Grid.ofRows
private theorem box36647_15_gram1343_run8_eq : (box36647_15_gram1343_run0.bind (run row36647Orientation.signs 8 0x92649254647274627642425121a942767694a964a2647462)) = box36647_15_gram1343_run8 := by decide +kernel

private def box36647_15_gram1343_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1343_run8.bind (run row36647Orientation.signs 4 0x9264925464727462))).map Grid.toRows)
private def box36647_15_gram1343_run16 : Option (Grid 11) := box36647_15_gram1343_run16Rows.map Grid.ofRows
private theorem box36647_15_gram1343_run16_eq : (box36647_15_gram1343_run8.bind (run row36647Orientation.signs 4 0x9264925464727462)) = box36647_15_gram1343_run16 := by decide +kernel

private theorem box36647_15_gram1343_run : box36647_15_gram1341_right.bind (run row36647Orientation.signs 20 0x92649254647274627642425121a942767694a964a2647462a452425121a94296915492a1a9649564) = box36647_15_gram1343_run16 :=
  run_from_eq row36647Orientation.signs 8 12 0x92649254647274627642425121a942767694a964a2647462a452425121a94296915492a1a9649564 box36647_15_gram1343_run0_eq (run_from_eq row36647Orientation.signs 8 4 0x92649254647274627642425121a942767694a964a2647462 box36647_15_gram1343_run8_eq (box36647_15_gram1343_run16_eq))

def box36647_15_gram1343 : Tree 11 := .close 20 0x92649254647274627642425121a942767694a964a2647462a452425121a94296915492a1a9649564
private theorem box36647_15_gram1343_checked : box36647_15_gram1343.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1341_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram1343_run (by decide +kernel)

def box36647_15_gram1341 : Tree 11 := .split 1 0x9154 4 6 (-127423732327198) box36647_15_gram1342 box36647_15_gram1343
private theorem box36647_15_gram1341_checked : box36647_15_gram1341.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1340_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram1341_run box36647_15_gram1341_left_eq box36647_15_gram1341_right_eq box36647_15_gram1342_checked box36647_15_gram1343_checked

private def box36647_15_gram1344_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1340_right.bind (run row36647Orientation.signs 8 0x43204296927676a592a432a4a4924382a452a942a742a342a96142514051324082a6429686a592a4a29482549154215443729562a4528542504292a1a9614251405121a982a64296a964a254825491549562a4526152504292a1a961425121a94296a964a25491549562a452615292a1425121a94296a964a25491549562a45292a1425121a94296a964a25491549562a45292a1425121a942966175a2549154715492a1425121a97465a96495648654a2549154a4514251))).map Grid.toRows)
private def box36647_15_gram1344_run0 : Option (Grid 11) := box36647_15_gram1344_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1344_run0_eq : (box36647_15_gram1340_right.bind (run row36647Orientation.signs 8 0x43204296927676a592a432a4a4924382a452a942a742a342a96142514051324082a6429686a592a4a29482549154215443729562a4528542504292a1a9614251405121a982a64296a964a254825491549562a4526152504292a1a961425121a94296a964a25491549562a452615292a1425121a94296a964a25491549562a45292a1425121a94296a964a25491549562a45292a1425121a942966175a2549154715492a1425121a97465a96495648654a2549154a4514251)) = box36647_15_gram1344_run0 := by decide +kernel

private def box36647_15_gram1344_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1344_run0.bind (run row36647Orientation.signs 8 0x43204296927676a592a432a4a4924382a452a942a742a342a96142514051324082a6429686a592a4a29482549154215443729562a4528542504292a1a9614251405121a982a64296a964a254825491549562a4526152504292a1a961425121a94296a964a25491549562a452615292a1425121a94296a964a25491549562a45292a1425121a94296a964a25491549562a45292a1425121a942966175a2549154715492a1425121a9))).map Grid.toRows)
private def box36647_15_gram1344_run8 : Option (Grid 11) := box36647_15_gram1344_run8Rows.map Grid.ofRows
private theorem box36647_15_gram1344_run8_eq : (box36647_15_gram1344_run0.bind (run row36647Orientation.signs 8 0x43204296927676a592a432a4a4924382a452a942a742a342a96142514051324082a6429686a592a4a29482549154215443729562a4528542504292a1a9614251405121a982a64296a964a254825491549562a4526152504292a1a961425121a94296a964a25491549562a452615292a1425121a94296a964a25491549562a45292a1425121a94296a964a25491549562a45292a1425121a942966175a2549154715492a1425121a9)) = box36647_15_gram1344_run8 := by decide +kernel

private def box36647_15_gram1344_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1344_run8.bind (run row36647Orientation.signs 8 0x43204296927676a592a432a4a4924382a452a942a742a342a96142514051324082a6429686a592a4a29482549154215443729562a4528542504292a1a9614251405121a982a64296a964a254825491549562a4526152504292a1a961425121a94296a964a25491549562a452615292a1425121a94296a964a25491549562a45292a1425121a94296a964a25491549562a45292a1425121a9))).map Grid.toRows)
private def box36647_15_gram1344_run16 : Option (Grid 11) := box36647_15_gram1344_run16Rows.map Grid.ofRows
private theorem box36647_15_gram1344_run16_eq : (box36647_15_gram1344_run8.bind (run row36647Orientation.signs 8 0x43204296927676a592a432a4a4924382a452a942a742a342a96142514051324082a6429686a592a4a29482549154215443729562a4528542504292a1a9614251405121a982a64296a964a254825491549562a4526152504292a1a961425121a94296a964a25491549562a452615292a1425121a94296a964a25491549562a45292a1425121a94296a964a25491549562a45292a1425121a9)) = box36647_15_gram1344_run16 := by decide +kernel

private def box36647_15_gram1344_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1344_run16.bind (run row36647Orientation.signs 8 0x43204296927676a592a432a4a4924382a452a942a742a342a96142514051324082a6429686a592a4a29482549154215443729562a4528542504292a1a9614251405121a982a64296a964a254825491549562a4526152504292a1a961425121a94296a964a25491549562a452615292a1425121a94296a964a25491549562a45292a1425121a94296))).map Grid.toRows)
private def box36647_15_gram1344_run24 : Option (Grid 11) := box36647_15_gram1344_run24Rows.map Grid.ofRows
private theorem box36647_15_gram1344_run24_eq : (box36647_15_gram1344_run16.bind (run row36647Orientation.signs 8 0x43204296927676a592a432a4a4924382a452a942a742a342a96142514051324082a6429686a592a4a29482549154215443729562a4528542504292a1a9614251405121a982a64296a964a254825491549562a4526152504292a1a961425121a94296a964a25491549562a452615292a1425121a94296a964a25491549562a45292a1425121a94296)) = box36647_15_gram1344_run24 := by decide +kernel

private def box36647_15_gram1344_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1344_run24.bind (run row36647Orientation.signs 8 0x43204296927676a592a432a4a4924382a452a942a742a342a96142514051324082a6429686a592a4a29482549154215443729562a4528542504292a1a9614251405121a982a64296a964a254825491549562a4526152504292a1a961425121a94296a964a25491549562a452615292a1425121a94296a964))).map Grid.toRows)
private def box36647_15_gram1344_run32 : Option (Grid 11) := box36647_15_gram1344_run32Rows.map Grid.ofRows
private theorem box36647_15_gram1344_run32_eq : (box36647_15_gram1344_run24.bind (run row36647Orientation.signs 8 0x43204296927676a592a432a4a4924382a452a942a742a342a96142514051324082a6429686a592a4a29482549154215443729562a4528542504292a1a9614251405121a982a64296a964a254825491549562a4526152504292a1a961425121a94296a964a25491549562a452615292a1425121a94296a964)) = box36647_15_gram1344_run32 := by decide +kernel

private def box36647_15_gram1344_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1344_run32.bind (run row36647Orientation.signs 8 0x43204296927676a592a432a4a4924382a452a942a742a342a96142514051324082a6429686a592a4a29482549154215443729562a4528542504292a1a9614251405121a982a64296a964a254825491549562a4526152504292a1a961425121a94296a964a2549154))).map Grid.toRows)
private def box36647_15_gram1344_run40 : Option (Grid 11) := box36647_15_gram1344_run40Rows.map Grid.ofRows
private theorem box36647_15_gram1344_run40_eq : (box36647_15_gram1344_run32.bind (run row36647Orientation.signs 8 0x43204296927676a592a432a4a4924382a452a942a742a342a96142514051324082a6429686a592a4a29482549154215443729562a4528542504292a1a9614251405121a982a64296a964a254825491549562a4526152504292a1a961425121a94296a964a2549154)) = box36647_15_gram1344_run40 := by decide +kernel

private def box36647_15_gram1344_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1344_run40.bind (run row36647Orientation.signs 8 0x43204296927676a592a432a4a4924382a452a942a742a342a96142514051324082a6429686a592a4a29482549154215443729562a4528542504292a1a9614251405121a982a64296a964a254825491549562a45261525042))).map Grid.toRows)
private def box36647_15_gram1344_run48 : Option (Grid 11) := box36647_15_gram1344_run48Rows.map Grid.ofRows
private theorem box36647_15_gram1344_run48_eq : (box36647_15_gram1344_run40.bind (run row36647Orientation.signs 8 0x43204296927676a592a432a4a4924382a452a942a742a342a96142514051324082a6429686a592a4a29482549154215443729562a4528542504292a1a9614251405121a982a64296a964a254825491549562a45261525042)) = box36647_15_gram1344_run48 := by decide +kernel

private def box36647_15_gram1344_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1344_run48.bind (run row36647Orientation.signs 8 0x43204296927676a592a432a4a4924382a452a942a742a342a96142514051324082a6429686a592a4a29482549154215443729562a4528542504292a1a9614251405121a982a64296))).map Grid.toRows)
private def box36647_15_gram1344_run56 : Option (Grid 11) := box36647_15_gram1344_run56Rows.map Grid.ofRows
private theorem box36647_15_gram1344_run56_eq : (box36647_15_gram1344_run48.bind (run row36647Orientation.signs 8 0x43204296927676a592a432a4a4924382a452a942a742a342a96142514051324082a6429686a592a4a29482549154215443729562a4528542504292a1a9614251405121a982a64296)) = box36647_15_gram1344_run56 := by decide +kernel

private def box36647_15_gram1344_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1344_run56.bind (run row36647Orientation.signs 8 0x43204296927676a592a432a4a4924382a452a942a742a342a96142514051324082a6429686a592a4a29482549154215443729562a4528542))).map Grid.toRows)
private def box36647_15_gram1344_run64 : Option (Grid 11) := box36647_15_gram1344_run64Rows.map Grid.ofRows
private theorem box36647_15_gram1344_run64_eq : (box36647_15_gram1344_run56.bind (run row36647Orientation.signs 8 0x43204296927676a592a432a4a4924382a452a942a742a342a96142514051324082a6429686a592a4a29482549154215443729562a4528542)) = box36647_15_gram1344_run64 := by decide +kernel

private def box36647_15_gram1344_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1344_run64.bind (run row36647Orientation.signs 8 0x43204296927676a592a432a4a4924382a452a942a742a342a96142514051324082a6429686a592a4))).map Grid.toRows)
private def box36647_15_gram1344_run72 : Option (Grid 11) := box36647_15_gram1344_run72Rows.map Grid.ofRows
private theorem box36647_15_gram1344_run72_eq : (box36647_15_gram1344_run64.bind (run row36647Orientation.signs 8 0x43204296927676a592a432a4a4924382a452a942a742a342a96142514051324082a6429686a592a4)) = box36647_15_gram1344_run72 := by decide +kernel

private def box36647_15_gram1344_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1344_run72.bind (run row36647Orientation.signs 8 0x43204296927676a592a432a4a4924382a452a942a742a342))).map Grid.toRows)
private def box36647_15_gram1344_run80 : Option (Grid 11) := box36647_15_gram1344_run80Rows.map Grid.ofRows
private theorem box36647_15_gram1344_run80_eq : (box36647_15_gram1344_run72.bind (run row36647Orientation.signs 8 0x43204296927676a592a432a4a4924382a452a942a742a342)) = box36647_15_gram1344_run80 := by decide +kernel

private def box36647_15_gram1344_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1344_run80.bind (run row36647Orientation.signs 4 0x43204296927676a5))).map Grid.toRows)
private def box36647_15_gram1344_run88 : Option (Grid 11) := box36647_15_gram1344_run88Rows.map Grid.ofRows
private theorem box36647_15_gram1344_run88_eq : (box36647_15_gram1344_run80.bind (run row36647Orientation.signs 4 0x43204296927676a5)) = box36647_15_gram1344_run88 := by decide +kernel

private theorem box36647_15_gram1344_run : box36647_15_gram1340_right.bind (run row36647Orientation.signs 92 0x43204296927676a592a432a4a4924382a452a942a742a342a96142514051324082a6429686a592a4a29482549154215443729562a4528542504292a1a9614251405121a982a64296a964a254825491549562a4526152504292a1a961425121a94296a964a25491549562a452615292a1425121a94296a964a25491549562a45292a1425121a94296a964a25491549562a45292a1425121a942966175a2549154715492a1425121a97465a96495648654a2549154a4514251) = box36647_15_gram1344_run88 :=
  run_from_eq row36647Orientation.signs 8 84 0x43204296927676a592a432a4a4924382a452a942a742a342a96142514051324082a6429686a592a4a29482549154215443729562a4528542504292a1a9614251405121a982a64296a964a254825491549562a4526152504292a1a961425121a94296a964a25491549562a452615292a1425121a94296a964a25491549562a45292a1425121a94296a964a25491549562a45292a1425121a942966175a2549154715492a1425121a97465a96495648654a2549154a4514251 box36647_15_gram1344_run0_eq (run_from_eq row36647Orientation.signs 8 76 0x43204296927676a592a432a4a4924382a452a942a742a342a96142514051324082a6429686a592a4a29482549154215443729562a4528542504292a1a9614251405121a982a64296a964a254825491549562a4526152504292a1a961425121a94296a964a25491549562a452615292a1425121a94296a964a25491549562a45292a1425121a94296a964a25491549562a45292a1425121a942966175a2549154715492a1425121a9 box36647_15_gram1344_run8_eq (run_from_eq row36647Orientation.signs 8 68 0x43204296927676a592a432a4a4924382a452a942a742a342a96142514051324082a6429686a592a4a29482549154215443729562a4528542504292a1a9614251405121a982a64296a964a254825491549562a4526152504292a1a961425121a94296a964a25491549562a452615292a1425121a94296a964a25491549562a45292a1425121a94296a964a25491549562a45292a1425121a9 box36647_15_gram1344_run16_eq (run_from_eq row36647Orientation.signs 8 60 0x43204296927676a592a432a4a4924382a452a942a742a342a96142514051324082a6429686a592a4a29482549154215443729562a4528542504292a1a9614251405121a982a64296a964a254825491549562a4526152504292a1a961425121a94296a964a25491549562a452615292a1425121a94296a964a25491549562a45292a1425121a94296 box36647_15_gram1344_run24_eq (run_from_eq row36647Orientation.signs 8 52 0x43204296927676a592a432a4a4924382a452a942a742a342a96142514051324082a6429686a592a4a29482549154215443729562a4528542504292a1a9614251405121a982a64296a964a254825491549562a4526152504292a1a961425121a94296a964a25491549562a452615292a1425121a94296a964 box36647_15_gram1344_run32_eq (run_from_eq row36647Orientation.signs 8 44 0x43204296927676a592a432a4a4924382a452a942a742a342a96142514051324082a6429686a592a4a29482549154215443729562a4528542504292a1a9614251405121a982a64296a964a254825491549562a4526152504292a1a961425121a94296a964a2549154 box36647_15_gram1344_run40_eq (run_from_eq row36647Orientation.signs 8 36 0x43204296927676a592a432a4a4924382a452a942a742a342a96142514051324082a6429686a592a4a29482549154215443729562a4528542504292a1a9614251405121a982a64296a964a254825491549562a45261525042 box36647_15_gram1344_run48_eq (run_from_eq row36647Orientation.signs 8 28 0x43204296927676a592a432a4a4924382a452a942a742a342a96142514051324082a6429686a592a4a29482549154215443729562a4528542504292a1a9614251405121a982a64296 box36647_15_gram1344_run56_eq (run_from_eq row36647Orientation.signs 8 20 0x43204296927676a592a432a4a4924382a452a942a742a342a96142514051324082a6429686a592a4a29482549154215443729562a4528542 box36647_15_gram1344_run64_eq (run_from_eq row36647Orientation.signs 8 12 0x43204296927676a592a432a4a4924382a452a942a742a342a96142514051324082a6429686a592a4 box36647_15_gram1344_run72_eq (run_from_eq row36647Orientation.signs 8 4 0x43204296927676a592a432a4a4924382a452a942a742a342 box36647_15_gram1344_run80_eq (box36647_15_gram1344_run88_eq)))))))))))

def box36647_15_gram1344 : Tree 11 := .close 92 0x43204296927676a592a432a4a4924382a452a942a742a342a96142514051324082a6429686a592a4a29482549154215443729562a4528542504292a1a9614251405121a982a64296a964a254825491549562a4526152504292a1a961425121a94296a964a25491549562a452615292a1425121a94296a964a25491549562a45292a1425121a94296a964a25491549562a45292a1425121a942966175a2549154715492a1425121a97465a96495648654a2549154a4514251
private theorem box36647_15_gram1344_checked : box36647_15_gram1344.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1340_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram1344_run (by decide +kernel)

def box36647_15_gram1340 : Tree 11 := .split 12 0x2150506260525062605295a692767465a265506276526052 4 5 (127423732327198) box36647_15_gram1341 box36647_15_gram1344
private theorem box36647_15_gram1340_checked : box36647_15_gram1340.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1326_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram1340_run box36647_15_gram1340_left_eq box36647_15_gram1340_right_eq box36647_15_gram1341_checked box36647_15_gram1344_checked

def box36647_15_gram1326 : Tree 11 := .split 0 0x0 5 6 (151981013213558) box36647_15_gram1327 box36647_15_gram1340
theorem box36647_15_gram1326_checked : box36647_15_gram1326.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1294_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram1326_run box36647_15_gram1326_left_eq box36647_15_gram1326_right_eq box36647_15_gram1327_checked box36647_15_gram1340_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
