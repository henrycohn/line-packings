module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box24.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box24.Bounds

/-! # Gram checks for row 27686 on coherence interval 24

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_24_gram1431_run : box27686_24_gram1415_right.bind (run row27686Orientation.signs 0 0x0) = box27686_24_gram1415_right :=
  run_from_zero row27686Orientation.signs 0 box27686_24_gram1415_right

private def box27686_24_gram1431_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1415_right 0 0 1 10 (106133392324145) false).map Grid.toRows)
private def box27686_24_gram1431_left : Option (Grid 12) := box27686_24_gram1431_leftRows.map Grid.ofRows
private theorem box27686_24_gram1431_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1415_right 0 0 1 10 (106133392324145) false = box27686_24_gram1431_left := by decide +kernel

private def box27686_24_gram1431_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1415_right 0 0 1 10 (106133392324145) true).map Grid.toRows)
private def box27686_24_gram1431_right : Option (Grid 12) := box27686_24_gram1431_rightRows.map Grid.ofRows
private theorem box27686_24_gram1431_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1415_right 0 0 1 10 (106133392324145) true = box27686_24_gram1431_right := by decide +kernel

private def box27686_24_gram1432_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1431_left.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box27686_24_gram1432_run0 : Option (Grid 12) := box27686_24_gram1432_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1432_run0_eq : (box27686_24_gram1431_left.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_24_gram1432_run0 := by decide +kernel

private theorem box27686_24_gram1432_run : box27686_24_gram1431_left.bind (run row27686Orientation.signs 1 0x75a1) = box27686_24_gram1432_run0 :=
  box27686_24_gram1432_run0_eq

private def box27686_24_gram1432_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1432_run0 0 0 3 7 (96102164705950) false).map Grid.toRows)
private def box27686_24_gram1432_left : Option (Grid 12) := box27686_24_gram1432_leftRows.map Grid.ofRows
private theorem box27686_24_gram1432_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1432_run0 0 0 3 7 (96102164705950) false = box27686_24_gram1432_left := by decide +kernel

private def box27686_24_gram1432_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1432_run0 0 0 3 7 (96102164705950) true).map Grid.toRows)
private def box27686_24_gram1432_right : Option (Grid 12) := box27686_24_gram1432_rightRows.map Grid.ofRows
private theorem box27686_24_gram1432_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1432_run0 0 0 3 7 (96102164705950) true = box27686_24_gram1432_right := by decide +kernel

private def box27686_24_gram1433_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1432_left.bind (run row27686Orientation.signs 2 0x32707031))).map Grid.toRows)
private def box27686_24_gram1433_run0 : Option (Grid 12) := box27686_24_gram1433_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1433_run0_eq : (box27686_24_gram1432_left.bind (run row27686Orientation.signs 2 0x32707031)) = box27686_24_gram1433_run0 := by decide +kernel

private theorem box27686_24_gram1433_run : box27686_24_gram1432_left.bind (run row27686Orientation.signs 2 0x32707031) = box27686_24_gram1433_run0 :=
  box27686_24_gram1433_run0_eq

private def box27686_24_gram1433_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1433_run0 0 0 1 7 (-32269963687293) false).map Grid.toRows)
private def box27686_24_gram1433_left : Option (Grid 12) := box27686_24_gram1433_leftRows.map Grid.ofRows
private theorem box27686_24_gram1433_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1433_run0 0 0 1 7 (-32269963687293) false = box27686_24_gram1433_left := by decide +kernel

private def box27686_24_gram1433_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1433_run0 0 0 1 7 (-32269963687293) true).map Grid.toRows)
private def box27686_24_gram1433_right : Option (Grid 12) := box27686_24_gram1433_rightRows.map Grid.ofRows
private theorem box27686_24_gram1433_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1433_run0 0 0 1 7 (-32269963687293) true = box27686_24_gram1433_right := by decide +kernel

private def box27686_24_gram1434_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1433_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696758675637597539843867195418541762184a061a584939783857321738073a653765391436352547153714371405132709830632043a787a35273a07380735073a072607287a175a1a4715471a37153717031))).map Grid.toRows)
private def box27686_24_gram1434_run0 : Option (Grid 12) := box27686_24_gram1434_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1434_run0_eq : (box27686_24_gram1433_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696758675637597539843867195418541762184a061a584939783857321738073a653765391436352547153714371405132709830632043a787a35273a07380735073a072607287a175a1a4715471a37153717031)) = box27686_24_gram1434_run0 := by decide +kernel

private def box27686_24_gram1434_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1434_run0.bind (run row27686Orientation.signs 14 0x63b996b8b39898b696758675637597539843867195418541762184a0))).map Grid.toRows)
private def box27686_24_gram1434_run32 : Option (Grid 12) := box27686_24_gram1434_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1434_run32_eq : (box27686_24_gram1434_run0.bind (run row27686Orientation.signs 14 0x63b996b8b39898b696758675637597539843867195418541762184a0)) = box27686_24_gram1434_run32 := by decide +kernel

private theorem box27686_24_gram1434_run : box27686_24_gram1433_left.bind (run row27686Orientation.signs 46 0x63b996b8b39898b696758675637597539843867195418541762184a061a584939783857321738073a653765391436352547153714371405132709830632043a787a35273a07380735073a072607287a175a1a4715471a37153717031) = box27686_24_gram1434_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x63b996b8b39898b696758675637597539843867195418541762184a061a584939783857321738073a653765391436352547153714371405132709830632043a787a35273a07380735073a072607287a175a1a4715471a37153717031 box27686_24_gram1434_run0_eq (box27686_24_gram1434_run32_eq)

def box27686_24_gram1434 : Tree 12 := .close 46 0x63b996b8b39898b696758675637597539843867195418541762184a061a584939783857321738073a653765391436352547153714371405132709830632043a787a35273a07380735073a072607287a175a1a4715471a37153717031
private theorem box27686_24_gram1434_checked : box27686_24_gram1434.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1433_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1434_run (by decide +kernel)

private def box27686_24_gram1435_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1433_right.bind (run row27686Orientation.signs 32 0x826186b996b898b69675867561758573827381739753954176219830861061a521738073a653765391436352547153713270632087a35273607275a1a371537143717031))).map Grid.toRows)
private def box27686_24_gram1435_run0 : Option (Grid 12) := box27686_24_gram1435_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1435_run0_eq : (box27686_24_gram1433_right.bind (run row27686Orientation.signs 32 0x826186b996b898b69675867561758573827381739753954176219830861061a521738073a653765391436352547153713270632087a35273607275a1a371537143717031)) = box27686_24_gram1435_run0 := by decide +kernel

private def box27686_24_gram1435_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1435_run0.bind (run row27686Orientation.signs 2 0x826186b9))).map Grid.toRows)
private def box27686_24_gram1435_run32 : Option (Grid 12) := box27686_24_gram1435_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1435_run32_eq : (box27686_24_gram1435_run0.bind (run row27686Orientation.signs 2 0x826186b9)) = box27686_24_gram1435_run32 := by decide +kernel

private theorem box27686_24_gram1435_run : box27686_24_gram1433_right.bind (run row27686Orientation.signs 34 0x826186b996b898b69675867561758573827381739753954176219830861061a521738073a653765391436352547153713270632087a35273607275a1a371537143717031) = box27686_24_gram1435_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x826186b996b898b69675867561758573827381739753954176219830861061a521738073a653765391436352547153713270632087a35273607275a1a371537143717031 box27686_24_gram1435_run0_eq (box27686_24_gram1435_run32_eq)

def box27686_24_gram1435 : Tree 12 := .close 34 0x826186b996b898b69675867561758573827381739753954176219830861061a521738073a653765391436352547153713270632087a35273607275a1a371537143717031
private theorem box27686_24_gram1435_checked : box27686_24_gram1435.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1433_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1435_run (by decide +kernel)

def box27686_24_gram1433 : Tree 12 := .split 2 0x32707031 1 7 (-32269963687293) box27686_24_gram1434 box27686_24_gram1435
private theorem box27686_24_gram1433_checked : box27686_24_gram1433.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1432_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1433_run box27686_24_gram1433_left_eq box27686_24_gram1433_right_eq box27686_24_gram1434_checked box27686_24_gram1435_checked

private def box27686_24_gram1436_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1432_right.bind (run row27686Orientation.signs 4 0x327087a3a3717031))).map Grid.toRows)
private def box27686_24_gram1436_run0 : Option (Grid 12) := box27686_24_gram1436_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1436_run0_eq : (box27686_24_gram1432_right.bind (run row27686Orientation.signs 4 0x327087a3a3717031)) = box27686_24_gram1436_run0 := by decide +kernel

private theorem box27686_24_gram1436_run : box27686_24_gram1432_right.bind (run row27686Orientation.signs 4 0x327087a3a3717031) = box27686_24_gram1436_run0 :=
  box27686_24_gram1436_run0_eq

private def box27686_24_gram1436_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1436_run0 0 0 1 7 (-32269963687293) false).map Grid.toRows)
private def box27686_24_gram1436_left : Option (Grid 12) := box27686_24_gram1436_leftRows.map Grid.ofRows
private theorem box27686_24_gram1436_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1436_run0 0 0 1 7 (-32269963687293) false = box27686_24_gram1436_left := by decide +kernel

private def box27686_24_gram1436_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1436_run0 0 0 1 7 (-32269963687293) true).map Grid.toRows)
private def box27686_24_gram1436_right : Option (Grid 12) := box27686_24_gram1436_rightRows.map Grid.ofRows
private theorem box27686_24_gram1436_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1436_run0 0 0 1 7 (-32269963687293) true = box27686_24_gram1436_right := by decide +kernel

private def box27686_24_gram1437_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1436_left.bind (run row27686Orientation.signs 32 0x86b996b898b6967586759753984395418541762184a086a561a584939783857321738073a653765391436352547153714371405132709830632043a787a35273a07380735073607275a1a4715471a37153717031))).map Grid.toRows)
private def box27686_24_gram1437_run0 : Option (Grid 12) := box27686_24_gram1437_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1437_run0_eq : (box27686_24_gram1436_left.bind (run row27686Orientation.signs 32 0x86b996b898b6967586759753984395418541762184a086a561a584939783857321738073a653765391436352547153714371405132709830632043a787a35273a07380735073607275a1a4715471a37153717031)) = box27686_24_gram1437_run0 := by decide +kernel

private def box27686_24_gram1437_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1437_run0.bind (run row27686Orientation.signs 10 0x86b996b898b69675867597539843954185417621))).map Grid.toRows)
private def box27686_24_gram1437_run32 : Option (Grid 12) := box27686_24_gram1437_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1437_run32_eq : (box27686_24_gram1437_run0.bind (run row27686Orientation.signs 10 0x86b996b898b69675867597539843954185417621)) = box27686_24_gram1437_run32 := by decide +kernel

private theorem box27686_24_gram1437_run : box27686_24_gram1436_left.bind (run row27686Orientation.signs 42 0x86b996b898b6967586759753984395418541762184a086a561a584939783857321738073a653765391436352547153714371405132709830632043a787a35273a07380735073607275a1a4715471a37153717031) = box27686_24_gram1437_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x86b996b898b6967586759753984395418541762184a086a561a584939783857321738073a653765391436352547153714371405132709830632043a787a35273a07380735073607275a1a4715471a37153717031 box27686_24_gram1437_run0_eq (box27686_24_gram1437_run32_eq)

def box27686_24_gram1437 : Tree 12 := .close 42 0x86b996b898b6967586759753984395418541762184a086a561a584939783857321738073a653765391436352547153714371405132709830632043a787a35273a07380735073607275a1a4715471a37153717031
private theorem box27686_24_gram1437_checked : box27686_24_gram1437.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1436_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1437_run (by decide +kernel)

private def box27686_24_gram1438_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1436_right.bind (run row27686Orientation.signs 32 0x70627681608186b996b898b69675867561759783954176219830861021a761a58573a273817321738073a653765391436352547153713270632043a732a787a35273607275a1a471a371537143717031))).map Grid.toRows)
private def box27686_24_gram1438_run0 : Option (Grid 12) := box27686_24_gram1438_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1438_run0_eq : (box27686_24_gram1436_right.bind (run row27686Orientation.signs 32 0x70627681608186b996b898b69675867561759783954176219830861021a761a58573a273817321738073a653765391436352547153713270632043a732a787a35273607275a1a471a371537143717031)) = box27686_24_gram1438_run0 := by decide +kernel

private def box27686_24_gram1438_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1438_run0.bind (run row27686Orientation.signs 8 0x70627681608186b996b898b696758675))).map Grid.toRows)
private def box27686_24_gram1438_run32 : Option (Grid 12) := box27686_24_gram1438_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1438_run32_eq : (box27686_24_gram1438_run0.bind (run row27686Orientation.signs 8 0x70627681608186b996b898b696758675)) = box27686_24_gram1438_run32 := by decide +kernel

private theorem box27686_24_gram1438_run : box27686_24_gram1436_right.bind (run row27686Orientation.signs 40 0x70627681608186b996b898b69675867561759783954176219830861021a761a58573a273817321738073a653765391436352547153713270632043a732a787a35273607275a1a471a371537143717031) = box27686_24_gram1438_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x70627681608186b996b898b69675867561759783954176219830861021a761a58573a273817321738073a653765391436352547153713270632043a732a787a35273607275a1a471a371537143717031 box27686_24_gram1438_run0_eq (box27686_24_gram1438_run32_eq)

def box27686_24_gram1438 : Tree 12 := .close 40 0x70627681608186b996b898b69675867561759783954176219830861021a761a58573a273817321738073a653765391436352547153713270632043a732a787a35273607275a1a471a371537143717031
private theorem box27686_24_gram1438_checked : box27686_24_gram1438.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1436_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1438_run (by decide +kernel)

def box27686_24_gram1436 : Tree 12 := .split 4 0x327087a3a3717031 1 7 (-32269963687293) box27686_24_gram1437 box27686_24_gram1438
private theorem box27686_24_gram1436_checked : box27686_24_gram1436.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1432_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1436_run box27686_24_gram1436_left_eq box27686_24_gram1436_right_eq box27686_24_gram1437_checked box27686_24_gram1438_checked

def box27686_24_gram1432 : Tree 12 := .split 1 0x75a1 3 7 (96102164705950) box27686_24_gram1433 box27686_24_gram1436
private theorem box27686_24_gram1432_checked : box27686_24_gram1432.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1431_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1432_run box27686_24_gram1432_left_eq box27686_24_gram1432_right_eq box27686_24_gram1433_checked box27686_24_gram1436_checked

private def box27686_24_gram1439_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1431_right.bind (run row27686Orientation.signs 3 0x75a154a1a471))).map Grid.toRows)
private def box27686_24_gram1439_run0 : Option (Grid 12) := box27686_24_gram1439_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1439_run0_eq : (box27686_24_gram1431_right.bind (run row27686Orientation.signs 3 0x75a154a1a471)) = box27686_24_gram1439_run0 := by decide +kernel

private theorem box27686_24_gram1439_run : box27686_24_gram1431_right.bind (run row27686Orientation.signs 3 0x75a154a1a471) = box27686_24_gram1439_run0 :=
  box27686_24_gram1439_run0_eq

private def box27686_24_gram1439_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1439_run0 0 0 3 7 (96102164705950) false).map Grid.toRows)
private def box27686_24_gram1439_left : Option (Grid 12) := box27686_24_gram1439_leftRows.map Grid.ofRows
private theorem box27686_24_gram1439_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1439_run0 0 0 3 7 (96102164705950) false = box27686_24_gram1439_left := by decide +kernel

private def box27686_24_gram1439_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1439_run0 0 0 3 7 (96102164705950) true).map Grid.toRows)
private def box27686_24_gram1439_right : Option (Grid 12) := box27686_24_gram1439_rightRows.map Grid.ofRows
private theorem box27686_24_gram1439_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1439_run0 0 0 3 7 (96102164705950) true = box27686_24_gram1439_right := by decide +kernel

private def box27686_24_gram1440_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1439_left.bind (run row27686Orientation.signs 13 0x6320527340515031327043a732a787a350736072a37153717031))).map Grid.toRows)
private def box27686_24_gram1440_run0 : Option (Grid 12) := box27686_24_gram1440_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1440_run0_eq : (box27686_24_gram1439_left.bind (run row27686Orientation.signs 13 0x6320527340515031327043a732a787a350736072a37153717031)) = box27686_24_gram1440_run0 := by decide +kernel

private theorem box27686_24_gram1440_run : box27686_24_gram1439_left.bind (run row27686Orientation.signs 13 0x6320527340515031327043a732a787a350736072a37153717031) = box27686_24_gram1440_run0 :=
  box27686_24_gram1440_run0_eq

private def box27686_24_gram1440_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1440_run0 0 0 1 7 (-32269963687293) false).map Grid.toRows)
private def box27686_24_gram1440_left : Option (Grid 12) := box27686_24_gram1440_leftRows.map Grid.ofRows
private theorem box27686_24_gram1440_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1440_run0 0 0 1 7 (-32269963687293) false = box27686_24_gram1440_left := by decide +kernel

private def box27686_24_gram1440_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1440_run0 0 0 1 7 (-32269963687293) true).map Grid.toRows)
private def box27686_24_gram1440_right : Option (Grid 12) := box27686_24_gram1440_rightRows.map Grid.ofRows
private theorem box27686_24_gram1440_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1440_run0 0 0 1 7 (-32269963687293) true = box27686_24_gram1440_right := by decide +kernel

private def box27686_24_gram1441_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1440_left.bind (run row27686Orientation.signs 32 0x826182a086b996b896758675617586738573a273817380739753984353719541762198a084a0a94061a587a32173a0738073a65376539143a072635275a1a4715471a3716371537143717031))).map Grid.toRows)
private def box27686_24_gram1441_run0 : Option (Grid 12) := box27686_24_gram1441_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1441_run0_eq : (box27686_24_gram1440_left.bind (run row27686Orientation.signs 32 0x826182a086b996b896758675617586738573a273817380739753984353719541762198a084a0a94061a587a32173a0738073a65376539143a072635275a1a4715471a3716371537143717031)) = box27686_24_gram1441_run0 := by decide +kernel

private def box27686_24_gram1441_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1441_run0.bind (run row27686Orientation.signs 6 0x826182a086b996b896758675))).map Grid.toRows)
private def box27686_24_gram1441_run32 : Option (Grid 12) := box27686_24_gram1441_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1441_run32_eq : (box27686_24_gram1441_run0.bind (run row27686Orientation.signs 6 0x826182a086b996b896758675)) = box27686_24_gram1441_run32 := by decide +kernel

private theorem box27686_24_gram1441_run : box27686_24_gram1440_left.bind (run row27686Orientation.signs 38 0x826182a086b996b896758675617586738573a273817380739753984353719541762198a084a0a94061a587a32173a0738073a65376539143a072635275a1a4715471a3716371537143717031) = box27686_24_gram1441_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x826182a086b996b896758675617586738573a273817380739753984353719541762198a084a0a94061a587a32173a0738073a65376539143a072635275a1a4715471a3716371537143717031 box27686_24_gram1441_run0_eq (box27686_24_gram1441_run32_eq)

def box27686_24_gram1441 : Tree 12 := .close 38 0x826182a086b996b896758675617586738573a273817380739753984353719541762198a084a0a94061a587a32173a0738073a65376539143a072635275a1a4715471a3716371537143717031
private theorem box27686_24_gram1441_checked : box27686_24_gram1441.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1440_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1441_run (by decide +kernel)

private def box27686_24_gram1442_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1440_right.bind (run row27686Orientation.signs 32 0x826182a0213086b996b898b696758675617598a38573a273817380739753537195418621762198a032a0a940213032a721a761a587a3a2738273a0738073a65376539143a072635275a1a4715471a371537143717031))).map Grid.toRows)
private def box27686_24_gram1442_run0 : Option (Grid 12) := box27686_24_gram1442_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1442_run0_eq : (box27686_24_gram1440_right.bind (run row27686Orientation.signs 32 0x826182a0213086b996b898b696758675617598a38573a273817380739753537195418621762198a032a0a940213032a721a761a587a3a2738273a0738073a65376539143a072635275a1a4715471a371537143717031)) = box27686_24_gram1442_run0 := by decide +kernel

private def box27686_24_gram1442_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1442_run0.bind (run row27686Orientation.signs 11 0x826182a0213086b996b898b696758675617598a38573))).map Grid.toRows)
private def box27686_24_gram1442_run32 : Option (Grid 12) := box27686_24_gram1442_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1442_run32_eq : (box27686_24_gram1442_run0.bind (run row27686Orientation.signs 11 0x826182a0213086b996b898b696758675617598a38573)) = box27686_24_gram1442_run32 := by decide +kernel

private theorem box27686_24_gram1442_run : box27686_24_gram1440_right.bind (run row27686Orientation.signs 43 0x826182a0213086b996b898b696758675617598a38573a273817380739753537195418621762198a032a0a940213032a721a761a587a3a2738273a0738073a65376539143a072635275a1a4715471a371537143717031) = box27686_24_gram1442_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x826182a0213086b996b898b696758675617598a38573a273817380739753537195418621762198a032a0a940213032a721a761a587a3a2738273a0738073a65376539143a072635275a1a4715471a371537143717031 box27686_24_gram1442_run0_eq (box27686_24_gram1442_run32_eq)

def box27686_24_gram1442 : Tree 12 := .close 43 0x826182a0213086b996b898b696758675617598a38573a273817380739753537195418621762198a032a0a940213032a721a761a587a3a2738273a0738073a65376539143a072635275a1a4715471a371537143717031
private theorem box27686_24_gram1442_checked : box27686_24_gram1442.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1440_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1442_run (by decide +kernel)

def box27686_24_gram1440 : Tree 12 := .split 13 0x6320527340515031327043a732a787a350736072a37153717031 1 7 (-32269963687293) box27686_24_gram1441 box27686_24_gram1442
private theorem box27686_24_gram1440_checked : box27686_24_gram1440.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1439_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1440_run box27686_24_gram1440_left_eq box27686_24_gram1440_right_eq box27686_24_gram1441_checked box27686_24_gram1442_checked

private def box27686_24_gram1443_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1439_right.bind (run row27686Orientation.signs 5 0x327043a732a7a3717031))).map Grid.toRows)
private def box27686_24_gram1443_run0 : Option (Grid 12) := box27686_24_gram1443_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1443_run0_eq : (box27686_24_gram1439_right.bind (run row27686Orientation.signs 5 0x327043a732a7a3717031)) = box27686_24_gram1443_run0 := by decide +kernel

private theorem box27686_24_gram1443_run : box27686_24_gram1439_right.bind (run row27686Orientation.signs 5 0x327043a732a7a3717031) = box27686_24_gram1443_run0 :=
  box27686_24_gram1443_run0_eq

private def box27686_24_gram1443_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1443_run0 0 0 1 7 (-32269963687293) false).map Grid.toRows)
private def box27686_24_gram1443_left : Option (Grid 12) := box27686_24_gram1443_leftRows.map Grid.ofRows
private theorem box27686_24_gram1443_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1443_run0 0 0 1 7 (-32269963687293) false = box27686_24_gram1443_left := by decide +kernel

private def box27686_24_gram1443_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1443_run0 0 0 1 7 (-32269963687293) true).map Grid.toRows)
private def box27686_24_gram1443_right : Option (Grid 12) := box27686_24_gram1443_rightRows.map Grid.ofRows
private theorem box27686_24_gram1443_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1443_run0 0 0 1 7 (-32269963687293) true = box27686_24_gram1443_right := by decide +kernel

private def box27686_24_gram1444_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1443_left.bind (run row27686Orientation.signs 32 0x96b898b69675867597839843954185418621762184a082a098409740213021a761a58573a2738073a65363525471537140313270632084a732a787a35273a0739143a072607275a1a471a371537143717031))).map Grid.toRows)
private def box27686_24_gram1444_run0 : Option (Grid 12) := box27686_24_gram1444_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1444_run0_eq : (box27686_24_gram1443_left.bind (run row27686Orientation.signs 32 0x96b898b69675867597839843954185418621762184a082a098409740213021a761a58573a2738073a65363525471537140313270632084a732a787a35273a0739143a072607275a1a471a371537143717031)) = box27686_24_gram1444_run0 := by decide +kernel

private def box27686_24_gram1444_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1444_run0.bind (run row27686Orientation.signs 9 0x96b898b69675867597839843954185418621))).map Grid.toRows)
private def box27686_24_gram1444_run32 : Option (Grid 12) := box27686_24_gram1444_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1444_run32_eq : (box27686_24_gram1444_run0.bind (run row27686Orientation.signs 9 0x96b898b69675867597839843954185418621)) = box27686_24_gram1444_run32 := by decide +kernel

private theorem box27686_24_gram1444_run : box27686_24_gram1443_left.bind (run row27686Orientation.signs 41 0x96b898b69675867597839843954185418621762184a082a098409740213021a761a58573a2738073a65363525471537140313270632084a732a787a35273a0739143a072607275a1a471a371537143717031) = box27686_24_gram1444_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x96b898b69675867597839843954185418621762184a082a098409740213021a761a58573a2738073a65363525471537140313270632084a732a787a35273a0739143a072607275a1a471a371537143717031 box27686_24_gram1444_run0_eq (box27686_24_gram1444_run32_eq)

def box27686_24_gram1444 : Tree 12 := .close 41 0x96b898b69675867597839843954185418621762184a082a098409740213021a761a58573a2738073a65363525471537140313270632084a732a787a35273a0739143a072607275a1a471a371537143717031
private theorem box27686_24_gram1444_checked : box27686_24_gram1444.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1443_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1444_run (by decide +kernel)

private def box27686_24_gram1445_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1443_right.bind (run row27686Orientation.signs 32 0x96b898b686a5967598a39753a672a372a2719541762198a0a94097402130321021a761a585738073a65391439043635252a154715371a271405121306320321043a732a721a787a3a27352732173a0735073a072607275a15471a371537143717031))).map Grid.toRows)
private def box27686_24_gram1445_run0 : Option (Grid 12) := box27686_24_gram1445_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1445_run0_eq : (box27686_24_gram1443_right.bind (run row27686Orientation.signs 32 0x96b898b686a5967598a39753a672a372a2719541762198a0a94097402130321021a761a585738073a65391439043635252a154715371a271405121306320321043a732a721a787a3a27352732173a0735073a072607275a15471a371537143717031)) = box27686_24_gram1445_run0 := by decide +kernel

private def box27686_24_gram1445_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1445_run0.bind (run row27686Orientation.signs 17 0x96b898b686a5967598a39753a672a372a2719541762198a0a94097402130321021a7))).map Grid.toRows)
private def box27686_24_gram1445_run32 : Option (Grid 12) := box27686_24_gram1445_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1445_run32_eq : (box27686_24_gram1445_run0.bind (run row27686Orientation.signs 17 0x96b898b686a5967598a39753a672a372a2719541762198a0a94097402130321021a7)) = box27686_24_gram1445_run32 := by decide +kernel

private theorem box27686_24_gram1445_run : box27686_24_gram1443_right.bind (run row27686Orientation.signs 49 0x96b898b686a5967598a39753a672a372a2719541762198a0a94097402130321021a761a585738073a65391439043635252a154715371a271405121306320321043a732a721a787a3a27352732173a0735073a072607275a15471a371537143717031) = box27686_24_gram1445_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x96b898b686a5967598a39753a672a372a2719541762198a0a94097402130321021a761a585738073a65391439043635252a154715371a271405121306320321043a732a721a787a3a27352732173a0735073a072607275a15471a371537143717031 box27686_24_gram1445_run0_eq (box27686_24_gram1445_run32_eq)

def box27686_24_gram1445 : Tree 12 := .close 49 0x96b898b686a5967598a39753a672a372a2719541762198a0a94097402130321021a761a585738073a65391439043635252a154715371a271405121306320321043a732a721a787a3a27352732173a0735073a072607275a15471a371537143717031
private theorem box27686_24_gram1445_checked : box27686_24_gram1445.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1443_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1445_run (by decide +kernel)

def box27686_24_gram1443 : Tree 12 := .split 5 0x327043a732a7a3717031 1 7 (-32269963687293) box27686_24_gram1444 box27686_24_gram1445
private theorem box27686_24_gram1443_checked : box27686_24_gram1443.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1439_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1443_run box27686_24_gram1443_left_eq box27686_24_gram1443_right_eq box27686_24_gram1444_checked box27686_24_gram1445_checked

def box27686_24_gram1439 : Tree 12 := .split 3 0x75a154a1a471 3 7 (96102164705950) box27686_24_gram1440 box27686_24_gram1443
private theorem box27686_24_gram1439_checked : box27686_24_gram1439.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1431_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1439_run box27686_24_gram1439_left_eq box27686_24_gram1439_right_eq box27686_24_gram1440_checked box27686_24_gram1443_checked

def box27686_24_gram1431 : Tree 12 := .split 0 0x0 1 10 (106133392324145) box27686_24_gram1432 box27686_24_gram1439
theorem box27686_24_gram1431_checked : box27686_24_gram1431.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1415_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1431_run box27686_24_gram1431_left_eq box27686_24_gram1431_right_eq box27686_24_gram1432_checked box27686_24_gram1439_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
