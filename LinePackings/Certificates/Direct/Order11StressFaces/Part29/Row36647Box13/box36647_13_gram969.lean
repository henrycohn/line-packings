module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box13.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box13.Bounds

/-! # Gram checks for row 36647 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36647_13_gram969_run : box36647_13_gram945_right.bind (run row36647Orientation.signs 0 0x0) = box36647_13_gram945_right :=
  run_from_zero row36647Orientation.signs 0 box36647_13_gram945_right

private def box36647_13_gram969_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram945_right 0 0 4 5 (125969007956762) false).map Grid.toRows)
private def box36647_13_gram969_left : Option (Grid 11) := box36647_13_gram969_leftRows.map Grid.ofRows
private theorem box36647_13_gram969_left_eq : splitChild? row36647Orientation.signs box36647_13_gram945_right 0 0 4 5 (125969007956762) false = box36647_13_gram969_left := by decide +kernel

private def box36647_13_gram969_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram945_right 0 0 4 5 (125969007956762) true).map Grid.toRows)
private def box36647_13_gram969_right : Option (Grid 11) := box36647_13_gram969_rightRows.map Grid.ofRows
private theorem box36647_13_gram969_right_eq : splitChild? row36647Orientation.signs box36647_13_gram945_right 0 0 4 5 (125969007956762) true = box36647_13_gram969_right := by decide +kernel

private theorem box36647_13_gram970_run : box36647_13_gram969_left.bind (run row36647Orientation.signs 0 0x0) = box36647_13_gram969_left :=
  run_from_zero row36647Orientation.signs 0 box36647_13_gram969_left

private def box36647_13_gram970_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram969_left 0 0 4 6 (-125969007956764) false).map Grid.toRows)
private def box36647_13_gram970_left : Option (Grid 11) := box36647_13_gram970_leftRows.map Grid.ofRows
private theorem box36647_13_gram970_left_eq : splitChild? row36647Orientation.signs box36647_13_gram969_left 0 0 4 6 (-125969007956764) false = box36647_13_gram970_left := by decide +kernel

private def box36647_13_gram970_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram969_left 0 0 4 6 (-125969007956764) true).map Grid.toRows)
private def box36647_13_gram970_right : Option (Grid 11) := box36647_13_gram970_rightRows.map Grid.ofRows
private theorem box36647_13_gram970_right_eq : splitChild? row36647Orientation.signs box36647_13_gram969_left 0 0 4 6 (-125969007956764) true = box36647_13_gram970_right := by decide +kernel

private def box36647_13_gram971_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram970_left.bind (run row36647Orientation.signs 3 0x9154a9649564))).map Grid.toRows)
private def box36647_13_gram971_run0 : Option (Grid 11) := box36647_13_gram971_run0Rows.map Grid.ofRows
private theorem box36647_13_gram971_run0_eq : (box36647_13_gram970_left.bind (run row36647Orientation.signs 3 0x9154a9649564)) = box36647_13_gram971_run0 := by decide +kernel

private theorem box36647_13_gram971_run : box36647_13_gram970_left.bind (run row36647Orientation.signs 3 0x9154a9649564) = box36647_13_gram971_run0 :=
  box36647_13_gram971_run0_eq

private def box36647_13_gram971_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram971_run0 0 0 5 6 (125969007956762) false).map Grid.toRows)
private def box36647_13_gram971_left : Option (Grid 11) := box36647_13_gram971_leftRows.map Grid.ofRows
private theorem box36647_13_gram971_left_eq : splitChild? row36647Orientation.signs box36647_13_gram971_run0 0 0 5 6 (125969007956762) false = box36647_13_gram971_left := by decide +kernel

private def box36647_13_gram971_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram971_run0 0 0 5 6 (125969007956762) true).map Grid.toRows)
private def box36647_13_gram971_right : Option (Grid 11) := box36647_13_gram971_rightRows.map Grid.ofRows
private theorem box36647_13_gram971_right_eq : splitChild? row36647Orientation.signs box36647_13_gram971_run0 0 0 5 6 (125969007956762) true = box36647_13_gram971_right := by decide +kernel

private def box36647_13_gram972_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram971_left.bind (run row36647Orientation.signs 8 0x6542425121a9a964a452425121a942a6a465a265))).map Grid.toRows)
private def box36647_13_gram972_run0 : Option (Grid 11) := box36647_13_gram972_run0Rows.map Grid.ofRows
private theorem box36647_13_gram972_run0_eq : (box36647_13_gram971_left.bind (run row36647Orientation.signs 8 0x6542425121a9a964a452425121a942a6a465a265)) = box36647_13_gram972_run0 := by decide +kernel

private def box36647_13_gram972_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram972_run0.bind (run row36647Orientation.signs 2 0x65424251))).map Grid.toRows)
private def box36647_13_gram972_run8 : Option (Grid 11) := box36647_13_gram972_run8Rows.map Grid.ofRows
private theorem box36647_13_gram972_run8_eq : (box36647_13_gram972_run0.bind (run row36647Orientation.signs 2 0x65424251)) = box36647_13_gram972_run8 := by decide +kernel

private theorem box36647_13_gram972_run : box36647_13_gram971_left.bind (run row36647Orientation.signs 10 0x6542425121a9a964a452425121a942a6a465a265) = box36647_13_gram972_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x6542425121a9a964a452425121a942a6a465a265 box36647_13_gram972_run0_eq (box36647_13_gram972_run8_eq)

def box36647_13_gram972 : Tree 11 := .close 10 0x6542425121a9a964a452425121a942a6a465a265
private theorem box36647_13_gram972_checked : box36647_13_gram972.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram971_left = true :=
  Tree.checkToFrom_close_eq box36647_13_gram972_run (by decide +kernel)

private def box36647_13_gram973_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram971_right.bind (run row36647Orientation.signs 8 0x429692a4a964a462425121a94296a9649154a45292a1425121a942a6a2659564))).map Grid.toRows)
private def box36647_13_gram973_run0 : Option (Grid 11) := box36647_13_gram973_run0Rows.map Grid.ofRows
private theorem box36647_13_gram973_run0_eq : (box36647_13_gram971_right.bind (run row36647Orientation.signs 8 0x429692a4a964a462425121a94296a9649154a45292a1425121a942a6a2659564)) = box36647_13_gram973_run0 := by decide +kernel

private def box36647_13_gram973_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram973_run0.bind (run row36647Orientation.signs 8 0x429692a4a964a462425121a94296a964))).map Grid.toRows)
private def box36647_13_gram973_run8 : Option (Grid 11) := box36647_13_gram973_run8Rows.map Grid.ofRows
private theorem box36647_13_gram973_run8_eq : (box36647_13_gram973_run0.bind (run row36647Orientation.signs 8 0x429692a4a964a462425121a94296a964)) = box36647_13_gram973_run8 := by decide +kernel

private theorem box36647_13_gram973_run : box36647_13_gram971_right.bind (run row36647Orientation.signs 16 0x429692a4a964a462425121a94296a9649154a45292a1425121a942a6a2659564) = box36647_13_gram973_run8 :=
  run_from_eq row36647Orientation.signs 8 8 0x429692a4a964a462425121a94296a9649154a45292a1425121a942a6a2659564 box36647_13_gram973_run0_eq (box36647_13_gram973_run8_eq)

def box36647_13_gram973 : Tree 11 := .close 16 0x429692a4a964a462425121a94296a9649154a45292a1425121a942a6a2659564
private theorem box36647_13_gram973_checked : box36647_13_gram973.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram971_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram973_run (by decide +kernel)

def box36647_13_gram971 : Tree 11 := .split 3 0x9154a9649564 5 6 (125969007956762) box36647_13_gram972 box36647_13_gram973
private theorem box36647_13_gram971_checked : box36647_13_gram971.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram970_left = true :=
  Tree.checkToFrom_split_eq box36647_13_gram971_run box36647_13_gram971_left_eq box36647_13_gram971_right_eq box36647_13_gram972_checked box36647_13_gram973_checked

private def box36647_13_gram974_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram970_right.bind (run row36647Orientation.signs 5 0x6194915442a6a9649564))).map Grid.toRows)
private def box36647_13_gram974_run0 : Option (Grid 11) := box36647_13_gram974_run0Rows.map Grid.ofRows
private theorem box36647_13_gram974_run0_eq : (box36647_13_gram970_right.bind (run row36647Orientation.signs 5 0x6194915442a6a9649564)) = box36647_13_gram974_run0 := by decide +kernel

private theorem box36647_13_gram974_run : box36647_13_gram970_right.bind (run row36647Orientation.signs 5 0x6194915442a6a9649564) = box36647_13_gram974_run0 :=
  box36647_13_gram974_run0_eq

private def box36647_13_gram974_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram974_run0 0 0 5 6 (125969007956762) false).map Grid.toRows)
private def box36647_13_gram974_left : Option (Grid 11) := box36647_13_gram974_leftRows.map Grid.ofRows
private theorem box36647_13_gram974_left_eq : splitChild? row36647Orientation.signs box36647_13_gram974_run0 0 0 5 6 (125969007956762) false = box36647_13_gram974_left := by decide +kernel

private def box36647_13_gram974_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram974_run0 0 0 5 6 (125969007956762) true).map Grid.toRows)
private def box36647_13_gram974_right : Option (Grid 11) := box36647_13_gram974_rightRows.map Grid.ofRows
private theorem box36647_13_gram974_right_eq : splitChild? row36647Orientation.signs box36647_13_gram974_run0 0 0 5 6 (125969007956762) true = box36647_13_gram974_right := by decide +kernel

private def box36647_13_gram975_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram974_left.bind (run row36647Orientation.signs 5 0x425121a6a26542656152))).map Grid.toRows)
private def box36647_13_gram975_run0 : Option (Grid 11) := box36647_13_gram975_run0Rows.map Grid.ofRows
private theorem box36647_13_gram975_run0_eq : (box36647_13_gram974_left.bind (run row36647Orientation.signs 5 0x425121a6a26542656152)) = box36647_13_gram975_run0 := by decide +kernel

private theorem box36647_13_gram975_run : box36647_13_gram974_left.bind (run row36647Orientation.signs 5 0x425121a6a26542656152) = box36647_13_gram975_run0 :=
  box36647_13_gram975_run0_eq

def box36647_13_gram975 : Tree 11 := .close 5 0x425121a6a26542656152
private theorem box36647_13_gram975_checked : box36647_13_gram975.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram974_left = true :=
  Tree.checkToFrom_close_eq box36647_13_gram975_run (by decide +kernel)

private def box36647_13_gram976_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram974_right.bind (run row36647Orientation.signs 8 0xa654a46264526542425121a942a6a465a265))).map Grid.toRows)
private def box36647_13_gram976_run0 : Option (Grid 11) := box36647_13_gram976_run0Rows.map Grid.ofRows
private theorem box36647_13_gram976_run0_eq : (box36647_13_gram974_right.bind (run row36647Orientation.signs 8 0xa654a46264526542425121a942a6a465a265)) = box36647_13_gram976_run0 := by decide +kernel

private def box36647_13_gram976_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram976_run0.bind (run row36647Orientation.signs 1 0xa654))).map Grid.toRows)
private def box36647_13_gram976_run8 : Option (Grid 11) := box36647_13_gram976_run8Rows.map Grid.ofRows
private theorem box36647_13_gram976_run8_eq : (box36647_13_gram976_run0.bind (run row36647Orientation.signs 1 0xa654)) = box36647_13_gram976_run8 := by decide +kernel

private theorem box36647_13_gram976_run : box36647_13_gram974_right.bind (run row36647Orientation.signs 9 0xa654a46264526542425121a942a6a465a265) = box36647_13_gram976_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0xa654a46264526542425121a942a6a465a265 box36647_13_gram976_run0_eq (box36647_13_gram976_run8_eq)

def box36647_13_gram976 : Tree 11 := .close 9 0xa654a46264526542425121a942a6a465a265
private theorem box36647_13_gram976_checked : box36647_13_gram976.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram974_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram976_run (by decide +kernel)

def box36647_13_gram974 : Tree 11 := .split 5 0x6194915442a6a9649564 5 6 (125969007956762) box36647_13_gram975 box36647_13_gram976
private theorem box36647_13_gram974_checked : box36647_13_gram974.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram970_right = true :=
  Tree.checkToFrom_split_eq box36647_13_gram974_run box36647_13_gram974_left_eq box36647_13_gram974_right_eq box36647_13_gram975_checked box36647_13_gram976_checked

def box36647_13_gram970 : Tree 11 := .split 0 0x0 4 6 (-125969007956764) box36647_13_gram971 box36647_13_gram974
private theorem box36647_13_gram970_checked : box36647_13_gram970.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram969_left = true :=
  Tree.checkToFrom_split_eq box36647_13_gram970_run box36647_13_gram970_left_eq box36647_13_gram970_right_eq box36647_13_gram971_checked box36647_13_gram974_checked

private def box36647_13_gram977_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram969_right.bind (run row36647Orientation.signs 3 0x91549564a451))).map Grid.toRows)
private def box36647_13_gram977_run0 : Option (Grid 11) := box36647_13_gram977_run0Rows.map Grid.ofRows
private theorem box36647_13_gram977_run0_eq : (box36647_13_gram969_right.bind (run row36647Orientation.signs 3 0x91549564a451)) = box36647_13_gram977_run0 := by decide +kernel

private theorem box36647_13_gram977_run : box36647_13_gram969_right.bind (run row36647Orientation.signs 3 0x91549564a451) = box36647_13_gram977_run0 :=
  box36647_13_gram977_run0_eq

private def box36647_13_gram977_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram977_run0 0 0 4 6 (-125969007956764) false).map Grid.toRows)
private def box36647_13_gram977_left : Option (Grid 11) := box36647_13_gram977_leftRows.map Grid.ofRows
private theorem box36647_13_gram977_left_eq : splitChild? row36647Orientation.signs box36647_13_gram977_run0 0 0 4 6 (-125969007956764) false = box36647_13_gram977_left := by decide +kernel

private def box36647_13_gram977_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram977_run0 0 0 4 6 (-125969007956764) true).map Grid.toRows)
private def box36647_13_gram977_right : Option (Grid 11) := box36647_13_gram977_rightRows.map Grid.ofRows
private theorem box36647_13_gram977_right_eq : splitChild? row36647Orientation.signs box36647_13_gram977_run0 0 0 4 6 (-125969007956764) true = box36647_13_gram977_right := by decide +kernel

private def box36647_13_gram978_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram977_left.bind (run row36647Orientation.signs 8 0x4296926492a1429692a4a264a452425121a9429692a1a96121a991646152a96121a9618481a9a96161849164615281a921a9a96161949154615221a9a964986495648654))).map Grid.toRows)
private def box36647_13_gram978_run0 : Option (Grid 11) := box36647_13_gram978_run0Rows.map Grid.ofRows
private theorem box36647_13_gram978_run0_eq : (box36647_13_gram977_left.bind (run row36647Orientation.signs 8 0x4296926492a1429692a4a264a452425121a9429692a1a96121a991646152a96121a9618481a9a96161849164615281a921a9a96161949154615221a9a964986495648654)) = box36647_13_gram978_run0 := by decide +kernel

private def box36647_13_gram978_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram978_run0.bind (run row36647Orientation.signs 8 0x4296926492a1429692a4a264a452425121a9429692a1a96121a991646152a96121a9618481a9a96161849164615281a921a9a961))).map Grid.toRows)
private def box36647_13_gram978_run8 : Option (Grid 11) := box36647_13_gram978_run8Rows.map Grid.ofRows
private theorem box36647_13_gram978_run8_eq : (box36647_13_gram978_run0.bind (run row36647Orientation.signs 8 0x4296926492a1429692a4a264a452425121a9429692a1a96121a991646152a96121a9618481a9a96161849164615281a921a9a961)) = box36647_13_gram978_run8 := by decide +kernel

private def box36647_13_gram978_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram978_run8.bind (run row36647Orientation.signs 8 0x4296926492a1429692a4a264a452425121a9429692a1a96121a991646152a96121a96184))).map Grid.toRows)
private def box36647_13_gram978_run16 : Option (Grid 11) := box36647_13_gram978_run16Rows.map Grid.ofRows
private theorem box36647_13_gram978_run16_eq : (box36647_13_gram978_run8.bind (run row36647Orientation.signs 8 0x4296926492a1429692a4a264a452425121a9429692a1a96121a991646152a96121a96184)) = box36647_13_gram978_run16 := by decide +kernel

private def box36647_13_gram978_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram978_run16.bind (run row36647Orientation.signs 8 0x4296926492a1429692a4a264a452425121a94296))).map Grid.toRows)
private def box36647_13_gram978_run24 : Option (Grid 11) := box36647_13_gram978_run24Rows.map Grid.ofRows
private theorem box36647_13_gram978_run24_eq : (box36647_13_gram978_run16.bind (run row36647Orientation.signs 8 0x4296926492a1429692a4a264a452425121a94296)) = box36647_13_gram978_run24 := by decide +kernel

private def box36647_13_gram978_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram978_run24.bind (run row36647Orientation.signs 2 0x42969264))).map Grid.toRows)
private def box36647_13_gram978_run32 : Option (Grid 11) := box36647_13_gram978_run32Rows.map Grid.ofRows
private theorem box36647_13_gram978_run32_eq : (box36647_13_gram978_run24.bind (run row36647Orientation.signs 2 0x42969264)) = box36647_13_gram978_run32 := by decide +kernel

private theorem box36647_13_gram978_run : box36647_13_gram977_left.bind (run row36647Orientation.signs 34 0x4296926492a1429692a4a264a452425121a9429692a1a96121a991646152a96121a9618481a9a96161849164615281a921a9a96161949154615221a9a964986495648654) = box36647_13_gram978_run32 :=
  run_from_eq row36647Orientation.signs 8 26 0x4296926492a1429692a4a264a452425121a9429692a1a96121a991646152a96121a9618481a9a96161849164615281a921a9a96161949154615221a9a964986495648654 box36647_13_gram978_run0_eq (run_from_eq row36647Orientation.signs 8 18 0x4296926492a1429692a4a264a452425121a9429692a1a96121a991646152a96121a9618481a9a96161849164615281a921a9a961 box36647_13_gram978_run8_eq (run_from_eq row36647Orientation.signs 8 10 0x4296926492a1429692a4a264a452425121a9429692a1a96121a991646152a96121a96184 box36647_13_gram978_run16_eq (run_from_eq row36647Orientation.signs 8 2 0x4296926492a1429692a4a264a452425121a94296 box36647_13_gram978_run24_eq (box36647_13_gram978_run32_eq))))

def box36647_13_gram978 : Tree 11 := .close 34 0x4296926492a1429692a4a264a452425121a9429692a1a96121a991646152a96121a9618481a9a96161849164615281a921a9a96161949154615221a9a964986495648654
private theorem box36647_13_gram978_checked : box36647_13_gram978.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram977_left = true :=
  Tree.checkToFrom_close_eq box36647_13_gram978_run (by decide +kernel)

private def box36647_13_gram979_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram977_right.bind (run row36647Orientation.signs 8 0xa164a492a4626152a961425121a9a264425121a9619491649154615221a942a66194a9649564))).map Grid.toRows)
private def box36647_13_gram979_run0 : Option (Grid 11) := box36647_13_gram979_run0Rows.map Grid.ofRows
private theorem box36647_13_gram979_run0_eq : (box36647_13_gram977_right.bind (run row36647Orientation.signs 8 0xa164a492a4626152a961425121a9a264425121a9619491649154615221a942a66194a9649564)) = box36647_13_gram979_run0 := by decide +kernel

private def box36647_13_gram979_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram979_run0.bind (run row36647Orientation.signs 8 0xa164a492a4626152a961425121a9a264425121a96194))).map Grid.toRows)
private def box36647_13_gram979_run8 : Option (Grid 11) := box36647_13_gram979_run8Rows.map Grid.ofRows
private theorem box36647_13_gram979_run8_eq : (box36647_13_gram979_run0.bind (run row36647Orientation.signs 8 0xa164a492a4626152a961425121a9a264425121a96194)) = box36647_13_gram979_run8 := by decide +kernel

private def box36647_13_gram979_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram979_run8.bind (run row36647Orientation.signs 3 0xa164a492a462))).map Grid.toRows)
private def box36647_13_gram979_run16 : Option (Grid 11) := box36647_13_gram979_run16Rows.map Grid.ofRows
private theorem box36647_13_gram979_run16_eq : (box36647_13_gram979_run8.bind (run row36647Orientation.signs 3 0xa164a492a462)) = box36647_13_gram979_run16 := by decide +kernel

private theorem box36647_13_gram979_run : box36647_13_gram977_right.bind (run row36647Orientation.signs 19 0xa164a492a4626152a961425121a9a264425121a9619491649154615221a942a66194a9649564) = box36647_13_gram979_run16 :=
  run_from_eq row36647Orientation.signs 8 11 0xa164a492a4626152a961425121a9a264425121a9619491649154615221a942a66194a9649564 box36647_13_gram979_run0_eq (run_from_eq row36647Orientation.signs 8 3 0xa164a492a4626152a961425121a9a264425121a96194 box36647_13_gram979_run8_eq (box36647_13_gram979_run16_eq))

def box36647_13_gram979 : Tree 11 := .close 19 0xa164a492a4626152a961425121a9a264425121a9619491649154615221a942a66194a9649564
private theorem box36647_13_gram979_checked : box36647_13_gram979.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram977_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram979_run (by decide +kernel)

def box36647_13_gram977 : Tree 11 := .split 3 0x91549564a451 4 6 (-125969007956764) box36647_13_gram978 box36647_13_gram979
private theorem box36647_13_gram977_checked : box36647_13_gram977.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram969_right = true :=
  Tree.checkToFrom_split_eq box36647_13_gram977_run box36647_13_gram977_left_eq box36647_13_gram977_right_eq box36647_13_gram978_checked box36647_13_gram979_checked

def box36647_13_gram969 : Tree 11 := .split 0 0x0 4 5 (125969007956762) box36647_13_gram970 box36647_13_gram977
theorem box36647_13_gram969_checked : box36647_13_gram969.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram945_right = true :=
  Tree.checkToFrom_split_eq box36647_13_gram969_run box36647_13_gram969_left_eq box36647_13_gram969_right_eq box36647_13_gram970_checked box36647_13_gram977_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
