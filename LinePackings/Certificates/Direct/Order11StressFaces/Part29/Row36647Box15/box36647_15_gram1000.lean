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
private theorem box36647_15_gram1000_run : box36647_15_gram844_right.bind (run row36647Orientation.signs 0 0x0) = box36647_15_gram844_right :=
  run_from_zero row36647Orientation.signs 0 box36647_15_gram844_right

private def box36647_15_gram1000_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram844_right 0 0 5 6 (151981013213558) false).map Grid.toRows)
private def box36647_15_gram1000_left : Option (Grid 11) := box36647_15_gram1000_leftRows.map Grid.ofRows
private theorem box36647_15_gram1000_left_eq : splitChild? row36647Orientation.signs box36647_15_gram844_right 0 0 5 6 (151981013213558) false = box36647_15_gram1000_left := by decide +kernel

private def box36647_15_gram1000_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram844_right 0 0 5 6 (151981013213558) true).map Grid.toRows)
private def box36647_15_gram1000_right : Option (Grid 11) := box36647_15_gram1000_rightRows.map Grid.ofRows
private theorem box36647_15_gram1000_right_eq : splitChild? row36647Orientation.signs box36647_15_gram844_right 0 0 5 6 (151981013213558) true = box36647_15_gram1000_right := by decide +kernel

private def box36647_15_gram1001_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1000_left.bind (run row36647Orientation.signs 1 0xa265))).map Grid.toRows)
private def box36647_15_gram1001_run0 : Option (Grid 11) := box36647_15_gram1001_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1001_run0_eq : (box36647_15_gram1000_left.bind (run row36647Orientation.signs 1 0xa265)) = box36647_15_gram1001_run0 := by decide +kernel

private theorem box36647_15_gram1001_run : box36647_15_gram1000_left.bind (run row36647Orientation.signs 1 0xa265) = box36647_15_gram1001_run0 :=
  box36647_15_gram1001_run0_eq

private def box36647_15_gram1001_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1001_run0 0 0 4 5 (78309170554478) false).map Grid.toRows)
private def box36647_15_gram1001_left : Option (Grid 11) := box36647_15_gram1001_leftRows.map Grid.ofRows
private theorem box36647_15_gram1001_left_eq : splitChild? row36647Orientation.signs box36647_15_gram1001_run0 0 0 4 5 (78309170554478) false = box36647_15_gram1001_left := by decide +kernel

private def box36647_15_gram1001_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1001_run0 0 0 4 5 (78309170554478) true).map Grid.toRows)
private def box36647_15_gram1001_right : Option (Grid 11) := box36647_15_gram1001_rightRows.map Grid.ofRows
private theorem box36647_15_gram1001_right_eq : splitChild? row36647Orientation.signs box36647_15_gram1001_run0 0 0 4 5 (78309170554478) true = box36647_15_gram1001_right := by decide +kernel

private theorem box36647_15_gram1002_run : box36647_15_gram1001_left.bind (run row36647Orientation.signs 0 0x0) = box36647_15_gram1001_left :=
  run_from_zero row36647Orientation.signs 0 box36647_15_gram1001_left

private def box36647_15_gram1002_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1001_left 0 0 4 6 (-127423732327198) false).map Grid.toRows)
private def box36647_15_gram1002_left : Option (Grid 11) := box36647_15_gram1002_leftRows.map Grid.ofRows
private theorem box36647_15_gram1002_left_eq : splitChild? row36647Orientation.signs box36647_15_gram1001_left 0 0 4 6 (-127423732327198) false = box36647_15_gram1002_left := by decide +kernel

private def box36647_15_gram1002_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1001_left 0 0 4 6 (-127423732327198) true).map Grid.toRows)
private def box36647_15_gram1002_right : Option (Grid 11) := box36647_15_gram1002_rightRows.map Grid.ofRows
private theorem box36647_15_gram1002_right_eq : splitChild? row36647Orientation.signs box36647_15_gram1001_left 0 0 4 6 (-127423732327198) true = box36647_15_gram1002_right := by decide +kernel

private def box36647_15_gram1003_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1002_left.bind (run row36647Orientation.signs 4 0x6194915442a69564))).map Grid.toRows)
private def box36647_15_gram1003_run0 : Option (Grid 11) := box36647_15_gram1003_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1003_run0_eq : (box36647_15_gram1002_left.bind (run row36647Orientation.signs 4 0x6194915442a69564)) = box36647_15_gram1003_run0 := by decide +kernel

private theorem box36647_15_gram1003_run : box36647_15_gram1002_left.bind (run row36647Orientation.signs 4 0x6194915442a69564) = box36647_15_gram1003_run0 :=
  box36647_15_gram1003_run0_eq

private def box36647_15_gram1003_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1003_run0 0 0 5 6 (127423732327198) false).map Grid.toRows)
private def box36647_15_gram1003_left : Option (Grid 11) := box36647_15_gram1003_leftRows.map Grid.ofRows
private theorem box36647_15_gram1003_left_eq : splitChild? row36647Orientation.signs box36647_15_gram1003_run0 0 0 5 6 (127423732327198) false = box36647_15_gram1003_left := by decide +kernel

private def box36647_15_gram1003_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1003_run0 0 0 5 6 (127423732327198) true).map Grid.toRows)
private def box36647_15_gram1003_right : Option (Grid 11) := box36647_15_gram1003_rightRows.map Grid.ofRows
private theorem box36647_15_gram1003_right_eq : splitChild? row36647Orientation.signs box36647_15_gram1003_run0 0 0 5 6 (127423732327198) true = box36647_15_gram1003_right := by decide +kernel

private def box36647_15_gram1004_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1003_left.bind (run row36647Orientation.signs 6 0x6542425121a6a26542656152))).map Grid.toRows)
private def box36647_15_gram1004_run0 : Option (Grid 11) := box36647_15_gram1004_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1004_run0_eq : (box36647_15_gram1003_left.bind (run row36647Orientation.signs 6 0x6542425121a6a26542656152)) = box36647_15_gram1004_run0 := by decide +kernel

private theorem box36647_15_gram1004_run : box36647_15_gram1003_left.bind (run row36647Orientation.signs 6 0x6542425121a6a26542656152) = box36647_15_gram1004_run0 :=
  box36647_15_gram1004_run0_eq

def box36647_15_gram1004 : Tree 11 := .close 6 0x6542425121a6a26542656152
private theorem box36647_15_gram1004_checked : box36647_15_gram1004.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1003_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram1004_run (by decide +kernel)

private def box36647_15_gram1005_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1003_right.bind (run row36647Orientation.signs 8 0x526454626452425121a6426561949154615242a621a5a2659564))).map Grid.toRows)
private def box36647_15_gram1005_run0 : Option (Grid 11) := box36647_15_gram1005_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1005_run0_eq : (box36647_15_gram1003_right.bind (run row36647Orientation.signs 8 0x526454626452425121a6426561949154615242a621a5a2659564)) = box36647_15_gram1005_run0 := by decide +kernel

private def box36647_15_gram1005_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1005_run0.bind (run row36647Orientation.signs 5 0x526454626452425121a6))).map Grid.toRows)
private def box36647_15_gram1005_run8 : Option (Grid 11) := box36647_15_gram1005_run8Rows.map Grid.ofRows
private theorem box36647_15_gram1005_run8_eq : (box36647_15_gram1005_run0.bind (run row36647Orientation.signs 5 0x526454626452425121a6)) = box36647_15_gram1005_run8 := by decide +kernel

private theorem box36647_15_gram1005_run : box36647_15_gram1003_right.bind (run row36647Orientation.signs 13 0x526454626452425121a6426561949154615242a621a5a2659564) = box36647_15_gram1005_run8 :=
  run_from_eq row36647Orientation.signs 8 5 0x526454626452425121a6426561949154615242a621a5a2659564 box36647_15_gram1005_run0_eq (box36647_15_gram1005_run8_eq)

def box36647_15_gram1005 : Tree 11 := .close 13 0x526454626452425121a6426561949154615242a621a5a2659564
private theorem box36647_15_gram1005_checked : box36647_15_gram1005.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1003_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram1005_run (by decide +kernel)

def box36647_15_gram1003 : Tree 11 := .split 4 0x6194915442a69564 5 6 (127423732327198) box36647_15_gram1004 box36647_15_gram1005
private theorem box36647_15_gram1003_checked : box36647_15_gram1003.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1002_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram1003_run box36647_15_gram1003_left_eq box36647_15_gram1003_right_eq box36647_15_gram1004_checked box36647_15_gram1005_checked

private def box36647_15_gram1006_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1002_right.bind (run row36647Orientation.signs 3 0x915442a69564))).map Grid.toRows)
private def box36647_15_gram1006_run0 : Option (Grid 11) := box36647_15_gram1006_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1006_run0_eq : (box36647_15_gram1002_right.bind (run row36647Orientation.signs 3 0x915442a69564)) = box36647_15_gram1006_run0 := by decide +kernel

private theorem box36647_15_gram1006_run : box36647_15_gram1002_right.bind (run row36647Orientation.signs 3 0x915442a69564) = box36647_15_gram1006_run0 :=
  box36647_15_gram1006_run0_eq

private def box36647_15_gram1006_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1006_run0 0 0 5 6 (127423732327198) false).map Grid.toRows)
private def box36647_15_gram1006_left : Option (Grid 11) := box36647_15_gram1006_leftRows.map Grid.ofRows
private theorem box36647_15_gram1006_left_eq : splitChild? row36647Orientation.signs box36647_15_gram1006_run0 0 0 5 6 (127423732327198) false = box36647_15_gram1006_left := by decide +kernel

private def box36647_15_gram1006_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1006_run0 0 0 5 6 (127423732327198) true).map Grid.toRows)
private def box36647_15_gram1006_right : Option (Grid 11) := box36647_15_gram1006_rightRows.map Grid.ofRows
private theorem box36647_15_gram1006_right_eq : splitChild? row36647Orientation.signs box36647_15_gram1006_run0 0 0 5 6 (127423732327198) true = box36647_15_gram1006_right := by decide +kernel

private def box36647_15_gram1007_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1006_left.bind (run row36647Orientation.signs 6 0x425121a6a265426561946152))).map Grid.toRows)
private def box36647_15_gram1007_run0 : Option (Grid 11) := box36647_15_gram1007_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1007_run0_eq : (box36647_15_gram1006_left.bind (run row36647Orientation.signs 6 0x425121a6a265426561946152)) = box36647_15_gram1007_run0 := by decide +kernel

private theorem box36647_15_gram1007_run : box36647_15_gram1006_left.bind (run row36647Orientation.signs 6 0x425121a6a265426561946152) = box36647_15_gram1007_run0 :=
  box36647_15_gram1007_run0_eq

def box36647_15_gram1007 : Tree 11 := .close 6 0x425121a6a265426561946152
private theorem box36647_15_gram1007_checked : box36647_15_gram1007.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1006_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram1007_run (by decide +kernel)

private def box36647_15_gram1008_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1006_right.bind (run row36647Orientation.signs 6 0x425121a6a265426561946152))).map Grid.toRows)
private def box36647_15_gram1008_run0 : Option (Grid 11) := box36647_15_gram1008_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1008_run0_eq : (box36647_15_gram1006_right.bind (run row36647Orientation.signs 6 0x425121a6a265426561946152)) = box36647_15_gram1008_run0 := by decide +kernel

private theorem box36647_15_gram1008_run : box36647_15_gram1006_right.bind (run row36647Orientation.signs 6 0x425121a6a265426561946152) = box36647_15_gram1008_run0 :=
  box36647_15_gram1008_run0_eq

def box36647_15_gram1008 : Tree 11 := .close 6 0x425121a6a265426561946152
private theorem box36647_15_gram1008_checked : box36647_15_gram1008.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1006_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram1008_run (by decide +kernel)

def box36647_15_gram1006 : Tree 11 := .split 3 0x915442a69564 5 6 (127423732327198) box36647_15_gram1007 box36647_15_gram1008
private theorem box36647_15_gram1006_checked : box36647_15_gram1006.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1002_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram1006_run box36647_15_gram1006_left_eq box36647_15_gram1006_right_eq box36647_15_gram1007_checked box36647_15_gram1008_checked

def box36647_15_gram1002 : Tree 11 := .split 0 0x0 4 6 (-127423732327198) box36647_15_gram1003 box36647_15_gram1006
private theorem box36647_15_gram1002_checked : box36647_15_gram1002.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1001_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram1002_run box36647_15_gram1002_left_eq box36647_15_gram1002_right_eq box36647_15_gram1003_checked box36647_15_gram1006_checked

private theorem box36647_15_gram1009_run : box36647_15_gram1001_right.bind (run row36647Orientation.signs 0 0x0) = box36647_15_gram1001_right :=
  run_from_zero row36647Orientation.signs 0 box36647_15_gram1001_right

private def box36647_15_gram1009_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1001_right 0 0 4 6 (-127423732327198) false).map Grid.toRows)
private def box36647_15_gram1009_left : Option (Grid 11) := box36647_15_gram1009_leftRows.map Grid.ofRows
private theorem box36647_15_gram1009_left_eq : splitChild? row36647Orientation.signs box36647_15_gram1001_right 0 0 4 6 (-127423732327198) false = box36647_15_gram1009_left := by decide +kernel

private def box36647_15_gram1009_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1001_right 0 0 4 6 (-127423732327198) true).map Grid.toRows)
private def box36647_15_gram1009_right : Option (Grid 11) := box36647_15_gram1009_rightRows.map Grid.ofRows
private theorem box36647_15_gram1009_right_eq : splitChild? row36647Orientation.signs box36647_15_gram1001_right 0 0 4 6 (-127423732327198) true = box36647_15_gram1009_right := by decide +kernel

private theorem box36647_15_gram1010_run : box36647_15_gram1009_left.bind (run row36647Orientation.signs 0 0x0) = box36647_15_gram1009_left :=
  run_from_zero row36647Orientation.signs 0 box36647_15_gram1009_left

private def box36647_15_gram1010_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1009_left 0 0 5 6 (127423732327198) false).map Grid.toRows)
private def box36647_15_gram1010_left : Option (Grid 11) := box36647_15_gram1010_leftRows.map Grid.ofRows
private theorem box36647_15_gram1010_left_eq : splitChild? row36647Orientation.signs box36647_15_gram1009_left 0 0 5 6 (127423732327198) false = box36647_15_gram1010_left := by decide +kernel

private def box36647_15_gram1010_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1009_left 0 0 5 6 (127423732327198) true).map Grid.toRows)
private def box36647_15_gram1010_right : Option (Grid 11) := box36647_15_gram1010_rightRows.map Grid.ofRows
private theorem box36647_15_gram1010_right_eq : splitChild? row36647Orientation.signs box36647_15_gram1009_left 0 0 5 6 (127423732327198) true = box36647_15_gram1010_right := by decide +kernel

private def box36647_15_gram1011_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1010_left.bind (run row36647Orientation.signs 8 0x6542425142a621a661949154a465a26595646152))).map Grid.toRows)
private def box36647_15_gram1011_run0 : Option (Grid 11) := box36647_15_gram1011_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1011_run0_eq : (box36647_15_gram1010_left.bind (run row36647Orientation.signs 8 0x6542425142a621a661949154a465a26595646152)) = box36647_15_gram1011_run0 := by decide +kernel

private def box36647_15_gram1011_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1011_run0.bind (run row36647Orientation.signs 2 0x65424251))).map Grid.toRows)
private def box36647_15_gram1011_run8 : Option (Grid 11) := box36647_15_gram1011_run8Rows.map Grid.ofRows
private theorem box36647_15_gram1011_run8_eq : (box36647_15_gram1011_run0.bind (run row36647Orientation.signs 2 0x65424251)) = box36647_15_gram1011_run8 := by decide +kernel

private theorem box36647_15_gram1011_run : box36647_15_gram1010_left.bind (run row36647Orientation.signs 10 0x6542425142a621a661949154a465a26595646152) = box36647_15_gram1011_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x6542425142a621a661949154a465a26595646152 box36647_15_gram1011_run0_eq (box36647_15_gram1011_run8_eq)

def box36647_15_gram1011 : Tree 11 := .close 10 0x6542425142a621a661949154a465a26595646152
private theorem box36647_15_gram1011_checked : box36647_15_gram1011.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1010_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram1011_run (by decide +kernel)

private def box36647_15_gram1012_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1010_right.bind (run row36647Orientation.signs 6 0x42a6927621a5a26595647652))).map Grid.toRows)
private def box36647_15_gram1012_run0 : Option (Grid 11) := box36647_15_gram1012_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1012_run0_eq : (box36647_15_gram1010_right.bind (run row36647Orientation.signs 6 0x42a6927621a5a26595647652)) = box36647_15_gram1012_run0 := by decide +kernel

private theorem box36647_15_gram1012_run : box36647_15_gram1010_right.bind (run row36647Orientation.signs 6 0x42a6927621a5a26595647652) = box36647_15_gram1012_run0 :=
  box36647_15_gram1012_run0_eq

private def box36647_15_gram1012_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1012_run0 0 0 4 5 (90587810997658) false).map Grid.toRows)
private def box36647_15_gram1012_left : Option (Grid 11) := box36647_15_gram1012_leftRows.map Grid.ofRows
private theorem box36647_15_gram1012_left_eq : splitChild? row36647Orientation.signs box36647_15_gram1012_run0 0 0 4 5 (90587810997658) false = box36647_15_gram1012_left := by decide +kernel

private def box36647_15_gram1012_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1012_run0 0 0 4 5 (90587810997658) true).map Grid.toRows)
private def box36647_15_gram1012_right : Option (Grid 11) := box36647_15_gram1012_rightRows.map Grid.ofRows
private theorem box36647_15_gram1012_right_eq : splitChild? row36647Orientation.signs box36647_15_gram1012_run0 0 0 4 5 (90587810997658) true = box36647_15_gram1012_right := by decide +kernel

private def box36647_15_gram1013_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1012_left.bind (run row36647Orientation.signs 4 0x5264645242514265))).map Grid.toRows)
private def box36647_15_gram1013_run0 : Option (Grid 11) := box36647_15_gram1013_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1013_run0_eq : (box36647_15_gram1012_left.bind (run row36647Orientation.signs 4 0x5264645242514265)) = box36647_15_gram1013_run0 := by decide +kernel

private theorem box36647_15_gram1013_run : box36647_15_gram1012_left.bind (run row36647Orientation.signs 4 0x5264645242514265) = box36647_15_gram1013_run0 :=
  box36647_15_gram1013_run0_eq

def box36647_15_gram1013 : Tree 11 := .close 4 0x5264645242514265
private theorem box36647_15_gram1013_checked : box36647_15_gram1013.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1012_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram1013_run (by decide +kernel)

private def box36647_15_gram1014_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1012_right.bind (run row36647Orientation.signs 8 0x4296927692a4a964a264a462765264526542425121a942a6a465a9649154a4524251))).map Grid.toRows)
private def box36647_15_gram1014_run0 : Option (Grid 11) := box36647_15_gram1014_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1014_run0_eq : (box36647_15_gram1012_right.bind (run row36647Orientation.signs 8 0x4296927692a4a964a264a462765264526542425121a942a6a465a9649154a4524251)) = box36647_15_gram1014_run0 := by decide +kernel

private def box36647_15_gram1014_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1014_run0.bind (run row36647Orientation.signs 8 0x4296927692a4a964a264a462765264526542))).map Grid.toRows)
private def box36647_15_gram1014_run8 : Option (Grid 11) := box36647_15_gram1014_run8Rows.map Grid.ofRows
private theorem box36647_15_gram1014_run8_eq : (box36647_15_gram1014_run0.bind (run row36647Orientation.signs 8 0x4296927692a4a964a264a462765264526542)) = box36647_15_gram1014_run8 := by decide +kernel

private def box36647_15_gram1014_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1014_run8.bind (run row36647Orientation.signs 1 0x4296))).map Grid.toRows)
private def box36647_15_gram1014_run16 : Option (Grid 11) := box36647_15_gram1014_run16Rows.map Grid.ofRows
private theorem box36647_15_gram1014_run16_eq : (box36647_15_gram1014_run8.bind (run row36647Orientation.signs 1 0x4296)) = box36647_15_gram1014_run16 := by decide +kernel

private theorem box36647_15_gram1014_run : box36647_15_gram1012_right.bind (run row36647Orientation.signs 17 0x4296927692a4a964a264a462765264526542425121a942a6a465a9649154a4524251) = box36647_15_gram1014_run16 :=
  run_from_eq row36647Orientation.signs 8 9 0x4296927692a4a964a264a462765264526542425121a942a6a465a9649154a4524251 box36647_15_gram1014_run0_eq (run_from_eq row36647Orientation.signs 8 1 0x4296927692a4a964a264a462765264526542 box36647_15_gram1014_run8_eq (box36647_15_gram1014_run16_eq))

def box36647_15_gram1014 : Tree 11 := .close 17 0x4296927692a4a964a264a462765264526542425121a942a6a465a9649154a4524251
private theorem box36647_15_gram1014_checked : box36647_15_gram1014.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1012_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram1014_run (by decide +kernel)

def box36647_15_gram1012 : Tree 11 := .split 6 0x42a6927621a5a26595647652 4 5 (90587810997658) box36647_15_gram1013 box36647_15_gram1014
private theorem box36647_15_gram1012_checked : box36647_15_gram1012.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1010_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram1012_run box36647_15_gram1012_left_eq box36647_15_gram1012_right_eq box36647_15_gram1013_checked box36647_15_gram1014_checked

def box36647_15_gram1010 : Tree 11 := .split 0 0x0 5 6 (127423732327198) box36647_15_gram1011 box36647_15_gram1012
private theorem box36647_15_gram1010_checked : box36647_15_gram1010.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1009_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram1010_run box36647_15_gram1010_left_eq box36647_15_gram1010_right_eq box36647_15_gram1011_checked box36647_15_gram1012_checked

private def box36647_15_gram1015_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1009_right.bind (run row36647Orientation.signs 4 0x6194915442a69564))).map Grid.toRows)
private def box36647_15_gram1015_run0 : Option (Grid 11) := box36647_15_gram1015_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1015_run0_eq : (box36647_15_gram1009_right.bind (run row36647Orientation.signs 4 0x6194915442a69564)) = box36647_15_gram1015_run0 := by decide +kernel

private theorem box36647_15_gram1015_run : box36647_15_gram1009_right.bind (run row36647Orientation.signs 4 0x6194915442a69564) = box36647_15_gram1015_run0 :=
  box36647_15_gram1015_run0_eq

private def box36647_15_gram1015_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1015_run0 0 0 5 6 (127423732327198) false).map Grid.toRows)
private def box36647_15_gram1015_left : Option (Grid 11) := box36647_15_gram1015_leftRows.map Grid.ofRows
private theorem box36647_15_gram1015_left_eq : splitChild? row36647Orientation.signs box36647_15_gram1015_run0 0 0 5 6 (127423732327198) false = box36647_15_gram1015_left := by decide +kernel

private def box36647_15_gram1015_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1015_run0 0 0 5 6 (127423732327198) true).map Grid.toRows)
private def box36647_15_gram1015_right : Option (Grid 11) := box36647_15_gram1015_rightRows.map Grid.ofRows
private theorem box36647_15_gram1015_right_eq : splitChild? row36647Orientation.signs box36647_15_gram1015_run0 0 0 5 6 (127423732327198) true = box36647_15_gram1015_right := by decide +kernel

private def box36647_15_gram1016_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1015_left.bind (run row36647Orientation.signs 5 0x425121a6a26542656152))).map Grid.toRows)
private def box36647_15_gram1016_run0 : Option (Grid 11) := box36647_15_gram1016_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1016_run0_eq : (box36647_15_gram1015_left.bind (run row36647Orientation.signs 5 0x425121a6a26542656152)) = box36647_15_gram1016_run0 := by decide +kernel

private theorem box36647_15_gram1016_run : box36647_15_gram1015_left.bind (run row36647Orientation.signs 5 0x425121a6a26542656152) = box36647_15_gram1016_run0 :=
  box36647_15_gram1016_run0_eq

def box36647_15_gram1016 : Tree 11 := .close 5 0x425121a6a26542656152
private theorem box36647_15_gram1016_checked : box36647_15_gram1016.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1015_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram1016_run (by decide +kernel)

private def box36647_15_gram1017_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1015_right.bind (run row36647Orientation.signs 5 0x6542425121a5a2654265))).map Grid.toRows)
private def box36647_15_gram1017_run0 : Option (Grid 11) := box36647_15_gram1017_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1017_run0_eq : (box36647_15_gram1015_right.bind (run row36647Orientation.signs 5 0x6542425121a5a2654265)) = box36647_15_gram1017_run0 := by decide +kernel

private theorem box36647_15_gram1017_run : box36647_15_gram1015_right.bind (run row36647Orientation.signs 5 0x6542425121a5a2654265) = box36647_15_gram1017_run0 :=
  box36647_15_gram1017_run0_eq

def box36647_15_gram1017 : Tree 11 := .close 5 0x6542425121a5a2654265
private theorem box36647_15_gram1017_checked : box36647_15_gram1017.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1015_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram1017_run (by decide +kernel)

def box36647_15_gram1015 : Tree 11 := .split 4 0x6194915442a69564 5 6 (127423732327198) box36647_15_gram1016 box36647_15_gram1017
private theorem box36647_15_gram1015_checked : box36647_15_gram1015.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1009_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram1015_run box36647_15_gram1015_left_eq box36647_15_gram1015_right_eq box36647_15_gram1016_checked box36647_15_gram1017_checked

def box36647_15_gram1009 : Tree 11 := .split 0 0x0 4 6 (-127423732327198) box36647_15_gram1010 box36647_15_gram1015
private theorem box36647_15_gram1009_checked : box36647_15_gram1009.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1001_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram1009_run box36647_15_gram1009_left_eq box36647_15_gram1009_right_eq box36647_15_gram1010_checked box36647_15_gram1015_checked

def box36647_15_gram1001 : Tree 11 := .split 1 0xa265 4 5 (78309170554478) box36647_15_gram1002 box36647_15_gram1009
private theorem box36647_15_gram1001_checked : box36647_15_gram1001.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1000_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram1001_run box36647_15_gram1001_left_eq box36647_15_gram1001_right_eq box36647_15_gram1002_checked box36647_15_gram1009_checked

private def box36647_15_gram1018_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1000_right.bind (run row36647Orientation.signs 4 0x927621a5a2657652))).map Grid.toRows)
private def box36647_15_gram1018_run0 : Option (Grid 11) := box36647_15_gram1018_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1018_run0_eq : (box36647_15_gram1000_right.bind (run row36647Orientation.signs 4 0x927621a5a2657652)) = box36647_15_gram1018_run0 := by decide +kernel

private theorem box36647_15_gram1018_run : box36647_15_gram1000_right.bind (run row36647Orientation.signs 4 0x927621a5a2657652) = box36647_15_gram1018_run0 :=
  box36647_15_gram1018_run0_eq

private def box36647_15_gram1018_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1018_run0 0 0 4 5 (78309170554478) false).map Grid.toRows)
private def box36647_15_gram1018_left : Option (Grid 11) := box36647_15_gram1018_leftRows.map Grid.ofRows
private theorem box36647_15_gram1018_left_eq : splitChild? row36647Orientation.signs box36647_15_gram1018_run0 0 0 4 5 (78309170554478) false = box36647_15_gram1018_left := by decide +kernel

private def box36647_15_gram1018_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1018_run0 0 0 4 5 (78309170554478) true).map Grid.toRows)
private def box36647_15_gram1018_right : Option (Grid 11) := box36647_15_gram1018_rightRows.map Grid.ofRows
private theorem box36647_15_gram1018_right_eq : splitChild? row36647Orientation.signs box36647_15_gram1018_run0 0 0 4 5 (78309170554478) true = box36647_15_gram1018_right := by decide +kernel

private def box36647_15_gram1019_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1018_left.bind (run row36647Orientation.signs 1 0x4251))).map Grid.toRows)
private def box36647_15_gram1019_run0 : Option (Grid 11) := box36647_15_gram1019_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1019_run0_eq : (box36647_15_gram1018_left.bind (run row36647Orientation.signs 1 0x4251)) = box36647_15_gram1019_run0 := by decide +kernel

private theorem box36647_15_gram1019_run : box36647_15_gram1018_left.bind (run row36647Orientation.signs 1 0x4251) = box36647_15_gram1019_run0 :=
  box36647_15_gram1019_run0_eq

private def box36647_15_gram1019_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1019_run0 0 0 4 6 (-127423732327198) false).map Grid.toRows)
private def box36647_15_gram1019_left : Option (Grid 11) := box36647_15_gram1019_leftRows.map Grid.ofRows
private theorem box36647_15_gram1019_left_eq : splitChild? row36647Orientation.signs box36647_15_gram1019_run0 0 0 4 6 (-127423732327198) false = box36647_15_gram1019_left := by decide +kernel

private def box36647_15_gram1019_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1019_run0 0 0 4 6 (-127423732327198) true).map Grid.toRows)
private def box36647_15_gram1019_right : Option (Grid 11) := box36647_15_gram1019_rightRows.map Grid.ofRows
private theorem box36647_15_gram1019_right_eq : splitChild? row36647Orientation.signs box36647_15_gram1019_run0 0 0 4 6 (-127423732327198) true = box36647_15_gram1019_right := by decide +kernel

private def box36647_15_gram1020_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1019_left.bind (run row36647Orientation.signs 1 0x9564))).map Grid.toRows)
private def box36647_15_gram1020_run0 : Option (Grid 11) := box36647_15_gram1020_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1020_run0_eq : (box36647_15_gram1019_left.bind (run row36647Orientation.signs 1 0x9564)) = box36647_15_gram1020_run0 := by decide +kernel

private theorem box36647_15_gram1020_run : box36647_15_gram1019_left.bind (run row36647Orientation.signs 1 0x9564) = box36647_15_gram1020_run0 :=
  box36647_15_gram1020_run0_eq

private def box36647_15_gram1020_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1020_run0 0 0 5 6 (176538294099918) false).map Grid.toRows)
private def box36647_15_gram1020_left : Option (Grid 11) := box36647_15_gram1020_leftRows.map Grid.ofRows
private theorem box36647_15_gram1020_left_eq : splitChild? row36647Orientation.signs box36647_15_gram1020_run0 0 0 5 6 (176538294099918) false = box36647_15_gram1020_left := by decide +kernel

private def box36647_15_gram1020_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1020_run0 0 0 5 6 (176538294099918) true).map Grid.toRows)
private def box36647_15_gram1020_right : Option (Grid 11) := box36647_15_gram1020_rightRows.map Grid.ofRows
private theorem box36647_15_gram1020_right_eq : splitChild? row36647Orientation.signs box36647_15_gram1020_run0 0 0 5 6 (176538294099918) true = box36647_15_gram1020_right := by decide +kernel

private def box36647_15_gram1021_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1020_left.bind (run row36647Orientation.signs 4 0x615242a621a5a265))).map Grid.toRows)
private def box36647_15_gram1021_run0 : Option (Grid 11) := box36647_15_gram1021_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1021_run0_eq : (box36647_15_gram1020_left.bind (run row36647Orientation.signs 4 0x615242a621a5a265)) = box36647_15_gram1021_run0 := by decide +kernel

private theorem box36647_15_gram1021_run : box36647_15_gram1020_left.bind (run row36647Orientation.signs 4 0x615242a621a5a265) = box36647_15_gram1021_run0 :=
  box36647_15_gram1021_run0_eq

private def box36647_15_gram1021_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1021_run0 0 0 4 5 (66030530111298) false).map Grid.toRows)
private def box36647_15_gram1021_left : Option (Grid 11) := box36647_15_gram1021_leftRows.map Grid.ofRows
private theorem box36647_15_gram1021_left_eq : splitChild? row36647Orientation.signs box36647_15_gram1021_run0 0 0 4 5 (66030530111298) false = box36647_15_gram1021_left := by decide +kernel

private def box36647_15_gram1021_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1021_run0 0 0 4 5 (66030530111298) true).map Grid.toRows)
private def box36647_15_gram1021_right : Option (Grid 11) := box36647_15_gram1021_rightRows.map Grid.ofRows
private theorem box36647_15_gram1021_right_eq : splitChild? row36647Orientation.signs box36647_15_gram1021_run0 0 0 4 5 (66030530111298) true = box36647_15_gram1021_right := by decide +kernel

private def box36647_15_gram1022_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1021_left.bind (run row36647Orientation.signs 6 0x526464524265425142a6a465))).map Grid.toRows)
private def box36647_15_gram1022_run0 : Option (Grid 11) := box36647_15_gram1022_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1022_run0_eq : (box36647_15_gram1021_left.bind (run row36647Orientation.signs 6 0x526464524265425142a6a465)) = box36647_15_gram1022_run0 := by decide +kernel

private theorem box36647_15_gram1022_run : box36647_15_gram1021_left.bind (run row36647Orientation.signs 6 0x526464524265425142a6a465) = box36647_15_gram1022_run0 :=
  box36647_15_gram1022_run0_eq

def box36647_15_gram1022 : Tree 11 := .close 6 0x526464524265425142a6a465
private theorem box36647_15_gram1022_checked : box36647_15_gram1022.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1021_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram1022_run (by decide +kernel)

private def box36647_15_gram1023_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1021_right.bind (run row36647Orientation.signs 8 0x52646452425121a9429692a1a9616194a9649154a452))).map Grid.toRows)
private def box36647_15_gram1023_run0 : Option (Grid 11) := box36647_15_gram1023_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1023_run0_eq : (box36647_15_gram1021_right.bind (run row36647Orientation.signs 8 0x52646452425121a9429692a1a9616194a9649154a452)) = box36647_15_gram1023_run0 := by decide +kernel

private def box36647_15_gram1023_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1023_run0.bind (run row36647Orientation.signs 3 0x526464524251))).map Grid.toRows)
private def box36647_15_gram1023_run8 : Option (Grid 11) := box36647_15_gram1023_run8Rows.map Grid.ofRows
private theorem box36647_15_gram1023_run8_eq : (box36647_15_gram1023_run0.bind (run row36647Orientation.signs 3 0x526464524251)) = box36647_15_gram1023_run8 := by decide +kernel

private theorem box36647_15_gram1023_run : box36647_15_gram1021_right.bind (run row36647Orientation.signs 11 0x52646452425121a9429692a1a9616194a9649154a452) = box36647_15_gram1023_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x52646452425121a9429692a1a9616194a9649154a452 box36647_15_gram1023_run0_eq (box36647_15_gram1023_run8_eq)

def box36647_15_gram1023 : Tree 11 := .close 11 0x52646452425121a9429692a1a9616194a9649154a452
private theorem box36647_15_gram1023_checked : box36647_15_gram1023.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1021_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram1023_run (by decide +kernel)

def box36647_15_gram1021 : Tree 11 := .split 4 0x615242a621a5a265 4 5 (66030530111298) box36647_15_gram1022 box36647_15_gram1023
private theorem box36647_15_gram1021_checked : box36647_15_gram1021.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1020_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram1021_run box36647_15_gram1021_left_eq box36647_15_gram1021_right_eq box36647_15_gram1022_checked box36647_15_gram1023_checked

private def box36647_15_gram1024_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1020_right.bind (run row36647Orientation.signs 8 0x425121a942969276a295a96492649154a45242969254427642514297749621a57465a26595647652))).map Grid.toRows)
private def box36647_15_gram1024_run0 : Option (Grid 11) := box36647_15_gram1024_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1024_run0_eq : (box36647_15_gram1020_right.bind (run row36647Orientation.signs 8 0x425121a942969276a295a96492649154a45242969254427642514297749621a57465a26595647652)) = box36647_15_gram1024_run0 := by decide +kernel

private def box36647_15_gram1024_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1024_run0.bind (run row36647Orientation.signs 8 0x425121a942969276a295a96492649154a452429692544276))).map Grid.toRows)
private def box36647_15_gram1024_run8 : Option (Grid 11) := box36647_15_gram1024_run8Rows.map Grid.ofRows
private theorem box36647_15_gram1024_run8_eq : (box36647_15_gram1024_run0.bind (run row36647Orientation.signs 8 0x425121a942969276a295a96492649154a452429692544276)) = box36647_15_gram1024_run8 := by decide +kernel

private def box36647_15_gram1024_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1024_run8.bind (run row36647Orientation.signs 4 0x425121a942969276))).map Grid.toRows)
private def box36647_15_gram1024_run16 : Option (Grid 11) := box36647_15_gram1024_run16Rows.map Grid.ofRows
private theorem box36647_15_gram1024_run16_eq : (box36647_15_gram1024_run8.bind (run row36647Orientation.signs 4 0x425121a942969276)) = box36647_15_gram1024_run16 := by decide +kernel

private theorem box36647_15_gram1024_run : box36647_15_gram1020_right.bind (run row36647Orientation.signs 20 0x425121a942969276a295a96492649154a45242969254427642514297749621a57465a26595647652) = box36647_15_gram1024_run16 :=
  run_from_eq row36647Orientation.signs 8 12 0x425121a942969276a295a96492649154a45242969254427642514297749621a57465a26595647652 box36647_15_gram1024_run0_eq (run_from_eq row36647Orientation.signs 8 4 0x425121a942969276a295a96492649154a452429692544276 box36647_15_gram1024_run8_eq (box36647_15_gram1024_run16_eq))

def box36647_15_gram1024 : Tree 11 := .close 20 0x425121a942969276a295a96492649154a45242969254427642514297749621a57465a26595647652
private theorem box36647_15_gram1024_checked : box36647_15_gram1024.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1020_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram1024_run (by decide +kernel)

def box36647_15_gram1020 : Tree 11 := .split 1 0x9564 5 6 (176538294099918) box36647_15_gram1021 box36647_15_gram1024
private theorem box36647_15_gram1020_checked : box36647_15_gram1020.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1019_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram1020_run box36647_15_gram1020_left_eq box36647_15_gram1020_right_eq box36647_15_gram1021_checked box36647_15_gram1024_checked

private def box36647_15_gram1025_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1019_right.bind (run row36647Orientation.signs 1 0x4296))).map Grid.toRows)
private def box36647_15_gram1025_run0 : Option (Grid 11) := box36647_15_gram1025_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1025_run0_eq : (box36647_15_gram1019_right.bind (run row36647Orientation.signs 1 0x4296)) = box36647_15_gram1025_run0 := by decide +kernel

private theorem box36647_15_gram1025_run : box36647_15_gram1019_right.bind (run row36647Orientation.signs 1 0x4296) = box36647_15_gram1025_run0 :=
  box36647_15_gram1025_run0_eq

private def box36647_15_gram1025_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1025_run0 0 0 5 6 (176538294099918) false).map Grid.toRows)
private def box36647_15_gram1025_left : Option (Grid 11) := box36647_15_gram1025_leftRows.map Grid.ofRows
private theorem box36647_15_gram1025_left_eq : splitChild? row36647Orientation.signs box36647_15_gram1025_run0 0 0 5 6 (176538294099918) false = box36647_15_gram1025_left := by decide +kernel

private def box36647_15_gram1025_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1025_run0 0 0 5 6 (176538294099918) true).map Grid.toRows)
private def box36647_15_gram1025_right : Option (Grid 11) := box36647_15_gram1025_rightRows.map Grid.ofRows
private theorem box36647_15_gram1025_right_eq : splitChild? row36647Orientation.signs box36647_15_gram1025_run0 0 0 5 6 (176538294099918) true = box36647_15_gram1025_right := by decide +kernel

private def box36647_15_gram1026_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1025_left.bind (run row36647Orientation.signs 8 0x526464526542425142a621a5a465a265))).map Grid.toRows)
private def box36647_15_gram1026_run0 : Option (Grid 11) := box36647_15_gram1026_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1026_run0_eq : (box36647_15_gram1025_left.bind (run row36647Orientation.signs 8 0x526464526542425142a621a5a465a265)) = box36647_15_gram1026_run0 := by decide +kernel

private theorem box36647_15_gram1026_run : box36647_15_gram1025_left.bind (run row36647Orientation.signs 8 0x526464526542425142a621a5a465a265) = box36647_15_gram1026_run0 :=
  box36647_15_gram1026_run0_eq

def box36647_15_gram1026 : Tree 11 := .close 8 0x526464526542425142a621a5a465a265
private theorem box36647_15_gram1026_checked : box36647_15_gram1026.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1025_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram1026_run (by decide +kernel)

private def box36647_15_gram1027_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1025_right.bind (run row36647Orientation.signs 8 0x62949264925464524251427621a5a265956474627652))).map Grid.toRows)
private def box36647_15_gram1027_run0 : Option (Grid 11) := box36647_15_gram1027_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1027_run0_eq : (box36647_15_gram1025_right.bind (run row36647Orientation.signs 8 0x62949264925464524251427621a5a265956474627652)) = box36647_15_gram1027_run0 := by decide +kernel

private def box36647_15_gram1027_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1027_run0.bind (run row36647Orientation.signs 3 0x629492649254))).map Grid.toRows)
private def box36647_15_gram1027_run8 : Option (Grid 11) := box36647_15_gram1027_run8Rows.map Grid.ofRows
private theorem box36647_15_gram1027_run8_eq : (box36647_15_gram1027_run0.bind (run row36647Orientation.signs 3 0x629492649254)) = box36647_15_gram1027_run8 := by decide +kernel

private theorem box36647_15_gram1027_run : box36647_15_gram1025_right.bind (run row36647Orientation.signs 11 0x62949264925464524251427621a5a265956474627652) = box36647_15_gram1027_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x62949264925464524251427621a5a265956474627652 box36647_15_gram1027_run0_eq (box36647_15_gram1027_run8_eq)

def box36647_15_gram1027 : Tree 11 := .close 11 0x62949264925464524251427621a5a265956474627652
private theorem box36647_15_gram1027_checked : box36647_15_gram1027.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1025_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram1027_run (by decide +kernel)

def box36647_15_gram1025 : Tree 11 := .split 1 0x4296 5 6 (176538294099918) box36647_15_gram1026 box36647_15_gram1027
private theorem box36647_15_gram1025_checked : box36647_15_gram1025.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1019_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram1025_run box36647_15_gram1025_left_eq box36647_15_gram1025_right_eq box36647_15_gram1026_checked box36647_15_gram1027_checked

def box36647_15_gram1019 : Tree 11 := .split 1 0x4251 4 6 (-127423732327198) box36647_15_gram1020 box36647_15_gram1025
private theorem box36647_15_gram1019_checked : box36647_15_gram1019.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1018_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram1019_run box36647_15_gram1019_left_eq box36647_15_gram1019_right_eq box36647_15_gram1020_checked box36647_15_gram1025_checked

private def box36647_15_gram1028_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1018_right.bind (run row36647Orientation.signs 2 0xa4514251))).map Grid.toRows)
private def box36647_15_gram1028_run0 : Option (Grid 11) := box36647_15_gram1028_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1028_run0_eq : (box36647_15_gram1018_right.bind (run row36647Orientation.signs 2 0xa4514251)) = box36647_15_gram1028_run0 := by decide +kernel

private theorem box36647_15_gram1028_run : box36647_15_gram1018_right.bind (run row36647Orientation.signs 2 0xa4514251) = box36647_15_gram1028_run0 :=
  box36647_15_gram1028_run0_eq

private def box36647_15_gram1028_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1028_run0 0 0 4 6 (-127423732327198) false).map Grid.toRows)
private def box36647_15_gram1028_left : Option (Grid 11) := box36647_15_gram1028_leftRows.map Grid.ofRows
private theorem box36647_15_gram1028_left_eq : splitChild? row36647Orientation.signs box36647_15_gram1028_run0 0 0 4 6 (-127423732327198) false = box36647_15_gram1028_left := by decide +kernel

private def box36647_15_gram1028_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1028_run0 0 0 4 6 (-127423732327198) true).map Grid.toRows)
private def box36647_15_gram1028_right : Option (Grid 11) := box36647_15_gram1028_rightRows.map Grid.ofRows
private theorem box36647_15_gram1028_right_eq : splitChild? row36647Orientation.signs box36647_15_gram1028_run0 0 0 4 6 (-127423732327198) true = box36647_15_gram1028_right := by decide +kernel

private def box36647_15_gram1029_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1028_left.bind (run row36647Orientation.signs 4 0x61949154a9649564))).map Grid.toRows)
private def box36647_15_gram1029_run0 : Option (Grid 11) := box36647_15_gram1029_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1029_run0_eq : (box36647_15_gram1028_left.bind (run row36647Orientation.signs 4 0x61949154a9649564)) = box36647_15_gram1029_run0 := by decide +kernel

private theorem box36647_15_gram1029_run : box36647_15_gram1028_left.bind (run row36647Orientation.signs 4 0x61949154a9649564) = box36647_15_gram1029_run0 :=
  box36647_15_gram1029_run0_eq

private def box36647_15_gram1029_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1029_run0 0 0 5 6 (176538294099918) false).map Grid.toRows)
private def box36647_15_gram1029_left : Option (Grid 11) := box36647_15_gram1029_leftRows.map Grid.ofRows
private theorem box36647_15_gram1029_left_eq : splitChild? row36647Orientation.signs box36647_15_gram1029_run0 0 0 5 6 (176538294099918) false = box36647_15_gram1029_left := by decide +kernel

private def box36647_15_gram1029_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1029_run0 0 0 5 6 (176538294099918) true).map Grid.toRows)
private def box36647_15_gram1029_right : Option (Grid 11) := box36647_15_gram1029_rightRows.map Grid.ofRows
private theorem box36647_15_gram1029_right_eq : splitChild? row36647Orientation.signs box36647_15_gram1029_run0 0 0 5 6 (176538294099918) true = box36647_15_gram1029_right := by decide +kernel

private def box36647_15_gram1030_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1029_left.bind (run row36647Orientation.signs 8 0x42969264425121a9429692a1a961a964a452615242a621a5a265))).map Grid.toRows)
private def box36647_15_gram1030_run0 : Option (Grid 11) := box36647_15_gram1030_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1030_run0_eq : (box36647_15_gram1029_left.bind (run row36647Orientation.signs 8 0x42969264425121a9429692a1a961a964a452615242a621a5a265)) = box36647_15_gram1030_run0 := by decide +kernel

private def box36647_15_gram1030_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1030_run0.bind (run row36647Orientation.signs 5 0x42969264425121a94296))).map Grid.toRows)
private def box36647_15_gram1030_run8 : Option (Grid 11) := box36647_15_gram1030_run8Rows.map Grid.ofRows
private theorem box36647_15_gram1030_run8_eq : (box36647_15_gram1030_run0.bind (run row36647Orientation.signs 5 0x42969264425121a94296)) = box36647_15_gram1030_run8 := by decide +kernel

private theorem box36647_15_gram1030_run : box36647_15_gram1029_left.bind (run row36647Orientation.signs 13 0x42969264425121a9429692a1a961a964a452615242a621a5a265) = box36647_15_gram1030_run8 :=
  run_from_eq row36647Orientation.signs 8 5 0x42969264425121a9429692a1a961a964a452615242a621a5a265 box36647_15_gram1030_run0_eq (box36647_15_gram1030_run8_eq)

def box36647_15_gram1030 : Tree 11 := .close 13 0x42969264425121a9429692a1a961a964a452615242a621a5a265
private theorem box36647_15_gram1030_checked : box36647_15_gram1030.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1029_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram1030_run (by decide +kernel)

private def box36647_15_gram1031_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1029_right.bind (run row36647Orientation.signs 8 0x6295926492549542425121a942969276a96492549154a45292a1429774967465a26595647652))).map Grid.toRows)
private def box36647_15_gram1031_run0 : Option (Grid 11) := box36647_15_gram1031_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1031_run0_eq : (box36647_15_gram1029_right.bind (run row36647Orientation.signs 8 0x6295926492549542425121a942969276a96492549154a45292a1429774967465a26595647652)) = box36647_15_gram1031_run0 := by decide +kernel

private def box36647_15_gram1031_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1031_run0.bind (run row36647Orientation.signs 8 0x6295926492549542425121a942969276a96492549154))).map Grid.toRows)
private def box36647_15_gram1031_run8 : Option (Grid 11) := box36647_15_gram1031_run8Rows.map Grid.ofRows
private theorem box36647_15_gram1031_run8_eq : (box36647_15_gram1031_run0.bind (run row36647Orientation.signs 8 0x6295926492549542425121a942969276a96492549154)) = box36647_15_gram1031_run8 := by decide +kernel

private def box36647_15_gram1031_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1031_run8.bind (run row36647Orientation.signs 3 0x629592649254))).map Grid.toRows)
private def box36647_15_gram1031_run16 : Option (Grid 11) := box36647_15_gram1031_run16Rows.map Grid.ofRows
private theorem box36647_15_gram1031_run16_eq : (box36647_15_gram1031_run8.bind (run row36647Orientation.signs 3 0x629592649254)) = box36647_15_gram1031_run16 := by decide +kernel

private theorem box36647_15_gram1031_run : box36647_15_gram1029_right.bind (run row36647Orientation.signs 19 0x6295926492549542425121a942969276a96492549154a45292a1429774967465a26595647652) = box36647_15_gram1031_run16 :=
  run_from_eq row36647Orientation.signs 8 11 0x6295926492549542425121a942969276a96492549154a45292a1429774967465a26595647652 box36647_15_gram1031_run0_eq (run_from_eq row36647Orientation.signs 8 3 0x6295926492549542425121a942969276a96492549154 box36647_15_gram1031_run8_eq (box36647_15_gram1031_run16_eq))

def box36647_15_gram1031 : Tree 11 := .close 19 0x6295926492549542425121a942969276a96492549154a45292a1429774967465a26595647652
private theorem box36647_15_gram1031_checked : box36647_15_gram1031.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1029_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram1031_run (by decide +kernel)

def box36647_15_gram1029 : Tree 11 := .split 4 0x61949154a9649564 5 6 (176538294099918) box36647_15_gram1030 box36647_15_gram1031
private theorem box36647_15_gram1029_checked : box36647_15_gram1029.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1028_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram1029_run box36647_15_gram1029_left_eq box36647_15_gram1029_right_eq box36647_15_gram1030_checked box36647_15_gram1031_checked

private def box36647_15_gram1032_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1028_right.bind (run row36647Orientation.signs 3 0x915442969564))).map Grid.toRows)
private def box36647_15_gram1032_run0 : Option (Grid 11) := box36647_15_gram1032_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1032_run0_eq : (box36647_15_gram1028_right.bind (run row36647Orientation.signs 3 0x915442969564)) = box36647_15_gram1032_run0 := by decide +kernel

private theorem box36647_15_gram1032_run : box36647_15_gram1028_right.bind (run row36647Orientation.signs 3 0x915442969564) = box36647_15_gram1032_run0 :=
  box36647_15_gram1032_run0_eq

private def box36647_15_gram1032_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1032_run0 0 0 5 6 (176538294099918) false).map Grid.toRows)
private def box36647_15_gram1032_left : Option (Grid 11) := box36647_15_gram1032_leftRows.map Grid.ofRows
private theorem box36647_15_gram1032_left_eq : splitChild? row36647Orientation.signs box36647_15_gram1032_run0 0 0 5 6 (176538294099918) false = box36647_15_gram1032_left := by decide +kernel

private def box36647_15_gram1032_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1032_run0 0 0 5 6 (176538294099918) true).map Grid.toRows)
private def box36647_15_gram1032_right : Option (Grid 11) := box36647_15_gram1032_rightRows.map Grid.ofRows
private theorem box36647_15_gram1032_right_eq : splitChild? row36647Orientation.signs box36647_15_gram1032_run0 0 0 5 6 (176538294099918) true = box36647_15_gram1032_right := by decide +kernel

private def box36647_15_gram1033_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1032_left.bind (run row36647Orientation.signs 8 0x526464526542425121a942767694a9647462a452425142a621a5a4657465a265))).map Grid.toRows)
private def box36647_15_gram1033_run0 : Option (Grid 11) := box36647_15_gram1033_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1033_run0_eq : (box36647_15_gram1032_left.bind (run row36647Orientation.signs 8 0x526464526542425121a942767694a9647462a452425142a621a5a4657465a265)) = box36647_15_gram1033_run0 := by decide +kernel

private def box36647_15_gram1033_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1033_run0.bind (run row36647Orientation.signs 8 0x526464526542425121a942767694a964))).map Grid.toRows)
private def box36647_15_gram1033_run8 : Option (Grid 11) := box36647_15_gram1033_run8Rows.map Grid.ofRows
private theorem box36647_15_gram1033_run8_eq : (box36647_15_gram1033_run0.bind (run row36647Orientation.signs 8 0x526464526542425121a942767694a964)) = box36647_15_gram1033_run8 := by decide +kernel

private theorem box36647_15_gram1033_run : box36647_15_gram1032_left.bind (run row36647Orientation.signs 16 0x526464526542425121a942767694a9647462a452425142a621a5a4657465a265) = box36647_15_gram1033_run8 :=
  run_from_eq row36647Orientation.signs 8 8 0x526464526542425121a942767694a9647462a452425142a621a5a4657465a265 box36647_15_gram1033_run0_eq (box36647_15_gram1033_run8_eq)

def box36647_15_gram1033 : Tree 11 := .close 16 0x526464526542425121a942767694a9647462a452425142a621a5a4657465a265
private theorem box36647_15_gram1033_checked : box36647_15_gram1033.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1032_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram1033_run (by decide +kernel)

private def box36647_15_gram1034_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1032_right.bind (run row36647Orientation.signs 8 0x92649254647276424251427621a5a26574627652))).map Grid.toRows)
private def box36647_15_gram1034_run0 : Option (Grid 11) := box36647_15_gram1034_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1034_run0_eq : (box36647_15_gram1032_right.bind (run row36647Orientation.signs 8 0x92649254647276424251427621a5a26574627652)) = box36647_15_gram1034_run0 := by decide +kernel

private def box36647_15_gram1034_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1034_run0.bind (run row36647Orientation.signs 2 0x92649254))).map Grid.toRows)
private def box36647_15_gram1034_run8 : Option (Grid 11) := box36647_15_gram1034_run8Rows.map Grid.ofRows
private theorem box36647_15_gram1034_run8_eq : (box36647_15_gram1034_run0.bind (run row36647Orientation.signs 2 0x92649254)) = box36647_15_gram1034_run8 := by decide +kernel

private theorem box36647_15_gram1034_run : box36647_15_gram1032_right.bind (run row36647Orientation.signs 10 0x92649254647276424251427621a5a26574627652) = box36647_15_gram1034_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x92649254647276424251427621a5a26574627652 box36647_15_gram1034_run0_eq (box36647_15_gram1034_run8_eq)

def box36647_15_gram1034 : Tree 11 := .close 10 0x92649254647276424251427621a5a26574627652
private theorem box36647_15_gram1034_checked : box36647_15_gram1034.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1032_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram1034_run (by decide +kernel)

def box36647_15_gram1032 : Tree 11 := .split 3 0x915442969564 5 6 (176538294099918) box36647_15_gram1033 box36647_15_gram1034
private theorem box36647_15_gram1032_checked : box36647_15_gram1032.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1028_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram1032_run box36647_15_gram1032_left_eq box36647_15_gram1032_right_eq box36647_15_gram1033_checked box36647_15_gram1034_checked

def box36647_15_gram1028 : Tree 11 := .split 2 0xa4514251 4 6 (-127423732327198) box36647_15_gram1029 box36647_15_gram1032
private theorem box36647_15_gram1028_checked : box36647_15_gram1028.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1018_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram1028_run box36647_15_gram1028_left_eq box36647_15_gram1028_right_eq box36647_15_gram1029_checked box36647_15_gram1032_checked

def box36647_15_gram1018 : Tree 11 := .split 4 0x927621a5a2657652 4 5 (78309170554478) box36647_15_gram1019 box36647_15_gram1028
private theorem box36647_15_gram1018_checked : box36647_15_gram1018.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1000_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram1018_run box36647_15_gram1018_left_eq box36647_15_gram1018_right_eq box36647_15_gram1019_checked box36647_15_gram1028_checked

def box36647_15_gram1000 : Tree 11 := .split 0 0x0 5 6 (151981013213558) box36647_15_gram1001 box36647_15_gram1018
theorem box36647_15_gram1000_checked : box36647_15_gram1000.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram844_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram1000_run box36647_15_gram1000_left_eq box36647_15_gram1000_right_eq box36647_15_gram1001_checked box36647_15_gram1018_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
