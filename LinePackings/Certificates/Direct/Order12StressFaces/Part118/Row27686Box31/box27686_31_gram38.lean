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
private theorem box27686_31_gram38_run : box27686_31_gram37_left.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram37_left :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram37_left

private def box27686_31_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram37_left 0 0 1 7 (-164880669269077) false).map Grid.toRows)
private def box27686_31_gram38_left : Option (Grid 12) := box27686_31_gram38_leftRows.map Grid.ofRows
private theorem box27686_31_gram38_left_eq : splitChild? row27686Orientation.signs box27686_31_gram37_left 0 0 1 7 (-164880669269077) false = box27686_31_gram38_left := by decide +kernel

private def box27686_31_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram37_left 0 0 1 7 (-164880669269077) true).map Grid.toRows)
private def box27686_31_gram38_right : Option (Grid 12) := box27686_31_gram38_rightRows.map Grid.ofRows
private theorem box27686_31_gram38_right_eq : splitChild? row27686Orientation.signs box27686_31_gram37_left 0 0 1 7 (-164880669269077) true = box27686_31_gram38_right := by decide +kernel

private def box27686_31_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram38_left.bind (run row27686Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27686_31_gram39_run0 : Option (Grid 12) := box27686_31_gram39_run0Rows.map Grid.ofRows
private theorem box27686_31_gram39_run0_eq : (box27686_31_gram38_left.bind (run row27686Orientation.signs 1 0x7210)) = box27686_31_gram39_run0 := by decide +kernel

private theorem box27686_31_gram39_run : box27686_31_gram38_left.bind (run row27686Orientation.signs 1 0x7210) = box27686_31_gram39_run0 :=
  box27686_31_gram39_run0_eq

def box27686_31_gram39 : Tree 12 := .close 1 0x7210
private theorem box27686_31_gram39_checked : box27686_31_gram39.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram38_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram39_run (by decide +kernel)

private theorem box27686_31_gram40_run : box27686_31_gram38_right.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram38_right :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram38_right

private def box27686_31_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram38_right 0 0 1 10 (75244292508352) false).map Grid.toRows)
private def box27686_31_gram40_left : Option (Grid 12) := box27686_31_gram40_leftRows.map Grid.ofRows
private theorem box27686_31_gram40_left_eq : splitChild? row27686Orientation.signs box27686_31_gram38_right 0 0 1 10 (75244292508352) false = box27686_31_gram40_left := by decide +kernel

private def box27686_31_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram38_right 0 0 1 10 (75244292508352) true).map Grid.toRows)
private def box27686_31_gram40_right : Option (Grid 12) := box27686_31_gram40_rightRows.map Grid.ofRows
private theorem box27686_31_gram40_right_eq : splitChild? row27686Orientation.signs box27686_31_gram38_right 0 0 1 10 (75244292508352) true = box27686_31_gram40_right := by decide +kernel

private theorem box27686_31_gram41_run : box27686_31_gram40_left.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram40_left :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram40_left

private def box27686_31_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram40_left 0 0 3 7 (-48061712914222) false).map Grid.toRows)
private def box27686_31_gram41_left : Option (Grid 12) := box27686_31_gram41_leftRows.map Grid.ofRows
private theorem box27686_31_gram41_left_eq : splitChild? row27686Orientation.signs box27686_31_gram40_left 0 0 3 7 (-48061712914222) false = box27686_31_gram41_left := by decide +kernel

private def box27686_31_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram40_left 0 0 3 7 (-48061712914222) true).map Grid.toRows)
private def box27686_31_gram41_right : Option (Grid 12) := box27686_31_gram41_rightRows.map Grid.ofRows
private theorem box27686_31_gram41_right_eq : splitChild? row27686Orientation.signs box27686_31_gram40_left 0 0 3 7 (-48061712914222) true = box27686_31_gram41_right := by decide +kernel

private theorem box27686_31_gram42_run : box27686_31_gram41_left.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram41_left :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram41_left

private def box27686_31_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram41_left 0 0 1 7 (-142471575078896) false).map Grid.toRows)
private def box27686_31_gram42_left : Option (Grid 12) := box27686_31_gram42_leftRows.map Grid.ofRows
private theorem box27686_31_gram42_left_eq : splitChild? row27686Orientation.signs box27686_31_gram41_left 0 0 1 7 (-142471575078896) false = box27686_31_gram42_left := by decide +kernel

private def box27686_31_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram41_left 0 0 1 7 (-142471575078896) true).map Grid.toRows)
private def box27686_31_gram42_right : Option (Grid 12) := box27686_31_gram42_rightRows.map Grid.ofRows
private theorem box27686_31_gram42_right_eq : splitChild? row27686Orientation.signs box27686_31_gram41_left 0 0 1 7 (-142471575078896) true = box27686_31_gram42_right := by decide +kernel

private def box27686_31_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram42_left.bind (run row27686Orientation.signs 12 0x73a88793a341983191734371974043a7a471a37197417031))).map Grid.toRows)
private def box27686_31_gram43_run0 : Option (Grid 12) := box27686_31_gram43_run0Rows.map Grid.ofRows
private theorem box27686_31_gram43_run0_eq : (box27686_31_gram42_left.bind (run row27686Orientation.signs 12 0x73a88793a341983191734371974043a7a471a37197417031)) = box27686_31_gram43_run0 := by decide +kernel

private theorem box27686_31_gram43_run : box27686_31_gram42_left.bind (run row27686Orientation.signs 12 0x73a88793a341983191734371974043a7a471a37197417031) = box27686_31_gram43_run0 :=
  box27686_31_gram43_run0_eq

def box27686_31_gram43 : Tree 12 := .close 12 0x73a88793a341983191734371974043a7a471a37197417031
private theorem box27686_31_gram43_checked : box27686_31_gram43.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram42_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram43_run (by decide +kernel)

private def box27686_31_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram42_right.bind (run row27686Orientation.signs 6 0x71434371734143a7a471a371))).map Grid.toRows)
private def box27686_31_gram44_run0 : Option (Grid 12) := box27686_31_gram44_run0Rows.map Grid.ofRows
private theorem box27686_31_gram44_run0_eq : (box27686_31_gram42_right.bind (run row27686Orientation.signs 6 0x71434371734143a7a471a371)) = box27686_31_gram44_run0 := by decide +kernel

private theorem box27686_31_gram44_run : box27686_31_gram42_right.bind (run row27686Orientation.signs 6 0x71434371734143a7a471a371) = box27686_31_gram44_run0 :=
  box27686_31_gram44_run0_eq

def box27686_31_gram44 : Tree 12 := .close 6 0x71434371734143a7a471a371
private theorem box27686_31_gram44_checked : box27686_31_gram44.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram42_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram44_run (by decide +kernel)

def box27686_31_gram42 : Tree 12 := .split 0 0x0 1 7 (-142471575078896) box27686_31_gram43 box27686_31_gram44
private theorem box27686_31_gram42_checked : box27686_31_gram42.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram41_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram42_run box27686_31_gram42_left_eq box27686_31_gram42_right_eq box27686_31_gram43_checked box27686_31_gram44_checked

private theorem box27686_31_gram45_run : box27686_31_gram41_right.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram41_right :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram41_right

private def box27686_31_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram41_right 0 0 1 7 (-142471575078896) false).map Grid.toRows)
private def box27686_31_gram45_left : Option (Grid 12) := box27686_31_gram45_leftRows.map Grid.ofRows
private theorem box27686_31_gram45_left_eq : splitChild? row27686Orientation.signs box27686_31_gram41_right 0 0 1 7 (-142471575078896) false = box27686_31_gram45_left := by decide +kernel

private def box27686_31_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram41_right 0 0 1 7 (-142471575078896) true).map Grid.toRows)
private def box27686_31_gram45_right : Option (Grid 12) := box27686_31_gram45_rightRows.map Grid.ofRows
private theorem box27686_31_gram45_right_eq : splitChild? row27686Orientation.signs box27686_31_gram41_right 0 0 1 7 (-142471575078896) true = box27686_31_gram45_right := by decide +kernel

private def box27686_31_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram45_left.bind (run row27686Orientation.signs 32 0x21a7a25121a7a25121a78091a251983121a7a25121a7a25121a791739073a251974021a7a251403121a74371a25121a74391a25121a7a97491739073a251974021a7a47197417031))).map Grid.toRows)
private def box27686_31_gram46_run0 : Option (Grid 12) := box27686_31_gram46_run0Rows.map Grid.ofRows
private theorem box27686_31_gram46_run0_eq : (box27686_31_gram45_left.bind (run row27686Orientation.signs 32 0x21a7a25121a7a25121a78091a251983121a7a25121a7a25121a791739073a251974021a7a251403121a74371a25121a74391a25121a7a97491739073a251974021a7a47197417031)) = box27686_31_gram46_run0 := by decide +kernel

private def box27686_31_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram46_run0.bind (run row27686Orientation.signs 4 0x21a7a25121a7a251))).map Grid.toRows)
private def box27686_31_gram46_run32 : Option (Grid 12) := box27686_31_gram46_run32Rows.map Grid.ofRows
private theorem box27686_31_gram46_run32_eq : (box27686_31_gram46_run0.bind (run row27686Orientation.signs 4 0x21a7a25121a7a251)) = box27686_31_gram46_run32 := by decide +kernel

private theorem box27686_31_gram46_run : box27686_31_gram45_left.bind (run row27686Orientation.signs 36 0x21a7a25121a7a25121a78091a251983121a7a25121a7a25121a791739073a251974021a7a251403121a74371a25121a74391a25121a7a97491739073a251974021a7a47197417031) = box27686_31_gram46_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x21a7a25121a7a25121a78091a251983121a7a25121a7a25121a791739073a251974021a7a251403121a74371a25121a74391a25121a7a97491739073a251974021a7a47197417031 box27686_31_gram46_run0_eq (box27686_31_gram46_run32_eq)

private def box27686_31_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram46_run32 0 0 1 10 (52835198318171) false).map Grid.toRows)
private def box27686_31_gram46_left : Option (Grid 12) := box27686_31_gram46_leftRows.map Grid.ofRows
private theorem box27686_31_gram46_left_eq : splitChild? row27686Orientation.signs box27686_31_gram46_run32 0 0 1 10 (52835198318171) false = box27686_31_gram46_left := by decide +kernel

private def box27686_31_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram46_run32 0 0 1 10 (52835198318171) true).map Grid.toRows)
private def box27686_31_gram46_right : Option (Grid 12) := box27686_31_gram46_rightRows.map Grid.ofRows
private theorem box27686_31_gram46_right_eq : splitChild? row27686Orientation.signs box27686_31_gram46_run32 0 0 1 10 (52835198318171) true = box27686_31_gram46_right := by decide +kernel

private def box27686_31_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram46_left.bind (run row27686Orientation.signs 2 0xa271a251))).map Grid.toRows)
private def box27686_31_gram47_run0 : Option (Grid 12) := box27686_31_gram47_run0Rows.map Grid.ofRows
private theorem box27686_31_gram47_run0_eq : (box27686_31_gram46_left.bind (run row27686Orientation.signs 2 0xa271a251)) = box27686_31_gram47_run0 := by decide +kernel

private theorem box27686_31_gram47_run : box27686_31_gram46_left.bind (run row27686Orientation.signs 2 0xa271a251) = box27686_31_gram47_run0 :=
  box27686_31_gram47_run0_eq

def box27686_31_gram47 : Tree 12 := .close 2 0xa271a251
private theorem box27686_31_gram47_checked : box27686_31_gram47.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram46_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram47_run (by decide +kernel)

private def box27686_31_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram46_right.bind (run row27686Orientation.signs 15 0x10a5a094a98398a1987087a380a3a983a083a051a341502121a7a471a251))).map Grid.toRows)
private def box27686_31_gram48_run0 : Option (Grid 12) := box27686_31_gram48_run0Rows.map Grid.ofRows
private theorem box27686_31_gram48_run0_eq : (box27686_31_gram46_right.bind (run row27686Orientation.signs 15 0x10a5a094a98398a1987087a380a3a983a083a051a341502121a7a471a251)) = box27686_31_gram48_run0 := by decide +kernel

private theorem box27686_31_gram48_run : box27686_31_gram46_right.bind (run row27686Orientation.signs 15 0x10a5a094a98398a1987087a380a3a983a083a051a341502121a7a471a251) = box27686_31_gram48_run0 :=
  box27686_31_gram48_run0_eq

def box27686_31_gram48 : Tree 12 := .close 15 0x10a5a094a98398a1987087a380a3a983a083a051a341502121a7a471a251
private theorem box27686_31_gram48_checked : box27686_31_gram48.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram46_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram48_run (by decide +kernel)

def box27686_31_gram46 : Tree 12 := .split 36 0x21a7a25121a7a25121a78091a251983121a7a25121a7a25121a791739073a251974021a7a251403121a74371a25121a74391a25121a7a97491739073a251974021a7a47197417031 1 10 (52835198318171) box27686_31_gram47 box27686_31_gram48
private theorem box27686_31_gram46_checked : box27686_31_gram46.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram45_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram46_run box27686_31_gram46_left_eq box27686_31_gram46_right_eq box27686_31_gram47_checked box27686_31_gram48_checked

private def box27686_31_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram45_right.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_31_gram49_run0 : Option (Grid 12) := box27686_31_gram49_run0Rows.map Grid.ofRows
private theorem box27686_31_gram49_run0_eq : (box27686_31_gram45_right.bind (run row27686Orientation.signs 1 0x7031)) = box27686_31_gram49_run0 := by decide +kernel

private theorem box27686_31_gram49_run : box27686_31_gram45_right.bind (run row27686Orientation.signs 1 0x7031) = box27686_31_gram49_run0 :=
  box27686_31_gram49_run0_eq

private def box27686_31_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram49_run0 0 0 1 10 (52835198318171) false).map Grid.toRows)
private def box27686_31_gram49_left : Option (Grid 12) := box27686_31_gram49_leftRows.map Grid.ofRows
private theorem box27686_31_gram49_left_eq : splitChild? row27686Orientation.signs box27686_31_gram49_run0 0 0 1 10 (52835198318171) false = box27686_31_gram49_left := by decide +kernel

private def box27686_31_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram49_run0 0 0 1 10 (52835198318171) true).map Grid.toRows)
private def box27686_31_gram49_right : Option (Grid 12) := box27686_31_gram49_rightRows.map Grid.ofRows
private theorem box27686_31_gram49_right_eq : splitChild? row27686Orientation.signs box27686_31_gram49_run0 0 0 1 10 (52835198318171) true = box27686_31_gram49_right := by decide +kernel

private def box27686_31_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram49_left.bind (run row27686Orientation.signs 16 0x9074978387a19871817387a1974087a39741a34191434371437575a154a1a471))).map Grid.toRows)
private def box27686_31_gram50_run0 : Option (Grid 12) := box27686_31_gram50_run0Rows.map Grid.ofRows
private theorem box27686_31_gram50_run0_eq : (box27686_31_gram49_left.bind (run row27686Orientation.signs 16 0x9074978387a19871817387a1974087a39741a34191434371437575a154a1a471)) = box27686_31_gram50_run0 := by decide +kernel

private theorem box27686_31_gram50_run : box27686_31_gram49_left.bind (run row27686Orientation.signs 16 0x9074978387a19871817387a1974087a39741a34191434371437575a154a1a471) = box27686_31_gram50_run0 :=
  box27686_31_gram50_run0_eq

def box27686_31_gram50 : Tree 12 := .close 16 0x9074978387a19871817387a1974087a39741a34191434371437575a154a1a471
private theorem box27686_31_gram50_checked : box27686_31_gram50.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram49_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram50_run (by decide +kernel)

private def box27686_31_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram49_right.bind (run row27686Orientation.signs 13 0x817484939810807387a187a3a34191434371437575a154a1a471))).map Grid.toRows)
private def box27686_31_gram51_run0 : Option (Grid 12) := box27686_31_gram51_run0Rows.map Grid.ofRows
private theorem box27686_31_gram51_run0_eq : (box27686_31_gram49_right.bind (run row27686Orientation.signs 13 0x817484939810807387a187a3a34191434371437575a154a1a471)) = box27686_31_gram51_run0 := by decide +kernel

private theorem box27686_31_gram51_run : box27686_31_gram49_right.bind (run row27686Orientation.signs 13 0x817484939810807387a187a3a34191434371437575a154a1a471) = box27686_31_gram51_run0 :=
  box27686_31_gram51_run0_eq

def box27686_31_gram51 : Tree 12 := .close 13 0x817484939810807387a187a3a34191434371437575a154a1a471
private theorem box27686_31_gram51_checked : box27686_31_gram51.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram49_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram51_run (by decide +kernel)

def box27686_31_gram49 : Tree 12 := .split 1 0x7031 1 10 (52835198318171) box27686_31_gram50 box27686_31_gram51
private theorem box27686_31_gram49_checked : box27686_31_gram49.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram45_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram49_run box27686_31_gram49_left_eq box27686_31_gram49_right_eq box27686_31_gram50_checked box27686_31_gram51_checked

def box27686_31_gram45 : Tree 12 := .split 0 0x0 1 7 (-142471575078896) box27686_31_gram46 box27686_31_gram49
private theorem box27686_31_gram45_checked : box27686_31_gram45.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram41_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram45_run box27686_31_gram45_left_eq box27686_31_gram45_right_eq box27686_31_gram46_checked box27686_31_gram49_checked

def box27686_31_gram41 : Tree 12 := .split 0 0x0 3 7 (-48061712914222) box27686_31_gram42 box27686_31_gram45
private theorem box27686_31_gram41_checked : box27686_31_gram41.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram40_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram41_run box27686_31_gram41_left_eq box27686_31_gram41_right_eq box27686_31_gram42_checked box27686_31_gram45_checked

private theorem box27686_31_gram52_run : box27686_31_gram40_right.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram40_right :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram40_right

private def box27686_31_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram40_right 0 0 3 7 (-48061712914222) false).map Grid.toRows)
private def box27686_31_gram52_left : Option (Grid 12) := box27686_31_gram52_leftRows.map Grid.ofRows
private theorem box27686_31_gram52_left_eq : splitChild? row27686Orientation.signs box27686_31_gram40_right 0 0 3 7 (-48061712914222) false = box27686_31_gram52_left := by decide +kernel

private def box27686_31_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram40_right 0 0 3 7 (-48061712914222) true).map Grid.toRows)
private def box27686_31_gram52_right : Option (Grid 12) := box27686_31_gram52_rightRows.map Grid.ofRows
private theorem box27686_31_gram52_right_eq : splitChild? row27686Orientation.signs box27686_31_gram40_right 0 0 3 7 (-48061712914222) true = box27686_31_gram52_right := by decide +kernel

private theorem box27686_31_gram53_run : box27686_31_gram52_left.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram52_left :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram52_left

private def box27686_31_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram52_left 0 0 1 7 (-142471575078896) false).map Grid.toRows)
private def box27686_31_gram53_left : Option (Grid 12) := box27686_31_gram53_leftRows.map Grid.ofRows
private theorem box27686_31_gram53_left_eq : splitChild? row27686Orientation.signs box27686_31_gram52_left 0 0 1 7 (-142471575078896) false = box27686_31_gram53_left := by decide +kernel

private def box27686_31_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram52_left 0 0 1 7 (-142471575078896) true).map Grid.toRows)
private def box27686_31_gram53_right : Option (Grid 12) := box27686_31_gram53_rightRows.map Grid.ofRows
private theorem box27686_31_gram53_right_eq : splitChild? row27686Orientation.signs box27686_31_gram52_left 0 0 1 7 (-142471575078896) true = box27686_31_gram53_right := by decide +kernel

private def box27686_31_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram53_left.bind (run row27686Orientation.signs 14 0x73a88793983191739743a371734143714351974054a1a47197417031))).map Grid.toRows)
private def box27686_31_gram54_run0 : Option (Grid 12) := box27686_31_gram54_run0Rows.map Grid.ofRows
private theorem box27686_31_gram54_run0_eq : (box27686_31_gram53_left.bind (run row27686Orientation.signs 14 0x73a88793983191739743a371734143714351974054a1a47197417031)) = box27686_31_gram54_run0 := by decide +kernel

private theorem box27686_31_gram54_run : box27686_31_gram53_left.bind (run row27686Orientation.signs 14 0x73a88793983191739743a371734143714351974054a1a47197417031) = box27686_31_gram54_run0 :=
  box27686_31_gram54_run0_eq

def box27686_31_gram54 : Tree 12 := .close 14 0x73a88793983191739743a371734143714351974054a1a47197417031
private theorem box27686_31_gram54_checked : box27686_31_gram54.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram53_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram54_run (by decide +kernel)

private def box27686_31_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram53_right.bind (run row27686Orientation.signs 7 0x714343717341437575a154a1a471))).map Grid.toRows)
private def box27686_31_gram55_run0 : Option (Grid 12) := box27686_31_gram55_run0Rows.map Grid.ofRows
private theorem box27686_31_gram55_run0_eq : (box27686_31_gram53_right.bind (run row27686Orientation.signs 7 0x714343717341437575a154a1a471)) = box27686_31_gram55_run0 := by decide +kernel

private theorem box27686_31_gram55_run : box27686_31_gram53_right.bind (run row27686Orientation.signs 7 0x714343717341437575a154a1a471) = box27686_31_gram55_run0 :=
  box27686_31_gram55_run0_eq

def box27686_31_gram55 : Tree 12 := .close 7 0x714343717341437575a154a1a471
private theorem box27686_31_gram55_checked : box27686_31_gram55.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram53_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram55_run (by decide +kernel)

def box27686_31_gram53 : Tree 12 := .split 0 0x0 1 7 (-142471575078896) box27686_31_gram54 box27686_31_gram55
private theorem box27686_31_gram53_checked : box27686_31_gram53.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram52_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram53_run box27686_31_gram53_left_eq box27686_31_gram53_right_eq box27686_31_gram54_checked box27686_31_gram55_checked

private theorem box27686_31_gram56_run : box27686_31_gram52_right.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram52_right :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram52_right

private def box27686_31_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram52_right 0 0 1 7 (-142471575078896) false).map Grid.toRows)
private def box27686_31_gram56_left : Option (Grid 12) := box27686_31_gram56_leftRows.map Grid.ofRows
private theorem box27686_31_gram56_left_eq : splitChild? row27686Orientation.signs box27686_31_gram52_right 0 0 1 7 (-142471575078896) false = box27686_31_gram56_left := by decide +kernel

private def box27686_31_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram52_right 0 0 1 7 (-142471575078896) true).map Grid.toRows)
private def box27686_31_gram56_right : Option (Grid 12) := box27686_31_gram56_rightRows.map Grid.ofRows
private theorem box27686_31_gram56_right_eq : splitChild? row27686Orientation.signs box27686_31_gram52_right 0 0 1 7 (-142471575078896) true = box27686_31_gram56_right := by decide +kernel

private def box27686_31_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram56_left.bind (run row27686Orientation.signs 13 0x809197409173907397404031a9744371435154a1a47197417031))).map Grid.toRows)
private def box27686_31_gram57_run0 : Option (Grid 12) := box27686_31_gram57_run0Rows.map Grid.ofRows
private theorem box27686_31_gram57_run0_eq : (box27686_31_gram56_left.bind (run row27686Orientation.signs 13 0x809197409173907397404031a9744371435154a1a47197417031)) = box27686_31_gram57_run0 := by decide +kernel

private theorem box27686_31_gram57_run : box27686_31_gram56_left.bind (run row27686Orientation.signs 13 0x809197409173907397404031a9744371435154a1a47197417031) = box27686_31_gram57_run0 :=
  box27686_31_gram57_run0_eq

private def box27686_31_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram57_run0 0 0 1 10 (97653386698533) false).map Grid.toRows)
private def box27686_31_gram57_left : Option (Grid 12) := box27686_31_gram57_leftRows.map Grid.ofRows
private theorem box27686_31_gram57_left_eq : splitChild? row27686Orientation.signs box27686_31_gram57_run0 0 0 1 10 (97653386698533) false = box27686_31_gram57_left := by decide +kernel

private def box27686_31_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram57_run0 0 0 1 10 (97653386698533) true).map Grid.toRows)
private def box27686_31_gram57_right : Option (Grid 12) := box27686_31_gram57_rightRows.map Grid.ofRows
private theorem box27686_31_gram57_right_eq : splitChild? row27686Orientation.signs box27686_31_gram57_run0 0 0 1 10 (97653386698533) true = box27686_31_gram57_right := by decide +kernel

private def box27686_31_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram57_left.bind (run row27686Orientation.signs 12 0x90a7a097a094a9839870a94087a380a3a083a341a041a471))).map Grid.toRows)
private def box27686_31_gram58_run0 : Option (Grid 12) := box27686_31_gram58_run0Rows.map Grid.ofRows
private theorem box27686_31_gram58_run0_eq : (box27686_31_gram57_left.bind (run row27686Orientation.signs 12 0x90a7a097a094a9839870a94087a380a3a083a341a041a471)) = box27686_31_gram58_run0 := by decide +kernel

private theorem box27686_31_gram58_run : box27686_31_gram57_left.bind (run row27686Orientation.signs 12 0x90a7a097a094a9839870a94087a380a3a083a341a041a471) = box27686_31_gram58_run0 :=
  box27686_31_gram58_run0_eq

def box27686_31_gram58 : Tree 12 := .close 12 0x90a7a097a094a9839870a94087a380a3a083a341a041a471
private theorem box27686_31_gram58_checked : box27686_31_gram58.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram57_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram58_run (by decide +kernel)

private def box27686_31_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram57_right.bind (run row27686Orientation.signs 4 0x80a3a341a041a471))).map Grid.toRows)
private def box27686_31_gram59_run0 : Option (Grid 12) := box27686_31_gram59_run0Rows.map Grid.ofRows
private theorem box27686_31_gram59_run0_eq : (box27686_31_gram57_right.bind (run row27686Orientation.signs 4 0x80a3a341a041a471)) = box27686_31_gram59_run0 := by decide +kernel

private theorem box27686_31_gram59_run : box27686_31_gram57_right.bind (run row27686Orientation.signs 4 0x80a3a341a041a471) = box27686_31_gram59_run0 :=
  box27686_31_gram59_run0_eq

private def box27686_31_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram59_run0 0 0 3 7 (-36345323343147) false).map Grid.toRows)
private def box27686_31_gram59_left : Option (Grid 12) := box27686_31_gram59_leftRows.map Grid.ofRows
private theorem box27686_31_gram59_left_eq : splitChild? row27686Orientation.signs box27686_31_gram59_run0 0 0 3 7 (-36345323343147) false = box27686_31_gram59_left := by decide +kernel

private def box27686_31_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram59_run0 0 0 3 7 (-36345323343147) true).map Grid.toRows)
private def box27686_31_gram59_right : Option (Grid 12) := box27686_31_gram59_rightRows.map Grid.ofRows
private theorem box27686_31_gram59_right_eq : splitChild? row27686Orientation.signs box27686_31_gram59_run0 0 0 3 7 (-36345323343147) true = box27686_31_gram59_right := by decide +kernel

private def box27686_31_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram59_left.bind (run row27686Orientation.signs 8 0x73a8879398709740809187a391737031))).map Grid.toRows)
private def box27686_31_gram60_run0 : Option (Grid 12) := box27686_31_gram60_run0Rows.map Grid.ofRows
private theorem box27686_31_gram60_run0_eq : (box27686_31_gram59_left.bind (run row27686Orientation.signs 8 0x73a8879398709740809187a391737031)) = box27686_31_gram60_run0 := by decide +kernel

private theorem box27686_31_gram60_run : box27686_31_gram59_left.bind (run row27686Orientation.signs 8 0x73a8879398709740809187a391737031) = box27686_31_gram60_run0 :=
  box27686_31_gram60_run0_eq

def box27686_31_gram60 : Tree 12 := .close 8 0x73a8879398709740809187a391737031
private theorem box27686_31_gram60_checked : box27686_31_gram60.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram59_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram60_run (by decide +kernel)

private def box27686_31_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram59_right.bind (run row27686Orientation.signs 10 0x879398708091987091739073974087a390737031))).map Grid.toRows)
private def box27686_31_gram61_run0 : Option (Grid 12) := box27686_31_gram61_run0Rows.map Grid.ofRows
private theorem box27686_31_gram61_run0_eq : (box27686_31_gram59_right.bind (run row27686Orientation.signs 10 0x879398708091987091739073974087a390737031)) = box27686_31_gram61_run0 := by decide +kernel

private theorem box27686_31_gram61_run : box27686_31_gram59_right.bind (run row27686Orientation.signs 10 0x879398708091987091739073974087a390737031) = box27686_31_gram61_run0 :=
  box27686_31_gram61_run0_eq

private def box27686_31_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram61_run0 0 0 1 7 (-153676122173987) false).map Grid.toRows)
private def box27686_31_gram61_left : Option (Grid 12) := box27686_31_gram61_leftRows.map Grid.ofRows
private theorem box27686_31_gram61_left_eq : splitChild? row27686Orientation.signs box27686_31_gram61_run0 0 0 1 7 (-153676122173987) false = box27686_31_gram61_left := by decide +kernel

private def box27686_31_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram61_run0 0 0 1 7 (-153676122173987) true).map Grid.toRows)
private def box27686_31_gram61_right : Option (Grid 12) := box27686_31_gram61_rightRows.map Grid.ofRows
private theorem box27686_31_gram61_right_eq : splitChild? row27686Orientation.signs box27686_31_gram61_run0 0 0 1 7 (-153676122173987) true = box27686_31_gram61_right := by decide +kernel

private def box27686_31_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram61_left.bind (run row27686Orientation.signs 2 0x73a8a371))).map Grid.toRows)
private def box27686_31_gram62_run0 : Option (Grid 12) := box27686_31_gram62_run0Rows.map Grid.ofRows
private theorem box27686_31_gram62_run0_eq : (box27686_31_gram61_left.bind (run row27686Orientation.signs 2 0x73a8a371)) = box27686_31_gram62_run0 := by decide +kernel

private theorem box27686_31_gram62_run : box27686_31_gram61_left.bind (run row27686Orientation.signs 2 0x73a8a371) = box27686_31_gram62_run0 :=
  box27686_31_gram62_run0_eq

def box27686_31_gram62 : Tree 12 := .close 2 0x73a8a371
private theorem box27686_31_gram62_checked : box27686_31_gram62.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram61_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram62_run (by decide +kernel)

private def box27686_31_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram61_right.bind (run row27686Orientation.signs 2 0x73a8a371))).map Grid.toRows)
private def box27686_31_gram63_run0 : Option (Grid 12) := box27686_31_gram63_run0Rows.map Grid.ofRows
private theorem box27686_31_gram63_run0_eq : (box27686_31_gram61_right.bind (run row27686Orientation.signs 2 0x73a8a371)) = box27686_31_gram63_run0 := by decide +kernel

private theorem box27686_31_gram63_run : box27686_31_gram61_right.bind (run row27686Orientation.signs 2 0x73a8a371) = box27686_31_gram63_run0 :=
  box27686_31_gram63_run0_eq

def box27686_31_gram63 : Tree 12 := .close 2 0x73a8a371
private theorem box27686_31_gram63_checked : box27686_31_gram63.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram61_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram63_run (by decide +kernel)

def box27686_31_gram61 : Tree 12 := .split 10 0x879398708091987091739073974087a390737031 1 7 (-153676122173987) box27686_31_gram62 box27686_31_gram63
private theorem box27686_31_gram61_checked : box27686_31_gram61.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram59_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram61_run box27686_31_gram61_left_eq box27686_31_gram61_right_eq box27686_31_gram62_checked box27686_31_gram63_checked

def box27686_31_gram59 : Tree 12 := .split 4 0x80a3a341a041a471 3 7 (-36345323343147) box27686_31_gram60 box27686_31_gram61
private theorem box27686_31_gram59_checked : box27686_31_gram59.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram57_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram59_run box27686_31_gram59_left_eq box27686_31_gram59_right_eq box27686_31_gram60_checked box27686_31_gram61_checked

def box27686_31_gram57 : Tree 12 := .split 13 0x809197409173907397404031a9744371435154a1a47197417031 1 10 (97653386698533) box27686_31_gram58 box27686_31_gram59
private theorem box27686_31_gram57_checked : box27686_31_gram57.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram56_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram57_run box27686_31_gram57_left_eq box27686_31_gram57_right_eq box27686_31_gram58_checked box27686_31_gram59_checked

private def box27686_31_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram56_right.bind (run row27686Orientation.signs 3 0xa941a4717031))).map Grid.toRows)
private def box27686_31_gram64_run0 : Option (Grid 12) := box27686_31_gram64_run0Rows.map Grid.ofRows
private theorem box27686_31_gram64_run0_eq : (box27686_31_gram56_right.bind (run row27686Orientation.signs 3 0xa941a4717031)) = box27686_31_gram64_run0 := by decide +kernel

private theorem box27686_31_gram64_run : box27686_31_gram56_right.bind (run row27686Orientation.signs 3 0xa941a4717031) = box27686_31_gram64_run0 :=
  box27686_31_gram64_run0_eq

private def box27686_31_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram64_run0 0 0 1 10 (97653386698533) false).map Grid.toRows)
private def box27686_31_gram64_left : Option (Grid 12) := box27686_31_gram64_leftRows.map Grid.ofRows
private theorem box27686_31_gram64_left_eq : splitChild? row27686Orientation.signs box27686_31_gram64_run0 0 0 1 10 (97653386698533) false = box27686_31_gram64_left := by decide +kernel

private def box27686_31_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram64_run0 0 0 1 10 (97653386698533) true).map Grid.toRows)
private def box27686_31_gram64_right : Option (Grid 12) := box27686_31_gram64_rightRows.map Grid.ofRows
private theorem box27686_31_gram64_right_eq : splitChild? row27686Orientation.signs box27686_31_gram64_run0 0 0 1 10 (97653386698533) true = box27686_31_gram64_right := by decide +kernel

private def box27686_31_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram64_left.bind (run row27686Orientation.signs 11 0x974091409741a341403191434371437575a154a1a471))).map Grid.toRows)
private def box27686_31_gram65_run0 : Option (Grid 12) := box27686_31_gram65_run0Rows.map Grid.ofRows
private theorem box27686_31_gram65_run0_eq : (box27686_31_gram64_left.bind (run row27686Orientation.signs 11 0x974091409741a341403191434371437575a154a1a471)) = box27686_31_gram65_run0 := by decide +kernel

private theorem box27686_31_gram65_run : box27686_31_gram64_left.bind (run row27686Orientation.signs 11 0x974091409741a341403191434371437575a154a1a471) = box27686_31_gram65_run0 :=
  box27686_31_gram65_run0_eq

private def box27686_31_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram65_run0 0 0 3 7 (-36345323343147) false).map Grid.toRows)
private def box27686_31_gram65_left : Option (Grid 12) := box27686_31_gram65_leftRows.map Grid.ofRows
private theorem box27686_31_gram65_left_eq : splitChild? row27686Orientation.signs box27686_31_gram65_run0 0 0 3 7 (-36345323343147) false = box27686_31_gram65_left := by decide +kernel

private def box27686_31_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram65_run0 0 0 3 7 (-36345323343147) true).map Grid.toRows)
private def box27686_31_gram65_right : Option (Grid 12) := box27686_31_gram65_rightRows.map Grid.ofRows
private theorem box27686_31_gram65_right_eq : splitChild? row27686Orientation.signs box27686_31_gram65_run0 0 0 3 7 (-36345323343147) true = box27686_31_gram65_right := by decide +kernel

private def box27686_31_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram65_left.bind (run row27686Orientation.signs 11 0x71a881a78793817387a19871974087a39173a3717031))).map Grid.toRows)
private def box27686_31_gram66_run0 : Option (Grid 12) := box27686_31_gram66_run0Rows.map Grid.ofRows
private theorem box27686_31_gram66_run0_eq : (box27686_31_gram65_left.bind (run row27686Orientation.signs 11 0x71a881a78793817387a19871974087a39173a3717031)) = box27686_31_gram66_run0 := by decide +kernel

private theorem box27686_31_gram66_run : box27686_31_gram65_left.bind (run row27686Orientation.signs 11 0x71a881a78793817387a19871974087a39173a3717031) = box27686_31_gram66_run0 :=
  box27686_31_gram66_run0_eq

def box27686_31_gram66 : Tree 12 := .close 11 0x71a881a78793817387a19871974087a39173a3717031
private theorem box27686_31_gram66_checked : box27686_31_gram66.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram65_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram66_run (by decide +kernel)

private def box27686_31_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram65_right.bind (run row27686Orientation.signs 9 0x81748793849387a198108173807387a187a3))).map Grid.toRows)
private def box27686_31_gram67_run0 : Option (Grid 12) := box27686_31_gram67_run0Rows.map Grid.ofRows
private theorem box27686_31_gram67_run0_eq : (box27686_31_gram65_right.bind (run row27686Orientation.signs 9 0x81748793849387a198108173807387a187a3)) = box27686_31_gram67_run0 := by decide +kernel

private theorem box27686_31_gram67_run : box27686_31_gram65_right.bind (run row27686Orientation.signs 9 0x81748793849387a198108173807387a187a3) = box27686_31_gram67_run0 :=
  box27686_31_gram67_run0_eq

def box27686_31_gram67 : Tree 12 := .close 9 0x81748793849387a198108173807387a187a3
private theorem box27686_31_gram67_checked : box27686_31_gram67.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram65_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram67_run (by decide +kernel)

def box27686_31_gram65 : Tree 12 := .split 11 0x974091409741a341403191434371437575a154a1a471 3 7 (-36345323343147) box27686_31_gram66 box27686_31_gram67
private theorem box27686_31_gram65_checked : box27686_31_gram65.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram64_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram65_run box27686_31_gram65_left_eq box27686_31_gram65_right_eq box27686_31_gram66_checked box27686_31_gram67_checked

private def box27686_31_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram64_right.bind (run row27686Orientation.signs 6 0x974191434371437575a154a1))).map Grid.toRows)
private def box27686_31_gram68_run0 : Option (Grid 12) := box27686_31_gram68_run0Rows.map Grid.ofRows
private theorem box27686_31_gram68_run0_eq : (box27686_31_gram64_right.bind (run row27686Orientation.signs 6 0x974191434371437575a154a1)) = box27686_31_gram68_run0 := by decide +kernel

private theorem box27686_31_gram68_run : box27686_31_gram64_right.bind (run row27686Orientation.signs 6 0x974191434371437575a154a1) = box27686_31_gram68_run0 :=
  box27686_31_gram68_run0_eq

private def box27686_31_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram68_run0 0 0 3 7 (-36345323343147) false).map Grid.toRows)
private def box27686_31_gram68_left : Option (Grid 12) := box27686_31_gram68_leftRows.map Grid.ofRows
private theorem box27686_31_gram68_left_eq : splitChild? row27686Orientation.signs box27686_31_gram68_run0 0 0 3 7 (-36345323343147) false = box27686_31_gram68_left := by decide +kernel

private def box27686_31_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram68_run0 0 0 3 7 (-36345323343147) true).map Grid.toRows)
private def box27686_31_gram68_right : Option (Grid 12) := box27686_31_gram68_rightRows.map Grid.ofRows
private theorem box27686_31_gram68_right_eq : splitChild? row27686Orientation.signs box27686_31_gram68_run0 0 0 3 7 (-36345323343147) true = box27686_31_gram68_right := by decide +kernel

private def box27686_31_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram68_left.bind (run row27686Orientation.signs 5 0x91739740403143717031))).map Grid.toRows)
private def box27686_31_gram69_run0 : Option (Grid 12) := box27686_31_gram69_run0Rows.map Grid.ofRows
private theorem box27686_31_gram69_run0_eq : (box27686_31_gram68_left.bind (run row27686Orientation.signs 5 0x91739740403143717031)) = box27686_31_gram69_run0 := by decide +kernel

private theorem box27686_31_gram69_run : box27686_31_gram68_left.bind (run row27686Orientation.signs 5 0x91739740403143717031) = box27686_31_gram69_run0 :=
  box27686_31_gram69_run0_eq

private def box27686_31_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram69_run0 0 0 1 7 (-131267027983806) false).map Grid.toRows)
private def box27686_31_gram69_left : Option (Grid 12) := box27686_31_gram69_leftRows.map Grid.ofRows
private theorem box27686_31_gram69_left_eq : splitChild? row27686Orientation.signs box27686_31_gram69_run0 0 0 1 7 (-131267027983806) false = box27686_31_gram69_left := by decide +kernel

private def box27686_31_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram69_run0 0 0 1 7 (-131267027983806) true).map Grid.toRows)
private def box27686_31_gram69_right : Option (Grid 12) := box27686_31_gram69_rightRows.map Grid.ofRows
private theorem box27686_31_gram69_right_eq : splitChild? row27686Orientation.signs box27686_31_gram69_run0 0 0 1 7 (-131267027983806) true = box27686_31_gram69_right := by decide +kernel

private def box27686_31_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram69_left.bind (run row27686Orientation.signs 15 0xa097a09497a3a983a07390739743a971a471a37143717341983170319140))).map Grid.toRows)
private def box27686_31_gram70_run0 : Option (Grid 12) := box27686_31_gram70_run0Rows.map Grid.ofRows
private theorem box27686_31_gram70_run0_eq : (box27686_31_gram69_left.bind (run row27686Orientation.signs 15 0xa097a09497a3a983a07390739743a971a471a37143717341983170319140)) = box27686_31_gram70_run0 := by decide +kernel

private theorem box27686_31_gram70_run : box27686_31_gram69_left.bind (run row27686Orientation.signs 15 0xa097a09497a3a983a07390739743a971a471a37143717341983170319140) = box27686_31_gram70_run0 :=
  box27686_31_gram70_run0_eq

def box27686_31_gram70 : Tree 12 := .close 15 0xa097a09497a3a983a07390739743a971a471a37143717341983170319140
private theorem box27686_31_gram70_checked : box27686_31_gram70.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram69_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram70_run (by decide +kernel)

private def box27686_31_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram69_right.bind (run row27686Orientation.signs 2 0x41737341))).map Grid.toRows)
private def box27686_31_gram71_run0 : Option (Grid 12) := box27686_31_gram71_run0Rows.map Grid.ofRows
private theorem box27686_31_gram71_run0_eq : (box27686_31_gram69_right.bind (run row27686Orientation.signs 2 0x41737341)) = box27686_31_gram71_run0 := by decide +kernel

private theorem box27686_31_gram71_run : box27686_31_gram69_right.bind (run row27686Orientation.signs 2 0x41737341) = box27686_31_gram71_run0 :=
  box27686_31_gram71_run0_eq

def box27686_31_gram71 : Tree 12 := .close 2 0x41737341
private theorem box27686_31_gram71_checked : box27686_31_gram71.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram69_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram71_run (by decide +kernel)

def box27686_31_gram69 : Tree 12 := .split 5 0x91739740403143717031 1 7 (-131267027983806) box27686_31_gram70 box27686_31_gram71
private theorem box27686_31_gram69_checked : box27686_31_gram69.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram68_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram69_run box27686_31_gram69_left_eq box27686_31_gram69_right_eq box27686_31_gram70_checked box27686_31_gram71_checked

private def box27686_31_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram68_right.bind (run row27686Orientation.signs 3 0x917380919740))).map Grid.toRows)
private def box27686_31_gram72_run0 : Option (Grid 12) := box27686_31_gram72_run0Rows.map Grid.ofRows
private theorem box27686_31_gram72_run0_eq : (box27686_31_gram68_right.bind (run row27686Orientation.signs 3 0x917380919740)) = box27686_31_gram72_run0 := by decide +kernel

private theorem box27686_31_gram72_run : box27686_31_gram68_right.bind (run row27686Orientation.signs 3 0x917380919740) = box27686_31_gram72_run0 :=
  box27686_31_gram72_run0_eq

private def box27686_31_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram72_run0 0 0 1 7 (-131267027983806) false).map Grid.toRows)
private def box27686_31_gram72_left : Option (Grid 12) := box27686_31_gram72_leftRows.map Grid.ofRows
private theorem box27686_31_gram72_left_eq : splitChild? row27686Orientation.signs box27686_31_gram72_run0 0 0 1 7 (-131267027983806) false = box27686_31_gram72_left := by decide +kernel

private def box27686_31_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram72_run0 0 0 1 7 (-131267027983806) true).map Grid.toRows)
private def box27686_31_gram72_right : Option (Grid 12) := box27686_31_gram72_rightRows.map Grid.ofRows
private theorem box27686_31_gram72_right_eq : splitChild? row27686Orientation.signs box27686_31_gram72_run0 0 0 1 7 (-131267027983806) true = box27686_31_gram72_right := by decide +kernel

private def box27686_31_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram72_left.bind (run row27686Orientation.signs 19 0xa094a0848493a9839873907380738091a04140319870974087a380a3a0739073a471a3717031))).map Grid.toRows)
private def box27686_31_gram73_run0 : Option (Grid 12) := box27686_31_gram73_run0Rows.map Grid.ofRows
private theorem box27686_31_gram73_run0_eq : (box27686_31_gram72_left.bind (run row27686Orientation.signs 19 0xa094a0848493a9839873907380738091a04140319870974087a380a3a0739073a471a3717031)) = box27686_31_gram73_run0 := by decide +kernel

private theorem box27686_31_gram73_run : box27686_31_gram72_left.bind (run row27686Orientation.signs 19 0xa094a0848493a9839873907380738091a04140319870974087a380a3a0739073a471a3717031) = box27686_31_gram73_run0 :=
  box27686_31_gram73_run0_eq

def box27686_31_gram73 : Tree 12 := .close 19 0xa094a0848493a9839873907380738091a04140319870974087a380a3a0739073a471a3717031
private theorem box27686_31_gram73_checked : box27686_31_gram73.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram72_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram73_run (by decide +kernel)

private def box27686_31_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram72_right.bind (run row27686Orientation.signs 7 0x73a887939871974087a3a3717031))).map Grid.toRows)
private def box27686_31_gram74_run0 : Option (Grid 12) := box27686_31_gram74_run0Rows.map Grid.ofRows
private theorem box27686_31_gram74_run0_eq : (box27686_31_gram72_right.bind (run row27686Orientation.signs 7 0x73a887939871974087a3a3717031)) = box27686_31_gram74_run0 := by decide +kernel

private theorem box27686_31_gram74_run : box27686_31_gram72_right.bind (run row27686Orientation.signs 7 0x73a887939871974087a3a3717031) = box27686_31_gram74_run0 :=
  box27686_31_gram74_run0_eq

def box27686_31_gram74 : Tree 12 := .close 7 0x73a887939871974087a3a3717031
private theorem box27686_31_gram74_checked : box27686_31_gram74.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram72_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram74_run (by decide +kernel)

def box27686_31_gram72 : Tree 12 := .split 3 0x917380919740 1 7 (-131267027983806) box27686_31_gram73 box27686_31_gram74
private theorem box27686_31_gram72_checked : box27686_31_gram72.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram68_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram72_run box27686_31_gram72_left_eq box27686_31_gram72_right_eq box27686_31_gram73_checked box27686_31_gram74_checked

def box27686_31_gram68 : Tree 12 := .split 6 0x974191434371437575a154a1 3 7 (-36345323343147) box27686_31_gram69 box27686_31_gram72
private theorem box27686_31_gram68_checked : box27686_31_gram68.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram64_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram68_run box27686_31_gram68_left_eq box27686_31_gram68_right_eq box27686_31_gram69_checked box27686_31_gram72_checked

def box27686_31_gram64 : Tree 12 := .split 3 0xa941a4717031 1 10 (97653386698533) box27686_31_gram65 box27686_31_gram68
private theorem box27686_31_gram64_checked : box27686_31_gram64.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram56_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram64_run box27686_31_gram64_left_eq box27686_31_gram64_right_eq box27686_31_gram65_checked box27686_31_gram68_checked

def box27686_31_gram56 : Tree 12 := .split 0 0x0 1 7 (-142471575078896) box27686_31_gram57 box27686_31_gram64
private theorem box27686_31_gram56_checked : box27686_31_gram56.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram52_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram56_run box27686_31_gram56_left_eq box27686_31_gram56_right_eq box27686_31_gram57_checked box27686_31_gram64_checked

def box27686_31_gram52 : Tree 12 := .split 0 0x0 3 7 (-48061712914222) box27686_31_gram53 box27686_31_gram56
private theorem box27686_31_gram52_checked : box27686_31_gram52.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram40_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram52_run box27686_31_gram52_left_eq box27686_31_gram52_right_eq box27686_31_gram53_checked box27686_31_gram56_checked

def box27686_31_gram40 : Tree 12 := .split 0 0x0 1 10 (75244292508352) box27686_31_gram41 box27686_31_gram52
private theorem box27686_31_gram40_checked : box27686_31_gram40.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram38_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram40_run box27686_31_gram40_left_eq box27686_31_gram40_right_eq box27686_31_gram41_checked box27686_31_gram52_checked

def box27686_31_gram38 : Tree 12 := .split 0 0x0 1 7 (-164880669269077) box27686_31_gram39 box27686_31_gram40
theorem box27686_31_gram38_checked : box27686_31_gram38.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram37_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram38_run box27686_31_gram38_left_eq box27686_31_gram38_right_eq box27686_31_gram39_checked box27686_31_gram40_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
