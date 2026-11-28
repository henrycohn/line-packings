module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box21.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box21.Bounds

/-! # Gram checks for row 27686 on coherence interval 21

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_21_gram311_run : box27686_21_gram291_right.bind (run row27686Orientation.signs 0 0x0) = box27686_21_gram291_right :=
  run_from_zero row27686Orientation.signs 0 box27686_21_gram291_right

private def box27686_21_gram311_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram291_right 0 0 1 10 (93538505663265) false).map Grid.toRows)
private def box27686_21_gram311_left : Option (Grid 12) := box27686_21_gram311_leftRows.map Grid.ofRows
private theorem box27686_21_gram311_left_eq : splitChild? row27686Orientation.signs box27686_21_gram291_right 0 0 1 10 (93538505663265) false = box27686_21_gram311_left := by decide +kernel

private def box27686_21_gram311_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram291_right 0 0 1 10 (93538505663265) true).map Grid.toRows)
private def box27686_21_gram311_right : Option (Grid 12) := box27686_21_gram311_rightRows.map Grid.ofRows
private theorem box27686_21_gram311_right_eq : splitChild? row27686Orientation.signs box27686_21_gram291_right 0 0 1 10 (93538505663265) true = box27686_21_gram311_right := by decide +kernel

private theorem box27686_21_gram312_run : box27686_21_gram311_left.bind (run row27686Orientation.signs 0 0x0) = box27686_21_gram311_left :=
  run_from_zero row27686Orientation.signs 0 box27686_21_gram311_left

private def box27686_21_gram312_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram311_left 0 0 1 7 (-93538505663266) false).map Grid.toRows)
private def box27686_21_gram312_left : Option (Grid 12) := box27686_21_gram312_leftRows.map Grid.ofRows
private theorem box27686_21_gram312_left_eq : splitChild? row27686Orientation.signs box27686_21_gram311_left 0 0 1 7 (-93538505663266) false = box27686_21_gram312_left := by decide +kernel

private def box27686_21_gram312_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram311_left 0 0 1 7 (-93538505663266) true).map Grid.toRows)
private def box27686_21_gram312_right : Option (Grid 12) := box27686_21_gram312_rightRows.map Grid.ofRows
private theorem box27686_21_gram312_right_eq : splitChild? row27686Orientation.signs box27686_21_gram311_left 0 0 1 7 (-93538505663266) true = box27686_21_gram312_right := by decide +kernel

private def box27686_21_gram313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram312_left.bind (run row27686Orientation.signs 23 0x973171949174978387a191809840981084a78173807387a187a3a3414031849391434371437575a154a1a4717031))).map Grid.toRows)
private def box27686_21_gram313_run0 : Option (Grid 12) := box27686_21_gram313_run0Rows.map Grid.ofRows
private theorem box27686_21_gram313_run0_eq : (box27686_21_gram312_left.bind (run row27686Orientation.signs 23 0x973171949174978387a191809840981084a78173807387a187a3a3414031849391434371437575a154a1a4717031)) = box27686_21_gram313_run0 := by decide +kernel

private theorem box27686_21_gram313_run : box27686_21_gram312_left.bind (run row27686Orientation.signs 23 0x973171949174978387a191809840981084a78173807387a187a3a3414031849391434371437575a154a1a4717031) = box27686_21_gram313_run0 :=
  box27686_21_gram313_run0_eq

def box27686_21_gram313 : Tree 12 := .close 23 0x973171949174978387a191809840981084a78173807387a187a3a3414031849391434371437575a154a1a4717031
private theorem box27686_21_gram313_checked : box27686_21_gram313.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram312_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram313_run (by decide +kernel)

private def box27686_21_gram314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram312_right.bind (run row27686Orientation.signs 32 0x93a8a398a387987387a18791a981a971973171949174819397839873917387a1973191749783817387a1984098108173807387a1847184738173914387a14371437587a375a154a1a471a3717031))).map Grid.toRows)
private def box27686_21_gram314_run0 : Option (Grid 12) := box27686_21_gram314_run0Rows.map Grid.ofRows
private theorem box27686_21_gram314_run0_eq : (box27686_21_gram312_right.bind (run row27686Orientation.signs 32 0x93a8a398a387987387a18791a981a971973171949174819397839873917387a1973191749783817387a1984098108173807387a1847184738173914387a14371437587a375a154a1a471a3717031)) = box27686_21_gram314_run0 := by decide +kernel

private def box27686_21_gram314_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram314_run0.bind (run row27686Orientation.signs 7 0x93a8a398a387987387a18791a981))).map Grid.toRows)
private def box27686_21_gram314_run32 : Option (Grid 12) := box27686_21_gram314_run32Rows.map Grid.ofRows
private theorem box27686_21_gram314_run32_eq : (box27686_21_gram314_run0.bind (run row27686Orientation.signs 7 0x93a8a398a387987387a18791a981)) = box27686_21_gram314_run32 := by decide +kernel

private theorem box27686_21_gram314_run : box27686_21_gram312_right.bind (run row27686Orientation.signs 39 0x93a8a398a387987387a18791a981a971973171949174819397839873917387a1973191749783817387a1984098108173807387a1847184738173914387a14371437587a375a154a1a471a3717031) = box27686_21_gram314_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x93a8a398a387987387a18791a981a971973171949174819397839873917387a1973191749783817387a1984098108173807387a1847184738173914387a14371437587a375a154a1a471a3717031 box27686_21_gram314_run0_eq (box27686_21_gram314_run32_eq)

def box27686_21_gram314 : Tree 12 := .close 39 0x93a8a398a387987387a18791a981a971973171949174819397839873917387a1973191749783817387a1984098108173807387a1847184738173914387a14371437587a375a154a1a471a3717031
private theorem box27686_21_gram314_checked : box27686_21_gram314.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram312_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram314_run (by decide +kernel)

def box27686_21_gram312 : Tree 12 := .split 0 0x0 1 7 (-93538505663266) box27686_21_gram313 box27686_21_gram314
private theorem box27686_21_gram312_checked : box27686_21_gram312.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram311_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram312_run box27686_21_gram312_left_eq box27686_21_gram312_right_eq box27686_21_gram313_checked box27686_21_gram314_checked

private def box27686_21_gram315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram311_right.bind (run row27686Orientation.signs 4 0x437575a154a1a471))).map Grid.toRows)
private def box27686_21_gram315_run0 : Option (Grid 12) := box27686_21_gram315_run0Rows.map Grid.ofRows
private theorem box27686_21_gram315_run0_eq : (box27686_21_gram311_right.bind (run row27686Orientation.signs 4 0x437575a154a1a471)) = box27686_21_gram315_run0 := by decide +kernel

private theorem box27686_21_gram315_run : box27686_21_gram311_right.bind (run row27686Orientation.signs 4 0x437575a154a1a471) = box27686_21_gram315_run0 :=
  box27686_21_gram315_run0_eq

private def box27686_21_gram315_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram315_run0 0 0 1 7 (-93538505663266) false).map Grid.toRows)
private def box27686_21_gram315_left : Option (Grid 12) := box27686_21_gram315_leftRows.map Grid.ofRows
private theorem box27686_21_gram315_left_eq : splitChild? row27686Orientation.signs box27686_21_gram315_run0 0 0 1 7 (-93538505663266) false = box27686_21_gram315_left := by decide +kernel

private def box27686_21_gram315_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram315_run0 0 0 1 7 (-93538505663266) true).map Grid.toRows)
private def box27686_21_gram315_right : Option (Grid 12) := box27686_21_gram315_rightRows.map Grid.ofRows
private theorem box27686_21_gram315_right_eq : splitChild? row27686Orientation.signs box27686_21_gram315_run0 0 0 1 7 (-93538505663266) true = box27686_21_gram315_right := by decide +kernel

private def box27686_21_gram316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram315_left.bind (run row27686Orientation.signs 3 0xa341a4714371))).map Grid.toRows)
private def box27686_21_gram316_run0 : Option (Grid 12) := box27686_21_gram316_run0Rows.map Grid.ofRows
private theorem box27686_21_gram316_run0_eq : (box27686_21_gram315_left.bind (run row27686Orientation.signs 3 0xa341a4714371)) = box27686_21_gram316_run0 := by decide +kernel

private theorem box27686_21_gram316_run : box27686_21_gram315_left.bind (run row27686Orientation.signs 3 0xa341a4714371) = box27686_21_gram316_run0 :=
  box27686_21_gram316_run0_eq

private def box27686_21_gram316_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram316_run0 0 0 3 7 (6139022941609) false).map Grid.toRows)
private def box27686_21_gram316_left : Option (Grid 12) := box27686_21_gram316_leftRows.map Grid.ofRows
private theorem box27686_21_gram316_left_eq : splitChild? row27686Orientation.signs box27686_21_gram316_run0 0 0 3 7 (6139022941609) false = box27686_21_gram316_left := by decide +kernel

private def box27686_21_gram316_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram316_run0 0 0 3 7 (6139022941609) true).map Grid.toRows)
private def box27686_21_gram316_right : Option (Grid 12) := box27686_21_gram316_rightRows.map Grid.ofRows
private theorem box27686_21_gram316_right_eq : splitChild? row27686Orientation.signs box27686_21_gram316_run0 0 0 3 7 (6139022941609) true = box27686_21_gram316_right := by decide +kernel

private def box27686_21_gram317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram316_left.bind (run row27686Orientation.signs 5 0x87a39143a37143717031))).map Grid.toRows)
private def box27686_21_gram317_run0 : Option (Grid 12) := box27686_21_gram317_run0Rows.map Grid.ofRows
private theorem box27686_21_gram317_run0_eq : (box27686_21_gram316_left.bind (run row27686Orientation.signs 5 0x87a39143a37143717031)) = box27686_21_gram317_run0 := by decide +kernel

private theorem box27686_21_gram317_run : box27686_21_gram316_left.bind (run row27686Orientation.signs 5 0x87a39143a37143717031) = box27686_21_gram317_run0 :=
  box27686_21_gram317_run0_eq

private def box27686_21_gram317_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram317_run0 0 0 1 10 (104969822908416) false).map Grid.toRows)
private def box27686_21_gram317_left : Option (Grid 12) := box27686_21_gram317_leftRows.map Grid.ofRows
private theorem box27686_21_gram317_left_eq : splitChild? row27686Orientation.signs box27686_21_gram317_run0 0 0 1 10 (104969822908416) false = box27686_21_gram317_left := by decide +kernel

private def box27686_21_gram317_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram317_run0 0 0 1 10 (104969822908416) true).map Grid.toRows)
private def box27686_21_gram317_right : Option (Grid 12) := box27686_21_gram317_rightRows.map Grid.ofRows
private theorem box27686_21_gram317_right_eq : splitChild? row27686Orientation.signs box27686_21_gram317_run0 0 0 1 10 (104969822908416) true = box27686_21_gram317_right := by decide +kernel

private def box27686_21_gram318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram317_left.bind (run row27686Orientation.signs 9 0x981091749783807387a198108173807387a1))).map Grid.toRows)
private def box27686_21_gram318_run0 : Option (Grid 12) := box27686_21_gram318_run0Rows.map Grid.ofRows
private theorem box27686_21_gram318_run0_eq : (box27686_21_gram317_left.bind (run row27686Orientation.signs 9 0x981091749783807387a198108173807387a1)) = box27686_21_gram318_run0 := by decide +kernel

private theorem box27686_21_gram318_run : box27686_21_gram317_left.bind (run row27686Orientation.signs 9 0x981091749783807387a198108173807387a1) = box27686_21_gram318_run0 :=
  box27686_21_gram318_run0_eq

def box27686_21_gram318 : Tree 12 := .close 9 0x981091749783807387a198108173807387a1
private theorem box27686_21_gram318_checked : box27686_21_gram318.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram317_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram318_run (by decide +kernel)

private def box27686_21_gram319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram317_right.bind (run row27686Orientation.signs 32 0x97a1a981a97197318190981081a77194917487939783908398739173807387a1809197319174978398739173817387a187419731917484939783817387a18471981084738173807387a1))).map Grid.toRows)
private def box27686_21_gram319_run0 : Option (Grid 12) := box27686_21_gram319_run0Rows.map Grid.ofRows
private theorem box27686_21_gram319_run0_eq : (box27686_21_gram317_right.bind (run row27686Orientation.signs 32 0x97a1a981a97197318190981081a77194917487939783908398739173807387a1809197319174978398739173817387a187419731917484939783817387a18471981084738173807387a1)) = box27686_21_gram319_run0 := by decide +kernel

private def box27686_21_gram319_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram319_run0.bind (run row27686Orientation.signs 5 0x97a1a981a97197318190))).map Grid.toRows)
private def box27686_21_gram319_run32 : Option (Grid 12) := box27686_21_gram319_run32Rows.map Grid.ofRows
private theorem box27686_21_gram319_run32_eq : (box27686_21_gram319_run0.bind (run row27686Orientation.signs 5 0x97a1a981a97197318190)) = box27686_21_gram319_run32 := by decide +kernel

private theorem box27686_21_gram319_run : box27686_21_gram317_right.bind (run row27686Orientation.signs 37 0x97a1a981a97197318190981081a77194917487939783908398739173807387a1809197319174978398739173817387a187419731917484939783817387a18471981084738173807387a1) = box27686_21_gram319_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x97a1a981a97197318190981081a77194917487939783908398739173807387a1809197319174978398739173817387a187419731917484939783817387a18471981084738173807387a1 box27686_21_gram319_run0_eq (box27686_21_gram319_run32_eq)

def box27686_21_gram319 : Tree 12 := .close 37 0x97a1a981a97197318190981081a77194917487939783908398739173807387a1809197319174978398739173817387a187419731917484939783817387a18471981084738173807387a1
private theorem box27686_21_gram319_checked : box27686_21_gram319.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram317_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram319_run (by decide +kernel)

def box27686_21_gram317 : Tree 12 := .split 5 0x87a39143a37143717031 1 10 (104969822908416) box27686_21_gram318 box27686_21_gram319
private theorem box27686_21_gram317_checked : box27686_21_gram317.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram316_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram317_run box27686_21_gram317_left_eq box27686_21_gram317_right_eq box27686_21_gram318_checked box27686_21_gram319_checked

private def box27686_21_gram320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram316_right.bind (run row27686Orientation.signs 26 0x987387a1973171a891748793819397839873917387a1973181909810917497839810917497839810807387a187a39143a3717031))).map Grid.toRows)
private def box27686_21_gram320_run0 : Option (Grid 12) := box27686_21_gram320_run0Rows.map Grid.ofRows
private theorem box27686_21_gram320_run0_eq : (box27686_21_gram316_right.bind (run row27686Orientation.signs 26 0x987387a1973171a891748793819397839873917387a1973181909810917497839810917497839810807387a187a39143a3717031)) = box27686_21_gram320_run0 := by decide +kernel

private theorem box27686_21_gram320_run : box27686_21_gram316_right.bind (run row27686Orientation.signs 26 0x987387a1973171a891748793819397839873917387a1973181909810917497839810917497839810807387a187a39143a3717031) = box27686_21_gram320_run0 :=
  box27686_21_gram320_run0_eq

def box27686_21_gram320 : Tree 12 := .close 26 0x987387a1973171a891748793819397839873917387a1973181909810917497839810917497839810807387a187a39143a3717031
private theorem box27686_21_gram320_checked : box27686_21_gram320.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram316_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram320_run (by decide +kernel)

def box27686_21_gram316 : Tree 12 := .split 3 0xa341a4714371 3 7 (6139022941609) box27686_21_gram317 box27686_21_gram320
private theorem box27686_21_gram316_checked : box27686_21_gram316.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram315_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram316_run box27686_21_gram316_left_eq box27686_21_gram316_right_eq box27686_21_gram317_checked box27686_21_gram320_checked

private theorem box27686_21_gram321_run : box27686_21_gram315_right.bind (run row27686Orientation.signs 0 0x0) = box27686_21_gram315_right :=
  run_from_zero row27686Orientation.signs 0 box27686_21_gram315_right

private def box27686_21_gram321_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram315_right 0 0 3 7 (6139022941609) false).map Grid.toRows)
private def box27686_21_gram321_left : Option (Grid 12) := box27686_21_gram321_leftRows.map Grid.ofRows
private theorem box27686_21_gram321_left_eq : splitChild? row27686Orientation.signs box27686_21_gram315_right 0 0 3 7 (6139022941609) false = box27686_21_gram321_left := by decide +kernel

private def box27686_21_gram321_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram315_right 0 0 3 7 (6139022941609) true).map Grid.toRows)
private def box27686_21_gram321_right : Option (Grid 12) := box27686_21_gram321_rightRows.map Grid.ofRows
private theorem box27686_21_gram321_right_eq : splitChild? row27686Orientation.signs box27686_21_gram315_right 0 0 3 7 (6139022941609) true = box27686_21_gram321_right := by decide +kernel

private def box27686_21_gram322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram321_left.bind (run row27686Orientation.signs 32 0x849384738173807387a19840849384738173807387a198408173807387a18473817387a18493817387a1817387a1817387a1213098108173807387a14031327087a39143a37143717031))).map Grid.toRows)
private def box27686_21_gram322_run0 : Option (Grid 12) := box27686_21_gram322_run0Rows.map Grid.ofRows
private theorem box27686_21_gram322_run0_eq : (box27686_21_gram321_left.bind (run row27686Orientation.signs 32 0x849384738173807387a19840849384738173807387a198408173807387a18473817387a18493817387a1817387a1817387a1213098108173807387a14031327087a39143a37143717031)) = box27686_21_gram322_run0 := by decide +kernel

private def box27686_21_gram322_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram322_run0.bind (run row27686Orientation.signs 5 0x849384738173807387a1))).map Grid.toRows)
private def box27686_21_gram322_run32 : Option (Grid 12) := box27686_21_gram322_run32Rows.map Grid.ofRows
private theorem box27686_21_gram322_run32_eq : (box27686_21_gram322_run0.bind (run row27686Orientation.signs 5 0x849384738173807387a1)) = box27686_21_gram322_run32 := by decide +kernel

private theorem box27686_21_gram322_run : box27686_21_gram321_left.bind (run row27686Orientation.signs 37 0x849384738173807387a19840849384738173807387a198408173807387a18473817387a18493817387a1817387a1817387a1213098108173807387a14031327087a39143a37143717031) = box27686_21_gram322_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x849384738173807387a19840849384738173807387a198408173807387a18473817387a18493817387a1817387a1817387a1213098108173807387a14031327087a39143a37143717031 box27686_21_gram322_run0_eq (box27686_21_gram322_run32_eq)

private def box27686_21_gram322_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram322_run32 0 0 1 7 (-82107188418115) false).map Grid.toRows)
private def box27686_21_gram322_left : Option (Grid 12) := box27686_21_gram322_leftRows.map Grid.ofRows
private theorem box27686_21_gram322_left_eq : splitChild? row27686Orientation.signs box27686_21_gram322_run32 0 0 1 7 (-82107188418115) false = box27686_21_gram322_left := by decide +kernel

private def box27686_21_gram322_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram322_run32 0 0 1 7 (-82107188418115) true).map Grid.toRows)
private def box27686_21_gram322_right : Option (Grid 12) := box27686_21_gram322_rightRows.map Grid.ofRows
private theorem box27686_21_gram322_right_eq : splitChild? row27686Orientation.signs box27686_21_gram322_run32 0 0 1 7 (-82107188418115) true = box27686_21_gram322_right := by decide +kernel

private def box27686_21_gram323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram322_left.bind (run row27686Orientation.signs 32 0x52b6b573b2735273b753b781b398b198b7949174b1939783987387a19731b39891749783817387a1537187413270984084938173807387a175a18471437170319840))).map Grid.toRows)
private def box27686_21_gram323_run0 : Option (Grid 12) := box27686_21_gram323_run0Rows.map Grid.ofRows
private theorem box27686_21_gram323_run0_eq : (box27686_21_gram322_left.bind (run row27686Orientation.signs 32 0x52b6b573b2735273b753b781b398b198b7949174b1939783987387a19731b39891749783817387a1537187413270984084938173807387a175a18471437170319840)) = box27686_21_gram323_run0 := by decide +kernel

private def box27686_21_gram323_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram323_run0.bind (run row27686Orientation.signs 1 0x52b6))).map Grid.toRows)
private def box27686_21_gram323_run32 : Option (Grid 12) := box27686_21_gram323_run32Rows.map Grid.ofRows
private theorem box27686_21_gram323_run32_eq : (box27686_21_gram323_run0.bind (run row27686Orientation.signs 1 0x52b6)) = box27686_21_gram323_run32 := by decide +kernel

private theorem box27686_21_gram323_run : box27686_21_gram322_left.bind (run row27686Orientation.signs 33 0x52b6b573b2735273b753b781b398b198b7949174b1939783987387a19731b39891749783817387a1537187413270984084938173807387a175a18471437170319840) = box27686_21_gram323_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x52b6b573b2735273b753b781b398b198b7949174b1939783987387a19731b39891749783817387a1537187413270984084938173807387a175a18471437170319840 box27686_21_gram323_run0_eq (box27686_21_gram323_run32_eq)

def box27686_21_gram323 : Tree 12 := .close 33 0x52b6b573b2735273b753b781b398b198b7949174b1939783987387a19731b39891749783817387a1537187413270984084938173807387a175a18471437170319840
private theorem box27686_21_gram323_checked : box27686_21_gram323.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram322_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram323_run (by decide +kernel)

private def box27686_21_gram324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram322_right.bind (run row27686Orientation.signs 32 0x76b376939673b7536352763296a1a981b781a9719731321063b996b8b398b19861a5a6859174b1939783987385735273917381732173a653635287a18571874197318621213063203210b398b7949174978382735273817321736152605287a18741984021303210527381732173807387a18471874150312130321084938173217387a1847153718741327098402130321084938173217387a175a18471a371437170319840))).map Grid.toRows)
private def box27686_21_gram324_run0 : Option (Grid 12) := box27686_21_gram324_run0Rows.map Grid.ofRows
private theorem box27686_21_gram324_run0_eq : (box27686_21_gram322_right.bind (run row27686Orientation.signs 32 0x76b376939673b7536352763296a1a981b781a9719731321063b996b8b398b19861a5a6859174b1939783987385735273917381732173a653635287a18571874197318621213063203210b398b7949174978382735273817321736152605287a18741984021303210527381732173807387a18471874150312130321084938173217387a1847153718741327098402130321084938173217387a175a18471a371437170319840)) = box27686_21_gram324_run0 := by decide +kernel

private def box27686_21_gram324_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram324_run0.bind (run row27686Orientation.signs 32 0x76b376939673b7536352763296a1a981b781a9719731321063b996b8b398b19861a5a6859174b1939783987385735273917381732173a653635287a18571874197318621213063203210b398b7949174978382735273817321736152605287a1874198402130))).map Grid.toRows)
private def box27686_21_gram324_run32 : Option (Grid 12) := box27686_21_gram324_run32Rows.map Grid.ofRows
private theorem box27686_21_gram324_run32_eq : (box27686_21_gram324_run0.bind (run row27686Orientation.signs 32 0x76b376939673b7536352763296a1a981b781a9719731321063b996b8b398b19861a5a6859174b1939783987385735273917381732173a653635287a18571874197318621213063203210b398b7949174978382735273817321736152605287a1874198402130)) = box27686_21_gram324_run32 := by decide +kernel

private def box27686_21_gram324_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram324_run32.bind (run row27686Orientation.signs 19 0x76b376939673b7536352763296a1a981b781a9719731321063b996b8b398b19861a5a6859174))).map Grid.toRows)
private def box27686_21_gram324_run64 : Option (Grid 12) := box27686_21_gram324_run64Rows.map Grid.ofRows
private theorem box27686_21_gram324_run64_eq : (box27686_21_gram324_run32.bind (run row27686Orientation.signs 19 0x76b376939673b7536352763296a1a981b781a9719731321063b996b8b398b19861a5a6859174)) = box27686_21_gram324_run64 := by decide +kernel

private theorem box27686_21_gram324_run : box27686_21_gram322_right.bind (run row27686Orientation.signs 83 0x76b376939673b7536352763296a1a981b781a9719731321063b996b8b398b19861a5a6859174b1939783987385735273917381732173a653635287a18571874197318621213063203210b398b7949174978382735273817321736152605287a18741984021303210527381732173807387a18471874150312130321084938173217387a1847153718741327098402130321084938173217387a175a18471a371437170319840) = box27686_21_gram324_run64 :=
  run_from_eq row27686Orientation.signs 32 51 0x76b376939673b7536352763296a1a981b781a9719731321063b996b8b398b19861a5a6859174b1939783987385735273917381732173a653635287a18571874197318621213063203210b398b7949174978382735273817321736152605287a18741984021303210527381732173807387a18471874150312130321084938173217387a1847153718741327098402130321084938173217387a175a18471a371437170319840 box27686_21_gram324_run0_eq (run_from_eq row27686Orientation.signs 32 19 0x76b376939673b7536352763296a1a981b781a9719731321063b996b8b398b19861a5a6859174b1939783987385735273917381732173a653635287a18571874197318621213063203210b398b7949174978382735273817321736152605287a1874198402130 box27686_21_gram324_run32_eq (box27686_21_gram324_run64_eq))

def box27686_21_gram324 : Tree 12 := .close 83 0x76b376939673b7536352763296a1a981b781a9719731321063b996b8b398b19861a5a6859174b1939783987385735273917381732173a653635287a18571874197318621213063203210b398b7949174978382735273817321736152605287a18741984021303210527381732173807387a18471874150312130321084938173217387a1847153718741327098402130321084938173217387a175a18471a371437170319840
private theorem box27686_21_gram324_checked : box27686_21_gram324.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram322_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram324_run (by decide +kernel)

def box27686_21_gram322 : Tree 12 := .split 37 0x849384738173807387a19840849384738173807387a198408173807387a18473817387a18493817387a1817387a1817387a1213098108173807387a14031327087a39143a37143717031 1 7 (-82107188418115) box27686_21_gram323 box27686_21_gram324
private theorem box27686_21_gram322_checked : box27686_21_gram322.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram321_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram322_run box27686_21_gram322_left_eq box27686_21_gram322_right_eq box27686_21_gram323_checked box27686_21_gram324_checked

private def box27686_21_gram325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram321_right.bind (run row27686Orientation.signs 32 0x849384738173807387a19840849384738173807387a198408173807387a18493817387a1984084938173807387a198408493817387a18473817387a1817387a198108173807387a1403187a39143a37143717031))).map Grid.toRows)
private def box27686_21_gram325_run0 : Option (Grid 12) := box27686_21_gram325_run0Rows.map Grid.ofRows
private theorem box27686_21_gram325_run0_eq : (box27686_21_gram321_right.bind (run row27686Orientation.signs 32 0x849384738173807387a19840849384738173807387a198408173807387a18493817387a1984084938173807387a198408493817387a18473817387a1817387a198108173807387a1403187a39143a37143717031)) = box27686_21_gram325_run0 := by decide +kernel

private def box27686_21_gram325_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram325_run0.bind (run row27686Orientation.signs 10 0x849384738173807387a198408493847381738073))).map Grid.toRows)
private def box27686_21_gram325_run32 : Option (Grid 12) := box27686_21_gram325_run32Rows.map Grid.ofRows
private theorem box27686_21_gram325_run32_eq : (box27686_21_gram325_run0.bind (run row27686Orientation.signs 10 0x849384738173807387a198408493847381738073)) = box27686_21_gram325_run32 := by decide +kernel

private theorem box27686_21_gram325_run : box27686_21_gram321_right.bind (run row27686Orientation.signs 42 0x849384738173807387a19840849384738173807387a198408173807387a18493817387a1984084938173807387a198408493817387a18473817387a1817387a198108173807387a1403187a39143a37143717031) = box27686_21_gram325_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x849384738173807387a19840849384738173807387a198408173807387a18493817387a1984084938173807387a198408493817387a18473817387a1817387a198108173807387a1403187a39143a37143717031 box27686_21_gram325_run0_eq (box27686_21_gram325_run32_eq)

private def box27686_21_gram325_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram325_run32 0 0 1 7 (-82107188418115) false).map Grid.toRows)
private def box27686_21_gram325_left : Option (Grid 12) := box27686_21_gram325_leftRows.map Grid.ofRows
private theorem box27686_21_gram325_left_eq : splitChild? row27686Orientation.signs box27686_21_gram325_run32 0 0 1 7 (-82107188418115) false = box27686_21_gram325_left := by decide +kernel

private def box27686_21_gram325_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram325_run32 0 0 1 7 (-82107188418115) true).map Grid.toRows)
private def box27686_21_gram325_right : Option (Grid 12) := box27686_21_gram325_rightRows.map Grid.ofRows
private theorem box27686_21_gram325_right_eq : splitChild? row27686Orientation.signs box27686_21_gram325_run32 0 0 1 7 (-82107188418115) true = box27686_21_gram325_right := by decide +kernel

private def box27686_21_gram326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram325_left.bind (run row27686Orientation.signs 32 0x7193978387a1819098109174978390839873807387a180919731917497839173817387a1874184a09810849397838173a0738073914387a1a471a371437170319840))).map Grid.toRows)
private def box27686_21_gram326_run0 : Option (Grid 12) := box27686_21_gram326_run0Rows.map Grid.ofRows
private theorem box27686_21_gram326_run0_eq : (box27686_21_gram325_left.bind (run row27686Orientation.signs 32 0x7193978387a1819098109174978390839873807387a180919731917497839173817387a1874184a09810849397838173a0738073914387a1a471a371437170319840)) = box27686_21_gram326_run0 := by decide +kernel

private def box27686_21_gram326_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram326_run0.bind (run row27686Orientation.signs 1 0x7193))).map Grid.toRows)
private def box27686_21_gram326_run32 : Option (Grid 12) := box27686_21_gram326_run32Rows.map Grid.ofRows
private theorem box27686_21_gram326_run32_eq : (box27686_21_gram326_run0.bind (run row27686Orientation.signs 1 0x7193)) = box27686_21_gram326_run32 := by decide +kernel

private theorem box27686_21_gram326_run : box27686_21_gram325_left.bind (run row27686Orientation.signs 33 0x7193978387a1819098109174978390839873807387a180919731917497839173817387a1874184a09810849397838173a0738073914387a1a471a371437170319840) = box27686_21_gram326_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x7193978387a1819098109174978390839873807387a180919731917497839173817387a1874184a09810849397838173a0738073914387a1a471a371437170319840 box27686_21_gram326_run0_eq (box27686_21_gram326_run32_eq)

def box27686_21_gram326 : Tree 12 := .close 33 0x7193978387a1819098109174978390839873807387a180919731917497839173817387a1874184a09810849397838173a0738073914387a1a471a371437170319840
private theorem box27686_21_gram326_checked : box27686_21_gram326.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram325_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram326_run (by decide +kernel)

private def box27686_21_gram327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram325_right.bind (run row27686Orientation.signs 32 0xb265b573b2735273b753b7818741849032709810b398b198b79470949174b1939783908398738173807387a18091973191749783817387a18741817387a1847187418493817387a1847153718741403198108493847381738073914387a175a1437170319840))).map Grid.toRows)
private def box27686_21_gram327_run0 : Option (Grid 12) := box27686_21_gram327_run0Rows.map Grid.ofRows
private theorem box27686_21_gram327_run0_eq : (box27686_21_gram325_right.bind (run row27686Orientation.signs 32 0xb265b573b2735273b753b7818741849032709810b398b198b79470949174b1939783908398738173807387a18091973191749783817387a18741817387a1847187418493817387a1847153718741403198108493847381738073914387a175a1437170319840)) = box27686_21_gram327_run0 := by decide +kernel

private def box27686_21_gram327_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram327_run0.bind (run row27686Orientation.signs 19 0xb265b573b2735273b753b7818741849032709810b398b198b79470949174b193978390839873))).map Grid.toRows)
private def box27686_21_gram327_run32 : Option (Grid 12) := box27686_21_gram327_run32Rows.map Grid.ofRows
private theorem box27686_21_gram327_run32_eq : (box27686_21_gram327_run0.bind (run row27686Orientation.signs 19 0xb265b573b2735273b753b7818741849032709810b398b198b79470949174b193978390839873)) = box27686_21_gram327_run32 := by decide +kernel

private theorem box27686_21_gram327_run : box27686_21_gram325_right.bind (run row27686Orientation.signs 51 0xb265b573b2735273b753b7818741849032709810b398b198b79470949174b1939783908398738173807387a18091973191749783817387a18741817387a1847187418493817387a1847153718741403198108493847381738073914387a175a1437170319840) = box27686_21_gram327_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0xb265b573b2735273b753b7818741849032709810b398b198b79470949174b1939783908398738173807387a18091973191749783817387a18741817387a1847187418493817387a1847153718741403198108493847381738073914387a175a1437170319840 box27686_21_gram327_run0_eq (box27686_21_gram327_run32_eq)

def box27686_21_gram327 : Tree 12 := .close 51 0xb265b573b2735273b753b7818741849032709810b398b198b79470949174b1939783908398738173807387a18091973191749783817387a18741817387a1847187418493817387a1847153718741403198108493847381738073914387a175a1437170319840
private theorem box27686_21_gram327_checked : box27686_21_gram327.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram325_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram327_run (by decide +kernel)

def box27686_21_gram325 : Tree 12 := .split 42 0x849384738173807387a19840849384738173807387a198408173807387a18493817387a1984084938173807387a198408493817387a18473817387a1817387a198108173807387a1403187a39143a37143717031 1 7 (-82107188418115) box27686_21_gram326 box27686_21_gram327
private theorem box27686_21_gram325_checked : box27686_21_gram325.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram321_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram325_run box27686_21_gram325_left_eq box27686_21_gram325_right_eq box27686_21_gram326_checked box27686_21_gram327_checked

def box27686_21_gram321 : Tree 12 := .split 0 0x0 3 7 (6139022941609) box27686_21_gram322 box27686_21_gram325
private theorem box27686_21_gram321_checked : box27686_21_gram321.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram315_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram321_run box27686_21_gram321_left_eq box27686_21_gram321_right_eq box27686_21_gram322_checked box27686_21_gram325_checked

def box27686_21_gram315 : Tree 12 := .split 4 0x437575a154a1a471 1 7 (-93538505663266) box27686_21_gram316 box27686_21_gram321
private theorem box27686_21_gram315_checked : box27686_21_gram315.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram311_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram315_run box27686_21_gram315_left_eq box27686_21_gram315_right_eq box27686_21_gram316_checked box27686_21_gram321_checked

def box27686_21_gram311 : Tree 12 := .split 0 0x0 1 10 (93538505663265) box27686_21_gram312 box27686_21_gram315
theorem box27686_21_gram311_checked : box27686_21_gram311.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram291_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram311_run box27686_21_gram311_left_eq box27686_21_gram311_right_eq box27686_21_gram312_checked box27686_21_gram315_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
