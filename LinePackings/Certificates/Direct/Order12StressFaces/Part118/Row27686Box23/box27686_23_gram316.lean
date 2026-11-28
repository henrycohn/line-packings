module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box23.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box23.Bounds

/-! # Gram checks for row 27686 on coherence interval 23

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_23_gram316_run : box27686_23_gram315_left.bind (run row27686Orientation.signs 0 0x0) = box27686_23_gram315_left :=
  run_from_zero row27686Orientation.signs 0 box27686_23_gram315_left

private def box27686_23_gram316_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram315_left 0 0 3 7 (-4830060132401) false).map Grid.toRows)
private def box27686_23_gram316_left : Option (Grid 12) := box27686_23_gram316_leftRows.map Grid.ofRows
private theorem box27686_23_gram316_left_eq : splitChild? row27686Orientation.signs box27686_23_gram315_left 0 0 3 7 (-4830060132401) false = box27686_23_gram316_left := by decide +kernel

private def box27686_23_gram316_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram315_left 0 0 3 7 (-4830060132401) true).map Grid.toRows)
private def box27686_23_gram316_right : Option (Grid 12) := box27686_23_gram316_rightRows.map Grid.ofRows
private theorem box27686_23_gram316_right_eq : splitChild? row27686Orientation.signs box27686_23_gram315_left 0 0 3 7 (-4830060132401) true = box27686_23_gram316_right := by decide +kernel

private theorem box27686_23_gram317_run : box27686_23_gram316_left.bind (run row27686Orientation.signs 0 0x0) = box27686_23_gram316_left :=
  run_from_zero row27686Orientation.signs 0 box27686_23_gram316_left

private def box27686_23_gram317_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram316_left 0 0 1 7 (-94359057447180) false).map Grid.toRows)
private def box27686_23_gram317_left : Option (Grid 12) := box27686_23_gram317_leftRows.map Grid.ofRows
private theorem box27686_23_gram317_left_eq : splitChild? row27686Orientation.signs box27686_23_gram316_left 0 0 1 7 (-94359057447180) false = box27686_23_gram317_left := by decide +kernel

private def box27686_23_gram317_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram316_left 0 0 1 7 (-94359057447180) true).map Grid.toRows)
private def box27686_23_gram317_right : Option (Grid 12) := box27686_23_gram317_rightRows.map Grid.ofRows
private theorem box27686_23_gram317_right_eq : splitChild? row27686Orientation.signs box27686_23_gram316_left 0 0 1 7 (-94359057447180) true = box27686_23_gram317_right := by decide +kernel

private def box27686_23_gram318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram317_left.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_23_gram318_run0 : Option (Grid 12) := box27686_23_gram318_run0Rows.map Grid.ofRows
private theorem box27686_23_gram318_run0_eq : (box27686_23_gram317_left.bind (run row27686Orientation.signs 1 0x7031)) = box27686_23_gram318_run0 := by decide +kernel

private theorem box27686_23_gram318_run : box27686_23_gram317_left.bind (run row27686Orientation.signs 1 0x7031) = box27686_23_gram318_run0 :=
  box27686_23_gram318_run0_eq

private def box27686_23_gram318_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram318_run0 0 0 1 10 (48814234817367) false).map Grid.toRows)
private def box27686_23_gram318_left : Option (Grid 12) := box27686_23_gram318_leftRows.map Grid.ofRows
private theorem box27686_23_gram318_left_eq : splitChild? row27686Orientation.signs box27686_23_gram318_run0 0 0 1 10 (48814234817367) false = box27686_23_gram318_left := by decide +kernel

private def box27686_23_gram318_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram318_run0 0 0 1 10 (48814234817367) true).map Grid.toRows)
private def box27686_23_gram318_right : Option (Grid 12) := box27686_23_gram318_rightRows.map Grid.ofRows
private theorem box27686_23_gram318_right_eq : splitChild? row27686Orientation.signs box27686_23_gram318_run0 0 0 1 10 (48814234817367) true = box27686_23_gram318_right := by decide +kernel

private def box27686_23_gram319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram318_left.bind (run row27686Orientation.signs 14 0x817484909840849387a14381983084a78173807387a187a3a471a371))).map Grid.toRows)
private def box27686_23_gram319_run0 : Option (Grid 12) := box27686_23_gram319_run0Rows.map Grid.ofRows
private theorem box27686_23_gram319_run0_eq : (box27686_23_gram318_left.bind (run row27686Orientation.signs 14 0x817484909840849387a14381983084a78173807387a187a3a471a371)) = box27686_23_gram319_run0 := by decide +kernel

private theorem box27686_23_gram319_run : box27686_23_gram318_left.bind (run row27686Orientation.signs 14 0x817484909840849387a14381983084a78173807387a187a3a471a371) = box27686_23_gram319_run0 :=
  box27686_23_gram319_run0_eq

def box27686_23_gram319 : Tree 12 := .close 14 0x817484909840849387a14381983084a78173807387a187a3a471a371
private theorem box27686_23_gram319_checked : box27686_23_gram319.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram318_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram319_run (by decide +kernel)

private def box27686_23_gram320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram318_right.bind (run row27686Orientation.signs 13 0x8174849398108073914387a14371437587a375a154a1a471a371))).map Grid.toRows)
private def box27686_23_gram320_run0 : Option (Grid 12) := box27686_23_gram320_run0Rows.map Grid.ofRows
private theorem box27686_23_gram320_run0_eq : (box27686_23_gram318_right.bind (run row27686Orientation.signs 13 0x8174849398108073914387a14371437587a375a154a1a471a371)) = box27686_23_gram320_run0 := by decide +kernel

private theorem box27686_23_gram320_run : box27686_23_gram318_right.bind (run row27686Orientation.signs 13 0x8174849398108073914387a14371437587a375a154a1a471a371) = box27686_23_gram320_run0 :=
  box27686_23_gram320_run0_eq

def box27686_23_gram320 : Tree 12 := .close 13 0x8174849398108073914387a14371437587a375a154a1a471a371
private theorem box27686_23_gram320_checked : box27686_23_gram320.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram318_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram320_run (by decide +kernel)

def box27686_23_gram318 : Tree 12 := .split 1 0x7031 1 10 (48814234817367) box27686_23_gram319 box27686_23_gram320
private theorem box27686_23_gram318_checked : box27686_23_gram318.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram317_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram318_run box27686_23_gram318_left_eq box27686_23_gram318_right_eq box27686_23_gram319_checked box27686_23_gram320_checked

private def box27686_23_gram321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram317_right.bind (run row27686Orientation.signs 32 0x8174849387a1439171a881a7a18771849174817484939783917387a14391874197317184917484939783817387a197419840981081738073914387a184714371817387a14381847184a7817387a187a3a471a3717031))).map Grid.toRows)
private def box27686_23_gram321_run0 : Option (Grid 12) := box27686_23_gram321_run0Rows.map Grid.ofRows
private theorem box27686_23_gram321_run0_eq : (box27686_23_gram317_right.bind (run row27686Orientation.signs 32 0x8174849387a1439171a881a7a18771849174817484939783917387a14391874197317184917484939783817387a197419840981081738073914387a184714371817387a14381847184a7817387a187a3a471a3717031)) = box27686_23_gram321_run0 := by decide +kernel

private def box27686_23_gram321_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram321_run0.bind (run row27686Orientation.signs 11 0x8174849387a1439171a881a7a1877184917481748493))).map Grid.toRows)
private def box27686_23_gram321_run32 : Option (Grid 12) := box27686_23_gram321_run32Rows.map Grid.ofRows
private theorem box27686_23_gram321_run32_eq : (box27686_23_gram321_run0.bind (run row27686Orientation.signs 11 0x8174849387a1439171a881a7a1877184917481748493)) = box27686_23_gram321_run32 := by decide +kernel

private theorem box27686_23_gram321_run : box27686_23_gram317_right.bind (run row27686Orientation.signs 43 0x8174849387a1439171a881a7a18771849174817484939783917387a14391874197317184917484939783817387a197419840981081738073914387a184714371817387a14381847184a7817387a187a3a471a3717031) = box27686_23_gram321_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x8174849387a1439171a881a7a18771849174817484939783917387a14391874197317184917484939783817387a197419840981081738073914387a184714371817387a14381847184a7817387a187a3a471a3717031 box27686_23_gram321_run0_eq (box27686_23_gram321_run32_eq)

def box27686_23_gram321 : Tree 12 := .close 43 0x8174849387a1439171a881a7a18771849174817484939783917387a14391874197317184917484939783817387a197419840981081738073914387a184714371817387a14381847184a7817387a187a3a471a3717031
private theorem box27686_23_gram321_checked : box27686_23_gram321.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram317_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram321_run (by decide +kernel)

def box27686_23_gram317 : Tree 12 := .split 0 0x0 1 7 (-94359057447180) box27686_23_gram318 box27686_23_gram321
private theorem box27686_23_gram317_checked : box27686_23_gram317.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram316_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram317_run box27686_23_gram317_left_eq box27686_23_gram317_right_eq box27686_23_gram318_checked box27686_23_gram321_checked

private theorem box27686_23_gram322_run : box27686_23_gram316_right.bind (run row27686Orientation.signs 0 0x0) = box27686_23_gram316_right :=
  run_from_zero row27686Orientation.signs 0 box27686_23_gram316_right

private def box27686_23_gram322_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram316_right 0 0 1 7 (-94359057447180) false).map Grid.toRows)
private def box27686_23_gram322_left : Option (Grid 12) := box27686_23_gram322_leftRows.map Grid.ofRows
private theorem box27686_23_gram322_left_eq : splitChild? row27686Orientation.signs box27686_23_gram316_right 0 0 1 7 (-94359057447180) false = box27686_23_gram322_left := by decide +kernel

private def box27686_23_gram322_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram316_right 0 0 1 7 (-94359057447180) true).map Grid.toRows)
private def box27686_23_gram322_right : Option (Grid 12) := box27686_23_gram322_rightRows.map Grid.ofRows
private theorem box27686_23_gram322_right_eq : splitChild? row27686Orientation.signs box27686_23_gram316_right 0 0 1 7 (-94359057447180) true = box27686_23_gram322_right := by decide +kernel

private def box27686_23_gram323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram322_left.bind (run row27686Orientation.signs 1 0x8471))).map Grid.toRows)
private def box27686_23_gram323_run0 : Option (Grid 12) := box27686_23_gram323_run0Rows.map Grid.ofRows
private theorem box27686_23_gram323_run0_eq : (box27686_23_gram322_left.bind (run row27686Orientation.signs 1 0x8471)) = box27686_23_gram323_run0 := by decide +kernel

private theorem box27686_23_gram323_run : box27686_23_gram322_left.bind (run row27686Orientation.signs 1 0x8471) = box27686_23_gram323_run0 :=
  box27686_23_gram323_run0_eq

private def box27686_23_gram323_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram323_run0 0 0 1 10 (48814234817367) false).map Grid.toRows)
private def box27686_23_gram323_left : Option (Grid 12) := box27686_23_gram323_leftRows.map Grid.ofRows
private theorem box27686_23_gram323_left_eq : splitChild? row27686Orientation.signs box27686_23_gram323_run0 0 0 1 10 (48814234817367) false = box27686_23_gram323_left := by decide +kernel

private def box27686_23_gram323_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram323_run0 0 0 1 10 (48814234817367) true).map Grid.toRows)
private def box27686_23_gram323_right : Option (Grid 12) := box27686_23_gram323_rightRows.map Grid.ofRows
private theorem box27686_23_gram323_right_eq : splitChild? row27686Orientation.signs box27686_23_gram323_run0 0 0 1 10 (48814234817367) true = box27686_23_gram323_right := by decide +kernel

private def box27686_23_gram324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram323_left.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
private def box27686_23_gram324_run0 : Option (Grid 12) := box27686_23_gram324_run0Rows.map Grid.ofRows
private theorem box27686_23_gram324_run0_eq : (box27686_23_gram323_left.bind (run row27686Orientation.signs 1 0xa471)) = box27686_23_gram324_run0 := by decide +kernel

private theorem box27686_23_gram324_run : box27686_23_gram323_left.bind (run row27686Orientation.signs 1 0xa471) = box27686_23_gram324_run0 :=
  box27686_23_gram324_run0_eq

private def box27686_23_gram324_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram324_run0 0 0 3 7 (7006116209494) false).map Grid.toRows)
private def box27686_23_gram324_left : Option (Grid 12) := box27686_23_gram324_leftRows.map Grid.ofRows
private theorem box27686_23_gram324_left_eq : splitChild? row27686Orientation.signs box27686_23_gram324_run0 0 0 3 7 (7006116209494) false = box27686_23_gram324_left := by decide +kernel

private def box27686_23_gram324_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram324_run0 0 0 3 7 (7006116209494) true).map Grid.toRows)
private def box27686_23_gram324_right : Option (Grid 12) := box27686_23_gram324_rightRows.map Grid.ofRows
private theorem box27686_23_gram324_right_eq : splitChild? row27686Orientation.signs box27686_23_gram324_run0 0 0 3 7 (7006116209494) true = box27686_23_gram324_right := by decide +kernel

private def box27686_23_gram325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram324_left.bind (run row27686Orientation.signs 12 0x91749783917387a1978098308173807387a187a3a3717031))).map Grid.toRows)
private def box27686_23_gram325_run0 : Option (Grid 12) := box27686_23_gram325_run0Rows.map Grid.ofRows
private theorem box27686_23_gram325_run0_eq : (box27686_23_gram324_left.bind (run row27686Orientation.signs 12 0x91749783917387a1978098308173807387a187a3a3717031)) = box27686_23_gram325_run0 := by decide +kernel

private theorem box27686_23_gram325_run : box27686_23_gram324_left.bind (run row27686Orientation.signs 12 0x91749783917387a1978098308173807387a187a3a3717031) = box27686_23_gram325_run0 :=
  box27686_23_gram325_run0_eq

def box27686_23_gram325 : Tree 12 := .close 12 0x91749783917387a1978098308173807387a187a3a3717031
private theorem box27686_23_gram325_checked : box27686_23_gram325.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram324_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram325_run (by decide +kernel)

private def box27686_23_gram326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram324_right.bind (run row27686Orientation.signs 10 0x874184909840983084a7807387a187a3a3717031))).map Grid.toRows)
private def box27686_23_gram326_run0 : Option (Grid 12) := box27686_23_gram326_run0Rows.map Grid.ofRows
private theorem box27686_23_gram326_run0_eq : (box27686_23_gram324_right.bind (run row27686Orientation.signs 10 0x874184909840983084a7807387a187a3a3717031)) = box27686_23_gram326_run0 := by decide +kernel

private theorem box27686_23_gram326_run : box27686_23_gram324_right.bind (run row27686Orientation.signs 10 0x874184909840983084a7807387a187a3a3717031) = box27686_23_gram326_run0 :=
  box27686_23_gram326_run0_eq

def box27686_23_gram326 : Tree 12 := .close 10 0x874184909840983084a7807387a187a3a3717031
private theorem box27686_23_gram326_checked : box27686_23_gram326.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram324_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram326_run (by decide +kernel)

def box27686_23_gram324 : Tree 12 := .split 1 0xa471 3 7 (7006116209494) box27686_23_gram325 box27686_23_gram326
private theorem box27686_23_gram324_checked : box27686_23_gram324.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram323_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram324_run box27686_23_gram324_left_eq box27686_23_gram324_right_eq box27686_23_gram325_checked box27686_23_gram326_checked

private def box27686_23_gram327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram323_right.bind (run row27686Orientation.signs 4 0x437575a154a1a471))).map Grid.toRows)
private def box27686_23_gram327_run0 : Option (Grid 12) := box27686_23_gram327_run0Rows.map Grid.ofRows
private theorem box27686_23_gram327_run0_eq : (box27686_23_gram323_right.bind (run row27686Orientation.signs 4 0x437575a154a1a471)) = box27686_23_gram327_run0 := by decide +kernel

private theorem box27686_23_gram327_run : box27686_23_gram323_right.bind (run row27686Orientation.signs 4 0x437575a154a1a471) = box27686_23_gram327_run0 :=
  box27686_23_gram327_run0_eq

private def box27686_23_gram327_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram327_run0 0 0 3 7 (7006116209494) false).map Grid.toRows)
private def box27686_23_gram327_left : Option (Grid 12) := box27686_23_gram327_leftRows.map Grid.ofRows
private theorem box27686_23_gram327_left_eq : splitChild? row27686Orientation.signs box27686_23_gram327_run0 0 0 3 7 (7006116209494) false = box27686_23_gram327_left := by decide +kernel

private def box27686_23_gram327_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram327_run0 0 0 3 7 (7006116209494) true).map Grid.toRows)
private def box27686_23_gram327_right : Option (Grid 12) := box27686_23_gram327_rightRows.map Grid.ofRows
private theorem box27686_23_gram327_right_eq : splitChild? row27686Orientation.signs box27686_23_gram327_run0 0 0 3 7 (7006116209494) true = box27686_23_gram327_right := by decide +kernel

private def box27686_23_gram328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram327_left.bind (run row27686Orientation.signs 14 0x87a187418490981084a78173807387a187a384939143a37143717031))).map Grid.toRows)
private def box27686_23_gram328_run0 : Option (Grid 12) := box27686_23_gram328_run0Rows.map Grid.ofRows
private theorem box27686_23_gram328_run0_eq : (box27686_23_gram327_left.bind (run row27686Orientation.signs 14 0x87a187418490981084a78173807387a187a384939143a37143717031)) = box27686_23_gram328_run0 := by decide +kernel

private theorem box27686_23_gram328_run : box27686_23_gram327_left.bind (run row27686Orientation.signs 14 0x87a187418490981084a78173807387a187a384939143a37143717031) = box27686_23_gram328_run0 :=
  box27686_23_gram328_run0_eq

def box27686_23_gram328 : Tree 12 := .close 14 0x87a187418490981084a78173807387a187a384939143a37143717031
private theorem box27686_23_gram328_checked : box27686_23_gram328.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram327_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram328_run (by decide +kernel)

private def box27686_23_gram329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram327_right.bind (run row27686Orientation.signs 13 0x87a187418490984084a78173807387a187a38493a37143717031))).map Grid.toRows)
private def box27686_23_gram329_run0 : Option (Grid 12) := box27686_23_gram329_run0Rows.map Grid.ofRows
private theorem box27686_23_gram329_run0_eq : (box27686_23_gram327_right.bind (run row27686Orientation.signs 13 0x87a187418490984084a78173807387a187a38493a37143717031)) = box27686_23_gram329_run0 := by decide +kernel

private theorem box27686_23_gram329_run : box27686_23_gram327_right.bind (run row27686Orientation.signs 13 0x87a187418490984084a78173807387a187a38493a37143717031) = box27686_23_gram329_run0 :=
  box27686_23_gram329_run0_eq

def box27686_23_gram329 : Tree 12 := .close 13 0x87a187418490984084a78173807387a187a38493a37143717031
private theorem box27686_23_gram329_checked : box27686_23_gram329.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram327_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram329_run (by decide +kernel)

def box27686_23_gram327 : Tree 12 := .split 4 0x437575a154a1a471 3 7 (7006116209494) box27686_23_gram328 box27686_23_gram329
private theorem box27686_23_gram327_checked : box27686_23_gram327.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram323_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram327_run box27686_23_gram327_left_eq box27686_23_gram327_right_eq box27686_23_gram328_checked box27686_23_gram329_checked

def box27686_23_gram323 : Tree 12 := .split 1 0x8471 1 10 (48814234817367) box27686_23_gram324 box27686_23_gram327
private theorem box27686_23_gram323_checked : box27686_23_gram323.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram322_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram323_run box27686_23_gram323_left_eq box27686_23_gram323_right_eq box27686_23_gram324_checked box27686_23_gram327_checked

private def box27686_23_gram330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram322_right.bind (run row27686Orientation.signs 2 0x84717031))).map Grid.toRows)
private def box27686_23_gram330_run0 : Option (Grid 12) := box27686_23_gram330_run0Rows.map Grid.ofRows
private theorem box27686_23_gram330_run0_eq : (box27686_23_gram322_right.bind (run row27686Orientation.signs 2 0x84717031)) = box27686_23_gram330_run0 := by decide +kernel

private theorem box27686_23_gram330_run : box27686_23_gram322_right.bind (run row27686Orientation.signs 2 0x84717031) = box27686_23_gram330_run0 :=
  box27686_23_gram330_run0_eq

private def box27686_23_gram330_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram330_run0 0 0 1 10 (48814234817367) false).map Grid.toRows)
private def box27686_23_gram330_left : Option (Grid 12) := box27686_23_gram330_leftRows.map Grid.ofRows
private theorem box27686_23_gram330_left_eq : splitChild? row27686Orientation.signs box27686_23_gram330_run0 0 0 1 10 (48814234817367) false = box27686_23_gram330_left := by decide +kernel

private def box27686_23_gram330_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram330_run0 0 0 1 10 (48814234817367) true).map Grid.toRows)
private def box27686_23_gram330_right : Option (Grid 12) := box27686_23_gram330_rightRows.map Grid.ofRows
private theorem box27686_23_gram330_right_eq : splitChild? row27686Orientation.signs box27686_23_gram330_run0 0 0 1 10 (48814234817367) true = box27686_23_gram330_right := by decide +kernel

private def box27686_23_gram331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram330_left.bind (run row27686Orientation.signs 14 0x9810809491749783807387a184719840983084a78173807387a1a471))).map Grid.toRows)
private def box27686_23_gram331_run0 : Option (Grid 12) := box27686_23_gram331_run0Rows.map Grid.ofRows
private theorem box27686_23_gram331_run0_eq : (box27686_23_gram330_left.bind (run row27686Orientation.signs 14 0x9810809491749783807387a184719840983084a78173807387a1a471)) = box27686_23_gram331_run0 := by decide +kernel

private theorem box27686_23_gram331_run : box27686_23_gram330_left.bind (run row27686Orientation.signs 14 0x9810809491749783807387a184719840983084a78173807387a1a471) = box27686_23_gram331_run0 :=
  box27686_23_gram331_run0_eq

def box27686_23_gram331 : Tree 12 := .close 14 0x9810809491749783807387a184719840983084a78173807387a1a471
private theorem box27686_23_gram331_checked : box27686_23_gram331.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram330_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram331_run (by decide +kernel)

private def box27686_23_gram332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram330_right.bind (run row27686Orientation.signs 25 0x91749783917397a187a1a9819180981080949174a98397838173807387a184a19840983084a78173807387a187a3a471a371))).map Grid.toRows)
private def box27686_23_gram332_run0 : Option (Grid 12) := box27686_23_gram332_run0Rows.map Grid.ofRows
private theorem box27686_23_gram332_run0_eq : (box27686_23_gram330_right.bind (run row27686Orientation.signs 25 0x91749783917397a187a1a9819180981080949174a98397838173807387a184a19840983084a78173807387a187a3a471a371)) = box27686_23_gram332_run0 := by decide +kernel

private theorem box27686_23_gram332_run : box27686_23_gram330_right.bind (run row27686Orientation.signs 25 0x91749783917397a187a1a9819180981080949174a98397838173807387a184a19840983084a78173807387a187a3a471a371) = box27686_23_gram332_run0 :=
  box27686_23_gram332_run0_eq

def box27686_23_gram332 : Tree 12 := .close 25 0x91749783917397a187a1a9819180981080949174a98397838173807387a184a19840983084a78173807387a187a3a471a371
private theorem box27686_23_gram332_checked : box27686_23_gram332.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram330_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram332_run (by decide +kernel)

def box27686_23_gram330 : Tree 12 := .split 2 0x84717031 1 10 (48814234817367) box27686_23_gram331 box27686_23_gram332
private theorem box27686_23_gram330_checked : box27686_23_gram330.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram322_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram330_run box27686_23_gram330_left_eq box27686_23_gram330_right_eq box27686_23_gram331_checked box27686_23_gram332_checked

def box27686_23_gram322 : Tree 12 := .split 0 0x0 1 7 (-94359057447180) box27686_23_gram323 box27686_23_gram330
private theorem box27686_23_gram322_checked : box27686_23_gram322.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram316_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram322_run box27686_23_gram322_left_eq box27686_23_gram322_right_eq box27686_23_gram323_checked box27686_23_gram330_checked

def box27686_23_gram316 : Tree 12 := .split 0 0x0 3 7 (-4830060132401) box27686_23_gram317 box27686_23_gram322
theorem box27686_23_gram316_checked : box27686_23_gram316.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram315_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram316_run box27686_23_gram316_left_eq box27686_23_gram316_right_eq box27686_23_gram317_checked box27686_23_gram322_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
