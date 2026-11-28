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
private theorem box27686_24_gram324_run : box27686_24_gram323_left.bind (run row27686Orientation.signs 0 0x0) = box27686_24_gram323_left :=
  run_from_zero row27686Orientation.signs 0 box27686_24_gram323_left

private def box27686_24_gram324_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram323_left 0 0 3 7 (-4380063903354) false).map Grid.toRows)
private def box27686_24_gram324_left : Option (Grid 12) := box27686_24_gram324_leftRows.map Grid.ofRows
private theorem box27686_24_gram324_left_eq : splitChild? row27686Orientation.signs box27686_24_gram323_left 0 0 3 7 (-4380063903354) false = box27686_24_gram324_left := by decide +kernel

private def box27686_24_gram324_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram323_left 0 0 3 7 (-4380063903354) true).map Grid.toRows)
private def box27686_24_gram324_right : Option (Grid 12) := box27686_24_gram324_rightRows.map Grid.ofRows
private theorem box27686_24_gram324_right_eq : splitChild? row27686Orientation.signs box27686_24_gram323_left 0 0 3 7 (-4380063903354) true = box27686_24_gram324_right := by decide +kernel

private theorem box27686_24_gram325_run : box27686_24_gram324_left.bind (run row27686Orientation.signs 0 0x0) = box27686_24_gram324_left :=
  run_from_zero row27686Orientation.signs 0 box27686_24_gram324_left

private def box27686_24_gram325_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram324_left 0 0 1 7 (-94769787918477) false).map Grid.toRows)
private def box27686_24_gram325_left : Option (Grid 12) := box27686_24_gram325_leftRows.map Grid.ofRows
private theorem box27686_24_gram325_left_eq : splitChild? row27686Orientation.signs box27686_24_gram324_left 0 0 1 7 (-94769787918477) false = box27686_24_gram325_left := by decide +kernel

private def box27686_24_gram325_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram324_left 0 0 1 7 (-94769787918477) true).map Grid.toRows)
private def box27686_24_gram325_right : Option (Grid 12) := box27686_24_gram325_rightRows.map Grid.ofRows
private theorem box27686_24_gram325_right_eq : splitChild? row27686Orientation.signs box27686_24_gram324_left 0 0 1 7 (-94769787918477) true = box27686_24_gram325_right := by decide +kernel

private def box27686_24_gram326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram325_left.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_24_gram326_run0 : Option (Grid 12) := box27686_24_gram326_run0Rows.map Grid.ofRows
private theorem box27686_24_gram326_run0_eq : (box27686_24_gram325_left.bind (run row27686Orientation.signs 1 0x7031)) = box27686_24_gram326_run0 := by decide +kernel

private theorem box27686_24_gram326_run : box27686_24_gram325_left.bind (run row27686Orientation.signs 1 0x7031) = box27686_24_gram326_run0 :=
  box27686_24_gram326_run0_eq

private def box27686_24_gram326_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram326_run0 0 0 1 10 (49315370295797) false).map Grid.toRows)
private def box27686_24_gram326_left : Option (Grid 12) := box27686_24_gram326_leftRows.map Grid.ofRows
private theorem box27686_24_gram326_left_eq : splitChild? row27686Orientation.signs box27686_24_gram326_run0 0 0 1 10 (49315370295797) false = box27686_24_gram326_left := by decide +kernel

private def box27686_24_gram326_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram326_run0 0 0 1 10 (49315370295797) true).map Grid.toRows)
private def box27686_24_gram326_right : Option (Grid 12) := box27686_24_gram326_rightRows.map Grid.ofRows
private theorem box27686_24_gram326_right_eq : splitChild? row27686Orientation.signs box27686_24_gram326_run0 0 0 1 10 (49315370295797) true = box27686_24_gram326_right := by decide +kernel

private def box27686_24_gram327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram326_left.bind (run row27686Orientation.signs 14 0x817484909840849387a14381983084a78173807387a187a3a471a371))).map Grid.toRows)
private def box27686_24_gram327_run0 : Option (Grid 12) := box27686_24_gram327_run0Rows.map Grid.ofRows
private theorem box27686_24_gram327_run0_eq : (box27686_24_gram326_left.bind (run row27686Orientation.signs 14 0x817484909840849387a14381983084a78173807387a187a3a471a371)) = box27686_24_gram327_run0 := by decide +kernel

private theorem box27686_24_gram327_run : box27686_24_gram326_left.bind (run row27686Orientation.signs 14 0x817484909840849387a14381983084a78173807387a187a3a471a371) = box27686_24_gram327_run0 :=
  box27686_24_gram327_run0_eq

def box27686_24_gram327 : Tree 12 := .close 14 0x817484909840849387a14381983084a78173807387a187a3a471a371
private theorem box27686_24_gram327_checked : box27686_24_gram327.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram326_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram327_run (by decide +kernel)

private def box27686_24_gram328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram326_right.bind (run row27686Orientation.signs 13 0x8174849398108073914387a14371437587a375a154a1a471a371))).map Grid.toRows)
private def box27686_24_gram328_run0 : Option (Grid 12) := box27686_24_gram328_run0Rows.map Grid.ofRows
private theorem box27686_24_gram328_run0_eq : (box27686_24_gram326_right.bind (run row27686Orientation.signs 13 0x8174849398108073914387a14371437587a375a154a1a471a371)) = box27686_24_gram328_run0 := by decide +kernel

private theorem box27686_24_gram328_run : box27686_24_gram326_right.bind (run row27686Orientation.signs 13 0x8174849398108073914387a14371437587a375a154a1a471a371) = box27686_24_gram328_run0 :=
  box27686_24_gram328_run0_eq

def box27686_24_gram328 : Tree 12 := .close 13 0x8174849398108073914387a14371437587a375a154a1a471a371
private theorem box27686_24_gram328_checked : box27686_24_gram328.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram326_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram328_run (by decide +kernel)

def box27686_24_gram326 : Tree 12 := .split 1 0x7031 1 10 (49315370295797) box27686_24_gram327 box27686_24_gram328
private theorem box27686_24_gram326_checked : box27686_24_gram326.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram325_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram326_run box27686_24_gram326_left_eq box27686_24_gram326_right_eq box27686_24_gram327_checked box27686_24_gram328_checked

private def box27686_24_gram329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram325_right.bind (run row27686Orientation.signs 32 0x71a881a78174849387a143918741a18771849174849397839173817387a14391847187419731718491748493978387a197419840981081738073914387a184714371817387a14381847184a7817387a187a3a471a3717031))).map Grid.toRows)
private def box27686_24_gram329_run0 : Option (Grid 12) := box27686_24_gram329_run0Rows.map Grid.ofRows
private theorem box27686_24_gram329_run0_eq : (box27686_24_gram325_right.bind (run row27686Orientation.signs 32 0x71a881a78174849387a143918741a18771849174849397839173817387a14391847187419731718491748493978387a197419840981081738073914387a184714371817387a14381847184a7817387a187a3a471a3717031)) = box27686_24_gram329_run0 := by decide +kernel

private def box27686_24_gram329_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram329_run0.bind (run row27686Orientation.signs 12 0x71a881a78174849387a143918741a1877184917484939783))).map Grid.toRows)
private def box27686_24_gram329_run32 : Option (Grid 12) := box27686_24_gram329_run32Rows.map Grid.ofRows
private theorem box27686_24_gram329_run32_eq : (box27686_24_gram329_run0.bind (run row27686Orientation.signs 12 0x71a881a78174849387a143918741a1877184917484939783)) = box27686_24_gram329_run32 := by decide +kernel

private theorem box27686_24_gram329_run : box27686_24_gram325_right.bind (run row27686Orientation.signs 44 0x71a881a78174849387a143918741a18771849174849397839173817387a14391847187419731718491748493978387a197419840981081738073914387a184714371817387a14381847184a7817387a187a3a471a3717031) = box27686_24_gram329_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x71a881a78174849387a143918741a18771849174849397839173817387a14391847187419731718491748493978387a197419840981081738073914387a184714371817387a14381847184a7817387a187a3a471a3717031 box27686_24_gram329_run0_eq (box27686_24_gram329_run32_eq)

def box27686_24_gram329 : Tree 12 := .close 44 0x71a881a78174849387a143918741a18771849174849397839173817387a14391847187419731718491748493978387a197419840981081738073914387a184714371817387a14381847184a7817387a187a3a471a3717031
private theorem box27686_24_gram329_checked : box27686_24_gram329.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram325_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram329_run (by decide +kernel)

def box27686_24_gram325 : Tree 12 := .split 0 0x0 1 7 (-94769787918477) box27686_24_gram326 box27686_24_gram329
private theorem box27686_24_gram325_checked : box27686_24_gram325.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram324_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram325_run box27686_24_gram325_left_eq box27686_24_gram325_right_eq box27686_24_gram326_checked box27686_24_gram329_checked

private theorem box27686_24_gram330_run : box27686_24_gram324_right.bind (run row27686Orientation.signs 0 0x0) = box27686_24_gram324_right :=
  run_from_zero row27686Orientation.signs 0 box27686_24_gram324_right

private def box27686_24_gram330_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram324_right 0 0 1 7 (-94769787918477) false).map Grid.toRows)
private def box27686_24_gram330_left : Option (Grid 12) := box27686_24_gram330_leftRows.map Grid.ofRows
private theorem box27686_24_gram330_left_eq : splitChild? row27686Orientation.signs box27686_24_gram324_right 0 0 1 7 (-94769787918477) false = box27686_24_gram330_left := by decide +kernel

private def box27686_24_gram330_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram324_right 0 0 1 7 (-94769787918477) true).map Grid.toRows)
private def box27686_24_gram330_right : Option (Grid 12) := box27686_24_gram330_rightRows.map Grid.ofRows
private theorem box27686_24_gram330_right_eq : splitChild? row27686Orientation.signs box27686_24_gram324_right 0 0 1 7 (-94769787918477) true = box27686_24_gram330_right := by decide +kernel

private def box27686_24_gram331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram330_left.bind (run row27686Orientation.signs 1 0x8471))).map Grid.toRows)
private def box27686_24_gram331_run0 : Option (Grid 12) := box27686_24_gram331_run0Rows.map Grid.ofRows
private theorem box27686_24_gram331_run0_eq : (box27686_24_gram330_left.bind (run row27686Orientation.signs 1 0x8471)) = box27686_24_gram331_run0 := by decide +kernel

private theorem box27686_24_gram331_run : box27686_24_gram330_left.bind (run row27686Orientation.signs 1 0x8471) = box27686_24_gram331_run0 :=
  box27686_24_gram331_run0_eq

private def box27686_24_gram331_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram331_run0 0 0 1 10 (49315370295797) false).map Grid.toRows)
private def box27686_24_gram331_left : Option (Grid 12) := box27686_24_gram331_leftRows.map Grid.ofRows
private theorem box27686_24_gram331_left_eq : splitChild? row27686Orientation.signs box27686_24_gram331_run0 0 0 1 10 (49315370295797) false = box27686_24_gram331_left := by decide +kernel

private def box27686_24_gram331_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram331_run0 0 0 1 10 (49315370295797) true).map Grid.toRows)
private def box27686_24_gram331_right : Option (Grid 12) := box27686_24_gram331_rightRows.map Grid.ofRows
private theorem box27686_24_gram331_right_eq : splitChild? row27686Orientation.signs box27686_24_gram331_run0 0 0 1 10 (49315370295797) true = box27686_24_gram331_right := by decide +kernel

private def box27686_24_gram332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram331_left.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
private def box27686_24_gram332_run0 : Option (Grid 12) := box27686_24_gram332_run0Rows.map Grid.ofRows
private theorem box27686_24_gram332_run0_eq : (box27686_24_gram331_left.bind (run row27686Orientation.signs 1 0xa471)) = box27686_24_gram332_run0 := by decide +kernel

private theorem box27686_24_gram332_run : box27686_24_gram331_left.bind (run row27686Orientation.signs 1 0xa471) = box27686_24_gram332_run0 :=
  box27686_24_gram332_run0_eq

private def box27686_24_gram332_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram332_run0 0 0 3 7 (7441374756564) false).map Grid.toRows)
private def box27686_24_gram332_left : Option (Grid 12) := box27686_24_gram332_leftRows.map Grid.ofRows
private theorem box27686_24_gram332_left_eq : splitChild? row27686Orientation.signs box27686_24_gram332_run0 0 0 3 7 (7441374756564) false = box27686_24_gram332_left := by decide +kernel

private def box27686_24_gram332_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram332_run0 0 0 3 7 (7441374756564) true).map Grid.toRows)
private def box27686_24_gram332_right : Option (Grid 12) := box27686_24_gram332_rightRows.map Grid.ofRows
private theorem box27686_24_gram332_right_eq : splitChild? row27686Orientation.signs box27686_24_gram332_run0 0 0 3 7 (7441374756564) true = box27686_24_gram332_right := by decide +kernel

private def box27686_24_gram333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram332_left.bind (run row27686Orientation.signs 13 0x91749783917387a19741978098308173807387a187a3a3717031))).map Grid.toRows)
private def box27686_24_gram333_run0 : Option (Grid 12) := box27686_24_gram333_run0Rows.map Grid.ofRows
private theorem box27686_24_gram333_run0_eq : (box27686_24_gram332_left.bind (run row27686Orientation.signs 13 0x91749783917387a19741978098308173807387a187a3a3717031)) = box27686_24_gram333_run0 := by decide +kernel

private theorem box27686_24_gram333_run : box27686_24_gram332_left.bind (run row27686Orientation.signs 13 0x91749783917387a19741978098308173807387a187a3a3717031) = box27686_24_gram333_run0 :=
  box27686_24_gram333_run0_eq

def box27686_24_gram333 : Tree 12 := .close 13 0x91749783917387a19741978098308173807387a187a3a3717031
private theorem box27686_24_gram333_checked : box27686_24_gram333.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram332_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram333_run (by decide +kernel)

private def box27686_24_gram334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram332_right.bind (run row27686Orientation.signs 10 0x874184909840983084a7807387a187a3a3717031))).map Grid.toRows)
private def box27686_24_gram334_run0 : Option (Grid 12) := box27686_24_gram334_run0Rows.map Grid.ofRows
private theorem box27686_24_gram334_run0_eq : (box27686_24_gram332_right.bind (run row27686Orientation.signs 10 0x874184909840983084a7807387a187a3a3717031)) = box27686_24_gram334_run0 := by decide +kernel

private theorem box27686_24_gram334_run : box27686_24_gram332_right.bind (run row27686Orientation.signs 10 0x874184909840983084a7807387a187a3a3717031) = box27686_24_gram334_run0 :=
  box27686_24_gram334_run0_eq

def box27686_24_gram334 : Tree 12 := .close 10 0x874184909840983084a7807387a187a3a3717031
private theorem box27686_24_gram334_checked : box27686_24_gram334.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram332_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram334_run (by decide +kernel)

def box27686_24_gram332 : Tree 12 := .split 1 0xa471 3 7 (7441374756564) box27686_24_gram333 box27686_24_gram334
private theorem box27686_24_gram332_checked : box27686_24_gram332.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram331_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram332_run box27686_24_gram332_left_eq box27686_24_gram332_right_eq box27686_24_gram333_checked box27686_24_gram334_checked

private def box27686_24_gram335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram331_right.bind (run row27686Orientation.signs 4 0x437575a154a1a471))).map Grid.toRows)
private def box27686_24_gram335_run0 : Option (Grid 12) := box27686_24_gram335_run0Rows.map Grid.ofRows
private theorem box27686_24_gram335_run0_eq : (box27686_24_gram331_right.bind (run row27686Orientation.signs 4 0x437575a154a1a471)) = box27686_24_gram335_run0 := by decide +kernel

private theorem box27686_24_gram335_run : box27686_24_gram331_right.bind (run row27686Orientation.signs 4 0x437575a154a1a471) = box27686_24_gram335_run0 :=
  box27686_24_gram335_run0_eq

private def box27686_24_gram335_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram335_run0 0 0 3 7 (7441374756564) false).map Grid.toRows)
private def box27686_24_gram335_left : Option (Grid 12) := box27686_24_gram335_leftRows.map Grid.ofRows
private theorem box27686_24_gram335_left_eq : splitChild? row27686Orientation.signs box27686_24_gram335_run0 0 0 3 7 (7441374756564) false = box27686_24_gram335_left := by decide +kernel

private def box27686_24_gram335_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram335_run0 0 0 3 7 (7441374756564) true).map Grid.toRows)
private def box27686_24_gram335_right : Option (Grid 12) := box27686_24_gram335_rightRows.map Grid.ofRows
private theorem box27686_24_gram335_right_eq : splitChild? row27686Orientation.signs box27686_24_gram335_run0 0 0 3 7 (7441374756564) true = box27686_24_gram335_right := by decide +kernel

private def box27686_24_gram336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram335_left.bind (run row27686Orientation.signs 15 0x87a187418490981084a78173807387a1403187a384939143a37143717031))).map Grid.toRows)
private def box27686_24_gram336_run0 : Option (Grid 12) := box27686_24_gram336_run0Rows.map Grid.ofRows
private theorem box27686_24_gram336_run0_eq : (box27686_24_gram335_left.bind (run row27686Orientation.signs 15 0x87a187418490981084a78173807387a1403187a384939143a37143717031)) = box27686_24_gram336_run0 := by decide +kernel

private theorem box27686_24_gram336_run : box27686_24_gram335_left.bind (run row27686Orientation.signs 15 0x87a187418490981084a78173807387a1403187a384939143a37143717031) = box27686_24_gram336_run0 :=
  box27686_24_gram336_run0_eq

def box27686_24_gram336 : Tree 12 := .close 15 0x87a187418490981084a78173807387a1403187a384939143a37143717031
private theorem box27686_24_gram336_checked : box27686_24_gram336.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram335_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram336_run (by decide +kernel)

private def box27686_24_gram337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram335_right.bind (run row27686Orientation.signs 13 0x87a187418490984084a78173807387a187a38493a37143717031))).map Grid.toRows)
private def box27686_24_gram337_run0 : Option (Grid 12) := box27686_24_gram337_run0Rows.map Grid.ofRows
private theorem box27686_24_gram337_run0_eq : (box27686_24_gram335_right.bind (run row27686Orientation.signs 13 0x87a187418490984084a78173807387a187a38493a37143717031)) = box27686_24_gram337_run0 := by decide +kernel

private theorem box27686_24_gram337_run : box27686_24_gram335_right.bind (run row27686Orientation.signs 13 0x87a187418490984084a78173807387a187a38493a37143717031) = box27686_24_gram337_run0 :=
  box27686_24_gram337_run0_eq

def box27686_24_gram337 : Tree 12 := .close 13 0x87a187418490984084a78173807387a187a38493a37143717031
private theorem box27686_24_gram337_checked : box27686_24_gram337.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram335_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram337_run (by decide +kernel)

def box27686_24_gram335 : Tree 12 := .split 4 0x437575a154a1a471 3 7 (7441374756564) box27686_24_gram336 box27686_24_gram337
private theorem box27686_24_gram335_checked : box27686_24_gram335.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram331_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram335_run box27686_24_gram335_left_eq box27686_24_gram335_right_eq box27686_24_gram336_checked box27686_24_gram337_checked

def box27686_24_gram331 : Tree 12 := .split 1 0x8471 1 10 (49315370295797) box27686_24_gram332 box27686_24_gram335
private theorem box27686_24_gram331_checked : box27686_24_gram331.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram330_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram331_run box27686_24_gram331_left_eq box27686_24_gram331_right_eq box27686_24_gram332_checked box27686_24_gram335_checked

private def box27686_24_gram338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram330_right.bind (run row27686Orientation.signs 2 0x84717031))).map Grid.toRows)
private def box27686_24_gram338_run0 : Option (Grid 12) := box27686_24_gram338_run0Rows.map Grid.ofRows
private theorem box27686_24_gram338_run0_eq : (box27686_24_gram330_right.bind (run row27686Orientation.signs 2 0x84717031)) = box27686_24_gram338_run0 := by decide +kernel

private theorem box27686_24_gram338_run : box27686_24_gram330_right.bind (run row27686Orientation.signs 2 0x84717031) = box27686_24_gram338_run0 :=
  box27686_24_gram338_run0_eq

private def box27686_24_gram338_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram338_run0 0 0 1 10 (49315370295797) false).map Grid.toRows)
private def box27686_24_gram338_left : Option (Grid 12) := box27686_24_gram338_leftRows.map Grid.ofRows
private theorem box27686_24_gram338_left_eq : splitChild? row27686Orientation.signs box27686_24_gram338_run0 0 0 1 10 (49315370295797) false = box27686_24_gram338_left := by decide +kernel

private def box27686_24_gram338_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram338_run0 0 0 1 10 (49315370295797) true).map Grid.toRows)
private def box27686_24_gram338_right : Option (Grid 12) := box27686_24_gram338_rightRows.map Grid.ofRows
private theorem box27686_24_gram338_right_eq : splitChild? row27686Orientation.signs box27686_24_gram338_run0 0 0 1 10 (49315370295797) true = box27686_24_gram338_right := by decide +kernel

private def box27686_24_gram339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram338_left.bind (run row27686Orientation.signs 14 0x9810809491749783807387a184719840983084a78173807387a1a471))).map Grid.toRows)
private def box27686_24_gram339_run0 : Option (Grid 12) := box27686_24_gram339_run0Rows.map Grid.ofRows
private theorem box27686_24_gram339_run0_eq : (box27686_24_gram338_left.bind (run row27686Orientation.signs 14 0x9810809491749783807387a184719840983084a78173807387a1a471)) = box27686_24_gram339_run0 := by decide +kernel

private theorem box27686_24_gram339_run : box27686_24_gram338_left.bind (run row27686Orientation.signs 14 0x9810809491749783807387a184719840983084a78173807387a1a471) = box27686_24_gram339_run0 :=
  box27686_24_gram339_run0_eq

def box27686_24_gram339 : Tree 12 := .close 14 0x9810809491749783807387a184719840983084a78173807387a1a471
private theorem box27686_24_gram339_checked : box27686_24_gram339.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram338_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram339_run (by decide +kernel)

private def box27686_24_gram340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram338_right.bind (run row27686Orientation.signs 23 0x91749783917397a187a1a9818190918098109174a9839783807387a19840983084a78173807387a187a3a471a371))).map Grid.toRows)
private def box27686_24_gram340_run0 : Option (Grid 12) := box27686_24_gram340_run0Rows.map Grid.ofRows
private theorem box27686_24_gram340_run0_eq : (box27686_24_gram338_right.bind (run row27686Orientation.signs 23 0x91749783917397a187a1a9818190918098109174a9839783807387a19840983084a78173807387a187a3a471a371)) = box27686_24_gram340_run0 := by decide +kernel

private theorem box27686_24_gram340_run : box27686_24_gram338_right.bind (run row27686Orientation.signs 23 0x91749783917397a187a1a9818190918098109174a9839783807387a19840983084a78173807387a187a3a471a371) = box27686_24_gram340_run0 :=
  box27686_24_gram340_run0_eq

def box27686_24_gram340 : Tree 12 := .close 23 0x91749783917397a187a1a9818190918098109174a9839783807387a19840983084a78173807387a187a3a471a371
private theorem box27686_24_gram340_checked : box27686_24_gram340.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram338_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram340_run (by decide +kernel)

def box27686_24_gram338 : Tree 12 := .split 2 0x84717031 1 10 (49315370295797) box27686_24_gram339 box27686_24_gram340
private theorem box27686_24_gram338_checked : box27686_24_gram338.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram330_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram338_run box27686_24_gram338_left_eq box27686_24_gram338_right_eq box27686_24_gram339_checked box27686_24_gram340_checked

def box27686_24_gram330 : Tree 12 := .split 0 0x0 1 7 (-94769787918477) box27686_24_gram331 box27686_24_gram338
private theorem box27686_24_gram330_checked : box27686_24_gram330.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram324_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram330_run box27686_24_gram330_left_eq box27686_24_gram330_right_eq box27686_24_gram331_checked box27686_24_gram338_checked

def box27686_24_gram324 : Tree 12 := .split 0 0x0 3 7 (-4380063903354) box27686_24_gram325 box27686_24_gram330
theorem box27686_24_gram324_checked : box27686_24_gram324.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram323_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram324_run box27686_24_gram324_left_eq box27686_24_gram324_right_eq box27686_24_gram325_checked box27686_24_gram330_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
