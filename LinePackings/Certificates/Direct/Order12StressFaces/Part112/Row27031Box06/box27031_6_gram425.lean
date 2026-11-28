module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box06.Bounds

/-! # Gram checks for row 27031 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27031_6_gram425_run : box27031_6_gram357_right.bind (run row27031Orientation.signs 0 0x0) = box27031_6_gram357_right :=
  run_from_zero row27031Orientation.signs 0 box27031_6_gram357_right

private def box27031_6_gram425_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram357_right 0 0 0 7 (87516929347612) false).map Grid.toRows)
private def box27031_6_gram425_left : Option (Grid 12) := box27031_6_gram425_leftRows.map Grid.ofRows
private theorem box27031_6_gram425_left_eq : splitChild? row27031Orientation.signs box27031_6_gram357_right 0 0 0 7 (87516929347612) false = box27031_6_gram425_left := by decide +kernel

private def box27031_6_gram425_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram357_right 0 0 0 7 (87516929347612) true).map Grid.toRows)
private def box27031_6_gram425_right : Option (Grid 12) := box27031_6_gram425_rightRows.map Grid.ofRows
private theorem box27031_6_gram425_right_eq : splitChild? row27031Orientation.signs box27031_6_gram357_right 0 0 0 7 (87516929347612) true = box27031_6_gram425_right := by decide +kernel

private def box27031_6_gram426_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram425_left.bind (run row27031Orientation.signs 1 0x7340))).map Grid.toRows)
private def box27031_6_gram426_run0 : Option (Grid 12) := box27031_6_gram426_run0Rows.map Grid.ofRows
private theorem box27031_6_gram426_run0_eq : (box27031_6_gram425_left.bind (run row27031Orientation.signs 1 0x7340)) = box27031_6_gram426_run0 := by decide +kernel

private theorem box27031_6_gram426_run : box27031_6_gram425_left.bind (run row27031Orientation.signs 1 0x7340) = box27031_6_gram426_run0 :=
  box27031_6_gram426_run0_eq

private def box27031_6_gram426_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram426_run0 0 0 0 10 (30132248973081) false).map Grid.toRows)
private def box27031_6_gram426_left : Option (Grid 12) := box27031_6_gram426_leftRows.map Grid.ofRows
private theorem box27031_6_gram426_left_eq : splitChild? row27031Orientation.signs box27031_6_gram426_run0 0 0 0 10 (30132248973081) false = box27031_6_gram426_left := by decide +kernel

private def box27031_6_gram426_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram426_run0 0 0 0 10 (30132248973081) true).map Grid.toRows)
private def box27031_6_gram426_right : Option (Grid 12) := box27031_6_gram426_rightRows.map Grid.ofRows
private theorem box27031_6_gram426_right_eq : splitChild? row27031Orientation.signs box27031_6_gram426_run0 0 0 0 10 (30132248973081) true = box27031_6_gram426_right := by decide +kernel

private def box27031_6_gram427_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram426_left.bind (run row27031Orientation.signs 4 0x87a080a3a430a410))).map Grid.toRows)
private def box27031_6_gram427_run0 : Option (Grid 12) := box27031_6_gram427_run0Rows.map Grid.ofRows
private theorem box27031_6_gram427_run0_eq : (box27031_6_gram426_left.bind (run row27031Orientation.signs 4 0x87a080a3a430a410)) = box27031_6_gram427_run0 := by decide +kernel

private theorem box27031_6_gram427_run : box27031_6_gram426_left.bind (run row27031Orientation.signs 4 0x87a080a3a430a410) = box27031_6_gram427_run0 :=
  box27031_6_gram427_run0_eq

private def box27031_6_gram427_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram427_run0 0 0 4 7 (-66641564686245) false).map Grid.toRows)
private def box27031_6_gram427_left : Option (Grid 12) := box27031_6_gram427_leftRows.map Grid.ofRows
private theorem box27031_6_gram427_left_eq : splitChild? row27031Orientation.signs box27031_6_gram427_run0 0 0 4 7 (-66641564686245) false = box27031_6_gram427_left := by decide +kernel

private def box27031_6_gram427_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram427_run0 0 0 4 7 (-66641564686245) true).map Grid.toRows)
private def box27031_6_gram427_right : Option (Grid 12) := box27031_6_gram427_rightRows.map Grid.ofRows
private theorem box27031_6_gram427_right_eq : splitChild? row27031Orientation.signs box27031_6_gram427_run0 0 0 4 7 (-66641564686245) true = box27031_6_gram427_right := by decide +kernel

private def box27031_6_gram428_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram427_left.bind (run row27031Orientation.signs 32 0xa094a974907292a174a0a480a1802180a27082708740a14090a770a4a97491748273804387a084a074a0a480804384a0a483804384a0847073403210734187a071407130213080a373a032a0a340a497a470))).map Grid.toRows)
private def box27031_6_gram428_run0 : Option (Grid 12) := box27031_6_gram428_run0Rows.map Grid.ofRows
private theorem box27031_6_gram428_run0_eq : (box27031_6_gram427_left.bind (run row27031Orientation.signs 32 0xa094a974907292a174a0a480a1802180a27082708740a14090a770a4a97491748273804387a084a074a0a480804384a0a483804384a0847073403210734187a071407130213080a373a032a0a340a497a470)) = box27031_6_gram428_run0 := by decide +kernel

private def box27031_6_gram428_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram428_run0.bind (run row27031Orientation.signs 9 0xa094a974907292a174a0a480a1802180a270))).map Grid.toRows)
private def box27031_6_gram428_run32 : Option (Grid 12) := box27031_6_gram428_run32Rows.map Grid.ofRows
private theorem box27031_6_gram428_run32_eq : (box27031_6_gram428_run0.bind (run row27031Orientation.signs 9 0xa094a974907292a174a0a480a1802180a270)) = box27031_6_gram428_run32 := by decide +kernel

private theorem box27031_6_gram428_run : box27031_6_gram427_left.bind (run row27031Orientation.signs 41 0xa094a974907292a174a0a480a1802180a27082708740a14090a770a4a97491748273804387a084a074a0a480804384a0a483804384a0847073403210734187a071407130213080a373a032a0a340a497a470) = box27031_6_gram428_run32 :=
  run_from_eq row27031Orientation.signs 32 9 0xa094a974907292a174a0a480a1802180a27082708740a14090a770a4a97491748273804387a084a074a0a480804384a0a483804384a0847073403210734187a071407130213080a373a032a0a340a497a470 box27031_6_gram428_run0_eq (box27031_6_gram428_run32_eq)

def box27031_6_gram428 : Tree 12 := .close 41 0xa094a974907292a174a0a480a1802180a27082708740a14090a770a4a97491748273804387a084a074a0a480804384a0a483804384a0847073403210734187a071407130213080a373a032a0a340a497a470
private theorem box27031_6_gram428_checked : box27031_6_gram428.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram427_left = true :=
  Tree.checkToFrom_close_eq box27031_6_gram428_run (by decide +kernel)

private def box27031_6_gram429_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram427_right.bind (run row27031Orientation.signs 7 0x40a8804384a084708043a4708470))).map Grid.toRows)
private def box27031_6_gram429_run0 : Option (Grid 12) := box27031_6_gram429_run0Rows.map Grid.ofRows
private theorem box27031_6_gram429_run0_eq : (box27031_6_gram427_right.bind (run row27031Orientation.signs 7 0x40a8804384a084708043a4708470)) = box27031_6_gram429_run0 := by decide +kernel

private theorem box27031_6_gram429_run : box27031_6_gram427_right.bind (run row27031Orientation.signs 7 0x40a8804384a084708043a4708470) = box27031_6_gram429_run0 :=
  box27031_6_gram429_run0_eq

def box27031_6_gram429 : Tree 12 := .close 7 0x40a8804384a084708043a4708470
private theorem box27031_6_gram429_checked : box27031_6_gram429.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram427_right = true :=
  Tree.checkToFrom_close_eq box27031_6_gram429_run (by decide +kernel)

def box27031_6_gram427 : Tree 12 := .split 4 0x87a080a3a430a410 4 7 (-66641564686245) box27031_6_gram428 box27031_6_gram429
private theorem box27031_6_gram427_checked : box27031_6_gram427.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram426_left = true :=
  Tree.checkToFrom_split_eq box27031_6_gram427_run box27031_6_gram427_left_eq box27031_6_gram427_right_eq box27031_6_gram428_checked box27031_6_gram429_checked

private def box27031_6_gram430_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram426_right.bind (run row27031Orientation.signs 8 0x3210213032107130213073a032a0a430))).map Grid.toRows)
private def box27031_6_gram430_run0 : Option (Grid 12) := box27031_6_gram430_run0Rows.map Grid.ofRows
private theorem box27031_6_gram430_run0_eq : (box27031_6_gram426_right.bind (run row27031Orientation.signs 8 0x3210213032107130213073a032a0a430)) = box27031_6_gram430_run0 := by decide +kernel

private theorem box27031_6_gram430_run : box27031_6_gram426_right.bind (run row27031Orientation.signs 8 0x3210213032107130213073a032a0a430) = box27031_6_gram430_run0 :=
  box27031_6_gram430_run0_eq

private def box27031_6_gram430_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram430_run0 0 0 4 7 (-66641564686245) false).map Grid.toRows)
private def box27031_6_gram430_left : Option (Grid 12) := box27031_6_gram430_leftRows.map Grid.ofRows
private theorem box27031_6_gram430_left_eq : splitChild? row27031Orientation.signs box27031_6_gram430_run0 0 0 4 7 (-66641564686245) false = box27031_6_gram430_left := by decide +kernel

private def box27031_6_gram430_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram430_run0 0 0 4 7 (-66641564686245) true).map Grid.toRows)
private def box27031_6_gram430_right : Option (Grid 12) := box27031_6_gram430_rightRows.map Grid.ofRows
private theorem box27031_6_gram430_right_eq : splitChild? row27031Orientation.signs box27031_6_gram430_run0 0 0 4 7 (-66641564686245) true = box27031_6_gram430_right := by decide +kernel

private def box27031_6_gram431_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram430_left.bind (run row27031Orientation.signs 2 0x73417140))).map Grid.toRows)
private def box27031_6_gram431_run0 : Option (Grid 12) := box27031_6_gram431_run0Rows.map Grid.ofRows
private theorem box27031_6_gram431_run0_eq : (box27031_6_gram430_left.bind (run row27031Orientation.signs 2 0x73417140)) = box27031_6_gram431_run0 := by decide +kernel

private theorem box27031_6_gram431_run : box27031_6_gram430_left.bind (run row27031Orientation.signs 2 0x73417140) = box27031_6_gram431_run0 :=
  box27031_6_gram431_run0_eq

private def box27031_6_gram431_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram431_run0 0 0 0 7 (53790518716795) false).map Grid.toRows)
private def box27031_6_gram431_left : Option (Grid 12) := box27031_6_gram431_leftRows.map Grid.ofRows
private theorem box27031_6_gram431_left_eq : splitChild? row27031Orientation.signs box27031_6_gram431_run0 0 0 0 7 (53790518716795) false = box27031_6_gram431_left := by decide +kernel

private def box27031_6_gram431_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram431_run0 0 0 0 7 (53790518716795) true).map Grid.toRows)
private def box27031_6_gram431_right : Option (Grid 12) := box27031_6_gram431_rightRows.map Grid.ofRows
private theorem box27031_6_gram431_right_eq : splitChild? row27031Orientation.signs box27031_6_gram431_run0 0 0 0 7 (53790518716795) true = box27031_6_gram431_right := by decide +kernel

private def box27031_6_gram432_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram431_left.bind (run row27031Orientation.signs 32 0x3194917493729231324021404230742032104297927491747142934142313240743071302130732032104297927491744231713021307320321021304270327073407140))).map Grid.toRows)
private def box27031_6_gram432_run0 : Option (Grid 12) := box27031_6_gram432_run0Rows.map Grid.ofRows
private theorem box27031_6_gram432_run0_eq : (box27031_6_gram431_left.bind (run row27031Orientation.signs 32 0x3194917493729231324021404230742032104297927491747142934142313240743071302130732032104297927491744231713021307320321021304270327073407140)) = box27031_6_gram432_run0 := by decide +kernel

private def box27031_6_gram432_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram432_run0.bind (run row27031Orientation.signs 2 0x31949174))).map Grid.toRows)
private def box27031_6_gram432_run32 : Option (Grid 12) := box27031_6_gram432_run32Rows.map Grid.ofRows
private theorem box27031_6_gram432_run32_eq : (box27031_6_gram432_run0.bind (run row27031Orientation.signs 2 0x31949174)) = box27031_6_gram432_run32 := by decide +kernel

private theorem box27031_6_gram432_run : box27031_6_gram431_left.bind (run row27031Orientation.signs 34 0x3194917493729231324021404230742032104297927491747142934142313240743071302130732032104297927491744231713021307320321021304270327073407140) = box27031_6_gram432_run32 :=
  run_from_eq row27031Orientation.signs 32 2 0x3194917493729231324021404230742032104297927491747142934142313240743071302130732032104297927491744231713021307320321021304270327073407140 box27031_6_gram432_run0_eq (box27031_6_gram432_run32_eq)

def box27031_6_gram432 : Tree 12 := .close 34 0x3194917493729231324021404230742032104297927491747142934142313240743071302130732032104297927491744231713021307320321021304270327073407140
private theorem box27031_6_gram432_checked : box27031_6_gram432.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram431_left = true :=
  Tree.checkToFrom_close_eq box27031_6_gram432_run (by decide +kernel)

private def box27031_6_gram433_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram431_right.bind (run row27031Orientation.signs 7 0x2130321021303210213032707340))).map Grid.toRows)
private def box27031_6_gram433_run0 : Option (Grid 12) := box27031_6_gram433_run0Rows.map Grid.ofRows
private theorem box27031_6_gram433_run0_eq : (box27031_6_gram431_right.bind (run row27031Orientation.signs 7 0x2130321021303210213032707340)) = box27031_6_gram433_run0 := by decide +kernel

private theorem box27031_6_gram433_run : box27031_6_gram431_right.bind (run row27031Orientation.signs 7 0x2130321021303210213032707340) = box27031_6_gram433_run0 :=
  box27031_6_gram433_run0_eq

private def box27031_6_gram433_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram433_run0 0 0 0 10 (53782867319093) false).map Grid.toRows)
private def box27031_6_gram433_left : Option (Grid 12) := box27031_6_gram433_leftRows.map Grid.ofRows
private theorem box27031_6_gram433_left_eq : splitChild? row27031Orientation.signs box27031_6_gram433_run0 0 0 0 10 (53782867319093) false = box27031_6_gram433_left := by decide +kernel

private def box27031_6_gram433_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram433_run0 0 0 0 10 (53782867319093) true).map Grid.toRows)
private def box27031_6_gram433_right : Option (Grid 12) := box27031_6_gram433_rightRows.map Grid.ofRows
private theorem box27031_6_gram433_right_eq : splitChild? row27031Orientation.signs box27031_6_gram433_run0 0 0 0 10 (53782867319093) true = box27031_6_gram433_right := by decide +kernel

private def box27031_6_gram434_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram433_left.bind (run row27031Orientation.signs 3 0x42a0a470a270))).map Grid.toRows)
private def box27031_6_gram434_run0 : Option (Grid 12) := box27031_6_gram434_run0Rows.map Grid.ofRows
private theorem box27031_6_gram434_run0_eq : (box27031_6_gram433_left.bind (run row27031Orientation.signs 3 0x42a0a470a270)) = box27031_6_gram434_run0 := by decide +kernel

private theorem box27031_6_gram434_run : box27031_6_gram433_left.bind (run row27031Orientation.signs 3 0x42a0a470a270) = box27031_6_gram434_run0 :=
  box27031_6_gram434_run0_eq

private def box27031_6_gram434_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram434_run0 0 0 4 7 (-89930292986378) false).map Grid.toRows)
private def box27031_6_gram434_left : Option (Grid 12) := box27031_6_gram434_leftRows.map Grid.ofRows
private theorem box27031_6_gram434_left_eq : splitChild? row27031Orientation.signs box27031_6_gram434_run0 0 0 4 7 (-89930292986378) false = box27031_6_gram434_left := by decide +kernel

private def box27031_6_gram434_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram434_run0 0 0 4 7 (-89930292986378) true).map Grid.toRows)
private def box27031_6_gram434_right : Option (Grid 12) := box27031_6_gram434_rightRows.map Grid.ofRows
private theorem box27031_6_gram434_right_eq : splitChild? row27031Orientation.signs box27031_6_gram434_run0 0 0 4 7 (-89930292986378) true = box27031_6_gram434_right := by decide +kernel

private def box27031_6_gram435_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram434_left.bind (run row27031Orientation.signs 9 0x90749043907292a19341a140a97491747140))).map Grid.toRows)
private def box27031_6_gram435_run0 : Option (Grid 12) := box27031_6_gram435_run0Rows.map Grid.ofRows
private theorem box27031_6_gram435_run0_eq : (box27031_6_gram434_left.bind (run row27031Orientation.signs 9 0x90749043907292a19341a140a97491747140)) = box27031_6_gram435_run0 := by decide +kernel

private theorem box27031_6_gram435_run : box27031_6_gram434_left.bind (run row27031Orientation.signs 9 0x90749043907292a19341a140a97491747140) = box27031_6_gram435_run0 :=
  box27031_6_gram435_run0_eq

def box27031_6_gram435 : Tree 12 := .close 9 0x90749043907292a19341a140a97491747140
private theorem box27031_6_gram435_checked : box27031_6_gram435.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram434_left = true :=
  Tree.checkToFrom_close_eq box27031_6_gram435_run (by decide +kernel)

private def box27031_6_gram436_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram434_right.bind (run row27031Orientation.signs 4 0x3240429792744270))).map Grid.toRows)
private def box27031_6_gram436_run0 : Option (Grid 12) := box27031_6_gram436_run0Rows.map Grid.ofRows
private theorem box27031_6_gram436_run0_eq : (box27031_6_gram434_right.bind (run row27031Orientation.signs 4 0x3240429792744270)) = box27031_6_gram436_run0 := by decide +kernel

private theorem box27031_6_gram436_run : box27031_6_gram434_right.bind (run row27031Orientation.signs 4 0x3240429792744270) = box27031_6_gram436_run0 :=
  box27031_6_gram436_run0_eq

def box27031_6_gram436 : Tree 12 := .close 4 0x3240429792744270
private theorem box27031_6_gram436_checked : box27031_6_gram436.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram434_right = true :=
  Tree.checkToFrom_close_eq box27031_6_gram436_run (by decide +kernel)

def box27031_6_gram434 : Tree 12 := .split 3 0x42a0a470a270 4 7 (-89930292986378) box27031_6_gram435 box27031_6_gram436
private theorem box27031_6_gram434_checked : box27031_6_gram434.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram433_left = true :=
  Tree.checkToFrom_split_eq box27031_6_gram434_run box27031_6_gram434_left_eq box27031_6_gram434_right_eq box27031_6_gram435_checked box27031_6_gram436_checked

private def box27031_6_gram437_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram433_right.bind (run row27031Orientation.signs 15 0xa051504154a050a454a1a45154a0a140a4515041a14054a1a451a470a120))).map Grid.toRows)
private def box27031_6_gram437_run0 : Option (Grid 12) := box27031_6_gram437_run0Rows.map Grid.ofRows
private theorem box27031_6_gram437_run0_eq : (box27031_6_gram433_right.bind (run row27031Orientation.signs 15 0xa051504154a050a454a1a45154a0a140a4515041a14054a1a451a470a120)) = box27031_6_gram437_run0 := by decide +kernel

private theorem box27031_6_gram437_run : box27031_6_gram433_right.bind (run row27031Orientation.signs 15 0xa051504154a050a454a1a45154a0a140a4515041a14054a1a451a470a120) = box27031_6_gram437_run0 :=
  box27031_6_gram437_run0_eq

def box27031_6_gram437 : Tree 12 := .close 15 0xa051504154a050a454a1a45154a0a140a4515041a14054a1a451a470a120
private theorem box27031_6_gram437_checked : box27031_6_gram437.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram433_right = true :=
  Tree.checkToFrom_close_eq box27031_6_gram437_run (by decide +kernel)

def box27031_6_gram433 : Tree 12 := .split 7 0x2130321021303210213032707340 0 10 (53782867319093) box27031_6_gram434 box27031_6_gram437
private theorem box27031_6_gram433_checked : box27031_6_gram433.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram431_right = true :=
  Tree.checkToFrom_split_eq box27031_6_gram433_run box27031_6_gram433_left_eq box27031_6_gram433_right_eq box27031_6_gram434_checked box27031_6_gram437_checked

def box27031_6_gram431 : Tree 12 := .split 2 0x73417140 0 7 (53790518716795) box27031_6_gram432 box27031_6_gram433
private theorem box27031_6_gram431_checked : box27031_6_gram431.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram430_left = true :=
  Tree.checkToFrom_split_eq box27031_6_gram431_run box27031_6_gram431_left_eq box27031_6_gram431_right_eq box27031_6_gram432_checked box27031_6_gram433_checked

private def box27031_6_gram438_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram430_right.bind (run row27031Orientation.signs 24 0x914393419143934191439341914393419143934190312130914393419143904393419143934132707340917473417140))).map Grid.toRows)
private def box27031_6_gram438_run0 : Option (Grid 12) := box27031_6_gram438_run0Rows.map Grid.ofRows
private theorem box27031_6_gram438_run0_eq : (box27031_6_gram430_right.bind (run row27031Orientation.signs 24 0x914393419143934191439341914393419143934190312130914393419143904393419143934132707340917473417140)) = box27031_6_gram438_run0 := by decide +kernel

private theorem box27031_6_gram438_run : box27031_6_gram430_right.bind (run row27031Orientation.signs 24 0x914393419143934191439341914393419143934190312130914393419143904393419143934132707340917473417140) = box27031_6_gram438_run0 :=
  box27031_6_gram438_run0_eq

private def box27031_6_gram438_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram438_run0 0 0 0 7 (53790518716795) false).map Grid.toRows)
private def box27031_6_gram438_left : Option (Grid 12) := box27031_6_gram438_leftRows.map Grid.ofRows
private theorem box27031_6_gram438_left_eq : splitChild? row27031Orientation.signs box27031_6_gram438_run0 0 0 0 7 (53790518716795) false = box27031_6_gram438_left := by decide +kernel

private def box27031_6_gram438_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram438_run0 0 0 0 7 (53790518716795) true).map Grid.toRows)
private def box27031_6_gram438_right : Option (Grid 12) := box27031_6_gram438_rightRows.map Grid.ofRows
private theorem box27031_6_gram438_right_eq : splitChild? row27031Orientation.signs box27031_6_gram438_run0 0 0 0 7 (53790518716795) true = box27031_6_gram438_right := by decide +kernel

private def box27031_6_gram439_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram438_left.bind (run row27031Orientation.signs 10 0x9043937290727032904192313270734073203210))).map Grid.toRows)
private def box27031_6_gram439_run0 : Option (Grid 12) := box27031_6_gram439_run0Rows.map Grid.ofRows
private theorem box27031_6_gram439_run0_eq : (box27031_6_gram438_left.bind (run row27031Orientation.signs 10 0x9043937290727032904192313270734073203210)) = box27031_6_gram439_run0 := by decide +kernel

private theorem box27031_6_gram439_run : box27031_6_gram438_left.bind (run row27031Orientation.signs 10 0x9043937290727032904192313270734073203210) = box27031_6_gram439_run0 :=
  box27031_6_gram439_run0_eq

def box27031_6_gram439 : Tree 12 := .close 10 0x9043937290727032904192313270734073203210
private theorem box27031_6_gram439_checked : box27031_6_gram439.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram438_left = true :=
  Tree.checkToFrom_close_eq box27031_6_gram439_run (by decide +kernel)

private def box27031_6_gram440_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram438_right.bind (run row27031Orientation.signs 10 0x9430931091749143907293419041923171403210))).map Grid.toRows)
private def box27031_6_gram440_run0 : Option (Grid 12) := box27031_6_gram440_run0Rows.map Grid.ofRows
private theorem box27031_6_gram440_run0_eq : (box27031_6_gram438_right.bind (run row27031Orientation.signs 10 0x9430931091749143907293419041923171403210)) = box27031_6_gram440_run0 := by decide +kernel

private theorem box27031_6_gram440_run : box27031_6_gram438_right.bind (run row27031Orientation.signs 10 0x9430931091749143907293419041923171403210) = box27031_6_gram440_run0 :=
  box27031_6_gram440_run0_eq

def box27031_6_gram440 : Tree 12 := .close 10 0x9430931091749143907293419041923171403210
private theorem box27031_6_gram440_checked : box27031_6_gram440.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram438_right = true :=
  Tree.checkToFrom_close_eq box27031_6_gram440_run (by decide +kernel)

def box27031_6_gram438 : Tree 12 := .split 24 0x914393419143934191439341914393419143934190312130914393419143904393419143934132707340917473417140 0 7 (53790518716795) box27031_6_gram439 box27031_6_gram440
private theorem box27031_6_gram438_checked : box27031_6_gram438.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram430_right = true :=
  Tree.checkToFrom_split_eq box27031_6_gram438_run box27031_6_gram438_left_eq box27031_6_gram438_right_eq box27031_6_gram439_checked box27031_6_gram440_checked

def box27031_6_gram430 : Tree 12 := .split 8 0x3210213032107130213073a032a0a430 4 7 (-66641564686245) box27031_6_gram431 box27031_6_gram438
private theorem box27031_6_gram430_checked : box27031_6_gram430.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram426_right = true :=
  Tree.checkToFrom_split_eq box27031_6_gram430_run box27031_6_gram430_left_eq box27031_6_gram430_right_eq box27031_6_gram431_checked box27031_6_gram438_checked

def box27031_6_gram426 : Tree 12 := .split 1 0x7340 0 10 (30132248973081) box27031_6_gram427 box27031_6_gram430
private theorem box27031_6_gram426_checked : box27031_6_gram426.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram425_left = true :=
  Tree.checkToFrom_split_eq box27031_6_gram426_run box27031_6_gram426_left_eq box27031_6_gram426_right_eq box27031_6_gram427_checked box27031_6_gram430_checked

private theorem box27031_6_gram441_run : box27031_6_gram425_right.bind (run row27031Orientation.signs 0 0x0) = box27031_6_gram425_right :=
  run_from_zero row27031Orientation.signs 0 box27031_6_gram425_right

private def box27031_6_gram441_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram425_right 0 0 0 10 (30132248973081) false).map Grid.toRows)
private def box27031_6_gram441_left : Option (Grid 12) := box27031_6_gram441_leftRows.map Grid.ofRows
private theorem box27031_6_gram441_left_eq : splitChild? row27031Orientation.signs box27031_6_gram425_right 0 0 0 10 (30132248973081) false = box27031_6_gram441_left := by decide +kernel

private def box27031_6_gram441_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram425_right 0 0 0 10 (30132248973081) true).map Grid.toRows)
private def box27031_6_gram441_right : Option (Grid 12) := box27031_6_gram441_rightRows.map Grid.ofRows
private theorem box27031_6_gram441_right_eq : splitChild? row27031Orientation.signs box27031_6_gram425_right 0 0 0 10 (30132248973081) true = box27031_6_gram441_right := by decide +kernel

private def box27031_6_gram442_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram441_left.bind (run row27031Orientation.signs 5 0x70a2a27070a273a0a430))).map Grid.toRows)
private def box27031_6_gram442_run0 : Option (Grid 12) := box27031_6_gram442_run0Rows.map Grid.ofRows
private theorem box27031_6_gram442_run0_eq : (box27031_6_gram441_left.bind (run row27031Orientation.signs 5 0x70a2a27070a273a0a430)) = box27031_6_gram442_run0 := by decide +kernel

private theorem box27031_6_gram442_run : box27031_6_gram441_left.bind (run row27031Orientation.signs 5 0x70a2a27070a273a0a430) = box27031_6_gram442_run0 :=
  box27031_6_gram442_run0_eq

private def box27031_6_gram442_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram442_run0 0 0 4 7 (-66641564686245) false).map Grid.toRows)
private def box27031_6_gram442_left : Option (Grid 12) := box27031_6_gram442_leftRows.map Grid.ofRows
private theorem box27031_6_gram442_left_eq : splitChild? row27031Orientation.signs box27031_6_gram442_run0 0 0 4 7 (-66641564686245) false = box27031_6_gram442_left := by decide +kernel

private def box27031_6_gram442_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram442_run0 0 0 4 7 (-66641564686245) true).map Grid.toRows)
private def box27031_6_gram442_right : Option (Grid 12) := box27031_6_gram442_rightRows.map Grid.ofRows
private theorem box27031_6_gram442_right_eq : splitChild? row27031Orientation.signs box27031_6_gram442_run0 0 0 4 7 (-66641564686245) true = box27031_6_gram442_right := by decide +kernel

private def box27031_6_gram443_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram442_left.bind (run row27031Orientation.signs 3 0xa49742977340))).map Grid.toRows)
private def box27031_6_gram443_run0 : Option (Grid 12) := box27031_6_gram443_run0Rows.map Grid.ofRows
private theorem box27031_6_gram443_run0_eq : (box27031_6_gram442_left.bind (run row27031Orientation.signs 3 0xa49742977340)) = box27031_6_gram443_run0 := by decide +kernel

private theorem box27031_6_gram443_run : box27031_6_gram442_left.bind (run row27031Orientation.signs 3 0xa49742977340) = box27031_6_gram443_run0 :=
  box27031_6_gram443_run0_eq

private def box27031_6_gram443_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram443_run0 0 0 0 7 (120569521794626) false).map Grid.toRows)
private def box27031_6_gram443_left : Option (Grid 12) := box27031_6_gram443_leftRows.map Grid.ofRows
private theorem box27031_6_gram443_left_eq : splitChild? row27031Orientation.signs box27031_6_gram443_run0 0 0 0 7 (120569521794626) false = box27031_6_gram443_left := by decide +kernel

private def box27031_6_gram443_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram443_run0 0 0 0 7 (120569521794626) true).map Grid.toRows)
private def box27031_6_gram443_right : Option (Grid 12) := box27031_6_gram443_rightRows.map Grid.ofRows
private theorem box27031_6_gram443_right_eq : splitChild? row27031Orientation.signs box27031_6_gram443_run0 0 0 0 7 (120569521794626) true = box27031_6_gram443_right := by decide +kernel

private def box27031_6_gram444_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram443_left.bind (run row27031Orientation.signs 7 0x4270917442a0a470a27071407130))).map Grid.toRows)
private def box27031_6_gram444_run0 : Option (Grid 12) := box27031_6_gram444_run0Rows.map Grid.ofRows
private theorem box27031_6_gram444_run0_eq : (box27031_6_gram443_left.bind (run row27031Orientation.signs 7 0x4270917442a0a470a27071407130)) = box27031_6_gram444_run0 := by decide +kernel

private theorem box27031_6_gram444_run : box27031_6_gram443_left.bind (run row27031Orientation.signs 7 0x4270917442a0a470a27071407130) = box27031_6_gram444_run0 :=
  box27031_6_gram444_run0_eq

private def box27031_6_gram444_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram444_run0 0 0 0 10 (6481630627068) false).map Grid.toRows)
private def box27031_6_gram444_left : Option (Grid 12) := box27031_6_gram444_leftRows.map Grid.ofRows
private theorem box27031_6_gram444_left_eq : splitChild? row27031Orientation.signs box27031_6_gram444_run0 0 0 0 10 (6481630627068) false = box27031_6_gram444_left := by decide +kernel

private def box27031_6_gram444_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram444_run0 0 0 0 10 (6481630627068) true).map Grid.toRows)
private def box27031_6_gram444_right : Option (Grid 12) := box27031_6_gram444_rightRows.map Grid.ofRows
private theorem box27031_6_gram444_right_eq : splitChild? row27031Orientation.signs box27031_6_gram444_run0 0 0 0 10 (6481630627068) true = box27031_6_gram444_right := by decide +kernel

private def box27031_6_gram445_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram444_left.bind (run row27031Orientation.signs 6 0x7420429792a1a97121a0a140))).map Grid.toRows)
private def box27031_6_gram445_run0 : Option (Grid 12) := box27031_6_gram445_run0Rows.map Grid.ofRows
private theorem box27031_6_gram445_run0_eq : (box27031_6_gram444_left.bind (run row27031Orientation.signs 6 0x7420429792a1a97121a0a140)) = box27031_6_gram445_run0 := by decide +kernel

private theorem box27031_6_gram445_run : box27031_6_gram444_left.bind (run row27031Orientation.signs 6 0x7420429792a1a97121a0a140) = box27031_6_gram445_run0 :=
  box27031_6_gram445_run0_eq

def box27031_6_gram445 : Tree 12 := .close 6 0x7420429792a1a97121a0a140
private theorem box27031_6_gram445_checked : box27031_6_gram445.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram444_left = true :=
  Tree.checkToFrom_close_eq box27031_6_gram445_run (by decide +kernel)

private def box27031_6_gram446_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram444_right.bind (run row27031Orientation.signs 13 0x429792a1a9714270714021407420429792a1a97121a0a270a140))).map Grid.toRows)
private def box27031_6_gram446_run0 : Option (Grid 12) := box27031_6_gram446_run0Rows.map Grid.ofRows
private theorem box27031_6_gram446_run0_eq : (box27031_6_gram444_right.bind (run row27031Orientation.signs 13 0x429792a1a9714270714021407420429792a1a97121a0a270a140)) = box27031_6_gram446_run0 := by decide +kernel

private theorem box27031_6_gram446_run : box27031_6_gram444_right.bind (run row27031Orientation.signs 13 0x429792a1a9714270714021407420429792a1a97121a0a270a140) = box27031_6_gram446_run0 :=
  box27031_6_gram446_run0_eq

def box27031_6_gram446 : Tree 12 := .close 13 0x429792a1a9714270714021407420429792a1a97121a0a270a140
private theorem box27031_6_gram446_checked : box27031_6_gram446.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram444_right = true :=
  Tree.checkToFrom_close_eq box27031_6_gram446_run (by decide +kernel)

def box27031_6_gram444 : Tree 12 := .split 7 0x4270917442a0a470a27071407130 0 10 (6481630627068) box27031_6_gram445 box27031_6_gram446
private theorem box27031_6_gram444_checked : box27031_6_gram444.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram443_left = true :=
  Tree.checkToFrom_split_eq box27031_6_gram444_run box27031_6_gram444_left_eq box27031_6_gram444_right_eq box27031_6_gram445_checked box27031_6_gram446_checked

private def box27031_6_gram447_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram443_right.bind (run row27031Orientation.signs 13 0x42a0a270423070a2a2703270734070a273417140713073a0a270))).map Grid.toRows)
private def box27031_6_gram447_run0 : Option (Grid 12) := box27031_6_gram447_run0Rows.map Grid.ofRows
private theorem box27031_6_gram447_run0_eq : (box27031_6_gram443_right.bind (run row27031Orientation.signs 13 0x42a0a270423070a2a2703270734070a273417140713073a0a270)) = box27031_6_gram447_run0 := by decide +kernel

private theorem box27031_6_gram447_run : box27031_6_gram443_right.bind (run row27031Orientation.signs 13 0x42a0a270423070a2a2703270734070a273417140713073a0a270) = box27031_6_gram447_run0 :=
  box27031_6_gram447_run0_eq

private def box27031_6_gram447_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram447_run0 0 0 0 10 (6481630627068) false).map Grid.toRows)
private def box27031_6_gram447_left : Option (Grid 12) := box27031_6_gram447_leftRows.map Grid.ofRows
private theorem box27031_6_gram447_left_eq : splitChild? row27031Orientation.signs box27031_6_gram447_run0 0 0 0 10 (6481630627068) false = box27031_6_gram447_left := by decide +kernel

private def box27031_6_gram447_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram447_run0 0 0 0 10 (6481630627068) true).map Grid.toRows)
private def box27031_6_gram447_right : Option (Grid 12) := box27031_6_gram447_rightRows.map Grid.ofRows
private theorem box27031_6_gram447_right_eq : splitChild? row27031Orientation.signs box27031_6_gram447_run0 0 0 0 10 (6481630627068) true = box27031_6_gram447_right := by decide +kernel

private def box27031_6_gram448_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram447_left.bind (run row27031Orientation.signs 8 0x7420429792744297927442a0a470a270))).map Grid.toRows)
private def box27031_6_gram448_run0 : Option (Grid 12) := box27031_6_gram448_run0Rows.map Grid.ofRows
private theorem box27031_6_gram448_run0_eq : (box27031_6_gram447_left.bind (run row27031Orientation.signs 8 0x7420429792744297927442a0a470a270)) = box27031_6_gram448_run0 := by decide +kernel

private theorem box27031_6_gram448_run : box27031_6_gram447_left.bind (run row27031Orientation.signs 8 0x7420429792744297927442a0a470a270) = box27031_6_gram448_run0 :=
  box27031_6_gram448_run0_eq

def box27031_6_gram448 : Tree 12 := .close 8 0x7420429792744297927442a0a470a270
private theorem box27031_6_gram448_checked : box27031_6_gram448.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram447_left = true :=
  Tree.checkToFrom_close_eq box27031_6_gram448_run (by decide +kernel)

private def box27031_6_gram449_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram447_right.bind (run row27031Orientation.signs 5 0x742042979274427070a2))).map Grid.toRows)
private def box27031_6_gram449_run0 : Option (Grid 12) := box27031_6_gram449_run0Rows.map Grid.ofRows
private theorem box27031_6_gram449_run0_eq : (box27031_6_gram447_right.bind (run row27031Orientation.signs 5 0x742042979274427070a2)) = box27031_6_gram449_run0 := by decide +kernel

private theorem box27031_6_gram449_run : box27031_6_gram447_right.bind (run row27031Orientation.signs 5 0x742042979274427070a2) = box27031_6_gram449_run0 :=
  box27031_6_gram449_run0_eq

def box27031_6_gram449 : Tree 12 := .close 5 0x742042979274427070a2
private theorem box27031_6_gram449_checked : box27031_6_gram449.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram447_right = true :=
  Tree.checkToFrom_close_eq box27031_6_gram449_run (by decide +kernel)

def box27031_6_gram447 : Tree 12 := .split 13 0x42a0a270423070a2a2703270734070a273417140713073a0a270 0 10 (6481630627068) box27031_6_gram448 box27031_6_gram449
private theorem box27031_6_gram447_checked : box27031_6_gram447.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram443_right = true :=
  Tree.checkToFrom_split_eq box27031_6_gram447_run box27031_6_gram447_left_eq box27031_6_gram447_right_eq box27031_6_gram448_checked box27031_6_gram449_checked

def box27031_6_gram443 : Tree 12 := .split 3 0xa49742977340 0 7 (120569521794626) box27031_6_gram444 box27031_6_gram447
private theorem box27031_6_gram443_checked : box27031_6_gram443.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram442_left = true :=
  Tree.checkToFrom_split_eq box27031_6_gram443_run box27031_6_gram443_left_eq box27031_6_gram443_right_eq box27031_6_gram444_checked box27031_6_gram447_checked

private def box27031_6_gram450_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram442_right.bind (run row27031Orientation.signs 1 0x4297))).map Grid.toRows)
private def box27031_6_gram450_run0 : Option (Grid 12) := box27031_6_gram450_run0Rows.map Grid.ofRows
private theorem box27031_6_gram450_run0_eq : (box27031_6_gram442_right.bind (run row27031Orientation.signs 1 0x4297)) = box27031_6_gram450_run0 := by decide +kernel

private theorem box27031_6_gram450_run : box27031_6_gram442_right.bind (run row27031Orientation.signs 1 0x4297) = box27031_6_gram450_run0 :=
  box27031_6_gram450_run0_eq

private def box27031_6_gram450_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram450_run0 0 0 0 7 (120569521794626) false).map Grid.toRows)
private def box27031_6_gram450_left : Option (Grid 12) := box27031_6_gram450_leftRows.map Grid.ofRows
private theorem box27031_6_gram450_left_eq : splitChild? row27031Orientation.signs box27031_6_gram450_run0 0 0 0 7 (120569521794626) false = box27031_6_gram450_left := by decide +kernel

private def box27031_6_gram450_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram450_run0 0 0 0 7 (120569521794626) true).map Grid.toRows)
private def box27031_6_gram450_right : Option (Grid 12) := box27031_6_gram450_rightRows.map Grid.ofRows
private theorem box27031_6_gram450_right_eq : splitChild? row27031Orientation.signs box27031_6_gram450_run0 0 0 0 7 (120569521794626) true = box27031_6_gram450_right := by decide +kernel

private def box27031_6_gram451_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram450_left.bind (run row27031Orientation.signs 24 0x74204297927474a042a0a48084708740804387a084a0a4838073847187a0a470a4308073a37073407341a27071407130))).map Grid.toRows)
private def box27031_6_gram451_run0 : Option (Grid 12) := box27031_6_gram451_run0Rows.map Grid.ofRows
private theorem box27031_6_gram451_run0_eq : (box27031_6_gram450_left.bind (run row27031Orientation.signs 24 0x74204297927474a042a0a48084708740804387a084a0a4838073847187a0a470a4308073a37073407341a27071407130)) = box27031_6_gram451_run0 := by decide +kernel

private theorem box27031_6_gram451_run : box27031_6_gram450_left.bind (run row27031Orientation.signs 24 0x74204297927474a042a0a48084708740804387a084a0a4838073847187a0a470a4308073a37073407341a27071407130) = box27031_6_gram451_run0 :=
  box27031_6_gram451_run0_eq

def box27031_6_gram451 : Tree 12 := .close 24 0x74204297927474a042a0a48084708740804387a084a0a4838073847187a0a470a4308073a37073407341a27071407130
private theorem box27031_6_gram451_checked : box27031_6_gram451.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram450_left = true :=
  Tree.checkToFrom_close_eq box27031_6_gram451_run (by decide +kernel)

private def box27031_6_gram452_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram450_right.bind (run row27031Orientation.signs 10 0x423032707340907470a27341a270714071307320))).map Grid.toRows)
private def box27031_6_gram452_run0 : Option (Grid 12) := box27031_6_gram452_run0Rows.map Grid.ofRows
private theorem box27031_6_gram452_run0_eq : (box27031_6_gram450_right.bind (run row27031Orientation.signs 10 0x423032707340907470a27341a270714071307320)) = box27031_6_gram452_run0 := by decide +kernel

private theorem box27031_6_gram452_run : box27031_6_gram450_right.bind (run row27031Orientation.signs 10 0x423032707340907470a27341a270714071307320) = box27031_6_gram452_run0 :=
  box27031_6_gram452_run0_eq

private def box27031_6_gram452_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram452_run0 0 0 0 10 (6481630627068) false).map Grid.toRows)
private def box27031_6_gram452_left : Option (Grid 12) := box27031_6_gram452_leftRows.map Grid.ofRows
private theorem box27031_6_gram452_left_eq : splitChild? row27031Orientation.signs box27031_6_gram452_run0 0 0 0 10 (6481630627068) false = box27031_6_gram452_left := by decide +kernel

private def box27031_6_gram452_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram452_run0 0 0 0 10 (6481630627068) true).map Grid.toRows)
private def box27031_6_gram452_right : Option (Grid 12) := box27031_6_gram452_rightRows.map Grid.ofRows
private theorem box27031_6_gram452_right_eq : splitChild? row27031Orientation.signs box27031_6_gram452_run0 0 0 0 10 (6481630627068) true = box27031_6_gram452_right := by decide +kernel

private def box27031_6_gram453_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram452_left.bind (run row27031Orientation.signs 32 0x109391439072928193419180984098749143814380439072934184a082a091a021a0a480a1808740a140a97492749174a4838043907284a0a4704270a430927480a370a2847142a0a370a270a410a310))).map Grid.toRows)
private def box27031_6_gram453_run0 : Option (Grid 12) := box27031_6_gram453_run0Rows.map Grid.ofRows
private theorem box27031_6_gram453_run0_eq : (box27031_6_gram452_left.bind (run row27031Orientation.signs 32 0x109391439072928193419180984098749143814380439072934184a082a091a021a0a480a1808740a140a97492749174a4838043907284a0a4704270a430927480a370a2847142a0a370a270a410a310)) = box27031_6_gram453_run0 := by decide +kernel

private def box27031_6_gram453_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram453_run0.bind (run row27031Orientation.signs 8 0x10939143907292819341918098409874))).map Grid.toRows)
private def box27031_6_gram453_run32 : Option (Grid 12) := box27031_6_gram453_run32Rows.map Grid.ofRows
private theorem box27031_6_gram453_run32_eq : (box27031_6_gram453_run0.bind (run row27031Orientation.signs 8 0x10939143907292819341918098409874)) = box27031_6_gram453_run32 := by decide +kernel

private theorem box27031_6_gram453_run : box27031_6_gram452_left.bind (run row27031Orientation.signs 40 0x109391439072928193419180984098749143814380439072934184a082a091a021a0a480a1808740a140a97492749174a4838043907284a0a4704270a430927480a370a2847142a0a370a270a410a310) = box27031_6_gram453_run32 :=
  run_from_eq row27031Orientation.signs 32 8 0x109391439072928193419180984098749143814380439072934184a082a091a021a0a480a1808740a140a97492749174a4838043907284a0a4704270a430927480a370a2847142a0a370a270a410a310 box27031_6_gram453_run0_eq (box27031_6_gram453_run32_eq)

def box27031_6_gram453 : Tree 12 := .close 40 0x109391439072928193419180984098749143814380439072934184a082a091a021a0a480a1808740a140a97492749174a4838043907284a0a4704270a430927480a370a2847142a0a370a270a410a310
private theorem box27031_6_gram453_checked : box27031_6_gram453.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram452_left = true :=
  Tree.checkToFrom_close_eq box27031_6_gram453_run (by decide +kernel)

private def box27031_6_gram454_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram452_right.bind (run row27031Orientation.signs 30 0x90419180984091438043934198a084a0a480a97080439172907284a021a0a14071409274917480738471a470a2704270734070a242a0a470a270a430))).map Grid.toRows)
private def box27031_6_gram454_run0 : Option (Grid 12) := box27031_6_gram454_run0Rows.map Grid.ofRows
private theorem box27031_6_gram454_run0_eq : (box27031_6_gram452_right.bind (run row27031Orientation.signs 30 0x90419180984091438043934198a084a0a480a97080439172907284a021a0a14071409274917480738471a470a2704270734070a242a0a470a270a430)) = box27031_6_gram454_run0 := by decide +kernel

private theorem box27031_6_gram454_run : box27031_6_gram452_right.bind (run row27031Orientation.signs 30 0x90419180984091438043934198a084a0a480a97080439172907284a021a0a14071409274917480738471a470a2704270734070a242a0a470a270a430) = box27031_6_gram454_run0 :=
  box27031_6_gram454_run0_eq

def box27031_6_gram454 : Tree 12 := .close 30 0x90419180984091438043934198a084a0a480a97080439172907284a021a0a14071409274917480738471a470a2704270734070a242a0a470a270a430
private theorem box27031_6_gram454_checked : box27031_6_gram454.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram452_right = true :=
  Tree.checkToFrom_close_eq box27031_6_gram454_run (by decide +kernel)

def box27031_6_gram452 : Tree 12 := .split 10 0x423032707340907470a27341a270714071307320 0 10 (6481630627068) box27031_6_gram453 box27031_6_gram454
private theorem box27031_6_gram452_checked : box27031_6_gram452.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram450_right = true :=
  Tree.checkToFrom_split_eq box27031_6_gram452_run box27031_6_gram452_left_eq box27031_6_gram452_right_eq box27031_6_gram453_checked box27031_6_gram454_checked

def box27031_6_gram450 : Tree 12 := .split 1 0x4297 0 7 (120569521794626) box27031_6_gram451 box27031_6_gram452
private theorem box27031_6_gram450_checked : box27031_6_gram450.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram442_right = true :=
  Tree.checkToFrom_split_eq box27031_6_gram450_run box27031_6_gram450_left_eq box27031_6_gram450_right_eq box27031_6_gram451_checked box27031_6_gram452_checked

def box27031_6_gram442 : Tree 12 := .split 5 0x70a2a27070a273a0a430 4 7 (-66641564686245) box27031_6_gram443 box27031_6_gram450
private theorem box27031_6_gram442_checked : box27031_6_gram442.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram441_left = true :=
  Tree.checkToFrom_split_eq box27031_6_gram442_run box27031_6_gram442_left_eq box27031_6_gram442_right_eq box27031_6_gram443_checked box27031_6_gram450_checked

private def box27031_6_gram455_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram441_right.bind (run row27031Orientation.signs 16 0x4210321070a2a2702130321071302130321070a2a2707340213070a273a032a0))).map Grid.toRows)
private def box27031_6_gram455_run0 : Option (Grid 12) := box27031_6_gram455_run0Rows.map Grid.ofRows
private theorem box27031_6_gram455_run0_eq : (box27031_6_gram441_right.bind (run row27031Orientation.signs 16 0x4210321070a2a2702130321071302130321070a2a2707340213070a273a032a0)) = box27031_6_gram455_run0 := by decide +kernel

private theorem box27031_6_gram455_run : box27031_6_gram441_right.bind (run row27031Orientation.signs 16 0x4210321070a2a2702130321071302130321070a2a2707340213070a273a032a0) = box27031_6_gram455_run0 :=
  box27031_6_gram455_run0_eq

private def box27031_6_gram455_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram455_run0 0 0 4 7 (-66641564686245) false).map Grid.toRows)
private def box27031_6_gram455_left : Option (Grid 12) := box27031_6_gram455_leftRows.map Grid.ofRows
private theorem box27031_6_gram455_left_eq : splitChild? row27031Orientation.signs box27031_6_gram455_run0 0 0 4 7 (-66641564686245) false = box27031_6_gram455_left := by decide +kernel

private def box27031_6_gram455_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram455_run0 0 0 4 7 (-66641564686245) true).map Grid.toRows)
private def box27031_6_gram455_right : Option (Grid 12) := box27031_6_gram455_rightRows.map Grid.ofRows
private theorem box27031_6_gram455_right_eq : splitChild? row27031Orientation.signs box27031_6_gram455_run0 0 0 4 7 (-66641564686245) true = box27031_6_gram455_right := by decide +kernel

private def box27031_6_gram456_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram455_left.bind (run row27031Orientation.signs 1 0x4297))).map Grid.toRows)
private def box27031_6_gram456_run0 : Option (Grid 12) := box27031_6_gram456_run0Rows.map Grid.ofRows
private theorem box27031_6_gram456_run0_eq : (box27031_6_gram455_left.bind (run row27031Orientation.signs 1 0x4297)) = box27031_6_gram456_run0 := by decide +kernel

private theorem box27031_6_gram456_run : box27031_6_gram455_left.bind (run row27031Orientation.signs 1 0x4297) = box27031_6_gram456_run0 :=
  box27031_6_gram456_run0_eq

private def box27031_6_gram456_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram456_run0 0 0 0 10 (53782867319093) false).map Grid.toRows)
private def box27031_6_gram456_left : Option (Grid 12) := box27031_6_gram456_leftRows.map Grid.ofRows
private theorem box27031_6_gram456_left_eq : splitChild? row27031Orientation.signs box27031_6_gram456_run0 0 0 0 10 (53782867319093) false = box27031_6_gram456_left := by decide +kernel

private def box27031_6_gram456_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram456_run0 0 0 0 10 (53782867319093) true).map Grid.toRows)
private def box27031_6_gram456_right : Option (Grid 12) := box27031_6_gram456_rightRows.map Grid.ofRows
private theorem box27031_6_gram456_right_eq : splitChild? row27031Orientation.signs box27031_6_gram456_run0 0 0 0 10 (53782867319093) true = box27031_6_gram456_right := by decide +kernel

private def box27031_6_gram457_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram456_left.bind (run row27031Orientation.signs 7 0x70a2a27070a242a0a470a270a430))).map Grid.toRows)
private def box27031_6_gram457_run0 : Option (Grid 12) := box27031_6_gram457_run0Rows.map Grid.ofRows
private theorem box27031_6_gram457_run0_eq : (box27031_6_gram456_left.bind (run row27031Orientation.signs 7 0x70a2a27070a242a0a470a270a430)) = box27031_6_gram457_run0 := by decide +kernel

private theorem box27031_6_gram457_run : box27031_6_gram456_left.bind (run row27031Orientation.signs 7 0x70a2a27070a242a0a470a270a430) = box27031_6_gram457_run0 :=
  box27031_6_gram457_run0_eq

private def box27031_6_gram457_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram457_run0 0 0 4 7 (-89930292986378) false).map Grid.toRows)
private def box27031_6_gram457_left : Option (Grid 12) := box27031_6_gram457_leftRows.map Grid.ofRows
private theorem box27031_6_gram457_left_eq : splitChild? row27031Orientation.signs box27031_6_gram457_run0 0 0 4 7 (-89930292986378) false = box27031_6_gram457_left := by decide +kernel

private def box27031_6_gram457_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram457_run0 0 0 4 7 (-89930292986378) true).map Grid.toRows)
private def box27031_6_gram457_right : Option (Grid 12) := box27031_6_gram457_rightRows.map Grid.ofRows
private theorem box27031_6_gram457_right_eq : splitChild? row27031Orientation.signs box27031_6_gram457_run0 0 0 4 7 (-89930292986378) true = box27031_6_gram457_right := by decide +kernel

private def box27031_6_gram458_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram457_left.bind (run row27031Orientation.signs 15 0x907490727042903192a790a74297a974937492749174a470427073407140))).map Grid.toRows)
private def box27031_6_gram458_run0 : Option (Grid 12) := box27031_6_gram458_run0Rows.map Grid.ofRows
private theorem box27031_6_gram458_run0_eq : (box27031_6_gram457_left.bind (run row27031Orientation.signs 15 0x907490727042903192a790a74297a974937492749174a470427073407140)) = box27031_6_gram458_run0 := by decide +kernel

private theorem box27031_6_gram458_run : box27031_6_gram457_left.bind (run row27031Orientation.signs 15 0x907490727042903192a790a74297a974937492749174a470427073407140) = box27031_6_gram458_run0 :=
  box27031_6_gram458_run0_eq

def box27031_6_gram458 : Tree 12 := .close 15 0x907490727042903192a790a74297a974937492749174a470427073407140
private theorem box27031_6_gram458_checked : box27031_6_gram458.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram457_left = true :=
  Tree.checkToFrom_close_eq box27031_6_gram458_run (by decide +kernel)

private def box27031_6_gram459_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram457_right.bind (run row27031Orientation.signs 4 0x7420429792744270))).map Grid.toRows)
private def box27031_6_gram459_run0 : Option (Grid 12) := box27031_6_gram459_run0Rows.map Grid.ofRows
private theorem box27031_6_gram459_run0_eq : (box27031_6_gram457_right.bind (run row27031Orientation.signs 4 0x7420429792744270)) = box27031_6_gram459_run0 := by decide +kernel

private theorem box27031_6_gram459_run : box27031_6_gram457_right.bind (run row27031Orientation.signs 4 0x7420429792744270) = box27031_6_gram459_run0 :=
  box27031_6_gram459_run0_eq

def box27031_6_gram459 : Tree 12 := .close 4 0x7420429792744270
private theorem box27031_6_gram459_checked : box27031_6_gram459.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram457_right = true :=
  Tree.checkToFrom_close_eq box27031_6_gram459_run (by decide +kernel)

def box27031_6_gram457 : Tree 12 := .split 7 0x70a2a27070a242a0a470a270a430 4 7 (-89930292986378) box27031_6_gram458 box27031_6_gram459
private theorem box27031_6_gram457_checked : box27031_6_gram457.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram456_left = true :=
  Tree.checkToFrom_split_eq box27031_6_gram457_run box27031_6_gram457_left_eq box27031_6_gram457_right_eq box27031_6_gram458_checked box27031_6_gram459_checked

private def box27031_6_gram460_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram456_right.bind (run row27031Orientation.signs 24 0x7420429792747420429792a7a974a451a2704270a14070a2a451a270a14070a2a451a270a14070a2423132a0a470a430))).map Grid.toRows)
private def box27031_6_gram460_run0 : Option (Grid 12) := box27031_6_gram460_run0Rows.map Grid.ofRows
private theorem box27031_6_gram460_run0_eq : (box27031_6_gram456_right.bind (run row27031Orientation.signs 24 0x7420429792747420429792a7a974a451a2704270a14070a2a451a270a14070a2a451a270a14070a2423132a0a470a430)) = box27031_6_gram460_run0 := by decide +kernel

private theorem box27031_6_gram460_run : box27031_6_gram456_right.bind (run row27031Orientation.signs 24 0x7420429792747420429792a7a974a451a2704270a14070a2a451a270a14070a2a451a270a14070a2423132a0a470a430) = box27031_6_gram460_run0 :=
  box27031_6_gram460_run0_eq

def box27031_6_gram460 : Tree 12 := .close 24 0x7420429792747420429792a7a974a451a2704270a14070a2a451a270a14070a2a451a270a14070a2423132a0a470a430
private theorem box27031_6_gram460_checked : box27031_6_gram460.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram456_right = true :=
  Tree.checkToFrom_close_eq box27031_6_gram460_run (by decide +kernel)

def box27031_6_gram456 : Tree 12 := .split 1 0x4297 0 10 (53782867319093) box27031_6_gram457 box27031_6_gram460
private theorem box27031_6_gram456_checked : box27031_6_gram456.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram455_left = true :=
  Tree.checkToFrom_split_eq box27031_6_gram456_run box27031_6_gram456_left_eq box27031_6_gram456_right_eq box27031_6_gram457_checked box27031_6_gram460_checked

private theorem box27031_6_gram461_run : box27031_6_gram455_right.bind (run row27031Orientation.signs 0 0x0) = box27031_6_gram455_right :=
  run_from_zero row27031Orientation.signs 0 box27031_6_gram455_right

private def box27031_6_gram461_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram455_right 0 0 0 10 (53782867319093) false).map Grid.toRows)
private def box27031_6_gram461_left : Option (Grid 12) := box27031_6_gram461_leftRows.map Grid.ofRows
private theorem box27031_6_gram461_left_eq : splitChild? row27031Orientation.signs box27031_6_gram455_right 0 0 0 10 (53782867319093) false = box27031_6_gram461_left := by decide +kernel

private def box27031_6_gram461_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram455_right 0 0 0 10 (53782867319093) true).map Grid.toRows)
private def box27031_6_gram461_right : Option (Grid 12) := box27031_6_gram461_rightRows.map Grid.ofRows
private theorem box27031_6_gram461_right_eq : splitChild? row27031Orientation.signs box27031_6_gram455_right 0 0 0 10 (53782867319093) true = box27031_6_gram461_right := by decide +kernel

private def box27031_6_gram462_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram461_left.bind (run row27031Orientation.signs 8 0x321070a2a270213070a2423132a0a270))).map Grid.toRows)
private def box27031_6_gram462_run0 : Option (Grid 12) := box27031_6_gram462_run0Rows.map Grid.ofRows
private theorem box27031_6_gram462_run0_eq : (box27031_6_gram461_left.bind (run row27031Orientation.signs 8 0x321070a2a270213070a2423132a0a270)) = box27031_6_gram462_run0 := by decide +kernel

private theorem box27031_6_gram462_run : box27031_6_gram461_left.bind (run row27031Orientation.signs 8 0x321070a2a270213070a2423132a0a270) = box27031_6_gram462_run0 :=
  box27031_6_gram462_run0_eq

private def box27031_6_gram462_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram462_run0 0 0 4 7 (-43352836386112) false).map Grid.toRows)
private def box27031_6_gram462_left : Option (Grid 12) := box27031_6_gram462_leftRows.map Grid.ofRows
private theorem box27031_6_gram462_left_eq : splitChild? row27031Orientation.signs box27031_6_gram462_run0 0 0 4 7 (-43352836386112) false = box27031_6_gram462_left := by decide +kernel

private def box27031_6_gram462_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram462_run0 0 0 4 7 (-43352836386112) true).map Grid.toRows)
private def box27031_6_gram462_right : Option (Grid 12) := box27031_6_gram462_rightRows.map Grid.ofRows
private theorem box27031_6_gram462_right_eq : splitChild? row27031Orientation.signs box27031_6_gram462_run0 0 0 4 7 (-43352836386112) true = box27031_6_gram462_right := by decide +kernel

private def box27031_6_gram463_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram462_left.bind (run row27031Orientation.signs 4 0x7420429792744270))).map Grid.toRows)
private def box27031_6_gram463_run0 : Option (Grid 12) := box27031_6_gram463_run0Rows.map Grid.ofRows
private theorem box27031_6_gram463_run0_eq : (box27031_6_gram462_left.bind (run row27031Orientation.signs 4 0x7420429792744270)) = box27031_6_gram463_run0 := by decide +kernel

private theorem box27031_6_gram463_run : box27031_6_gram462_left.bind (run row27031Orientation.signs 4 0x7420429792744270) = box27031_6_gram463_run0 :=
  box27031_6_gram463_run0_eq

def box27031_6_gram463 : Tree 12 := .close 4 0x7420429792744270
private theorem box27031_6_gram463_checked : box27031_6_gram463.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram462_left = true :=
  Tree.checkToFrom_close_eq box27031_6_gram463_run (by decide +kernel)

private def box27031_6_gram464_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram462_right.bind (run row27031Orientation.signs 10 0x3194917221402130429792744270327073407140))).map Grid.toRows)
private def box27031_6_gram464_run0 : Option (Grid 12) := box27031_6_gram464_run0Rows.map Grid.ofRows
private theorem box27031_6_gram464_run0_eq : (box27031_6_gram462_right.bind (run row27031Orientation.signs 10 0x3194917221402130429792744270327073407140)) = box27031_6_gram464_run0 := by decide +kernel

private theorem box27031_6_gram464_run : box27031_6_gram462_right.bind (run row27031Orientation.signs 10 0x3194917221402130429792744270327073407140) = box27031_6_gram464_run0 :=
  box27031_6_gram464_run0_eq

def box27031_6_gram464 : Tree 12 := .close 10 0x3194917221402130429792744270327073407140
private theorem box27031_6_gram464_checked : box27031_6_gram464.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram462_right = true :=
  Tree.checkToFrom_close_eq box27031_6_gram464_run (by decide +kernel)

def box27031_6_gram462 : Tree 12 := .split 8 0x321070a2a270213070a2423132a0a270 4 7 (-43352836386112) box27031_6_gram463 box27031_6_gram464
private theorem box27031_6_gram462_checked : box27031_6_gram462.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram461_left = true :=
  Tree.checkToFrom_split_eq box27031_6_gram462_run box27031_6_gram462_left_eq box27031_6_gram462_right_eq box27031_6_gram463_checked box27031_6_gram464_checked

private def box27031_6_gram465_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram461_right.bind (run row27031Orientation.signs 32 0x504154a050a454a1a45154a0a470a14070a2a4515021a470a270a1402130321070a2a451a27032707340a1402130321070a2a451a27032707340a1402130321070a2a451a270327073402130a120321070a2a270213070a232a0a270a430))).map Grid.toRows)
private def box27031_6_gram465_run0 : Option (Grid 12) := box27031_6_gram465_run0Rows.map Grid.ofRows
private theorem box27031_6_gram465_run0_eq : (box27031_6_gram461_right.bind (run row27031Orientation.signs 32 0x504154a050a454a1a45154a0a470a14070a2a4515021a470a270a1402130321070a2a451a27032707340a1402130321070a2a451a27032707340a1402130321070a2a451a270327073402130a120321070a2a270213070a232a0a270a430)) = box27031_6_gram465_run0 := by decide +kernel

private def box27031_6_gram465_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram465_run0.bind (run row27031Orientation.signs 15 0x504154a050a454a1a45154a0a470a14070a2a4515021a470a270a1402130))).map Grid.toRows)
private def box27031_6_gram465_run32 : Option (Grid 12) := box27031_6_gram465_run32Rows.map Grid.ofRows
private theorem box27031_6_gram465_run32_eq : (box27031_6_gram465_run0.bind (run row27031Orientation.signs 15 0x504154a050a454a1a45154a0a470a14070a2a4515021a470a270a1402130)) = box27031_6_gram465_run32 := by decide +kernel

private theorem box27031_6_gram465_run : box27031_6_gram461_right.bind (run row27031Orientation.signs 47 0x504154a050a454a1a45154a0a470a14070a2a4515021a470a270a1402130321070a2a451a27032707340a1402130321070a2a451a27032707340a1402130321070a2a451a270327073402130a120321070a2a270213070a232a0a270a430) = box27031_6_gram465_run32 :=
  run_from_eq row27031Orientation.signs 32 15 0x504154a050a454a1a45154a0a470a14070a2a4515021a470a270a1402130321070a2a451a27032707340a1402130321070a2a451a27032707340a1402130321070a2a451a270327073402130a120321070a2a270213070a232a0a270a430 box27031_6_gram465_run0_eq (box27031_6_gram465_run32_eq)

def box27031_6_gram465 : Tree 12 := .close 47 0x504154a050a454a1a45154a0a470a14070a2a4515021a470a270a1402130321070a2a451a27032707340a1402130321070a2a451a27032707340a1402130321070a2a451a270327073402130a120321070a2a270213070a232a0a270a430
private theorem box27031_6_gram465_checked : box27031_6_gram465.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram461_right = true :=
  Tree.checkToFrom_close_eq box27031_6_gram465_run (by decide +kernel)

def box27031_6_gram461 : Tree 12 := .split 0 0x0 0 10 (53782867319093) box27031_6_gram462 box27031_6_gram465
private theorem box27031_6_gram461_checked : box27031_6_gram461.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram455_right = true :=
  Tree.checkToFrom_split_eq box27031_6_gram461_run box27031_6_gram461_left_eq box27031_6_gram461_right_eq box27031_6_gram462_checked box27031_6_gram465_checked

def box27031_6_gram455 : Tree 12 := .split 16 0x4210321070a2a2702130321071302130321070a2a2707340213070a273a032a0 4 7 (-66641564686245) box27031_6_gram456 box27031_6_gram461
private theorem box27031_6_gram455_checked : box27031_6_gram455.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram441_right = true :=
  Tree.checkToFrom_split_eq box27031_6_gram455_run box27031_6_gram455_left_eq box27031_6_gram455_right_eq box27031_6_gram456_checked box27031_6_gram461_checked

def box27031_6_gram441 : Tree 12 := .split 0 0x0 0 10 (30132248973081) box27031_6_gram442 box27031_6_gram455
private theorem box27031_6_gram441_checked : box27031_6_gram441.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram425_right = true :=
  Tree.checkToFrom_split_eq box27031_6_gram441_run box27031_6_gram441_left_eq box27031_6_gram441_right_eq box27031_6_gram442_checked box27031_6_gram455_checked

def box27031_6_gram425 : Tree 12 := .split 0 0x0 0 7 (87516929347612) box27031_6_gram426 box27031_6_gram441
theorem box27031_6_gram425_checked : box27031_6_gram425.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram357_right = true :=
  Tree.checkToFrom_split_eq box27031_6_gram425_run box27031_6_gram425_left_eq box27031_6_gram425_right_eq box27031_6_gram426_checked box27031_6_gram441_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
