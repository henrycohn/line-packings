module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box13.Bounds

/-! # Gram checks for row 27686 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_13_gram451_run : box27686_13_gram450_left.bind (run row27686Orientation.signs 0 0x0) = box27686_13_gram450_left :=
  run_from_zero row27686Orientation.signs 0 box27686_13_gram450_left

private def box27686_13_gram451_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram450_left 0 0 3 7 (62615499902883) false).map Grid.toRows)
private def box27686_13_gram451_left : Option (Grid 12) := box27686_13_gram451_leftRows.map Grid.ofRows
private theorem box27686_13_gram451_left_eq : splitChild? row27686Orientation.signs box27686_13_gram450_left 0 0 3 7 (62615499902883) false = box27686_13_gram451_left := by decide +kernel

private def box27686_13_gram451_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram450_left 0 0 3 7 (62615499902883) true).map Grid.toRows)
private def box27686_13_gram451_right : Option (Grid 12) := box27686_13_gram451_rightRows.map Grid.ofRows
private theorem box27686_13_gram451_right_eq : splitChild? row27686Orientation.signs box27686_13_gram450_left 0 0 3 7 (62615499902883) true = box27686_13_gram451_right := by decide +kernel

private def box27686_13_gram452_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram451_left.bind (run row27686Orientation.signs 1 0x9173))).map Grid.toRows)
private def box27686_13_gram452_run0 : Option (Grid 12) := box27686_13_gram452_run0Rows.map Grid.ofRows
private theorem box27686_13_gram452_run0_eq : (box27686_13_gram451_left.bind (run row27686Orientation.signs 1 0x9173)) = box27686_13_gram452_run0 := by decide +kernel

private theorem box27686_13_gram452_run : box27686_13_gram451_left.bind (run row27686Orientation.signs 1 0x9173) = box27686_13_gram452_run0 :=
  box27686_13_gram452_run0_eq

private def box27686_13_gram452_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram452_run0 0 0 1 10 (67047317874557) false).map Grid.toRows)
private def box27686_13_gram452_left : Option (Grid 12) := box27686_13_gram452_leftRows.map Grid.ofRows
private theorem box27686_13_gram452_left_eq : splitChild? row27686Orientation.signs box27686_13_gram452_run0 0 0 1 10 (67047317874557) false = box27686_13_gram452_left := by decide +kernel

private def box27686_13_gram452_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram452_run0 0 0 1 10 (67047317874557) true).map Grid.toRows)
private def box27686_13_gram452_right : Option (Grid 12) := box27686_13_gram452_rightRows.map Grid.ofRows
private theorem box27686_13_gram452_right_eq : splitChild? row27686Orientation.signs box27686_13_gram452_run0 0 0 1 10 (67047317874557) true = box27686_13_gram452_right := by decide +kernel

private theorem box27686_13_gram453_run : box27686_13_gram452_left.bind (run row27686Orientation.signs 0 0x0) = box27686_13_gram452_left :=
  run_from_zero row27686Orientation.signs 0 box27686_13_gram452_left

private def box27686_13_gram453_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram452_left 0 0 1 7 (-154210004708666) false).map Grid.toRows)
private def box27686_13_gram453_left : Option (Grid 12) := box27686_13_gram453_leftRows.map Grid.ofRows
private theorem box27686_13_gram453_left_eq : splitChild? row27686Orientation.signs box27686_13_gram452_left 0 0 1 7 (-154210004708666) false = box27686_13_gram453_left := by decide +kernel

private def box27686_13_gram453_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram452_left 0 0 1 7 (-154210004708666) true).map Grid.toRows)
private def box27686_13_gram453_right : Option (Grid 12) := box27686_13_gram453_rightRows.map Grid.ofRows
private theorem box27686_13_gram453_right_eq : splitChild? row27686Orientation.signs box27686_13_gram452_left 0 0 1 7 (-154210004708666) true = box27686_13_gram453_right := by decide +kernel

private def box27686_13_gram454_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram453_left.bind (run row27686Orientation.signs 2 0x31203271))).map Grid.toRows)
private def box27686_13_gram454_run0 : Option (Grid 12) := box27686_13_gram454_run0Rows.map Grid.ofRows
private theorem box27686_13_gram454_run0_eq : (box27686_13_gram453_left.bind (run row27686Orientation.signs 2 0x31203271)) = box27686_13_gram454_run0 := by decide +kernel

private theorem box27686_13_gram454_run : box27686_13_gram453_left.bind (run row27686Orientation.signs 2 0x31203271) = box27686_13_gram454_run0 :=
  box27686_13_gram454_run0_eq

def box27686_13_gram454 : Tree 12 := .close 2 0x31203271
private theorem box27686_13_gram454_checked : box27686_13_gram454.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram453_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram454_run (by decide +kernel)

private def box27686_13_gram455_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram453_right.bind (run row27686Orientation.signs 1 0x9741))).map Grid.toRows)
private def box27686_13_gram455_run0 : Option (Grid 12) := box27686_13_gram455_run0Rows.map Grid.ofRows
private theorem box27686_13_gram455_run0_eq : (box27686_13_gram453_right.bind (run row27686Orientation.signs 1 0x9741)) = box27686_13_gram455_run0 := by decide +kernel

private theorem box27686_13_gram455_run : box27686_13_gram453_right.bind (run row27686Orientation.signs 1 0x9741) = box27686_13_gram455_run0 :=
  box27686_13_gram455_run0_eq

private def box27686_13_gram455_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram455_run0 0 0 3 7 (38655760805523) false).map Grid.toRows)
private def box27686_13_gram455_left : Option (Grid 12) := box27686_13_gram455_leftRows.map Grid.ofRows
private theorem box27686_13_gram455_left_eq : splitChild? row27686Orientation.signs box27686_13_gram455_run0 0 0 3 7 (38655760805523) false = box27686_13_gram455_left := by decide +kernel

private def box27686_13_gram455_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram455_run0 0 0 3 7 (38655760805523) true).map Grid.toRows)
private def box27686_13_gram455_right : Option (Grid 12) := box27686_13_gram455_rightRows.map Grid.ofRows
private theorem box27686_13_gram455_right_eq : splitChild? row27686Orientation.signs box27686_13_gram455_run0 0 0 3 7 (38655760805523) true = box27686_13_gram455_right := by decide +kernel

private theorem box27686_13_gram456_run : box27686_13_gram455_left.bind (run row27686Orientation.signs 0 0x0) = box27686_13_gram455_left :=
  run_from_zero row27686Orientation.signs 0 box27686_13_gram455_left

private def box27686_13_gram456_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram455_left 0 0 1 10 (43826215105809) false).map Grid.toRows)
private def box27686_13_gram456_left : Option (Grid 12) := box27686_13_gram456_leftRows.map Grid.ofRows
private theorem box27686_13_gram456_left_eq : splitChild? row27686Orientation.signs box27686_13_gram455_left 0 0 1 10 (43826215105809) false = box27686_13_gram456_left := by decide +kernel

private def box27686_13_gram456_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram455_left 0 0 1 10 (43826215105809) true).map Grid.toRows)
private def box27686_13_gram456_right : Option (Grid 12) := box27686_13_gram456_rightRows.map Grid.ofRows
private theorem box27686_13_gram456_right_eq : splitChild? row27686Orientation.signs box27686_13_gram455_left 0 0 1 10 (43826215105809) true = box27686_13_gram456_right := by decide +kernel

private def box27686_13_gram457_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram456_left.bind (run row27686Orientation.signs 7 0x632032102173765385a175a154a1))).map Grid.toRows)
private def box27686_13_gram457_run0 : Option (Grid 12) := box27686_13_gram457_run0Rows.map Grid.ofRows
private theorem box27686_13_gram457_run0_eq : (box27686_13_gram456_left.bind (run row27686Orientation.signs 7 0x632032102173765385a175a154a1)) = box27686_13_gram457_run0 := by decide +kernel

private theorem box27686_13_gram457_run : box27686_13_gram456_left.bind (run row27686Orientation.signs 7 0x632032102173765385a175a154a1) = box27686_13_gram457_run0 :=
  box27686_13_gram457_run0_eq

private def box27686_13_gram457_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram457_run0 0 0 1 7 (-133849764060360) false).map Grid.toRows)
private def box27686_13_gram457_left : Option (Grid 12) := box27686_13_gram457_leftRows.map Grid.ofRows
private theorem box27686_13_gram457_left_eq : splitChild? row27686Orientation.signs box27686_13_gram457_run0 0 0 1 7 (-133849764060360) false = box27686_13_gram457_left := by decide +kernel

private def box27686_13_gram457_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram457_run0 0 0 1 7 (-133849764060360) true).map Grid.toRows)
private def box27686_13_gram457_right : Option (Grid 12) := box27686_13_gram457_rightRows.map Grid.ofRows
private theorem box27686_13_gram457_right_eq : splitChild? row27686Orientation.signs box27686_13_gram457_run0 0 0 1 7 (-133849764060360) true = box27686_13_gram457_right := by decide +kernel

private def box27686_13_gram458_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram457_left.bind (run row27686Orientation.signs 32 0x8490984080a990a898b680a4a094809480a38493a983a083967398637653a072635286a184a1a651a251a3414031637097402130321052a721a784a561a5a6759673617390736073756376534371a271a251a941852163704370974021306320321052a76375917321737653607275a1a4715471a271827132717031))).map Grid.toRows)
private def box27686_13_gram458_run0 : Option (Grid 12) := box27686_13_gram458_run0Rows.map Grid.ofRows
private theorem box27686_13_gram458_run0_eq : (box27686_13_gram457_left.bind (run row27686Orientation.signs 32 0x8490984080a990a898b680a4a094809480a38493a983a083967398637653a072635286a184a1a651a251a3414031637097402130321052a721a784a561a5a6759673617390736073756376534371a271a251a941852163704370974021306320321052a76375917321737653607275a1a4715471a271827132717031)) = box27686_13_gram458_run0 := by decide +kernel

private def box27686_13_gram458_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram458_run0.bind (run row27686Orientation.signs 30 0x8490984080a990a898b680a4a094809480a38493a983a083967398637653a072635286a184a1a651a251a3414031637097402130321052a721a784a5))).map Grid.toRows)
private def box27686_13_gram458_run32 : Option (Grid 12) := box27686_13_gram458_run32Rows.map Grid.ofRows
private theorem box27686_13_gram458_run32_eq : (box27686_13_gram458_run0.bind (run row27686Orientation.signs 30 0x8490984080a990a898b680a4a094809480a38493a983a083967398637653a072635286a184a1a651a251a3414031637097402130321052a721a784a5)) = box27686_13_gram458_run32 := by decide +kernel

private theorem box27686_13_gram458_run : box27686_13_gram457_left.bind (run row27686Orientation.signs 62 0x8490984080a990a898b680a4a094809480a38493a983a083967398637653a072635286a184a1a651a251a3414031637097402130321052a721a784a561a5a6759673617390736073756376534371a271a251a941852163704370974021306320321052a76375917321737653607275a1a4715471a271827132717031) = box27686_13_gram458_run32 :=
  run_from_eq row27686Orientation.signs 32 30 0x8490984080a990a898b680a4a094809480a38493a983a083967398637653a072635286a184a1a651a251a3414031637097402130321052a721a784a561a5a6759673617390736073756376534371a271a251a941852163704370974021306320321052a76375917321737653607275a1a4715471a271827132717031 box27686_13_gram458_run0_eq (box27686_13_gram458_run32_eq)

def box27686_13_gram458 : Tree 12 := .close 62 0x8490984080a990a898b680a4a094809480a38493a983a083967398637653a072635286a184a1a651a251a3414031637097402130321052a721a784a561a5a6759673617390736073756376534371a271a251a941852163704370974021306320321052a76375917321737653607275a1a4715471a271827132717031
private theorem box27686_13_gram458_checked : box27686_13_gram458.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram457_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram458_run (by decide +kernel)

private def box27686_13_gram459_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram457_right.bind (run row27686Orientation.signs 11 0x987387a19871974087a3a341403143714370a4717031))).map Grid.toRows)
private def box27686_13_gram459_run0 : Option (Grid 12) := box27686_13_gram459_run0Rows.map Grid.ofRows
private theorem box27686_13_gram459_run0_eq : (box27686_13_gram457_right.bind (run row27686Orientation.signs 11 0x987387a19871974087a3a341403143714370a4717031)) = box27686_13_gram459_run0 := by decide +kernel

private theorem box27686_13_gram459_run : box27686_13_gram457_right.bind (run row27686Orientation.signs 11 0x987387a19871974087a3a341403143714370a4717031) = box27686_13_gram459_run0 :=
  box27686_13_gram459_run0_eq

def box27686_13_gram459 : Tree 12 := .close 11 0x987387a19871974087a3a341403143714370a4717031
private theorem box27686_13_gram459_checked : box27686_13_gram459.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram457_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram459_run (by decide +kernel)

def box27686_13_gram457 : Tree 12 := .split 7 0x632032102173765385a175a154a1 1 7 (-133849764060360) box27686_13_gram458 box27686_13_gram459
private theorem box27686_13_gram457_checked : box27686_13_gram457.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram456_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram457_run box27686_13_gram457_left_eq box27686_13_gram457_right_eq box27686_13_gram458_checked box27686_13_gram459_checked

private theorem box27686_13_gram460_run : box27686_13_gram456_right.bind (run row27686Orientation.signs 0 0x0) = box27686_13_gram456_right :=
  run_from_zero row27686Orientation.signs 0 box27686_13_gram456_right

private def box27686_13_gram460_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram456_right 0 0 1 7 (-133849764060360) false).map Grid.toRows)
private def box27686_13_gram460_left : Option (Grid 12) := box27686_13_gram460_leftRows.map Grid.ofRows
private theorem box27686_13_gram460_left_eq : splitChild? row27686Orientation.signs box27686_13_gram456_right 0 0 1 7 (-133849764060360) false = box27686_13_gram460_left := by decide +kernel

private def box27686_13_gram460_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram456_right 0 0 1 7 (-133849764060360) true).map Grid.toRows)
private def box27686_13_gram460_right : Option (Grid 12) := box27686_13_gram460_rightRows.map Grid.ofRows
private theorem box27686_13_gram460_right_eq : splitChild? row27686Orientation.signs box27686_13_gram456_right 0 0 1 7 (-133849764060360) true = box27686_13_gram460_right := by decide +kernel

private def box27686_13_gram461_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram460_left.bind (run row27686Orientation.signs 14 0xa194a9839871a341974087a34371a941a341437091749173a4717031))).map Grid.toRows)
private def box27686_13_gram461_run0 : Option (Grid 12) := box27686_13_gram461_run0Rows.map Grid.ofRows
private theorem box27686_13_gram461_run0_eq : (box27686_13_gram460_left.bind (run row27686Orientation.signs 14 0xa194a9839871a341974087a34371a941a341437091749173a4717031)) = box27686_13_gram461_run0 := by decide +kernel

private theorem box27686_13_gram461_run : box27686_13_gram460_left.bind (run row27686Orientation.signs 14 0xa194a9839871a341974087a34371a941a341437091749173a4717031) = box27686_13_gram461_run0 :=
  box27686_13_gram461_run0_eq

def box27686_13_gram461 : Tree 12 := .close 14 0xa194a9839871a341974087a34371a941a341437091749173a4717031
private theorem box27686_13_gram461_checked : box27686_13_gram461.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram460_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram461_run (by decide +kernel)

private def box27686_13_gram462_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram460_right.bind (run row27686Orientation.signs 14 0x987387a19870974087a380a3a341a04140314371435154a1a4717031))).map Grid.toRows)
private def box27686_13_gram462_run0 : Option (Grid 12) := box27686_13_gram462_run0Rows.map Grid.ofRows
private theorem box27686_13_gram462_run0_eq : (box27686_13_gram460_right.bind (run row27686Orientation.signs 14 0x987387a19870974087a380a3a341a04140314371435154a1a4717031)) = box27686_13_gram462_run0 := by decide +kernel

private theorem box27686_13_gram462_run : box27686_13_gram460_right.bind (run row27686Orientation.signs 14 0x987387a19870974087a380a3a341a04140314371435154a1a4717031) = box27686_13_gram462_run0 :=
  box27686_13_gram462_run0_eq

def box27686_13_gram462 : Tree 12 := .close 14 0x987387a19870974087a380a3a341a04140314371435154a1a4717031
private theorem box27686_13_gram462_checked : box27686_13_gram462.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram460_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram462_run (by decide +kernel)

def box27686_13_gram460 : Tree 12 := .split 0 0x0 1 7 (-133849764060360) box27686_13_gram461 box27686_13_gram462
private theorem box27686_13_gram460_checked : box27686_13_gram460.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram456_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram460_run box27686_13_gram460_left_eq box27686_13_gram460_right_eq box27686_13_gram461_checked box27686_13_gram462_checked

def box27686_13_gram456 : Tree 12 := .split 0 0x0 1 10 (43826215105809) box27686_13_gram457 box27686_13_gram460
private theorem box27686_13_gram456_checked : box27686_13_gram456.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram455_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram456_run box27686_13_gram456_left_eq box27686_13_gram456_right_eq box27686_13_gram457_checked box27686_13_gram460_checked

private def box27686_13_gram463_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram455_right.bind (run row27686Orientation.signs 14 0x92312130321082732130321021303210923021303210917321733271))).map Grid.toRows)
private def box27686_13_gram463_run0 : Option (Grid 12) := box27686_13_gram463_run0Rows.map Grid.ofRows
private theorem box27686_13_gram463_run0_eq : (box27686_13_gram455_right.bind (run row27686Orientation.signs 14 0x92312130321082732130321021303210923021303210917321733271)) = box27686_13_gram463_run0 := by decide +kernel

private theorem box27686_13_gram463_run : box27686_13_gram455_right.bind (run row27686Orientation.signs 14 0x92312130321082732130321021303210923021303210917321733271) = box27686_13_gram463_run0 :=
  box27686_13_gram463_run0_eq

private def box27686_13_gram463_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram463_run0 0 0 1 10 (43826215105809) false).map Grid.toRows)
private def box27686_13_gram463_left : Option (Grid 12) := box27686_13_gram463_leftRows.map Grid.ofRows
private theorem box27686_13_gram463_left_eq : splitChild? row27686Orientation.signs box27686_13_gram463_run0 0 0 1 10 (43826215105809) false = box27686_13_gram463_left := by decide +kernel

private def box27686_13_gram463_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram463_run0 0 0 1 10 (43826215105809) true).map Grid.toRows)
private def box27686_13_gram463_right : Option (Grid 12) := box27686_13_gram463_rightRows.map Grid.ofRows
private theorem box27686_13_gram463_right_eq : splitChild? row27686Orientation.signs box27686_13_gram463_run0 0 0 1 10 (43826215105809) true = box27686_13_gram463_right := by decide +kernel

private def box27686_13_gram464_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram463_left.bind (run row27686Orientation.signs 7 0x6320605285a154a152a1a271a251))).map Grid.toRows)
private def box27686_13_gram464_run0 : Option (Grid 12) := box27686_13_gram464_run0Rows.map Grid.ofRows
private theorem box27686_13_gram464_run0_eq : (box27686_13_gram463_left.bind (run row27686Orientation.signs 7 0x6320605285a154a152a1a271a251)) = box27686_13_gram464_run0 := by decide +kernel

private theorem box27686_13_gram464_run : box27686_13_gram463_left.bind (run row27686Orientation.signs 7 0x6320605285a154a152a1a271a251) = box27686_13_gram464_run0 :=
  box27686_13_gram464_run0_eq

private def box27686_13_gram464_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram464_run0 0 0 1 7 (-133849764060360) false).map Grid.toRows)
private def box27686_13_gram464_left : Option (Grid 12) := box27686_13_gram464_leftRows.map Grid.ofRows
private theorem box27686_13_gram464_left_eq : splitChild? row27686Orientation.signs box27686_13_gram464_run0 0 0 1 7 (-133849764060360) false = box27686_13_gram464_left := by decide +kernel

private def box27686_13_gram464_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram464_run0 0 0 1 7 (-133849764060360) true).map Grid.toRows)
private def box27686_13_gram464_right : Option (Grid 12) := box27686_13_gram464_rightRows.map Grid.ofRows
private theorem box27686_13_gram464_right_eq : splitChild? row27686Orientation.signs box27686_13_gram464_run0 0 0 1 7 (-133849764060360) true = box27686_13_gram464_right := by decide +kernel

private def box27686_13_gram465_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram464_left.bind (run row27686Orientation.signs 10 0xa1949174a9839173a372983282a1a471a2713271))).map Grid.toRows)
private def box27686_13_gram465_run0 : Option (Grid 12) := box27686_13_gram465_run0Rows.map Grid.ofRows
private theorem box27686_13_gram465_run0_eq : (box27686_13_gram464_left.bind (run row27686Orientation.signs 10 0xa1949174a9839173a372983282a1a471a2713271)) = box27686_13_gram465_run0 := by decide +kernel

private theorem box27686_13_gram465_run : box27686_13_gram464_left.bind (run row27686Orientation.signs 10 0xa1949174a9839173a372983282a1a471a2713271) = box27686_13_gram465_run0 :=
  box27686_13_gram465_run0_eq

def box27686_13_gram465 : Tree 12 := .close 10 0xa1949174a9839173a372983282a1a471a2713271
private theorem box27686_13_gram465_checked : box27686_13_gram465.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram464_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram465_run (by decide +kernel)

private def box27686_13_gram466_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram464_right.bind (run row27686Orientation.signs 24 0x637161a57653a6216173637076536072637076536370765360726370765363706072a321765375a1a4715471a2717031))).map Grid.toRows)
private def box27686_13_gram466_run0 : Option (Grid 12) := box27686_13_gram466_run0Rows.map Grid.ofRows
private theorem box27686_13_gram466_run0_eq : (box27686_13_gram464_right.bind (run row27686Orientation.signs 24 0x637161a57653a6216173637076536072637076536370765360726370765363706072a321765375a1a4715471a2717031)) = box27686_13_gram466_run0 := by decide +kernel

private theorem box27686_13_gram466_run : box27686_13_gram464_right.bind (run row27686Orientation.signs 24 0x637161a57653a6216173637076536072637076536370765360726370765363706072a321765375a1a4715471a2717031) = box27686_13_gram466_run0 :=
  box27686_13_gram466_run0_eq

private def box27686_13_gram466_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram466_run0 0 0 3 7 (50635630354203) false).map Grid.toRows)
private def box27686_13_gram466_left : Option (Grid 12) := box27686_13_gram466_leftRows.map Grid.ofRows
private theorem box27686_13_gram466_left_eq : splitChild? row27686Orientation.signs box27686_13_gram466_run0 0 0 3 7 (50635630354203) false = box27686_13_gram466_left := by decide +kernel

private def box27686_13_gram466_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram466_run0 0 0 3 7 (50635630354203) true).map Grid.toRows)
private def box27686_13_gram466_right : Option (Grid 12) := box27686_13_gram466_rightRows.map Grid.ofRows
private theorem box27686_13_gram466_right_eq : splitChild? row27686Orientation.signs box27686_13_gram466_run0 0 0 3 7 (50635630354203) true = box27686_13_gram466_right := by decide +kernel

private def box27686_13_gram467_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram466_left.bind (run row27686Orientation.signs 32 0x10a5a194a094a983a08350737563a3415341403163709840639784a58493967380737653607254714371a941852163704370974087a3827352739173756376536072a37170316370))).map Grid.toRows)
private def box27686_13_gram467_run0 : Option (Grid 12) := box27686_13_gram467_run0Rows.map Grid.ofRows
private theorem box27686_13_gram467_run0_eq : (box27686_13_gram466_left.bind (run row27686Orientation.signs 32 0x10a5a194a094a983a08350737563a3415341403163709840639784a58493967380737653607254714371a941852163704370974087a3827352739173756376536072a37170316370)) = box27686_13_gram467_run0 := by decide +kernel

private def box27686_13_gram467_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram467_run0.bind (run row27686Orientation.signs 4 0x10a5a194a094a983))).map Grid.toRows)
private def box27686_13_gram467_run32 : Option (Grid 12) := box27686_13_gram467_run32Rows.map Grid.ofRows
private theorem box27686_13_gram467_run32_eq : (box27686_13_gram467_run0.bind (run row27686Orientation.signs 4 0x10a5a194a094a983)) = box27686_13_gram467_run32 := by decide +kernel

private theorem box27686_13_gram467_run : box27686_13_gram466_left.bind (run row27686Orientation.signs 36 0x10a5a194a094a983a08350737563a3415341403163709840639784a58493967380737653607254714371a941852163704370974087a3827352739173756376536072a37170316370) = box27686_13_gram467_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x10a5a194a094a983a08350737563a3415341403163709840639784a58493967380737653607254714371a941852163704370974087a3827352739173756376536072a37170316370 box27686_13_gram467_run0_eq (box27686_13_gram467_run32_eq)

def box27686_13_gram467 : Tree 12 := .close 36 0x10a5a194a094a983a08350737563a3415341403163709840639784a58493967380737653607254714371a941852163704370974087a3827352739173756376536072a37170316370
private theorem box27686_13_gram467_checked : box27686_13_gram467.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram466_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram467_run (by decide +kernel)

private def box27686_13_gram468_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram466_right.bind (run row27686Orientation.signs 18 0xa983a382a372985282a152a1a281a251a94195419231213082a795738273917332718731))).map Grid.toRows)
private def box27686_13_gram468_run0 : Option (Grid 12) := box27686_13_gram468_run0Rows.map Grid.ofRows
private theorem box27686_13_gram468_run0_eq : (box27686_13_gram466_right.bind (run row27686Orientation.signs 18 0xa983a382a372985282a152a1a281a251a94195419231213082a795738273917332718731)) = box27686_13_gram468_run0 := by decide +kernel

private theorem box27686_13_gram468_run : box27686_13_gram466_right.bind (run row27686Orientation.signs 18 0xa983a382a372985282a152a1a281a251a94195419231213082a795738273917332718731) = box27686_13_gram468_run0 :=
  box27686_13_gram468_run0_eq

def box27686_13_gram468 : Tree 12 := .close 18 0xa983a382a372985282a152a1a281a251a94195419231213082a795738273917332718731
private theorem box27686_13_gram468_checked : box27686_13_gram468.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram466_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram468_run (by decide +kernel)

def box27686_13_gram466 : Tree 12 := .split 24 0x637161a57653a6216173637076536072637076536370765360726370765363706072a321765375a1a4715471a2717031 3 7 (50635630354203) box27686_13_gram467 box27686_13_gram468
private theorem box27686_13_gram466_checked : box27686_13_gram466.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram464_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram466_run box27686_13_gram466_left_eq box27686_13_gram466_right_eq box27686_13_gram467_checked box27686_13_gram468_checked

def box27686_13_gram464 : Tree 12 := .split 7 0x6320605285a154a152a1a271a251 1 7 (-133849764060360) box27686_13_gram465 box27686_13_gram466
private theorem box27686_13_gram464_checked : box27686_13_gram464.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram463_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram464_run box27686_13_gram464_left_eq box27686_13_gram464_right_eq box27686_13_gram465_checked box27686_13_gram466_checked

private theorem box27686_13_gram469_run : box27686_13_gram463_right.bind (run row27686Orientation.signs 0 0x0) = box27686_13_gram463_right :=
  run_from_zero row27686Orientation.signs 0 box27686_13_gram463_right

private def box27686_13_gram469_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram463_right 0 0 1 7 (-133849764060360) false).map Grid.toRows)
private def box27686_13_gram469_left : Option (Grid 12) := box27686_13_gram469_leftRows.map Grid.ofRows
private theorem box27686_13_gram469_left_eq : splitChild? row27686Orientation.signs box27686_13_gram463_right 0 0 1 7 (-133849764060360) false = box27686_13_gram469_left := by decide +kernel

private def box27686_13_gram469_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram463_right 0 0 1 7 (-133849764060360) true).map Grid.toRows)
private def box27686_13_gram469_right : Option (Grid 12) := box27686_13_gram469_rightRows.map Grid.ofRows
private theorem box27686_13_gram469_right_eq : splitChild? row27686Orientation.signs box27686_13_gram463_right 0 0 1 7 (-133849764060360) true = box27686_13_gram469_right := by decide +kernel

private def box27686_13_gram470_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram469_left.bind (run row27686Orientation.signs 17 0x98739832873282a1a271a25197417321213032109273827391732173327197418731))).map Grid.toRows)
private def box27686_13_gram470_run0 : Option (Grid 12) := box27686_13_gram470_run0Rows.map Grid.ofRows
private theorem box27686_13_gram470_run0_eq : (box27686_13_gram469_left.bind (run row27686Orientation.signs 17 0x98739832873282a1a271a25197417321213032109273827391732173327197418731)) = box27686_13_gram470_run0 := by decide +kernel

private theorem box27686_13_gram470_run : box27686_13_gram469_left.bind (run row27686Orientation.signs 17 0x98739832873282a1a271a25197417321213032109273827391732173327197418731) = box27686_13_gram470_run0 :=
  box27686_13_gram470_run0_eq

def box27686_13_gram470 : Tree 12 := .close 17 0x98739832873282a1a271a25197417321213032109273827391732173327197418731
private theorem box27686_13_gram470_checked : box27686_13_gram470.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram469_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram470_run (by decide +kernel)

private def box27686_13_gram471_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram469_right.bind (run row27686Orientation.signs 4 0xa341435154a1a471))).map Grid.toRows)
private def box27686_13_gram471_run0 : Option (Grid 12) := box27686_13_gram471_run0Rows.map Grid.ofRows
private theorem box27686_13_gram471_run0_eq : (box27686_13_gram469_right.bind (run row27686Orientation.signs 4 0xa341435154a1a471)) = box27686_13_gram471_run0 := by decide +kernel

private theorem box27686_13_gram471_run : box27686_13_gram469_right.bind (run row27686Orientation.signs 4 0xa341435154a1a471) = box27686_13_gram471_run0 :=
  box27686_13_gram471_run0_eq

private def box27686_13_gram471_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram471_run0 0 0 3 7 (50635630354203) false).map Grid.toRows)
private def box27686_13_gram471_left : Option (Grid 12) := box27686_13_gram471_leftRows.map Grid.ofRows
private theorem box27686_13_gram471_left_eq : splitChild? row27686Orientation.signs box27686_13_gram471_run0 0 0 3 7 (50635630354203) false = box27686_13_gram471_left := by decide +kernel

private def box27686_13_gram471_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram471_run0 0 0 3 7 (50635630354203) true).map Grid.toRows)
private def box27686_13_gram471_right : Option (Grid 12) := box27686_13_gram471_rightRows.map Grid.ofRows
private theorem box27686_13_gram471_right_eq : splitChild? row27686Orientation.signs box27686_13_gram471_run0 0 0 3 7 (50635630354203) true = box27686_13_gram471_right := by decide +kernel

private def box27686_13_gram472_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram471_left.bind (run row27686Orientation.signs 8 0x90839873807387a1974087a3a3717031))).map Grid.toRows)
private def box27686_13_gram472_run0 : Option (Grid 12) := box27686_13_gram472_run0Rows.map Grid.ofRows
private theorem box27686_13_gram472_run0_eq : (box27686_13_gram471_left.bind (run row27686Orientation.signs 8 0x90839873807387a1974087a3a3717031)) = box27686_13_gram472_run0 := by decide +kernel

private theorem box27686_13_gram472_run : box27686_13_gram471_left.bind (run row27686Orientation.signs 8 0x90839873807387a1974087a3a3717031) = box27686_13_gram472_run0 :=
  box27686_13_gram472_run0_eq

def box27686_13_gram472 : Tree 12 := .close 8 0x90839873807387a1974087a3a3717031
private theorem box27686_13_gram472_checked : box27686_13_gram472.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram471_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram472_run (by decide +kernel)

private def box27686_13_gram473_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram471_right.bind (run row27686Orientation.signs 18 0xa84184a08490983084a78073873282a1a271a051213084938273a0735073437132717031))).map Grid.toRows)
private def box27686_13_gram473_run0 : Option (Grid 12) := box27686_13_gram473_run0Rows.map Grid.ofRows
private theorem box27686_13_gram473_run0_eq : (box27686_13_gram471_right.bind (run row27686Orientation.signs 18 0xa84184a08490983084a78073873282a1a271a051213084938273a0735073437132717031)) = box27686_13_gram473_run0 := by decide +kernel

private theorem box27686_13_gram473_run : box27686_13_gram471_right.bind (run row27686Orientation.signs 18 0xa84184a08490983084a78073873282a1a271a051213084938273a0735073437132717031) = box27686_13_gram473_run0 :=
  box27686_13_gram473_run0_eq

def box27686_13_gram473 : Tree 12 := .close 18 0xa84184a08490983084a78073873282a1a271a051213084938273a0735073437132717031
private theorem box27686_13_gram473_checked : box27686_13_gram473.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram471_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram473_run (by decide +kernel)

def box27686_13_gram471 : Tree 12 := .split 4 0xa341435154a1a471 3 7 (50635630354203) box27686_13_gram472 box27686_13_gram473
private theorem box27686_13_gram471_checked : box27686_13_gram471.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram469_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram471_run box27686_13_gram471_left_eq box27686_13_gram471_right_eq box27686_13_gram472_checked box27686_13_gram473_checked

def box27686_13_gram469 : Tree 12 := .split 0 0x0 1 7 (-133849764060360) box27686_13_gram470 box27686_13_gram471
private theorem box27686_13_gram469_checked : box27686_13_gram469.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram463_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram469_run box27686_13_gram469_left_eq box27686_13_gram469_right_eq box27686_13_gram470_checked box27686_13_gram471_checked

def box27686_13_gram463 : Tree 12 := .split 14 0x92312130321082732130321021303210923021303210917321733271 1 10 (43826215105809) box27686_13_gram464 box27686_13_gram469
private theorem box27686_13_gram463_checked : box27686_13_gram463.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram455_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram463_run box27686_13_gram463_left_eq box27686_13_gram463_right_eq box27686_13_gram464_checked box27686_13_gram469_checked

def box27686_13_gram455 : Tree 12 := .split 1 0x9741 3 7 (38655760805523) box27686_13_gram456 box27686_13_gram463
private theorem box27686_13_gram455_checked : box27686_13_gram455.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram453_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram455_run box27686_13_gram455_left_eq box27686_13_gram455_right_eq box27686_13_gram456_checked box27686_13_gram463_checked

def box27686_13_gram453 : Tree 12 := .split 0 0x0 1 7 (-154210004708666) box27686_13_gram454 box27686_13_gram455
private theorem box27686_13_gram453_checked : box27686_13_gram453.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram452_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram453_run box27686_13_gram453_left_eq box27686_13_gram453_right_eq box27686_13_gram454_checked box27686_13_gram455_checked

private theorem box27686_13_gram474_run : box27686_13_gram452_right.bind (run row27686Orientation.signs 0 0x0) = box27686_13_gram452_right :=
  run_from_zero row27686Orientation.signs 0 box27686_13_gram452_right

private def box27686_13_gram474_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram452_right 0 0 1 7 (-154210004708666) false).map Grid.toRows)
private def box27686_13_gram474_left : Option (Grid 12) := box27686_13_gram474_leftRows.map Grid.ofRows
private theorem box27686_13_gram474_left_eq : splitChild? row27686Orientation.signs box27686_13_gram452_right 0 0 1 7 (-154210004708666) false = box27686_13_gram474_left := by decide +kernel

private def box27686_13_gram474_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram452_right 0 0 1 7 (-154210004708666) true).map Grid.toRows)
private def box27686_13_gram474_right : Option (Grid 12) := box27686_13_gram474_rightRows.map Grid.ofRows
private theorem box27686_13_gram474_right_eq : splitChild? row27686Orientation.signs box27686_13_gram452_right 0 0 1 7 (-154210004708666) true = box27686_13_gram474_right := by decide +kernel

private def box27686_13_gram475_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram474_left.bind (run row27686Orientation.signs 2 0x31203271))).map Grid.toRows)
private def box27686_13_gram475_run0 : Option (Grid 12) := box27686_13_gram475_run0Rows.map Grid.ofRows
private theorem box27686_13_gram475_run0_eq : (box27686_13_gram474_left.bind (run row27686Orientation.signs 2 0x31203271)) = box27686_13_gram475_run0 := by decide +kernel

private theorem box27686_13_gram475_run : box27686_13_gram474_left.bind (run row27686Orientation.signs 2 0x31203271) = box27686_13_gram475_run0 :=
  box27686_13_gram475_run0_eq

def box27686_13_gram475 : Tree 12 := .close 2 0x31203271
private theorem box27686_13_gram475_checked : box27686_13_gram475.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram474_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram475_run (by decide +kernel)

private def box27686_13_gram476_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram474_right.bind (run row27686Orientation.signs 2 0xa4719741))).map Grid.toRows)
private def box27686_13_gram476_run0 : Option (Grid 12) := box27686_13_gram476_run0Rows.map Grid.ofRows
private theorem box27686_13_gram476_run0_eq : (box27686_13_gram474_right.bind (run row27686Orientation.signs 2 0xa4719741)) = box27686_13_gram476_run0 := by decide +kernel

private theorem box27686_13_gram476_run : box27686_13_gram474_right.bind (run row27686Orientation.signs 2 0xa4719741) = box27686_13_gram476_run0 :=
  box27686_13_gram476_run0_eq

private def box27686_13_gram476_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram476_run0 0 0 3 7 (38655760805523) false).map Grid.toRows)
private def box27686_13_gram476_left : Option (Grid 12) := box27686_13_gram476_leftRows.map Grid.ofRows
private theorem box27686_13_gram476_left_eq : splitChild? row27686Orientation.signs box27686_13_gram476_run0 0 0 3 7 (38655760805523) false = box27686_13_gram476_left := by decide +kernel

private def box27686_13_gram476_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram476_run0 0 0 3 7 (38655760805523) true).map Grid.toRows)
private def box27686_13_gram476_right : Option (Grid 12) := box27686_13_gram476_rightRows.map Grid.ofRows
private theorem box27686_13_gram476_right_eq : splitChild? row27686Orientation.signs box27686_13_gram476_run0 0 0 3 7 (38655760805523) true = box27686_13_gram476_right := by decide +kernel

private theorem box27686_13_gram477_run : box27686_13_gram476_left.bind (run row27686Orientation.signs 0 0x0) = box27686_13_gram476_left :=
  run_from_zero row27686Orientation.signs 0 box27686_13_gram476_left

private def box27686_13_gram477_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram476_left 0 0 1 10 (90268420643304) false).map Grid.toRows)
private def box27686_13_gram477_left : Option (Grid 12) := box27686_13_gram477_leftRows.map Grid.ofRows
private theorem box27686_13_gram477_left_eq : splitChild? row27686Orientation.signs box27686_13_gram476_left 0 0 1 10 (90268420643304) false = box27686_13_gram477_left := by decide +kernel

private def box27686_13_gram477_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram476_left 0 0 1 10 (90268420643304) true).map Grid.toRows)
private def box27686_13_gram477_right : Option (Grid 12) := box27686_13_gram477_rightRows.map Grid.ofRows
private theorem box27686_13_gram477_right_eq : splitChild? row27686Orientation.signs box27686_13_gram476_left 0 0 1 10 (90268420643304) true = box27686_13_gram477_right := by decide +kernel

private def box27686_13_gram478_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram477_left.bind (run row27686Orientation.signs 2 0x435154a1))).map Grid.toRows)
private def box27686_13_gram478_run0 : Option (Grid 12) := box27686_13_gram478_run0Rows.map Grid.ofRows
private theorem box27686_13_gram478_run0_eq : (box27686_13_gram477_left.bind (run row27686Orientation.signs 2 0x435154a1)) = box27686_13_gram478_run0 := by decide +kernel

private theorem box27686_13_gram478_run : box27686_13_gram477_left.bind (run row27686Orientation.signs 2 0x435154a1) = box27686_13_gram478_run0 :=
  box27686_13_gram478_run0_eq

private def box27686_13_gram478_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram478_run0 0 0 1 7 (-133849764060360) false).map Grid.toRows)
private def box27686_13_gram478_left : Option (Grid 12) := box27686_13_gram478_leftRows.map Grid.ofRows
private theorem box27686_13_gram478_left_eq : splitChild? row27686Orientation.signs box27686_13_gram478_run0 0 0 1 7 (-133849764060360) false = box27686_13_gram478_left := by decide +kernel

private def box27686_13_gram478_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram478_run0 0 0 1 7 (-133849764060360) true).map Grid.toRows)
private def box27686_13_gram478_right : Option (Grid 12) := box27686_13_gram478_rightRows.map Grid.ofRows
private theorem box27686_13_gram478_right_eq : splitChild? row27686Orientation.signs box27686_13_gram478_run0 0 0 1 7 (-133849764060360) true = box27686_13_gram478_right := by decide +kernel

private def box27686_13_gram479_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram478_left.bind (run row27686Orientation.signs 12 0x987387a19870974087a38073a3414371435154a1a4717031))).map Grid.toRows)
private def box27686_13_gram479_run0 : Option (Grid 12) := box27686_13_gram479_run0Rows.map Grid.ofRows
private theorem box27686_13_gram479_run0_eq : (box27686_13_gram478_left.bind (run row27686Orientation.signs 12 0x987387a19870974087a38073a3414371435154a1a4717031)) = box27686_13_gram479_run0 := by decide +kernel

private theorem box27686_13_gram479_run : box27686_13_gram478_left.bind (run row27686Orientation.signs 12 0x987387a19870974087a38073a3414371435154a1a4717031) = box27686_13_gram479_run0 :=
  box27686_13_gram479_run0_eq

def box27686_13_gram479 : Tree 12 := .close 12 0x987387a19870974087a38073a3414371435154a1a4717031
private theorem box27686_13_gram479_checked : box27686_13_gram479.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram478_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram479_run (by decide +kernel)

private def box27686_13_gram480_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram478_right.bind (run row27686Orientation.signs 10 0x987387a19871974087a3a3414031a47143717031))).map Grid.toRows)
private def box27686_13_gram480_run0 : Option (Grid 12) := box27686_13_gram480_run0Rows.map Grid.ofRows
private theorem box27686_13_gram480_run0_eq : (box27686_13_gram478_right.bind (run row27686Orientation.signs 10 0x987387a19871974087a3a3414031a47143717031)) = box27686_13_gram480_run0 := by decide +kernel

private theorem box27686_13_gram480_run : box27686_13_gram478_right.bind (run row27686Orientation.signs 10 0x987387a19871974087a3a3414031a47143717031) = box27686_13_gram480_run0 :=
  box27686_13_gram480_run0_eq

def box27686_13_gram480 : Tree 12 := .close 10 0x987387a19871974087a3a3414031a47143717031
private theorem box27686_13_gram480_checked : box27686_13_gram480.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram478_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram480_run (by decide +kernel)

def box27686_13_gram478 : Tree 12 := .split 2 0x435154a1 1 7 (-133849764060360) box27686_13_gram479 box27686_13_gram480
private theorem box27686_13_gram478_checked : box27686_13_gram478.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram477_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram478_run box27686_13_gram478_left_eq box27686_13_gram478_right_eq box27686_13_gram479_checked box27686_13_gram480_checked

private def box27686_13_gram481_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram477_right.bind (run row27686Orientation.signs 3 0x435154a1a941))).map Grid.toRows)
private def box27686_13_gram481_run0 : Option (Grid 12) := box27686_13_gram481_run0Rows.map Grid.ofRows
private theorem box27686_13_gram481_run0_eq : (box27686_13_gram477_right.bind (run row27686Orientation.signs 3 0x435154a1a941)) = box27686_13_gram481_run0 := by decide +kernel

private theorem box27686_13_gram481_run : box27686_13_gram477_right.bind (run row27686Orientation.signs 3 0x435154a1a941) = box27686_13_gram481_run0 :=
  box27686_13_gram481_run0_eq

private def box27686_13_gram481_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram481_run0 0 0 1 7 (-133849764060360) false).map Grid.toRows)
private def box27686_13_gram481_left : Option (Grid 12) := box27686_13_gram481_leftRows.map Grid.ofRows
private theorem box27686_13_gram481_left_eq : splitChild? row27686Orientation.signs box27686_13_gram481_run0 0 0 1 7 (-133849764060360) false = box27686_13_gram481_left := by decide +kernel

private def box27686_13_gram481_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram481_run0 0 0 1 7 (-133849764060360) true).map Grid.toRows)
private def box27686_13_gram481_right : Option (Grid 12) := box27686_13_gram481_rightRows.map Grid.ofRows
private theorem box27686_13_gram481_right_eq : splitChild? row27686Orientation.signs box27686_13_gram481_run0 0 0 1 7 (-133849764060360) true = box27686_13_gram481_right := by decide +kernel

private def box27686_13_gram482_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram481_left.bind (run row27686Orientation.signs 29 0xa094a983a073a341a4909870a983907380739870974087a3a07390738073a3414031974087a34351a051a3414031507375a154a1a47143717031))).map Grid.toRows)
private def box27686_13_gram482_run0 : Option (Grid 12) := box27686_13_gram482_run0Rows.map Grid.ofRows
private theorem box27686_13_gram482_run0_eq : (box27686_13_gram481_left.bind (run row27686Orientation.signs 29 0xa094a983a073a341a4909870a983907380739870974087a3a07390738073a3414031974087a34351a051a3414031507375a154a1a47143717031)) = box27686_13_gram482_run0 := by decide +kernel

private theorem box27686_13_gram482_run : box27686_13_gram481_left.bind (run row27686Orientation.signs 29 0xa094a983a073a341a4909870a983907380739870974087a3a07390738073a3414031974087a34351a051a3414031507375a154a1a47143717031) = box27686_13_gram482_run0 :=
  box27686_13_gram482_run0_eq

def box27686_13_gram482 : Tree 12 := .close 29 0xa094a983a073a341a4909870a983907380739870974087a3a07390738073a3414031974087a34351a051a3414031507375a154a1a47143717031
private theorem box27686_13_gram482_checked : box27686_13_gram482.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram481_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram482_run (by decide +kernel)

private def box27686_13_gram483_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram481_right.bind (run row27686Orientation.signs 14 0x81748493987387a19871974087a39173a34140319740a47143717031))).map Grid.toRows)
private def box27686_13_gram483_run0 : Option (Grid 12) := box27686_13_gram483_run0Rows.map Grid.ofRows
private theorem box27686_13_gram483_run0_eq : (box27686_13_gram481_right.bind (run row27686Orientation.signs 14 0x81748493987387a19871974087a39173a34140319740a47143717031)) = box27686_13_gram483_run0 := by decide +kernel

private theorem box27686_13_gram483_run : box27686_13_gram481_right.bind (run row27686Orientation.signs 14 0x81748493987387a19871974087a39173a34140319740a47143717031) = box27686_13_gram483_run0 :=
  box27686_13_gram483_run0_eq

def box27686_13_gram483 : Tree 12 := .close 14 0x81748493987387a19871974087a39173a34140319740a47143717031
private theorem box27686_13_gram483_checked : box27686_13_gram483.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram481_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram483_run (by decide +kernel)

def box27686_13_gram481 : Tree 12 := .split 3 0x435154a1a941 1 7 (-133849764060360) box27686_13_gram482 box27686_13_gram483
private theorem box27686_13_gram481_checked : box27686_13_gram481.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram477_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram481_run box27686_13_gram481_left_eq box27686_13_gram481_right_eq box27686_13_gram482_checked box27686_13_gram483_checked

def box27686_13_gram477 : Tree 12 := .split 0 0x0 1 10 (90268420643304) box27686_13_gram478 box27686_13_gram481
private theorem box27686_13_gram477_checked : box27686_13_gram477.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram476_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram477_run box27686_13_gram477_left_eq box27686_13_gram477_right_eq box27686_13_gram478_checked box27686_13_gram481_checked

private def box27686_13_gram484_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram476_right.bind (run row27686Orientation.signs 3 0x321021737031))).map Grid.toRows)
private def box27686_13_gram484_run0 : Option (Grid 12) := box27686_13_gram484_run0Rows.map Grid.ofRows
private theorem box27686_13_gram484_run0_eq : (box27686_13_gram476_right.bind (run row27686Orientation.signs 3 0x321021737031)) = box27686_13_gram484_run0 := by decide +kernel

private theorem box27686_13_gram484_run : box27686_13_gram476_right.bind (run row27686Orientation.signs 3 0x321021737031) = box27686_13_gram484_run0 :=
  box27686_13_gram484_run0_eq

private def box27686_13_gram484_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram484_run0 0 0 1 10 (90268420643304) false).map Grid.toRows)
private def box27686_13_gram484_left : Option (Grid 12) := box27686_13_gram484_leftRows.map Grid.ofRows
private theorem box27686_13_gram484_left_eq : splitChild? row27686Orientation.signs box27686_13_gram484_run0 0 0 1 10 (90268420643304) false = box27686_13_gram484_left := by decide +kernel

private def box27686_13_gram484_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram484_run0 0 0 1 10 (90268420643304) true).map Grid.toRows)
private def box27686_13_gram484_right : Option (Grid 12) := box27686_13_gram484_rightRows.map Grid.ofRows
private theorem box27686_13_gram484_right_eq : splitChild? row27686Orientation.signs box27686_13_gram484_run0 0 0 1 10 (90268420643304) true = box27686_13_gram484_right := by decide +kernel

private def box27686_13_gram485_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram484_left.bind (run row27686Orientation.signs 3 0x435154a1a471))).map Grid.toRows)
private def box27686_13_gram485_run0 : Option (Grid 12) := box27686_13_gram485_run0Rows.map Grid.ofRows
private theorem box27686_13_gram485_run0_eq : (box27686_13_gram484_left.bind (run row27686Orientation.signs 3 0x435154a1a471)) = box27686_13_gram485_run0 := by decide +kernel

private theorem box27686_13_gram485_run : box27686_13_gram484_left.bind (run row27686Orientation.signs 3 0x435154a1a471) = box27686_13_gram485_run0 :=
  box27686_13_gram485_run0_eq

private def box27686_13_gram485_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram485_run0 0 0 1 7 (-133849764060360) false).map Grid.toRows)
private def box27686_13_gram485_left : Option (Grid 12) := box27686_13_gram485_leftRows.map Grid.ofRows
private theorem box27686_13_gram485_left_eq : splitChild? row27686Orientation.signs box27686_13_gram485_run0 0 0 1 7 (-133849764060360) false = box27686_13_gram485_left := by decide +kernel

private def box27686_13_gram485_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram485_run0 0 0 1 7 (-133849764060360) true).map Grid.toRows)
private def box27686_13_gram485_right : Option (Grid 12) := box27686_13_gram485_rightRows.map Grid.ofRows
private theorem box27686_13_gram485_right_eq : splitChild? row27686Orientation.signs box27686_13_gram485_run0 0 0 1 7 (-133849764060360) true = box27686_13_gram485_right := by decide +kernel

private def box27686_13_gram486_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram485_left.bind (run row27686Orientation.signs 19 0xa094a983a073a372a271a051a941a34198704370974021303210217380735073a47132717031))).map Grid.toRows)
private def box27686_13_gram486_run0 : Option (Grid 12) := box27686_13_gram486_run0Rows.map Grid.ofRows
private theorem box27686_13_gram486_run0_eq : (box27686_13_gram485_left.bind (run row27686Orientation.signs 19 0xa094a983a073a372a271a051a941a34198704370974021303210217380735073a47132717031)) = box27686_13_gram486_run0 := by decide +kernel

private theorem box27686_13_gram486_run : box27686_13_gram485_left.bind (run row27686Orientation.signs 19 0xa094a983a073a372a271a051a941a34198704370974021303210217380735073a47132717031) = box27686_13_gram486_run0 :=
  box27686_13_gram486_run0_eq

def box27686_13_gram486 : Tree 12 := .close 19 0xa094a983a073a372a271a051a941a34198704370974021303210217380735073a47132717031
private theorem box27686_13_gram486_checked : box27686_13_gram486.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram485_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram486_run (by decide +kernel)

private def box27686_13_gram487_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram485_right.bind (run row27686Orientation.signs 7 0x87a3a051a341507375a1a4714371))).map Grid.toRows)
private def box27686_13_gram487_run0 : Option (Grid 12) := box27686_13_gram487_run0Rows.map Grid.ofRows
private theorem box27686_13_gram487_run0_eq : (box27686_13_gram485_right.bind (run row27686Orientation.signs 7 0x87a3a051a341507375a1a4714371)) = box27686_13_gram487_run0 := by decide +kernel

private theorem box27686_13_gram487_run : box27686_13_gram485_right.bind (run row27686Orientation.signs 7 0x87a3a051a341507375a1a4714371) = box27686_13_gram487_run0 :=
  box27686_13_gram487_run0_eq

private def box27686_13_gram487_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram487_run0 0 0 3 7 (50635630354203) false).map Grid.toRows)
private def box27686_13_gram487_left : Option (Grid 12) := box27686_13_gram487_leftRows.map Grid.ofRows
private theorem box27686_13_gram487_left_eq : splitChild? row27686Orientation.signs box27686_13_gram487_run0 0 0 3 7 (50635630354203) false = box27686_13_gram487_left := by decide +kernel

private def box27686_13_gram487_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram487_run0 0 0 3 7 (50635630354203) true).map Grid.toRows)
private def box27686_13_gram487_right : Option (Grid 12) := box27686_13_gram487_rightRows.map Grid.ofRows
private theorem box27686_13_gram487_right_eq : splitChild? row27686Orientation.signs box27686_13_gram487_run0 0 0 3 7 (50635630354203) true = box27686_13_gram487_right := by decide +kernel

private def box27686_13_gram488_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram487_left.bind (run row27686Orientation.signs 8 0x987387a19870974087a38073a3717031))).map Grid.toRows)
private def box27686_13_gram488_run0 : Option (Grid 12) := box27686_13_gram488_run0Rows.map Grid.ofRows
private theorem box27686_13_gram488_run0_eq : (box27686_13_gram487_left.bind (run row27686Orientation.signs 8 0x987387a19870974087a38073a3717031)) = box27686_13_gram488_run0 := by decide +kernel

private theorem box27686_13_gram488_run : box27686_13_gram487_left.bind (run row27686Orientation.signs 8 0x987387a19870974087a38073a3717031) = box27686_13_gram488_run0 :=
  box27686_13_gram488_run0_eq

def box27686_13_gram488 : Tree 12 := .close 8 0x987387a19870974087a38073a3717031
private theorem box27686_13_gram488_checked : box27686_13_gram488.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram487_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram488_run (by decide +kernel)

private def box27686_13_gram489_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram487_right.bind (run row27686Orientation.signs 10 0x987387a1987187a0879097409173a07380737031))).map Grid.toRows)
private def box27686_13_gram489_run0 : Option (Grid 12) := box27686_13_gram489_run0Rows.map Grid.ofRows
private theorem box27686_13_gram489_run0_eq : (box27686_13_gram487_right.bind (run row27686Orientation.signs 10 0x987387a1987187a0879097409173a07380737031)) = box27686_13_gram489_run0 := by decide +kernel

private theorem box27686_13_gram489_run : box27686_13_gram487_right.bind (run row27686Orientation.signs 10 0x987387a1987187a0879097409173a07380737031) = box27686_13_gram489_run0 :=
  box27686_13_gram489_run0_eq

def box27686_13_gram489 : Tree 12 := .close 10 0x987387a1987187a0879097409173a07380737031
private theorem box27686_13_gram489_checked : box27686_13_gram489.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram487_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram489_run (by decide +kernel)

def box27686_13_gram487 : Tree 12 := .split 7 0x87a3a051a341507375a1a4714371 3 7 (50635630354203) box27686_13_gram488 box27686_13_gram489
private theorem box27686_13_gram487_checked : box27686_13_gram487.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram485_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram487_run box27686_13_gram487_left_eq box27686_13_gram487_right_eq box27686_13_gram488_checked box27686_13_gram489_checked

def box27686_13_gram485 : Tree 12 := .split 3 0x435154a1a471 1 7 (-133849764060360) box27686_13_gram486 box27686_13_gram487
private theorem box27686_13_gram485_checked : box27686_13_gram485.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram484_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram485_run box27686_13_gram485_left_eq box27686_13_gram485_right_eq box27686_13_gram486_checked box27686_13_gram487_checked

private def box27686_13_gram490_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram484_right.bind (run row27686Orientation.signs 5 0xa051507375a1a941a341))).map Grid.toRows)
private def box27686_13_gram490_run0 : Option (Grid 12) := box27686_13_gram490_run0Rows.map Grid.ofRows
private theorem box27686_13_gram490_run0_eq : (box27686_13_gram484_right.bind (run row27686Orientation.signs 5 0xa051507375a1a941a341)) = box27686_13_gram490_run0 := by decide +kernel

private theorem box27686_13_gram490_run : box27686_13_gram484_right.bind (run row27686Orientation.signs 5 0xa051507375a1a941a341) = box27686_13_gram490_run0 :=
  box27686_13_gram490_run0_eq

private def box27686_13_gram490_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram490_run0 0 0 1 7 (-133849764060360) false).map Grid.toRows)
private def box27686_13_gram490_left : Option (Grid 12) := box27686_13_gram490_leftRows.map Grid.ofRows
private theorem box27686_13_gram490_left_eq : splitChild? row27686Orientation.signs box27686_13_gram490_run0 0 0 1 7 (-133849764060360) false = box27686_13_gram490_left := by decide +kernel

private def box27686_13_gram490_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram490_run0 0 0 1 7 (-133849764060360) true).map Grid.toRows)
private def box27686_13_gram490_right : Option (Grid 12) := box27686_13_gram490_rightRows.map Grid.ofRows
private theorem box27686_13_gram490_right_eq : splitChild? row27686Orientation.signs box27686_13_gram490_run0 0 0 1 7 (-133849764060360) true = box27686_13_gram490_right := by decide +kernel

private def box27686_13_gram491_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram490_left.bind (run row27686Orientation.signs 13 0xa9839871a34187a0a370a940974091749173a0738073a4717031))).map Grid.toRows)
private def box27686_13_gram491_run0 : Option (Grid 12) := box27686_13_gram491_run0Rows.map Grid.ofRows
private theorem box27686_13_gram491_run0_eq : (box27686_13_gram490_left.bind (run row27686Orientation.signs 13 0xa9839871a34187a0a370a940974091749173a0738073a4717031)) = box27686_13_gram491_run0 := by decide +kernel

private theorem box27686_13_gram491_run : box27686_13_gram490_left.bind (run row27686Orientation.signs 13 0xa9839871a34187a0a370a940974091749173a0738073a4717031) = box27686_13_gram491_run0 :=
  box27686_13_gram491_run0_eq

def box27686_13_gram491 : Tree 12 := .close 13 0xa9839871a34187a0a370a940974091749173a0738073a4717031
private theorem box27686_13_gram491_checked : box27686_13_gram491.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram490_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram491_run (by decide +kernel)

private def box27686_13_gram492_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram490_right.bind (run row27686Orientation.signs 7 0x87a3a3414031435154a1a4714371))).map Grid.toRows)
private def box27686_13_gram492_run0 : Option (Grid 12) := box27686_13_gram492_run0Rows.map Grid.ofRows
private theorem box27686_13_gram492_run0_eq : (box27686_13_gram490_right.bind (run row27686Orientation.signs 7 0x87a3a3414031435154a1a4714371)) = box27686_13_gram492_run0 := by decide +kernel

private theorem box27686_13_gram492_run : box27686_13_gram490_right.bind (run row27686Orientation.signs 7 0x87a3a3414031435154a1a4714371) = box27686_13_gram492_run0 :=
  box27686_13_gram492_run0_eq

private def box27686_13_gram492_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram492_run0 0 0 3 7 (50635630354203) false).map Grid.toRows)
private def box27686_13_gram492_left : Option (Grid 12) := box27686_13_gram492_leftRows.map Grid.ofRows
private theorem box27686_13_gram492_left_eq : splitChild? row27686Orientation.signs box27686_13_gram492_run0 0 0 3 7 (50635630354203) false = box27686_13_gram492_left := by decide +kernel

private def box27686_13_gram492_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram492_run0 0 0 3 7 (50635630354203) true).map Grid.toRows)
private def box27686_13_gram492_right : Option (Grid 12) := box27686_13_gram492_rightRows.map Grid.ofRows
private theorem box27686_13_gram492_right_eq : splitChild? row27686Orientation.signs box27686_13_gram492_run0 0 0 3 7 (50635630354203) true = box27686_13_gram492_right := by decide +kernel

private def box27686_13_gram493_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram492_left.bind (run row27686Orientation.signs 11 0xa094a983a073a3419870974087a38073a37143717031))).map Grid.toRows)
private def box27686_13_gram493_run0 : Option (Grid 12) := box27686_13_gram493_run0Rows.map Grid.ofRows
private theorem box27686_13_gram493_run0_eq : (box27686_13_gram492_left.bind (run row27686Orientation.signs 11 0xa094a983a073a3419870974087a38073a37143717031)) = box27686_13_gram493_run0 := by decide +kernel

private theorem box27686_13_gram493_run : box27686_13_gram492_left.bind (run row27686Orientation.signs 11 0xa094a983a073a3419870974087a38073a37143717031) = box27686_13_gram493_run0 :=
  box27686_13_gram493_run0_eq

def box27686_13_gram493 : Tree 12 := .close 11 0xa094a983a073a3419870974087a38073a37143717031
private theorem box27686_13_gram493_checked : box27686_13_gram493.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram492_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram493_run (by decide +kernel)

private def box27686_13_gram494_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram492_right.bind (run row27686Orientation.signs 15 0xa983984184a0a370a940984084a787a384939173a0738073437187317031))).map Grid.toRows)
private def box27686_13_gram494_run0 : Option (Grid 12) := box27686_13_gram494_run0Rows.map Grid.ofRows
private theorem box27686_13_gram494_run0_eq : (box27686_13_gram492_right.bind (run row27686Orientation.signs 15 0xa983984184a0a370a940984084a787a384939173a0738073437187317031)) = box27686_13_gram494_run0 := by decide +kernel

private theorem box27686_13_gram494_run : box27686_13_gram492_right.bind (run row27686Orientation.signs 15 0xa983984184a0a370a940984084a787a384939173a0738073437187317031) = box27686_13_gram494_run0 :=
  box27686_13_gram494_run0_eq

def box27686_13_gram494 : Tree 12 := .close 15 0xa983984184a0a370a940984084a787a384939173a0738073437187317031
private theorem box27686_13_gram494_checked : box27686_13_gram494.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram492_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram494_run (by decide +kernel)

def box27686_13_gram492 : Tree 12 := .split 7 0x87a3a3414031435154a1a4714371 3 7 (50635630354203) box27686_13_gram493 box27686_13_gram494
private theorem box27686_13_gram492_checked : box27686_13_gram492.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram490_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram492_run box27686_13_gram492_left_eq box27686_13_gram492_right_eq box27686_13_gram493_checked box27686_13_gram494_checked

def box27686_13_gram490 : Tree 12 := .split 5 0xa051507375a1a941a341 1 7 (-133849764060360) box27686_13_gram491 box27686_13_gram492
private theorem box27686_13_gram490_checked : box27686_13_gram490.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram484_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram490_run box27686_13_gram490_left_eq box27686_13_gram490_right_eq box27686_13_gram491_checked box27686_13_gram492_checked

def box27686_13_gram484 : Tree 12 := .split 3 0x321021737031 1 10 (90268420643304) box27686_13_gram485 box27686_13_gram490
private theorem box27686_13_gram484_checked : box27686_13_gram484.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram476_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram484_run box27686_13_gram484_left_eq box27686_13_gram484_right_eq box27686_13_gram485_checked box27686_13_gram490_checked

def box27686_13_gram476 : Tree 12 := .split 2 0xa4719741 3 7 (38655760805523) box27686_13_gram477 box27686_13_gram484
private theorem box27686_13_gram476_checked : box27686_13_gram476.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram474_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram476_run box27686_13_gram476_left_eq box27686_13_gram476_right_eq box27686_13_gram477_checked box27686_13_gram484_checked

def box27686_13_gram474 : Tree 12 := .split 0 0x0 1 7 (-154210004708666) box27686_13_gram475 box27686_13_gram476
private theorem box27686_13_gram474_checked : box27686_13_gram474.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram452_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram474_run box27686_13_gram474_left_eq box27686_13_gram474_right_eq box27686_13_gram475_checked box27686_13_gram476_checked

def box27686_13_gram452 : Tree 12 := .split 1 0x9173 1 10 (67047317874557) box27686_13_gram453 box27686_13_gram474
private theorem box27686_13_gram452_checked : box27686_13_gram452.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram451_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram452_run box27686_13_gram452_left_eq box27686_13_gram452_right_eq box27686_13_gram453_checked box27686_13_gram474_checked

private def box27686_13_gram495_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram451_right.bind (run row27686Orientation.signs 32 0x73a887939741a3217321987021303210879391739073807371327032a2719741873170319821732121303210827371329231732121303210917392302130321021733271))).map Grid.toRows)
private def box27686_13_gram495_run0 : Option (Grid 12) := box27686_13_gram495_run0Rows.map Grid.ofRows
private theorem box27686_13_gram495_run0_eq : (box27686_13_gram451_right.bind (run row27686Orientation.signs 32 0x73a887939741a3217321987021303210879391739073807371327032a2719741873170319821732121303210827371329231732121303210917392302130321021733271)) = box27686_13_gram495_run0 := by decide +kernel

private def box27686_13_gram495_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram495_run0.bind (run row27686Orientation.signs 2 0x73a88793))).map Grid.toRows)
private def box27686_13_gram495_run32 : Option (Grid 12) := box27686_13_gram495_run32Rows.map Grid.ofRows
private theorem box27686_13_gram495_run32_eq : (box27686_13_gram495_run0.bind (run row27686Orientation.signs 2 0x73a88793)) = box27686_13_gram495_run32 := by decide +kernel

private theorem box27686_13_gram495_run : box27686_13_gram451_right.bind (run row27686Orientation.signs 34 0x73a887939741a3217321987021303210879391739073807371327032a2719741873170319821732121303210827371329231732121303210917392302130321021733271) = box27686_13_gram495_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x73a887939741a3217321987021303210879391739073807371327032a2719741873170319821732121303210827371329231732121303210917392302130321021733271 box27686_13_gram495_run0_eq (box27686_13_gram495_run32_eq)

def box27686_13_gram495 : Tree 12 := .close 34 0x73a887939741a3217321987021303210879391739073807371327032a2719741873170319821732121303210827371329231732121303210917392302130321021733271
private theorem box27686_13_gram495_checked : box27686_13_gram495.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram451_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram495_run (by decide +kernel)

def box27686_13_gram451 : Tree 12 := .split 0 0x0 3 7 (62615499902883) box27686_13_gram452 box27686_13_gram495
theorem box27686_13_gram451_checked : box27686_13_gram451.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram450_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram451_run box27686_13_gram451_left_eq box27686_13_gram451_right_eq box27686_13_gram452_checked box27686_13_gram495_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
