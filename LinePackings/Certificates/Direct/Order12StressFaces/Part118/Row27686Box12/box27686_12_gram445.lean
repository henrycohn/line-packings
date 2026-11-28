module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box12.Bounds

/-! # Gram checks for row 27686 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_12_gram445_run : box27686_12_gram444_left.bind (run row27686Orientation.signs 0 0x0) = box27686_12_gram444_left :=
  run_from_zero row27686Orientation.signs 0 box27686_12_gram444_left

private def box27686_12_gram445_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram444_left 0 0 3 7 (62262754689195) false).map Grid.toRows)
private def box27686_12_gram445_left : Option (Grid 12) := box27686_12_gram445_leftRows.map Grid.ofRows
private theorem box27686_12_gram445_left_eq : splitChild? row27686Orientation.signs box27686_12_gram444_left 0 0 3 7 (62262754689195) false = box27686_12_gram445_left := by decide +kernel

private def box27686_12_gram445_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram444_left 0 0 3 7 (62262754689195) true).map Grid.toRows)
private def box27686_12_gram445_right : Option (Grid 12) := box27686_12_gram445_rightRows.map Grid.ofRows
private theorem box27686_12_gram445_right_eq : splitChild? row27686Orientation.signs box27686_12_gram444_left 0 0 3 7 (62262754689195) true = box27686_12_gram445_right := by decide +kernel

private def box27686_12_gram446_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram445_left.bind (run row27686Orientation.signs 1 0x9173))).map Grid.toRows)
private def box27686_12_gram446_run0 : Option (Grid 12) := box27686_12_gram446_run0Rows.map Grid.ofRows
private theorem box27686_12_gram446_run0_eq : (box27686_12_gram445_left.bind (run row27686Orientation.signs 1 0x9173)) = box27686_12_gram446_run0 := by decide +kernel

private theorem box27686_12_gram446_run : box27686_12_gram445_left.bind (run row27686Orientation.signs 1 0x9173) = box27686_12_gram446_run0 :=
  box27686_12_gram446_run0_eq

private def box27686_12_gram446_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram446_run0 0 0 1 10 (66595385197877) false).map Grid.toRows)
private def box27686_12_gram446_left : Option (Grid 12) := box27686_12_gram446_leftRows.map Grid.ofRows
private theorem box27686_12_gram446_left_eq : splitChild? row27686Orientation.signs box27686_12_gram446_run0 0 0 1 10 (66595385197877) false = box27686_12_gram446_left := by decide +kernel

private def box27686_12_gram446_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram446_run0 0 0 1 10 (66595385197877) true).map Grid.toRows)
private def box27686_12_gram446_right : Option (Grid 12) := box27686_12_gram446_rightRows.map Grid.ofRows
private theorem box27686_12_gram446_right_eq : splitChild? row27686Orientation.signs box27686_12_gram446_run0 0 0 1 10 (66595385197877) true = box27686_12_gram446_right := by decide +kernel

private theorem box27686_12_gram447_run : box27686_12_gram446_left.bind (run row27686Orientation.signs 0 0x0) = box27686_12_gram446_left :=
  run_from_zero row27686Orientation.signs 0 box27686_12_gram446_left

private def box27686_12_gram447_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram446_left 0 0 1 7 (-154593534130305) false).map Grid.toRows)
private def box27686_12_gram447_left : Option (Grid 12) := box27686_12_gram447_leftRows.map Grid.ofRows
private theorem box27686_12_gram447_left_eq : splitChild? row27686Orientation.signs box27686_12_gram446_left 0 0 1 7 (-154593534130305) false = box27686_12_gram447_left := by decide +kernel

private def box27686_12_gram447_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram446_left 0 0 1 7 (-154593534130305) true).map Grid.toRows)
private def box27686_12_gram447_right : Option (Grid 12) := box27686_12_gram447_rightRows.map Grid.ofRows
private theorem box27686_12_gram447_right_eq : splitChild? row27686Orientation.signs box27686_12_gram446_left 0 0 1 7 (-154593534130305) true = box27686_12_gram447_right := by decide +kernel

private def box27686_12_gram448_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram447_left.bind (run row27686Orientation.signs 2 0x31203271))).map Grid.toRows)
private def box27686_12_gram448_run0 : Option (Grid 12) := box27686_12_gram448_run0Rows.map Grid.ofRows
private theorem box27686_12_gram448_run0_eq : (box27686_12_gram447_left.bind (run row27686Orientation.signs 2 0x31203271)) = box27686_12_gram448_run0 := by decide +kernel

private theorem box27686_12_gram448_run : box27686_12_gram447_left.bind (run row27686Orientation.signs 2 0x31203271) = box27686_12_gram448_run0 :=
  box27686_12_gram448_run0_eq

def box27686_12_gram448 : Tree 12 := .close 2 0x31203271
private theorem box27686_12_gram448_checked : box27686_12_gram448.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram447_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram448_run (by decide +kernel)

private def box27686_12_gram449_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram447_right.bind (run row27686Orientation.signs 1 0x9741))).map Grid.toRows)
private def box27686_12_gram449_run0 : Option (Grid 12) := box27686_12_gram449_run0Rows.map Grid.ofRows
private theorem box27686_12_gram449_run0_eq : (box27686_12_gram447_right.bind (run row27686Orientation.signs 1 0x9741)) = box27686_12_gram449_run0 := by decide +kernel

private theorem box27686_12_gram449_run : box27686_12_gram447_right.bind (run row27686Orientation.signs 1 0x9741) = box27686_12_gram449_run0 :=
  box27686_12_gram449_run0_eq

private def box27686_12_gram449_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram449_run0 0 0 3 7 (38275011048465) false).map Grid.toRows)
private def box27686_12_gram449_left : Option (Grid 12) := box27686_12_gram449_leftRows.map Grid.ofRows
private theorem box27686_12_gram449_left_eq : splitChild? row27686Orientation.signs box27686_12_gram449_run0 0 0 3 7 (38275011048465) false = box27686_12_gram449_left := by decide +kernel

private def box27686_12_gram449_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram449_run0 0 0 3 7 (38275011048465) true).map Grid.toRows)
private def box27686_12_gram449_right : Option (Grid 12) := box27686_12_gram449_rightRows.map Grid.ofRows
private theorem box27686_12_gram449_right_eq : splitChild? row27686Orientation.signs box27686_12_gram449_run0 0 0 3 7 (38275011048465) true = box27686_12_gram449_right := by decide +kernel

private theorem box27686_12_gram450_run : box27686_12_gram449_left.bind (run row27686Orientation.signs 0 0x0) = box27686_12_gram449_left :=
  run_from_zero row27686Orientation.signs 0 box27686_12_gram449_left

private def box27686_12_gram450_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram449_left 0 0 1 10 (43329746641927) false).map Grid.toRows)
private def box27686_12_gram450_left : Option (Grid 12) := box27686_12_gram450_leftRows.map Grid.ofRows
private theorem box27686_12_gram450_left_eq : splitChild? row27686Orientation.signs box27686_12_gram449_left 0 0 1 10 (43329746641927) false = box27686_12_gram450_left := by decide +kernel

private def box27686_12_gram450_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram449_left 0 0 1 10 (43329746641927) true).map Grid.toRows)
private def box27686_12_gram450_right : Option (Grid 12) := box27686_12_gram450_rightRows.map Grid.ofRows
private theorem box27686_12_gram450_right_eq : splitChild? row27686Orientation.signs box27686_12_gram449_left 0 0 1 10 (43329746641927) true = box27686_12_gram450_right := by decide +kernel

private def box27686_12_gram451_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram450_left.bind (run row27686Orientation.signs 7 0x632032105273217385a175a154a1))).map Grid.toRows)
private def box27686_12_gram451_run0 : Option (Grid 12) := box27686_12_gram451_run0Rows.map Grid.ofRows
private theorem box27686_12_gram451_run0_eq : (box27686_12_gram450_left.bind (run row27686Orientation.signs 7 0x632032105273217385a175a154a1)) = box27686_12_gram451_run0 := by decide +kernel

private theorem box27686_12_gram451_run : box27686_12_gram450_left.bind (run row27686Orientation.signs 7 0x632032105273217385a175a154a1) = box27686_12_gram451_run0 :=
  box27686_12_gram451_run0_eq

private def box27686_12_gram451_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram451_run0 0 0 1 7 (-133860098220041) false).map Grid.toRows)
private def box27686_12_gram451_left : Option (Grid 12) := box27686_12_gram451_leftRows.map Grid.ofRows
private theorem box27686_12_gram451_left_eq : splitChild? row27686Orientation.signs box27686_12_gram451_run0 0 0 1 7 (-133860098220041) false = box27686_12_gram451_left := by decide +kernel

private def box27686_12_gram451_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram451_run0 0 0 1 7 (-133860098220041) true).map Grid.toRows)
private def box27686_12_gram451_right : Option (Grid 12) := box27686_12_gram451_rightRows.map Grid.ofRows
private theorem box27686_12_gram451_right_eq : splitChild? row27686Orientation.signs box27686_12_gram451_run0 0 0 1 7 (-133860098220041) true = box27686_12_gram451_right := by decide +kernel

private def box27686_12_gram452_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram451_left.bind (run row27686Orientation.signs 32 0x98418490984098b691a4809480a38493a983a083967390739863a07286a184a1a651a251a341403163702130321084a561a5a67563759673617375637653437185216370437097402130321052a7637591749173217376536072765275a1a4715471a271827132717031))).map Grid.toRows)
private def box27686_12_gram452_run0 : Option (Grid 12) := box27686_12_gram452_run0Rows.map Grid.ofRows
private theorem box27686_12_gram452_run0_eq : (box27686_12_gram451_left.bind (run row27686Orientation.signs 32 0x98418490984098b691a4809480a38493a983a083967390739863a07286a184a1a651a251a341403163702130321084a561a5a67563759673617375637653437185216370437097402130321052a7637591749173217376536072765275a1a4715471a271827132717031)) = box27686_12_gram452_run0 := by decide +kernel

private def box27686_12_gram452_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram452_run0.bind (run row27686Orientation.signs 21 0x98418490984098b691a4809480a38493a983a083967390739863a07286a184a1a651a251a34140316370))).map Grid.toRows)
private def box27686_12_gram452_run32 : Option (Grid 12) := box27686_12_gram452_run32Rows.map Grid.ofRows
private theorem box27686_12_gram452_run32_eq : (box27686_12_gram452_run0.bind (run row27686Orientation.signs 21 0x98418490984098b691a4809480a38493a983a083967390739863a07286a184a1a651a251a34140316370)) = box27686_12_gram452_run32 := by decide +kernel

private theorem box27686_12_gram452_run : box27686_12_gram451_left.bind (run row27686Orientation.signs 53 0x98418490984098b691a4809480a38493a983a083967390739863a07286a184a1a651a251a341403163702130321084a561a5a67563759673617375637653437185216370437097402130321052a7637591749173217376536072765275a1a4715471a271827132717031) = box27686_12_gram452_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x98418490984098b691a4809480a38493a983a083967390739863a07286a184a1a651a251a341403163702130321084a561a5a67563759673617375637653437185216370437097402130321052a7637591749173217376536072765275a1a4715471a271827132717031 box27686_12_gram452_run0_eq (box27686_12_gram452_run32_eq)

def box27686_12_gram452 : Tree 12 := .close 53 0x98418490984098b691a4809480a38493a983a083967390739863a07286a184a1a651a251a341403163702130321084a561a5a67563759673617375637653437185216370437097402130321052a7637591749173217376536072765275a1a4715471a271827132717031
private theorem box27686_12_gram452_checked : box27686_12_gram452.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram451_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram452_run (by decide +kernel)

private def box27686_12_gram453_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram451_right.bind (run row27686Orientation.signs 13 0x987387a19871974087a3a34140319173437143709740a4717031))).map Grid.toRows)
private def box27686_12_gram453_run0 : Option (Grid 12) := box27686_12_gram453_run0Rows.map Grid.ofRows
private theorem box27686_12_gram453_run0_eq : (box27686_12_gram451_right.bind (run row27686Orientation.signs 13 0x987387a19871974087a3a34140319173437143709740a4717031)) = box27686_12_gram453_run0 := by decide +kernel

private theorem box27686_12_gram453_run : box27686_12_gram451_right.bind (run row27686Orientation.signs 13 0x987387a19871974087a3a34140319173437143709740a4717031) = box27686_12_gram453_run0 :=
  box27686_12_gram453_run0_eq

def box27686_12_gram453 : Tree 12 := .close 13 0x987387a19871974087a3a34140319173437143709740a4717031
private theorem box27686_12_gram453_checked : box27686_12_gram453.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram451_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram453_run (by decide +kernel)

def box27686_12_gram451 : Tree 12 := .split 7 0x632032105273217385a175a154a1 1 7 (-133860098220041) box27686_12_gram452 box27686_12_gram453
private theorem box27686_12_gram451_checked : box27686_12_gram451.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram450_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram451_run box27686_12_gram451_left_eq box27686_12_gram451_right_eq box27686_12_gram452_checked box27686_12_gram453_checked

private theorem box27686_12_gram454_run : box27686_12_gram450_right.bind (run row27686Orientation.signs 0 0x0) = box27686_12_gram450_right :=
  run_from_zero row27686Orientation.signs 0 box27686_12_gram450_right

private def box27686_12_gram454_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram450_right 0 0 1 7 (-133860098220041) false).map Grid.toRows)
private def box27686_12_gram454_left : Option (Grid 12) := box27686_12_gram454_leftRows.map Grid.ofRows
private theorem box27686_12_gram454_left_eq : splitChild? row27686Orientation.signs box27686_12_gram450_right 0 0 1 7 (-133860098220041) false = box27686_12_gram454_left := by decide +kernel

private def box27686_12_gram454_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram450_right 0 0 1 7 (-133860098220041) true).map Grid.toRows)
private def box27686_12_gram454_right : Option (Grid 12) := box27686_12_gram454_rightRows.map Grid.ofRows
private theorem box27686_12_gram454_right_eq : splitChild? row27686Orientation.signs box27686_12_gram450_right 0 0 1 7 (-133860098220041) true = box27686_12_gram454_right := by decide +kernel

private def box27686_12_gram455_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram454_left.bind (run row27686Orientation.signs 10 0x90839873807387a1974087a3a3414370a4717031))).map Grid.toRows)
private def box27686_12_gram455_run0 : Option (Grid 12) := box27686_12_gram455_run0Rows.map Grid.ofRows
private theorem box27686_12_gram455_run0_eq : (box27686_12_gram454_left.bind (run row27686Orientation.signs 10 0x90839873807387a1974087a3a3414370a4717031)) = box27686_12_gram455_run0 := by decide +kernel

private theorem box27686_12_gram455_run : box27686_12_gram454_left.bind (run row27686Orientation.signs 10 0x90839873807387a1974087a3a3414370a4717031) = box27686_12_gram455_run0 :=
  box27686_12_gram455_run0_eq

def box27686_12_gram455 : Tree 12 := .close 10 0x90839873807387a1974087a3a3414370a4717031
private theorem box27686_12_gram455_checked : box27686_12_gram455.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram454_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram455_run (by decide +kernel)

private def box27686_12_gram456_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram454_right.bind (run row27686Orientation.signs 14 0x987387a19870974087a380a3a083a073a3414371435154a1a4717031))).map Grid.toRows)
private def box27686_12_gram456_run0 : Option (Grid 12) := box27686_12_gram456_run0Rows.map Grid.ofRows
private theorem box27686_12_gram456_run0_eq : (box27686_12_gram454_right.bind (run row27686Orientation.signs 14 0x987387a19870974087a380a3a083a073a3414371435154a1a4717031)) = box27686_12_gram456_run0 := by decide +kernel

private theorem box27686_12_gram456_run : box27686_12_gram454_right.bind (run row27686Orientation.signs 14 0x987387a19870974087a380a3a083a073a3414371435154a1a4717031) = box27686_12_gram456_run0 :=
  box27686_12_gram456_run0_eq

def box27686_12_gram456 : Tree 12 := .close 14 0x987387a19870974087a380a3a083a073a3414371435154a1a4717031
private theorem box27686_12_gram456_checked : box27686_12_gram456.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram454_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram456_run (by decide +kernel)

def box27686_12_gram454 : Tree 12 := .split 0 0x0 1 7 (-133860098220041) box27686_12_gram455 box27686_12_gram456
private theorem box27686_12_gram454_checked : box27686_12_gram454.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram450_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram454_run box27686_12_gram454_left_eq box27686_12_gram454_right_eq box27686_12_gram455_checked box27686_12_gram456_checked

def box27686_12_gram450 : Tree 12 := .split 0 0x0 1 10 (43329746641927) box27686_12_gram451 box27686_12_gram454
private theorem box27686_12_gram450_checked : box27686_12_gram450.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram449_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram450_run box27686_12_gram450_left_eq box27686_12_gram450_right_eq box27686_12_gram451_checked box27686_12_gram454_checked

private def box27686_12_gram457_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram449_right.bind (run row27686Orientation.signs 9 0x321082732130321021303210923021303271))).map Grid.toRows)
private def box27686_12_gram457_run0 : Option (Grid 12) := box27686_12_gram457_run0Rows.map Grid.ofRows
private theorem box27686_12_gram457_run0_eq : (box27686_12_gram449_right.bind (run row27686Orientation.signs 9 0x321082732130321021303210923021303271)) = box27686_12_gram457_run0 := by decide +kernel

private theorem box27686_12_gram457_run : box27686_12_gram449_right.bind (run row27686Orientation.signs 9 0x321082732130321021303210923021303271) = box27686_12_gram457_run0 :=
  box27686_12_gram457_run0_eq

private def box27686_12_gram457_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram457_run0 0 0 1 10 (43329746641927) false).map Grid.toRows)
private def box27686_12_gram457_left : Option (Grid 12) := box27686_12_gram457_leftRows.map Grid.ofRows
private theorem box27686_12_gram457_left_eq : splitChild? row27686Orientation.signs box27686_12_gram457_run0 0 0 1 10 (43329746641927) false = box27686_12_gram457_left := by decide +kernel

private def box27686_12_gram457_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram457_run0 0 0 1 10 (43329746641927) true).map Grid.toRows)
private def box27686_12_gram457_right : Option (Grid 12) := box27686_12_gram457_rightRows.map Grid.ofRows
private theorem box27686_12_gram457_right_eq : splitChild? row27686Orientation.signs box27686_12_gram457_run0 0 0 1 10 (43329746641927) true = box27686_12_gram457_right := by decide +kernel

private def box27686_12_gram458_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram457_left.bind (run row27686Orientation.signs 3 0x85a154a1a251))).map Grid.toRows)
private def box27686_12_gram458_run0 : Option (Grid 12) := box27686_12_gram458_run0Rows.map Grid.ofRows
private theorem box27686_12_gram458_run0_eq : (box27686_12_gram457_left.bind (run row27686Orientation.signs 3 0x85a154a1a251)) = box27686_12_gram458_run0 := by decide +kernel

private theorem box27686_12_gram458_run : box27686_12_gram457_left.bind (run row27686Orientation.signs 3 0x85a154a1a251) = box27686_12_gram458_run0 :=
  box27686_12_gram458_run0_eq

private def box27686_12_gram458_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram458_run0 0 0 1 7 (-133860098220041) false).map Grid.toRows)
private def box27686_12_gram458_left : Option (Grid 12) := box27686_12_gram458_leftRows.map Grid.ofRows
private theorem box27686_12_gram458_left_eq : splitChild? row27686Orientation.signs box27686_12_gram458_run0 0 0 1 7 (-133860098220041) false = box27686_12_gram458_left := by decide +kernel

private def box27686_12_gram458_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram458_run0 0 0 1 7 (-133860098220041) true).map Grid.toRows)
private def box27686_12_gram458_right : Option (Grid 12) := box27686_12_gram458_rightRows.map Grid.ofRows
private theorem box27686_12_gram458_right_eq : splitChild? row27686Orientation.signs box27686_12_gram458_run0 0 0 1 7 (-133860098220041) true = box27686_12_gram458_right := by decide +kernel

private def box27686_12_gram459_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram458_left.bind (run row27686Orientation.signs 4 0x82a782a1a2718731))).map Grid.toRows)
private def box27686_12_gram459_run0 : Option (Grid 12) := box27686_12_gram459_run0Rows.map Grid.ofRows
private theorem box27686_12_gram459_run0_eq : (box27686_12_gram458_left.bind (run row27686Orientation.signs 4 0x82a782a1a2718731)) = box27686_12_gram459_run0 := by decide +kernel

private theorem box27686_12_gram459_run : box27686_12_gram458_left.bind (run row27686Orientation.signs 4 0x82a782a1a2718731) = box27686_12_gram459_run0 :=
  box27686_12_gram459_run0_eq

def box27686_12_gram459 : Tree 12 := .close 4 0x82a782a1a2718731
private theorem box27686_12_gram459_checked : box27686_12_gram459.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram458_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram459_run (by decide +kernel)

private def box27686_12_gram460_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram458_right.bind (run row27686Orientation.signs 5 0xa32175a1a4715471a271))).map Grid.toRows)
private def box27686_12_gram460_run0 : Option (Grid 12) := box27686_12_gram460_run0Rows.map Grid.ofRows
private theorem box27686_12_gram460_run0_eq : (box27686_12_gram458_right.bind (run row27686Orientation.signs 5 0xa32175a1a4715471a271)) = box27686_12_gram460_run0 := by decide +kernel

private theorem box27686_12_gram460_run : box27686_12_gram458_right.bind (run row27686Orientation.signs 5 0xa32175a1a4715471a271) = box27686_12_gram460_run0 :=
  box27686_12_gram460_run0_eq

private def box27686_12_gram460_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram460_run0 0 0 3 7 (50268882868830) false).map Grid.toRows)
private def box27686_12_gram460_left : Option (Grid 12) := box27686_12_gram460_leftRows.map Grid.ofRows
private theorem box27686_12_gram460_left_eq : splitChild? row27686Orientation.signs box27686_12_gram460_run0 0 0 3 7 (50268882868830) false = box27686_12_gram460_left := by decide +kernel

private def box27686_12_gram460_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram460_run0 0 0 3 7 (50268882868830) true).map Grid.toRows)
private def box27686_12_gram460_right : Option (Grid 12) := box27686_12_gram460_rightRows.map Grid.ofRows
private theorem box27686_12_gram460_right_eq : splitChild? row27686Orientation.signs box27686_12_gram460_run0 0 0 3 7 (50268882868830) true = box27686_12_gram460_right := by decide +kernel

private def box27686_12_gram461_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram460_left.bind (run row27686Orientation.signs 23 0x80a780a4a0948493a983a073a34140318790984084a5849380734371a94185214370974087a382735273a3717031))).map Grid.toRows)
private def box27686_12_gram461_run0 : Option (Grid 12) := box27686_12_gram461_run0Rows.map Grid.ofRows
private theorem box27686_12_gram461_run0_eq : (box27686_12_gram460_left.bind (run row27686Orientation.signs 23 0x80a780a4a0948493a983a073a34140318790984084a5849380734371a94185214370974087a382735273a3717031)) = box27686_12_gram461_run0 := by decide +kernel

private theorem box27686_12_gram461_run : box27686_12_gram460_left.bind (run row27686Orientation.signs 23 0x80a780a4a0948493a983a073a34140318790984084a5849380734371a94185214370974087a382735273a3717031) = box27686_12_gram461_run0 :=
  box27686_12_gram461_run0_eq

def box27686_12_gram461 : Tree 12 := .close 23 0x80a780a4a0948493a983a073a34140318790984084a5849380734371a94185214370974087a382735273a3717031
private theorem box27686_12_gram461_checked : box27686_12_gram461.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram460_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram461_run (by decide +kernel)

private def box27686_12_gram462_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram460_right.bind (run row27686Orientation.signs 17 0x9174978387a2985282a152a1a281a25195419231213082a795738273917332718731))).map Grid.toRows)
private def box27686_12_gram462_run0 : Option (Grid 12) := box27686_12_gram462_run0Rows.map Grid.ofRows
private theorem box27686_12_gram462_run0_eq : (box27686_12_gram460_right.bind (run row27686Orientation.signs 17 0x9174978387a2985282a152a1a281a25195419231213082a795738273917332718731)) = box27686_12_gram462_run0 := by decide +kernel

private theorem box27686_12_gram462_run : box27686_12_gram460_right.bind (run row27686Orientation.signs 17 0x9174978387a2985282a152a1a281a25195419231213082a795738273917332718731) = box27686_12_gram462_run0 :=
  box27686_12_gram462_run0_eq

def box27686_12_gram462 : Tree 12 := .close 17 0x9174978387a2985282a152a1a281a25195419231213082a795738273917332718731
private theorem box27686_12_gram462_checked : box27686_12_gram462.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram460_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram462_run (by decide +kernel)

def box27686_12_gram460 : Tree 12 := .split 5 0xa32175a1a4715471a271 3 7 (50268882868830) box27686_12_gram461 box27686_12_gram462
private theorem box27686_12_gram460_checked : box27686_12_gram460.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram458_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram460_run box27686_12_gram460_left_eq box27686_12_gram460_right_eq box27686_12_gram461_checked box27686_12_gram462_checked

def box27686_12_gram458 : Tree 12 := .split 3 0x85a154a1a251 1 7 (-133860098220041) box27686_12_gram459 box27686_12_gram460
private theorem box27686_12_gram458_checked : box27686_12_gram458.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram457_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram458_run box27686_12_gram458_left_eq box27686_12_gram458_right_eq box27686_12_gram459_checked box27686_12_gram460_checked

private theorem box27686_12_gram463_run : box27686_12_gram457_right.bind (run row27686Orientation.signs 0 0x0) = box27686_12_gram457_right :=
  run_from_zero row27686Orientation.signs 0 box27686_12_gram457_right

private def box27686_12_gram463_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram457_right 0 0 1 7 (-133860098220041) false).map Grid.toRows)
private def box27686_12_gram463_left : Option (Grid 12) := box27686_12_gram463_leftRows.map Grid.ofRows
private theorem box27686_12_gram463_left_eq : splitChild? row27686Orientation.signs box27686_12_gram457_right 0 0 1 7 (-133860098220041) false = box27686_12_gram463_left := by decide +kernel

private def box27686_12_gram463_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram457_right 0 0 1 7 (-133860098220041) true).map Grid.toRows)
private def box27686_12_gram463_right : Option (Grid 12) := box27686_12_gram463_rightRows.map Grid.ofRows
private theorem box27686_12_gram463_right_eq : splitChild? row27686Orientation.signs box27686_12_gram457_right 0 0 1 7 (-133860098220041) true = box27686_12_gram463_right := by decide +kernel

private def box27686_12_gram464_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram463_left.bind (run row27686Orientation.signs 17 0x98739872873282a1a281a2519231732197402130321082a72173a271327187317031))).map Grid.toRows)
private def box27686_12_gram464_run0 : Option (Grid 12) := box27686_12_gram464_run0Rows.map Grid.ofRows
private theorem box27686_12_gram464_run0_eq : (box27686_12_gram463_left.bind (run row27686Orientation.signs 17 0x98739872873282a1a281a2519231732197402130321082a72173a271327187317031)) = box27686_12_gram464_run0 := by decide +kernel

private theorem box27686_12_gram464_run : box27686_12_gram463_left.bind (run row27686Orientation.signs 17 0x98739872873282a1a281a2519231732197402130321082a72173a271327187317031) = box27686_12_gram464_run0 :=
  box27686_12_gram464_run0_eq

def box27686_12_gram464 : Tree 12 := .close 17 0x98739872873282a1a281a2519231732197402130321082a72173a271327187317031
private theorem box27686_12_gram464_checked : box27686_12_gram464.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram463_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram464_run (by decide +kernel)

private def box27686_12_gram465_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram463_right.bind (run row27686Orientation.signs 4 0xa341435154a1a471))).map Grid.toRows)
private def box27686_12_gram465_run0 : Option (Grid 12) := box27686_12_gram465_run0Rows.map Grid.ofRows
private theorem box27686_12_gram465_run0_eq : (box27686_12_gram463_right.bind (run row27686Orientation.signs 4 0xa341435154a1a471)) = box27686_12_gram465_run0 := by decide +kernel

private theorem box27686_12_gram465_run : box27686_12_gram463_right.bind (run row27686Orientation.signs 4 0xa341435154a1a471) = box27686_12_gram465_run0 :=
  box27686_12_gram465_run0_eq

private def box27686_12_gram465_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram465_run0 0 0 3 7 (50268882868830) false).map Grid.toRows)
private def box27686_12_gram465_left : Option (Grid 12) := box27686_12_gram465_leftRows.map Grid.ofRows
private theorem box27686_12_gram465_left_eq : splitChild? row27686Orientation.signs box27686_12_gram465_run0 0 0 3 7 (50268882868830) false = box27686_12_gram465_left := by decide +kernel

private def box27686_12_gram465_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram465_run0 0 0 3 7 (50268882868830) true).map Grid.toRows)
private def box27686_12_gram465_right : Option (Grid 12) := box27686_12_gram465_rightRows.map Grid.ofRows
private theorem box27686_12_gram465_right_eq : splitChild? row27686Orientation.signs box27686_12_gram465_run0 0 0 3 7 (50268882868830) true = box27686_12_gram465_right := by decide +kernel

private def box27686_12_gram466_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram465_left.bind (run row27686Orientation.signs 8 0x90839873807387a1974087a3a3717031))).map Grid.toRows)
private def box27686_12_gram466_run0 : Option (Grid 12) := box27686_12_gram466_run0Rows.map Grid.ofRows
private theorem box27686_12_gram466_run0_eq : (box27686_12_gram465_left.bind (run row27686Orientation.signs 8 0x90839873807387a1974087a3a3717031)) = box27686_12_gram466_run0 := by decide +kernel

private theorem box27686_12_gram466_run : box27686_12_gram465_left.bind (run row27686Orientation.signs 8 0x90839873807387a1974087a3a3717031) = box27686_12_gram466_run0 :=
  box27686_12_gram466_run0_eq

def box27686_12_gram466 : Tree 12 := .close 8 0x90839873807387a1974087a3a3717031
private theorem box27686_12_gram466_checked : box27686_12_gram466.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram465_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram466_run (by decide +kernel)

private def box27686_12_gram467_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram465_right.bind (run row27686Orientation.signs 20 0xa84184a08490983084a78493a083a0738073873282a1a27198302130a27382738073437132717031))).map Grid.toRows)
private def box27686_12_gram467_run0 : Option (Grid 12) := box27686_12_gram467_run0Rows.map Grid.ofRows
private theorem box27686_12_gram467_run0_eq : (box27686_12_gram465_right.bind (run row27686Orientation.signs 20 0xa84184a08490983084a78493a083a0738073873282a1a27198302130a27382738073437132717031)) = box27686_12_gram467_run0 := by decide +kernel

private theorem box27686_12_gram467_run : box27686_12_gram465_right.bind (run row27686Orientation.signs 20 0xa84184a08490983084a78493a083a0738073873282a1a27198302130a27382738073437132717031) = box27686_12_gram467_run0 :=
  box27686_12_gram467_run0_eq

def box27686_12_gram467 : Tree 12 := .close 20 0xa84184a08490983084a78493a083a0738073873282a1a27198302130a27382738073437132717031
private theorem box27686_12_gram467_checked : box27686_12_gram467.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram465_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram467_run (by decide +kernel)

def box27686_12_gram465 : Tree 12 := .split 4 0xa341435154a1a471 3 7 (50268882868830) box27686_12_gram466 box27686_12_gram467
private theorem box27686_12_gram465_checked : box27686_12_gram465.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram463_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram465_run box27686_12_gram465_left_eq box27686_12_gram465_right_eq box27686_12_gram466_checked box27686_12_gram467_checked

def box27686_12_gram463 : Tree 12 := .split 0 0x0 1 7 (-133860098220041) box27686_12_gram464 box27686_12_gram465
private theorem box27686_12_gram463_checked : box27686_12_gram463.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram457_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram463_run box27686_12_gram463_left_eq box27686_12_gram463_right_eq box27686_12_gram464_checked box27686_12_gram465_checked

def box27686_12_gram457 : Tree 12 := .split 9 0x321082732130321021303210923021303271 1 10 (43329746641927) box27686_12_gram458 box27686_12_gram463
private theorem box27686_12_gram457_checked : box27686_12_gram457.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram449_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram457_run box27686_12_gram457_left_eq box27686_12_gram457_right_eq box27686_12_gram458_checked box27686_12_gram463_checked

def box27686_12_gram449 : Tree 12 := .split 1 0x9741 3 7 (38275011048465) box27686_12_gram450 box27686_12_gram457
private theorem box27686_12_gram449_checked : box27686_12_gram449.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram447_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram449_run box27686_12_gram449_left_eq box27686_12_gram449_right_eq box27686_12_gram450_checked box27686_12_gram457_checked

def box27686_12_gram447 : Tree 12 := .split 0 0x0 1 7 (-154593534130305) box27686_12_gram448 box27686_12_gram449
private theorem box27686_12_gram447_checked : box27686_12_gram447.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram446_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram447_run box27686_12_gram447_left_eq box27686_12_gram447_right_eq box27686_12_gram448_checked box27686_12_gram449_checked

private theorem box27686_12_gram468_run : box27686_12_gram446_right.bind (run row27686Orientation.signs 0 0x0) = box27686_12_gram446_right :=
  run_from_zero row27686Orientation.signs 0 box27686_12_gram446_right

private def box27686_12_gram468_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram446_right 0 0 1 7 (-154593534130305) false).map Grid.toRows)
private def box27686_12_gram468_left : Option (Grid 12) := box27686_12_gram468_leftRows.map Grid.ofRows
private theorem box27686_12_gram468_left_eq : splitChild? row27686Orientation.signs box27686_12_gram446_right 0 0 1 7 (-154593534130305) false = box27686_12_gram468_left := by decide +kernel

private def box27686_12_gram468_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram446_right 0 0 1 7 (-154593534130305) true).map Grid.toRows)
private def box27686_12_gram468_right : Option (Grid 12) := box27686_12_gram468_rightRows.map Grid.ofRows
private theorem box27686_12_gram468_right_eq : splitChild? row27686Orientation.signs box27686_12_gram446_right 0 0 1 7 (-154593534130305) true = box27686_12_gram468_right := by decide +kernel

private def box27686_12_gram469_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram468_left.bind (run row27686Orientation.signs 2 0x31203271))).map Grid.toRows)
private def box27686_12_gram469_run0 : Option (Grid 12) := box27686_12_gram469_run0Rows.map Grid.ofRows
private theorem box27686_12_gram469_run0_eq : (box27686_12_gram468_left.bind (run row27686Orientation.signs 2 0x31203271)) = box27686_12_gram469_run0 := by decide +kernel

private theorem box27686_12_gram469_run : box27686_12_gram468_left.bind (run row27686Orientation.signs 2 0x31203271) = box27686_12_gram469_run0 :=
  box27686_12_gram469_run0_eq

def box27686_12_gram469 : Tree 12 := .close 2 0x31203271
private theorem box27686_12_gram469_checked : box27686_12_gram469.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram468_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram469_run (by decide +kernel)

private def box27686_12_gram470_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram468_right.bind (run row27686Orientation.signs 2 0xa4719741))).map Grid.toRows)
private def box27686_12_gram470_run0 : Option (Grid 12) := box27686_12_gram470_run0Rows.map Grid.ofRows
private theorem box27686_12_gram470_run0_eq : (box27686_12_gram468_right.bind (run row27686Orientation.signs 2 0xa4719741)) = box27686_12_gram470_run0 := by decide +kernel

private theorem box27686_12_gram470_run : box27686_12_gram468_right.bind (run row27686Orientation.signs 2 0xa4719741) = box27686_12_gram470_run0 :=
  box27686_12_gram470_run0_eq

private def box27686_12_gram470_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram470_run0 0 0 3 7 (38275011048465) false).map Grid.toRows)
private def box27686_12_gram470_left : Option (Grid 12) := box27686_12_gram470_leftRows.map Grid.ofRows
private theorem box27686_12_gram470_left_eq : splitChild? row27686Orientation.signs box27686_12_gram470_run0 0 0 3 7 (38275011048465) false = box27686_12_gram470_left := by decide +kernel

private def box27686_12_gram470_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram470_run0 0 0 3 7 (38275011048465) true).map Grid.toRows)
private def box27686_12_gram470_right : Option (Grid 12) := box27686_12_gram470_rightRows.map Grid.ofRows
private theorem box27686_12_gram470_right_eq : splitChild? row27686Orientation.signs box27686_12_gram470_run0 0 0 3 7 (38275011048465) true = box27686_12_gram470_right := by decide +kernel

private theorem box27686_12_gram471_run : box27686_12_gram470_left.bind (run row27686Orientation.signs 0 0x0) = box27686_12_gram470_left :=
  run_from_zero row27686Orientation.signs 0 box27686_12_gram470_left

private def box27686_12_gram471_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram470_left 0 0 1 10 (89861023753827) false).map Grid.toRows)
private def box27686_12_gram471_left : Option (Grid 12) := box27686_12_gram471_leftRows.map Grid.ofRows
private theorem box27686_12_gram471_left_eq : splitChild? row27686Orientation.signs box27686_12_gram470_left 0 0 1 10 (89861023753827) false = box27686_12_gram471_left := by decide +kernel

private def box27686_12_gram471_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram470_left 0 0 1 10 (89861023753827) true).map Grid.toRows)
private def box27686_12_gram471_right : Option (Grid 12) := box27686_12_gram471_rightRows.map Grid.ofRows
private theorem box27686_12_gram471_right_eq : splitChild? row27686Orientation.signs box27686_12_gram470_left 0 0 1 10 (89861023753827) true = box27686_12_gram471_right := by decide +kernel

private def box27686_12_gram472_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram471_left.bind (run row27686Orientation.signs 2 0x435154a1))).map Grid.toRows)
private def box27686_12_gram472_run0 : Option (Grid 12) := box27686_12_gram472_run0Rows.map Grid.ofRows
private theorem box27686_12_gram472_run0_eq : (box27686_12_gram471_left.bind (run row27686Orientation.signs 2 0x435154a1)) = box27686_12_gram472_run0 := by decide +kernel

private theorem box27686_12_gram472_run : box27686_12_gram471_left.bind (run row27686Orientation.signs 2 0x435154a1) = box27686_12_gram472_run0 :=
  box27686_12_gram472_run0_eq

private def box27686_12_gram472_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram472_run0 0 0 1 7 (-133860098220041) false).map Grid.toRows)
private def box27686_12_gram472_left : Option (Grid 12) := box27686_12_gram472_leftRows.map Grid.ofRows
private theorem box27686_12_gram472_left_eq : splitChild? row27686Orientation.signs box27686_12_gram472_run0 0 0 1 7 (-133860098220041) false = box27686_12_gram472_left := by decide +kernel

private def box27686_12_gram472_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram472_run0 0 0 1 7 (-133860098220041) true).map Grid.toRows)
private def box27686_12_gram472_right : Option (Grid 12) := box27686_12_gram472_rightRows.map Grid.ofRows
private theorem box27686_12_gram472_right_eq : splitChild? row27686Orientation.signs box27686_12_gram472_run0 0 0 1 7 (-133860098220041) true = box27686_12_gram472_right := by decide +kernel

private def box27686_12_gram473_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram472_left.bind (run row27686Orientation.signs 11 0x987387a19870974087a3a341403143714370a4717031))).map Grid.toRows)
private def box27686_12_gram473_run0 : Option (Grid 12) := box27686_12_gram473_run0Rows.map Grid.ofRows
private theorem box27686_12_gram473_run0_eq : (box27686_12_gram472_left.bind (run row27686Orientation.signs 11 0x987387a19870974087a3a341403143714370a4717031)) = box27686_12_gram473_run0 := by decide +kernel

private theorem box27686_12_gram473_run : box27686_12_gram472_left.bind (run row27686Orientation.signs 11 0x987387a19870974087a3a341403143714370a4717031) = box27686_12_gram473_run0 :=
  box27686_12_gram473_run0_eq

def box27686_12_gram473 : Tree 12 := .close 11 0x987387a19870974087a3a341403143714370a4717031
private theorem box27686_12_gram473_checked : box27686_12_gram473.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram472_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram473_run (by decide +kernel)

private def box27686_12_gram474_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram472_right.bind (run row27686Orientation.signs 10 0x987387a19871974087a3a3414031a47143717031))).map Grid.toRows)
private def box27686_12_gram474_run0 : Option (Grid 12) := box27686_12_gram474_run0Rows.map Grid.ofRows
private theorem box27686_12_gram474_run0_eq : (box27686_12_gram472_right.bind (run row27686Orientation.signs 10 0x987387a19871974087a3a3414031a47143717031)) = box27686_12_gram474_run0 := by decide +kernel

private theorem box27686_12_gram474_run : box27686_12_gram472_right.bind (run row27686Orientation.signs 10 0x987387a19871974087a3a3414031a47143717031) = box27686_12_gram474_run0 :=
  box27686_12_gram474_run0_eq

def box27686_12_gram474 : Tree 12 := .close 10 0x987387a19871974087a3a3414031a47143717031
private theorem box27686_12_gram474_checked : box27686_12_gram474.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram472_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram474_run (by decide +kernel)

def box27686_12_gram472 : Tree 12 := .split 2 0x435154a1 1 7 (-133860098220041) box27686_12_gram473 box27686_12_gram474
private theorem box27686_12_gram472_checked : box27686_12_gram472.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram471_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram472_run box27686_12_gram472_left_eq box27686_12_gram472_right_eq box27686_12_gram473_checked box27686_12_gram474_checked

private def box27686_12_gram475_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram471_right.bind (run row27686Orientation.signs 3 0x435154a1a941))).map Grid.toRows)
private def box27686_12_gram475_run0 : Option (Grid 12) := box27686_12_gram475_run0Rows.map Grid.ofRows
private theorem box27686_12_gram475_run0_eq : (box27686_12_gram471_right.bind (run row27686Orientation.signs 3 0x435154a1a941)) = box27686_12_gram475_run0 := by decide +kernel

private theorem box27686_12_gram475_run : box27686_12_gram471_right.bind (run row27686Orientation.signs 3 0x435154a1a941) = box27686_12_gram475_run0 :=
  box27686_12_gram475_run0_eq

private def box27686_12_gram475_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram475_run0 0 0 1 7 (-133860098220041) false).map Grid.toRows)
private def box27686_12_gram475_left : Option (Grid 12) := box27686_12_gram475_leftRows.map Grid.ofRows
private theorem box27686_12_gram475_left_eq : splitChild? row27686Orientation.signs box27686_12_gram475_run0 0 0 1 7 (-133860098220041) false = box27686_12_gram475_left := by decide +kernel

private def box27686_12_gram475_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram475_run0 0 0 1 7 (-133860098220041) true).map Grid.toRows)
private def box27686_12_gram475_right : Option (Grid 12) := box27686_12_gram475_rightRows.map Grid.ofRows
private theorem box27686_12_gram475_right_eq : splitChild? row27686Orientation.signs box27686_12_gram475_run0 0 0 1 7 (-133860098220041) true = box27686_12_gram475_right := by decide +kernel

private def box27686_12_gram476_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram475_left.bind (run row27686Orientation.signs 29 0xa094a983a341a490987080a9a983907380739870a940974087a3a07390738073a3414031974087a34351a051a341507375a154a1a47143717031))).map Grid.toRows)
private def box27686_12_gram476_run0 : Option (Grid 12) := box27686_12_gram476_run0Rows.map Grid.ofRows
private theorem box27686_12_gram476_run0_eq : (box27686_12_gram475_left.bind (run row27686Orientation.signs 29 0xa094a983a341a490987080a9a983907380739870a940974087a3a07390738073a3414031974087a34351a051a341507375a154a1a47143717031)) = box27686_12_gram476_run0 := by decide +kernel

private theorem box27686_12_gram476_run : box27686_12_gram475_left.bind (run row27686Orientation.signs 29 0xa094a983a341a490987080a9a983907380739870a940974087a3a07390738073a3414031974087a34351a051a341507375a154a1a47143717031) = box27686_12_gram476_run0 :=
  box27686_12_gram476_run0_eq

def box27686_12_gram476 : Tree 12 := .close 29 0xa094a983a341a490987080a9a983907380739870a940974087a3a07390738073a3414031974087a34351a051a341507375a154a1a47143717031
private theorem box27686_12_gram476_checked : box27686_12_gram476.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram475_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram476_run (by decide +kernel)

private def box27686_12_gram477_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram475_right.bind (run row27686Orientation.signs 14 0x81748493987387a19871974087a39173a34140319740a47143717031))).map Grid.toRows)
private def box27686_12_gram477_run0 : Option (Grid 12) := box27686_12_gram477_run0Rows.map Grid.ofRows
private theorem box27686_12_gram477_run0_eq : (box27686_12_gram475_right.bind (run row27686Orientation.signs 14 0x81748493987387a19871974087a39173a34140319740a47143717031)) = box27686_12_gram477_run0 := by decide +kernel

private theorem box27686_12_gram477_run : box27686_12_gram475_right.bind (run row27686Orientation.signs 14 0x81748493987387a19871974087a39173a34140319740a47143717031) = box27686_12_gram477_run0 :=
  box27686_12_gram477_run0_eq

def box27686_12_gram477 : Tree 12 := .close 14 0x81748493987387a19871974087a39173a34140319740a47143717031
private theorem box27686_12_gram477_checked : box27686_12_gram477.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram475_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram477_run (by decide +kernel)

def box27686_12_gram475 : Tree 12 := .split 3 0x435154a1a941 1 7 (-133860098220041) box27686_12_gram476 box27686_12_gram477
private theorem box27686_12_gram475_checked : box27686_12_gram475.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram471_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram475_run box27686_12_gram475_left_eq box27686_12_gram475_right_eq box27686_12_gram476_checked box27686_12_gram477_checked

def box27686_12_gram471 : Tree 12 := .split 0 0x0 1 10 (89861023753827) box27686_12_gram472 box27686_12_gram475
private theorem box27686_12_gram471_checked : box27686_12_gram471.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram470_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram471_run box27686_12_gram471_left_eq box27686_12_gram471_right_eq box27686_12_gram472_checked box27686_12_gram475_checked

private def box27686_12_gram478_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram470_right.bind (run row27686Orientation.signs 3 0x321021737031))).map Grid.toRows)
private def box27686_12_gram478_run0 : Option (Grid 12) := box27686_12_gram478_run0Rows.map Grid.ofRows
private theorem box27686_12_gram478_run0_eq : (box27686_12_gram470_right.bind (run row27686Orientation.signs 3 0x321021737031)) = box27686_12_gram478_run0 := by decide +kernel

private theorem box27686_12_gram478_run : box27686_12_gram470_right.bind (run row27686Orientation.signs 3 0x321021737031) = box27686_12_gram478_run0 :=
  box27686_12_gram478_run0_eq

private def box27686_12_gram478_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram478_run0 0 0 1 10 (89861023753827) false).map Grid.toRows)
private def box27686_12_gram478_left : Option (Grid 12) := box27686_12_gram478_leftRows.map Grid.ofRows
private theorem box27686_12_gram478_left_eq : splitChild? row27686Orientation.signs box27686_12_gram478_run0 0 0 1 10 (89861023753827) false = box27686_12_gram478_left := by decide +kernel

private def box27686_12_gram478_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram478_run0 0 0 1 10 (89861023753827) true).map Grid.toRows)
private def box27686_12_gram478_right : Option (Grid 12) := box27686_12_gram478_rightRows.map Grid.ofRows
private theorem box27686_12_gram478_right_eq : splitChild? row27686Orientation.signs box27686_12_gram478_run0 0 0 1 10 (89861023753827) true = box27686_12_gram478_right := by decide +kernel

private def box27686_12_gram479_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram478_left.bind (run row27686Orientation.signs 4 0x4351a94154a1a471))).map Grid.toRows)
private def box27686_12_gram479_run0 : Option (Grid 12) := box27686_12_gram479_run0Rows.map Grid.ofRows
private theorem box27686_12_gram479_run0_eq : (box27686_12_gram478_left.bind (run row27686Orientation.signs 4 0x4351a94154a1a471)) = box27686_12_gram479_run0 := by decide +kernel

private theorem box27686_12_gram479_run : box27686_12_gram478_left.bind (run row27686Orientation.signs 4 0x4351a94154a1a471) = box27686_12_gram479_run0 :=
  box27686_12_gram479_run0_eq

private def box27686_12_gram479_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram479_run0 0 0 1 7 (-133860098220041) false).map Grid.toRows)
private def box27686_12_gram479_left : Option (Grid 12) := box27686_12_gram479_leftRows.map Grid.ofRows
private theorem box27686_12_gram479_left_eq : splitChild? row27686Orientation.signs box27686_12_gram479_run0 0 0 1 7 (-133860098220041) false = box27686_12_gram479_left := by decide +kernel

private def box27686_12_gram479_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram479_run0 0 0 1 7 (-133860098220041) true).map Grid.toRows)
private def box27686_12_gram479_right : Option (Grid 12) := box27686_12_gram479_rightRows.map Grid.ofRows
private theorem box27686_12_gram479_right_eq : splitChild? row27686Orientation.signs box27686_12_gram479_run0 0 0 1 7 (-133860098220041) true = box27686_12_gram479_right := by decide +kernel

private def box27686_12_gram480_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram479_left.bind (run row27686Orientation.signs 18 0xa094a983a073a372a271a051a34198704370974021303210217380735073a47132717031))).map Grid.toRows)
private def box27686_12_gram480_run0 : Option (Grid 12) := box27686_12_gram480_run0Rows.map Grid.ofRows
private theorem box27686_12_gram480_run0_eq : (box27686_12_gram479_left.bind (run row27686Orientation.signs 18 0xa094a983a073a372a271a051a34198704370974021303210217380735073a47132717031)) = box27686_12_gram480_run0 := by decide +kernel

private theorem box27686_12_gram480_run : box27686_12_gram479_left.bind (run row27686Orientation.signs 18 0xa094a983a073a372a271a051a34198704370974021303210217380735073a47132717031) = box27686_12_gram480_run0 :=
  box27686_12_gram480_run0_eq

def box27686_12_gram480 : Tree 12 := .close 18 0xa094a983a073a372a271a051a34198704370974021303210217380735073a47132717031
private theorem box27686_12_gram480_checked : box27686_12_gram480.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram479_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram480_run (by decide +kernel)

private def box27686_12_gram481_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram479_right.bind (run row27686Orientation.signs 21 0xa09790a470a4a094a983a341a490a98398708073974087a3a073a051a3414031507375a1a47143717031))).map Grid.toRows)
private def box27686_12_gram481_run0 : Option (Grid 12) := box27686_12_gram481_run0Rows.map Grid.ofRows
private theorem box27686_12_gram481_run0_eq : (box27686_12_gram479_right.bind (run row27686Orientation.signs 21 0xa09790a470a4a094a983a341a490a98398708073974087a3a073a051a3414031507375a1a47143717031)) = box27686_12_gram481_run0 := by decide +kernel

private theorem box27686_12_gram481_run : box27686_12_gram479_right.bind (run row27686Orientation.signs 21 0xa09790a470a4a094a983a341a490a98398708073974087a3a073a051a3414031507375a1a47143717031) = box27686_12_gram481_run0 :=
  box27686_12_gram481_run0_eq

def box27686_12_gram481 : Tree 12 := .close 21 0xa09790a470a4a094a983a341a490a98398708073974087a3a073a051a3414031507375a1a47143717031
private theorem box27686_12_gram481_checked : box27686_12_gram481.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram479_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram481_run (by decide +kernel)

def box27686_12_gram479 : Tree 12 := .split 4 0x4351a94154a1a471 1 7 (-133860098220041) box27686_12_gram480 box27686_12_gram481
private theorem box27686_12_gram479_checked : box27686_12_gram479.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram478_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram479_run box27686_12_gram479_left_eq box27686_12_gram479_right_eq box27686_12_gram480_checked box27686_12_gram481_checked

private def box27686_12_gram482_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram478_right.bind (run row27686Orientation.signs 5 0xa341a051507375a1a941))).map Grid.toRows)
private def box27686_12_gram482_run0 : Option (Grid 12) := box27686_12_gram482_run0Rows.map Grid.ofRows
private theorem box27686_12_gram482_run0_eq : (box27686_12_gram478_right.bind (run row27686Orientation.signs 5 0xa341a051507375a1a941)) = box27686_12_gram482_run0 := by decide +kernel

private theorem box27686_12_gram482_run : box27686_12_gram478_right.bind (run row27686Orientation.signs 5 0xa341a051507375a1a941) = box27686_12_gram482_run0 :=
  box27686_12_gram482_run0_eq

private def box27686_12_gram482_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram482_run0 0 0 1 7 (-133860098220041) false).map Grid.toRows)
private def box27686_12_gram482_left : Option (Grid 12) := box27686_12_gram482_leftRows.map Grid.ofRows
private theorem box27686_12_gram482_left_eq : splitChild? row27686Orientation.signs box27686_12_gram482_run0 0 0 1 7 (-133860098220041) false = box27686_12_gram482_left := by decide +kernel

private def box27686_12_gram482_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram482_run0 0 0 1 7 (-133860098220041) true).map Grid.toRows)
private def box27686_12_gram482_right : Option (Grid 12) := box27686_12_gram482_rightRows.map Grid.ofRows
private theorem box27686_12_gram482_right_eq : splitChild? row27686Orientation.signs box27686_12_gram482_run0 0 0 1 7 (-133860098220041) true = box27686_12_gram482_right := by decide +kernel

private def box27686_12_gram483_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram482_left.bind (run row27686Orientation.signs 13 0xa9839871a34187a0a370a940974091749173a0738073a4717031))).map Grid.toRows)
private def box27686_12_gram483_run0 : Option (Grid 12) := box27686_12_gram483_run0Rows.map Grid.ofRows
private theorem box27686_12_gram483_run0_eq : (box27686_12_gram482_left.bind (run row27686Orientation.signs 13 0xa9839871a34187a0a370a940974091749173a0738073a4717031)) = box27686_12_gram483_run0 := by decide +kernel

private theorem box27686_12_gram483_run : box27686_12_gram482_left.bind (run row27686Orientation.signs 13 0xa9839871a34187a0a370a940974091749173a0738073a4717031) = box27686_12_gram483_run0 :=
  box27686_12_gram483_run0_eq

def box27686_12_gram483 : Tree 12 := .close 13 0xa9839871a34187a0a370a940974091749173a0738073a4717031
private theorem box27686_12_gram483_checked : box27686_12_gram483.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram482_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram483_run (by decide +kernel)

private def box27686_12_gram484_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram482_right.bind (run row27686Orientation.signs 8 0x87a3a34140314351547175a1a4714371))).map Grid.toRows)
private def box27686_12_gram484_run0 : Option (Grid 12) := box27686_12_gram484_run0Rows.map Grid.ofRows
private theorem box27686_12_gram484_run0_eq : (box27686_12_gram482_right.bind (run row27686Orientation.signs 8 0x87a3a34140314351547175a1a4714371)) = box27686_12_gram484_run0 := by decide +kernel

private theorem box27686_12_gram484_run : box27686_12_gram482_right.bind (run row27686Orientation.signs 8 0x87a3a34140314351547175a1a4714371) = box27686_12_gram484_run0 :=
  box27686_12_gram484_run0_eq

private def box27686_12_gram484_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram484_run0 0 0 3 7 (50268882868830) false).map Grid.toRows)
private def box27686_12_gram484_left : Option (Grid 12) := box27686_12_gram484_leftRows.map Grid.ofRows
private theorem box27686_12_gram484_left_eq : splitChild? row27686Orientation.signs box27686_12_gram484_run0 0 0 3 7 (50268882868830) false = box27686_12_gram484_left := by decide +kernel

private def box27686_12_gram484_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram484_run0 0 0 3 7 (50268882868830) true).map Grid.toRows)
private def box27686_12_gram484_right : Option (Grid 12) := box27686_12_gram484_rightRows.map Grid.ofRows
private theorem box27686_12_gram484_right_eq : splitChild? row27686Orientation.signs box27686_12_gram484_run0 0 0 3 7 (50268882868830) true = box27686_12_gram484_right := by decide +kernel

private def box27686_12_gram485_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram484_left.bind (run row27686Orientation.signs 9 0xa094a983a0739870974087a38073a3717031))).map Grid.toRows)
private def box27686_12_gram485_run0 : Option (Grid 12) := box27686_12_gram485_run0Rows.map Grid.ofRows
private theorem box27686_12_gram485_run0_eq : (box27686_12_gram484_left.bind (run row27686Orientation.signs 9 0xa094a983a0739870974087a38073a3717031)) = box27686_12_gram485_run0 := by decide +kernel

private theorem box27686_12_gram485_run : box27686_12_gram484_left.bind (run row27686Orientation.signs 9 0xa094a983a0739870974087a38073a3717031) = box27686_12_gram485_run0 :=
  box27686_12_gram485_run0_eq

def box27686_12_gram485 : Tree 12 := .close 9 0xa094a983a0739870974087a38073a3717031
private theorem box27686_12_gram485_checked : box27686_12_gram485.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram484_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram485_run (by decide +kernel)

private def box27686_12_gram486_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram484_right.bind (run row27686Orientation.signs 11 0x987387a187a087909870974087a3a073807387317031))).map Grid.toRows)
private def box27686_12_gram486_run0 : Option (Grid 12) := box27686_12_gram486_run0Rows.map Grid.ofRows
private theorem box27686_12_gram486_run0_eq : (box27686_12_gram484_right.bind (run row27686Orientation.signs 11 0x987387a187a087909870974087a3a073807387317031)) = box27686_12_gram486_run0 := by decide +kernel

private theorem box27686_12_gram486_run : box27686_12_gram484_right.bind (run row27686Orientation.signs 11 0x987387a187a087909870974087a3a073807387317031) = box27686_12_gram486_run0 :=
  box27686_12_gram486_run0_eq

def box27686_12_gram486 : Tree 12 := .close 11 0x987387a187a087909870974087a3a073807387317031
private theorem box27686_12_gram486_checked : box27686_12_gram486.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram484_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram486_run (by decide +kernel)

def box27686_12_gram484 : Tree 12 := .split 8 0x87a3a34140314351547175a1a4714371 3 7 (50268882868830) box27686_12_gram485 box27686_12_gram486
private theorem box27686_12_gram484_checked : box27686_12_gram484.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram482_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram484_run box27686_12_gram484_left_eq box27686_12_gram484_right_eq box27686_12_gram485_checked box27686_12_gram486_checked

def box27686_12_gram482 : Tree 12 := .split 5 0xa341a051507375a1a941 1 7 (-133860098220041) box27686_12_gram483 box27686_12_gram484
private theorem box27686_12_gram482_checked : box27686_12_gram482.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram478_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram482_run box27686_12_gram482_left_eq box27686_12_gram482_right_eq box27686_12_gram483_checked box27686_12_gram484_checked

def box27686_12_gram478 : Tree 12 := .split 3 0x321021737031 1 10 (89861023753827) box27686_12_gram479 box27686_12_gram482
private theorem box27686_12_gram478_checked : box27686_12_gram478.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram470_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram478_run box27686_12_gram478_left_eq box27686_12_gram478_right_eq box27686_12_gram479_checked box27686_12_gram482_checked

def box27686_12_gram470 : Tree 12 := .split 2 0xa4719741 3 7 (38275011048465) box27686_12_gram471 box27686_12_gram478
private theorem box27686_12_gram470_checked : box27686_12_gram470.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram468_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram470_run box27686_12_gram470_left_eq box27686_12_gram470_right_eq box27686_12_gram471_checked box27686_12_gram478_checked

def box27686_12_gram468 : Tree 12 := .split 0 0x0 1 7 (-154593534130305) box27686_12_gram469 box27686_12_gram470
private theorem box27686_12_gram468_checked : box27686_12_gram468.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram446_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram468_run box27686_12_gram468_left_eq box27686_12_gram468_right_eq box27686_12_gram469_checked box27686_12_gram470_checked

def box27686_12_gram446 : Tree 12 := .split 1 0x9173 1 10 (66595385197877) box27686_12_gram447 box27686_12_gram468
private theorem box27686_12_gram446_checked : box27686_12_gram446.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram445_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram446_run box27686_12_gram446_left_eq box27686_12_gram446_right_eq box27686_12_gram447_checked box27686_12_gram468_checked

private def box27686_12_gram487_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram445_right.bind (run row27686Orientation.signs 31 0x73a88793a321732198709740213080738731703140317321321043724371a27142714231713270324371a251732121303210713021303210217332717031))).map Grid.toRows)
private def box27686_12_gram487_run0 : Option (Grid 12) := box27686_12_gram487_run0Rows.map Grid.ofRows
private theorem box27686_12_gram487_run0_eq : (box27686_12_gram445_right.bind (run row27686Orientation.signs 31 0x73a88793a321732198709740213080738731703140317321321043724371a27142714231713270324371a251732121303210713021303210217332717031)) = box27686_12_gram487_run0 := by decide +kernel

private theorem box27686_12_gram487_run : box27686_12_gram445_right.bind (run row27686Orientation.signs 31 0x73a88793a321732198709740213080738731703140317321321043724371a27142714231713270324371a251732121303210713021303210217332717031) = box27686_12_gram487_run0 :=
  box27686_12_gram487_run0_eq

def box27686_12_gram487 : Tree 12 := .close 31 0x73a88793a321732198709740213080738731703140317321321043724371a27142714231713270324371a251732121303210713021303210217332717031
private theorem box27686_12_gram487_checked : box27686_12_gram487.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram445_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram487_run (by decide +kernel)

def box27686_12_gram445 : Tree 12 := .split 0 0x0 3 7 (62262754689195) box27686_12_gram446 box27686_12_gram487
theorem box27686_12_gram445_checked : box27686_12_gram445.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram444_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram445_run box27686_12_gram445_left_eq box27686_12_gram445_right_eq box27686_12_gram446_checked box27686_12_gram487_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
