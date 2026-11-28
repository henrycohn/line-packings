module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box12.Bounds

/-! # Gram checks for row 27031 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27031_12_gram431_run : box27031_12_gram347_right.bind (run row27031Orientation.signs 0 0x0) = box27031_12_gram347_right :=
  run_from_zero row27031Orientation.signs 0 box27031_12_gram347_right

private def box27031_12_gram431_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram347_right 0 0 0 7 (92208447701781) false).map Grid.toRows)
private def box27031_12_gram431_left : Option (Grid 12) := box27031_12_gram431_leftRows.map Grid.ofRows
private theorem box27031_12_gram431_left_eq : splitChild? row27031Orientation.signs box27031_12_gram347_right 0 0 0 7 (92208447701781) false = box27031_12_gram431_left := by decide +kernel

private def box27031_12_gram431_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram347_right 0 0 0 7 (92208447701781) true).map Grid.toRows)
private def box27031_12_gram431_right : Option (Grid 12) := box27031_12_gram431_rightRows.map Grid.ofRows
private theorem box27031_12_gram431_right_eq : splitChild? row27031Orientation.signs box27031_12_gram347_right 0 0 0 7 (92208447701781) true = box27031_12_gram431_right := by decide +kernel

private theorem box27031_12_gram432_run : box27031_12_gram431_left.bind (run row27031Orientation.signs 0 0x0) = box27031_12_gram431_left :=
  run_from_zero row27031Orientation.signs 0 box27031_12_gram431_left

private def box27031_12_gram432_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram431_left 0 0 0 10 (24798028388193) false).map Grid.toRows)
private def box27031_12_gram432_left : Option (Grid 12) := box27031_12_gram432_leftRows.map Grid.ofRows
private theorem box27031_12_gram432_left_eq : splitChild? row27031Orientation.signs box27031_12_gram431_left 0 0 0 10 (24798028388193) false = box27031_12_gram432_left := by decide +kernel

private def box27031_12_gram432_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram431_left 0 0 0 10 (24798028388193) true).map Grid.toRows)
private def box27031_12_gram432_right : Option (Grid 12) := box27031_12_gram432_rightRows.map Grid.ofRows
private theorem box27031_12_gram432_right_eq : splitChild? row27031Orientation.signs box27031_12_gram431_left 0 0 0 10 (24798028388193) true = box27031_12_gram432_right := by decide +kernel

private def box27031_12_gram433_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram432_left.bind (run row27031Orientation.signs 3 0xa430a410a310))).map Grid.toRows)
private def box27031_12_gram433_run0 : Option (Grid 12) := box27031_12_gram433_run0Rows.map Grid.ofRows
private theorem box27031_12_gram433_run0_eq : (box27031_12_gram432_left.bind (run row27031Orientation.signs 3 0xa430a410a310)) = box27031_12_gram433_run0 := by decide +kernel

private theorem box27031_12_gram433_run : box27031_12_gram432_left.bind (run row27031Orientation.signs 3 0xa430a410a310) = box27031_12_gram433_run0 :=
  box27031_12_gram433_run0_eq

private def box27031_12_gram433_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram433_run0 0 0 4 7 (-72088758595504) false).map Grid.toRows)
private def box27031_12_gram433_left : Option (Grid 12) := box27031_12_gram433_leftRows.map Grid.ofRows
private theorem box27031_12_gram433_left_eq : splitChild? row27031Orientation.signs box27031_12_gram433_run0 0 0 4 7 (-72088758595504) false = box27031_12_gram433_left := by decide +kernel

private def box27031_12_gram433_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram433_run0 0 0 4 7 (-72088758595504) true).map Grid.toRows)
private def box27031_12_gram433_right : Option (Grid 12) := box27031_12_gram433_rightRows.map Grid.ofRows
private theorem box27031_12_gram433_right_eq : splitChild? row27031Orientation.signs box27031_12_gram433_run0 0 0 4 7 (-72088758595504) true = box27031_12_gram433_right := by decide +kernel

private def box27031_12_gram434_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram433_left.bind (run row27031Orientation.signs 16 0x4231213032104210734187a071407130213080a373a032a0a340a497a4707340))).map Grid.toRows)
private def box27031_12_gram434_run0 : Option (Grid 12) := box27031_12_gram434_run0Rows.map Grid.ofRows
private theorem box27031_12_gram434_run0_eq : (box27031_12_gram433_left.bind (run row27031Orientation.signs 16 0x4231213032104210734187a071407130213080a373a032a0a340a497a4707340)) = box27031_12_gram434_run0 := by decide +kernel

private theorem box27031_12_gram434_run : box27031_12_gram433_left.bind (run row27031Orientation.signs 16 0x4231213032104210734187a071407130213080a373a032a0a340a497a4707340) = box27031_12_gram434_run0 :=
  box27031_12_gram434_run0_eq

private def box27031_12_gram434_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram434_run0 0 0 0 7 (59398304593119) false).map Grid.toRows)
private def box27031_12_gram434_left : Option (Grid 12) := box27031_12_gram434_leftRows.map Grid.ofRows
private theorem box27031_12_gram434_left_eq : splitChild? row27031Orientation.signs box27031_12_gram434_run0 0 0 0 7 (59398304593119) false = box27031_12_gram434_left := by decide +kernel

private def box27031_12_gram434_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram434_run0 0 0 0 7 (59398304593119) true).map Grid.toRows)
private def box27031_12_gram434_right : Option (Grid 12) := box27031_12_gram434_rightRows.map Grid.ofRows
private theorem box27031_12_gram434_right_eq : splitChild? row27031Orientation.signs box27031_12_gram434_run0 0 0 0 7 (59398304593119) true = box27031_12_gram434_right := by decide +kernel

private def box27031_12_gram435_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram434_left.bind (run row27031Orientation.signs 12 0xa084a074804384a0a480804384a0a480804384a0a4708470))).map Grid.toRows)
private def box27031_12_gram435_run0 : Option (Grid 12) := box27031_12_gram435_run0Rows.map Grid.ofRows
private theorem box27031_12_gram435_run0_eq : (box27031_12_gram434_left.bind (run row27031Orientation.signs 12 0xa084a074804384a0a480804384a0a480804384a0a4708470)) = box27031_12_gram435_run0 := by decide +kernel

private theorem box27031_12_gram435_run : box27031_12_gram434_left.bind (run row27031Orientation.signs 12 0xa084a074804384a0a480804384a0a480804384a0a4708470) = box27031_12_gram435_run0 :=
  box27031_12_gram435_run0_eq

def box27031_12_gram435 : Tree 12 := .close 12 0xa084a074804384a0a480804384a0a480804384a0a4708470
private theorem box27031_12_gram435_checked : box27031_12_gram435.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram434_left = true :=
  Tree.checkToFrom_close_eq box27031_12_gram435_run (by decide +kernel)

private def box27031_12_gram436_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram434_right.bind (run row27031Orientation.signs 32 0xa7407420a497429792a1a94021404297a97491749072a480a1802130321092a790a7a974804384a0a4802130804384a0a4803210804384a0a1402130804384a0a4708470a2704270327073407140))).map Grid.toRows)
private def box27031_12_gram436_run0 : Option (Grid 12) := box27031_12_gram436_run0Rows.map Grid.ofRows
private theorem box27031_12_gram436_run0_eq : (box27031_12_gram434_right.bind (run row27031Orientation.signs 32 0xa7407420a497429792a1a94021404297a97491749072a480a1802130321092a790a7a974804384a0a4802130804384a0a4803210804384a0a1402130804384a0a4708470a2704270327073407140)) = box27031_12_gram436_run0 := by decide +kernel

private def box27031_12_gram436_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram436_run0.bind (run row27031Orientation.signs 7 0xa7407420a497429792a1a9402140))).map Grid.toRows)
private def box27031_12_gram436_run32 : Option (Grid 12) := box27031_12_gram436_run32Rows.map Grid.ofRows
private theorem box27031_12_gram436_run32_eq : (box27031_12_gram436_run0.bind (run row27031Orientation.signs 7 0xa7407420a497429792a1a9402140)) = box27031_12_gram436_run32 := by decide +kernel

private theorem box27031_12_gram436_run : box27031_12_gram434_right.bind (run row27031Orientation.signs 39 0xa7407420a497429792a1a94021404297a97491749072a480a1802130321092a790a7a974804384a0a4802130804384a0a4803210804384a0a1402130804384a0a4708470a2704270327073407140) = box27031_12_gram436_run32 :=
  run_from_eq row27031Orientation.signs 32 7 0xa7407420a497429792a1a94021404297a97491749072a480a1802130321092a790a7a974804384a0a4802130804384a0a4803210804384a0a1402130804384a0a4708470a2704270327073407140 box27031_12_gram436_run0_eq (box27031_12_gram436_run32_eq)

def box27031_12_gram436 : Tree 12 := .close 39 0xa7407420a497429792a1a94021404297a97491749072a480a1802130321092a790a7a974804384a0a4802130804384a0a4803210804384a0a1402130804384a0a4708470a2704270327073407140
private theorem box27031_12_gram436_checked : box27031_12_gram436.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram434_right = true :=
  Tree.checkToFrom_close_eq box27031_12_gram436_run (by decide +kernel)

def box27031_12_gram434 : Tree 12 := .split 16 0x4231213032104210734187a071407130213080a373a032a0a340a497a4707340 0 7 (59398304593119) box27031_12_gram435 box27031_12_gram436
private theorem box27031_12_gram434_checked : box27031_12_gram434.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram433_left = true :=
  Tree.checkToFrom_split_eq box27031_12_gram434_run box27031_12_gram434_left_eq box27031_12_gram434_right_eq box27031_12_gram435_checked box27031_12_gram436_checked

private def box27031_12_gram437_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram433_right.bind (run row27031Orientation.signs 9 0x40a8a483804384a0847087a080a3a340a470))).map Grid.toRows)
private def box27031_12_gram437_run0 : Option (Grid 12) := box27031_12_gram437_run0Rows.map Grid.ofRows
private theorem box27031_12_gram437_run0_eq : (box27031_12_gram433_right.bind (run row27031Orientation.signs 9 0x40a8a483804384a0847087a080a3a340a470)) = box27031_12_gram437_run0 := by decide +kernel

private theorem box27031_12_gram437_run : box27031_12_gram433_right.bind (run row27031Orientation.signs 9 0x40a8a483804384a0847087a080a3a340a470) = box27031_12_gram437_run0 :=
  box27031_12_gram437_run0_eq

def box27031_12_gram437 : Tree 12 := .close 9 0x40a8a483804384a0847087a080a3a340a470
private theorem box27031_12_gram437_checked : box27031_12_gram437.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram433_right = true :=
  Tree.checkToFrom_close_eq box27031_12_gram437_run (by decide +kernel)

def box27031_12_gram433 : Tree 12 := .split 3 0xa430a410a310 4 7 (-72088758595504) box27031_12_gram434 box27031_12_gram437
private theorem box27031_12_gram433_checked : box27031_12_gram433.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram432_left = true :=
  Tree.checkToFrom_split_eq box27031_12_gram433_run box27031_12_gram433_left_eq box27031_12_gram433_right_eq box27031_12_gram434_checked box27031_12_gram437_checked

private def box27031_12_gram438_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram432_right.bind (run row27031Orientation.signs 4 0x7120213032a0a430))).map Grid.toRows)
private def box27031_12_gram438_run0 : Option (Grid 12) := box27031_12_gram438_run0Rows.map Grid.ofRows
private theorem box27031_12_gram438_run0_eq : (box27031_12_gram432_right.bind (run row27031Orientation.signs 4 0x7120213032a0a430)) = box27031_12_gram438_run0 := by decide +kernel

private theorem box27031_12_gram438_run : box27031_12_gram432_right.bind (run row27031Orientation.signs 4 0x7120213032a0a430) = box27031_12_gram438_run0 :=
  box27031_12_gram438_run0_eq

private def box27031_12_gram438_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram438_run0 0 0 4 7 (-72088758595504) false).map Grid.toRows)
private def box27031_12_gram438_left : Option (Grid 12) := box27031_12_gram438_leftRows.map Grid.ofRows
private theorem box27031_12_gram438_left_eq : splitChild? row27031Orientation.signs box27031_12_gram438_run0 0 0 4 7 (-72088758595504) false = box27031_12_gram438_left := by decide +kernel

private def box27031_12_gram438_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram438_run0 0 0 4 7 (-72088758595504) true).map Grid.toRows)
private def box27031_12_gram438_right : Option (Grid 12) := box27031_12_gram438_rightRows.map Grid.ofRows
private theorem box27031_12_gram438_right_eq : splitChild? row27031Orientation.signs box27031_12_gram438_run0 0 0 4 7 (-72088758595504) true = box27031_12_gram438_right := by decide +kernel

private def box27031_12_gram439_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram438_left.bind (run row27031Orientation.signs 5 0x73417130734173407140))).map Grid.toRows)
private def box27031_12_gram439_run0 : Option (Grid 12) := box27031_12_gram439_run0Rows.map Grid.ofRows
private theorem box27031_12_gram439_run0_eq : (box27031_12_gram438_left.bind (run row27031Orientation.signs 5 0x73417130734173407140)) = box27031_12_gram439_run0 := by decide +kernel

private theorem box27031_12_gram439_run : box27031_12_gram438_left.bind (run row27031Orientation.signs 5 0x73417130734173407140) = box27031_12_gram439_run0 :=
  box27031_12_gram439_run0_eq

private def box27031_12_gram439_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram439_run0 0 0 0 7 (59398304593119) false).map Grid.toRows)
private def box27031_12_gram439_left : Option (Grid 12) := box27031_12_gram439_leftRows.map Grid.ofRows
private theorem box27031_12_gram439_left_eq : splitChild? row27031Orientation.signs box27031_12_gram439_run0 0 0 0 7 (59398304593119) false = box27031_12_gram439_left := by decide +kernel

private def box27031_12_gram439_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram439_run0 0 0 0 7 (59398304593119) true).map Grid.toRows)
private def box27031_12_gram439_right : Option (Grid 12) := box27031_12_gram439_rightRows.map Grid.ofRows
private theorem box27031_12_gram439_right_eq : splitChild? row27031Orientation.signs box27031_12_gram439_run0 0 0 0 7 (59398304593119) true = box27031_12_gram439_right := by decide +kernel

private def box27031_12_gram440_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram439_left.bind (run row27031Orientation.signs 27 0x9043934152314231213073203210917480a3547171302130a32073203210756363206321602121303210a3402130a470327073407140))).map Grid.toRows)
private def box27031_12_gram440_run0 : Option (Grid 12) := box27031_12_gram440_run0Rows.map Grid.ofRows
private theorem box27031_12_gram440_run0_eq : (box27031_12_gram439_left.bind (run row27031Orientation.signs 27 0x9043934152314231213073203210917480a3547171302130a32073203210756363206321602121303210a3402130a470327073407140)) = box27031_12_gram440_run0 := by decide +kernel

private theorem box27031_12_gram440_run : box27031_12_gram439_left.bind (run row27031Orientation.signs 27 0x9043934152314231213073203210917480a3547171302130a32073203210756363206321602121303210a3402130a470327073407140) = box27031_12_gram440_run0 :=
  box27031_12_gram440_run0_eq

private def box27031_12_gram440_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram440_run0 0 0 0 10 (48136886219876) false).map Grid.toRows)
private def box27031_12_gram440_left : Option (Grid 12) := box27031_12_gram440_leftRows.map Grid.ofRows
private theorem box27031_12_gram440_left_eq : splitChild? row27031Orientation.signs box27031_12_gram440_run0 0 0 0 10 (48136886219876) false = box27031_12_gram440_left := by decide +kernel

private def box27031_12_gram440_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram440_run0 0 0 0 10 (48136886219876) true).map Grid.toRows)
private def box27031_12_gram440_right : Option (Grid 12) := box27031_12_gram440_rightRows.map Grid.ofRows
private theorem box27031_12_gram440_right_eq : splitChild? row27031Orientation.signs box27031_12_gram440_run0 0 0 0 10 (48136886219876) true = box27031_12_gram440_right := by decide +kernel

private def box27031_12_gram441_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram440_left.bind (run row27031Orientation.signs 32 0x80949843804393729072703292a184a0a480a18098708740a2403240423021304297a9748073907292a187a084a0a480a18032404297a974a483807392a187a084a08470a340a240a140a320a120a974807387a0a470))).map Grid.toRows)
private def box27031_12_gram441_run0 : Option (Grid 12) := box27031_12_gram441_run0Rows.map Grid.ofRows
private theorem box27031_12_gram441_run0_eq : (box27031_12_gram440_left.bind (run row27031Orientation.signs 32 0x80949843804393729072703292a184a0a480a18098708740a2403240423021304297a9748073907292a187a084a0a480a18032404297a974a483807392a187a084a08470a340a240a140a320a120a974807387a0a470)) = box27031_12_gram441_run0 := by decide +kernel

private def box27031_12_gram441_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram441_run0.bind (run row27031Orientation.signs 11 0x80949843804393729072703292a184a0a480a1809870))).map Grid.toRows)
private def box27031_12_gram441_run32 : Option (Grid 12) := box27031_12_gram441_run32Rows.map Grid.ofRows
private theorem box27031_12_gram441_run32_eq : (box27031_12_gram441_run0.bind (run row27031Orientation.signs 11 0x80949843804393729072703292a184a0a480a1809870)) = box27031_12_gram441_run32 := by decide +kernel

private theorem box27031_12_gram441_run : box27031_12_gram440_left.bind (run row27031Orientation.signs 43 0x80949843804393729072703292a184a0a480a18098708740a2403240423021304297a9748073907292a187a084a0a480a18032404297a974a483807392a187a084a08470a340a240a140a320a120a974807387a0a470) = box27031_12_gram441_run32 :=
  run_from_eq row27031Orientation.signs 32 11 0x80949843804393729072703292a184a0a480a18098708740a2403240423021304297a9748073907292a187a084a0a480a18032404297a974a483807392a187a084a08470a340a240a140a320a120a974807387a0a470 box27031_12_gram441_run0_eq (box27031_12_gram441_run32_eq)

def box27031_12_gram441 : Tree 12 := .close 43 0x80949843804393729072703292a184a0a480a18098708740a2403240423021304297a9748073907292a187a084a0a480a18032404297a974a483807392a187a084a08470a340a240a140a320a120a974807387a0a470
private theorem box27031_12_gram441_checked : box27031_12_gram441.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram440_left = true :=
  Tree.checkToFrom_close_eq box27031_12_gram441_run (by decide +kernel)

private def box27031_12_gram442_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram440_right.bind (run row27031Orientation.signs 9 0xa051504154a050a4a451542142a0a140a120))).map Grid.toRows)
private def box27031_12_gram442_run0 : Option (Grid 12) := box27031_12_gram442_run0Rows.map Grid.ofRows
private theorem box27031_12_gram442_run0_eq : (box27031_12_gram440_right.bind (run row27031Orientation.signs 9 0xa051504154a050a4a451542142a0a140a120)) = box27031_12_gram442_run0 := by decide +kernel

private theorem box27031_12_gram442_run : box27031_12_gram440_right.bind (run row27031Orientation.signs 9 0xa051504154a050a4a451542142a0a140a120) = box27031_12_gram442_run0 :=
  box27031_12_gram442_run0_eq

def box27031_12_gram442 : Tree 12 := .close 9 0xa051504154a050a4a451542142a0a140a120
private theorem box27031_12_gram442_checked : box27031_12_gram442.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram440_right = true :=
  Tree.checkToFrom_close_eq box27031_12_gram442_run (by decide +kernel)

def box27031_12_gram440 : Tree 12 := .split 27 0x9043934152314231213073203210917480a3547171302130a32073203210756363206321602121303210a3402130a470327073407140 0 10 (48136886219876) box27031_12_gram441 box27031_12_gram442
private theorem box27031_12_gram440_checked : box27031_12_gram440.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram439_left = true :=
  Tree.checkToFrom_split_eq box27031_12_gram440_run box27031_12_gram440_left_eq box27031_12_gram440_right_eq box27031_12_gram441_checked box27031_12_gram442_checked

private theorem box27031_12_gram443_run : box27031_12_gram439_right.bind (run row27031Orientation.signs 0 0x0) = box27031_12_gram439_right :=
  run_from_zero row27031Orientation.signs 0 box27031_12_gram439_right

private def box27031_12_gram443_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram439_right 0 0 0 10 (48136886219876) false).map Grid.toRows)
private def box27031_12_gram443_left : Option (Grid 12) := box27031_12_gram443_leftRows.map Grid.ofRows
private theorem box27031_12_gram443_left_eq : splitChild? row27031Orientation.signs box27031_12_gram439_right 0 0 0 10 (48136886219876) false = box27031_12_gram443_left := by decide +kernel

private def box27031_12_gram443_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram439_right 0 0 0 10 (48136886219876) true).map Grid.toRows)
private def box27031_12_gram443_right : Option (Grid 12) := box27031_12_gram443_rightRows.map Grid.ofRows
private theorem box27031_12_gram443_right_eq : splitChild? row27031Orientation.signs box27031_12_gram439_right 0 0 0 10 (48136886219876) true = box27031_12_gram443_right := by decide +kernel

private def box27031_12_gram444_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram443_left.bind (run row27031Orientation.signs 3 0x42a0a470a270))).map Grid.toRows)
private def box27031_12_gram444_run0 : Option (Grid 12) := box27031_12_gram444_run0Rows.map Grid.ofRows
private theorem box27031_12_gram444_run0_eq : (box27031_12_gram443_left.bind (run row27031Orientation.signs 3 0x42a0a470a270)) = box27031_12_gram444_run0 := by decide +kernel

private theorem box27031_12_gram444_run : box27031_12_gram443_left.bind (run row27031Orientation.signs 3 0x42a0a470a270) = box27031_12_gram444_run0 :=
  box27031_12_gram444_run0_eq

private def box27031_12_gram444_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram444_run0 0 0 4 7 (-94839057151027) false).map Grid.toRows)
private def box27031_12_gram444_left : Option (Grid 12) := box27031_12_gram444_leftRows.map Grid.ofRows
private theorem box27031_12_gram444_left_eq : splitChild? row27031Orientation.signs box27031_12_gram444_run0 0 0 4 7 (-94839057151027) false = box27031_12_gram444_left := by decide +kernel

private def box27031_12_gram444_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram444_run0 0 0 4 7 (-94839057151027) true).map Grid.toRows)
private def box27031_12_gram444_right : Option (Grid 12) := box27031_12_gram444_rightRows.map Grid.ofRows
private theorem box27031_12_gram444_right_eq : splitChild? row27031Orientation.signs box27031_12_gram444_run0 0 0 4 7 (-94839057151027) true = box27031_12_gram444_right := by decide +kernel

private def box27031_12_gram445_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram444_left.bind (run row27031Orientation.signs 7 0xa0949074907292a790a7a974a470))).map Grid.toRows)
private def box27031_12_gram445_run0 : Option (Grid 12) := box27031_12_gram445_run0Rows.map Grid.ofRows
private theorem box27031_12_gram445_run0_eq : (box27031_12_gram444_left.bind (run row27031Orientation.signs 7 0xa0949074907292a790a7a974a470)) = box27031_12_gram445_run0 := by decide +kernel

private theorem box27031_12_gram445_run : box27031_12_gram444_left.bind (run row27031Orientation.signs 7 0xa0949074907292a790a7a974a470) = box27031_12_gram445_run0 :=
  box27031_12_gram445_run0_eq

def box27031_12_gram445 : Tree 12 := .close 7 0xa0949074907292a790a7a974a470
private theorem box27031_12_gram445_checked : box27031_12_gram445.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram444_left = true :=
  Tree.checkToFrom_close_eq box27031_12_gram445_run (by decide +kernel)

private def box27031_12_gram446_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram444_right.bind (run row27031Orientation.signs 17 0x9074907292a190a1a1402140213090a74297a97492749174a4704270327073407140))).map Grid.toRows)
private def box27031_12_gram446_run0 : Option (Grid 12) := box27031_12_gram446_run0Rows.map Grid.ofRows
private theorem box27031_12_gram446_run0_eq : (box27031_12_gram444_right.bind (run row27031Orientation.signs 17 0x9074907292a190a1a1402140213090a74297a97492749174a4704270327073407140)) = box27031_12_gram446_run0 := by decide +kernel

private theorem box27031_12_gram446_run : box27031_12_gram444_right.bind (run row27031Orientation.signs 17 0x9074907292a190a1a1402140213090a74297a97492749174a4704270327073407140) = box27031_12_gram446_run0 :=
  box27031_12_gram446_run0_eq

def box27031_12_gram446 : Tree 12 := .close 17 0x9074907292a190a1a1402140213090a74297a97492749174a4704270327073407140
private theorem box27031_12_gram446_checked : box27031_12_gram446.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram444_right = true :=
  Tree.checkToFrom_close_eq box27031_12_gram446_run (by decide +kernel)

def box27031_12_gram444 : Tree 12 := .split 3 0x42a0a470a270 4 7 (-94839057151027) box27031_12_gram445 box27031_12_gram446
private theorem box27031_12_gram444_checked : box27031_12_gram444.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram443_left = true :=
  Tree.checkToFrom_split_eq box27031_12_gram444_run box27031_12_gram444_left_eq box27031_12_gram444_right_eq box27031_12_gram445_checked box27031_12_gram446_checked

private def box27031_12_gram447_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram443_right.bind (run row27031Orientation.signs 1 0xa270))).map Grid.toRows)
private def box27031_12_gram447_run0 : Option (Grid 12) := box27031_12_gram447_run0Rows.map Grid.ofRows
private theorem box27031_12_gram447_run0_eq : (box27031_12_gram443_right.bind (run row27031Orientation.signs 1 0xa270)) = box27031_12_gram447_run0 := by decide +kernel

private theorem box27031_12_gram447_run : box27031_12_gram443_right.bind (run row27031Orientation.signs 1 0xa270) = box27031_12_gram447_run0 :=
  box27031_12_gram447_run0_eq

private def box27031_12_gram447_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram447_run0 0 0 4 7 (-94839057151027) false).map Grid.toRows)
private def box27031_12_gram447_left : Option (Grid 12) := box27031_12_gram447_leftRows.map Grid.ofRows
private theorem box27031_12_gram447_left_eq : splitChild? row27031Orientation.signs box27031_12_gram447_run0 0 0 4 7 (-94839057151027) false = box27031_12_gram447_left := by decide +kernel

private def box27031_12_gram447_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram447_run0 0 0 4 7 (-94839057151027) true).map Grid.toRows)
private def box27031_12_gram447_right : Option (Grid 12) := box27031_12_gram447_rightRows.map Grid.ofRows
private theorem box27031_12_gram447_right_eq : splitChild? row27031Orientation.signs box27031_12_gram447_run0 0 0 4 7 (-94839057151027) true = box27031_12_gram447_right := by decide +kernel

private def box27031_12_gram448_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram447_left.bind (run row27031Orientation.signs 11 0x90749072903192a790a7a97493749174a47073407140))).map Grid.toRows)
private def box27031_12_gram448_run0 : Option (Grid 12) := box27031_12_gram448_run0Rows.map Grid.ofRows
private theorem box27031_12_gram448_run0_eq : (box27031_12_gram447_left.bind (run row27031Orientation.signs 11 0x90749072903192a790a7a97493749174a47073407140)) = box27031_12_gram448_run0 := by decide +kernel

private theorem box27031_12_gram448_run : box27031_12_gram447_left.bind (run row27031Orientation.signs 11 0x90749072903192a790a7a97493749174a47073407140) = box27031_12_gram448_run0 :=
  box27031_12_gram448_run0_eq

def box27031_12_gram448 : Tree 12 := .close 11 0x90749072903192a790a7a97493749174a47073407140
private theorem box27031_12_gram448_checked : box27031_12_gram448.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram447_left = true :=
  Tree.checkToFrom_close_eq box27031_12_gram448_run (by decide +kernel)

private def box27031_12_gram449_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram447_right.bind (run row27031Orientation.signs 12 0x709490749072903192a790a7a97493749174a47073407140))).map Grid.toRows)
private def box27031_12_gram449_run0 : Option (Grid 12) := box27031_12_gram449_run0Rows.map Grid.ofRows
private theorem box27031_12_gram449_run0_eq : (box27031_12_gram447_right.bind (run row27031Orientation.signs 12 0x709490749072903192a790a7a97493749174a47073407140)) = box27031_12_gram449_run0 := by decide +kernel

private theorem box27031_12_gram449_run : box27031_12_gram447_right.bind (run row27031Orientation.signs 12 0x709490749072903192a790a7a97493749174a47073407140) = box27031_12_gram449_run0 :=
  box27031_12_gram449_run0_eq

def box27031_12_gram449 : Tree 12 := .close 12 0x709490749072903192a790a7a97493749174a47073407140
private theorem box27031_12_gram449_checked : box27031_12_gram449.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram447_right = true :=
  Tree.checkToFrom_close_eq box27031_12_gram449_run (by decide +kernel)

def box27031_12_gram447 : Tree 12 := .split 1 0xa270 4 7 (-94839057151027) box27031_12_gram448 box27031_12_gram449
private theorem box27031_12_gram447_checked : box27031_12_gram447.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram443_right = true :=
  Tree.checkToFrom_split_eq box27031_12_gram447_run box27031_12_gram447_left_eq box27031_12_gram447_right_eq box27031_12_gram448_checked box27031_12_gram449_checked

def box27031_12_gram443 : Tree 12 := .split 0 0x0 0 10 (48136886219876) box27031_12_gram444 box27031_12_gram447
private theorem box27031_12_gram443_checked : box27031_12_gram443.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram439_right = true :=
  Tree.checkToFrom_split_eq box27031_12_gram443_run box27031_12_gram443_left_eq box27031_12_gram443_right_eq box27031_12_gram444_checked box27031_12_gram447_checked

def box27031_12_gram439 : Tree 12 := .split 5 0x73417130734173407140 0 7 (59398304593119) box27031_12_gram440 box27031_12_gram443
private theorem box27031_12_gram439_checked : box27031_12_gram439.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram438_left = true :=
  Tree.checkToFrom_split_eq box27031_12_gram439_run box27031_12_gram439_left_eq box27031_12_gram439_right_eq box27031_12_gram440_checked box27031_12_gram443_checked

private def box27031_12_gram450_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram438_right.bind (run row27031Orientation.signs 19 0x3210914393412130321091439341213032109143904393419143934132707340917473417140))).map Grid.toRows)
private def box27031_12_gram450_run0 : Option (Grid 12) := box27031_12_gram450_run0Rows.map Grid.ofRows
private theorem box27031_12_gram450_run0_eq : (box27031_12_gram438_right.bind (run row27031Orientation.signs 19 0x3210914393412130321091439341213032109143904393419143934132707340917473417140)) = box27031_12_gram450_run0 := by decide +kernel

private theorem box27031_12_gram450_run : box27031_12_gram438_right.bind (run row27031Orientation.signs 19 0x3210914393412130321091439341213032109143904393419143934132707340917473417140) = box27031_12_gram450_run0 :=
  box27031_12_gram450_run0_eq

private def box27031_12_gram450_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram450_run0 0 0 0 7 (59398304593119) false).map Grid.toRows)
private def box27031_12_gram450_left : Option (Grid 12) := box27031_12_gram450_leftRows.map Grid.ofRows
private theorem box27031_12_gram450_left_eq : splitChild? row27031Orientation.signs box27031_12_gram450_run0 0 0 0 7 (59398304593119) false = box27031_12_gram450_left := by decide +kernel

private def box27031_12_gram450_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram450_run0 0 0 0 7 (59398304593119) true).map Grid.toRows)
private def box27031_12_gram450_right : Option (Grid 12) := box27031_12_gram450_rightRows.map Grid.ofRows
private theorem box27031_12_gram450_right_eq : splitChild? row27031Orientation.signs box27031_12_gram450_run0 0 0 0 7 (59398304593119) true = box27031_12_gram450_right := by decide +kernel

private def box27031_12_gram451_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram450_left.bind (run row27031Orientation.signs 12 0x914393729341923121309174914393413270734071307320))).map Grid.toRows)
private def box27031_12_gram451_run0 : Option (Grid 12) := box27031_12_gram451_run0Rows.map Grid.ofRows
private theorem box27031_12_gram451_run0_eq : (box27031_12_gram450_left.bind (run row27031Orientation.signs 12 0x914393729341923121309174914393413270734071307320)) = box27031_12_gram451_run0 := by decide +kernel

private theorem box27031_12_gram451_run : box27031_12_gram450_left.bind (run row27031Orientation.signs 12 0x914393729341923121309174914393413270734071307320) = box27031_12_gram451_run0 :=
  box27031_12_gram451_run0_eq

def box27031_12_gram451 : Tree 12 := .close 12 0x914393729341923121309174914393413270734071307320
private theorem box27031_12_gram451_checked : box27031_12_gram451.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram450_left = true :=
  Tree.checkToFrom_close_eq box27031_12_gram451_run (by decide +kernel)

private def box27031_12_gram452_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram450_right.bind (run row27031Orientation.signs 16 0x9143934191409072904192319031213091439341917491439341327073407140))).map Grid.toRows)
private def box27031_12_gram452_run0 : Option (Grid 12) := box27031_12_gram452_run0Rows.map Grid.ofRows
private theorem box27031_12_gram452_run0_eq : (box27031_12_gram450_right.bind (run row27031Orientation.signs 16 0x9143934191409072904192319031213091439341917491439341327073407140)) = box27031_12_gram452_run0 := by decide +kernel

private theorem box27031_12_gram452_run : box27031_12_gram450_right.bind (run row27031Orientation.signs 16 0x9143934191409072904192319031213091439341917491439341327073407140) = box27031_12_gram452_run0 :=
  box27031_12_gram452_run0_eq

def box27031_12_gram452 : Tree 12 := .close 16 0x9143934191409072904192319031213091439341917491439341327073407140
private theorem box27031_12_gram452_checked : box27031_12_gram452.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram450_right = true :=
  Tree.checkToFrom_close_eq box27031_12_gram452_run (by decide +kernel)

def box27031_12_gram450 : Tree 12 := .split 19 0x3210914393412130321091439341213032109143904393419143934132707340917473417140 0 7 (59398304593119) box27031_12_gram451 box27031_12_gram452
private theorem box27031_12_gram450_checked : box27031_12_gram450.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram438_right = true :=
  Tree.checkToFrom_split_eq box27031_12_gram450_run box27031_12_gram450_left_eq box27031_12_gram450_right_eq box27031_12_gram451_checked box27031_12_gram452_checked

def box27031_12_gram438 : Tree 12 := .split 4 0x7120213032a0a430 4 7 (-72088758595504) box27031_12_gram439 box27031_12_gram450
private theorem box27031_12_gram438_checked : box27031_12_gram438.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram432_right = true :=
  Tree.checkToFrom_split_eq box27031_12_gram438_run box27031_12_gram438_left_eq box27031_12_gram438_right_eq box27031_12_gram439_checked box27031_12_gram450_checked

def box27031_12_gram432 : Tree 12 := .split 0 0x0 0 10 (24798028388193) box27031_12_gram433 box27031_12_gram438
private theorem box27031_12_gram432_checked : box27031_12_gram432.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram431_left = true :=
  Tree.checkToFrom_split_eq box27031_12_gram432_run box27031_12_gram432_left_eq box27031_12_gram432_right_eq box27031_12_gram433_checked box27031_12_gram438_checked

private theorem box27031_12_gram453_run : box27031_12_gram431_right.bind (run row27031Orientation.signs 0 0x0) = box27031_12_gram431_right :=
  run_from_zero row27031Orientation.signs 0 box27031_12_gram431_right

private def box27031_12_gram453_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram431_right 0 0 0 10 (24798028388193) false).map Grid.toRows)
private def box27031_12_gram453_left : Option (Grid 12) := box27031_12_gram453_leftRows.map Grid.ofRows
private theorem box27031_12_gram453_left_eq : splitChild? row27031Orientation.signs box27031_12_gram431_right 0 0 0 10 (24798028388193) false = box27031_12_gram453_left := by decide +kernel

private def box27031_12_gram453_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram431_right 0 0 0 10 (24798028388193) true).map Grid.toRows)
private def box27031_12_gram453_right : Option (Grid 12) := box27031_12_gram453_rightRows.map Grid.ofRows
private theorem box27031_12_gram453_right_eq : splitChild? row27031Orientation.signs box27031_12_gram431_right 0 0 0 10 (24798028388193) true = box27031_12_gram453_right := by decide +kernel

private def box27031_12_gram454_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram453_left.bind (run row27031Orientation.signs 8 0x70a2a270734070a273a0a430a410a310))).map Grid.toRows)
private def box27031_12_gram454_run0 : Option (Grid 12) := box27031_12_gram454_run0Rows.map Grid.ofRows
private theorem box27031_12_gram454_run0_eq : (box27031_12_gram453_left.bind (run row27031Orientation.signs 8 0x70a2a270734070a273a0a430a410a310)) = box27031_12_gram454_run0 := by decide +kernel

private theorem box27031_12_gram454_run : box27031_12_gram453_left.bind (run row27031Orientation.signs 8 0x70a2a270734070a273a0a430a410a310) = box27031_12_gram454_run0 :=
  box27031_12_gram454_run0_eq

private def box27031_12_gram454_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram454_run0 0 0 4 7 (-72088758595504) false).map Grid.toRows)
private def box27031_12_gram454_left : Option (Grid 12) := box27031_12_gram454_leftRows.map Grid.ofRows
private theorem box27031_12_gram454_left_eq : splitChild? row27031Orientation.signs box27031_12_gram454_run0 0 0 4 7 (-72088758595504) false = box27031_12_gram454_left := by decide +kernel

private def box27031_12_gram454_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram454_run0 0 0 4 7 (-72088758595504) true).map Grid.toRows)
private def box27031_12_gram454_right : Option (Grid 12) := box27031_12_gram454_rightRows.map Grid.ofRows
private theorem box27031_12_gram454_right_eq : splitChild? row27031Orientation.signs box27031_12_gram454_run0 0 0 4 7 (-72088758595504) true = box27031_12_gram454_right := by decide +kernel

private theorem box27031_12_gram455_run : box27031_12_gram454_left.bind (run row27031Orientation.signs 0 0x0) = box27031_12_gram454_left :=
  run_from_zero row27031Orientation.signs 0 box27031_12_gram454_left

private def box27031_12_gram455_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram454_left 0 0 0 7 (124440114285014) false).map Grid.toRows)
private def box27031_12_gram455_left : Option (Grid 12) := box27031_12_gram455_leftRows.map Grid.ofRows
private theorem box27031_12_gram455_left_eq : splitChild? row27031Orientation.signs box27031_12_gram454_left 0 0 0 7 (124440114285014) false = box27031_12_gram455_left := by decide +kernel

private def box27031_12_gram455_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram454_left 0 0 0 7 (124440114285014) true).map Grid.toRows)
private def box27031_12_gram455_right : Option (Grid 12) := box27031_12_gram455_rightRows.map Grid.ofRows
private theorem box27031_12_gram455_right_eq : splitChild? row27031Orientation.signs box27031_12_gram454_left 0 0 0 7 (124440114285014) true = box27031_12_gram455_right := by decide +kernel

private def box27031_12_gram456_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram455_left.bind (run row27031Orientation.signs 3 0x917471407130))).map Grid.toRows)
private def box27031_12_gram456_run0 : Option (Grid 12) := box27031_12_gram456_run0Rows.map Grid.ofRows
private theorem box27031_12_gram456_run0_eq : (box27031_12_gram455_left.bind (run row27031Orientation.signs 3 0x917471407130)) = box27031_12_gram456_run0 := by decide +kernel

private theorem box27031_12_gram456_run : box27031_12_gram455_left.bind (run row27031Orientation.signs 3 0x917471407130) = box27031_12_gram456_run0 :=
  box27031_12_gram456_run0_eq

private def box27031_12_gram456_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram456_run0 0 0 0 10 (1459170556510) false).map Grid.toRows)
private def box27031_12_gram456_left : Option (Grid 12) := box27031_12_gram456_leftRows.map Grid.ofRows
private theorem box27031_12_gram456_left_eq : splitChild? row27031Orientation.signs box27031_12_gram456_run0 0 0 0 10 (1459170556510) false = box27031_12_gram456_left := by decide +kernel

private def box27031_12_gram456_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram456_run0 0 0 0 10 (1459170556510) true).map Grid.toRows)
private def box27031_12_gram456_right : Option (Grid 12) := box27031_12_gram456_rightRows.map Grid.ofRows
private theorem box27031_12_gram456_right_eq : splitChild? row27031Orientation.signs box27031_12_gram456_run0 0 0 0 10 (1459170556510) true = box27031_12_gram456_right := by decide +kernel

private def box27031_12_gram457_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram456_left.bind (run row27031Orientation.signs 9 0x7420429792a1a97142a021a0a140a470a270))).map Grid.toRows)
private def box27031_12_gram457_run0 : Option (Grid 12) := box27031_12_gram457_run0Rows.map Grid.ofRows
private theorem box27031_12_gram457_run0_eq : (box27031_12_gram456_left.bind (run row27031Orientation.signs 9 0x7420429792a1a97142a021a0a140a470a270)) = box27031_12_gram457_run0 := by decide +kernel

private theorem box27031_12_gram457_run : box27031_12_gram456_left.bind (run row27031Orientation.signs 9 0x7420429792a1a97142a021a0a140a470a270) = box27031_12_gram457_run0 :=
  box27031_12_gram457_run0_eq

def box27031_12_gram457 : Tree 12 := .close 9 0x7420429792a1a97142a021a0a140a470a270
private theorem box27031_12_gram457_checked : box27031_12_gram457.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram456_left = true :=
  Tree.checkToFrom_close_eq box27031_12_gram457_run (by decide +kernel)

private def box27031_12_gram458_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram456_right.bind (run row27031Orientation.signs 1 0xa270))).map Grid.toRows)
private def box27031_12_gram458_run0 : Option (Grid 12) := box27031_12_gram458_run0Rows.map Grid.ofRows
private theorem box27031_12_gram458_run0_eq : (box27031_12_gram456_right.bind (run row27031Orientation.signs 1 0xa270)) = box27031_12_gram458_run0 := by decide +kernel

private theorem box27031_12_gram458_run : box27031_12_gram456_right.bind (run row27031Orientation.signs 1 0xa270) = box27031_12_gram458_run0 :=
  box27031_12_gram458_run0_eq

private def box27031_12_gram458_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram458_run0 0 0 4 7 (-94839057151027) false).map Grid.toRows)
private def box27031_12_gram458_left : Option (Grid 12) := box27031_12_gram458_leftRows.map Grid.ofRows
private theorem box27031_12_gram458_left_eq : splitChild? row27031Orientation.signs box27031_12_gram458_run0 0 0 4 7 (-94839057151027) false = box27031_12_gram458_left := by decide +kernel

private def box27031_12_gram458_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram458_run0 0 0 4 7 (-94839057151027) true).map Grid.toRows)
private def box27031_12_gram458_right : Option (Grid 12) := box27031_12_gram458_rightRows.map Grid.ofRows
private theorem box27031_12_gram458_right_eq : splitChild? row27031Orientation.signs box27031_12_gram458_run0 0 0 4 7 (-94839057151027) true = box27031_12_gram458_right := by decide +kernel

private def box27031_12_gram459_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram458_left.bind (run row27031Orientation.signs 10 0x90749072903192a790a7a97493749174a4707340))).map Grid.toRows)
private def box27031_12_gram459_run0 : Option (Grid 12) := box27031_12_gram459_run0Rows.map Grid.ofRows
private theorem box27031_12_gram459_run0_eq : (box27031_12_gram458_left.bind (run row27031Orientation.signs 10 0x90749072903192a790a7a97493749174a4707340)) = box27031_12_gram459_run0 := by decide +kernel

private theorem box27031_12_gram459_run : box27031_12_gram458_left.bind (run row27031Orientation.signs 10 0x90749072903192a790a7a97493749174a4707340) = box27031_12_gram459_run0 :=
  box27031_12_gram459_run0_eq

def box27031_12_gram459 : Tree 12 := .close 10 0x90749072903192a790a7a97493749174a4707340
private theorem box27031_12_gram459_checked : box27031_12_gram459.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram458_left = true :=
  Tree.checkToFrom_close_eq box27031_12_gram459_run (by decide +kernel)

private def box27031_12_gram460_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram458_right.bind (run row27031Orientation.signs 5 0x74204297927442a0a470))).map Grid.toRows)
private def box27031_12_gram460_run0 : Option (Grid 12) := box27031_12_gram460_run0Rows.map Grid.ofRows
private theorem box27031_12_gram460_run0_eq : (box27031_12_gram458_right.bind (run row27031Orientation.signs 5 0x74204297927442a0a470)) = box27031_12_gram460_run0 := by decide +kernel

private theorem box27031_12_gram460_run : box27031_12_gram458_right.bind (run row27031Orientation.signs 5 0x74204297927442a0a470) = box27031_12_gram460_run0 :=
  box27031_12_gram460_run0_eq

def box27031_12_gram460 : Tree 12 := .close 5 0x74204297927442a0a470
private theorem box27031_12_gram460_checked : box27031_12_gram460.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram458_right = true :=
  Tree.checkToFrom_close_eq box27031_12_gram460_run (by decide +kernel)

def box27031_12_gram458 : Tree 12 := .split 1 0xa270 4 7 (-94839057151027) box27031_12_gram459 box27031_12_gram460
private theorem box27031_12_gram458_checked : box27031_12_gram458.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram456_right = true :=
  Tree.checkToFrom_split_eq box27031_12_gram458_run box27031_12_gram458_left_eq box27031_12_gram458_right_eq box27031_12_gram459_checked box27031_12_gram460_checked

def box27031_12_gram456 : Tree 12 := .split 3 0x917471407130 0 10 (1459170556510) box27031_12_gram457 box27031_12_gram458
private theorem box27031_12_gram456_checked : box27031_12_gram456.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram455_left = true :=
  Tree.checkToFrom_split_eq box27031_12_gram456_run box27031_12_gram456_left_eq box27031_12_gram456_right_eq box27031_12_gram457_checked box27031_12_gram458_checked

private theorem box27031_12_gram461_run : box27031_12_gram455_right.bind (run row27031Orientation.signs 0 0x0) = box27031_12_gram455_right :=
  run_from_zero row27031Orientation.signs 0 box27031_12_gram455_right

private def box27031_12_gram461_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram455_right 0 0 0 10 (1459170556510) false).map Grid.toRows)
private def box27031_12_gram461_left : Option (Grid 12) := box27031_12_gram461_leftRows.map Grid.ofRows
private theorem box27031_12_gram461_left_eq : splitChild? row27031Orientation.signs box27031_12_gram455_right 0 0 0 10 (1459170556510) false = box27031_12_gram461_left := by decide +kernel

private def box27031_12_gram461_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram455_right 0 0 0 10 (1459170556510) true).map Grid.toRows)
private def box27031_12_gram461_right : Option (Grid 12) := box27031_12_gram461_rightRows.map Grid.ofRows
private theorem box27031_12_gram461_right_eq : splitChild? row27031Orientation.signs box27031_12_gram455_right 0 0 0 10 (1459170556510) true = box27031_12_gram461_right := by decide +kernel

private def box27031_12_gram462_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram461_left.bind (run row27031Orientation.signs 2 0x70a2a270))).map Grid.toRows)
private def box27031_12_gram462_run0 : Option (Grid 12) := box27031_12_gram462_run0Rows.map Grid.ofRows
private theorem box27031_12_gram462_run0_eq : (box27031_12_gram461_left.bind (run row27031Orientation.signs 2 0x70a2a270)) = box27031_12_gram462_run0 := by decide +kernel

private theorem box27031_12_gram462_run : box27031_12_gram461_left.bind (run row27031Orientation.signs 2 0x70a2a270) = box27031_12_gram462_run0 :=
  box27031_12_gram462_run0_eq

private def box27031_12_gram462_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram462_run0 0 0 4 7 (-94839057151027) false).map Grid.toRows)
private def box27031_12_gram462_left : Option (Grid 12) := box27031_12_gram462_leftRows.map Grid.ofRows
private theorem box27031_12_gram462_left_eq : splitChild? row27031Orientation.signs box27031_12_gram462_run0 0 0 4 7 (-94839057151027) false = box27031_12_gram462_left := by decide +kernel

private def box27031_12_gram462_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram462_run0 0 0 4 7 (-94839057151027) true).map Grid.toRows)
private def box27031_12_gram462_right : Option (Grid 12) := box27031_12_gram462_rightRows.map Grid.ofRows
private theorem box27031_12_gram462_right_eq : splitChild? row27031Orientation.signs box27031_12_gram462_run0 0 0 4 7 (-94839057151027) true = box27031_12_gram462_right := by decide +kernel

private def box27031_12_gram463_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram462_left.bind (run row27031Orientation.signs 5 0x74204297927442a0a470))).map Grid.toRows)
private def box27031_12_gram463_run0 : Option (Grid 12) := box27031_12_gram463_run0Rows.map Grid.ofRows
private theorem box27031_12_gram463_run0_eq : (box27031_12_gram462_left.bind (run row27031Orientation.signs 5 0x74204297927442a0a470)) = box27031_12_gram463_run0 := by decide +kernel

private theorem box27031_12_gram463_run : box27031_12_gram462_left.bind (run row27031Orientation.signs 5 0x74204297927442a0a470) = box27031_12_gram463_run0 :=
  box27031_12_gram463_run0_eq

def box27031_12_gram463 : Tree 12 := .close 5 0x74204297927442a0a470
private theorem box27031_12_gram463_checked : box27031_12_gram463.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram462_left = true :=
  Tree.checkToFrom_close_eq box27031_12_gram463_run (by decide +kernel)

private def box27031_12_gram464_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram462_right.bind (run row27031Orientation.signs 4 0x4297927442a0a470))).map Grid.toRows)
private def box27031_12_gram464_run0 : Option (Grid 12) := box27031_12_gram464_run0Rows.map Grid.ofRows
private theorem box27031_12_gram464_run0_eq : (box27031_12_gram462_right.bind (run row27031Orientation.signs 4 0x4297927442a0a470)) = box27031_12_gram464_run0 := by decide +kernel

private theorem box27031_12_gram464_run : box27031_12_gram462_right.bind (run row27031Orientation.signs 4 0x4297927442a0a470) = box27031_12_gram464_run0 :=
  box27031_12_gram464_run0_eq

def box27031_12_gram464 : Tree 12 := .close 4 0x4297927442a0a470
private theorem box27031_12_gram464_checked : box27031_12_gram464.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram462_right = true :=
  Tree.checkToFrom_close_eq box27031_12_gram464_run (by decide +kernel)

def box27031_12_gram462 : Tree 12 := .split 2 0x70a2a270 4 7 (-94839057151027) box27031_12_gram463 box27031_12_gram464
private theorem box27031_12_gram462_checked : box27031_12_gram462.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram461_left = true :=
  Tree.checkToFrom_split_eq box27031_12_gram462_run box27031_12_gram462_left_eq box27031_12_gram462_right_eq box27031_12_gram463_checked box27031_12_gram464_checked

private def box27031_12_gram465_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram461_right.bind (run row27031Orientation.signs 10 0x429792a7a97442a0a470a27070a2a27070a2a270))).map Grid.toRows)
private def box27031_12_gram465_run0 : Option (Grid 12) := box27031_12_gram465_run0Rows.map Grid.ofRows
private theorem box27031_12_gram465_run0_eq : (box27031_12_gram461_right.bind (run row27031Orientation.signs 10 0x429792a7a97442a0a470a27070a2a27070a2a270)) = box27031_12_gram465_run0 := by decide +kernel

private theorem box27031_12_gram465_run : box27031_12_gram461_right.bind (run row27031Orientation.signs 10 0x429792a7a97442a0a470a27070a2a27070a2a270) = box27031_12_gram465_run0 :=
  box27031_12_gram465_run0_eq

private def box27031_12_gram465_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram465_run0 0 0 4 7 (-94839057151027) false).map Grid.toRows)
private def box27031_12_gram465_left : Option (Grid 12) := box27031_12_gram465_leftRows.map Grid.ofRows
private theorem box27031_12_gram465_left_eq : splitChild? row27031Orientation.signs box27031_12_gram465_run0 0 0 4 7 (-94839057151027) false = box27031_12_gram465_left := by decide +kernel

private def box27031_12_gram465_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram465_run0 0 0 4 7 (-94839057151027) true).map Grid.toRows)
private def box27031_12_gram465_right : Option (Grid 12) := box27031_12_gram465_rightRows.map Grid.ofRows
private theorem box27031_12_gram465_right_eq : splitChild? row27031Orientation.signs box27031_12_gram465_run0 0 0 4 7 (-94839057151027) true = box27031_12_gram465_right := by decide +kernel

private def box27031_12_gram466_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram465_left.bind (run row27031Orientation.signs 3 0x429792744270))).map Grid.toRows)
private def box27031_12_gram466_run0 : Option (Grid 12) := box27031_12_gram466_run0Rows.map Grid.ofRows
private theorem box27031_12_gram466_run0_eq : (box27031_12_gram465_left.bind (run row27031Orientation.signs 3 0x429792744270)) = box27031_12_gram466_run0 := by decide +kernel

private theorem box27031_12_gram466_run : box27031_12_gram465_left.bind (run row27031Orientation.signs 3 0x429792744270) = box27031_12_gram466_run0 :=
  box27031_12_gram466_run0_eq

def box27031_12_gram466 : Tree 12 := .close 3 0x429792744270
private theorem box27031_12_gram466_checked : box27031_12_gram466.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram465_left = true :=
  Tree.checkToFrom_close_eq box27031_12_gram466_run (by decide +kernel)

private def box27031_12_gram467_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram465_right.bind (run row27031Orientation.signs 2 0x42979274))).map Grid.toRows)
private def box27031_12_gram467_run0 : Option (Grid 12) := box27031_12_gram467_run0Rows.map Grid.ofRows
private theorem box27031_12_gram467_run0_eq : (box27031_12_gram465_right.bind (run row27031Orientation.signs 2 0x42979274)) = box27031_12_gram467_run0 := by decide +kernel

private theorem box27031_12_gram467_run : box27031_12_gram465_right.bind (run row27031Orientation.signs 2 0x42979274) = box27031_12_gram467_run0 :=
  box27031_12_gram467_run0_eq

def box27031_12_gram467 : Tree 12 := .close 2 0x42979274
private theorem box27031_12_gram467_checked : box27031_12_gram467.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram465_right = true :=
  Tree.checkToFrom_close_eq box27031_12_gram467_run (by decide +kernel)

def box27031_12_gram465 : Tree 12 := .split 10 0x429792a7a97442a0a470a27070a2a27070a2a270 4 7 (-94839057151027) box27031_12_gram466 box27031_12_gram467
private theorem box27031_12_gram465_checked : box27031_12_gram465.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram461_right = true :=
  Tree.checkToFrom_split_eq box27031_12_gram465_run box27031_12_gram465_left_eq box27031_12_gram465_right_eq box27031_12_gram466_checked box27031_12_gram467_checked

def box27031_12_gram461 : Tree 12 := .split 0 0x0 0 10 (1459170556510) box27031_12_gram462 box27031_12_gram465
private theorem box27031_12_gram461_checked : box27031_12_gram461.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram455_right = true :=
  Tree.checkToFrom_split_eq box27031_12_gram461_run box27031_12_gram461_left_eq box27031_12_gram461_right_eq box27031_12_gram462_checked box27031_12_gram465_checked

def box27031_12_gram455 : Tree 12 := .split 0 0x0 0 7 (124440114285014) box27031_12_gram456 box27031_12_gram461
private theorem box27031_12_gram455_checked : box27031_12_gram455.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram454_left = true :=
  Tree.checkToFrom_split_eq box27031_12_gram455_run box27031_12_gram455_left_eq box27031_12_gram455_right_eq box27031_12_gram456_checked box27031_12_gram461_checked

private def box27031_12_gram468_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram454_right.bind (run row27031Orientation.signs 1 0x4297))).map Grid.toRows)
private def box27031_12_gram468_run0 : Option (Grid 12) := box27031_12_gram468_run0Rows.map Grid.ofRows
private theorem box27031_12_gram468_run0_eq : (box27031_12_gram454_right.bind (run row27031Orientation.signs 1 0x4297)) = box27031_12_gram468_run0 := by decide +kernel

private theorem box27031_12_gram468_run : box27031_12_gram454_right.bind (run row27031Orientation.signs 1 0x4297) = box27031_12_gram468_run0 :=
  box27031_12_gram468_run0_eq

private def box27031_12_gram468_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram468_run0 0 0 0 7 (124440114285014) false).map Grid.toRows)
private def box27031_12_gram468_left : Option (Grid 12) := box27031_12_gram468_leftRows.map Grid.ofRows
private theorem box27031_12_gram468_left_eq : splitChild? row27031Orientation.signs box27031_12_gram468_run0 0 0 0 7 (124440114285014) false = box27031_12_gram468_left := by decide +kernel

private def box27031_12_gram468_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram468_run0 0 0 0 7 (124440114285014) true).map Grid.toRows)
private def box27031_12_gram468_right : Option (Grid 12) := box27031_12_gram468_rightRows.map Grid.ofRows
private theorem box27031_12_gram468_right_eq : splitChild? row27031Orientation.signs box27031_12_gram468_run0 0 0 0 7 (124440114285014) true = box27031_12_gram468_right := by decide +kernel

private def box27031_12_gram469_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram468_left.bind (run row27031Orientation.signs 32 0x80728042829182712180827098408240914071407420429790849843914381438043907292819081934187a084a074a0a480918021808270984082a79874a0749074914381438043934187a084a074a082a0a480874091438043934184a0a48091438043934184a0a483807391438471934187a08073914387a08073907287a09374927480a34270a34073409174734142a0a470a27071407130))).map Grid.toRows)
private def box27031_12_gram469_run0 : Option (Grid 12) := box27031_12_gram469_run0Rows.map Grid.ofRows
private theorem box27031_12_gram469_run0_eq : (box27031_12_gram468_left.bind (run row27031Orientation.signs 32 0x80728042829182712180827098408240914071407420429790849843914381438043907292819081934187a084a074a0a480918021808270984082a79874a0749074914381438043934187a084a074a082a0a480874091438043934184a0a48091438043934184a0a483807391438471934187a08073914387a08073907287a09374927480a34270a34073409174734142a0a470a27071407130)) = box27031_12_gram469_run0 := by decide +kernel

private def box27031_12_gram469_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram469_run0.bind (run row27031Orientation.signs 32 0x80728042829182712180827098408240914071407420429790849843914381438043907292819081934187a084a074a0a480918021808270984082a79874a0749074914381438043934187a084a074a082a0a480874091438043))).map Grid.toRows)
private def box27031_12_gram469_run32 : Option (Grid 12) := box27031_12_gram469_run32Rows.map Grid.ofRows
private theorem box27031_12_gram469_run32_eq : (box27031_12_gram469_run0.bind (run row27031Orientation.signs 32 0x80728042829182712180827098408240914071407420429790849843914381438043907292819081934187a084a074a0a480918021808270984082a79874a0749074914381438043934187a084a074a082a0a480874091438043)) = box27031_12_gram469_run32 := by decide +kernel

private def box27031_12_gram469_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram469_run32.bind (run row27031Orientation.signs 13 0x8072804282918271218082709840824091407140742042979084))).map Grid.toRows)
private def box27031_12_gram469_run64 : Option (Grid 12) := box27031_12_gram469_run64Rows.map Grid.ofRows
private theorem box27031_12_gram469_run64_eq : (box27031_12_gram469_run32.bind (run row27031Orientation.signs 13 0x8072804282918271218082709840824091407140742042979084)) = box27031_12_gram469_run64 := by decide +kernel

private theorem box27031_12_gram469_run : box27031_12_gram468_left.bind (run row27031Orientation.signs 77 0x80728042829182712180827098408240914071407420429790849843914381438043907292819081934187a084a074a0a480918021808270984082a79874a0749074914381438043934187a084a074a082a0a480874091438043934184a0a48091438043934184a0a483807391438471934187a08073914387a08073907287a09374927480a34270a34073409174734142a0a470a27071407130) = box27031_12_gram469_run64 :=
  run_from_eq row27031Orientation.signs 32 45 0x80728042829182712180827098408240914071407420429790849843914381438043907292819081934187a084a074a0a480918021808270984082a79874a0749074914381438043934187a084a074a082a0a480874091438043934184a0a48091438043934184a0a483807391438471934187a08073914387a08073907287a09374927480a34270a34073409174734142a0a470a27071407130 box27031_12_gram469_run0_eq (run_from_eq row27031Orientation.signs 32 13 0x80728042829182712180827098408240914071407420429790849843914381438043907292819081934187a084a074a0a480918021808270984082a79874a0749074914381438043934187a084a074a082a0a480874091438043 box27031_12_gram469_run32_eq (box27031_12_gram469_run64_eq))

def box27031_12_gram469 : Tree 12 := .close 77 0x80728042829182712180827098408240914071407420429790849843914381438043907292819081934187a084a074a0a480918021808270984082a79874a0749074914381438043934187a084a074a082a0a480874091438043934184a0a48091438043934184a0a483807391438471934187a08073914387a08073907287a09374927480a34270a34073409174734142a0a470a27071407130
private theorem box27031_12_gram469_checked : box27031_12_gram469.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram468_left = true :=
  Tree.checkToFrom_close_eq box27031_12_gram469_run (by decide +kernel)

private def box27031_12_gram470_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram468_right.bind (run row27031Orientation.signs 8 0x42303270734090747341714071307320))).map Grid.toRows)
private def box27031_12_gram470_run0 : Option (Grid 12) := box27031_12_gram470_run0Rows.map Grid.ofRows
private theorem box27031_12_gram470_run0_eq : (box27031_12_gram468_right.bind (run row27031Orientation.signs 8 0x42303270734090747341714071307320)) = box27031_12_gram470_run0 := by decide +kernel

private theorem box27031_12_gram470_run : box27031_12_gram468_right.bind (run row27031Orientation.signs 8 0x42303270734090747341714071307320) = box27031_12_gram470_run0 :=
  box27031_12_gram470_run0_eq

private def box27031_12_gram470_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram470_run0 0 0 0 10 (1459170556510) false).map Grid.toRows)
private def box27031_12_gram470_left : Option (Grid 12) := box27031_12_gram470_leftRows.map Grid.ofRows
private theorem box27031_12_gram470_left_eq : splitChild? row27031Orientation.signs box27031_12_gram470_run0 0 0 0 10 (1459170556510) false = box27031_12_gram470_left := by decide +kernel

private def box27031_12_gram470_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram470_run0 0 0 0 10 (1459170556510) true).map Grid.toRows)
private def box27031_12_gram470_right : Option (Grid 12) := box27031_12_gram470_rightRows.map Grid.ofRows
private theorem box27031_12_gram470_right_eq : splitChild? row27031Orientation.signs box27031_12_gram470_run0 0 0 0 10 (1459170556510) true = box27031_12_gram470_right := by decide +kernel

private def box27031_12_gram471_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram470_left.bind (run row27031Orientation.signs 30 0x31949180984081438043907298a084a0a480a94092748043907284a042a0a4809274804384a0a470a270427080a370a2847142a0a370a270a430a410))).map Grid.toRows)
private def box27031_12_gram471_run0 : Option (Grid 12) := box27031_12_gram471_run0Rows.map Grid.ofRows
private theorem box27031_12_gram471_run0_eq : (box27031_12_gram470_left.bind (run row27031Orientation.signs 30 0x31949180984081438043907298a084a0a480a94092748043907284a042a0a4809274804384a0a470a270427080a370a2847142a0a370a270a430a410)) = box27031_12_gram471_run0 := by decide +kernel

private theorem box27031_12_gram471_run : box27031_12_gram470_left.bind (run row27031Orientation.signs 30 0x31949180984081438043907298a084a0a480a94092748043907284a042a0a4809274804384a0a470a270427080a370a2847142a0a370a270a430a410) = box27031_12_gram471_run0 :=
  box27031_12_gram471_run0_eq

def box27031_12_gram471 : Tree 12 := .close 30 0x31949180984081438043907298a084a0a480a94092748043907284a042a0a4809274804384a0a470a270427080a370a2847142a0a370a270a430a410
private theorem box27031_12_gram471_checked : box27031_12_gram471.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram470_left = true :=
  Tree.checkToFrom_close_eq box27031_12_gram471_run (by decide +kernel)

private def box27031_12_gram472_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram470_right.bind (run row27031Orientation.signs 32 0x109491439072928193419041918098409143804390729341903198a084a092a082a0a48091438043917290729341903184a0a9749274914380439172934184a021a0a180914380439172934184a021a0a970a470a2704270a140714092749174804370a29172907284a021a0a470a2704270a1409274807370a28471a470a27042707340714070a242a0a270a430))).map Grid.toRows)
private def box27031_12_gram472_run0 : Option (Grid 12) := box27031_12_gram472_run0Rows.map Grid.ofRows
private theorem box27031_12_gram472_run0_eq : (box27031_12_gram470_right.bind (run row27031Orientation.signs 32 0x109491439072928193419041918098409143804390729341903198a084a092a082a0a48091438043917290729341903184a0a9749274914380439172934184a021a0a180914380439172934184a021a0a970a470a2704270a140714092749174804370a29172907284a021a0a470a2704270a1409274807370a28471a470a27042707340714070a242a0a270a430)) = box27031_12_gram472_run0 := by decide +kernel

private def box27031_12_gram472_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram472_run0.bind (run row27031Orientation.signs 32 0x109491439072928193419041918098409143804390729341903198a084a092a082a0a48091438043917290729341903184a0a9749274914380439172934184a021a0a180914380439172934184a0))).map Grid.toRows)
private def box27031_12_gram472_run32 : Option (Grid 12) := box27031_12_gram472_run32Rows.map Grid.ofRows
private theorem box27031_12_gram472_run32_eq : (box27031_12_gram472_run0.bind (run row27031Orientation.signs 32 0x109491439072928193419041918098409143804390729341903198a084a092a082a0a48091438043917290729341903184a0a9749274914380439172934184a021a0a180914380439172934184a0)) = box27031_12_gram472_run32 := by decide +kernel

private def box27031_12_gram472_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram472_run32.bind (run row27031Orientation.signs 7 0x1094914390729281934190419180))).map Grid.toRows)
private def box27031_12_gram472_run64 : Option (Grid 12) := box27031_12_gram472_run64Rows.map Grid.ofRows
private theorem box27031_12_gram472_run64_eq : (box27031_12_gram472_run32.bind (run row27031Orientation.signs 7 0x1094914390729281934190419180)) = box27031_12_gram472_run64 := by decide +kernel

private theorem box27031_12_gram472_run : box27031_12_gram470_right.bind (run row27031Orientation.signs 71 0x109491439072928193419041918098409143804390729341903198a084a092a082a0a48091438043917290729341903184a0a9749274914380439172934184a021a0a180914380439172934184a021a0a970a470a2704270a140714092749174804370a29172907284a021a0a470a2704270a1409274807370a28471a470a27042707340714070a242a0a270a430) = box27031_12_gram472_run64 :=
  run_from_eq row27031Orientation.signs 32 39 0x109491439072928193419041918098409143804390729341903198a084a092a082a0a48091438043917290729341903184a0a9749274914380439172934184a021a0a180914380439172934184a021a0a970a470a2704270a140714092749174804370a29172907284a021a0a470a2704270a1409274807370a28471a470a27042707340714070a242a0a270a430 box27031_12_gram472_run0_eq (run_from_eq row27031Orientation.signs 32 7 0x109491439072928193419041918098409143804390729341903198a084a092a082a0a48091438043917290729341903184a0a9749274914380439172934184a021a0a180914380439172934184a0 box27031_12_gram472_run32_eq (box27031_12_gram472_run64_eq))

def box27031_12_gram472 : Tree 12 := .close 71 0x109491439072928193419041918098409143804390729341903198a084a092a082a0a48091438043917290729341903184a0a9749274914380439172934184a021a0a180914380439172934184a021a0a970a470a2704270a140714092749174804370a29172907284a021a0a470a2704270a1409274807370a28471a470a27042707340714070a242a0a270a430
private theorem box27031_12_gram472_checked : box27031_12_gram472.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram470_right = true :=
  Tree.checkToFrom_close_eq box27031_12_gram472_run (by decide +kernel)

def box27031_12_gram470 : Tree 12 := .split 8 0x42303270734090747341714071307320 0 10 (1459170556510) box27031_12_gram471 box27031_12_gram472
private theorem box27031_12_gram470_checked : box27031_12_gram470.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram468_right = true :=
  Tree.checkToFrom_split_eq box27031_12_gram470_run box27031_12_gram470_left_eq box27031_12_gram470_right_eq box27031_12_gram471_checked box27031_12_gram472_checked

def box27031_12_gram468 : Tree 12 := .split 1 0x4297 0 7 (124440114285014) box27031_12_gram469 box27031_12_gram470
private theorem box27031_12_gram468_checked : box27031_12_gram468.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram454_right = true :=
  Tree.checkToFrom_split_eq box27031_12_gram468_run box27031_12_gram468_left_eq box27031_12_gram468_right_eq box27031_12_gram469_checked box27031_12_gram470_checked

def box27031_12_gram454 : Tree 12 := .split 8 0x70a2a270734070a273a0a430a410a310 4 7 (-72088758595504) box27031_12_gram455 box27031_12_gram468
private theorem box27031_12_gram454_checked : box27031_12_gram454.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram453_left = true :=
  Tree.checkToFrom_split_eq box27031_12_gram454_run box27031_12_gram454_left_eq box27031_12_gram454_right_eq box27031_12_gram455_checked box27031_12_gram468_checked

private def box27031_12_gram473_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram453_right.bind (run row27031Orientation.signs 9 0x42317130421032107340213070a273a032a0))).map Grid.toRows)
private def box27031_12_gram473_run0 : Option (Grid 12) := box27031_12_gram473_run0Rows.map Grid.ofRows
private theorem box27031_12_gram473_run0_eq : (box27031_12_gram453_right.bind (run row27031Orientation.signs 9 0x42317130421032107340213070a273a032a0)) = box27031_12_gram473_run0 := by decide +kernel

private theorem box27031_12_gram473_run : box27031_12_gram453_right.bind (run row27031Orientation.signs 9 0x42317130421032107340213070a273a032a0) = box27031_12_gram473_run0 :=
  box27031_12_gram473_run0_eq

private def box27031_12_gram473_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram473_run0 0 0 4 7 (-72088758595504) false).map Grid.toRows)
private def box27031_12_gram473_left : Option (Grid 12) := box27031_12_gram473_leftRows.map Grid.ofRows
private theorem box27031_12_gram473_left_eq : splitChild? row27031Orientation.signs box27031_12_gram473_run0 0 0 4 7 (-72088758595504) false = box27031_12_gram473_left := by decide +kernel

private def box27031_12_gram473_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram473_run0 0 0 4 7 (-72088758595504) true).map Grid.toRows)
private def box27031_12_gram473_right : Option (Grid 12) := box27031_12_gram473_rightRows.map Grid.ofRows
private theorem box27031_12_gram473_right_eq : splitChild? row27031Orientation.signs box27031_12_gram473_run0 0 0 4 7 (-72088758595504) true = box27031_12_gram473_right := by decide +kernel

private theorem box27031_12_gram474_run : box27031_12_gram473_left.bind (run row27031Orientation.signs 0 0x0) = box27031_12_gram473_left :=
  run_from_zero row27031Orientation.signs 0 box27031_12_gram473_left

private def box27031_12_gram474_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram473_left 0 0 0 10 (48136886219876) false).map Grid.toRows)
private def box27031_12_gram474_left : Option (Grid 12) := box27031_12_gram474_leftRows.map Grid.ofRows
private theorem box27031_12_gram474_left_eq : splitChild? row27031Orientation.signs box27031_12_gram473_left 0 0 0 10 (48136886219876) false = box27031_12_gram474_left := by decide +kernel

private def box27031_12_gram474_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram473_left 0 0 0 10 (48136886219876) true).map Grid.toRows)
private def box27031_12_gram474_right : Option (Grid 12) := box27031_12_gram474_rightRows.map Grid.ofRows
private theorem box27031_12_gram474_right_eq : splitChild? row27031Orientation.signs box27031_12_gram473_left 0 0 0 10 (48136886219876) true = box27031_12_gram474_right := by decide +kernel

private def box27031_12_gram475_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram474_left.bind (run row27031Orientation.signs 5 0x70a2a27070a2a270a430))).map Grid.toRows)
private def box27031_12_gram475_run0 : Option (Grid 12) := box27031_12_gram475_run0Rows.map Grid.ofRows
private theorem box27031_12_gram475_run0_eq : (box27031_12_gram474_left.bind (run row27031Orientation.signs 5 0x70a2a27070a2a270a430)) = box27031_12_gram475_run0 := by decide +kernel

private theorem box27031_12_gram475_run : box27031_12_gram474_left.bind (run row27031Orientation.signs 5 0x70a2a27070a2a270a430) = box27031_12_gram475_run0 :=
  box27031_12_gram475_run0_eq

private def box27031_12_gram475_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram475_run0 0 0 4 7 (-94839057151027) false).map Grid.toRows)
private def box27031_12_gram475_left : Option (Grid 12) := box27031_12_gram475_leftRows.map Grid.ofRows
private theorem box27031_12_gram475_left_eq : splitChild? row27031Orientation.signs box27031_12_gram475_run0 0 0 4 7 (-94839057151027) false = box27031_12_gram475_left := by decide +kernel

private def box27031_12_gram475_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram475_run0 0 0 4 7 (-94839057151027) true).map Grid.toRows)
private def box27031_12_gram475_right : Option (Grid 12) := box27031_12_gram475_rightRows.map Grid.ofRows
private theorem box27031_12_gram475_right_eq : splitChild? row27031Orientation.signs box27031_12_gram475_run0 0 0 4 7 (-94839057151027) true = box27031_12_gram475_right := by decide +kernel

private def box27031_12_gram476_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram475_left.bind (run row27031Orientation.signs 6 0x7420429792a7a974a4704270))).map Grid.toRows)
private def box27031_12_gram476_run0 : Option (Grid 12) := box27031_12_gram476_run0Rows.map Grid.ofRows
private theorem box27031_12_gram476_run0_eq : (box27031_12_gram475_left.bind (run row27031Orientation.signs 6 0x7420429792a7a974a4704270)) = box27031_12_gram476_run0 := by decide +kernel

private theorem box27031_12_gram476_run : box27031_12_gram475_left.bind (run row27031Orientation.signs 6 0x7420429792a7a974a4704270) = box27031_12_gram476_run0 :=
  box27031_12_gram476_run0_eq

def box27031_12_gram476 : Tree 12 := .close 6 0x7420429792a7a974a4704270
private theorem box27031_12_gram476_checked : box27031_12_gram476.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram475_left = true :=
  Tree.checkToFrom_close_eq box27031_12_gram476_run (by decide +kernel)

private def box27031_12_gram477_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram475_right.bind (run row27031Orientation.signs 4 0x7420429792744270))).map Grid.toRows)
private def box27031_12_gram477_run0 : Option (Grid 12) := box27031_12_gram477_run0Rows.map Grid.ofRows
private theorem box27031_12_gram477_run0_eq : (box27031_12_gram475_right.bind (run row27031Orientation.signs 4 0x7420429792744270)) = box27031_12_gram477_run0 := by decide +kernel

private theorem box27031_12_gram477_run : box27031_12_gram475_right.bind (run row27031Orientation.signs 4 0x7420429792744270) = box27031_12_gram477_run0 :=
  box27031_12_gram477_run0_eq

def box27031_12_gram477 : Tree 12 := .close 4 0x7420429792744270
private theorem box27031_12_gram477_checked : box27031_12_gram477.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram475_right = true :=
  Tree.checkToFrom_close_eq box27031_12_gram477_run (by decide +kernel)

def box27031_12_gram475 : Tree 12 := .split 5 0x70a2a27070a2a270a430 4 7 (-94839057151027) box27031_12_gram476 box27031_12_gram477
private theorem box27031_12_gram475_checked : box27031_12_gram475.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram474_left = true :=
  Tree.checkToFrom_split_eq box27031_12_gram475_run box27031_12_gram475_left_eq box27031_12_gram475_right_eq box27031_12_gram476_checked box27031_12_gram477_checked

private def box27031_12_gram478_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram474_right.bind (run row27031Orientation.signs 16 0x429792a7a270a97470a2a470a27070a2a27070a2a27070a2a27070a2a270a430))).map Grid.toRows)
private def box27031_12_gram478_run0 : Option (Grid 12) := box27031_12_gram478_run0Rows.map Grid.ofRows
private theorem box27031_12_gram478_run0_eq : (box27031_12_gram474_right.bind (run row27031Orientation.signs 16 0x429792a7a270a97470a2a470a27070a2a27070a2a27070a2a27070a2a270a430)) = box27031_12_gram478_run0 := by decide +kernel

private theorem box27031_12_gram478_run : box27031_12_gram474_right.bind (run row27031Orientation.signs 16 0x429792a7a270a97470a2a470a27070a2a27070a2a27070a2a27070a2a270a430) = box27031_12_gram478_run0 :=
  box27031_12_gram478_run0_eq

private def box27031_12_gram478_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram478_run0 0 0 4 7 (-94839057151027) false).map Grid.toRows)
private def box27031_12_gram478_left : Option (Grid 12) := box27031_12_gram478_leftRows.map Grid.ofRows
private theorem box27031_12_gram478_left_eq : splitChild? row27031Orientation.signs box27031_12_gram478_run0 0 0 4 7 (-94839057151027) false = box27031_12_gram478_left := by decide +kernel

private def box27031_12_gram478_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram478_run0 0 0 4 7 (-94839057151027) true).map Grid.toRows)
private def box27031_12_gram478_right : Option (Grid 12) := box27031_12_gram478_rightRows.map Grid.ofRows
private theorem box27031_12_gram478_right_eq : splitChild? row27031Orientation.signs box27031_12_gram478_run0 0 0 4 7 (-94839057151027) true = box27031_12_gram478_right := by decide +kernel

private def box27031_12_gram479_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram478_left.bind (run row27031Orientation.signs 6 0x429792a4a9749274a4704270))).map Grid.toRows)
private def box27031_12_gram479_run0 : Option (Grid 12) := box27031_12_gram479_run0Rows.map Grid.ofRows
private theorem box27031_12_gram479_run0_eq : (box27031_12_gram478_left.bind (run row27031Orientation.signs 6 0x429792a4a9749274a4704270)) = box27031_12_gram479_run0 := by decide +kernel

private theorem box27031_12_gram479_run : box27031_12_gram478_left.bind (run row27031Orientation.signs 6 0x429792a4a9749274a4704270) = box27031_12_gram479_run0 :=
  box27031_12_gram479_run0_eq

def box27031_12_gram479 : Tree 12 := .close 6 0x429792a4a9749274a4704270
private theorem box27031_12_gram479_checked : box27031_12_gram479.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram478_left = true :=
  Tree.checkToFrom_close_eq box27031_12_gram479_run (by decide +kernel)

private def box27031_12_gram480_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram478_right.bind (run row27031Orientation.signs 4 0x7420429792744270))).map Grid.toRows)
private def box27031_12_gram480_run0 : Option (Grid 12) := box27031_12_gram480_run0Rows.map Grid.ofRows
private theorem box27031_12_gram480_run0_eq : (box27031_12_gram478_right.bind (run row27031Orientation.signs 4 0x7420429792744270)) = box27031_12_gram480_run0 := by decide +kernel

private theorem box27031_12_gram480_run : box27031_12_gram478_right.bind (run row27031Orientation.signs 4 0x7420429792744270) = box27031_12_gram480_run0 :=
  box27031_12_gram480_run0_eq

def box27031_12_gram480 : Tree 12 := .close 4 0x7420429792744270
private theorem box27031_12_gram480_checked : box27031_12_gram480.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram478_right = true :=
  Tree.checkToFrom_close_eq box27031_12_gram480_run (by decide +kernel)

def box27031_12_gram478 : Tree 12 := .split 16 0x429792a7a270a97470a2a470a27070a2a27070a2a27070a2a27070a2a270a430 4 7 (-94839057151027) box27031_12_gram479 box27031_12_gram480
private theorem box27031_12_gram478_checked : box27031_12_gram478.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram474_right = true :=
  Tree.checkToFrom_split_eq box27031_12_gram478_run box27031_12_gram478_left_eq box27031_12_gram478_right_eq box27031_12_gram479_checked box27031_12_gram480_checked

def box27031_12_gram474 : Tree 12 := .split 0 0x0 0 10 (48136886219876) box27031_12_gram475 box27031_12_gram478
private theorem box27031_12_gram474_checked : box27031_12_gram474.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram473_left = true :=
  Tree.checkToFrom_split_eq box27031_12_gram474_run box27031_12_gram474_left_eq box27031_12_gram474_right_eq box27031_12_gram475_checked box27031_12_gram478_checked

private theorem box27031_12_gram481_run : box27031_12_gram473_right.bind (run row27031Orientation.signs 0 0x0) = box27031_12_gram473_right :=
  run_from_zero row27031Orientation.signs 0 box27031_12_gram473_right

private def box27031_12_gram481_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram473_right 0 0 0 10 (48136886219876) false).map Grid.toRows)
private def box27031_12_gram481_left : Option (Grid 12) := box27031_12_gram481_leftRows.map Grid.ofRows
private theorem box27031_12_gram481_left_eq : splitChild? row27031Orientation.signs box27031_12_gram473_right 0 0 0 10 (48136886219876) false = box27031_12_gram481_left := by decide +kernel

private def box27031_12_gram481_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram473_right 0 0 0 10 (48136886219876) true).map Grid.toRows)
private def box27031_12_gram481_right : Option (Grid 12) := box27031_12_gram481_rightRows.map Grid.ofRows
private theorem box27031_12_gram481_right_eq : splitChild? row27031Orientation.signs box27031_12_gram473_right 0 0 0 10 (48136886219876) true = box27031_12_gram481_right := by decide +kernel

private def box27031_12_gram482_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram481_left.bind (run row27031Orientation.signs 4 0x70a2a27070a2a270))).map Grid.toRows)
private def box27031_12_gram482_run0 : Option (Grid 12) := box27031_12_gram482_run0Rows.map Grid.ofRows
private theorem box27031_12_gram482_run0_eq : (box27031_12_gram481_left.bind (run row27031Orientation.signs 4 0x70a2a27070a2a270)) = box27031_12_gram482_run0 := by decide +kernel

private theorem box27031_12_gram482_run : box27031_12_gram481_left.bind (run row27031Orientation.signs 4 0x70a2a27070a2a270) = box27031_12_gram482_run0 :=
  box27031_12_gram482_run0_eq

private def box27031_12_gram482_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram482_run0 0 0 4 7 (-49338460039981) false).map Grid.toRows)
private def box27031_12_gram482_left : Option (Grid 12) := box27031_12_gram482_leftRows.map Grid.ofRows
private theorem box27031_12_gram482_left_eq : splitChild? row27031Orientation.signs box27031_12_gram482_run0 0 0 4 7 (-49338460039981) false = box27031_12_gram482_left := by decide +kernel

private def box27031_12_gram482_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram482_run0 0 0 4 7 (-49338460039981) true).map Grid.toRows)
private def box27031_12_gram482_right : Option (Grid 12) := box27031_12_gram482_rightRows.map Grid.ofRows
private theorem box27031_12_gram482_right_eq : splitChild? row27031Orientation.signs box27031_12_gram482_run0 0 0 4 7 (-49338460039981) true = box27031_12_gram482_right := by decide +kernel

private def box27031_12_gram483_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram482_left.bind (run row27031Orientation.signs 4 0x7420429792744270))).map Grid.toRows)
private def box27031_12_gram483_run0 : Option (Grid 12) := box27031_12_gram483_run0Rows.map Grid.ofRows
private theorem box27031_12_gram483_run0_eq : (box27031_12_gram482_left.bind (run row27031Orientation.signs 4 0x7420429792744270)) = box27031_12_gram483_run0 := by decide +kernel

private theorem box27031_12_gram483_run : box27031_12_gram482_left.bind (run row27031Orientation.signs 4 0x7420429792744270) = box27031_12_gram483_run0 :=
  box27031_12_gram483_run0_eq

def box27031_12_gram483 : Tree 12 := .close 4 0x7420429792744270
private theorem box27031_12_gram483_checked : box27031_12_gram483.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram482_left = true :=
  Tree.checkToFrom_close_eq box27031_12_gram483_run (by decide +kernel)

private def box27031_12_gram484_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram482_right.bind (run row27031Orientation.signs 16 0x9041914091439072934190419031927491439072934142979274917442707140))).map Grid.toRows)
private def box27031_12_gram484_run0 : Option (Grid 12) := box27031_12_gram484_run0Rows.map Grid.ofRows
private theorem box27031_12_gram484_run0_eq : (box27031_12_gram482_right.bind (run row27031Orientation.signs 16 0x9041914091439072934190419031927491439072934142979274917442707140)) = box27031_12_gram484_run0 := by decide +kernel

private theorem box27031_12_gram484_run : box27031_12_gram482_right.bind (run row27031Orientation.signs 16 0x9041914091439072934190419031927491439072934142979274917442707140) = box27031_12_gram484_run0 :=
  box27031_12_gram484_run0_eq

def box27031_12_gram484 : Tree 12 := .close 16 0x9041914091439072934190419031927491439072934142979274917442707140
private theorem box27031_12_gram484_checked : box27031_12_gram484.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram482_right = true :=
  Tree.checkToFrom_close_eq box27031_12_gram484_run (by decide +kernel)

def box27031_12_gram482 : Tree 12 := .split 4 0x70a2a27070a2a270 4 7 (-49338460039981) box27031_12_gram483 box27031_12_gram484
private theorem box27031_12_gram482_checked : box27031_12_gram482.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram481_left = true :=
  Tree.checkToFrom_split_eq box27031_12_gram482_run box27031_12_gram482_left_eq box27031_12_gram482_right_eq box27031_12_gram483_checked box27031_12_gram484_checked

private def box27031_12_gram485_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram481_right.bind (run row27031Orientation.signs 32 0x9174914370a29341a270327073407140213032109174914370a29341a270327073407140213032109174914370a29341a270327073407140213032109174914370a29341a270714021303210914370a29341a2709174914370a29341a270714021309174914370a2a2707140937470a2a270734070a232a0a270))).map Grid.toRows)
private def box27031_12_gram485_run0 : Option (Grid 12) := box27031_12_gram485_run0Rows.map Grid.ofRows
private theorem box27031_12_gram485_run0_eq : (box27031_12_gram481_right.bind (run row27031Orientation.signs 32 0x9174914370a29341a270327073407140213032109174914370a29341a270327073407140213032109174914370a29341a270327073407140213032109174914370a29341a270714021303210914370a29341a2709174914370a29341a270714021309174914370a2a2707140937470a2a270734070a232a0a270)) = box27031_12_gram485_run0 := by decide +kernel

private def box27031_12_gram485_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram485_run0.bind (run row27031Orientation.signs 29 0x9174914370a29341a270327073407140213032109174914370a29341a270327073407140213032109174914370a29341a2703270734071402130))).map Grid.toRows)
private def box27031_12_gram485_run32 : Option (Grid 12) := box27031_12_gram485_run32Rows.map Grid.ofRows
private theorem box27031_12_gram485_run32_eq : (box27031_12_gram485_run0.bind (run row27031Orientation.signs 29 0x9174914370a29341a270327073407140213032109174914370a29341a270327073407140213032109174914370a29341a2703270734071402130)) = box27031_12_gram485_run32 := by decide +kernel

private theorem box27031_12_gram485_run : box27031_12_gram481_right.bind (run row27031Orientation.signs 61 0x9174914370a29341a270327073407140213032109174914370a29341a270327073407140213032109174914370a29341a270327073407140213032109174914370a29341a270714021303210914370a29341a2709174914370a29341a270714021309174914370a2a2707140937470a2a270734070a232a0a270) = box27031_12_gram485_run32 :=
  run_from_eq row27031Orientation.signs 32 29 0x9174914370a29341a270327073407140213032109174914370a29341a270327073407140213032109174914370a29341a270327073407140213032109174914370a29341a270714021303210914370a29341a2709174914370a29341a270714021309174914370a2a2707140937470a2a270734070a232a0a270 box27031_12_gram485_run0_eq (box27031_12_gram485_run32_eq)

private def box27031_12_gram485_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram485_run32 0 0 4 7 (-49338460039981) false).map Grid.toRows)
private def box27031_12_gram485_left : Option (Grid 12) := box27031_12_gram485_leftRows.map Grid.ofRows
private theorem box27031_12_gram485_left_eq : splitChild? row27031Orientation.signs box27031_12_gram485_run32 0 0 4 7 (-49338460039981) false = box27031_12_gram485_left := by decide +kernel

private def box27031_12_gram485_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram485_run32 0 0 4 7 (-49338460039981) true).map Grid.toRows)
private def box27031_12_gram485_right : Option (Grid 12) := box27031_12_gram485_rightRows.map Grid.ofRows
private theorem box27031_12_gram485_right_eq : splitChild? row27031Orientation.signs box27031_12_gram485_run32 0 0 4 7 (-49338460039981) true = box27031_12_gram485_right := by decide +kernel

private def box27031_12_gram486_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram485_left.bind (run row27031Orientation.signs 4 0x7420429792744270))).map Grid.toRows)
private def box27031_12_gram486_run0 : Option (Grid 12) := box27031_12_gram486_run0Rows.map Grid.ofRows
private theorem box27031_12_gram486_run0_eq : (box27031_12_gram485_left.bind (run row27031Orientation.signs 4 0x7420429792744270)) = box27031_12_gram486_run0 := by decide +kernel

private theorem box27031_12_gram486_run : box27031_12_gram485_left.bind (run row27031Orientation.signs 4 0x7420429792744270) = box27031_12_gram486_run0 :=
  box27031_12_gram486_run0_eq

def box27031_12_gram486 : Tree 12 := .close 4 0x7420429792744270
private theorem box27031_12_gram486_checked : box27031_12_gram486.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram485_left = true :=
  Tree.checkToFrom_close_eq box27031_12_gram486_run (by decide +kernel)

private def box27031_12_gram487_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram485_right.bind (run row27031Orientation.signs 32 0x10949143917293419041714021303210914370a2917290729341a27032707340714021303210927491749074914370a29341a270427032707340714021303210))).map Grid.toRows)
private def box27031_12_gram487_run0 : Option (Grid 12) := box27031_12_gram487_run0Rows.map Grid.ofRows
private theorem box27031_12_gram487_run0_eq : (box27031_12_gram485_right.bind (run row27031Orientation.signs 32 0x10949143917293419041714021303210914370a2917290729341a27032707340714021303210927491749074914370a29341a270427032707340714021303210)) = box27031_12_gram487_run0 := by decide +kernel

private theorem box27031_12_gram487_run : box27031_12_gram485_right.bind (run row27031Orientation.signs 32 0x10949143917293419041714021303210914370a2917290729341a27032707340714021303210927491749074914370a29341a270427032707340714021303210) = box27031_12_gram487_run0 :=
  box27031_12_gram487_run0_eq

def box27031_12_gram487 : Tree 12 := .close 32 0x10949143917293419041714021303210914370a2917290729341a27032707340714021303210927491749074914370a29341a270427032707340714021303210
private theorem box27031_12_gram487_checked : box27031_12_gram487.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram485_right = true :=
  Tree.checkToFrom_close_eq box27031_12_gram487_run (by decide +kernel)

def box27031_12_gram485 : Tree 12 := .split 61 0x9174914370a29341a270327073407140213032109174914370a29341a270327073407140213032109174914370a29341a270327073407140213032109174914370a29341a270714021303210914370a29341a2709174914370a29341a270714021309174914370a2a2707140937470a2a270734070a232a0a270 4 7 (-49338460039981) box27031_12_gram486 box27031_12_gram487
private theorem box27031_12_gram485_checked : box27031_12_gram485.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram481_right = true :=
  Tree.checkToFrom_split_eq box27031_12_gram485_run box27031_12_gram485_left_eq box27031_12_gram485_right_eq box27031_12_gram486_checked box27031_12_gram487_checked

def box27031_12_gram481 : Tree 12 := .split 0 0x0 0 10 (48136886219876) box27031_12_gram482 box27031_12_gram485
private theorem box27031_12_gram481_checked : box27031_12_gram481.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram473_right = true :=
  Tree.checkToFrom_split_eq box27031_12_gram481_run box27031_12_gram481_left_eq box27031_12_gram481_right_eq box27031_12_gram482_checked box27031_12_gram485_checked

def box27031_12_gram473 : Tree 12 := .split 9 0x42317130421032107340213070a273a032a0 4 7 (-72088758595504) box27031_12_gram474 box27031_12_gram481
private theorem box27031_12_gram473_checked : box27031_12_gram473.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram453_right = true :=
  Tree.checkToFrom_split_eq box27031_12_gram473_run box27031_12_gram473_left_eq box27031_12_gram473_right_eq box27031_12_gram474_checked box27031_12_gram481_checked

def box27031_12_gram453 : Tree 12 := .split 0 0x0 0 10 (24798028388193) box27031_12_gram454 box27031_12_gram473
private theorem box27031_12_gram453_checked : box27031_12_gram453.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram431_right = true :=
  Tree.checkToFrom_split_eq box27031_12_gram453_run box27031_12_gram453_left_eq box27031_12_gram453_right_eq box27031_12_gram454_checked box27031_12_gram473_checked

def box27031_12_gram431 : Tree 12 := .split 0 0x0 0 7 (92208447701781) box27031_12_gram432 box27031_12_gram453
theorem box27031_12_gram431_checked : box27031_12_gram431.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram347_right = true :=
  Tree.checkToFrom_split_eq box27031_12_gram431_run box27031_12_gram431_left_eq box27031_12_gram431_right_eq box27031_12_gram432_checked box27031_12_gram453_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
