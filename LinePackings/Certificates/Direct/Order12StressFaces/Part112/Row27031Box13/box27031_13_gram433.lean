module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box13.Bounds

/-! # Gram checks for row 27031 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27031_13_gram433_run : box27031_13_gram353_right.bind (run row27031Orientation.signs 0 0x0) = box27031_13_gram353_right :=
  run_from_zero row27031Orientation.signs 0 box27031_13_gram353_right

private def box27031_13_gram433_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram353_right 0 0 0 7 (92995676166671) false).map Grid.toRows)
private def box27031_13_gram433_left : Option (Grid 12) := box27031_13_gram433_leftRows.map Grid.ofRows
private theorem box27031_13_gram433_left_eq : splitChild? row27031Orientation.signs box27031_13_gram353_right 0 0 0 7 (92995676166671) false = box27031_13_gram433_left := by decide +kernel

private def box27031_13_gram433_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram353_right 0 0 0 7 (92995676166671) true).map Grid.toRows)
private def box27031_13_gram433_right : Option (Grid 12) := box27031_13_gram433_rightRows.map Grid.ofRows
private theorem box27031_13_gram433_right_eq : splitChild? row27031Orientation.signs box27031_13_gram353_right 0 0 0 7 (92995676166671) true = box27031_13_gram433_right := by decide +kernel

private theorem box27031_13_gram434_run : box27031_13_gram433_left.bind (run row27031Orientation.signs 0 0x0) = box27031_13_gram433_left :=
  run_from_zero row27031Orientation.signs 0 box27031_13_gram433_left

private def box27031_13_gram434_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram433_left 0 0 0 10 (23888773838124) false).map Grid.toRows)
private def box27031_13_gram434_left : Option (Grid 12) := box27031_13_gram434_leftRows.map Grid.ofRows
private theorem box27031_13_gram434_left_eq : splitChild? row27031Orientation.signs box27031_13_gram433_left 0 0 0 10 (23888773838124) false = box27031_13_gram434_left := by decide +kernel

private def box27031_13_gram434_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram433_left 0 0 0 10 (23888773838124) true).map Grid.toRows)
private def box27031_13_gram434_right : Option (Grid 12) := box27031_13_gram434_rightRows.map Grid.ofRows
private theorem box27031_13_gram434_right_eq : splitChild? row27031Orientation.signs box27031_13_gram433_left 0 0 0 10 (23888773838124) true = box27031_13_gram434_right := by decide +kernel

private def box27031_13_gram435_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram434_left.bind (run row27031Orientation.signs 3 0xa430a410a310))).map Grid.toRows)
private def box27031_13_gram435_run0 : Option (Grid 12) := box27031_13_gram435_run0Rows.map Grid.ofRows
private theorem box27031_13_gram435_run0_eq : (box27031_13_gram434_left.bind (run row27031Orientation.signs 3 0xa430a410a310)) = box27031_13_gram435_run0 := by decide +kernel

private theorem box27031_13_gram435_run : box27031_13_gram434_left.bind (run row27031Orientation.signs 3 0xa430a410a310) = box27031_13_gram435_run0 :=
  box27031_13_gram435_run0_eq

private def box27031_13_gram435_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram435_run0 0 0 4 7 (-73001715535640) false).map Grid.toRows)
private def box27031_13_gram435_left : Option (Grid 12) := box27031_13_gram435_leftRows.map Grid.ofRows
private theorem box27031_13_gram435_left_eq : splitChild? row27031Orientation.signs box27031_13_gram435_run0 0 0 4 7 (-73001715535640) false = box27031_13_gram435_left := by decide +kernel

private def box27031_13_gram435_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram435_run0 0 0 4 7 (-73001715535640) true).map Grid.toRows)
private def box27031_13_gram435_right : Option (Grid 12) := box27031_13_gram435_rightRows.map Grid.ofRows
private theorem box27031_13_gram435_right_eq : splitChild? row27031Orientation.signs box27031_13_gram435_run0 0 0 4 7 (-73001715535640) true = box27031_13_gram435_right := by decide +kernel

private def box27031_13_gram436_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram435_left.bind (run row27031Orientation.signs 12 0x734187a071407130213080a373a032a0a340a497a4707340))).map Grid.toRows)
private def box27031_13_gram436_run0 : Option (Grid 12) := box27031_13_gram436_run0Rows.map Grid.ofRows
private theorem box27031_13_gram436_run0_eq : (box27031_13_gram435_left.bind (run row27031Orientation.signs 12 0x734187a071407130213080a373a032a0a340a497a4707340)) = box27031_13_gram436_run0 := by decide +kernel

private theorem box27031_13_gram436_run : box27031_13_gram435_left.bind (run row27031Orientation.signs 12 0x734187a071407130213080a373a032a0a340a497a4707340) = box27031_13_gram436_run0 :=
  box27031_13_gram436_run0_eq

private def box27031_13_gram436_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram436_run0 0 0 0 7 (60338984134499) false).map Grid.toRows)
private def box27031_13_gram436_left : Option (Grid 12) := box27031_13_gram436_leftRows.map Grid.ofRows
private theorem box27031_13_gram436_left_eq : splitChild? row27031Orientation.signs box27031_13_gram436_run0 0 0 0 7 (60338984134499) false = box27031_13_gram436_left := by decide +kernel

private def box27031_13_gram436_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram436_run0 0 0 0 7 (60338984134499) true).map Grid.toRows)
private def box27031_13_gram436_right : Option (Grid 12) := box27031_13_gram436_rightRows.map Grid.ofRows
private theorem box27031_13_gram436_right_eq : splitChild? row27031Orientation.signs box27031_13_gram436_run0 0 0 0 7 (60338984134499) true = box27031_13_gram436_right := by decide +kernel

private def box27031_13_gram437_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram436_left.bind (run row27031Orientation.signs 32 0x429792a4a974a27492a1423174a0a480a1808470a240423021303210a974804387a084a0a480a140213091748073423187a042a0a4708470a27042703270734071403210))).map Grid.toRows)
private def box27031_13_gram437_run0 : Option (Grid 12) := box27031_13_gram437_run0Rows.map Grid.ofRows
private theorem box27031_13_gram437_run0_eq : (box27031_13_gram436_left.bind (run row27031Orientation.signs 32 0x429792a4a974a27492a1423174a0a480a1808470a240423021303210a974804387a084a0a480a140213091748073423187a042a0a4708470a27042703270734071403210)) = box27031_13_gram437_run0 := by decide +kernel

private def box27031_13_gram437_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram437_run0.bind (run row27031Orientation.signs 2 0x429792a4))).map Grid.toRows)
private def box27031_13_gram437_run32 : Option (Grid 12) := box27031_13_gram437_run32Rows.map Grid.ofRows
private theorem box27031_13_gram437_run32_eq : (box27031_13_gram437_run0.bind (run row27031Orientation.signs 2 0x429792a4)) = box27031_13_gram437_run32 := by decide +kernel

private theorem box27031_13_gram437_run : box27031_13_gram436_left.bind (run row27031Orientation.signs 34 0x429792a4a974a27492a1423174a0a480a1808470a240423021303210a974804387a084a0a480a140213091748073423187a042a0a4708470a27042703270734071403210) = box27031_13_gram437_run32 :=
  run_from_eq row27031Orientation.signs 32 2 0x429792a4a974a27492a1423174a0a480a1808470a240423021303210a974804387a084a0a480a140213091748073423187a042a0a4708470a27042703270734071403210 box27031_13_gram437_run0_eq (box27031_13_gram437_run32_eq)

def box27031_13_gram437 : Tree 12 := .close 34 0x429792a4a974a27492a1423174a0a480a1808470a240423021303210a974804387a084a0a480a140213091748073423187a042a0a4708470a27042703270734071403210
private theorem box27031_13_gram437_checked : box27031_13_gram437.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram436_left = true :=
  Tree.checkToFrom_close_eq box27031_13_gram437_run (by decide +kernel)

private def box27031_13_gram438_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram436_right.bind (run row27031Orientation.signs 32 0xa970a94090a7a49790a4a97474a0a940a497a9409072a48092a790a7a974804384a0a480804384a0a480804384a0a480804384a0a480804384a08073a2707340))).map Grid.toRows)
private def box27031_13_gram438_run0 : Option (Grid 12) := box27031_13_gram438_run0Rows.map Grid.ofRows
private theorem box27031_13_gram438_run0_eq : (box27031_13_gram436_right.bind (run row27031Orientation.signs 32 0xa970a94090a7a49790a4a97474a0a940a497a9409072a48092a790a7a974804384a0a480804384a0a480804384a0a480804384a0a480804384a08073a2707340)) = box27031_13_gram438_run0 := by decide +kernel

private theorem box27031_13_gram438_run : box27031_13_gram436_right.bind (run row27031Orientation.signs 32 0xa970a94090a7a49790a4a97474a0a940a497a9409072a48092a790a7a974804384a0a480804384a0a480804384a0a480804384a0a480804384a08073a2707340) = box27031_13_gram438_run0 :=
  box27031_13_gram438_run0_eq

def box27031_13_gram438 : Tree 12 := .close 32 0xa970a94090a7a49790a4a97474a0a940a497a9409072a48092a790a7a974804384a0a480804384a0a480804384a0a480804384a0a480804384a08073a2707340
private theorem box27031_13_gram438_checked : box27031_13_gram438.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram436_right = true :=
  Tree.checkToFrom_close_eq box27031_13_gram438_run (by decide +kernel)

def box27031_13_gram436 : Tree 12 := .split 12 0x734187a071407130213080a373a032a0a340a497a4707340 0 7 (60338984134499) box27031_13_gram437 box27031_13_gram438
private theorem box27031_13_gram436_checked : box27031_13_gram436.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram435_left = true :=
  Tree.checkToFrom_split_eq box27031_13_gram436_run box27031_13_gram436_left_eq box27031_13_gram436_right_eq box27031_13_gram437_checked box27031_13_gram438_checked

private def box27031_13_gram439_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram435_right.bind (run row27031Orientation.signs 9 0x40a8a483804384a0847087a080a3a340a470))).map Grid.toRows)
private def box27031_13_gram439_run0 : Option (Grid 12) := box27031_13_gram439_run0Rows.map Grid.ofRows
private theorem box27031_13_gram439_run0_eq : (box27031_13_gram435_right.bind (run row27031Orientation.signs 9 0x40a8a483804384a0847087a080a3a340a470)) = box27031_13_gram439_run0 := by decide +kernel

private theorem box27031_13_gram439_run : box27031_13_gram435_right.bind (run row27031Orientation.signs 9 0x40a8a483804384a0847087a080a3a340a470) = box27031_13_gram439_run0 :=
  box27031_13_gram439_run0_eq

def box27031_13_gram439 : Tree 12 := .close 9 0x40a8a483804384a0847087a080a3a340a470
private theorem box27031_13_gram439_checked : box27031_13_gram439.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram435_right = true :=
  Tree.checkToFrom_close_eq box27031_13_gram439_run (by decide +kernel)

def box27031_13_gram435 : Tree 12 := .split 3 0xa430a410a310 4 7 (-73001715535640) box27031_13_gram436 box27031_13_gram439
private theorem box27031_13_gram435_checked : box27031_13_gram435.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram434_left = true :=
  Tree.checkToFrom_split_eq box27031_13_gram435_run box27031_13_gram435_left_eq box27031_13_gram435_right_eq box27031_13_gram436_checked box27031_13_gram439_checked

private def box27031_13_gram440_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram434_right.bind (run row27031Orientation.signs 5 0x71204210213032a0a430))).map Grid.toRows)
private def box27031_13_gram440_run0 : Option (Grid 12) := box27031_13_gram440_run0Rows.map Grid.ofRows
private theorem box27031_13_gram440_run0_eq : (box27031_13_gram434_right.bind (run row27031Orientation.signs 5 0x71204210213032a0a430)) = box27031_13_gram440_run0 := by decide +kernel

private theorem box27031_13_gram440_run : box27031_13_gram434_right.bind (run row27031Orientation.signs 5 0x71204210213032a0a430) = box27031_13_gram440_run0 :=
  box27031_13_gram440_run0_eq

private def box27031_13_gram440_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram440_run0 0 0 4 7 (-73001715535640) false).map Grid.toRows)
private def box27031_13_gram440_left : Option (Grid 12) := box27031_13_gram440_leftRows.map Grid.ofRows
private theorem box27031_13_gram440_left_eq : splitChild? row27031Orientation.signs box27031_13_gram440_run0 0 0 4 7 (-73001715535640) false = box27031_13_gram440_left := by decide +kernel

private def box27031_13_gram440_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram440_run0 0 0 4 7 (-73001715535640) true).map Grid.toRows)
private def box27031_13_gram440_right : Option (Grid 12) := box27031_13_gram440_rightRows.map Grid.ofRows
private theorem box27031_13_gram440_right_eq : splitChild? row27031Orientation.signs box27031_13_gram440_run0 0 0 4 7 (-73001715535640) true = box27031_13_gram440_right := by decide +kernel

private def box27031_13_gram441_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram440_left.bind (run row27031Orientation.signs 3 0xa49773417140))).map Grid.toRows)
private def box27031_13_gram441_run0 : Option (Grid 12) := box27031_13_gram441_run0Rows.map Grid.ofRows
private theorem box27031_13_gram441_run0_eq : (box27031_13_gram440_left.bind (run row27031Orientation.signs 3 0xa49773417140)) = box27031_13_gram441_run0 := by decide +kernel

private theorem box27031_13_gram441_run : box27031_13_gram440_left.bind (run row27031Orientation.signs 3 0xa49773417140) = box27031_13_gram441_run0 :=
  box27031_13_gram441_run0_eq

private def box27031_13_gram441_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram441_run0 0 0 0 7 (60338984134499) false).map Grid.toRows)
private def box27031_13_gram441_left : Option (Grid 12) := box27031_13_gram441_leftRows.map Grid.ofRows
private theorem box27031_13_gram441_left_eq : splitChild? row27031Orientation.signs box27031_13_gram441_run0 0 0 0 7 (60338984134499) false = box27031_13_gram441_left := by decide +kernel

private def box27031_13_gram441_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram441_run0 0 0 0 7 (60338984134499) true).map Grid.toRows)
private def box27031_13_gram441_right : Option (Grid 12) := box27031_13_gram441_rightRows.map Grid.ofRows
private theorem box27031_13_gram441_right_eq : splitChild? row27031Orientation.signs box27031_13_gram441_run0 0 0 0 7 (60338984134499) true = box27031_13_gram441_right := by decide +kernel

private def box27031_13_gram442_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram441_left.bind (run row27031Orientation.signs 26 0x917454715231423171302130321080a375632130a320732063203210632160212130321021303210a3402130a470327073407140))).map Grid.toRows)
private def box27031_13_gram442_run0 : Option (Grid 12) := box27031_13_gram442_run0Rows.map Grid.ofRows
private theorem box27031_13_gram442_run0_eq : (box27031_13_gram441_left.bind (run row27031Orientation.signs 26 0x917454715231423171302130321080a375632130a320732063203210632160212130321021303210a3402130a470327073407140)) = box27031_13_gram442_run0 := by decide +kernel

private theorem box27031_13_gram442_run : box27031_13_gram441_left.bind (run row27031Orientation.signs 26 0x917454715231423171302130321080a375632130a320732063203210632160212130321021303210a3402130a470327073407140) = box27031_13_gram442_run0 :=
  box27031_13_gram442_run0_eq

private def box27031_13_gram442_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram442_run0 0 0 0 10 (47173649805494) false).map Grid.toRows)
private def box27031_13_gram442_left : Option (Grid 12) := box27031_13_gram442_leftRows.map Grid.ofRows
private theorem box27031_13_gram442_left_eq : splitChild? row27031Orientation.signs box27031_13_gram442_run0 0 0 0 10 (47173649805494) false = box27031_13_gram442_left := by decide +kernel

private def box27031_13_gram442_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram442_run0 0 0 0 10 (47173649805494) true).map Grid.toRows)
private def box27031_13_gram442_right : Option (Grid 12) := box27031_13_gram442_rightRows.map Grid.ofRows
private theorem box27031_13_gram442_right_eq : splitChild? row27031Orientation.signs box27031_13_gram442_run0 0 0 0 10 (47173649805494) true = box27031_13_gram442_right := by decide +kernel

private def box27031_13_gram443_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram442_left.bind (run row27031Orientation.signs 23 0x32403210429792a1a1802130a974807387a0a48032404297807392a187a084a0a240a140a120a974807387a0a470))).map Grid.toRows)
private def box27031_13_gram443_run0 : Option (Grid 12) := box27031_13_gram443_run0Rows.map Grid.ofRows
private theorem box27031_13_gram443_run0_eq : (box27031_13_gram442_left.bind (run row27031Orientation.signs 23 0x32403210429792a1a1802130a974807387a0a48032404297807392a187a084a0a240a140a120a974807387a0a470)) = box27031_13_gram443_run0 := by decide +kernel

private theorem box27031_13_gram443_run : box27031_13_gram442_left.bind (run row27031Orientation.signs 23 0x32403210429792a1a1802130a974807387a0a48032404297807392a187a084a0a240a140a120a974807387a0a470) = box27031_13_gram443_run0 :=
  box27031_13_gram443_run0_eq

def box27031_13_gram443 : Tree 12 := .close 23 0x32403210429792a1a1802130a974807387a0a48032404297807392a187a084a0a240a140a120a974807387a0a470
private theorem box27031_13_gram443_checked : box27031_13_gram443.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram442_left = true :=
  Tree.checkToFrom_close_eq box27031_13_gram443_run (by decide +kernel)

private def box27031_13_gram444_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram442_right.bind (run row27031Orientation.signs 13 0x10a550a4a451a051504154a0541050a4a451542142a0a140a120))).map Grid.toRows)
private def box27031_13_gram444_run0 : Option (Grid 12) := box27031_13_gram444_run0Rows.map Grid.ofRows
private theorem box27031_13_gram444_run0_eq : (box27031_13_gram442_right.bind (run row27031Orientation.signs 13 0x10a550a4a451a051504154a0541050a4a451542142a0a140a120)) = box27031_13_gram444_run0 := by decide +kernel

private theorem box27031_13_gram444_run : box27031_13_gram442_right.bind (run row27031Orientation.signs 13 0x10a550a4a451a051504154a0541050a4a451542142a0a140a120) = box27031_13_gram444_run0 :=
  box27031_13_gram444_run0_eq

def box27031_13_gram444 : Tree 12 := .close 13 0x10a550a4a451a051504154a0541050a4a451542142a0a140a120
private theorem box27031_13_gram444_checked : box27031_13_gram444.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram442_right = true :=
  Tree.checkToFrom_close_eq box27031_13_gram444_run (by decide +kernel)

def box27031_13_gram442 : Tree 12 := .split 26 0x917454715231423171302130321080a375632130a320732063203210632160212130321021303210a3402130a470327073407140 0 10 (47173649805494) box27031_13_gram443 box27031_13_gram444
private theorem box27031_13_gram442_checked : box27031_13_gram442.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram441_left = true :=
  Tree.checkToFrom_split_eq box27031_13_gram442_run box27031_13_gram442_left_eq box27031_13_gram442_right_eq box27031_13_gram443_checked box27031_13_gram444_checked

private theorem box27031_13_gram445_run : box27031_13_gram441_right.bind (run row27031Orientation.signs 0 0x0) = box27031_13_gram441_right :=
  run_from_zero row27031Orientation.signs 0 box27031_13_gram441_right

private def box27031_13_gram445_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram441_right 0 0 0 10 (47173649805494) false).map Grid.toRows)
private def box27031_13_gram445_left : Option (Grid 12) := box27031_13_gram445_leftRows.map Grid.ofRows
private theorem box27031_13_gram445_left_eq : splitChild? row27031Orientation.signs box27031_13_gram441_right 0 0 0 10 (47173649805494) false = box27031_13_gram445_left := by decide +kernel

private def box27031_13_gram445_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram441_right 0 0 0 10 (47173649805494) true).map Grid.toRows)
private def box27031_13_gram445_right : Option (Grid 12) := box27031_13_gram445_rightRows.map Grid.ofRows
private theorem box27031_13_gram445_right_eq : splitChild? row27031Orientation.signs box27031_13_gram441_right 0 0 0 10 (47173649805494) true = box27031_13_gram445_right := by decide +kernel

private def box27031_13_gram446_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram445_left.bind (run row27031Orientation.signs 8 0x21303210213032a0a34042a0a470a270))).map Grid.toRows)
private def box27031_13_gram446_run0 : Option (Grid 12) := box27031_13_gram446_run0Rows.map Grid.ofRows
private theorem box27031_13_gram446_run0_eq : (box27031_13_gram445_left.bind (run row27031Orientation.signs 8 0x21303210213032a0a34042a0a470a270)) = box27031_13_gram446_run0 := by decide +kernel

private theorem box27031_13_gram446_run : box27031_13_gram445_left.bind (run row27031Orientation.signs 8 0x21303210213032a0a34042a0a470a270) = box27031_13_gram446_run0 :=
  box27031_13_gram446_run0_eq

private def box27031_13_gram446_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram446_run0 0 0 4 7 (-95661427252296) false).map Grid.toRows)
private def box27031_13_gram446_left : Option (Grid 12) := box27031_13_gram446_leftRows.map Grid.ofRows
private theorem box27031_13_gram446_left_eq : splitChild? row27031Orientation.signs box27031_13_gram446_run0 0 0 4 7 (-95661427252296) false = box27031_13_gram446_left := by decide +kernel

private def box27031_13_gram446_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram446_run0 0 0 4 7 (-95661427252296) true).map Grid.toRows)
private def box27031_13_gram446_right : Option (Grid 12) := box27031_13_gram446_rightRows.map Grid.ofRows
private theorem box27031_13_gram446_right_eq : splitChild? row27031Orientation.signs box27031_13_gram446_run0 0 0 4 7 (-95661427252296) true = box27031_13_gram446_right := by decide +kernel

private def box27031_13_gram447_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram446_left.bind (run row27031Orientation.signs 11 0xa09490749043907292a19341a140a9749174a4707140))).map Grid.toRows)
private def box27031_13_gram447_run0 : Option (Grid 12) := box27031_13_gram447_run0Rows.map Grid.ofRows
private theorem box27031_13_gram447_run0_eq : (box27031_13_gram446_left.bind (run row27031Orientation.signs 11 0xa09490749043907292a19341a140a9749174a4707140)) = box27031_13_gram447_run0 := by decide +kernel

private theorem box27031_13_gram447_run : box27031_13_gram446_left.bind (run row27031Orientation.signs 11 0xa09490749043907292a19341a140a9749174a4707140) = box27031_13_gram447_run0 :=
  box27031_13_gram447_run0_eq

def box27031_13_gram447 : Tree 12 := .close 11 0xa09490749043907292a19341a140a9749174a4707140
private theorem box27031_13_gram447_checked : box27031_13_gram447.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram446_left = true :=
  Tree.checkToFrom_close_eq box27031_13_gram447_run (by decide +kernel)

private def box27031_13_gram448_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram446_right.bind (run row27031Orientation.signs 14 0x9074907292a190a1a140214090a74297a97492749174a47042707140))).map Grid.toRows)
private def box27031_13_gram448_run0 : Option (Grid 12) := box27031_13_gram448_run0Rows.map Grid.ofRows
private theorem box27031_13_gram448_run0_eq : (box27031_13_gram446_right.bind (run row27031Orientation.signs 14 0x9074907292a190a1a140214090a74297a97492749174a47042707140)) = box27031_13_gram448_run0 := by decide +kernel

private theorem box27031_13_gram448_run : box27031_13_gram446_right.bind (run row27031Orientation.signs 14 0x9074907292a190a1a140214090a74297a97492749174a47042707140) = box27031_13_gram448_run0 :=
  box27031_13_gram448_run0_eq

def box27031_13_gram448 : Tree 12 := .close 14 0x9074907292a190a1a140214090a74297a97492749174a47042707140
private theorem box27031_13_gram448_checked : box27031_13_gram448.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram446_right = true :=
  Tree.checkToFrom_close_eq box27031_13_gram448_run (by decide +kernel)

def box27031_13_gram446 : Tree 12 := .split 8 0x21303210213032a0a34042a0a470a270 4 7 (-95661427252296) box27031_13_gram447 box27031_13_gram448
private theorem box27031_13_gram446_checked : box27031_13_gram446.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram445_left = true :=
  Tree.checkToFrom_split_eq box27031_13_gram446_run box27031_13_gram446_left_eq box27031_13_gram446_right_eq box27031_13_gram447_checked box27031_13_gram448_checked

private def box27031_13_gram449_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram445_right.bind (run row27031Orientation.signs 1 0xa270))).map Grid.toRows)
private def box27031_13_gram449_run0 : Option (Grid 12) := box27031_13_gram449_run0Rows.map Grid.ofRows
private theorem box27031_13_gram449_run0_eq : (box27031_13_gram445_right.bind (run row27031Orientation.signs 1 0xa270)) = box27031_13_gram449_run0 := by decide +kernel

private theorem box27031_13_gram449_run : box27031_13_gram445_right.bind (run row27031Orientation.signs 1 0xa270) = box27031_13_gram449_run0 :=
  box27031_13_gram449_run0_eq

private def box27031_13_gram449_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram449_run0 0 0 4 7 (-95661427252296) false).map Grid.toRows)
private def box27031_13_gram449_left : Option (Grid 12) := box27031_13_gram449_leftRows.map Grid.ofRows
private theorem box27031_13_gram449_left_eq : splitChild? row27031Orientation.signs box27031_13_gram449_run0 0 0 4 7 (-95661427252296) false = box27031_13_gram449_left := by decide +kernel

private def box27031_13_gram449_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram449_run0 0 0 4 7 (-95661427252296) true).map Grid.toRows)
private def box27031_13_gram449_right : Option (Grid 12) := box27031_13_gram449_rightRows.map Grid.ofRows
private theorem box27031_13_gram449_right_eq : splitChild? row27031Orientation.signs box27031_13_gram449_run0 0 0 4 7 (-95661427252296) true = box27031_13_gram449_right := by decide +kernel

private def box27031_13_gram450_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram449_left.bind (run row27031Orientation.signs 12 0x709490749072903192a790a7a97493749174a47073407140))).map Grid.toRows)
private def box27031_13_gram450_run0 : Option (Grid 12) := box27031_13_gram450_run0Rows.map Grid.ofRows
private theorem box27031_13_gram450_run0_eq : (box27031_13_gram449_left.bind (run row27031Orientation.signs 12 0x709490749072903192a790a7a97493749174a47073407140)) = box27031_13_gram450_run0 := by decide +kernel

private theorem box27031_13_gram450_run : box27031_13_gram449_left.bind (run row27031Orientation.signs 12 0x709490749072903192a790a7a97493749174a47073407140) = box27031_13_gram450_run0 :=
  box27031_13_gram450_run0_eq

def box27031_13_gram450 : Tree 12 := .close 12 0x709490749072903192a790a7a97493749174a47073407140
private theorem box27031_13_gram450_checked : box27031_13_gram450.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram449_left = true :=
  Tree.checkToFrom_close_eq box27031_13_gram450_run (by decide +kernel)

private def box27031_13_gram451_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram449_right.bind (run row27031Orientation.signs 11 0x70949074907290a1a14092a790a7a9749174a4707140))).map Grid.toRows)
private def box27031_13_gram451_run0 : Option (Grid 12) := box27031_13_gram451_run0Rows.map Grid.ofRows
private theorem box27031_13_gram451_run0_eq : (box27031_13_gram449_right.bind (run row27031Orientation.signs 11 0x70949074907290a1a14092a790a7a9749174a4707140)) = box27031_13_gram451_run0 := by decide +kernel

private theorem box27031_13_gram451_run : box27031_13_gram449_right.bind (run row27031Orientation.signs 11 0x70949074907290a1a14092a790a7a9749174a4707140) = box27031_13_gram451_run0 :=
  box27031_13_gram451_run0_eq

def box27031_13_gram451 : Tree 12 := .close 11 0x70949074907290a1a14092a790a7a9749174a4707140
private theorem box27031_13_gram451_checked : box27031_13_gram451.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram449_right = true :=
  Tree.checkToFrom_close_eq box27031_13_gram451_run (by decide +kernel)

def box27031_13_gram449 : Tree 12 := .split 1 0xa270 4 7 (-95661427252296) box27031_13_gram450 box27031_13_gram451
private theorem box27031_13_gram449_checked : box27031_13_gram449.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram445_right = true :=
  Tree.checkToFrom_split_eq box27031_13_gram449_run box27031_13_gram449_left_eq box27031_13_gram449_right_eq box27031_13_gram450_checked box27031_13_gram451_checked

def box27031_13_gram445 : Tree 12 := .split 0 0x0 0 10 (47173649805494) box27031_13_gram446 box27031_13_gram449
private theorem box27031_13_gram445_checked : box27031_13_gram445.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram441_right = true :=
  Tree.checkToFrom_split_eq box27031_13_gram445_run box27031_13_gram445_left_eq box27031_13_gram445_right_eq box27031_13_gram446_checked box27031_13_gram449_checked

def box27031_13_gram441 : Tree 12 := .split 3 0xa49773417140 0 7 (60338984134499) box27031_13_gram442 box27031_13_gram445
private theorem box27031_13_gram441_checked : box27031_13_gram441.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram440_left = true :=
  Tree.checkToFrom_split_eq box27031_13_gram441_run box27031_13_gram441_left_eq box27031_13_gram441_right_eq box27031_13_gram442_checked box27031_13_gram445_checked

private def box27031_13_gram452_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram440_right.bind (run row27031Orientation.signs 19 0x9143934132109143904393414231213032109143934121309143934132707340917473417140))).map Grid.toRows)
private def box27031_13_gram452_run0 : Option (Grid 12) := box27031_13_gram452_run0Rows.map Grid.ofRows
private theorem box27031_13_gram452_run0_eq : (box27031_13_gram440_right.bind (run row27031Orientation.signs 19 0x9143934132109143904393414231213032109143934121309143934132707340917473417140)) = box27031_13_gram452_run0 := by decide +kernel

private theorem box27031_13_gram452_run : box27031_13_gram440_right.bind (run row27031Orientation.signs 19 0x9143934132109143904393414231213032109143934121309143934132707340917473417140) = box27031_13_gram452_run0 :=
  box27031_13_gram452_run0_eq

private def box27031_13_gram452_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram452_run0 0 0 0 7 (60338984134499) false).map Grid.toRows)
private def box27031_13_gram452_left : Option (Grid 12) := box27031_13_gram452_leftRows.map Grid.ofRows
private theorem box27031_13_gram452_left_eq : splitChild? row27031Orientation.signs box27031_13_gram452_run0 0 0 0 7 (60338984134499) false = box27031_13_gram452_left := by decide +kernel

private def box27031_13_gram452_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram452_run0 0 0 0 7 (60338984134499) true).map Grid.toRows)
private def box27031_13_gram452_right : Option (Grid 12) := box27031_13_gram452_rightRows.map Grid.ofRows
private theorem box27031_13_gram452_right_eq : splitChild? row27031Orientation.signs box27031_13_gram452_run0 0 0 0 7 (60338984134499) true = box27031_13_gram452_right := by decide +kernel

private def box27031_13_gram453_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram452_left.bind (run row27031Orientation.signs 16 0x9143937291727142934192414230213091749143934142703270734071307320))).map Grid.toRows)
private def box27031_13_gram453_run0 : Option (Grid 12) := box27031_13_gram453_run0Rows.map Grid.ofRows
private theorem box27031_13_gram453_run0_eq : (box27031_13_gram452_left.bind (run row27031Orientation.signs 16 0x9143937291727142934192414230213091749143934142703270734071307320)) = box27031_13_gram453_run0 := by decide +kernel

private theorem box27031_13_gram453_run : box27031_13_gram452_left.bind (run row27031Orientation.signs 16 0x9143937291727142934192414230213091749143934142703270734071307320) = box27031_13_gram453_run0 :=
  box27031_13_gram453_run0_eq

def box27031_13_gram453 : Tree 12 := .close 16 0x9143937291727142934192414230213091749143934142703270734071307320
private theorem box27031_13_gram453_checked : box27031_13_gram453.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram452_left = true :=
  Tree.checkToFrom_close_eq box27031_13_gram453_run (by decide +kernel)

private def box27031_13_gram454_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram452_right.bind (run row27031Orientation.signs 22 0x9143934191409130904190319340914390729341923190313210914393412130917491439341327073407140))).map Grid.toRows)
private def box27031_13_gram454_run0 : Option (Grid 12) := box27031_13_gram454_run0Rows.map Grid.ofRows
private theorem box27031_13_gram454_run0_eq : (box27031_13_gram452_right.bind (run row27031Orientation.signs 22 0x9143934191409130904190319340914390729341923190313210914393412130917491439341327073407140)) = box27031_13_gram454_run0 := by decide +kernel

private theorem box27031_13_gram454_run : box27031_13_gram452_right.bind (run row27031Orientation.signs 22 0x9143934191409130904190319340914390729341923190313210914393412130917491439341327073407140) = box27031_13_gram454_run0 :=
  box27031_13_gram454_run0_eq

def box27031_13_gram454 : Tree 12 := .close 22 0x9143934191409130904190319340914390729341923190313210914393412130917491439341327073407140
private theorem box27031_13_gram454_checked : box27031_13_gram454.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram452_right = true :=
  Tree.checkToFrom_close_eq box27031_13_gram454_run (by decide +kernel)

def box27031_13_gram452 : Tree 12 := .split 19 0x9143934132109143904393414231213032109143934121309143934132707340917473417140 0 7 (60338984134499) box27031_13_gram453 box27031_13_gram454
private theorem box27031_13_gram452_checked : box27031_13_gram452.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram440_right = true :=
  Tree.checkToFrom_split_eq box27031_13_gram452_run box27031_13_gram452_left_eq box27031_13_gram452_right_eq box27031_13_gram453_checked box27031_13_gram454_checked

def box27031_13_gram440 : Tree 12 := .split 5 0x71204210213032a0a430 4 7 (-73001715535640) box27031_13_gram441 box27031_13_gram452
private theorem box27031_13_gram440_checked : box27031_13_gram440.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram434_right = true :=
  Tree.checkToFrom_split_eq box27031_13_gram440_run box27031_13_gram440_left_eq box27031_13_gram440_right_eq box27031_13_gram441_checked box27031_13_gram452_checked

def box27031_13_gram434 : Tree 12 := .split 0 0x0 0 10 (23888773838124) box27031_13_gram435 box27031_13_gram440
private theorem box27031_13_gram434_checked : box27031_13_gram434.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram433_left = true :=
  Tree.checkToFrom_split_eq box27031_13_gram434_run box27031_13_gram434_left_eq box27031_13_gram434_right_eq box27031_13_gram435_checked box27031_13_gram440_checked

private theorem box27031_13_gram455_run : box27031_13_gram433_right.bind (run row27031Orientation.signs 0 0x0) = box27031_13_gram433_right :=
  run_from_zero row27031Orientation.signs 0 box27031_13_gram433_right

private def box27031_13_gram455_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram433_right 0 0 0 10 (23888773838124) false).map Grid.toRows)
private def box27031_13_gram455_left : Option (Grid 12) := box27031_13_gram455_leftRows.map Grid.ofRows
private theorem box27031_13_gram455_left_eq : splitChild? row27031Orientation.signs box27031_13_gram433_right 0 0 0 10 (23888773838124) false = box27031_13_gram455_left := by decide +kernel

private def box27031_13_gram455_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram433_right 0 0 0 10 (23888773838124) true).map Grid.toRows)
private def box27031_13_gram455_right : Option (Grid 12) := box27031_13_gram455_rightRows.map Grid.ofRows
private theorem box27031_13_gram455_right_eq : splitChild? row27031Orientation.signs box27031_13_gram433_right 0 0 0 10 (23888773838124) true = box27031_13_gram455_right := by decide +kernel

private def box27031_13_gram456_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram455_left.bind (run row27031Orientation.signs 8 0x70a2a270734070a273a0a430a410a310))).map Grid.toRows)
private def box27031_13_gram456_run0 : Option (Grid 12) := box27031_13_gram456_run0Rows.map Grid.ofRows
private theorem box27031_13_gram456_run0_eq : (box27031_13_gram455_left.bind (run row27031Orientation.signs 8 0x70a2a270734070a273a0a430a410a310)) = box27031_13_gram456_run0 := by decide +kernel

private theorem box27031_13_gram456_run : box27031_13_gram455_left.bind (run row27031Orientation.signs 8 0x70a2a270734070a273a0a430a410a310) = box27031_13_gram456_run0 :=
  box27031_13_gram456_run0_eq

private def box27031_13_gram456_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram456_run0 0 0 4 7 (-73001715535640) false).map Grid.toRows)
private def box27031_13_gram456_left : Option (Grid 12) := box27031_13_gram456_leftRows.map Grid.ofRows
private theorem box27031_13_gram456_left_eq : splitChild? row27031Orientation.signs box27031_13_gram456_run0 0 0 4 7 (-73001715535640) false = box27031_13_gram456_left := by decide +kernel

private def box27031_13_gram456_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram456_run0 0 0 4 7 (-73001715535640) true).map Grid.toRows)
private def box27031_13_gram456_right : Option (Grid 12) := box27031_13_gram456_rightRows.map Grid.ofRows
private theorem box27031_13_gram456_right_eq : splitChild? row27031Orientation.signs box27031_13_gram456_run0 0 0 4 7 (-73001715535640) true = box27031_13_gram456_right := by decide +kernel

private theorem box27031_13_gram457_run : box27031_13_gram456_left.bind (run row27031Orientation.signs 0 0x0) = box27031_13_gram456_left :=
  run_from_zero row27031Orientation.signs 0 box27031_13_gram456_left

private def box27031_13_gram457_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram456_left 0 0 0 7 (125089803267125) false).map Grid.toRows)
private def box27031_13_gram457_left : Option (Grid 12) := box27031_13_gram457_leftRows.map Grid.ofRows
private theorem box27031_13_gram457_left_eq : splitChild? row27031Orientation.signs box27031_13_gram456_left 0 0 0 7 (125089803267125) false = box27031_13_gram457_left := by decide +kernel

private def box27031_13_gram457_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram456_left 0 0 0 7 (125089803267125) true).map Grid.toRows)
private def box27031_13_gram457_right : Option (Grid 12) := box27031_13_gram457_rightRows.map Grid.ofRows
private theorem box27031_13_gram457_right_eq : splitChild? row27031Orientation.signs box27031_13_gram456_left 0 0 0 7 (125089803267125) true = box27031_13_gram457_right := by decide +kernel

private def box27031_13_gram458_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram457_left.bind (run row27031Orientation.signs 3 0x917471407130))).map Grid.toRows)
private def box27031_13_gram458_run0 : Option (Grid 12) := box27031_13_gram458_run0Rows.map Grid.ofRows
private theorem box27031_13_gram458_run0_eq : (box27031_13_gram457_left.bind (run row27031Orientation.signs 3 0x917471407130)) = box27031_13_gram458_run0 := by decide +kernel

private theorem box27031_13_gram458_run : box27031_13_gram457_left.bind (run row27031Orientation.signs 3 0x917471407130) = box27031_13_gram458_run0 :=
  box27031_13_gram458_run0_eq

private def box27031_13_gram458_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram458_run0 0 0 0 10 (603897870754) false).map Grid.toRows)
private def box27031_13_gram458_left : Option (Grid 12) := box27031_13_gram458_leftRows.map Grid.ofRows
private theorem box27031_13_gram458_left_eq : splitChild? row27031Orientation.signs box27031_13_gram458_run0 0 0 0 10 (603897870754) false = box27031_13_gram458_left := by decide +kernel

private def box27031_13_gram458_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram458_run0 0 0 0 10 (603897870754) true).map Grid.toRows)
private def box27031_13_gram458_right : Option (Grid 12) := box27031_13_gram458_rightRows.map Grid.ofRows
private theorem box27031_13_gram458_right_eq : splitChild? row27031Orientation.signs box27031_13_gram458_run0 0 0 0 10 (603897870754) true = box27031_13_gram458_right := by decide +kernel

private def box27031_13_gram459_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram458_left.bind (run row27031Orientation.signs 9 0x7420429792a1a97142a021a0a140a470a270))).map Grid.toRows)
private def box27031_13_gram459_run0 : Option (Grid 12) := box27031_13_gram459_run0Rows.map Grid.ofRows
private theorem box27031_13_gram459_run0_eq : (box27031_13_gram458_left.bind (run row27031Orientation.signs 9 0x7420429792a1a97142a021a0a140a470a270)) = box27031_13_gram459_run0 := by decide +kernel

private theorem box27031_13_gram459_run : box27031_13_gram458_left.bind (run row27031Orientation.signs 9 0x7420429792a1a97142a021a0a140a470a270) = box27031_13_gram459_run0 :=
  box27031_13_gram459_run0_eq

def box27031_13_gram459 : Tree 12 := .close 9 0x7420429792a1a97142a021a0a140a470a270
private theorem box27031_13_gram459_checked : box27031_13_gram459.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram458_left = true :=
  Tree.checkToFrom_close_eq box27031_13_gram459_run (by decide +kernel)

private def box27031_13_gram460_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram458_right.bind (run row27031Orientation.signs 1 0xa270))).map Grid.toRows)
private def box27031_13_gram460_run0 : Option (Grid 12) := box27031_13_gram460_run0Rows.map Grid.ofRows
private theorem box27031_13_gram460_run0_eq : (box27031_13_gram458_right.bind (run row27031Orientation.signs 1 0xa270)) = box27031_13_gram460_run0 := by decide +kernel

private theorem box27031_13_gram460_run : box27031_13_gram458_right.bind (run row27031Orientation.signs 1 0xa270) = box27031_13_gram460_run0 :=
  box27031_13_gram460_run0_eq

private def box27031_13_gram460_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram460_run0 0 0 4 7 (-95661427252296) false).map Grid.toRows)
private def box27031_13_gram460_left : Option (Grid 12) := box27031_13_gram460_leftRows.map Grid.ofRows
private theorem box27031_13_gram460_left_eq : splitChild? row27031Orientation.signs box27031_13_gram460_run0 0 0 4 7 (-95661427252296) false = box27031_13_gram460_left := by decide +kernel

private def box27031_13_gram460_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram460_run0 0 0 4 7 (-95661427252296) true).map Grid.toRows)
private def box27031_13_gram460_right : Option (Grid 12) := box27031_13_gram460_rightRows.map Grid.ofRows
private theorem box27031_13_gram460_right_eq : splitChild? row27031Orientation.signs box27031_13_gram460_run0 0 0 4 7 (-95661427252296) true = box27031_13_gram460_right := by decide +kernel

private def box27031_13_gram461_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram460_left.bind (run row27031Orientation.signs 10 0x90749072903192a790a7a97493749174a4707340))).map Grid.toRows)
private def box27031_13_gram461_run0 : Option (Grid 12) := box27031_13_gram461_run0Rows.map Grid.ofRows
private theorem box27031_13_gram461_run0_eq : (box27031_13_gram460_left.bind (run row27031Orientation.signs 10 0x90749072903192a790a7a97493749174a4707340)) = box27031_13_gram461_run0 := by decide +kernel

private theorem box27031_13_gram461_run : box27031_13_gram460_left.bind (run row27031Orientation.signs 10 0x90749072903192a790a7a97493749174a4707340) = box27031_13_gram461_run0 :=
  box27031_13_gram461_run0_eq

def box27031_13_gram461 : Tree 12 := .close 10 0x90749072903192a790a7a97493749174a4707340
private theorem box27031_13_gram461_checked : box27031_13_gram461.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram460_left = true :=
  Tree.checkToFrom_close_eq box27031_13_gram461_run (by decide +kernel)

private def box27031_13_gram462_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram460_right.bind (run row27031Orientation.signs 5 0x74204297927442a0a470))).map Grid.toRows)
private def box27031_13_gram462_run0 : Option (Grid 12) := box27031_13_gram462_run0Rows.map Grid.ofRows
private theorem box27031_13_gram462_run0_eq : (box27031_13_gram460_right.bind (run row27031Orientation.signs 5 0x74204297927442a0a470)) = box27031_13_gram462_run0 := by decide +kernel

private theorem box27031_13_gram462_run : box27031_13_gram460_right.bind (run row27031Orientation.signs 5 0x74204297927442a0a470) = box27031_13_gram462_run0 :=
  box27031_13_gram462_run0_eq

def box27031_13_gram462 : Tree 12 := .close 5 0x74204297927442a0a470
private theorem box27031_13_gram462_checked : box27031_13_gram462.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram460_right = true :=
  Tree.checkToFrom_close_eq box27031_13_gram462_run (by decide +kernel)

def box27031_13_gram460 : Tree 12 := .split 1 0xa270 4 7 (-95661427252296) box27031_13_gram461 box27031_13_gram462
private theorem box27031_13_gram460_checked : box27031_13_gram460.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram458_right = true :=
  Tree.checkToFrom_split_eq box27031_13_gram460_run box27031_13_gram460_left_eq box27031_13_gram460_right_eq box27031_13_gram461_checked box27031_13_gram462_checked

def box27031_13_gram458 : Tree 12 := .split 3 0x917471407130 0 10 (603897870754) box27031_13_gram459 box27031_13_gram460
private theorem box27031_13_gram458_checked : box27031_13_gram458.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram457_left = true :=
  Tree.checkToFrom_split_eq box27031_13_gram458_run box27031_13_gram458_left_eq box27031_13_gram458_right_eq box27031_13_gram459_checked box27031_13_gram460_checked

private theorem box27031_13_gram463_run : box27031_13_gram457_right.bind (run row27031Orientation.signs 0 0x0) = box27031_13_gram457_right :=
  run_from_zero row27031Orientation.signs 0 box27031_13_gram457_right

private def box27031_13_gram463_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram457_right 0 0 0 10 (603897870754) false).map Grid.toRows)
private def box27031_13_gram463_left : Option (Grid 12) := box27031_13_gram463_leftRows.map Grid.ofRows
private theorem box27031_13_gram463_left_eq : splitChild? row27031Orientation.signs box27031_13_gram457_right 0 0 0 10 (603897870754) false = box27031_13_gram463_left := by decide +kernel

private def box27031_13_gram463_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram457_right 0 0 0 10 (603897870754) true).map Grid.toRows)
private def box27031_13_gram463_right : Option (Grid 12) := box27031_13_gram463_rightRows.map Grid.ofRows
private theorem box27031_13_gram463_right_eq : splitChild? row27031Orientation.signs box27031_13_gram457_right 0 0 0 10 (603897870754) true = box27031_13_gram463_right := by decide +kernel

private def box27031_13_gram464_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram463_left.bind (run row27031Orientation.signs 1 0xa270))).map Grid.toRows)
private def box27031_13_gram464_run0 : Option (Grid 12) := box27031_13_gram464_run0Rows.map Grid.ofRows
private theorem box27031_13_gram464_run0_eq : (box27031_13_gram463_left.bind (run row27031Orientation.signs 1 0xa270)) = box27031_13_gram464_run0 := by decide +kernel

private theorem box27031_13_gram464_run : box27031_13_gram463_left.bind (run row27031Orientation.signs 1 0xa270) = box27031_13_gram464_run0 :=
  box27031_13_gram464_run0_eq

private def box27031_13_gram464_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram464_run0 0 0 4 7 (-95661427252296) false).map Grid.toRows)
private def box27031_13_gram464_left : Option (Grid 12) := box27031_13_gram464_leftRows.map Grid.ofRows
private theorem box27031_13_gram464_left_eq : splitChild? row27031Orientation.signs box27031_13_gram464_run0 0 0 4 7 (-95661427252296) false = box27031_13_gram464_left := by decide +kernel

private def box27031_13_gram464_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram464_run0 0 0 4 7 (-95661427252296) true).map Grid.toRows)
private def box27031_13_gram464_right : Option (Grid 12) := box27031_13_gram464_rightRows.map Grid.ofRows
private theorem box27031_13_gram464_right_eq : splitChild? row27031Orientation.signs box27031_13_gram464_run0 0 0 4 7 (-95661427252296) true = box27031_13_gram464_right := by decide +kernel

private def box27031_13_gram465_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram464_left.bind (run row27031Orientation.signs 5 0x74204297927442a0a470))).map Grid.toRows)
private def box27031_13_gram465_run0 : Option (Grid 12) := box27031_13_gram465_run0Rows.map Grid.ofRows
private theorem box27031_13_gram465_run0_eq : (box27031_13_gram464_left.bind (run row27031Orientation.signs 5 0x74204297927442a0a470)) = box27031_13_gram465_run0 := by decide +kernel

private theorem box27031_13_gram465_run : box27031_13_gram464_left.bind (run row27031Orientation.signs 5 0x74204297927442a0a470) = box27031_13_gram465_run0 :=
  box27031_13_gram465_run0_eq

def box27031_13_gram465 : Tree 12 := .close 5 0x74204297927442a0a470
private theorem box27031_13_gram465_checked : box27031_13_gram465.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram464_left = true :=
  Tree.checkToFrom_close_eq box27031_13_gram465_run (by decide +kernel)

private def box27031_13_gram466_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram464_right.bind (run row27031Orientation.signs 5 0x74204297927442a0a470))).map Grid.toRows)
private def box27031_13_gram466_run0 : Option (Grid 12) := box27031_13_gram466_run0Rows.map Grid.ofRows
private theorem box27031_13_gram466_run0_eq : (box27031_13_gram464_right.bind (run row27031Orientation.signs 5 0x74204297927442a0a470)) = box27031_13_gram466_run0 := by decide +kernel

private theorem box27031_13_gram466_run : box27031_13_gram464_right.bind (run row27031Orientation.signs 5 0x74204297927442a0a470) = box27031_13_gram466_run0 :=
  box27031_13_gram466_run0_eq

def box27031_13_gram466 : Tree 12 := .close 5 0x74204297927442a0a470
private theorem box27031_13_gram466_checked : box27031_13_gram466.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram464_right = true :=
  Tree.checkToFrom_close_eq box27031_13_gram466_run (by decide +kernel)

def box27031_13_gram464 : Tree 12 := .split 1 0xa270 4 7 (-95661427252296) box27031_13_gram465 box27031_13_gram466
private theorem box27031_13_gram464_checked : box27031_13_gram464.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram463_left = true :=
  Tree.checkToFrom_split_eq box27031_13_gram464_run box27031_13_gram464_left_eq box27031_13_gram464_right_eq box27031_13_gram465_checked box27031_13_gram466_checked

private def box27031_13_gram467_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram463_right.bind (run row27031Orientation.signs 4 0x42a0a470a27070a2))).map Grid.toRows)
private def box27031_13_gram467_run0 : Option (Grid 12) := box27031_13_gram467_run0Rows.map Grid.ofRows
private theorem box27031_13_gram467_run0_eq : (box27031_13_gram463_right.bind (run row27031Orientation.signs 4 0x42a0a470a27070a2)) = box27031_13_gram467_run0 := by decide +kernel

private theorem box27031_13_gram467_run : box27031_13_gram463_right.bind (run row27031Orientation.signs 4 0x42a0a470a27070a2) = box27031_13_gram467_run0 :=
  box27031_13_gram467_run0_eq

private def box27031_13_gram467_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram467_run0 0 0 4 7 (-95661427252296) false).map Grid.toRows)
private def box27031_13_gram467_left : Option (Grid 12) := box27031_13_gram467_leftRows.map Grid.ofRows
private theorem box27031_13_gram467_left_eq : splitChild? row27031Orientation.signs box27031_13_gram467_run0 0 0 4 7 (-95661427252296) false = box27031_13_gram467_left := by decide +kernel

private def box27031_13_gram467_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram467_run0 0 0 4 7 (-95661427252296) true).map Grid.toRows)
private def box27031_13_gram467_right : Option (Grid 12) := box27031_13_gram467_rightRows.map Grid.ofRows
private theorem box27031_13_gram467_right_eq : splitChild? row27031Orientation.signs box27031_13_gram467_run0 0 0 4 7 (-95661427252296) true = box27031_13_gram467_right := by decide +kernel

private def box27031_13_gram468_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram467_left.bind (run row27031Orientation.signs 4 0x7420429792744270))).map Grid.toRows)
private def box27031_13_gram468_run0 : Option (Grid 12) := box27031_13_gram468_run0Rows.map Grid.ofRows
private theorem box27031_13_gram468_run0_eq : (box27031_13_gram467_left.bind (run row27031Orientation.signs 4 0x7420429792744270)) = box27031_13_gram468_run0 := by decide +kernel

private theorem box27031_13_gram468_run : box27031_13_gram467_left.bind (run row27031Orientation.signs 4 0x7420429792744270) = box27031_13_gram468_run0 :=
  box27031_13_gram468_run0_eq

def box27031_13_gram468 : Tree 12 := .close 4 0x7420429792744270
private theorem box27031_13_gram468_checked : box27031_13_gram468.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram467_left = true :=
  Tree.checkToFrom_close_eq box27031_13_gram468_run (by decide +kernel)

private def box27031_13_gram469_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram467_right.bind (run row27031Orientation.signs 3 0x429792744270))).map Grid.toRows)
private def box27031_13_gram469_run0 : Option (Grid 12) := box27031_13_gram469_run0Rows.map Grid.ofRows
private theorem box27031_13_gram469_run0_eq : (box27031_13_gram467_right.bind (run row27031Orientation.signs 3 0x429792744270)) = box27031_13_gram469_run0 := by decide +kernel

private theorem box27031_13_gram469_run : box27031_13_gram467_right.bind (run row27031Orientation.signs 3 0x429792744270) = box27031_13_gram469_run0 :=
  box27031_13_gram469_run0_eq

def box27031_13_gram469 : Tree 12 := .close 3 0x429792744270
private theorem box27031_13_gram469_checked : box27031_13_gram469.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram467_right = true :=
  Tree.checkToFrom_close_eq box27031_13_gram469_run (by decide +kernel)

def box27031_13_gram467 : Tree 12 := .split 4 0x42a0a470a27070a2 4 7 (-95661427252296) box27031_13_gram468 box27031_13_gram469
private theorem box27031_13_gram467_checked : box27031_13_gram467.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram463_right = true :=
  Tree.checkToFrom_split_eq box27031_13_gram467_run box27031_13_gram467_left_eq box27031_13_gram467_right_eq box27031_13_gram468_checked box27031_13_gram469_checked

def box27031_13_gram463 : Tree 12 := .split 0 0x0 0 10 (603897870754) box27031_13_gram464 box27031_13_gram467
private theorem box27031_13_gram463_checked : box27031_13_gram463.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram457_right = true :=
  Tree.checkToFrom_split_eq box27031_13_gram463_run box27031_13_gram463_left_eq box27031_13_gram463_right_eq box27031_13_gram464_checked box27031_13_gram467_checked

def box27031_13_gram457 : Tree 12 := .split 0 0x0 0 7 (125089803267125) box27031_13_gram458 box27031_13_gram463
private theorem box27031_13_gram457_checked : box27031_13_gram457.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram456_left = true :=
  Tree.checkToFrom_split_eq box27031_13_gram457_run box27031_13_gram457_left_eq box27031_13_gram457_right_eq box27031_13_gram458_checked box27031_13_gram463_checked

private def box27031_13_gram470_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram456_right.bind (run row27031Orientation.signs 2 0x42979074))).map Grid.toRows)
private def box27031_13_gram470_run0 : Option (Grid 12) := box27031_13_gram470_run0Rows.map Grid.ofRows
private theorem box27031_13_gram470_run0_eq : (box27031_13_gram456_right.bind (run row27031Orientation.signs 2 0x42979074)) = box27031_13_gram470_run0 := by decide +kernel

private theorem box27031_13_gram470_run : box27031_13_gram456_right.bind (run row27031Orientation.signs 2 0x42979074) = box27031_13_gram470_run0 :=
  box27031_13_gram470_run0_eq

private def box27031_13_gram470_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram470_run0 0 0 0 7 (125089803267125) false).map Grid.toRows)
private def box27031_13_gram470_left : Option (Grid 12) := box27031_13_gram470_leftRows.map Grid.ofRows
private theorem box27031_13_gram470_left_eq : splitChild? row27031Orientation.signs box27031_13_gram470_run0 0 0 0 7 (125089803267125) false = box27031_13_gram470_left := by decide +kernel

private def box27031_13_gram470_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram470_run0 0 0 0 7 (125089803267125) true).map Grid.toRows)
private def box27031_13_gram470_right : Option (Grid 12) := box27031_13_gram470_rightRows.map Grid.ofRows
private theorem box27031_13_gram470_right_eq : splitChild? row27031Orientation.signs box27031_13_gram470_run0 0 0 0 7 (125089803267125) true = box27031_13_gram470_right := by decide +kernel

private def box27031_13_gram471_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram470_left.bind (run row27031Orientation.signs 32 0x914393419140908498439143907292819081934184a0a480918021808270984082a7a074914381438043934198a087a084a0a48091809870a940874091438143804384a082a0a480804384a0a480a483804384a08470807387a0807387a0807387a08073907287a09374927480a34270a3407340734142a0a470a27071407130))).map Grid.toRows)
private def box27031_13_gram471_run0 : Option (Grid 12) := box27031_13_gram471_run0Rows.map Grid.ofRows
private theorem box27031_13_gram471_run0_eq : (box27031_13_gram470_left.bind (run row27031Orientation.signs 32 0x914393419140908498439143907292819081934184a0a480918021808270984082a7a074914381438043934198a087a084a0a48091809870a940874091438143804384a082a0a480804384a0a480a483804384a08470807387a0807387a0807387a08073907287a09374927480a34270a3407340734142a0a470a27071407130)) = box27031_13_gram471_run0 := by decide +kernel

private def box27031_13_gram471_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram471_run0.bind (run row27031Orientation.signs 32 0x914393419140908498439143907292819081934184a0a480918021808270984082a7a074914381438043934198a087a084a0a48091809870a940874091438143))).map Grid.toRows)
private def box27031_13_gram471_run32 : Option (Grid 12) := box27031_13_gram471_run32Rows.map Grid.ofRows
private theorem box27031_13_gram471_run32_eq : (box27031_13_gram471_run0.bind (run row27031Orientation.signs 32 0x914393419140908498439143907292819081934184a0a480918021808270984082a7a074914381438043934198a087a084a0a48091809870a940874091438143)) = box27031_13_gram471_run32 := by decide +kernel

private theorem box27031_13_gram471_run : box27031_13_gram470_left.bind (run row27031Orientation.signs 64 0x914393419140908498439143907292819081934184a0a480918021808270984082a7a074914381438043934198a087a084a0a48091809870a940874091438143804384a082a0a480804384a0a480a483804384a08470807387a0807387a0807387a08073907287a09374927480a34270a3407340734142a0a470a27071407130) = box27031_13_gram471_run32 :=
  run_from_eq row27031Orientation.signs 32 32 0x914393419140908498439143907292819081934184a0a480918021808270984082a7a074914381438043934198a087a084a0a48091809870a940874091438143804384a082a0a480804384a0a480a483804384a08470807387a0807387a0807387a08073907287a09374927480a34270a3407340734142a0a470a27071407130 box27031_13_gram471_run0_eq (box27031_13_gram471_run32_eq)

def box27031_13_gram471 : Tree 12 := .close 64 0x914393419140908498439143907292819081934184a0a480918021808270984082a7a074914381438043934198a087a084a0a48091809870a940874091438143804384a082a0a480804384a0a480a483804384a08470807387a0807387a0807387a08073907287a09374927480a34270a3407340734142a0a470a27071407130
private theorem box27031_13_gram471_checked : box27031_13_gram471.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram470_left = true :=
  Tree.checkToFrom_close_eq box27031_13_gram471_run (by decide +kernel)

private def box27031_13_gram472_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram470_right.bind (run row27031Orientation.signs 8 0x42303270734090747341714071307320))).map Grid.toRows)
private def box27031_13_gram472_run0 : Option (Grid 12) := box27031_13_gram472_run0Rows.map Grid.ofRows
private theorem box27031_13_gram472_run0_eq : (box27031_13_gram470_right.bind (run row27031Orientation.signs 8 0x42303270734090747341714071307320)) = box27031_13_gram472_run0 := by decide +kernel

private theorem box27031_13_gram472_run : box27031_13_gram470_right.bind (run row27031Orientation.signs 8 0x42303270734090747341714071307320) = box27031_13_gram472_run0 :=
  box27031_13_gram472_run0_eq

private def box27031_13_gram472_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram472_run0 0 0 0 10 (603897870754) false).map Grid.toRows)
private def box27031_13_gram472_left : Option (Grid 12) := box27031_13_gram472_leftRows.map Grid.ofRows
private theorem box27031_13_gram472_left_eq : splitChild? row27031Orientation.signs box27031_13_gram472_run0 0 0 0 10 (603897870754) false = box27031_13_gram472_left := by decide +kernel

private def box27031_13_gram472_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram472_run0 0 0 0 10 (603897870754) true).map Grid.toRows)
private def box27031_13_gram472_right : Option (Grid 12) := box27031_13_gram472_rightRows.map Grid.ofRows
private theorem box27031_13_gram472_right_eq : splitChild? row27031Orientation.signs box27031_13_gram472_run0 0 0 0 10 (603897870754) true = box27031_13_gram472_right := by decide +kernel

private def box27031_13_gram473_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram472_left.bind (run row27031Orientation.signs 29 0x31949180984081438043907298a084a0a94092748043907284a042a0a4809274804370a284a042a0804384a080a38471a470a370a270a430a410))).map Grid.toRows)
private def box27031_13_gram473_run0 : Option (Grid 12) := box27031_13_gram473_run0Rows.map Grid.ofRows
private theorem box27031_13_gram473_run0_eq : (box27031_13_gram472_left.bind (run row27031Orientation.signs 29 0x31949180984081438043907298a084a0a94092748043907284a042a0a4809274804370a284a042a0804384a080a38471a470a370a270a430a410)) = box27031_13_gram473_run0 := by decide +kernel

private theorem box27031_13_gram473_run : box27031_13_gram472_left.bind (run row27031Orientation.signs 29 0x31949180984081438043907298a084a0a94092748043907284a042a0a4809274804370a284a042a0804384a080a38471a470a370a270a430a410) = box27031_13_gram473_run0 :=
  box27031_13_gram473_run0_eq

def box27031_13_gram473 : Tree 12 := .close 29 0x31949180984081438043907298a084a0a94092748043907284a042a0a4809274804370a284a042a0804384a080a38471a470a370a270a430a410
private theorem box27031_13_gram473_checked : box27031_13_gram473.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram472_left = true :=
  Tree.checkToFrom_close_eq box27031_13_gram473_run (by decide +kernel)

private def box27031_13_gram474_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram472_right.bind (run row27031Orientation.signs 32 0x931091439072928193419041918098409143814380439341903198a084a0a480a9409143804391729072934184a082a021a0a480a180a470a2709274914380439172934184a021a0a480a180914380439172934184a021a0a1804270a140714092749143804370a2934184a0a470a2704270804370a2917284a021a0a1409274917480a3a470a2704270a340714070a28471a470a27070a242a0a270a430))).map Grid.toRows)
private def box27031_13_gram474_run0 : Option (Grid 12) := box27031_13_gram474_run0Rows.map Grid.ofRows
private theorem box27031_13_gram474_run0_eq : (box27031_13_gram472_right.bind (run row27031Orientation.signs 32 0x931091439072928193419041918098409143814380439341903198a084a0a480a9409143804391729072934184a082a021a0a480a180a470a2709274914380439172934184a021a0a480a180914380439172934184a021a0a1804270a140714092749143804370a2934184a0a470a2704270804370a2917284a021a0a1409274917480a3a470a2704270a340714070a28471a470a27070a242a0a270a430)) = box27031_13_gram474_run0 := by decide +kernel

private def box27031_13_gram474_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram474_run0.bind (run row27031Orientation.signs 32 0x931091439072928193419041918098409143814380439341903198a084a0a480a9409143804391729072934184a082a021a0a480a180a470a2709274914380439172934184a021a0a480a180914380439172934184a021a0a1804270a140))).map Grid.toRows)
private def box27031_13_gram474_run32 : Option (Grid 12) := box27031_13_gram474_run32Rows.map Grid.ofRows
private theorem box27031_13_gram474_run32_eq : (box27031_13_gram474_run0.bind (run row27031Orientation.signs 32 0x931091439072928193419041918098409143814380439341903198a084a0a480a9409143804391729072934184a082a021a0a480a180a470a2709274914380439172934184a021a0a480a180914380439172934184a021a0a1804270a140)) = box27031_13_gram474_run32 := by decide +kernel

private def box27031_13_gram474_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram474_run32.bind (run row27031Orientation.signs 15 0x931091439072928193419041918098409143814380439341903198a084a0))).map Grid.toRows)
private def box27031_13_gram474_run64 : Option (Grid 12) := box27031_13_gram474_run64Rows.map Grid.ofRows
private theorem box27031_13_gram474_run64_eq : (box27031_13_gram474_run32.bind (run row27031Orientation.signs 15 0x931091439072928193419041918098409143814380439341903198a084a0)) = box27031_13_gram474_run64 := by decide +kernel

private theorem box27031_13_gram474_run : box27031_13_gram472_right.bind (run row27031Orientation.signs 79 0x931091439072928193419041918098409143814380439341903198a084a0a480a9409143804391729072934184a082a021a0a480a180a470a2709274914380439172934184a021a0a480a180914380439172934184a021a0a1804270a140714092749143804370a2934184a0a470a2704270804370a2917284a021a0a1409274917480a3a470a2704270a340714070a28471a470a27070a242a0a270a430) = box27031_13_gram474_run64 :=
  run_from_eq row27031Orientation.signs 32 47 0x931091439072928193419041918098409143814380439341903198a084a0a480a9409143804391729072934184a082a021a0a480a180a470a2709274914380439172934184a021a0a480a180914380439172934184a021a0a1804270a140714092749143804370a2934184a0a470a2704270804370a2917284a021a0a1409274917480a3a470a2704270a340714070a28471a470a27070a242a0a270a430 box27031_13_gram474_run0_eq (run_from_eq row27031Orientation.signs 32 15 0x931091439072928193419041918098409143814380439341903198a084a0a480a9409143804391729072934184a082a021a0a480a180a470a2709274914380439172934184a021a0a480a180914380439172934184a021a0a1804270a140 box27031_13_gram474_run32_eq (box27031_13_gram474_run64_eq))

def box27031_13_gram474 : Tree 12 := .close 79 0x931091439072928193419041918098409143814380439341903198a084a0a480a9409143804391729072934184a082a021a0a480a180a470a2709274914380439172934184a021a0a480a180914380439172934184a021a0a1804270a140714092749143804370a2934184a0a470a2704270804370a2917284a021a0a1409274917480a3a470a2704270a340714070a28471a470a27070a242a0a270a430
private theorem box27031_13_gram474_checked : box27031_13_gram474.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram472_right = true :=
  Tree.checkToFrom_close_eq box27031_13_gram474_run (by decide +kernel)

def box27031_13_gram472 : Tree 12 := .split 8 0x42303270734090747341714071307320 0 10 (603897870754) box27031_13_gram473 box27031_13_gram474
private theorem box27031_13_gram472_checked : box27031_13_gram472.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram470_right = true :=
  Tree.checkToFrom_split_eq box27031_13_gram472_run box27031_13_gram472_left_eq box27031_13_gram472_right_eq box27031_13_gram473_checked box27031_13_gram474_checked

def box27031_13_gram470 : Tree 12 := .split 2 0x42979074 0 7 (125089803267125) box27031_13_gram471 box27031_13_gram472
private theorem box27031_13_gram470_checked : box27031_13_gram470.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram456_right = true :=
  Tree.checkToFrom_split_eq box27031_13_gram470_run box27031_13_gram470_left_eq box27031_13_gram470_right_eq box27031_13_gram471_checked box27031_13_gram472_checked

def box27031_13_gram456 : Tree 12 := .split 8 0x70a2a270734070a273a0a430a410a310 4 7 (-73001715535640) box27031_13_gram457 box27031_13_gram470
private theorem box27031_13_gram456_checked : box27031_13_gram456.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram455_left = true :=
  Tree.checkToFrom_split_eq box27031_13_gram456_run box27031_13_gram456_left_eq box27031_13_gram456_right_eq box27031_13_gram457_checked box27031_13_gram470_checked

private def box27031_13_gram475_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram455_right.bind (run row27031Orientation.signs 8 0x4231421032107130213070a273a032a0))).map Grid.toRows)
private def box27031_13_gram475_run0 : Option (Grid 12) := box27031_13_gram475_run0Rows.map Grid.ofRows
private theorem box27031_13_gram475_run0_eq : (box27031_13_gram455_right.bind (run row27031Orientation.signs 8 0x4231421032107130213070a273a032a0)) = box27031_13_gram475_run0 := by decide +kernel

private theorem box27031_13_gram475_run : box27031_13_gram455_right.bind (run row27031Orientation.signs 8 0x4231421032107130213070a273a032a0) = box27031_13_gram475_run0 :=
  box27031_13_gram475_run0_eq

private def box27031_13_gram475_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram475_run0 0 0 4 7 (-73001715535640) false).map Grid.toRows)
private def box27031_13_gram475_left : Option (Grid 12) := box27031_13_gram475_leftRows.map Grid.ofRows
private theorem box27031_13_gram475_left_eq : splitChild? row27031Orientation.signs box27031_13_gram475_run0 0 0 4 7 (-73001715535640) false = box27031_13_gram475_left := by decide +kernel

private def box27031_13_gram475_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram475_run0 0 0 4 7 (-73001715535640) true).map Grid.toRows)
private def box27031_13_gram475_right : Option (Grid 12) := box27031_13_gram475_rightRows.map Grid.ofRows
private theorem box27031_13_gram475_right_eq : splitChild? row27031Orientation.signs box27031_13_gram475_run0 0 0 4 7 (-73001715535640) true = box27031_13_gram475_right := by decide +kernel

private theorem box27031_13_gram476_run : box27031_13_gram475_left.bind (run row27031Orientation.signs 0 0x0) = box27031_13_gram475_left :=
  run_from_zero row27031Orientation.signs 0 box27031_13_gram475_left

private def box27031_13_gram476_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram475_left 0 0 0 10 (47173649805494) false).map Grid.toRows)
private def box27031_13_gram476_left : Option (Grid 12) := box27031_13_gram476_leftRows.map Grid.ofRows
private theorem box27031_13_gram476_left_eq : splitChild? row27031Orientation.signs box27031_13_gram475_left 0 0 0 10 (47173649805494) false = box27031_13_gram476_left := by decide +kernel

private def box27031_13_gram476_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram475_left 0 0 0 10 (47173649805494) true).map Grid.toRows)
private def box27031_13_gram476_right : Option (Grid 12) := box27031_13_gram476_rightRows.map Grid.ofRows
private theorem box27031_13_gram476_right_eq : splitChild? row27031Orientation.signs box27031_13_gram475_left 0 0 0 10 (47173649805494) true = box27031_13_gram476_right := by decide +kernel

private def box27031_13_gram477_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram476_left.bind (run row27031Orientation.signs 7 0x70a2a27070a2a27070a2a270a430))).map Grid.toRows)
private def box27031_13_gram477_run0 : Option (Grid 12) := box27031_13_gram477_run0Rows.map Grid.ofRows
private theorem box27031_13_gram477_run0_eq : (box27031_13_gram476_left.bind (run row27031Orientation.signs 7 0x70a2a27070a2a27070a2a270a430)) = box27031_13_gram477_run0 := by decide +kernel

private theorem box27031_13_gram477_run : box27031_13_gram476_left.bind (run row27031Orientation.signs 7 0x70a2a27070a2a27070a2a270a430) = box27031_13_gram477_run0 :=
  box27031_13_gram477_run0_eq

private def box27031_13_gram477_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram477_run0 0 0 4 7 (-95661427252296) false).map Grid.toRows)
private def box27031_13_gram477_left : Option (Grid 12) := box27031_13_gram477_leftRows.map Grid.ofRows
private theorem box27031_13_gram477_left_eq : splitChild? row27031Orientation.signs box27031_13_gram477_run0 0 0 4 7 (-95661427252296) false = box27031_13_gram477_left := by decide +kernel

private def box27031_13_gram477_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram477_run0 0 0 4 7 (-95661427252296) true).map Grid.toRows)
private def box27031_13_gram477_right : Option (Grid 12) := box27031_13_gram477_rightRows.map Grid.ofRows
private theorem box27031_13_gram477_right_eq : splitChild? row27031Orientation.signs box27031_13_gram477_run0 0 0 4 7 (-95661427252296) true = box27031_13_gram477_right := by decide +kernel

private def box27031_13_gram478_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram477_left.bind (run row27031Orientation.signs 6 0x7420429792a7a974a4704270))).map Grid.toRows)
private def box27031_13_gram478_run0 : Option (Grid 12) := box27031_13_gram478_run0Rows.map Grid.ofRows
private theorem box27031_13_gram478_run0_eq : (box27031_13_gram477_left.bind (run row27031Orientation.signs 6 0x7420429792a7a974a4704270)) = box27031_13_gram478_run0 := by decide +kernel

private theorem box27031_13_gram478_run : box27031_13_gram477_left.bind (run row27031Orientation.signs 6 0x7420429792a7a974a4704270) = box27031_13_gram478_run0 :=
  box27031_13_gram478_run0_eq

def box27031_13_gram478 : Tree 12 := .close 6 0x7420429792a7a974a4704270
private theorem box27031_13_gram478_checked : box27031_13_gram478.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram477_left = true :=
  Tree.checkToFrom_close_eq box27031_13_gram478_run (by decide +kernel)

private def box27031_13_gram479_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram477_right.bind (run row27031Orientation.signs 4 0x7420429792744270))).map Grid.toRows)
private def box27031_13_gram479_run0 : Option (Grid 12) := box27031_13_gram479_run0Rows.map Grid.ofRows
private theorem box27031_13_gram479_run0_eq : (box27031_13_gram477_right.bind (run row27031Orientation.signs 4 0x7420429792744270)) = box27031_13_gram479_run0 := by decide +kernel

private theorem box27031_13_gram479_run : box27031_13_gram477_right.bind (run row27031Orientation.signs 4 0x7420429792744270) = box27031_13_gram479_run0 :=
  box27031_13_gram479_run0_eq

def box27031_13_gram479 : Tree 12 := .close 4 0x7420429792744270
private theorem box27031_13_gram479_checked : box27031_13_gram479.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram477_right = true :=
  Tree.checkToFrom_close_eq box27031_13_gram479_run (by decide +kernel)

def box27031_13_gram477 : Tree 12 := .split 7 0x70a2a27070a2a27070a2a270a430 4 7 (-95661427252296) box27031_13_gram478 box27031_13_gram479
private theorem box27031_13_gram477_checked : box27031_13_gram477.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram476_left = true :=
  Tree.checkToFrom_split_eq box27031_13_gram477_run box27031_13_gram477_left_eq box27031_13_gram477_right_eq box27031_13_gram478_checked box27031_13_gram479_checked

private def box27031_13_gram480_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram476_right.bind (run row27031Orientation.signs 15 0x429770a2a27092a7a97470a2a470a27070a2a27070a2a27070a2a430a230))).map Grid.toRows)
private def box27031_13_gram480_run0 : Option (Grid 12) := box27031_13_gram480_run0Rows.map Grid.ofRows
private theorem box27031_13_gram480_run0_eq : (box27031_13_gram476_right.bind (run row27031Orientation.signs 15 0x429770a2a27092a7a97470a2a470a27070a2a27070a2a27070a2a430a230)) = box27031_13_gram480_run0 := by decide +kernel

private theorem box27031_13_gram480_run : box27031_13_gram476_right.bind (run row27031Orientation.signs 15 0x429770a2a27092a7a97470a2a470a27070a2a27070a2a27070a2a430a230) = box27031_13_gram480_run0 :=
  box27031_13_gram480_run0_eq

private def box27031_13_gram480_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram480_run0 0 0 4 7 (-95661427252296) false).map Grid.toRows)
private def box27031_13_gram480_left : Option (Grid 12) := box27031_13_gram480_leftRows.map Grid.ofRows
private theorem box27031_13_gram480_left_eq : splitChild? row27031Orientation.signs box27031_13_gram480_run0 0 0 4 7 (-95661427252296) false = box27031_13_gram480_left := by decide +kernel

private def box27031_13_gram480_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram480_run0 0 0 4 7 (-95661427252296) true).map Grid.toRows)
private def box27031_13_gram480_right : Option (Grid 12) := box27031_13_gram480_rightRows.map Grid.ofRows
private theorem box27031_13_gram480_right_eq : splitChild? row27031Orientation.signs box27031_13_gram480_run0 0 0 4 7 (-95661427252296) true = box27031_13_gram480_right := by decide +kernel

private def box27031_13_gram481_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram480_left.bind (run row27031Orientation.signs 6 0x429792a4a9749274a4704270))).map Grid.toRows)
private def box27031_13_gram481_run0 : Option (Grid 12) := box27031_13_gram481_run0Rows.map Grid.ofRows
private theorem box27031_13_gram481_run0_eq : (box27031_13_gram480_left.bind (run row27031Orientation.signs 6 0x429792a4a9749274a4704270)) = box27031_13_gram481_run0 := by decide +kernel

private theorem box27031_13_gram481_run : box27031_13_gram480_left.bind (run row27031Orientation.signs 6 0x429792a4a9749274a4704270) = box27031_13_gram481_run0 :=
  box27031_13_gram481_run0_eq

def box27031_13_gram481 : Tree 12 := .close 6 0x429792a4a9749274a4704270
private theorem box27031_13_gram481_checked : box27031_13_gram481.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram480_left = true :=
  Tree.checkToFrom_close_eq box27031_13_gram481_run (by decide +kernel)

private def box27031_13_gram482_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram480_right.bind (run row27031Orientation.signs 4 0x7420429792744270))).map Grid.toRows)
private def box27031_13_gram482_run0 : Option (Grid 12) := box27031_13_gram482_run0Rows.map Grid.ofRows
private theorem box27031_13_gram482_run0_eq : (box27031_13_gram480_right.bind (run row27031Orientation.signs 4 0x7420429792744270)) = box27031_13_gram482_run0 := by decide +kernel

private theorem box27031_13_gram482_run : box27031_13_gram480_right.bind (run row27031Orientation.signs 4 0x7420429792744270) = box27031_13_gram482_run0 :=
  box27031_13_gram482_run0_eq

def box27031_13_gram482 : Tree 12 := .close 4 0x7420429792744270
private theorem box27031_13_gram482_checked : box27031_13_gram482.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram480_right = true :=
  Tree.checkToFrom_close_eq box27031_13_gram482_run (by decide +kernel)

def box27031_13_gram480 : Tree 12 := .split 15 0x429770a2a27092a7a97470a2a470a27070a2a27070a2a27070a2a430a230 4 7 (-95661427252296) box27031_13_gram481 box27031_13_gram482
private theorem box27031_13_gram480_checked : box27031_13_gram480.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram476_right = true :=
  Tree.checkToFrom_split_eq box27031_13_gram480_run box27031_13_gram480_left_eq box27031_13_gram480_right_eq box27031_13_gram481_checked box27031_13_gram482_checked

def box27031_13_gram476 : Tree 12 := .split 0 0x0 0 10 (47173649805494) box27031_13_gram477 box27031_13_gram480
private theorem box27031_13_gram476_checked : box27031_13_gram476.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram475_left = true :=
  Tree.checkToFrom_split_eq box27031_13_gram476_run box27031_13_gram476_left_eq box27031_13_gram476_right_eq box27031_13_gram477_checked box27031_13_gram480_checked

private theorem box27031_13_gram483_run : box27031_13_gram475_right.bind (run row27031Orientation.signs 0 0x0) = box27031_13_gram475_right :=
  run_from_zero row27031Orientation.signs 0 box27031_13_gram475_right

private def box27031_13_gram483_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram475_right 0 0 0 10 (47173649805494) false).map Grid.toRows)
private def box27031_13_gram483_left : Option (Grid 12) := box27031_13_gram483_leftRows.map Grid.ofRows
private theorem box27031_13_gram483_left_eq : splitChild? row27031Orientation.signs box27031_13_gram475_right 0 0 0 10 (47173649805494) false = box27031_13_gram483_left := by decide +kernel

private def box27031_13_gram483_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram475_right 0 0 0 10 (47173649805494) true).map Grid.toRows)
private def box27031_13_gram483_right : Option (Grid 12) := box27031_13_gram483_rightRows.map Grid.ofRows
private theorem box27031_13_gram483_right_eq : splitChild? row27031Orientation.signs box27031_13_gram475_right 0 0 0 10 (47173649805494) true = box27031_13_gram483_right := by decide +kernel

private def box27031_13_gram484_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram483_left.bind (run row27031Orientation.signs 2 0x70a2a270))).map Grid.toRows)
private def box27031_13_gram484_run0 : Option (Grid 12) := box27031_13_gram484_run0Rows.map Grid.ofRows
private theorem box27031_13_gram484_run0_eq : (box27031_13_gram483_left.bind (run row27031Orientation.signs 2 0x70a2a270)) = box27031_13_gram484_run0 := by decide +kernel

private theorem box27031_13_gram484_run : box27031_13_gram483_left.bind (run row27031Orientation.signs 2 0x70a2a270) = box27031_13_gram484_run0 :=
  box27031_13_gram484_run0_eq

private def box27031_13_gram484_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram484_run0 0 0 4 7 (-50342003818984) false).map Grid.toRows)
private def box27031_13_gram484_left : Option (Grid 12) := box27031_13_gram484_leftRows.map Grid.ofRows
private theorem box27031_13_gram484_left_eq : splitChild? row27031Orientation.signs box27031_13_gram484_run0 0 0 4 7 (-50342003818984) false = box27031_13_gram484_left := by decide +kernel

private def box27031_13_gram484_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram484_run0 0 0 4 7 (-50342003818984) true).map Grid.toRows)
private def box27031_13_gram484_right : Option (Grid 12) := box27031_13_gram484_rightRows.map Grid.ofRows
private theorem box27031_13_gram484_right_eq : splitChild? row27031Orientation.signs box27031_13_gram484_run0 0 0 4 7 (-50342003818984) true = box27031_13_gram484_right := by decide +kernel

private def box27031_13_gram485_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram484_left.bind (run row27031Orientation.signs 4 0x7420429792744270))).map Grid.toRows)
private def box27031_13_gram485_run0 : Option (Grid 12) := box27031_13_gram485_run0Rows.map Grid.ofRows
private theorem box27031_13_gram485_run0_eq : (box27031_13_gram484_left.bind (run row27031Orientation.signs 4 0x7420429792744270)) = box27031_13_gram485_run0 := by decide +kernel

private theorem box27031_13_gram485_run : box27031_13_gram484_left.bind (run row27031Orientation.signs 4 0x7420429792744270) = box27031_13_gram485_run0 :=
  box27031_13_gram485_run0_eq

def box27031_13_gram485 : Tree 12 := .close 4 0x7420429792744270
private theorem box27031_13_gram485_checked : box27031_13_gram485.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram484_left = true :=
  Tree.checkToFrom_close_eq box27031_13_gram485_run (by decide +kernel)

private def box27031_13_gram486_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram484_right.bind (run row27031Orientation.signs 13 0x9143934191409072904190319274914393419174907442707140))).map Grid.toRows)
private def box27031_13_gram486_run0 : Option (Grid 12) := box27031_13_gram486_run0Rows.map Grid.ofRows
private theorem box27031_13_gram486_run0_eq : (box27031_13_gram484_right.bind (run row27031Orientation.signs 13 0x9143934191409072904190319274914393419174907442707140)) = box27031_13_gram486_run0 := by decide +kernel

private theorem box27031_13_gram486_run : box27031_13_gram484_right.bind (run row27031Orientation.signs 13 0x9143934191409072904190319274914393419174907442707140) = box27031_13_gram486_run0 :=
  box27031_13_gram486_run0_eq

def box27031_13_gram486 : Tree 12 := .close 13 0x9143934191409072904190319274914393419174907442707140
private theorem box27031_13_gram486_checked : box27031_13_gram486.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram484_right = true :=
  Tree.checkToFrom_close_eq box27031_13_gram486_run (by decide +kernel)

def box27031_13_gram484 : Tree 12 := .split 2 0x70a2a270 4 7 (-50342003818984) box27031_13_gram485 box27031_13_gram486
private theorem box27031_13_gram484_checked : box27031_13_gram484.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram483_left = true :=
  Tree.checkToFrom_split_eq box27031_13_gram484_run box27031_13_gram484_left_eq box27031_13_gram484_right_eq box27031_13_gram485_checked box27031_13_gram486_checked

private def box27031_13_gram487_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram483_right.bind (run row27031Orientation.signs 6 0x70a2a27070a2a27070a2a270))).map Grid.toRows)
private def box27031_13_gram487_run0 : Option (Grid 12) := box27031_13_gram487_run0Rows.map Grid.ofRows
private theorem box27031_13_gram487_run0_eq : (box27031_13_gram483_right.bind (run row27031Orientation.signs 6 0x70a2a27070a2a27070a2a270)) = box27031_13_gram487_run0 := by decide +kernel

private theorem box27031_13_gram487_run : box27031_13_gram483_right.bind (run row27031Orientation.signs 6 0x70a2a27070a2a27070a2a270) = box27031_13_gram487_run0 :=
  box27031_13_gram487_run0_eq

private def box27031_13_gram487_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram487_run0 0 0 4 7 (-50342003818984) false).map Grid.toRows)
private def box27031_13_gram487_left : Option (Grid 12) := box27031_13_gram487_leftRows.map Grid.ofRows
private theorem box27031_13_gram487_left_eq : splitChild? row27031Orientation.signs box27031_13_gram487_run0 0 0 4 7 (-50342003818984) false = box27031_13_gram487_left := by decide +kernel

private def box27031_13_gram487_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram487_run0 0 0 4 7 (-50342003818984) true).map Grid.toRows)
private def box27031_13_gram487_right : Option (Grid 12) := box27031_13_gram487_rightRows.map Grid.ofRows
private theorem box27031_13_gram487_right_eq : splitChild? row27031Orientation.signs box27031_13_gram487_run0 0 0 4 7 (-50342003818984) true = box27031_13_gram487_right := by decide +kernel

private def box27031_13_gram488_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram487_left.bind (run row27031Orientation.signs 4 0x7420429792744270))).map Grid.toRows)
private def box27031_13_gram488_run0 : Option (Grid 12) := box27031_13_gram488_run0Rows.map Grid.ofRows
private theorem box27031_13_gram488_run0_eq : (box27031_13_gram487_left.bind (run row27031Orientation.signs 4 0x7420429792744270)) = box27031_13_gram488_run0 := by decide +kernel

private theorem box27031_13_gram488_run : box27031_13_gram487_left.bind (run row27031Orientation.signs 4 0x7420429792744270) = box27031_13_gram488_run0 :=
  box27031_13_gram488_run0_eq

def box27031_13_gram488 : Tree 12 := .close 4 0x7420429792744270
private theorem box27031_13_gram488_checked : box27031_13_gram488.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram487_left = true :=
  Tree.checkToFrom_close_eq box27031_13_gram488_run (by decide +kernel)

private def box27031_13_gram489_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram487_right.bind (run row27031Orientation.signs 12 0x931091439341904190319143907293419274917442707140))).map Grid.toRows)
private def box27031_13_gram489_run0 : Option (Grid 12) := box27031_13_gram489_run0Rows.map Grid.ofRows
private theorem box27031_13_gram489_run0_eq : (box27031_13_gram487_right.bind (run row27031Orientation.signs 12 0x931091439341904190319143907293419274917442707140)) = box27031_13_gram489_run0 := by decide +kernel

private theorem box27031_13_gram489_run : box27031_13_gram487_right.bind (run row27031Orientation.signs 12 0x931091439341904190319143907293419274917442707140) = box27031_13_gram489_run0 :=
  box27031_13_gram489_run0_eq

def box27031_13_gram489 : Tree 12 := .close 12 0x931091439341904190319143907293419274917442707140
private theorem box27031_13_gram489_checked : box27031_13_gram489.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram487_right = true :=
  Tree.checkToFrom_close_eq box27031_13_gram489_run (by decide +kernel)

def box27031_13_gram487 : Tree 12 := .split 6 0x70a2a27070a2a27070a2a270 4 7 (-50342003818984) box27031_13_gram488 box27031_13_gram489
private theorem box27031_13_gram487_checked : box27031_13_gram487.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram483_right = true :=
  Tree.checkToFrom_split_eq box27031_13_gram487_run box27031_13_gram487_left_eq box27031_13_gram487_right_eq box27031_13_gram488_checked box27031_13_gram489_checked

def box27031_13_gram483 : Tree 12 := .split 0 0x0 0 10 (47173649805494) box27031_13_gram484 box27031_13_gram487
private theorem box27031_13_gram483_checked : box27031_13_gram483.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram475_right = true :=
  Tree.checkToFrom_split_eq box27031_13_gram483_run box27031_13_gram483_left_eq box27031_13_gram483_right_eq box27031_13_gram484_checked box27031_13_gram487_checked

def box27031_13_gram475 : Tree 12 := .split 8 0x4231421032107130213070a273a032a0 4 7 (-73001715535640) box27031_13_gram476 box27031_13_gram483
private theorem box27031_13_gram475_checked : box27031_13_gram475.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram455_right = true :=
  Tree.checkToFrom_split_eq box27031_13_gram475_run box27031_13_gram475_left_eq box27031_13_gram475_right_eq box27031_13_gram476_checked box27031_13_gram483_checked

def box27031_13_gram455 : Tree 12 := .split 0 0x0 0 10 (23888773838124) box27031_13_gram456 box27031_13_gram475
private theorem box27031_13_gram455_checked : box27031_13_gram455.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram433_right = true :=
  Tree.checkToFrom_split_eq box27031_13_gram455_run box27031_13_gram455_left_eq box27031_13_gram455_right_eq box27031_13_gram456_checked box27031_13_gram475_checked

def box27031_13_gram433 : Tree 12 := .split 0 0x0 0 7 (92995676166671) box27031_13_gram434 box27031_13_gram455
theorem box27031_13_gram433_checked : box27031_13_gram433.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram353_right = true :=
  Tree.checkToFrom_split_eq box27031_13_gram433_run box27031_13_gram433_left_eq box27031_13_gram433_right_eq box27031_13_gram434_checked box27031_13_gram455_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
