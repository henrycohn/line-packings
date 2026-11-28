module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box15.Bounds

/-! # Gram checks for row 27031 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27031_15_gram435_run : box27031_15_gram355_right.bind (run row27031Orientation.signs 0 0x0) = box27031_15_gram355_right :=
  run_from_zero row27031Orientation.signs 0 box27031_15_gram355_right

private def box27031_15_gram435_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram355_right 0 0 0 7 (94575318495427) false).map Grid.toRows)
private def box27031_15_gram435_left : Option (Grid 12) := box27031_15_gram435_leftRows.map Grid.ofRows
private theorem box27031_15_gram435_left_eq : splitChild? row27031Orientation.signs box27031_15_gram355_right 0 0 0 7 (94575318495427) false = box27031_15_gram435_left := by decide +kernel

private def box27031_15_gram435_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram355_right 0 0 0 7 (94575318495427) true).map Grid.toRows)
private def box27031_15_gram435_right : Option (Grid 12) := box27031_15_gram435_rightRows.map Grid.ofRows
private theorem box27031_15_gram435_right_eq : splitChild? row27031Orientation.signs box27031_15_gram355_right 0 0 0 7 (94575318495427) true = box27031_15_gram435_right := by decide +kernel

private theorem box27031_15_gram436_run : box27031_15_gram435_left.bind (run row27031Orientation.signs 0 0x0) = box27031_15_gram435_left :=
  run_from_zero row27031Orientation.signs 0 box27031_15_gram435_left

private def box27031_15_gram436_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram435_left 0 0 0 10 (22052852600703) false).map Grid.toRows)
private def box27031_15_gram436_left : Option (Grid 12) := box27031_15_gram436_leftRows.map Grid.ofRows
private theorem box27031_15_gram436_left_eq : splitChild? row27031Orientation.signs box27031_15_gram435_left 0 0 0 10 (22052852600703) false = box27031_15_gram436_left := by decide +kernel

private def box27031_15_gram436_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram435_left 0 0 0 10 (22052852600703) true).map Grid.toRows)
private def box27031_15_gram436_right : Option (Grid 12) := box27031_15_gram436_rightRows.map Grid.ofRows
private theorem box27031_15_gram436_right_eq : splitChild? row27031Orientation.signs box27031_15_gram435_left 0 0 0 10 (22052852600703) true = box27031_15_gram436_right := by decide +kernel

private def box27031_15_gram437_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram436_left.bind (run row27031Orientation.signs 3 0xa430a410a310))).map Grid.toRows)
private def box27031_15_gram437_run0 : Option (Grid 12) := box27031_15_gram437_run0Rows.map Grid.ofRows
private theorem box27031_15_gram437_run0_eq : (box27031_15_gram436_left.bind (run row27031Orientation.signs 3 0xa430a410a310)) = box27031_15_gram437_run0 := by decide +kernel

private theorem box27031_15_gram437_run : box27031_15_gram436_left.bind (run row27031Orientation.signs 3 0xa430a410a310) = box27031_15_gram437_run0 :=
  box27031_15_gram437_run0_eq

private def box27031_15_gram437_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram437_run0 0 0 4 7 (-74831993377562) false).map Grid.toRows)
private def box27031_15_gram437_left : Option (Grid 12) := box27031_15_gram437_leftRows.map Grid.ofRows
private theorem box27031_15_gram437_left_eq : splitChild? row27031Orientation.signs box27031_15_gram437_run0 0 0 4 7 (-74831993377562) false = box27031_15_gram437_left := by decide +kernel

private def box27031_15_gram437_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram437_run0 0 0 4 7 (-74831993377562) true).map Grid.toRows)
private def box27031_15_gram437_right : Option (Grid 12) := box27031_15_gram437_rightRows.map Grid.ofRows
private theorem box27031_15_gram437_right_eq : splitChild? row27031Orientation.signs box27031_15_gram437_run0 0 0 4 7 (-74831993377562) true = box27031_15_gram437_right := by decide +kernel

private def box27031_15_gram438_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram437_left.bind (run row27031Orientation.signs 10 0x734187a07140713080a373a0a340a497a4707340))).map Grid.toRows)
private def box27031_15_gram438_run0 : Option (Grid 12) := box27031_15_gram438_run0Rows.map Grid.ofRows
private theorem box27031_15_gram438_run0_eq : (box27031_15_gram437_left.bind (run row27031Orientation.signs 10 0x734187a07140713080a373a0a340a497a4707340)) = box27031_15_gram438_run0 := by decide +kernel

private theorem box27031_15_gram438_run : box27031_15_gram437_left.bind (run row27031Orientation.signs 10 0x734187a07140713080a373a0a340a497a4707340) = box27031_15_gram438_run0 :=
  box27031_15_gram438_run0_eq

private def box27031_15_gram438_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram438_run0 0 0 0 7 (62225845224514) false).map Grid.toRows)
private def box27031_15_gram438_left : Option (Grid 12) := box27031_15_gram438_leftRows.map Grid.ofRows
private theorem box27031_15_gram438_left_eq : splitChild? row27031Orientation.signs box27031_15_gram438_run0 0 0 0 7 (62225845224514) false = box27031_15_gram438_left := by decide +kernel

private def box27031_15_gram438_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram438_run0 0 0 0 7 (62225845224514) true).map Grid.toRows)
private def box27031_15_gram438_right : Option (Grid 12) := box27031_15_gram438_rightRows.map Grid.ofRows
private theorem box27031_15_gram438_right_eq : splitChild? row27031Orientation.signs box27031_15_gram438_run0 0 0 0 7 (62225845224514) true = box27031_15_gram438_right := by decide +kernel

private def box27031_15_gram439_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram438_left.bind (run row27031Orientation.signs 32 0x31949174937292a174a0a480a1807180213073203210a287a97491748273804387a084a074a0a480847082708740213073203210804387a084a0a1402130807387a0a470327073407140))).map Grid.toRows)
private def box27031_15_gram439_run0 : Option (Grid 12) := box27031_15_gram439_run0Rows.map Grid.ofRows
private theorem box27031_15_gram439_run0_eq : (box27031_15_gram438_left.bind (run row27031Orientation.signs 32 0x31949174937292a174a0a480a1807180213073203210a287a97491748273804387a084a074a0a480847082708740213073203210804387a084a0a1402130807387a0a470327073407140)) = box27031_15_gram439_run0 := by decide +kernel

private def box27031_15_gram439_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram439_run0.bind (run row27031Orientation.signs 5 0x31949174937292a174a0))).map Grid.toRows)
private def box27031_15_gram439_run32 : Option (Grid 12) := box27031_15_gram439_run32Rows.map Grid.ofRows
private theorem box27031_15_gram439_run32_eq : (box27031_15_gram439_run0.bind (run row27031Orientation.signs 5 0x31949174937292a174a0)) = box27031_15_gram439_run32 := by decide +kernel

private theorem box27031_15_gram439_run : box27031_15_gram438_left.bind (run row27031Orientation.signs 37 0x31949174937292a174a0a480a1807180213073203210a287a97491748273804387a084a074a0a480847082708740213073203210804387a084a0a1402130807387a0a470327073407140) = box27031_15_gram439_run32 :=
  run_from_eq row27031Orientation.signs 32 5 0x31949174937292a174a0a480a1807180213073203210a287a97491748273804387a084a074a0a480847082708740213073203210804387a084a0a1402130807387a0a470327073407140 box27031_15_gram439_run0_eq (box27031_15_gram439_run32_eq)

def box27031_15_gram439 : Tree 12 := .close 37 0x31949174937292a174a0a480a1807180213073203210a287a97491748273804387a084a074a0a480847082708740213073203210804387a084a0a1402130807387a0a470327073407140
private theorem box27031_15_gram439_checked : box27031_15_gram439.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram438_left = true :=
  Tree.checkToFrom_close_eq box27031_15_gram439_run (by decide +kernel)

private def box27031_15_gram440_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram438_right.bind (run row27031Orientation.signs 20 0xa974804384a0a48090a7a974804384a0a480804384a0a480804384a0804384a09174807373407140))).map Grid.toRows)
private def box27031_15_gram440_run0 : Option (Grid 12) := box27031_15_gram440_run0Rows.map Grid.ofRows
private theorem box27031_15_gram440_run0_eq : (box27031_15_gram438_right.bind (run row27031Orientation.signs 20 0xa974804384a0a48090a7a974804384a0a480804384a0a480804384a0804384a09174807373407140)) = box27031_15_gram440_run0 := by decide +kernel

private theorem box27031_15_gram440_run : box27031_15_gram438_right.bind (run row27031Orientation.signs 20 0xa974804384a0a48090a7a974804384a0a480804384a0a480804384a0804384a09174807373407140) = box27031_15_gram440_run0 :=
  box27031_15_gram440_run0_eq

private def box27031_15_gram440_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram440_run0 0 0 0 10 (-1122318424311) false).map Grid.toRows)
private def box27031_15_gram440_left : Option (Grid 12) := box27031_15_gram440_leftRows.map Grid.ofRows
private theorem box27031_15_gram440_left_eq : splitChild? row27031Orientation.signs box27031_15_gram440_run0 0 0 0 10 (-1122318424311) false = box27031_15_gram440_left := by decide +kernel

private def box27031_15_gram440_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram440_run0 0 0 0 10 (-1122318424311) true).map Grid.toRows)
private def box27031_15_gram440_right : Option (Grid 12) := box27031_15_gram440_rightRows.map Grid.ofRows
private theorem box27031_15_gram440_right_eq : splitChild? row27031Orientation.signs box27031_15_gram440_run0 0 0 0 10 (-1122318424311) true = box27031_15_gram440_right := by decide +kernel

private def box27031_15_gram441_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram440_left.bind (run row27031Orientation.signs 12 0xa970a94090a4a974907292a174a021a0a480a470a270a140))).map Grid.toRows)
private def box27031_15_gram441_run0 : Option (Grid 12) := box27031_15_gram441_run0Rows.map Grid.ofRows
private theorem box27031_15_gram441_run0_eq : (box27031_15_gram440_left.bind (run row27031Orientation.signs 12 0xa970a94090a4a974907292a174a021a0a480a470a270a140)) = box27031_15_gram441_run0 := by decide +kernel

private theorem box27031_15_gram441_run : box27031_15_gram440_left.bind (run row27031Orientation.signs 12 0xa970a94090a4a974907292a174a021a0a480a470a270a140) = box27031_15_gram441_run0 :=
  box27031_15_gram441_run0_eq

def box27031_15_gram441 : Tree 12 := .close 12 0xa970a94090a4a974907292a174a021a0a480a470a270a140
private theorem box27031_15_gram441_checked : box27031_15_gram441.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram440_left = true :=
  Tree.checkToFrom_close_eq box27031_15_gram441_run (by decide +kernel)

private def box27031_15_gram442_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram440_right.bind (run row27031Orientation.signs 21 0x32403210429792a1324142a0a480a94021404297a9748043907292a184a042a021a0a480a180a270a140))).map Grid.toRows)
private def box27031_15_gram442_run0 : Option (Grid 12) := box27031_15_gram442_run0Rows.map Grid.ofRows
private theorem box27031_15_gram442_run0_eq : (box27031_15_gram440_right.bind (run row27031Orientation.signs 21 0x32403210429792a1324142a0a480a94021404297a9748043907292a184a042a021a0a480a180a270a140)) = box27031_15_gram442_run0 := by decide +kernel

private theorem box27031_15_gram442_run : box27031_15_gram440_right.bind (run row27031Orientation.signs 21 0x32403210429792a1324142a0a480a94021404297a9748043907292a184a042a021a0a480a180a270a140) = box27031_15_gram442_run0 :=
  box27031_15_gram442_run0_eq

def box27031_15_gram442 : Tree 12 := .close 21 0x32403210429792a1324142a0a480a94021404297a9748043907292a184a042a021a0a480a180a270a140
private theorem box27031_15_gram442_checked : box27031_15_gram442.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram440_right = true :=
  Tree.checkToFrom_close_eq box27031_15_gram442_run (by decide +kernel)

def box27031_15_gram440 : Tree 12 := .split 20 0xa974804384a0a48090a7a974804384a0a480804384a0a480804384a0804384a09174807373407140 0 10 (-1122318424311) box27031_15_gram441 box27031_15_gram442
private theorem box27031_15_gram440_checked : box27031_15_gram440.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram438_right = true :=
  Tree.checkToFrom_split_eq box27031_15_gram440_run box27031_15_gram440_left_eq box27031_15_gram440_right_eq box27031_15_gram441_checked box27031_15_gram442_checked

def box27031_15_gram438 : Tree 12 := .split 10 0x734187a07140713080a373a0a340a497a4707340 0 7 (62225845224514) box27031_15_gram439 box27031_15_gram440
private theorem box27031_15_gram438_checked : box27031_15_gram438.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram437_left = true :=
  Tree.checkToFrom_split_eq box27031_15_gram438_run box27031_15_gram438_left_eq box27031_15_gram438_right_eq box27031_15_gram439_checked box27031_15_gram440_checked

private def box27031_15_gram443_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram437_right.bind (run row27031Orientation.signs 10 0x40a8804384a0a4838043847087a080a3a340a470))).map Grid.toRows)
private def box27031_15_gram443_run0 : Option (Grid 12) := box27031_15_gram443_run0Rows.map Grid.ofRows
private theorem box27031_15_gram443_run0_eq : (box27031_15_gram437_right.bind (run row27031Orientation.signs 10 0x40a8804384a0a4838043847087a080a3a340a470)) = box27031_15_gram443_run0 := by decide +kernel

private theorem box27031_15_gram443_run : box27031_15_gram437_right.bind (run row27031Orientation.signs 10 0x40a8804384a0a4838043847087a080a3a340a470) = box27031_15_gram443_run0 :=
  box27031_15_gram443_run0_eq

def box27031_15_gram443 : Tree 12 := .close 10 0x40a8804384a0a4838043847087a080a3a340a470
private theorem box27031_15_gram443_checked : box27031_15_gram443.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram437_right = true :=
  Tree.checkToFrom_close_eq box27031_15_gram443_run (by decide +kernel)

def box27031_15_gram437 : Tree 12 := .split 3 0xa430a410a310 4 7 (-74831993377562) box27031_15_gram438 box27031_15_gram443
private theorem box27031_15_gram437_checked : box27031_15_gram437.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram436_left = true :=
  Tree.checkToFrom_split_eq box27031_15_gram437_run box27031_15_gram437_left_eq box27031_15_gram437_right_eq box27031_15_gram438_checked box27031_15_gram443_checked

private def box27031_15_gram444_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram436_right.bind (run row27031Orientation.signs 5 0x71204210213032a0a430))).map Grid.toRows)
private def box27031_15_gram444_run0 : Option (Grid 12) := box27031_15_gram444_run0Rows.map Grid.ofRows
private theorem box27031_15_gram444_run0_eq : (box27031_15_gram436_right.bind (run row27031Orientation.signs 5 0x71204210213032a0a430)) = box27031_15_gram444_run0 := by decide +kernel

private theorem box27031_15_gram444_run : box27031_15_gram436_right.bind (run row27031Orientation.signs 5 0x71204210213032a0a430) = box27031_15_gram444_run0 :=
  box27031_15_gram444_run0_eq

private def box27031_15_gram444_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram444_run0 0 0 4 7 (-74831993377562) false).map Grid.toRows)
private def box27031_15_gram444_left : Option (Grid 12) := box27031_15_gram444_leftRows.map Grid.ofRows
private theorem box27031_15_gram444_left_eq : splitChild? row27031Orientation.signs box27031_15_gram444_run0 0 0 4 7 (-74831993377562) false = box27031_15_gram444_left := by decide +kernel

private def box27031_15_gram444_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram444_run0 0 0 4 7 (-74831993377562) true).map Grid.toRows)
private def box27031_15_gram444_right : Option (Grid 12) := box27031_15_gram444_rightRows.map Grid.ofRows
private theorem box27031_15_gram444_right_eq : splitChild? row27031Orientation.signs box27031_15_gram444_run0 0 0 4 7 (-74831993377562) true = box27031_15_gram444_right := by decide +kernel

private def box27031_15_gram445_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram444_left.bind (run row27031Orientation.signs 5 0x73417130734173407140))).map Grid.toRows)
private def box27031_15_gram445_run0 : Option (Grid 12) := box27031_15_gram445_run0Rows.map Grid.ofRows
private theorem box27031_15_gram445_run0_eq : (box27031_15_gram444_left.bind (run row27031Orientation.signs 5 0x73417130734173407140)) = box27031_15_gram445_run0 := by decide +kernel

private theorem box27031_15_gram445_run : box27031_15_gram444_left.bind (run row27031Orientation.signs 5 0x73417130734173407140) = box27031_15_gram445_run0 :=
  box27031_15_gram445_run0_eq

private def box27031_15_gram445_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram445_run0 0 0 0 7 (62225845224514) false).map Grid.toRows)
private def box27031_15_gram445_left : Option (Grid 12) := box27031_15_gram445_leftRows.map Grid.ofRows
private theorem box27031_15_gram445_left_eq : splitChild? row27031Orientation.signs box27031_15_gram445_run0 0 0 0 7 (62225845224514) false = box27031_15_gram445_left := by decide +kernel

private def box27031_15_gram445_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram445_run0 0 0 0 7 (62225845224514) true).map Grid.toRows)
private def box27031_15_gram445_right : Option (Grid 12) := box27031_15_gram445_rightRows.map Grid.ofRows
private theorem box27031_15_gram445_right_eq : splitChild? row27031Orientation.signs box27031_15_gram445_run0 0 0 0 7 (62225845224514) true = box27031_15_gram445_right := by decide +kernel

private def box27031_15_gram446_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram445_left.bind (run row27031Orientation.signs 18 0x80a342312130a3207320321091747130213073203210213032102130a470327073407140))).map Grid.toRows)
private def box27031_15_gram446_run0 : Option (Grid 12) := box27031_15_gram446_run0Rows.map Grid.ofRows
private theorem box27031_15_gram446_run0_eq : (box27031_15_gram445_left.bind (run row27031Orientation.signs 18 0x80a342312130a3207320321091747130213073203210213032102130a470327073407140)) = box27031_15_gram446_run0 := by decide +kernel

private theorem box27031_15_gram446_run : box27031_15_gram445_left.bind (run row27031Orientation.signs 18 0x80a342312130a3207320321091747130213073203210213032102130a470327073407140) = box27031_15_gram446_run0 :=
  box27031_15_gram446_run0_eq

private def box27031_15_gram446_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram446_run0 0 0 0 10 (45228023625717) false).map Grid.toRows)
private def box27031_15_gram446_left : Option (Grid 12) := box27031_15_gram446_leftRows.map Grid.ofRows
private theorem box27031_15_gram446_left_eq : splitChild? row27031Orientation.signs box27031_15_gram446_run0 0 0 0 10 (45228023625717) false = box27031_15_gram446_left := by decide +kernel

private def box27031_15_gram446_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram446_run0 0 0 0 10 (45228023625717) true).map Grid.toRows)
private def box27031_15_gram446_right : Option (Grid 12) := box27031_15_gram446_rightRows.map Grid.ofRows
private theorem box27031_15_gram446_right_eq : splitChild? row27031Orientation.signs box27031_15_gram446_run0 0 0 0 10 (45228023625717) true = box27031_15_gram446_right := by decide +kernel

private def box27031_15_gram447_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram446_left.bind (run row27031Orientation.signs 32 0x43203210429792a14231a180a2403240423021304297a974804392a184a0a480a18032404297a974804392a184a0a480a180a974807387a0a4808470807387a0807387a0a240a140807387a0a470))).map Grid.toRows)
private def box27031_15_gram447_run0 : Option (Grid 12) := box27031_15_gram447_run0Rows.map Grid.ofRows
private theorem box27031_15_gram447_run0_eq : (box27031_15_gram446_left.bind (run row27031Orientation.signs 32 0x43203210429792a14231a180a2403240423021304297a974804392a184a0a480a18032404297a974804392a184a0a480a180a974807387a0a4808470807387a0807387a0a240a140807387a0a470)) = box27031_15_gram447_run0 := by decide +kernel

private def box27031_15_gram447_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram447_run0.bind (run row27031Orientation.signs 7 0x43203210429792a14231a180a240))).map Grid.toRows)
private def box27031_15_gram447_run32 : Option (Grid 12) := box27031_15_gram447_run32Rows.map Grid.ofRows
private theorem box27031_15_gram447_run32_eq : (box27031_15_gram447_run0.bind (run row27031Orientation.signs 7 0x43203210429792a14231a180a240)) = box27031_15_gram447_run32 := by decide +kernel

private theorem box27031_15_gram447_run : box27031_15_gram446_left.bind (run row27031Orientation.signs 39 0x43203210429792a14231a180a2403240423021304297a974804392a184a0a480a18032404297a974804392a184a0a480a180a974807387a0a4808470807387a0807387a0a240a140807387a0a470) = box27031_15_gram447_run32 :=
  run_from_eq row27031Orientation.signs 32 7 0x43203210429792a14231a180a2403240423021304297a974804392a184a0a480a18032404297a974804392a184a0a480a180a974807387a0a4808470807387a0807387a0a240a140807387a0a470 box27031_15_gram447_run0_eq (box27031_15_gram447_run32_eq)

def box27031_15_gram447 : Tree 12 := .close 39 0x43203210429792a14231a180a2403240423021304297a974804392a184a0a480a18032404297a974804392a184a0a480a180a974807387a0a4808470807387a0807387a0a240a140807387a0a470
private theorem box27031_15_gram447_checked : box27031_15_gram447.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram446_left = true :=
  Tree.checkToFrom_close_eq box27031_15_gram447_run (by decide +kernel)

private def box27031_15_gram448_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram446_right.bind (run row27031Orientation.signs 20 0xa054a451504154a050a4a45154212130a1203210523121303240429792a7a9745471a451a240a120))).map Grid.toRows)
private def box27031_15_gram448_run0 : Option (Grid 12) := box27031_15_gram448_run0Rows.map Grid.ofRows
private theorem box27031_15_gram448_run0_eq : (box27031_15_gram446_right.bind (run row27031Orientation.signs 20 0xa054a451504154a050a4a45154212130a1203210523121303240429792a7a9745471a451a240a120)) = box27031_15_gram448_run0 := by decide +kernel

private theorem box27031_15_gram448_run : box27031_15_gram446_right.bind (run row27031Orientation.signs 20 0xa054a451504154a050a4a45154212130a1203210523121303240429792a7a9745471a451a240a120) = box27031_15_gram448_run0 :=
  box27031_15_gram448_run0_eq

def box27031_15_gram448 : Tree 12 := .close 20 0xa054a451504154a050a4a45154212130a1203210523121303240429792a7a9745471a451a240a120
private theorem box27031_15_gram448_checked : box27031_15_gram448.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram446_right = true :=
  Tree.checkToFrom_close_eq box27031_15_gram448_run (by decide +kernel)

def box27031_15_gram446 : Tree 12 := .split 18 0x80a342312130a3207320321091747130213073203210213032102130a470327073407140 0 10 (45228023625717) box27031_15_gram447 box27031_15_gram448
private theorem box27031_15_gram446_checked : box27031_15_gram446.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram445_left = true :=
  Tree.checkToFrom_split_eq box27031_15_gram446_run box27031_15_gram446_left_eq box27031_15_gram446_right_eq box27031_15_gram447_checked box27031_15_gram448_checked

private theorem box27031_15_gram449_run : box27031_15_gram445_right.bind (run row27031Orientation.signs 0 0x0) = box27031_15_gram445_right :=
  run_from_zero row27031Orientation.signs 0 box27031_15_gram445_right

private def box27031_15_gram449_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram445_right 0 0 0 10 (45228023625717) false).map Grid.toRows)
private def box27031_15_gram449_left : Option (Grid 12) := box27031_15_gram449_leftRows.map Grid.ofRows
private theorem box27031_15_gram449_left_eq : splitChild? row27031Orientation.signs box27031_15_gram445_right 0 0 0 10 (45228023625717) false = box27031_15_gram449_left := by decide +kernel

private def box27031_15_gram449_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram445_right 0 0 0 10 (45228023625717) true).map Grid.toRows)
private def box27031_15_gram449_right : Option (Grid 12) := box27031_15_gram449_rightRows.map Grid.ofRows
private theorem box27031_15_gram449_right_eq : splitChild? row27031Orientation.signs box27031_15_gram445_right 0 0 0 10 (45228023625717) true = box27031_15_gram449_right := by decide +kernel

private def box27031_15_gram450_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram449_left.bind (run row27031Orientation.signs 3 0x42a0a470a270))).map Grid.toRows)
private def box27031_15_gram450_run0 : Option (Grid 12) := box27031_15_gram450_run0Rows.map Grid.ofRows
private theorem box27031_15_gram450_run0_eq : (box27031_15_gram449_left.bind (run row27031Orientation.signs 3 0x42a0a470a270)) = box27031_15_gram450_run0 := by decide +kernel

private theorem box27031_15_gram450_run : box27031_15_gram449_left.bind (run row27031Orientation.signs 3 0x42a0a470a270) = box27031_15_gram450_run0 :=
  box27031_15_gram450_run0_eq

private def box27031_15_gram450_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram450_run0 0 0 4 7 (-97309804089542) false).map Grid.toRows)
private def box27031_15_gram450_left : Option (Grid 12) := box27031_15_gram450_leftRows.map Grid.ofRows
private theorem box27031_15_gram450_left_eq : splitChild? row27031Orientation.signs box27031_15_gram450_run0 0 0 4 7 (-97309804089542) false = box27031_15_gram450_left := by decide +kernel

private def box27031_15_gram450_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram450_run0 0 0 4 7 (-97309804089542) true).map Grid.toRows)
private def box27031_15_gram450_right : Option (Grid 12) := box27031_15_gram450_rightRows.map Grid.ofRows
private theorem box27031_15_gram450_right_eq : splitChild? row27031Orientation.signs box27031_15_gram450_run0 0 0 4 7 (-97309804089542) true = box27031_15_gram450_right := by decide +kernel

private def box27031_15_gram451_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram450_left.bind (run row27031Orientation.signs 5 0x7420429792a7a974a470))).map Grid.toRows)
private def box27031_15_gram451_run0 : Option (Grid 12) := box27031_15_gram451_run0Rows.map Grid.ofRows
private theorem box27031_15_gram451_run0_eq : (box27031_15_gram450_left.bind (run row27031Orientation.signs 5 0x7420429792a7a974a470)) = box27031_15_gram451_run0 := by decide +kernel

private theorem box27031_15_gram451_run : box27031_15_gram450_left.bind (run row27031Orientation.signs 5 0x7420429792a7a974a470) = box27031_15_gram451_run0 :=
  box27031_15_gram451_run0_eq

def box27031_15_gram451 : Tree 12 := .close 5 0x7420429792a7a974a470
private theorem box27031_15_gram451_checked : box27031_15_gram451.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram450_left = true :=
  Tree.checkToFrom_close_eq box27031_15_gram451_run (by decide +kernel)

private def box27031_15_gram452_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram450_right.bind (run row27031Orientation.signs 10 0x7094907290a1a14092a790a7a9749174a4707140))).map Grid.toRows)
private def box27031_15_gram452_run0 : Option (Grid 12) := box27031_15_gram452_run0Rows.map Grid.ofRows
private theorem box27031_15_gram452_run0_eq : (box27031_15_gram450_right.bind (run row27031Orientation.signs 10 0x7094907290a1a14092a790a7a9749174a4707140)) = box27031_15_gram452_run0 := by decide +kernel

private theorem box27031_15_gram452_run : box27031_15_gram450_right.bind (run row27031Orientation.signs 10 0x7094907290a1a14092a790a7a9749174a4707140) = box27031_15_gram452_run0 :=
  box27031_15_gram452_run0_eq

def box27031_15_gram452 : Tree 12 := .close 10 0x7094907290a1a14092a790a7a9749174a4707140
private theorem box27031_15_gram452_checked : box27031_15_gram452.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram450_right = true :=
  Tree.checkToFrom_close_eq box27031_15_gram452_run (by decide +kernel)

def box27031_15_gram450 : Tree 12 := .split 3 0x42a0a470a270 4 7 (-97309804089542) box27031_15_gram451 box27031_15_gram452
private theorem box27031_15_gram450_checked : box27031_15_gram450.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram449_left = true :=
  Tree.checkToFrom_split_eq box27031_15_gram450_run box27031_15_gram450_left_eq box27031_15_gram450_right_eq box27031_15_gram451_checked box27031_15_gram452_checked

private def box27031_15_gram453_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram449_right.bind (run row27031Orientation.signs 1 0xa270))).map Grid.toRows)
private def box27031_15_gram453_run0 : Option (Grid 12) := box27031_15_gram453_run0Rows.map Grid.ofRows
private theorem box27031_15_gram453_run0_eq : (box27031_15_gram449_right.bind (run row27031Orientation.signs 1 0xa270)) = box27031_15_gram453_run0 := by decide +kernel

private theorem box27031_15_gram453_run : box27031_15_gram449_right.bind (run row27031Orientation.signs 1 0xa270) = box27031_15_gram453_run0 :=
  box27031_15_gram453_run0_eq

private def box27031_15_gram453_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram453_run0 0 0 4 7 (-97309804089542) false).map Grid.toRows)
private def box27031_15_gram453_left : Option (Grid 12) := box27031_15_gram453_leftRows.map Grid.ofRows
private theorem box27031_15_gram453_left_eq : splitChild? row27031Orientation.signs box27031_15_gram453_run0 0 0 4 7 (-97309804089542) false = box27031_15_gram453_left := by decide +kernel

private def box27031_15_gram453_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram453_run0 0 0 4 7 (-97309804089542) true).map Grid.toRows)
private def box27031_15_gram453_right : Option (Grid 12) := box27031_15_gram453_rightRows.map Grid.ofRows
private theorem box27031_15_gram453_right_eq : splitChild? row27031Orientation.signs box27031_15_gram453_run0 0 0 4 7 (-97309804089542) true = box27031_15_gram453_right := by decide +kernel

private def box27031_15_gram454_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram453_left.bind (run row27031Orientation.signs 12 0x709490749072903192a790a7a97493749174a47073407140))).map Grid.toRows)
private def box27031_15_gram454_run0 : Option (Grid 12) := box27031_15_gram454_run0Rows.map Grid.ofRows
private theorem box27031_15_gram454_run0_eq : (box27031_15_gram453_left.bind (run row27031Orientation.signs 12 0x709490749072903192a790a7a97493749174a47073407140)) = box27031_15_gram454_run0 := by decide +kernel

private theorem box27031_15_gram454_run : box27031_15_gram453_left.bind (run row27031Orientation.signs 12 0x709490749072903192a790a7a97493749174a47073407140) = box27031_15_gram454_run0 :=
  box27031_15_gram454_run0_eq

def box27031_15_gram454 : Tree 12 := .close 12 0x709490749072903192a790a7a97493749174a47073407140
private theorem box27031_15_gram454_checked : box27031_15_gram454.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram453_left = true :=
  Tree.checkToFrom_close_eq box27031_15_gram454_run (by decide +kernel)

private def box27031_15_gram455_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram453_right.bind (run row27031Orientation.signs 12 0x709490749072903192a790a7a97493749174a47073407140))).map Grid.toRows)
private def box27031_15_gram455_run0 : Option (Grid 12) := box27031_15_gram455_run0Rows.map Grid.ofRows
private theorem box27031_15_gram455_run0_eq : (box27031_15_gram453_right.bind (run row27031Orientation.signs 12 0x709490749072903192a790a7a97493749174a47073407140)) = box27031_15_gram455_run0 := by decide +kernel

private theorem box27031_15_gram455_run : box27031_15_gram453_right.bind (run row27031Orientation.signs 12 0x709490749072903192a790a7a97493749174a47073407140) = box27031_15_gram455_run0 :=
  box27031_15_gram455_run0_eq

def box27031_15_gram455 : Tree 12 := .close 12 0x709490749072903192a790a7a97493749174a47073407140
private theorem box27031_15_gram455_checked : box27031_15_gram455.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram453_right = true :=
  Tree.checkToFrom_close_eq box27031_15_gram455_run (by decide +kernel)

def box27031_15_gram453 : Tree 12 := .split 1 0xa270 4 7 (-97309804089542) box27031_15_gram454 box27031_15_gram455
private theorem box27031_15_gram453_checked : box27031_15_gram453.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram449_right = true :=
  Tree.checkToFrom_split_eq box27031_15_gram453_run box27031_15_gram453_left_eq box27031_15_gram453_right_eq box27031_15_gram454_checked box27031_15_gram455_checked

def box27031_15_gram449 : Tree 12 := .split 0 0x0 0 10 (45228023625717) box27031_15_gram450 box27031_15_gram453
private theorem box27031_15_gram449_checked : box27031_15_gram449.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram445_right = true :=
  Tree.checkToFrom_split_eq box27031_15_gram449_run box27031_15_gram449_left_eq box27031_15_gram449_right_eq box27031_15_gram450_checked box27031_15_gram453_checked

def box27031_15_gram445 : Tree 12 := .split 5 0x73417130734173407140 0 7 (62225845224514) box27031_15_gram446 box27031_15_gram449
private theorem box27031_15_gram445_checked : box27031_15_gram445.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram444_left = true :=
  Tree.checkToFrom_split_eq box27031_15_gram445_run box27031_15_gram445_left_eq box27031_15_gram445_right_eq box27031_15_gram446_checked box27031_15_gram449_checked

private def box27031_15_gram456_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram444_right.bind (run row27031Orientation.signs 25 0x9143934142313210914393419143934191439341914393419143904393419143934121309143934132707340917473417140))).map Grid.toRows)
private def box27031_15_gram456_run0 : Option (Grid 12) := box27031_15_gram456_run0Rows.map Grid.ofRows
private theorem box27031_15_gram456_run0_eq : (box27031_15_gram444_right.bind (run row27031Orientation.signs 25 0x9143934142313210914393419143934191439341914393419143904393419143934121309143934132707340917473417140)) = box27031_15_gram456_run0 := by decide +kernel

private theorem box27031_15_gram456_run : box27031_15_gram444_right.bind (run row27031Orientation.signs 25 0x9143934142313210914393419143934191439341914393419143904393419143934121309143934132707340917473417140) = box27031_15_gram456_run0 :=
  box27031_15_gram456_run0_eq

private def box27031_15_gram456_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram456_run0 0 0 0 7 (62225845224514) false).map Grid.toRows)
private def box27031_15_gram456_left : Option (Grid 12) := box27031_15_gram456_leftRows.map Grid.ofRows
private theorem box27031_15_gram456_left_eq : splitChild? row27031Orientation.signs box27031_15_gram456_run0 0 0 0 7 (62225845224514) false = box27031_15_gram456_left := by decide +kernel

private def box27031_15_gram456_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram456_run0 0 0 0 7 (62225845224514) true).map Grid.toRows)
private def box27031_15_gram456_right : Option (Grid 12) := box27031_15_gram456_rightRows.map Grid.ofRows
private theorem box27031_15_gram456_right_eq : splitChild? row27031Orientation.signs box27031_15_gram456_run0 0 0 0 7 (62225845224514) true = box27031_15_gram456_right := by decide +kernel

private def box27031_15_gram457_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram456_left.bind (run row27031Orientation.signs 8 0x74214230713073203210213032707340))).map Grid.toRows)
private def box27031_15_gram457_run0 : Option (Grid 12) := box27031_15_gram457_run0Rows.map Grid.ofRows
private theorem box27031_15_gram457_run0_eq : (box27031_15_gram456_left.bind (run row27031Orientation.signs 8 0x74214230713073203210213032707340)) = box27031_15_gram457_run0 := by decide +kernel

private theorem box27031_15_gram457_run : box27031_15_gram456_left.bind (run row27031Orientation.signs 8 0x74214230713073203210213032707340) = box27031_15_gram457_run0 :=
  box27031_15_gram457_run0_eq

def box27031_15_gram457 : Tree 12 := .close 8 0x74214230713073203210213032707340
private theorem box27031_15_gram457_checked : box27031_15_gram457.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram456_left = true :=
  Tree.checkToFrom_close_eq box27031_15_gram457_run (by decide +kernel)

private def box27031_15_gram458_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram456_right.bind (run row27031Orientation.signs 32 0x9143934191409130904190319340914390729231903193409143907292319031934091439072923190319340914390729231903193409143907293419231903121303210914393412130321091439341213032109143934121303210914393412130917491439341327073407140))).map Grid.toRows)
private def box27031_15_gram458_run0 : Option (Grid 12) := box27031_15_gram458_run0Rows.map Grid.ofRows
private theorem box27031_15_gram458_run0_eq : (box27031_15_gram456_right.bind (run row27031Orientation.signs 32 0x9143934191409130904190319340914390729231903193409143907292319031934091439072923190319340914390729231903193409143907293419231903121303210914393412130321091439341213032109143934121303210914393412130917491439341327073407140)) = box27031_15_gram458_run0 := by decide +kernel

private def box27031_15_gram458_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram458_run0.bind (run row27031Orientation.signs 23 0x91439341914091309041903193409143907292319031934091439072923190319340914390729231903193409143))).map Grid.toRows)
private def box27031_15_gram458_run32 : Option (Grid 12) := box27031_15_gram458_run32Rows.map Grid.ofRows
private theorem box27031_15_gram458_run32_eq : (box27031_15_gram458_run0.bind (run row27031Orientation.signs 23 0x91439341914091309041903193409143907292319031934091439072923190319340914390729231903193409143)) = box27031_15_gram458_run32 := by decide +kernel

private theorem box27031_15_gram458_run : box27031_15_gram456_right.bind (run row27031Orientation.signs 55 0x9143934191409130904190319340914390729231903193409143907292319031934091439072923190319340914390729231903193409143907293419231903121303210914393412130321091439341213032109143934121303210914393412130917491439341327073407140) = box27031_15_gram458_run32 :=
  run_from_eq row27031Orientation.signs 32 23 0x9143934191409130904190319340914390729231903193409143907292319031934091439072923190319340914390729231903193409143907293419231903121303210914393412130321091439341213032109143934121303210914393412130917491439341327073407140 box27031_15_gram458_run0_eq (box27031_15_gram458_run32_eq)

def box27031_15_gram458 : Tree 12 := .close 55 0x9143934191409130904190319340914390729231903193409143907292319031934091439072923190319340914390729231903193409143907293419231903121303210914393412130321091439341213032109143934121303210914393412130917491439341327073407140
private theorem box27031_15_gram458_checked : box27031_15_gram458.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram456_right = true :=
  Tree.checkToFrom_close_eq box27031_15_gram458_run (by decide +kernel)

def box27031_15_gram456 : Tree 12 := .split 25 0x9143934142313210914393419143934191439341914393419143904393419143934121309143934132707340917473417140 0 7 (62225845224514) box27031_15_gram457 box27031_15_gram458
private theorem box27031_15_gram456_checked : box27031_15_gram456.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram444_right = true :=
  Tree.checkToFrom_split_eq box27031_15_gram456_run box27031_15_gram456_left_eq box27031_15_gram456_right_eq box27031_15_gram457_checked box27031_15_gram458_checked

def box27031_15_gram444 : Tree 12 := .split 5 0x71204210213032a0a430 4 7 (-74831993377562) box27031_15_gram445 box27031_15_gram456
private theorem box27031_15_gram444_checked : box27031_15_gram444.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram436_right = true :=
  Tree.checkToFrom_split_eq box27031_15_gram444_run box27031_15_gram444_left_eq box27031_15_gram444_right_eq box27031_15_gram445_checked box27031_15_gram456_checked

def box27031_15_gram436 : Tree 12 := .split 0 0x0 0 10 (22052852600703) box27031_15_gram437 box27031_15_gram444
private theorem box27031_15_gram436_checked : box27031_15_gram436.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram435_left = true :=
  Tree.checkToFrom_split_eq box27031_15_gram436_run box27031_15_gram436_left_eq box27031_15_gram436_right_eq box27031_15_gram437_checked box27031_15_gram444_checked

private theorem box27031_15_gram459_run : box27031_15_gram435_right.bind (run row27031Orientation.signs 0 0x0) = box27031_15_gram435_right :=
  run_from_zero row27031Orientation.signs 0 box27031_15_gram435_right

private def box27031_15_gram459_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram435_right 0 0 0 10 (22052852600703) false).map Grid.toRows)
private def box27031_15_gram459_left : Option (Grid 12) := box27031_15_gram459_leftRows.map Grid.ofRows
private theorem box27031_15_gram459_left_eq : splitChild? row27031Orientation.signs box27031_15_gram435_right 0 0 0 10 (22052852600703) false = box27031_15_gram459_left := by decide +kernel

private def box27031_15_gram459_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram435_right 0 0 0 10 (22052852600703) true).map Grid.toRows)
private def box27031_15_gram459_right : Option (Grid 12) := box27031_15_gram459_rightRows.map Grid.ofRows
private theorem box27031_15_gram459_right_eq : splitChild? row27031Orientation.signs box27031_15_gram435_right 0 0 0 10 (22052852600703) true = box27031_15_gram459_right := by decide +kernel

private def box27031_15_gram460_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram459_left.bind (run row27031Orientation.signs 3 0x70a273a0a430))).map Grid.toRows)
private def box27031_15_gram460_run0 : Option (Grid 12) := box27031_15_gram460_run0Rows.map Grid.ofRows
private theorem box27031_15_gram460_run0_eq : (box27031_15_gram459_left.bind (run row27031Orientation.signs 3 0x70a273a0a430)) = box27031_15_gram460_run0 := by decide +kernel

private theorem box27031_15_gram460_run : box27031_15_gram459_left.bind (run row27031Orientation.signs 3 0x70a273a0a430) = box27031_15_gram460_run0 :=
  box27031_15_gram460_run0_eq

private def box27031_15_gram460_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram460_run0 0 0 4 7 (-74831993377562) false).map Grid.toRows)
private def box27031_15_gram460_left : Option (Grid 12) := box27031_15_gram460_leftRows.map Grid.ofRows
private theorem box27031_15_gram460_left_eq : splitChild? row27031Orientation.signs box27031_15_gram460_run0 0 0 4 7 (-74831993377562) false = box27031_15_gram460_left := by decide +kernel

private def box27031_15_gram460_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram460_run0 0 0 4 7 (-74831993377562) true).map Grid.toRows)
private def box27031_15_gram460_right : Option (Grid 12) := box27031_15_gram460_rightRows.map Grid.ofRows
private theorem box27031_15_gram460_right_eq : splitChild? row27031Orientation.signs box27031_15_gram460_run0 0 0 4 7 (-74831993377562) true = box27031_15_gram460_right := by decide +kernel

private def box27031_15_gram461_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram460_left.bind (run row27031Orientation.signs 1 0x7340))).map Grid.toRows)
private def box27031_15_gram461_run0 : Option (Grid 12) := box27031_15_gram461_run0Rows.map Grid.ofRows
private theorem box27031_15_gram461_run0_eq : (box27031_15_gram460_left.bind (run row27031Orientation.signs 1 0x7340)) = box27031_15_gram461_run0 := by decide +kernel

private theorem box27031_15_gram461_run : box27031_15_gram460_left.bind (run row27031Orientation.signs 1 0x7340) = box27031_15_gram461_run0 :=
  box27031_15_gram461_run0_eq

private def box27031_15_gram461_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram461_run0 0 0 0 7 (126393423230024) false).map Grid.toRows)
private def box27031_15_gram461_left : Option (Grid 12) := box27031_15_gram461_leftRows.map Grid.ofRows
private theorem box27031_15_gram461_left_eq : splitChild? row27031Orientation.signs box27031_15_gram461_run0 0 0 0 7 (126393423230024) false = box27031_15_gram461_left := by decide +kernel

private def box27031_15_gram461_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram461_run0 0 0 0 7 (126393423230024) true).map Grid.toRows)
private def box27031_15_gram461_right : Option (Grid 12) := box27031_15_gram461_rightRows.map Grid.ofRows
private theorem box27031_15_gram461_right_eq : splitChild? row27031Orientation.signs box27031_15_gram461_run0 0 0 0 7 (126393423230024) true = box27031_15_gram461_right := by decide +kernel

private def box27031_15_gram462_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram461_left.bind (run row27031Orientation.signs 3 0x917471407130))).map Grid.toRows)
private def box27031_15_gram462_run0 : Option (Grid 12) := box27031_15_gram462_run0Rows.map Grid.ofRows
private theorem box27031_15_gram462_run0_eq : (box27031_15_gram461_left.bind (run row27031Orientation.signs 3 0x917471407130)) = box27031_15_gram462_run0 := by decide +kernel

private theorem box27031_15_gram462_run : box27031_15_gram461_left.bind (run row27031Orientation.signs 3 0x917471407130) = box27031_15_gram462_run0 :=
  box27031_15_gram462_run0_eq

private def box27031_15_gram462_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram462_run0 0 0 0 10 (-1122318424311) false).map Grid.toRows)
private def box27031_15_gram462_left : Option (Grid 12) := box27031_15_gram462_leftRows.map Grid.ofRows
private theorem box27031_15_gram462_left_eq : splitChild? row27031Orientation.signs box27031_15_gram462_run0 0 0 0 10 (-1122318424311) false = box27031_15_gram462_left := by decide +kernel

private def box27031_15_gram462_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram462_run0 0 0 0 10 (-1122318424311) true).map Grid.toRows)
private def box27031_15_gram462_right : Option (Grid 12) := box27031_15_gram462_rightRows.map Grid.ofRows
private theorem box27031_15_gram462_right_eq : splitChild? row27031Orientation.signs box27031_15_gram462_run0 0 0 0 10 (-1122318424311) true = box27031_15_gram462_right := by decide +kernel

private def box27031_15_gram463_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram462_left.bind (run row27031Orientation.signs 9 0x7420429792a1a97121a0a14042a0a470a270))).map Grid.toRows)
private def box27031_15_gram463_run0 : Option (Grid 12) := box27031_15_gram463_run0Rows.map Grid.ofRows
private theorem box27031_15_gram463_run0_eq : (box27031_15_gram462_left.bind (run row27031Orientation.signs 9 0x7420429792a1a97121a0a14042a0a470a270)) = box27031_15_gram463_run0 := by decide +kernel

private theorem box27031_15_gram463_run : box27031_15_gram462_left.bind (run row27031Orientation.signs 9 0x7420429792a1a97121a0a14042a0a470a270) = box27031_15_gram463_run0 :=
  box27031_15_gram463_run0_eq

def box27031_15_gram463 : Tree 12 := .close 9 0x7420429792a1a97121a0a14042a0a470a270
private theorem box27031_15_gram463_checked : box27031_15_gram463.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram462_left = true :=
  Tree.checkToFrom_close_eq box27031_15_gram463_run (by decide +kernel)

private def box27031_15_gram464_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram462_right.bind (run row27031Orientation.signs 1 0xa270))).map Grid.toRows)
private def box27031_15_gram464_run0 : Option (Grid 12) := box27031_15_gram464_run0Rows.map Grid.ofRows
private theorem box27031_15_gram464_run0_eq : (box27031_15_gram462_right.bind (run row27031Orientation.signs 1 0xa270)) = box27031_15_gram464_run0 := by decide +kernel

private theorem box27031_15_gram464_run : box27031_15_gram462_right.bind (run row27031Orientation.signs 1 0xa270) = box27031_15_gram464_run0 :=
  box27031_15_gram464_run0_eq

private def box27031_15_gram464_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram464_run0 0 0 4 7 (-97309804089542) false).map Grid.toRows)
private def box27031_15_gram464_left : Option (Grid 12) := box27031_15_gram464_leftRows.map Grid.ofRows
private theorem box27031_15_gram464_left_eq : splitChild? row27031Orientation.signs box27031_15_gram464_run0 0 0 4 7 (-97309804089542) false = box27031_15_gram464_left := by decide +kernel

private def box27031_15_gram464_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram464_run0 0 0 4 7 (-97309804089542) true).map Grid.toRows)
private def box27031_15_gram464_right : Option (Grid 12) := box27031_15_gram464_rightRows.map Grid.ofRows
private theorem box27031_15_gram464_right_eq : splitChild? row27031Orientation.signs box27031_15_gram464_run0 0 0 4 7 (-97309804089542) true = box27031_15_gram464_right := by decide +kernel

private def box27031_15_gram465_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram464_left.bind (run row27031Orientation.signs 10 0x90749072903192a790a7a97493749174a4707340))).map Grid.toRows)
private def box27031_15_gram465_run0 : Option (Grid 12) := box27031_15_gram465_run0Rows.map Grid.ofRows
private theorem box27031_15_gram465_run0_eq : (box27031_15_gram464_left.bind (run row27031Orientation.signs 10 0x90749072903192a790a7a97493749174a4707340)) = box27031_15_gram465_run0 := by decide +kernel

private theorem box27031_15_gram465_run : box27031_15_gram464_left.bind (run row27031Orientation.signs 10 0x90749072903192a790a7a97493749174a4707340) = box27031_15_gram465_run0 :=
  box27031_15_gram465_run0_eq

def box27031_15_gram465 : Tree 12 := .close 10 0x90749072903192a790a7a97493749174a4707340
private theorem box27031_15_gram465_checked : box27031_15_gram465.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram464_left = true :=
  Tree.checkToFrom_close_eq box27031_15_gram465_run (by decide +kernel)

private def box27031_15_gram466_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram464_right.bind (run row27031Orientation.signs 5 0x74204297927442a0a470))).map Grid.toRows)
private def box27031_15_gram466_run0 : Option (Grid 12) := box27031_15_gram466_run0Rows.map Grid.ofRows
private theorem box27031_15_gram466_run0_eq : (box27031_15_gram464_right.bind (run row27031Orientation.signs 5 0x74204297927442a0a470)) = box27031_15_gram466_run0 := by decide +kernel

private theorem box27031_15_gram466_run : box27031_15_gram464_right.bind (run row27031Orientation.signs 5 0x74204297927442a0a470) = box27031_15_gram466_run0 :=
  box27031_15_gram466_run0_eq

def box27031_15_gram466 : Tree 12 := .close 5 0x74204297927442a0a470
private theorem box27031_15_gram466_checked : box27031_15_gram466.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram464_right = true :=
  Tree.checkToFrom_close_eq box27031_15_gram466_run (by decide +kernel)

def box27031_15_gram464 : Tree 12 := .split 1 0xa270 4 7 (-97309804089542) box27031_15_gram465 box27031_15_gram466
private theorem box27031_15_gram464_checked : box27031_15_gram464.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram462_right = true :=
  Tree.checkToFrom_split_eq box27031_15_gram464_run box27031_15_gram464_left_eq box27031_15_gram464_right_eq box27031_15_gram465_checked box27031_15_gram466_checked

def box27031_15_gram462 : Tree 12 := .split 3 0x917471407130 0 10 (-1122318424311) box27031_15_gram463 box27031_15_gram464
private theorem box27031_15_gram462_checked : box27031_15_gram462.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram461_left = true :=
  Tree.checkToFrom_split_eq box27031_15_gram462_run box27031_15_gram462_left_eq box27031_15_gram462_right_eq box27031_15_gram463_checked box27031_15_gram464_checked

private theorem box27031_15_gram467_run : box27031_15_gram461_right.bind (run row27031Orientation.signs 0 0x0) = box27031_15_gram461_right :=
  run_from_zero row27031Orientation.signs 0 box27031_15_gram461_right

private def box27031_15_gram467_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram461_right 0 0 0 10 (-1122318424311) false).map Grid.toRows)
private def box27031_15_gram467_left : Option (Grid 12) := box27031_15_gram467_leftRows.map Grid.ofRows
private theorem box27031_15_gram467_left_eq : splitChild? row27031Orientation.signs box27031_15_gram461_right 0 0 0 10 (-1122318424311) false = box27031_15_gram467_left := by decide +kernel

private def box27031_15_gram467_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram461_right 0 0 0 10 (-1122318424311) true).map Grid.toRows)
private def box27031_15_gram467_right : Option (Grid 12) := box27031_15_gram467_rightRows.map Grid.ofRows
private theorem box27031_15_gram467_right_eq : splitChild? row27031Orientation.signs box27031_15_gram461_right 0 0 0 10 (-1122318424311) true = box27031_15_gram467_right := by decide +kernel

private def box27031_15_gram468_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram467_left.bind (run row27031Orientation.signs 1 0xa270))).map Grid.toRows)
private def box27031_15_gram468_run0 : Option (Grid 12) := box27031_15_gram468_run0Rows.map Grid.ofRows
private theorem box27031_15_gram468_run0_eq : (box27031_15_gram467_left.bind (run row27031Orientation.signs 1 0xa270)) = box27031_15_gram468_run0 := by decide +kernel

private theorem box27031_15_gram468_run : box27031_15_gram467_left.bind (run row27031Orientation.signs 1 0xa270) = box27031_15_gram468_run0 :=
  box27031_15_gram468_run0_eq

private def box27031_15_gram468_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram468_run0 0 0 4 7 (-97309804089542) false).map Grid.toRows)
private def box27031_15_gram468_left : Option (Grid 12) := box27031_15_gram468_leftRows.map Grid.ofRows
private theorem box27031_15_gram468_left_eq : splitChild? row27031Orientation.signs box27031_15_gram468_run0 0 0 4 7 (-97309804089542) false = box27031_15_gram468_left := by decide +kernel

private def box27031_15_gram468_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram468_run0 0 0 4 7 (-97309804089542) true).map Grid.toRows)
private def box27031_15_gram468_right : Option (Grid 12) := box27031_15_gram468_rightRows.map Grid.ofRows
private theorem box27031_15_gram468_right_eq : splitChild? row27031Orientation.signs box27031_15_gram468_run0 0 0 4 7 (-97309804089542) true = box27031_15_gram468_right := by decide +kernel

private def box27031_15_gram469_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram468_left.bind (run row27031Orientation.signs 6 0x7420429792a7a97442a0a470))).map Grid.toRows)
private def box27031_15_gram469_run0 : Option (Grid 12) := box27031_15_gram469_run0Rows.map Grid.ofRows
private theorem box27031_15_gram469_run0_eq : (box27031_15_gram468_left.bind (run row27031Orientation.signs 6 0x7420429792a7a97442a0a470)) = box27031_15_gram469_run0 := by decide +kernel

private theorem box27031_15_gram469_run : box27031_15_gram468_left.bind (run row27031Orientation.signs 6 0x7420429792a7a97442a0a470) = box27031_15_gram469_run0 :=
  box27031_15_gram469_run0_eq

def box27031_15_gram469 : Tree 12 := .close 6 0x7420429792a7a97442a0a470
private theorem box27031_15_gram469_checked : box27031_15_gram469.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram468_left = true :=
  Tree.checkToFrom_close_eq box27031_15_gram469_run (by decide +kernel)

private def box27031_15_gram470_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram468_right.bind (run row27031Orientation.signs 5 0x74204297927442a0a470))).map Grid.toRows)
private def box27031_15_gram470_run0 : Option (Grid 12) := box27031_15_gram470_run0Rows.map Grid.ofRows
private theorem box27031_15_gram470_run0_eq : (box27031_15_gram468_right.bind (run row27031Orientation.signs 5 0x74204297927442a0a470)) = box27031_15_gram470_run0 := by decide +kernel

private theorem box27031_15_gram470_run : box27031_15_gram468_right.bind (run row27031Orientation.signs 5 0x74204297927442a0a470) = box27031_15_gram470_run0 :=
  box27031_15_gram470_run0_eq

def box27031_15_gram470 : Tree 12 := .close 5 0x74204297927442a0a470
private theorem box27031_15_gram470_checked : box27031_15_gram470.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram468_right = true :=
  Tree.checkToFrom_close_eq box27031_15_gram470_run (by decide +kernel)

def box27031_15_gram468 : Tree 12 := .split 1 0xa270 4 7 (-97309804089542) box27031_15_gram469 box27031_15_gram470
private theorem box27031_15_gram468_checked : box27031_15_gram468.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram467_left = true :=
  Tree.checkToFrom_split_eq box27031_15_gram468_run box27031_15_gram468_left_eq box27031_15_gram468_right_eq box27031_15_gram469_checked box27031_15_gram470_checked

private def box27031_15_gram471_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram467_right.bind (run row27031Orientation.signs 5 0x42a0a470a27070a2a270))).map Grid.toRows)
private def box27031_15_gram471_run0 : Option (Grid 12) := box27031_15_gram471_run0Rows.map Grid.ofRows
private theorem box27031_15_gram471_run0_eq : (box27031_15_gram467_right.bind (run row27031Orientation.signs 5 0x42a0a470a27070a2a270)) = box27031_15_gram471_run0 := by decide +kernel

private theorem box27031_15_gram471_run : box27031_15_gram467_right.bind (run row27031Orientation.signs 5 0x42a0a470a27070a2a270) = box27031_15_gram471_run0 :=
  box27031_15_gram471_run0_eq

private def box27031_15_gram471_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram471_run0 0 0 4 7 (-97309804089542) false).map Grid.toRows)
private def box27031_15_gram471_left : Option (Grid 12) := box27031_15_gram471_leftRows.map Grid.ofRows
private theorem box27031_15_gram471_left_eq : splitChild? row27031Orientation.signs box27031_15_gram471_run0 0 0 4 7 (-97309804089542) false = box27031_15_gram471_left := by decide +kernel

private def box27031_15_gram471_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram471_run0 0 0 4 7 (-97309804089542) true).map Grid.toRows)
private def box27031_15_gram471_right : Option (Grid 12) := box27031_15_gram471_rightRows.map Grid.ofRows
private theorem box27031_15_gram471_right_eq : splitChild? row27031Orientation.signs box27031_15_gram471_run0 0 0 4 7 (-97309804089542) true = box27031_15_gram471_right := by decide +kernel

private def box27031_15_gram472_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram471_left.bind (run row27031Orientation.signs 4 0x7420429792744270))).map Grid.toRows)
private def box27031_15_gram472_run0 : Option (Grid 12) := box27031_15_gram472_run0Rows.map Grid.ofRows
private theorem box27031_15_gram472_run0_eq : (box27031_15_gram471_left.bind (run row27031Orientation.signs 4 0x7420429792744270)) = box27031_15_gram472_run0 := by decide +kernel

private theorem box27031_15_gram472_run : box27031_15_gram471_left.bind (run row27031Orientation.signs 4 0x7420429792744270) = box27031_15_gram472_run0 :=
  box27031_15_gram472_run0_eq

def box27031_15_gram472 : Tree 12 := .close 4 0x7420429792744270
private theorem box27031_15_gram472_checked : box27031_15_gram472.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram471_left = true :=
  Tree.checkToFrom_close_eq box27031_15_gram472_run (by decide +kernel)

private def box27031_15_gram473_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram471_right.bind (run row27031Orientation.signs 4 0x4297927442a0a470))).map Grid.toRows)
private def box27031_15_gram473_run0 : Option (Grid 12) := box27031_15_gram473_run0Rows.map Grid.ofRows
private theorem box27031_15_gram473_run0_eq : (box27031_15_gram471_right.bind (run row27031Orientation.signs 4 0x4297927442a0a470)) = box27031_15_gram473_run0 := by decide +kernel

private theorem box27031_15_gram473_run : box27031_15_gram471_right.bind (run row27031Orientation.signs 4 0x4297927442a0a470) = box27031_15_gram473_run0 :=
  box27031_15_gram473_run0_eq

def box27031_15_gram473 : Tree 12 := .close 4 0x4297927442a0a470
private theorem box27031_15_gram473_checked : box27031_15_gram473.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram471_right = true :=
  Tree.checkToFrom_close_eq box27031_15_gram473_run (by decide +kernel)

def box27031_15_gram471 : Tree 12 := .split 5 0x42a0a470a27070a2a270 4 7 (-97309804089542) box27031_15_gram472 box27031_15_gram473
private theorem box27031_15_gram471_checked : box27031_15_gram471.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram467_right = true :=
  Tree.checkToFrom_split_eq box27031_15_gram471_run box27031_15_gram471_left_eq box27031_15_gram471_right_eq box27031_15_gram472_checked box27031_15_gram473_checked

def box27031_15_gram467 : Tree 12 := .split 0 0x0 0 10 (-1122318424311) box27031_15_gram468 box27031_15_gram471
private theorem box27031_15_gram467_checked : box27031_15_gram467.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram461_right = true :=
  Tree.checkToFrom_split_eq box27031_15_gram467_run box27031_15_gram467_left_eq box27031_15_gram467_right_eq box27031_15_gram468_checked box27031_15_gram471_checked

def box27031_15_gram461 : Tree 12 := .split 1 0x7340 0 7 (126393423230024) box27031_15_gram462 box27031_15_gram467
private theorem box27031_15_gram461_checked : box27031_15_gram461.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram460_left = true :=
  Tree.checkToFrom_split_eq box27031_15_gram461_run box27031_15_gram461_left_eq box27031_15_gram461_right_eq box27031_15_gram462_checked box27031_15_gram467_checked

private theorem box27031_15_gram474_run : box27031_15_gram460_right.bind (run row27031Orientation.signs 0 0x0) = box27031_15_gram460_right :=
  run_from_zero row27031Orientation.signs 0 box27031_15_gram460_right

private def box27031_15_gram474_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram460_right 0 0 0 7 (126393423230024) false).map Grid.toRows)
private def box27031_15_gram474_left : Option (Grid 12) := box27031_15_gram474_leftRows.map Grid.ofRows
private theorem box27031_15_gram474_left_eq : splitChild? row27031Orientation.signs box27031_15_gram460_right 0 0 0 7 (126393423230024) false = box27031_15_gram474_left := by decide +kernel

private def box27031_15_gram474_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram460_right 0 0 0 7 (126393423230024) true).map Grid.toRows)
private def box27031_15_gram474_right : Option (Grid 12) := box27031_15_gram474_rightRows.map Grid.ofRows
private theorem box27031_15_gram474_right_eq : splitChild? row27031Orientation.signs box27031_15_gram460_right 0 0 0 7 (126393423230024) true = box27031_15_gram474_right := by decide +kernel

private def box27031_15_gram475_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram474_left.bind (run row27031Orientation.signs 12 0x937480a34270a34073409174734142a0a470a27071407130))).map Grid.toRows)
private def box27031_15_gram475_run0 : Option (Grid 12) := box27031_15_gram475_run0Rows.map Grid.ofRows
private theorem box27031_15_gram475_run0_eq : (box27031_15_gram474_left.bind (run row27031Orientation.signs 12 0x937480a34270a34073409174734142a0a470a27071407130)) = box27031_15_gram475_run0 := by decide +kernel

private theorem box27031_15_gram475_run : box27031_15_gram474_left.bind (run row27031Orientation.signs 12 0x937480a34270a34073409174734142a0a470a27071407130) = box27031_15_gram475_run0 :=
  box27031_15_gram475_run0_eq

private def box27031_15_gram475_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram475_run0 0 0 0 10 (-1122318424311) false).map Grid.toRows)
private def box27031_15_gram475_left : Option (Grid 12) := box27031_15_gram475_leftRows.map Grid.ofRows
private theorem box27031_15_gram475_left_eq : splitChild? row27031Orientation.signs box27031_15_gram475_run0 0 0 0 10 (-1122318424311) false = box27031_15_gram475_left := by decide +kernel

private def box27031_15_gram475_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram475_run0 0 0 0 10 (-1122318424311) true).map Grid.toRows)
private def box27031_15_gram475_right : Option (Grid 12) := box27031_15_gram475_rightRows.map Grid.ofRows
private theorem box27031_15_gram475_right_eq : splitChild? row27031Orientation.signs box27031_15_gram475_run0 0 0 0 10 (-1122318424311) true = box27031_15_gram475_right := by decide +kernel

private def box27031_15_gram476_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram475_left.bind (run row27031Orientation.signs 10 0x74204297927474a042a0a480804384a0a470a410))).map Grid.toRows)
private def box27031_15_gram476_run0 : Option (Grid 12) := box27031_15_gram476_run0Rows.map Grid.ofRows
private theorem box27031_15_gram476_run0_eq : (box27031_15_gram475_left.bind (run row27031Orientation.signs 10 0x74204297927474a042a0a480804384a0a470a410)) = box27031_15_gram476_run0 := by decide +kernel

private theorem box27031_15_gram476_run : box27031_15_gram475_left.bind (run row27031Orientation.signs 10 0x74204297927474a042a0a480804384a0a470a410) = box27031_15_gram476_run0 :=
  box27031_15_gram476_run0_eq

def box27031_15_gram476 : Tree 12 := .close 10 0x74204297927474a042a0a480804384a0a470a410
private theorem box27031_15_gram476_checked : box27031_15_gram476.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram475_left = true :=
  Tree.checkToFrom_close_eq box27031_15_gram476_run (by decide +kernel)

private def box27031_15_gram477_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram475_right.bind (run row27031Orientation.signs 32 0x9143934191409143907292819081934182a021a0918098409143814380439072934198a084a091a0a480a180a94090a7a97492749143804384a042a0a480804384a0a480a483804384a080739072847187a0927480a3a270a340a140a410a310))).map Grid.toRows)
private def box27031_15_gram477_run0 : Option (Grid 12) := box27031_15_gram477_run0Rows.map Grid.ofRows
private theorem box27031_15_gram477_run0_eq : (box27031_15_gram475_right.bind (run row27031Orientation.signs 32 0x9143934191409143907292819081934182a021a0918098409143814380439072934198a084a091a0a480a180a94090a7a97492749143804384a042a0a480804384a0a480a483804384a080739072847187a0927480a3a270a340a140a410a310)) = box27031_15_gram477_run0 := by decide +kernel

private def box27031_15_gram477_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram477_run0.bind (run row27031Orientation.signs 16 0x9143934191409143907292819081934182a021a0918098409143814380439072))).map Grid.toRows)
private def box27031_15_gram477_run32 : Option (Grid 12) := box27031_15_gram477_run32Rows.map Grid.ofRows
private theorem box27031_15_gram477_run32_eq : (box27031_15_gram477_run0.bind (run row27031Orientation.signs 16 0x9143934191409143907292819081934182a021a0918098409143814380439072)) = box27031_15_gram477_run32 := by decide +kernel

private theorem box27031_15_gram477_run : box27031_15_gram475_right.bind (run row27031Orientation.signs 48 0x9143934191409143907292819081934182a021a0918098409143814380439072934198a084a091a0a480a180a94090a7a97492749143804384a042a0a480804384a0a480a483804384a080739072847187a0927480a3a270a340a140a410a310) = box27031_15_gram477_run32 :=
  run_from_eq row27031Orientation.signs 32 16 0x9143934191409143907292819081934182a021a0918098409143814380439072934198a084a091a0a480a180a94090a7a97492749143804384a042a0a480804384a0a480a483804384a080739072847187a0927480a3a270a340a140a410a310 box27031_15_gram477_run0_eq (box27031_15_gram477_run32_eq)

def box27031_15_gram477 : Tree 12 := .close 48 0x9143934191409143907292819081934182a021a0918098409143814380439072934198a084a091a0a480a180a94090a7a97492749143804384a042a0a480804384a0a480a483804384a080739072847187a0927480a3a270a340a140a410a310
private theorem box27031_15_gram477_checked : box27031_15_gram477.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram475_right = true :=
  Tree.checkToFrom_close_eq box27031_15_gram477_run (by decide +kernel)

def box27031_15_gram475 : Tree 12 := .split 12 0x937480a34270a34073409174734142a0a470a27071407130 0 10 (-1122318424311) box27031_15_gram476 box27031_15_gram477
private theorem box27031_15_gram475_checked : box27031_15_gram475.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram474_left = true :=
  Tree.checkToFrom_split_eq box27031_15_gram475_run box27031_15_gram475_left_eq box27031_15_gram475_right_eq box27031_15_gram476_checked box27031_15_gram477_checked

private def box27031_15_gram478_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram474_right.bind (run row27031Orientation.signs 3 0x907471307320))).map Grid.toRows)
private def box27031_15_gram478_run0 : Option (Grid 12) := box27031_15_gram478_run0Rows.map Grid.ofRows
private theorem box27031_15_gram478_run0_eq : (box27031_15_gram474_right.bind (run row27031Orientation.signs 3 0x907471307320)) = box27031_15_gram478_run0 := by decide +kernel

private theorem box27031_15_gram478_run : box27031_15_gram474_right.bind (run row27031Orientation.signs 3 0x907471307320) = box27031_15_gram478_run0 :=
  box27031_15_gram478_run0_eq

private def box27031_15_gram478_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram478_run0 0 0 0 10 (-1122318424311) false).map Grid.toRows)
private def box27031_15_gram478_left : Option (Grid 12) := box27031_15_gram478_leftRows.map Grid.ofRows
private theorem box27031_15_gram478_left_eq : splitChild? row27031Orientation.signs box27031_15_gram478_run0 0 0 0 10 (-1122318424311) false = box27031_15_gram478_left := by decide +kernel

private def box27031_15_gram478_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram478_run0 0 0 0 10 (-1122318424311) true).map Grid.toRows)
private def box27031_15_gram478_right : Option (Grid 12) := box27031_15_gram478_rightRows.map Grid.ofRows
private theorem box27031_15_gram478_right_eq : splitChild? row27031Orientation.signs box27031_15_gram478_run0 0 0 0 10 (-1122318424311) true = box27031_15_gram478_right := by decide +kernel

private def box27031_15_gram479_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram478_left.bind (run row27031Orientation.signs 32 0x3194918098408143804390729281908184a082a021a0a480a1809180984081438043907298a084a0a94092748043907284a042a0a4809274804384a042a0a480a1409174804384a0a470a2707140804370a284a080a3a270a340a470a430a410))).map Grid.toRows)
private def box27031_15_gram479_run0 : Option (Grid 12) := box27031_15_gram479_run0Rows.map Grid.ofRows
private theorem box27031_15_gram479_run0_eq : (box27031_15_gram478_left.bind (run row27031Orientation.signs 32 0x3194918098408143804390729281908184a082a021a0a480a1809180984081438043907298a084a0a94092748043907284a042a0a4809274804384a042a0a480a1409174804384a0a470a2707140804370a284a080a3a270a340a470a430a410)) = box27031_15_gram479_run0 := by decide +kernel

private def box27031_15_gram479_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram479_run0.bind (run row27031Orientation.signs 16 0x3194918098408143804390729281908184a082a021a0a480a180918098408143))).map Grid.toRows)
private def box27031_15_gram479_run32 : Option (Grid 12) := box27031_15_gram479_run32Rows.map Grid.ofRows
private theorem box27031_15_gram479_run32_eq : (box27031_15_gram479_run0.bind (run row27031Orientation.signs 16 0x3194918098408143804390729281908184a082a021a0a480a180918098408143)) = box27031_15_gram479_run32 := by decide +kernel

private theorem box27031_15_gram479_run : box27031_15_gram478_left.bind (run row27031Orientation.signs 48 0x3194918098408143804390729281908184a082a021a0a480a1809180984081438043907298a084a0a94092748043907284a042a0a4809274804384a042a0a480a1409174804384a0a470a2707140804370a284a080a3a270a340a470a430a410) = box27031_15_gram479_run32 :=
  run_from_eq row27031Orientation.signs 32 16 0x3194918098408143804390729281908184a082a021a0a480a1809180984081438043907298a084a0a94092748043907284a042a0a4809274804384a042a0a480a1409174804384a0a470a2707140804370a284a080a3a270a340a470a430a410 box27031_15_gram479_run0_eq (box27031_15_gram479_run32_eq)

def box27031_15_gram479 : Tree 12 := .close 48 0x3194918098408143804390729281908184a082a021a0a480a1809180984081438043907298a084a0a94092748043907284a042a0a4809274804384a042a0a480a1409174804384a0a470a2707140804370a284a080a3a270a340a470a430a410
private theorem box27031_15_gram479_checked : box27031_15_gram479.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram478_left = true :=
  Tree.checkToFrom_close_eq box27031_15_gram479_run (by decide +kernel)

private def box27031_15_gram480_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram478_right.bind (run row27031Orientation.signs 6 0x70a242a0a470a27070a2a270))).map Grid.toRows)
private def box27031_15_gram480_run0 : Option (Grid 12) := box27031_15_gram480_run0Rows.map Grid.ofRows
private theorem box27031_15_gram480_run0_eq : (box27031_15_gram478_right.bind (run row27031Orientation.signs 6 0x70a242a0a470a27070a2a270)) = box27031_15_gram480_run0 := by decide +kernel

private theorem box27031_15_gram480_run : box27031_15_gram478_right.bind (run row27031Orientation.signs 6 0x70a242a0a470a27070a2a270) = box27031_15_gram480_run0 :=
  box27031_15_gram480_run0_eq

private def box27031_15_gram480_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram480_run0 0 0 4 7 (-52354182665582) false).map Grid.toRows)
private def box27031_15_gram480_left : Option (Grid 12) := box27031_15_gram480_leftRows.map Grid.ofRows
private theorem box27031_15_gram480_left_eq : splitChild? row27031Orientation.signs box27031_15_gram480_run0 0 0 4 7 (-52354182665582) false = box27031_15_gram480_left := by decide +kernel

private def box27031_15_gram480_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram480_run0 0 0 4 7 (-52354182665582) true).map Grid.toRows)
private def box27031_15_gram480_right : Option (Grid 12) := box27031_15_gram480_rightRows.map Grid.ofRows
private theorem box27031_15_gram480_right_eq : splitChild? row27031Orientation.signs box27031_15_gram480_run0 0 0 4 7 (-52354182665582) true = box27031_15_gram480_right := by decide +kernel

private def box27031_15_gram481_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram480_left.bind (run row27031Orientation.signs 3 0x429792744270))).map Grid.toRows)
private def box27031_15_gram481_run0 : Option (Grid 12) := box27031_15_gram481_run0Rows.map Grid.ofRows
private theorem box27031_15_gram481_run0_eq : (box27031_15_gram480_left.bind (run row27031Orientation.signs 3 0x429792744270)) = box27031_15_gram481_run0 := by decide +kernel

private theorem box27031_15_gram481_run : box27031_15_gram480_left.bind (run row27031Orientation.signs 3 0x429792744270) = box27031_15_gram481_run0 :=
  box27031_15_gram481_run0_eq

def box27031_15_gram481 : Tree 12 := .close 3 0x429792744270
private theorem box27031_15_gram481_checked : box27031_15_gram481.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram480_left = true :=
  Tree.checkToFrom_close_eq box27031_15_gram481_run (by decide +kernel)

private def box27031_15_gram482_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram480_right.bind (run row27031Orientation.signs 9 0x914393419140907290419274917490747140))).map Grid.toRows)
private def box27031_15_gram482_run0 : Option (Grid 12) := box27031_15_gram482_run0Rows.map Grid.ofRows
private theorem box27031_15_gram482_run0_eq : (box27031_15_gram480_right.bind (run row27031Orientation.signs 9 0x914393419140907290419274917490747140)) = box27031_15_gram482_run0 := by decide +kernel

private theorem box27031_15_gram482_run : box27031_15_gram480_right.bind (run row27031Orientation.signs 9 0x914393419140907290419274917490747140) = box27031_15_gram482_run0 :=
  box27031_15_gram482_run0_eq

def box27031_15_gram482 : Tree 12 := .close 9 0x914393419140907290419274917490747140
private theorem box27031_15_gram482_checked : box27031_15_gram482.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram480_right = true :=
  Tree.checkToFrom_close_eq box27031_15_gram482_run (by decide +kernel)

def box27031_15_gram480 : Tree 12 := .split 6 0x70a242a0a470a27070a2a270 4 7 (-52354182665582) box27031_15_gram481 box27031_15_gram482
private theorem box27031_15_gram480_checked : box27031_15_gram480.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram478_right = true :=
  Tree.checkToFrom_split_eq box27031_15_gram480_run box27031_15_gram480_left_eq box27031_15_gram480_right_eq box27031_15_gram481_checked box27031_15_gram482_checked

def box27031_15_gram478 : Tree 12 := .split 3 0x907471307320 0 10 (-1122318424311) box27031_15_gram479 box27031_15_gram480
private theorem box27031_15_gram478_checked : box27031_15_gram478.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram474_right = true :=
  Tree.checkToFrom_split_eq box27031_15_gram478_run box27031_15_gram478_left_eq box27031_15_gram478_right_eq box27031_15_gram479_checked box27031_15_gram480_checked

def box27031_15_gram474 : Tree 12 := .split 0 0x0 0 7 (126393423230024) box27031_15_gram475 box27031_15_gram478
private theorem box27031_15_gram474_checked : box27031_15_gram474.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram460_right = true :=
  Tree.checkToFrom_split_eq box27031_15_gram474_run box27031_15_gram474_left_eq box27031_15_gram474_right_eq box27031_15_gram475_checked box27031_15_gram478_checked

def box27031_15_gram460 : Tree 12 := .split 3 0x70a273a0a430 4 7 (-74831993377562) box27031_15_gram461 box27031_15_gram474
private theorem box27031_15_gram460_checked : box27031_15_gram460.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram459_left = true :=
  Tree.checkToFrom_split_eq box27031_15_gram460_run box27031_15_gram460_left_eq box27031_15_gram460_right_eq box27031_15_gram461_checked box27031_15_gram474_checked

private def box27031_15_gram483_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram459_right.bind (run row27031Orientation.signs 9 0x42317130421032107340213070a273a032a0))).map Grid.toRows)
private def box27031_15_gram483_run0 : Option (Grid 12) := box27031_15_gram483_run0Rows.map Grid.ofRows
private theorem box27031_15_gram483_run0_eq : (box27031_15_gram459_right.bind (run row27031Orientation.signs 9 0x42317130421032107340213070a273a032a0)) = box27031_15_gram483_run0 := by decide +kernel

private theorem box27031_15_gram483_run : box27031_15_gram459_right.bind (run row27031Orientation.signs 9 0x42317130421032107340213070a273a032a0) = box27031_15_gram483_run0 :=
  box27031_15_gram483_run0_eq

private def box27031_15_gram483_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram483_run0 0 0 4 7 (-74831993377562) false).map Grid.toRows)
private def box27031_15_gram483_left : Option (Grid 12) := box27031_15_gram483_leftRows.map Grid.ofRows
private theorem box27031_15_gram483_left_eq : splitChild? row27031Orientation.signs box27031_15_gram483_run0 0 0 4 7 (-74831993377562) false = box27031_15_gram483_left := by decide +kernel

private def box27031_15_gram483_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram483_run0 0 0 4 7 (-74831993377562) true).map Grid.toRows)
private def box27031_15_gram483_right : Option (Grid 12) := box27031_15_gram483_rightRows.map Grid.ofRows
private theorem box27031_15_gram483_right_eq : splitChild? row27031Orientation.signs box27031_15_gram483_run0 0 0 4 7 (-74831993377562) true = box27031_15_gram483_right := by decide +kernel

private def box27031_15_gram484_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram483_left.bind (run row27031Orientation.signs 1 0x4297))).map Grid.toRows)
private def box27031_15_gram484_run0 : Option (Grid 12) := box27031_15_gram484_run0Rows.map Grid.ofRows
private theorem box27031_15_gram484_run0_eq : (box27031_15_gram483_left.bind (run row27031Orientation.signs 1 0x4297)) = box27031_15_gram484_run0 := by decide +kernel

private theorem box27031_15_gram484_run : box27031_15_gram483_left.bind (run row27031Orientation.signs 1 0x4297) = box27031_15_gram484_run0 :=
  box27031_15_gram484_run0_eq

private def box27031_15_gram484_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram484_run0 0 0 0 10 (45228023625717) false).map Grid.toRows)
private def box27031_15_gram484_left : Option (Grid 12) := box27031_15_gram484_leftRows.map Grid.ofRows
private theorem box27031_15_gram484_left_eq : splitChild? row27031Orientation.signs box27031_15_gram484_run0 0 0 0 10 (45228023625717) false = box27031_15_gram484_left := by decide +kernel

private def box27031_15_gram484_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram484_run0 0 0 0 10 (45228023625717) true).map Grid.toRows)
private def box27031_15_gram484_right : Option (Grid 12) := box27031_15_gram484_rightRows.map Grid.ofRows
private theorem box27031_15_gram484_right_eq : splitChild? row27031Orientation.signs box27031_15_gram484_run0 0 0 0 10 (45228023625717) true = box27031_15_gram484_right := by decide +kernel

private def box27031_15_gram485_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram484_left.bind (run row27031Orientation.signs 7 0x70a2a27070a2a27070a2a270a430))).map Grid.toRows)
private def box27031_15_gram485_run0 : Option (Grid 12) := box27031_15_gram485_run0Rows.map Grid.ofRows
private theorem box27031_15_gram485_run0_eq : (box27031_15_gram484_left.bind (run row27031Orientation.signs 7 0x70a2a27070a2a27070a2a270a430)) = box27031_15_gram485_run0 := by decide +kernel

private theorem box27031_15_gram485_run : box27031_15_gram484_left.bind (run row27031Orientation.signs 7 0x70a2a27070a2a27070a2a270a430) = box27031_15_gram485_run0 :=
  box27031_15_gram485_run0_eq

private def box27031_15_gram485_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram485_run0 0 0 4 7 (-97309804089542) false).map Grid.toRows)
private def box27031_15_gram485_left : Option (Grid 12) := box27031_15_gram485_leftRows.map Grid.ofRows
private theorem box27031_15_gram485_left_eq : splitChild? row27031Orientation.signs box27031_15_gram485_run0 0 0 4 7 (-97309804089542) false = box27031_15_gram485_left := by decide +kernel

private def box27031_15_gram485_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram485_run0 0 0 4 7 (-97309804089542) true).map Grid.toRows)
private def box27031_15_gram485_right : Option (Grid 12) := box27031_15_gram485_rightRows.map Grid.ofRows
private theorem box27031_15_gram485_right_eq : splitChild? row27031Orientation.signs box27031_15_gram485_run0 0 0 4 7 (-97309804089542) true = box27031_15_gram485_right := by decide +kernel

private def box27031_15_gram486_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram485_left.bind (run row27031Orientation.signs 6 0x7420429792a7a974a4704270))).map Grid.toRows)
private def box27031_15_gram486_run0 : Option (Grid 12) := box27031_15_gram486_run0Rows.map Grid.ofRows
private theorem box27031_15_gram486_run0_eq : (box27031_15_gram485_left.bind (run row27031Orientation.signs 6 0x7420429792a7a974a4704270)) = box27031_15_gram486_run0 := by decide +kernel

private theorem box27031_15_gram486_run : box27031_15_gram485_left.bind (run row27031Orientation.signs 6 0x7420429792a7a974a4704270) = box27031_15_gram486_run0 :=
  box27031_15_gram486_run0_eq

def box27031_15_gram486 : Tree 12 := .close 6 0x7420429792a7a974a4704270
private theorem box27031_15_gram486_checked : box27031_15_gram486.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram485_left = true :=
  Tree.checkToFrom_close_eq box27031_15_gram486_run (by decide +kernel)

private def box27031_15_gram487_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram485_right.bind (run row27031Orientation.signs 15 0x7094907490727042903190a74297a974937492749174a470427073407140))).map Grid.toRows)
private def box27031_15_gram487_run0 : Option (Grid 12) := box27031_15_gram487_run0Rows.map Grid.ofRows
private theorem box27031_15_gram487_run0_eq : (box27031_15_gram485_right.bind (run row27031Orientation.signs 15 0x7094907490727042903190a74297a974937492749174a470427073407140)) = box27031_15_gram487_run0 := by decide +kernel

private theorem box27031_15_gram487_run : box27031_15_gram485_right.bind (run row27031Orientation.signs 15 0x7094907490727042903190a74297a974937492749174a470427073407140) = box27031_15_gram487_run0 :=
  box27031_15_gram487_run0_eq

def box27031_15_gram487 : Tree 12 := .close 15 0x7094907490727042903190a74297a974937492749174a470427073407140
private theorem box27031_15_gram487_checked : box27031_15_gram487.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram485_right = true :=
  Tree.checkToFrom_close_eq box27031_15_gram487_run (by decide +kernel)

def box27031_15_gram485 : Tree 12 := .split 7 0x70a2a27070a2a27070a2a270a430 4 7 (-97309804089542) box27031_15_gram486 box27031_15_gram487
private theorem box27031_15_gram485_checked : box27031_15_gram485.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram484_left = true :=
  Tree.checkToFrom_split_eq box27031_15_gram485_run box27031_15_gram485_left_eq box27031_15_gram485_right_eq box27031_15_gram486_checked box27031_15_gram487_checked

private def box27031_15_gram488_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram484_right.bind (run row27031Orientation.signs 13 0x92a74297a27092a7a97470a2a470a27070a2a27070a2a430a230))).map Grid.toRows)
private def box27031_15_gram488_run0 : Option (Grid 12) := box27031_15_gram488_run0Rows.map Grid.ofRows
private theorem box27031_15_gram488_run0_eq : (box27031_15_gram484_right.bind (run row27031Orientation.signs 13 0x92a74297a27092a7a97470a2a470a27070a2a27070a2a430a230)) = box27031_15_gram488_run0 := by decide +kernel

private theorem box27031_15_gram488_run : box27031_15_gram484_right.bind (run row27031Orientation.signs 13 0x92a74297a27092a7a97470a2a470a27070a2a27070a2a430a230) = box27031_15_gram488_run0 :=
  box27031_15_gram488_run0_eq

private def box27031_15_gram488_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram488_run0 0 0 4 7 (-97309804089542) false).map Grid.toRows)
private def box27031_15_gram488_left : Option (Grid 12) := box27031_15_gram488_leftRows.map Grid.ofRows
private theorem box27031_15_gram488_left_eq : splitChild? row27031Orientation.signs box27031_15_gram488_run0 0 0 4 7 (-97309804089542) false = box27031_15_gram488_left := by decide +kernel

private def box27031_15_gram488_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram488_run0 0 0 4 7 (-97309804089542) true).map Grid.toRows)
private def box27031_15_gram488_right : Option (Grid 12) := box27031_15_gram488_rightRows.map Grid.ofRows
private theorem box27031_15_gram488_right_eq : splitChild? row27031Orientation.signs box27031_15_gram488_run0 0 0 4 7 (-97309804089542) true = box27031_15_gram488_right := by decide +kernel

private def box27031_15_gram489_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram488_left.bind (run row27031Orientation.signs 5 0x429792a4a974a4704270))).map Grid.toRows)
private def box27031_15_gram489_run0 : Option (Grid 12) := box27031_15_gram489_run0Rows.map Grid.ofRows
private theorem box27031_15_gram489_run0_eq : (box27031_15_gram488_left.bind (run row27031Orientation.signs 5 0x429792a4a974a4704270)) = box27031_15_gram489_run0 := by decide +kernel

private theorem box27031_15_gram489_run : box27031_15_gram488_left.bind (run row27031Orientation.signs 5 0x429792a4a974a4704270) = box27031_15_gram489_run0 :=
  box27031_15_gram489_run0_eq

def box27031_15_gram489 : Tree 12 := .close 5 0x429792a4a974a4704270
private theorem box27031_15_gram489_checked : box27031_15_gram489.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram488_left = true :=
  Tree.checkToFrom_close_eq box27031_15_gram489_run (by decide +kernel)

private def box27031_15_gram490_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram488_right.bind (run row27031Orientation.signs 4 0x7420429792744270))).map Grid.toRows)
private def box27031_15_gram490_run0 : Option (Grid 12) := box27031_15_gram490_run0Rows.map Grid.ofRows
private theorem box27031_15_gram490_run0_eq : (box27031_15_gram488_right.bind (run row27031Orientation.signs 4 0x7420429792744270)) = box27031_15_gram490_run0 := by decide +kernel

private theorem box27031_15_gram490_run : box27031_15_gram488_right.bind (run row27031Orientation.signs 4 0x7420429792744270) = box27031_15_gram490_run0 :=
  box27031_15_gram490_run0_eq

def box27031_15_gram490 : Tree 12 := .close 4 0x7420429792744270
private theorem box27031_15_gram490_checked : box27031_15_gram490.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram488_right = true :=
  Tree.checkToFrom_close_eq box27031_15_gram490_run (by decide +kernel)

def box27031_15_gram488 : Tree 12 := .split 13 0x92a74297a27092a7a97470a2a470a27070a2a27070a2a430a230 4 7 (-97309804089542) box27031_15_gram489 box27031_15_gram490
private theorem box27031_15_gram488_checked : box27031_15_gram488.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram484_right = true :=
  Tree.checkToFrom_split_eq box27031_15_gram488_run box27031_15_gram488_left_eq box27031_15_gram488_right_eq box27031_15_gram489_checked box27031_15_gram490_checked

def box27031_15_gram484 : Tree 12 := .split 1 0x4297 0 10 (45228023625717) box27031_15_gram485 box27031_15_gram488
private theorem box27031_15_gram484_checked : box27031_15_gram484.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram483_left = true :=
  Tree.checkToFrom_split_eq box27031_15_gram484_run box27031_15_gram484_left_eq box27031_15_gram484_right_eq box27031_15_gram485_checked box27031_15_gram488_checked

private theorem box27031_15_gram491_run : box27031_15_gram483_right.bind (run row27031Orientation.signs 0 0x0) = box27031_15_gram483_right :=
  run_from_zero row27031Orientation.signs 0 box27031_15_gram483_right

private def box27031_15_gram491_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram483_right 0 0 0 10 (45228023625717) false).map Grid.toRows)
private def box27031_15_gram491_left : Option (Grid 12) := box27031_15_gram491_leftRows.map Grid.ofRows
private theorem box27031_15_gram491_left_eq : splitChild? row27031Orientation.signs box27031_15_gram483_right 0 0 0 10 (45228023625717) false = box27031_15_gram491_left := by decide +kernel

private def box27031_15_gram491_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram483_right 0 0 0 10 (45228023625717) true).map Grid.toRows)
private def box27031_15_gram491_right : Option (Grid 12) := box27031_15_gram491_rightRows.map Grid.ofRows
private theorem box27031_15_gram491_right_eq : splitChild? row27031Orientation.signs box27031_15_gram483_right 0 0 0 10 (45228023625717) true = box27031_15_gram491_right := by decide +kernel

private def box27031_15_gram492_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram491_left.bind (run row27031Orientation.signs 4 0x70a2a27070a2a270))).map Grid.toRows)
private def box27031_15_gram492_run0 : Option (Grid 12) := box27031_15_gram492_run0Rows.map Grid.ofRows
private theorem box27031_15_gram492_run0_eq : (box27031_15_gram491_left.bind (run row27031Orientation.signs 4 0x70a2a27070a2a270)) = box27031_15_gram492_run0 := by decide +kernel

private theorem box27031_15_gram492_run : box27031_15_gram491_left.bind (run row27031Orientation.signs 4 0x70a2a27070a2a270) = box27031_15_gram492_run0 :=
  box27031_15_gram492_run0_eq

private def box27031_15_gram492_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram492_run0 0 0 4 7 (-52354182665582) false).map Grid.toRows)
private def box27031_15_gram492_left : Option (Grid 12) := box27031_15_gram492_leftRows.map Grid.ofRows
private theorem box27031_15_gram492_left_eq : splitChild? row27031Orientation.signs box27031_15_gram492_run0 0 0 4 7 (-52354182665582) false = box27031_15_gram492_left := by decide +kernel

private def box27031_15_gram492_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram492_run0 0 0 4 7 (-52354182665582) true).map Grid.toRows)
private def box27031_15_gram492_right : Option (Grid 12) := box27031_15_gram492_rightRows.map Grid.ofRows
private theorem box27031_15_gram492_right_eq : splitChild? row27031Orientation.signs box27031_15_gram492_run0 0 0 4 7 (-52354182665582) true = box27031_15_gram492_right := by decide +kernel

private def box27031_15_gram493_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram492_left.bind (run row27031Orientation.signs 4 0x7420429792744270))).map Grid.toRows)
private def box27031_15_gram493_run0 : Option (Grid 12) := box27031_15_gram493_run0Rows.map Grid.ofRows
private theorem box27031_15_gram493_run0_eq : (box27031_15_gram492_left.bind (run row27031Orientation.signs 4 0x7420429792744270)) = box27031_15_gram493_run0 := by decide +kernel

private theorem box27031_15_gram493_run : box27031_15_gram492_left.bind (run row27031Orientation.signs 4 0x7420429792744270) = box27031_15_gram493_run0 :=
  box27031_15_gram493_run0_eq

def box27031_15_gram493 : Tree 12 := .close 4 0x7420429792744270
private theorem box27031_15_gram493_checked : box27031_15_gram493.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram492_left = true :=
  Tree.checkToFrom_close_eq box27031_15_gram493_run (by decide +kernel)

private def box27031_15_gram494_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram492_right.bind (run row27031Orientation.signs 13 0x9143934191409072904190319274914393419174907442707140))).map Grid.toRows)
private def box27031_15_gram494_run0 : Option (Grid 12) := box27031_15_gram494_run0Rows.map Grid.ofRows
private theorem box27031_15_gram494_run0_eq : (box27031_15_gram492_right.bind (run row27031Orientation.signs 13 0x9143934191409072904190319274914393419174907442707140)) = box27031_15_gram494_run0 := by decide +kernel

private theorem box27031_15_gram494_run : box27031_15_gram492_right.bind (run row27031Orientation.signs 13 0x9143934191409072904190319274914393419174907442707140) = box27031_15_gram494_run0 :=
  box27031_15_gram494_run0_eq

def box27031_15_gram494 : Tree 12 := .close 13 0x9143934191409072904190319274914393419174907442707140
private theorem box27031_15_gram494_checked : box27031_15_gram494.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram492_right = true :=
  Tree.checkToFrom_close_eq box27031_15_gram494_run (by decide +kernel)

def box27031_15_gram492 : Tree 12 := .split 4 0x70a2a27070a2a270 4 7 (-52354182665582) box27031_15_gram493 box27031_15_gram494
private theorem box27031_15_gram492_checked : box27031_15_gram492.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram491_left = true :=
  Tree.checkToFrom_split_eq box27031_15_gram492_run box27031_15_gram492_left_eq box27031_15_gram492_right_eq box27031_15_gram493_checked box27031_15_gram494_checked

private def box27031_15_gram495_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram491_right.bind (run row27031Orientation.signs 3 0x70a2a27070a2))).map Grid.toRows)
private def box27031_15_gram495_run0 : Option (Grid 12) := box27031_15_gram495_run0Rows.map Grid.ofRows
private theorem box27031_15_gram495_run0_eq : (box27031_15_gram491_right.bind (run row27031Orientation.signs 3 0x70a2a27070a2)) = box27031_15_gram495_run0 := by decide +kernel

private theorem box27031_15_gram495_run : box27031_15_gram491_right.bind (run row27031Orientation.signs 3 0x70a2a27070a2) = box27031_15_gram495_run0 :=
  box27031_15_gram495_run0_eq

private def box27031_15_gram495_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram495_run0 0 0 4 7 (-52354182665582) false).map Grid.toRows)
private def box27031_15_gram495_left : Option (Grid 12) := box27031_15_gram495_leftRows.map Grid.ofRows
private theorem box27031_15_gram495_left_eq : splitChild? row27031Orientation.signs box27031_15_gram495_run0 0 0 4 7 (-52354182665582) false = box27031_15_gram495_left := by decide +kernel

private def box27031_15_gram495_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram495_run0 0 0 4 7 (-52354182665582) true).map Grid.toRows)
private def box27031_15_gram495_right : Option (Grid 12) := box27031_15_gram495_rightRows.map Grid.ofRows
private theorem box27031_15_gram495_right_eq : splitChild? row27031Orientation.signs box27031_15_gram495_run0 0 0 4 7 (-52354182665582) true = box27031_15_gram495_right := by decide +kernel

private def box27031_15_gram496_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram495_left.bind (run row27031Orientation.signs 4 0x7420429792744270))).map Grid.toRows)
private def box27031_15_gram496_run0 : Option (Grid 12) := box27031_15_gram496_run0Rows.map Grid.ofRows
private theorem box27031_15_gram496_run0_eq : (box27031_15_gram495_left.bind (run row27031Orientation.signs 4 0x7420429792744270)) = box27031_15_gram496_run0 := by decide +kernel

private theorem box27031_15_gram496_run : box27031_15_gram495_left.bind (run row27031Orientation.signs 4 0x7420429792744270) = box27031_15_gram496_run0 :=
  box27031_15_gram496_run0_eq

def box27031_15_gram496 : Tree 12 := .close 4 0x7420429792744270
private theorem box27031_15_gram496_checked : box27031_15_gram496.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram495_left = true :=
  Tree.checkToFrom_close_eq box27031_15_gram496_run (by decide +kernel)

private def box27031_15_gram497_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram495_right.bind (run row27031Orientation.signs 22 0x91409143907293419041903192749174914370a290729341a2704270714042979274917470a2a27042707140))).map Grid.toRows)
private def box27031_15_gram497_run0 : Option (Grid 12) := box27031_15_gram497_run0Rows.map Grid.ofRows
private theorem box27031_15_gram497_run0_eq : (box27031_15_gram495_right.bind (run row27031Orientation.signs 22 0x91409143907293419041903192749174914370a290729341a2704270714042979274917470a2a27042707140)) = box27031_15_gram497_run0 := by decide +kernel

private theorem box27031_15_gram497_run : box27031_15_gram495_right.bind (run row27031Orientation.signs 22 0x91409143907293419041903192749174914370a290729341a2704270714042979274917470a2a27042707140) = box27031_15_gram497_run0 :=
  box27031_15_gram497_run0_eq

def box27031_15_gram497 : Tree 12 := .close 22 0x91409143907293419041903192749174914370a290729341a2704270714042979274917470a2a27042707140
private theorem box27031_15_gram497_checked : box27031_15_gram497.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram495_right = true :=
  Tree.checkToFrom_close_eq box27031_15_gram497_run (by decide +kernel)

def box27031_15_gram495 : Tree 12 := .split 3 0x70a2a27070a2 4 7 (-52354182665582) box27031_15_gram496 box27031_15_gram497
private theorem box27031_15_gram495_checked : box27031_15_gram495.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram491_right = true :=
  Tree.checkToFrom_split_eq box27031_15_gram495_run box27031_15_gram495_left_eq box27031_15_gram495_right_eq box27031_15_gram496_checked box27031_15_gram497_checked

def box27031_15_gram491 : Tree 12 := .split 0 0x0 0 10 (45228023625717) box27031_15_gram492 box27031_15_gram495
private theorem box27031_15_gram491_checked : box27031_15_gram491.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram483_right = true :=
  Tree.checkToFrom_split_eq box27031_15_gram491_run box27031_15_gram491_left_eq box27031_15_gram491_right_eq box27031_15_gram492_checked box27031_15_gram495_checked

def box27031_15_gram483 : Tree 12 := .split 9 0x42317130421032107340213070a273a032a0 4 7 (-74831993377562) box27031_15_gram484 box27031_15_gram491
private theorem box27031_15_gram483_checked : box27031_15_gram483.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram459_right = true :=
  Tree.checkToFrom_split_eq box27031_15_gram483_run box27031_15_gram483_left_eq box27031_15_gram483_right_eq box27031_15_gram484_checked box27031_15_gram491_checked

def box27031_15_gram459 : Tree 12 := .split 0 0x0 0 10 (22052852600703) box27031_15_gram460 box27031_15_gram483
private theorem box27031_15_gram459_checked : box27031_15_gram459.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram435_right = true :=
  Tree.checkToFrom_split_eq box27031_15_gram459_run box27031_15_gram459_left_eq box27031_15_gram459_right_eq box27031_15_gram460_checked box27031_15_gram483_checked

def box27031_15_gram435 : Tree 12 := .split 0 0x0 0 7 (94575318495427) box27031_15_gram436 box27031_15_gram459
theorem box27031_15_gram435_checked : box27031_15_gram435.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram355_right = true :=
  Tree.checkToFrom_split_eq box27031_15_gram435_run box27031_15_gram435_left_eq box27031_15_gram435_right_eq box27031_15_gram436_checked box27031_15_gram459_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
