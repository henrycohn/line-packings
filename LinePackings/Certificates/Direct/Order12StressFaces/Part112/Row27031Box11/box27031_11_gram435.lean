module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box11.Bounds

/-! # Gram checks for row 27031 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27031_11_gram435_run : box27031_11_gram357_right.bind (run row27031Orientation.signs 0 0x0) = box27031_11_gram357_right :=
  run_from_zero row27031Orientation.signs 0 box27031_11_gram357_right

private def box27031_11_gram435_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram357_right 0 0 0 7 (91422947199284) false).map Grid.toRows)
private def box27031_11_gram435_left : Option (Grid 12) := box27031_11_gram435_leftRows.map Grid.ofRows
private theorem box27031_11_gram435_left_eq : splitChild? row27031Orientation.signs box27031_11_gram357_right 0 0 0 7 (91422947199284) false = box27031_11_gram435_left := by decide +kernel

private def box27031_11_gram435_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram357_right 0 0 0 7 (91422947199284) true).map Grid.toRows)
private def box27031_11_gram435_right : Option (Grid 12) := box27031_11_gram435_rightRows.map Grid.ofRows
private theorem box27031_11_gram435_right_eq : splitChild? row27031Orientation.signs box27031_11_gram357_right 0 0 0 7 (91422947199284) true = box27031_11_gram435_right := by decide +kernel

private theorem box27031_11_gram436_run : box27031_11_gram435_left.bind (run row27031Orientation.signs 0 0x0) = box27031_11_gram435_left :=
  run_from_zero row27031Orientation.signs 0 box27031_11_gram435_left

private def box27031_11_gram436_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram435_left 0 0 0 10 (25701491096078) false).map Grid.toRows)
private def box27031_11_gram436_left : Option (Grid 12) := box27031_11_gram436_leftRows.map Grid.ofRows
private theorem box27031_11_gram436_left_eq : splitChild? row27031Orientation.signs box27031_11_gram435_left 0 0 0 10 (25701491096078) false = box27031_11_gram436_left := by decide +kernel

private def box27031_11_gram436_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram435_left 0 0 0 10 (25701491096078) true).map Grid.toRows)
private def box27031_11_gram436_right : Option (Grid 12) := box27031_11_gram436_rightRows.map Grid.ofRows
private theorem box27031_11_gram436_right_eq : splitChild? row27031Orientation.signs box27031_11_gram435_left 0 0 0 10 (25701491096078) true = box27031_11_gram436_right := by decide +kernel

private def box27031_11_gram437_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram436_left.bind (run row27031Orientation.signs 5 0x87a080a3a430a410a310))).map Grid.toRows)
private def box27031_11_gram437_run0 : Option (Grid 12) := box27031_11_gram437_run0Rows.map Grid.ofRows
private theorem box27031_11_gram437_run0_eq : (box27031_11_gram436_left.bind (run row27031Orientation.signs 5 0x87a080a3a430a410a310)) = box27031_11_gram437_run0 := by decide +kernel

private theorem box27031_11_gram437_run : box27031_11_gram436_left.bind (run row27031Orientation.signs 5 0x87a080a3a430a410a310) = box27031_11_gram437_run0 :=
  box27031_11_gram437_run0_eq

private def box27031_11_gram437_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram437_run0 0 0 4 7 (-71177256309251) false).map Grid.toRows)
private def box27031_11_gram437_left : Option (Grid 12) := box27031_11_gram437_leftRows.map Grid.ofRows
private theorem box27031_11_gram437_left_eq : splitChild? row27031Orientation.signs box27031_11_gram437_run0 0 0 4 7 (-71177256309251) false = box27031_11_gram437_left := by decide +kernel

private def box27031_11_gram437_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram437_run0 0 0 4 7 (-71177256309251) true).map Grid.toRows)
private def box27031_11_gram437_right : Option (Grid 12) := box27031_11_gram437_rightRows.map Grid.ofRows
private theorem box27031_11_gram437_right_eq : splitChild? row27031Orientation.signs box27031_11_gram437_run0 0 0 4 7 (-71177256309251) true = box27031_11_gram437_right := by decide +kernel

private def box27031_11_gram438_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram437_left.bind (run row27031Orientation.signs 32 0xa974917482738143a4707140321070a4804384a074a0a4807180804387a084a0a480804384a0a480804384a0a480804384a0a480804384a02130804384a084707340734187a07140713080a373a032a0a340a497a4707340))).map Grid.toRows)
private def box27031_11_gram438_run0 : Option (Grid 12) := box27031_11_gram438_run0Rows.map Grid.ofRows
private theorem box27031_11_gram438_run0_eq : (box27031_11_gram437_left.bind (run row27031Orientation.signs 32 0xa974917482738143a4707140321070a4804384a074a0a4807180804387a084a0a480804384a0a480804384a0a480804384a0a480804384a02130804384a084707340734187a07140713080a373a032a0a340a497a4707340)) = box27031_11_gram438_run0 := by decide +kernel

private def box27031_11_gram438_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram438_run0.bind (run row27031Orientation.signs 12 0xa974917482738143a4707140321070a4804384a074a0a480))).map Grid.toRows)
private def box27031_11_gram438_run32 : Option (Grid 12) := box27031_11_gram438_run32Rows.map Grid.ofRows
private theorem box27031_11_gram438_run32_eq : (box27031_11_gram438_run0.bind (run row27031Orientation.signs 12 0xa974917482738143a4707140321070a4804384a074a0a480)) = box27031_11_gram438_run32 := by decide +kernel

private theorem box27031_11_gram438_run : box27031_11_gram437_left.bind (run row27031Orientation.signs 44 0xa974917482738143a4707140321070a4804384a074a0a4807180804387a084a0a480804384a0a480804384a0a480804384a0a480804384a02130804384a084707340734187a07140713080a373a032a0a340a497a4707340) = box27031_11_gram438_run32 :=
  run_from_eq row27031Orientation.signs 32 12 0xa974917482738143a4707140321070a4804384a074a0a4807180804387a084a0a480804384a0a480804384a0a480804384a0a480804384a02130804384a084707340734187a07140713080a373a032a0a340a497a4707340 box27031_11_gram438_run0_eq (box27031_11_gram438_run32_eq)

private def box27031_11_gram438_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram438_run32 0 0 0 7 (63092127149832) false).map Grid.toRows)
private def box27031_11_gram438_left : Option (Grid 12) := box27031_11_gram438_leftRows.map Grid.ofRows
private theorem box27031_11_gram438_left_eq : splitChild? row27031Orientation.signs box27031_11_gram438_run32 0 0 0 7 (63092127149832) false = box27031_11_gram438_left := by decide +kernel

private def box27031_11_gram438_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram438_run32 0 0 0 7 (63092127149832) true).map Grid.toRows)
private def box27031_11_gram438_right : Option (Grid 12) := box27031_11_gram438_rightRows.map Grid.ofRows
private theorem box27031_11_gram438_right_eq : splitChild? row27031Orientation.signs box27031_11_gram438_run32 0 0 0 7 (63092127149832) true = box27031_11_gram438_right := by decide +kernel

private def box27031_11_gram439_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram438_left.bind (run row27031Orientation.signs 5 0xa084a074804384a0a470))).map Grid.toRows)
private def box27031_11_gram439_run0 : Option (Grid 12) := box27031_11_gram439_run0Rows.map Grid.ofRows
private theorem box27031_11_gram439_run0_eq : (box27031_11_gram438_left.bind (run row27031Orientation.signs 5 0xa084a074804384a0a470)) = box27031_11_gram439_run0 := by decide +kernel

private theorem box27031_11_gram439_run : box27031_11_gram438_left.bind (run row27031Orientation.signs 5 0xa084a074804384a0a470) = box27031_11_gram439_run0 :=
  box27031_11_gram439_run0_eq

def box27031_11_gram439 : Tree 12 := .close 5 0xa084a074804384a0a470
private theorem box27031_11_gram439_checked : box27031_11_gram439.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram438_left = true :=
  Tree.checkToFrom_close_eq box27031_11_gram439_run (by decide +kernel)

private def box27031_11_gram440_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram438_right.bind (run row27031Orientation.signs 30 0xa472a271423174a0a48071802180847082708740a24082407140742032104297804392a187a084a074a042a0a480a1802180a470a27082708740a140))).map Grid.toRows)
private def box27031_11_gram440_run0 : Option (Grid 12) := box27031_11_gram440_run0Rows.map Grid.ofRows
private theorem box27031_11_gram440_run0_eq : (box27031_11_gram438_right.bind (run row27031Orientation.signs 30 0xa472a271423174a0a48071802180847082708740a24082407140742032104297804392a187a084a074a042a0a480a1802180a470a27082708740a140)) = box27031_11_gram440_run0 := by decide +kernel

private theorem box27031_11_gram440_run : box27031_11_gram438_right.bind (run row27031Orientation.signs 30 0xa472a271423174a0a48071802180847082708740a24082407140742032104297804392a187a084a074a042a0a480a1802180a470a27082708740a140) = box27031_11_gram440_run0 :=
  box27031_11_gram440_run0_eq

def box27031_11_gram440 : Tree 12 := .close 30 0xa472a271423174a0a48071802180847082708740a24082407140742032104297804392a187a084a074a042a0a480a1802180a470a27082708740a140
private theorem box27031_11_gram440_checked : box27031_11_gram440.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram438_right = true :=
  Tree.checkToFrom_close_eq box27031_11_gram440_run (by decide +kernel)

def box27031_11_gram438 : Tree 12 := .split 44 0xa974917482738143a4707140321070a4804384a074a0a4807180804387a084a0a480804384a0a480804384a0a480804384a0a480804384a02130804384a084707340734187a07140713080a373a032a0a340a497a4707340 0 7 (63092127149832) box27031_11_gram439 box27031_11_gram440
private theorem box27031_11_gram438_checked : box27031_11_gram438.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram437_left = true :=
  Tree.checkToFrom_split_eq box27031_11_gram438_run box27031_11_gram438_left_eq box27031_11_gram438_right_eq box27031_11_gram439_checked box27031_11_gram440_checked

private def box27031_11_gram441_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram437_right.bind (run row27031Orientation.signs 9 0x40a8804384a0847080a3a4838470a340a470))).map Grid.toRows)
private def box27031_11_gram441_run0 : Option (Grid 12) := box27031_11_gram441_run0Rows.map Grid.ofRows
private theorem box27031_11_gram441_run0_eq : (box27031_11_gram437_right.bind (run row27031Orientation.signs 9 0x40a8804384a0847080a3a4838470a340a470)) = box27031_11_gram441_run0 := by decide +kernel

private theorem box27031_11_gram441_run : box27031_11_gram437_right.bind (run row27031Orientation.signs 9 0x40a8804384a0847080a3a4838470a340a470) = box27031_11_gram441_run0 :=
  box27031_11_gram441_run0_eq

def box27031_11_gram441 : Tree 12 := .close 9 0x40a8804384a0847080a3a4838470a340a470
private theorem box27031_11_gram441_checked : box27031_11_gram441.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram437_right = true :=
  Tree.checkToFrom_close_eq box27031_11_gram441_run (by decide +kernel)

def box27031_11_gram437 : Tree 12 := .split 5 0x87a080a3a430a410a310 4 7 (-71177256309251) box27031_11_gram438 box27031_11_gram441
private theorem box27031_11_gram437_checked : box27031_11_gram437.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram436_left = true :=
  Tree.checkToFrom_split_eq box27031_11_gram437_run box27031_11_gram437_left_eq box27031_11_gram437_right_eq box27031_11_gram438_checked box27031_11_gram441_checked

private def box27031_11_gram442_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram436_right.bind (run row27031Orientation.signs 4 0x7120213032a0a430))).map Grid.toRows)
private def box27031_11_gram442_run0 : Option (Grid 12) := box27031_11_gram442_run0Rows.map Grid.ofRows
private theorem box27031_11_gram442_run0_eq : (box27031_11_gram436_right.bind (run row27031Orientation.signs 4 0x7120213032a0a430)) = box27031_11_gram442_run0 := by decide +kernel

private theorem box27031_11_gram442_run : box27031_11_gram436_right.bind (run row27031Orientation.signs 4 0x7120213032a0a430) = box27031_11_gram442_run0 :=
  box27031_11_gram442_run0_eq

private def box27031_11_gram442_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram442_run0 0 0 4 7 (-71177256309251) false).map Grid.toRows)
private def box27031_11_gram442_left : Option (Grid 12) := box27031_11_gram442_leftRows.map Grid.ofRows
private theorem box27031_11_gram442_left_eq : splitChild? row27031Orientation.signs box27031_11_gram442_run0 0 0 4 7 (-71177256309251) false = box27031_11_gram442_left := by decide +kernel

private def box27031_11_gram442_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram442_run0 0 0 4 7 (-71177256309251) true).map Grid.toRows)
private def box27031_11_gram442_right : Option (Grid 12) := box27031_11_gram442_rightRows.map Grid.ofRows
private theorem box27031_11_gram442_right_eq : splitChild? row27031Orientation.signs box27031_11_gram442_run0 0 0 4 7 (-71177256309251) true = box27031_11_gram442_right := by decide +kernel

private def box27031_11_gram443_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram442_left.bind (run row27031Orientation.signs 2 0x73417140))).map Grid.toRows)
private def box27031_11_gram443_run0 : Option (Grid 12) := box27031_11_gram443_run0Rows.map Grid.ofRows
private theorem box27031_11_gram443_run0_eq : (box27031_11_gram442_left.bind (run row27031Orientation.signs 2 0x73417140)) = box27031_11_gram443_run0 := by decide +kernel

private theorem box27031_11_gram443_run : box27031_11_gram442_left.bind (run row27031Orientation.signs 2 0x73417140) = box27031_11_gram443_run0 :=
  box27031_11_gram443_run0_eq

private def box27031_11_gram443_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram443_run0 0 0 0 7 (58459458802191) false).map Grid.toRows)
private def box27031_11_gram443_left : Option (Grid 12) := box27031_11_gram443_leftRows.map Grid.ofRows
private theorem box27031_11_gram443_left_eq : splitChild? row27031Orientation.signs box27031_11_gram443_run0 0 0 0 7 (58459458802191) false = box27031_11_gram443_left := by decide +kernel

private def box27031_11_gram443_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram443_run0 0 0 0 7 (58459458802191) true).map Grid.toRows)
private def box27031_11_gram443_right : Option (Grid 12) := box27031_11_gram443_rightRows.map Grid.ofRows
private theorem box27031_11_gram443_right_eq : splitChild? row27031Orientation.signs box27031_11_gram443_run0 0 0 0 7 (58459458802191) true = box27031_11_gram443_right := by decide +kernel

private def box27031_11_gram444_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram443_left.bind (run row27031Orientation.signs 28 0x7320a45142315021a1203210917480a390435471934171302130a3207320321091747130213073203210a34021309072a470327073407140))).map Grid.toRows)
private def box27031_11_gram444_run0 : Option (Grid 12) := box27031_11_gram444_run0Rows.map Grid.ofRows
private theorem box27031_11_gram444_run0_eq : (box27031_11_gram443_left.bind (run row27031Orientation.signs 28 0x7320a45142315021a1203210917480a390435471934171302130a3207320321091747130213073203210a34021309072a470327073407140)) = box27031_11_gram444_run0 := by decide +kernel

private theorem box27031_11_gram444_run : box27031_11_gram443_left.bind (run row27031Orientation.signs 28 0x7320a45142315021a1203210917480a390435471934171302130a3207320321091747130213073203210a34021309072a470327073407140) = box27031_11_gram444_run0 :=
  box27031_11_gram444_run0_eq

private def box27031_11_gram444_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram444_run0 0 0 0 10 (49093751607856) false).map Grid.toRows)
private def box27031_11_gram444_left : Option (Grid 12) := box27031_11_gram444_leftRows.map Grid.ofRows
private theorem box27031_11_gram444_left_eq : splitChild? row27031Orientation.signs box27031_11_gram444_run0 0 0 0 10 (49093751607856) false = box27031_11_gram444_left := by decide +kernel

private def box27031_11_gram444_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram444_run0 0 0 0 10 (49093751607856) true).map Grid.toRows)
private def box27031_11_gram444_right : Option (Grid 12) := box27031_11_gram444_rightRows.map Grid.ofRows
private theorem box27031_11_gram444_right_eq : splitChild? row27031Orientation.signs box27031_11_gram444_run0 0 0 0 10 (49093751607856) true = box27031_11_gram444_right := by decide +kernel

private def box27031_11_gram445_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram444_left.bind (run row27031Orientation.signs 29 0x4297928482739843937292a1423187a084a0a480a18098708740324021404297a974a483807392a187a084a0a340a240a140a974807387a0a470))).map Grid.toRows)
private def box27031_11_gram445_run0 : Option (Grid 12) := box27031_11_gram445_run0Rows.map Grid.ofRows
private theorem box27031_11_gram445_run0_eq : (box27031_11_gram444_left.bind (run row27031Orientation.signs 29 0x4297928482739843937292a1423187a084a0a480a18098708740324021404297a974a483807392a187a084a0a340a240a140a974807387a0a470)) = box27031_11_gram445_run0 := by decide +kernel

private theorem box27031_11_gram445_run : box27031_11_gram444_left.bind (run row27031Orientation.signs 29 0x4297928482739843937292a1423187a084a0a480a18098708740324021404297a974a483807392a187a084a0a340a240a140a974807387a0a470) = box27031_11_gram445_run0 :=
  box27031_11_gram445_run0_eq

def box27031_11_gram445 : Tree 12 := .close 29 0x4297928482739843937292a1423187a084a0a480a18098708740324021404297a974a483807392a187a084a0a340a240a140a974807387a0a470
private theorem box27031_11_gram445_checked : box27031_11_gram445.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram444_left = true :=
  Tree.checkToFrom_close_eq box27031_11_gram445_run (by decide +kernel)

private def box27031_11_gram446_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram444_right.bind (run row27031Orientation.signs 7 0xa051504154a0a14050a4a451a120))).map Grid.toRows)
private def box27031_11_gram446_run0 : Option (Grid 12) := box27031_11_gram446_run0Rows.map Grid.ofRows
private theorem box27031_11_gram446_run0_eq : (box27031_11_gram444_right.bind (run row27031Orientation.signs 7 0xa051504154a0a14050a4a451a120)) = box27031_11_gram446_run0 := by decide +kernel

private theorem box27031_11_gram446_run : box27031_11_gram444_right.bind (run row27031Orientation.signs 7 0xa051504154a0a14050a4a451a120) = box27031_11_gram446_run0 :=
  box27031_11_gram446_run0_eq

def box27031_11_gram446 : Tree 12 := .close 7 0xa051504154a0a14050a4a451a120
private theorem box27031_11_gram446_checked : box27031_11_gram446.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram444_right = true :=
  Tree.checkToFrom_close_eq box27031_11_gram446_run (by decide +kernel)

def box27031_11_gram444 : Tree 12 := .split 28 0x7320a45142315021a1203210917480a390435471934171302130a3207320321091747130213073203210a34021309072a470327073407140 0 10 (49093751607856) box27031_11_gram445 box27031_11_gram446
private theorem box27031_11_gram444_checked : box27031_11_gram444.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram443_left = true :=
  Tree.checkToFrom_split_eq box27031_11_gram444_run box27031_11_gram444_left_eq box27031_11_gram444_right_eq box27031_11_gram445_checked box27031_11_gram446_checked

private theorem box27031_11_gram447_run : box27031_11_gram443_right.bind (run row27031Orientation.signs 0 0x0) = box27031_11_gram443_right :=
  run_from_zero row27031Orientation.signs 0 box27031_11_gram443_right

private def box27031_11_gram447_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram443_right 0 0 0 10 (49093751607856) false).map Grid.toRows)
private def box27031_11_gram447_left : Option (Grid 12) := box27031_11_gram447_leftRows.map Grid.ofRows
private theorem box27031_11_gram447_left_eq : splitChild? row27031Orientation.signs box27031_11_gram443_right 0 0 0 10 (49093751607856) false = box27031_11_gram447_left := by decide +kernel

private def box27031_11_gram447_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram443_right 0 0 0 10 (49093751607856) true).map Grid.toRows)
private def box27031_11_gram447_right : Option (Grid 12) := box27031_11_gram447_rightRows.map Grid.ofRows
private theorem box27031_11_gram447_right_eq : splitChild? row27031Orientation.signs box27031_11_gram443_right 0 0 0 10 (49093751607856) true = box27031_11_gram447_right := by decide +kernel

private def box27031_11_gram448_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram447_left.bind (run row27031Orientation.signs 1 0xa270))).map Grid.toRows)
private def box27031_11_gram448_run0 : Option (Grid 12) := box27031_11_gram448_run0Rows.map Grid.ofRows
private theorem box27031_11_gram448_run0_eq : (box27031_11_gram447_left.bind (run row27031Orientation.signs 1 0xa270)) = box27031_11_gram448_run0 := by decide +kernel

private theorem box27031_11_gram448_run : box27031_11_gram447_left.bind (run row27031Orientation.signs 1 0xa270) = box27031_11_gram448_run0 :=
  box27031_11_gram448_run0_eq

private def box27031_11_gram448_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram448_run0 0 0 4 7 (-94017899261327) false).map Grid.toRows)
private def box27031_11_gram448_left : Option (Grid 12) := box27031_11_gram448_leftRows.map Grid.ofRows
private theorem box27031_11_gram448_left_eq : splitChild? row27031Orientation.signs box27031_11_gram448_run0 0 0 4 7 (-94017899261327) false = box27031_11_gram448_left := by decide +kernel

private def box27031_11_gram448_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram448_run0 0 0 4 7 (-94017899261327) true).map Grid.toRows)
private def box27031_11_gram448_right : Option (Grid 12) := box27031_11_gram448_rightRows.map Grid.ofRows
private theorem box27031_11_gram448_right_eq : splitChild? row27031Orientation.signs box27031_11_gram448_run0 0 0 4 7 (-94017899261327) true = box27031_11_gram448_right := by decide +kernel

private def box27031_11_gram449_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram448_left.bind (run row27031Orientation.signs 7 0xa0949074907292a790a7a974a470))).map Grid.toRows)
private def box27031_11_gram449_run0 : Option (Grid 12) := box27031_11_gram449_run0Rows.map Grid.ofRows
private theorem box27031_11_gram449_run0_eq : (box27031_11_gram448_left.bind (run row27031Orientation.signs 7 0xa0949074907292a790a7a974a470)) = box27031_11_gram449_run0 := by decide +kernel

private theorem box27031_11_gram449_run : box27031_11_gram448_left.bind (run row27031Orientation.signs 7 0xa0949074907292a790a7a974a470) = box27031_11_gram449_run0 :=
  box27031_11_gram449_run0_eq

def box27031_11_gram449 : Tree 12 := .close 7 0xa0949074907292a790a7a974a470
private theorem box27031_11_gram449_checked : box27031_11_gram449.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram448_left = true :=
  Tree.checkToFrom_close_eq box27031_11_gram449_run (by decide +kernel)

private def box27031_11_gram450_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram448_right.bind (run row27031Orientation.signs 13 0x9074907292a190a1a140213090a7a9749174a470327073407140))).map Grid.toRows)
private def box27031_11_gram450_run0 : Option (Grid 12) := box27031_11_gram450_run0Rows.map Grid.ofRows
private theorem box27031_11_gram450_run0_eq : (box27031_11_gram448_right.bind (run row27031Orientation.signs 13 0x9074907292a190a1a140213090a7a9749174a470327073407140)) = box27031_11_gram450_run0 := by decide +kernel

private theorem box27031_11_gram450_run : box27031_11_gram448_right.bind (run row27031Orientation.signs 13 0x9074907292a190a1a140213090a7a9749174a470327073407140) = box27031_11_gram450_run0 :=
  box27031_11_gram450_run0_eq

def box27031_11_gram450 : Tree 12 := .close 13 0x9074907292a190a1a140213090a7a9749174a470327073407140
private theorem box27031_11_gram450_checked : box27031_11_gram450.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram448_right = true :=
  Tree.checkToFrom_close_eq box27031_11_gram450_run (by decide +kernel)

def box27031_11_gram448 : Tree 12 := .split 1 0xa270 4 7 (-94017899261327) box27031_11_gram449 box27031_11_gram450
private theorem box27031_11_gram448_checked : box27031_11_gram448.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram447_left = true :=
  Tree.checkToFrom_split_eq box27031_11_gram448_run box27031_11_gram448_left_eq box27031_11_gram448_right_eq box27031_11_gram449_checked box27031_11_gram450_checked

private def box27031_11_gram451_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram447_right.bind (run row27031Orientation.signs 1 0xa270))).map Grid.toRows)
private def box27031_11_gram451_run0 : Option (Grid 12) := box27031_11_gram451_run0Rows.map Grid.ofRows
private theorem box27031_11_gram451_run0_eq : (box27031_11_gram447_right.bind (run row27031Orientation.signs 1 0xa270)) = box27031_11_gram451_run0 := by decide +kernel

private theorem box27031_11_gram451_run : box27031_11_gram447_right.bind (run row27031Orientation.signs 1 0xa270) = box27031_11_gram451_run0 :=
  box27031_11_gram451_run0_eq

private def box27031_11_gram451_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram451_run0 0 0 4 7 (-94017899261327) false).map Grid.toRows)
private def box27031_11_gram451_left : Option (Grid 12) := box27031_11_gram451_leftRows.map Grid.ofRows
private theorem box27031_11_gram451_left_eq : splitChild? row27031Orientation.signs box27031_11_gram451_run0 0 0 4 7 (-94017899261327) false = box27031_11_gram451_left := by decide +kernel

private def box27031_11_gram451_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram451_run0 0 0 4 7 (-94017899261327) true).map Grid.toRows)
private def box27031_11_gram451_right : Option (Grid 12) := box27031_11_gram451_rightRows.map Grid.ofRows
private theorem box27031_11_gram451_right_eq : splitChild? row27031Orientation.signs box27031_11_gram451_run0 0 0 4 7 (-94017899261327) true = box27031_11_gram451_right := by decide +kernel

private def box27031_11_gram452_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram451_left.bind (run row27031Orientation.signs 11 0x90749072903192a790a7a97493749174a47073407140))).map Grid.toRows)
private def box27031_11_gram452_run0 : Option (Grid 12) := box27031_11_gram452_run0Rows.map Grid.ofRows
private theorem box27031_11_gram452_run0_eq : (box27031_11_gram451_left.bind (run row27031Orientation.signs 11 0x90749072903192a790a7a97493749174a47073407140)) = box27031_11_gram452_run0 := by decide +kernel

private theorem box27031_11_gram452_run : box27031_11_gram451_left.bind (run row27031Orientation.signs 11 0x90749072903192a790a7a97493749174a47073407140) = box27031_11_gram452_run0 :=
  box27031_11_gram452_run0_eq

def box27031_11_gram452 : Tree 12 := .close 11 0x90749072903192a790a7a97493749174a47073407140
private theorem box27031_11_gram452_checked : box27031_11_gram452.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram451_left = true :=
  Tree.checkToFrom_close_eq box27031_11_gram452_run (by decide +kernel)

private def box27031_11_gram453_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram451_right.bind (run row27031Orientation.signs 12 0x709490749072903192a790a7a97493749174a47073407140))).map Grid.toRows)
private def box27031_11_gram453_run0 : Option (Grid 12) := box27031_11_gram453_run0Rows.map Grid.ofRows
private theorem box27031_11_gram453_run0_eq : (box27031_11_gram451_right.bind (run row27031Orientation.signs 12 0x709490749072903192a790a7a97493749174a47073407140)) = box27031_11_gram453_run0 := by decide +kernel

private theorem box27031_11_gram453_run : box27031_11_gram451_right.bind (run row27031Orientation.signs 12 0x709490749072903192a790a7a97493749174a47073407140) = box27031_11_gram453_run0 :=
  box27031_11_gram453_run0_eq

def box27031_11_gram453 : Tree 12 := .close 12 0x709490749072903192a790a7a97493749174a47073407140
private theorem box27031_11_gram453_checked : box27031_11_gram453.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram451_right = true :=
  Tree.checkToFrom_close_eq box27031_11_gram453_run (by decide +kernel)

def box27031_11_gram451 : Tree 12 := .split 1 0xa270 4 7 (-94017899261327) box27031_11_gram452 box27031_11_gram453
private theorem box27031_11_gram451_checked : box27031_11_gram451.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram447_right = true :=
  Tree.checkToFrom_split_eq box27031_11_gram451_run box27031_11_gram451_left_eq box27031_11_gram451_right_eq box27031_11_gram452_checked box27031_11_gram453_checked

def box27031_11_gram447 : Tree 12 := .split 0 0x0 0 10 (49093751607856) box27031_11_gram448 box27031_11_gram451
private theorem box27031_11_gram447_checked : box27031_11_gram447.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram443_right = true :=
  Tree.checkToFrom_split_eq box27031_11_gram447_run box27031_11_gram447_left_eq box27031_11_gram447_right_eq box27031_11_gram448_checked box27031_11_gram451_checked

def box27031_11_gram443 : Tree 12 := .split 2 0x73417140 0 7 (58459458802191) box27031_11_gram444 box27031_11_gram447
private theorem box27031_11_gram443_checked : box27031_11_gram443.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram442_left = true :=
  Tree.checkToFrom_split_eq box27031_11_gram443_run box27031_11_gram443_left_eq box27031_11_gram443_right_eq box27031_11_gram444_checked box27031_11_gram447_checked

private def box27031_11_gram454_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram442_right.bind (run row27031Orientation.signs 22 0x3210914393412130321091439341914390439341213032109143934121309143934132707340917473417140))).map Grid.toRows)
private def box27031_11_gram454_run0 : Option (Grid 12) := box27031_11_gram454_run0Rows.map Grid.ofRows
private theorem box27031_11_gram454_run0_eq : (box27031_11_gram442_right.bind (run row27031Orientation.signs 22 0x3210914393412130321091439341914390439341213032109143934121309143934132707340917473417140)) = box27031_11_gram454_run0 := by decide +kernel

private theorem box27031_11_gram454_run : box27031_11_gram442_right.bind (run row27031Orientation.signs 22 0x3210914393412130321091439341914390439341213032109143934121309143934132707340917473417140) = box27031_11_gram454_run0 :=
  box27031_11_gram454_run0_eq

private def box27031_11_gram454_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram454_run0 0 0 0 7 (58459458802191) false).map Grid.toRows)
private def box27031_11_gram454_left : Option (Grid 12) := box27031_11_gram454_leftRows.map Grid.ofRows
private theorem box27031_11_gram454_left_eq : splitChild? row27031Orientation.signs box27031_11_gram454_run0 0 0 0 7 (58459458802191) false = box27031_11_gram454_left := by decide +kernel

private def box27031_11_gram454_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram454_run0 0 0 0 7 (58459458802191) true).map Grid.toRows)
private def box27031_11_gram454_right : Option (Grid 12) := box27031_11_gram454_rightRows.map Grid.ofRows
private theorem box27031_11_gram454_right_eq : splitChild? row27031Orientation.signs box27031_11_gram454_run0 0 0 0 7 (58459458802191) true = box27031_11_gram454_right := by decide +kernel

private def box27031_11_gram455_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram454_left.bind (run row27031Orientation.signs 19 0x9043937293419041923190313270734021309174914390727032934192313270734071307320))).map Grid.toRows)
private def box27031_11_gram455_run0 : Option (Grid 12) := box27031_11_gram455_run0Rows.map Grid.ofRows
private theorem box27031_11_gram455_run0_eq : (box27031_11_gram454_left.bind (run row27031Orientation.signs 19 0x9043937293419041923190313270734021309174914390727032934192313270734071307320)) = box27031_11_gram455_run0 := by decide +kernel

private theorem box27031_11_gram455_run : box27031_11_gram454_left.bind (run row27031Orientation.signs 19 0x9043937293419041923190313270734021309174914390727032934192313270734071307320) = box27031_11_gram455_run0 :=
  box27031_11_gram455_run0_eq

def box27031_11_gram455 : Tree 12 := .close 19 0x9043937293419041923190313270734021309174914390727032934192313270734071307320
private theorem box27031_11_gram455_checked : box27031_11_gram455.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram454_left = true :=
  Tree.checkToFrom_close_eq box27031_11_gram455_run (by decide +kernel)

private def box27031_11_gram456_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram454_right.bind (run row27031Orientation.signs 13 0x9143934191409072904192319031213091749143934132707140))).map Grid.toRows)
private def box27031_11_gram456_run0 : Option (Grid 12) := box27031_11_gram456_run0Rows.map Grid.ofRows
private theorem box27031_11_gram456_run0_eq : (box27031_11_gram454_right.bind (run row27031Orientation.signs 13 0x9143934191409072904192319031213091749143934132707140)) = box27031_11_gram456_run0 := by decide +kernel

private theorem box27031_11_gram456_run : box27031_11_gram454_right.bind (run row27031Orientation.signs 13 0x9143934191409072904192319031213091749143934132707140) = box27031_11_gram456_run0 :=
  box27031_11_gram456_run0_eq

def box27031_11_gram456 : Tree 12 := .close 13 0x9143934191409072904192319031213091749143934132707140
private theorem box27031_11_gram456_checked : box27031_11_gram456.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram454_right = true :=
  Tree.checkToFrom_close_eq box27031_11_gram456_run (by decide +kernel)

def box27031_11_gram454 : Tree 12 := .split 22 0x3210914393412130321091439341914390439341213032109143934121309143934132707340917473417140 0 7 (58459458802191) box27031_11_gram455 box27031_11_gram456
private theorem box27031_11_gram454_checked : box27031_11_gram454.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram442_right = true :=
  Tree.checkToFrom_split_eq box27031_11_gram454_run box27031_11_gram454_left_eq box27031_11_gram454_right_eq box27031_11_gram455_checked box27031_11_gram456_checked

def box27031_11_gram442 : Tree 12 := .split 4 0x7120213032a0a430 4 7 (-71177256309251) box27031_11_gram443 box27031_11_gram454
private theorem box27031_11_gram442_checked : box27031_11_gram442.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram436_right = true :=
  Tree.checkToFrom_split_eq box27031_11_gram442_run box27031_11_gram442_left_eq box27031_11_gram442_right_eq box27031_11_gram443_checked box27031_11_gram454_checked

def box27031_11_gram436 : Tree 12 := .split 0 0x0 0 10 (25701491096078) box27031_11_gram437 box27031_11_gram442
private theorem box27031_11_gram436_checked : box27031_11_gram436.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram435_left = true :=
  Tree.checkToFrom_split_eq box27031_11_gram436_run box27031_11_gram436_left_eq box27031_11_gram436_right_eq box27031_11_gram437_checked box27031_11_gram442_checked

private theorem box27031_11_gram457_run : box27031_11_gram435_right.bind (run row27031Orientation.signs 0 0x0) = box27031_11_gram435_right :=
  run_from_zero row27031Orientation.signs 0 box27031_11_gram435_right

private def box27031_11_gram457_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram435_right 0 0 0 10 (25701491096078) false).map Grid.toRows)
private def box27031_11_gram457_left : Option (Grid 12) := box27031_11_gram457_leftRows.map Grid.ofRows
private theorem box27031_11_gram457_left_eq : splitChild? row27031Orientation.signs box27031_11_gram435_right 0 0 0 10 (25701491096078) false = box27031_11_gram457_left := by decide +kernel

private def box27031_11_gram457_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram435_right 0 0 0 10 (25701491096078) true).map Grid.toRows)
private def box27031_11_gram457_right : Option (Grid 12) := box27031_11_gram457_rightRows.map Grid.ofRows
private theorem box27031_11_gram457_right_eq : splitChild? row27031Orientation.signs box27031_11_gram435_right 0 0 0 10 (25701491096078) true = box27031_11_gram457_right := by decide +kernel

private def box27031_11_gram458_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram457_left.bind (run row27031Orientation.signs 5 0x734070a273a0a430a410))).map Grid.toRows)
private def box27031_11_gram458_run0 : Option (Grid 12) := box27031_11_gram458_run0Rows.map Grid.ofRows
private theorem box27031_11_gram458_run0_eq : (box27031_11_gram457_left.bind (run row27031Orientation.signs 5 0x734070a273a0a430a410)) = box27031_11_gram458_run0 := by decide +kernel

private theorem box27031_11_gram458_run : box27031_11_gram457_left.bind (run row27031Orientation.signs 5 0x734070a273a0a430a410) = box27031_11_gram458_run0 :=
  box27031_11_gram458_run0_eq

private def box27031_11_gram458_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram458_run0 0 0 4 7 (-71177256309251) false).map Grid.toRows)
private def box27031_11_gram458_left : Option (Grid 12) := box27031_11_gram458_leftRows.map Grid.ofRows
private theorem box27031_11_gram458_left_eq : splitChild? row27031Orientation.signs box27031_11_gram458_run0 0 0 4 7 (-71177256309251) false = box27031_11_gram458_left := by decide +kernel

private def box27031_11_gram458_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram458_run0 0 0 4 7 (-71177256309251) true).map Grid.toRows)
private def box27031_11_gram458_right : Option (Grid 12) := box27031_11_gram458_rightRows.map Grid.ofRows
private theorem box27031_11_gram458_right_eq : splitChild? row27031Orientation.signs box27031_11_gram458_run0 0 0 4 7 (-71177256309251) true = box27031_11_gram458_right := by decide +kernel

private theorem box27031_11_gram459_run : box27031_11_gram458_left.bind (run row27031Orientation.signs 0 0x0) = box27031_11_gram458_left :=
  run_from_zero row27031Orientation.signs 0 box27031_11_gram458_left

private def box27031_11_gram459_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram458_left 0 0 0 7 (123791839788829) false).map Grid.toRows)
private def box27031_11_gram459_left : Option (Grid 12) := box27031_11_gram459_leftRows.map Grid.ofRows
private theorem box27031_11_gram459_left_eq : splitChild? row27031Orientation.signs box27031_11_gram458_left 0 0 0 7 (123791839788829) false = box27031_11_gram459_left := by decide +kernel

private def box27031_11_gram459_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram458_left 0 0 0 7 (123791839788829) true).map Grid.toRows)
private def box27031_11_gram459_right : Option (Grid 12) := box27031_11_gram459_rightRows.map Grid.ofRows
private theorem box27031_11_gram459_right_eq : splitChild? row27031Orientation.signs box27031_11_gram458_left 0 0 0 7 (123791839788829) true = box27031_11_gram459_right := by decide +kernel

private def box27031_11_gram460_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram459_left.bind (run row27031Orientation.signs 3 0x917471407130))).map Grid.toRows)
private def box27031_11_gram460_run0 : Option (Grid 12) := box27031_11_gram460_run0Rows.map Grid.ofRows
private theorem box27031_11_gram460_run0_eq : (box27031_11_gram459_left.bind (run row27031Orientation.signs 3 0x917471407130)) = box27031_11_gram460_run0 := by decide +kernel

private theorem box27031_11_gram460_run : box27031_11_gram459_left.bind (run row27031Orientation.signs 3 0x917471407130) = box27031_11_gram460_run0 :=
  box27031_11_gram460_run0_eq

private def box27031_11_gram460_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram460_run0 0 0 0 10 (2309230584299) false).map Grid.toRows)
private def box27031_11_gram460_left : Option (Grid 12) := box27031_11_gram460_leftRows.map Grid.ofRows
private theorem box27031_11_gram460_left_eq : splitChild? row27031Orientation.signs box27031_11_gram460_run0 0 0 0 10 (2309230584299) false = box27031_11_gram460_left := by decide +kernel

private def box27031_11_gram460_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram460_run0 0 0 0 10 (2309230584299) true).map Grid.toRows)
private def box27031_11_gram460_right : Option (Grid 12) := box27031_11_gram460_rightRows.map Grid.ofRows
private theorem box27031_11_gram460_right_eq : splitChild? row27031Orientation.signs box27031_11_gram460_run0 0 0 0 10 (2309230584299) true = box27031_11_gram460_right := by decide +kernel

private def box27031_11_gram461_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram460_left.bind (run row27031Orientation.signs 9 0x7420429792a1a97142a021a0a140a470a270))).map Grid.toRows)
private def box27031_11_gram461_run0 : Option (Grid 12) := box27031_11_gram461_run0Rows.map Grid.ofRows
private theorem box27031_11_gram461_run0_eq : (box27031_11_gram460_left.bind (run row27031Orientation.signs 9 0x7420429792a1a97142a021a0a140a470a270)) = box27031_11_gram461_run0 := by decide +kernel

private theorem box27031_11_gram461_run : box27031_11_gram460_left.bind (run row27031Orientation.signs 9 0x7420429792a1a97142a021a0a140a470a270) = box27031_11_gram461_run0 :=
  box27031_11_gram461_run0_eq

def box27031_11_gram461 : Tree 12 := .close 9 0x7420429792a1a97142a021a0a140a470a270
private theorem box27031_11_gram461_checked : box27031_11_gram461.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram460_left = true :=
  Tree.checkToFrom_close_eq box27031_11_gram461_run (by decide +kernel)

private def box27031_11_gram462_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram460_right.bind (run row27031Orientation.signs 1 0xa270))).map Grid.toRows)
private def box27031_11_gram462_run0 : Option (Grid 12) := box27031_11_gram462_run0Rows.map Grid.ofRows
private theorem box27031_11_gram462_run0_eq : (box27031_11_gram460_right.bind (run row27031Orientation.signs 1 0xa270)) = box27031_11_gram462_run0 := by decide +kernel

private theorem box27031_11_gram462_run : box27031_11_gram460_right.bind (run row27031Orientation.signs 1 0xa270) = box27031_11_gram462_run0 :=
  box27031_11_gram462_run0_eq

private def box27031_11_gram462_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram462_run0 0 0 4 7 (-94017899261327) false).map Grid.toRows)
private def box27031_11_gram462_left : Option (Grid 12) := box27031_11_gram462_leftRows.map Grid.ofRows
private theorem box27031_11_gram462_left_eq : splitChild? row27031Orientation.signs box27031_11_gram462_run0 0 0 4 7 (-94017899261327) false = box27031_11_gram462_left := by decide +kernel

private def box27031_11_gram462_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram462_run0 0 0 4 7 (-94017899261327) true).map Grid.toRows)
private def box27031_11_gram462_right : Option (Grid 12) := box27031_11_gram462_rightRows.map Grid.ofRows
private theorem box27031_11_gram462_right_eq : splitChild? row27031Orientation.signs box27031_11_gram462_run0 0 0 4 7 (-94017899261327) true = box27031_11_gram462_right := by decide +kernel

private def box27031_11_gram463_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram462_left.bind (run row27031Orientation.signs 10 0x90749072903192a790a7a97493749174a4707340))).map Grid.toRows)
private def box27031_11_gram463_run0 : Option (Grid 12) := box27031_11_gram463_run0Rows.map Grid.ofRows
private theorem box27031_11_gram463_run0_eq : (box27031_11_gram462_left.bind (run row27031Orientation.signs 10 0x90749072903192a790a7a97493749174a4707340)) = box27031_11_gram463_run0 := by decide +kernel

private theorem box27031_11_gram463_run : box27031_11_gram462_left.bind (run row27031Orientation.signs 10 0x90749072903192a790a7a97493749174a4707340) = box27031_11_gram463_run0 :=
  box27031_11_gram463_run0_eq

def box27031_11_gram463 : Tree 12 := .close 10 0x90749072903192a790a7a97493749174a4707340
private theorem box27031_11_gram463_checked : box27031_11_gram463.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram462_left = true :=
  Tree.checkToFrom_close_eq box27031_11_gram463_run (by decide +kernel)

private def box27031_11_gram464_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram462_right.bind (run row27031Orientation.signs 5 0x74204297927442a0a470))).map Grid.toRows)
private def box27031_11_gram464_run0 : Option (Grid 12) := box27031_11_gram464_run0Rows.map Grid.ofRows
private theorem box27031_11_gram464_run0_eq : (box27031_11_gram462_right.bind (run row27031Orientation.signs 5 0x74204297927442a0a470)) = box27031_11_gram464_run0 := by decide +kernel

private theorem box27031_11_gram464_run : box27031_11_gram462_right.bind (run row27031Orientation.signs 5 0x74204297927442a0a470) = box27031_11_gram464_run0 :=
  box27031_11_gram464_run0_eq

def box27031_11_gram464 : Tree 12 := .close 5 0x74204297927442a0a470
private theorem box27031_11_gram464_checked : box27031_11_gram464.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram462_right = true :=
  Tree.checkToFrom_close_eq box27031_11_gram464_run (by decide +kernel)

def box27031_11_gram462 : Tree 12 := .split 1 0xa270 4 7 (-94017899261327) box27031_11_gram463 box27031_11_gram464
private theorem box27031_11_gram462_checked : box27031_11_gram462.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram460_right = true :=
  Tree.checkToFrom_split_eq box27031_11_gram462_run box27031_11_gram462_left_eq box27031_11_gram462_right_eq box27031_11_gram463_checked box27031_11_gram464_checked

def box27031_11_gram460 : Tree 12 := .split 3 0x917471407130 0 10 (2309230584299) box27031_11_gram461 box27031_11_gram462
private theorem box27031_11_gram460_checked : box27031_11_gram460.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram459_left = true :=
  Tree.checkToFrom_split_eq box27031_11_gram460_run box27031_11_gram460_left_eq box27031_11_gram460_right_eq box27031_11_gram461_checked box27031_11_gram462_checked

private def box27031_11_gram465_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram459_right.bind (run row27031Orientation.signs 1 0x73a0))).map Grid.toRows)
private def box27031_11_gram465_run0 : Option (Grid 12) := box27031_11_gram465_run0Rows.map Grid.ofRows
private theorem box27031_11_gram465_run0_eq : (box27031_11_gram459_right.bind (run row27031Orientation.signs 1 0x73a0)) = box27031_11_gram465_run0 := by decide +kernel

private theorem box27031_11_gram465_run : box27031_11_gram459_right.bind (run row27031Orientation.signs 1 0x73a0) = box27031_11_gram465_run0 :=
  box27031_11_gram465_run0_eq

private def box27031_11_gram465_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram465_run0 0 0 0 10 (2309230584299) false).map Grid.toRows)
private def box27031_11_gram465_left : Option (Grid 12) := box27031_11_gram465_leftRows.map Grid.ofRows
private theorem box27031_11_gram465_left_eq : splitChild? row27031Orientation.signs box27031_11_gram465_run0 0 0 0 10 (2309230584299) false = box27031_11_gram465_left := by decide +kernel

private def box27031_11_gram465_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram465_run0 0 0 0 10 (2309230584299) true).map Grid.toRows)
private def box27031_11_gram465_right : Option (Grid 12) := box27031_11_gram465_rightRows.map Grid.ofRows
private theorem box27031_11_gram465_right_eq : splitChild? row27031Orientation.signs box27031_11_gram465_run0 0 0 0 10 (2309230584299) true = box27031_11_gram465_right := by decide +kernel

private def box27031_11_gram466_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram465_left.bind (run row27031Orientation.signs 3 0xa27070a2a270))).map Grid.toRows)
private def box27031_11_gram466_run0 : Option (Grid 12) := box27031_11_gram466_run0Rows.map Grid.ofRows
private theorem box27031_11_gram466_run0_eq : (box27031_11_gram465_left.bind (run row27031Orientation.signs 3 0xa27070a2a270)) = box27031_11_gram466_run0 := by decide +kernel

private theorem box27031_11_gram466_run : box27031_11_gram465_left.bind (run row27031Orientation.signs 3 0xa27070a2a270) = box27031_11_gram466_run0 :=
  box27031_11_gram466_run0_eq

private def box27031_11_gram466_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram466_run0 0 0 4 7 (-94017899261327) false).map Grid.toRows)
private def box27031_11_gram466_left : Option (Grid 12) := box27031_11_gram466_leftRows.map Grid.ofRows
private theorem box27031_11_gram466_left_eq : splitChild? row27031Orientation.signs box27031_11_gram466_run0 0 0 4 7 (-94017899261327) false = box27031_11_gram466_left := by decide +kernel

private def box27031_11_gram466_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram466_run0 0 0 4 7 (-94017899261327) true).map Grid.toRows)
private def box27031_11_gram466_right : Option (Grid 12) := box27031_11_gram466_rightRows.map Grid.ofRows
private theorem box27031_11_gram466_right_eq : splitChild? row27031Orientation.signs box27031_11_gram466_run0 0 0 4 7 (-94017899261327) true = box27031_11_gram466_right := by decide +kernel

private def box27031_11_gram467_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram466_left.bind (run row27031Orientation.signs 5 0x74204297927442a0a470))).map Grid.toRows)
private def box27031_11_gram467_run0 : Option (Grid 12) := box27031_11_gram467_run0Rows.map Grid.ofRows
private theorem box27031_11_gram467_run0_eq : (box27031_11_gram466_left.bind (run row27031Orientation.signs 5 0x74204297927442a0a470)) = box27031_11_gram467_run0 := by decide +kernel

private theorem box27031_11_gram467_run : box27031_11_gram466_left.bind (run row27031Orientation.signs 5 0x74204297927442a0a470) = box27031_11_gram467_run0 :=
  box27031_11_gram467_run0_eq

def box27031_11_gram467 : Tree 12 := .close 5 0x74204297927442a0a470
private theorem box27031_11_gram467_checked : box27031_11_gram467.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram466_left = true :=
  Tree.checkToFrom_close_eq box27031_11_gram467_run (by decide +kernel)

private def box27031_11_gram468_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram466_right.bind (run row27031Orientation.signs 4 0x4297927442a0a470))).map Grid.toRows)
private def box27031_11_gram468_run0 : Option (Grid 12) := box27031_11_gram468_run0Rows.map Grid.ofRows
private theorem box27031_11_gram468_run0_eq : (box27031_11_gram466_right.bind (run row27031Orientation.signs 4 0x4297927442a0a470)) = box27031_11_gram468_run0 := by decide +kernel

private theorem box27031_11_gram468_run : box27031_11_gram466_right.bind (run row27031Orientation.signs 4 0x4297927442a0a470) = box27031_11_gram468_run0 :=
  box27031_11_gram468_run0_eq

def box27031_11_gram468 : Tree 12 := .close 4 0x4297927442a0a470
private theorem box27031_11_gram468_checked : box27031_11_gram468.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram466_right = true :=
  Tree.checkToFrom_close_eq box27031_11_gram468_run (by decide +kernel)

def box27031_11_gram466 : Tree 12 := .split 3 0xa27070a2a270 4 7 (-94017899261327) box27031_11_gram467 box27031_11_gram468
private theorem box27031_11_gram466_checked : box27031_11_gram466.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram465_left = true :=
  Tree.checkToFrom_split_eq box27031_11_gram466_run box27031_11_gram466_left_eq box27031_11_gram466_right_eq box27031_11_gram467_checked box27031_11_gram468_checked

private def box27031_11_gram469_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram465_right.bind (run row27031Orientation.signs 31 0xa094a9749074907292a1a97121a0a1407140a420742042979274917442a0713042979274a2707340429792a7a97470a242a0a470a27070a2a27070a2a270))).map Grid.toRows)
private def box27031_11_gram469_run0 : Option (Grid 12) := box27031_11_gram469_run0Rows.map Grid.ofRows
private theorem box27031_11_gram469_run0_eq : (box27031_11_gram465_right.bind (run row27031Orientation.signs 31 0xa094a9749074907292a1a97121a0a1407140a420742042979274917442a0713042979274a2707340429792a7a97470a242a0a470a27070a2a27070a2a270)) = box27031_11_gram469_run0 := by decide +kernel

private theorem box27031_11_gram469_run : box27031_11_gram465_right.bind (run row27031Orientation.signs 31 0xa094a9749074907292a1a97121a0a1407140a420742042979274917442a0713042979274a2707340429792a7a97470a242a0a470a27070a2a27070a2a270) = box27031_11_gram469_run0 :=
  box27031_11_gram469_run0_eq

def box27031_11_gram469 : Tree 12 := .close 31 0xa094a9749074907292a1a97121a0a1407140a420742042979274917442a0713042979274a2707340429792a7a97470a242a0a470a27070a2a27070a2a270
private theorem box27031_11_gram469_checked : box27031_11_gram469.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram465_right = true :=
  Tree.checkToFrom_close_eq box27031_11_gram469_run (by decide +kernel)

def box27031_11_gram465 : Tree 12 := .split 1 0x73a0 0 10 (2309230584299) box27031_11_gram466 box27031_11_gram469
private theorem box27031_11_gram465_checked : box27031_11_gram465.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram459_right = true :=
  Tree.checkToFrom_split_eq box27031_11_gram465_run box27031_11_gram465_left_eq box27031_11_gram465_right_eq box27031_11_gram466_checked box27031_11_gram469_checked

def box27031_11_gram459 : Tree 12 := .split 0 0x0 0 7 (123791839788829) box27031_11_gram460 box27031_11_gram465
private theorem box27031_11_gram459_checked : box27031_11_gram459.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram458_left = true :=
  Tree.checkToFrom_split_eq box27031_11_gram459_run box27031_11_gram459_left_eq box27031_11_gram459_right_eq box27031_11_gram460_checked box27031_11_gram465_checked

private def box27031_11_gram470_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram458_right.bind (run row27031Orientation.signs 1 0x4297))).map Grid.toRows)
private def box27031_11_gram470_run0 : Option (Grid 12) := box27031_11_gram470_run0Rows.map Grid.ofRows
private theorem box27031_11_gram470_run0_eq : (box27031_11_gram458_right.bind (run row27031Orientation.signs 1 0x4297)) = box27031_11_gram470_run0 := by decide +kernel

private theorem box27031_11_gram470_run : box27031_11_gram458_right.bind (run row27031Orientation.signs 1 0x4297) = box27031_11_gram470_run0 :=
  box27031_11_gram470_run0_eq

private def box27031_11_gram470_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram470_run0 0 0 0 7 (123791839788829) false).map Grid.toRows)
private def box27031_11_gram470_left : Option (Grid 12) := box27031_11_gram470_leftRows.map Grid.ofRows
private theorem box27031_11_gram470_left_eq : splitChild? row27031Orientation.signs box27031_11_gram470_run0 0 0 0 7 (123791839788829) false = box27031_11_gram470_left := by decide +kernel

private def box27031_11_gram470_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram470_run0 0 0 0 7 (123791839788829) true).map Grid.toRows)
private def box27031_11_gram470_right : Option (Grid 12) := box27031_11_gram470_rightRows.map Grid.ofRows
private theorem box27031_11_gram470_right_eq : splitChild? row27031Orientation.signs box27031_11_gram470_run0 0 0 0 7 (123791839788829) true = box27031_11_gram470_right := by decide +kernel

private def box27031_11_gram471_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram470_left.bind (run row27031Orientation.signs 32 0x319491809840987490748143804384a08740804384a0a480a483804384a084708740a3408073907287a09274807387a04270807387a042a0a470a43080a3a37073407341a27071407130))).map Grid.toRows)
private def box27031_11_gram471_run0 : Option (Grid 12) := box27031_11_gram471_run0Rows.map Grid.ofRows
private theorem box27031_11_gram471_run0_eq : (box27031_11_gram470_left.bind (run row27031Orientation.signs 32 0x319491809840987490748143804384a08740804384a0a480a483804384a084708740a3408073907287a09274807387a04270807387a042a0a470a43080a3a37073407341a27071407130)) = box27031_11_gram471_run0 := by decide +kernel

private def box27031_11_gram471_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram471_run0.bind (run row27031Orientation.signs 5 0x31949180984098749074))).map Grid.toRows)
private def box27031_11_gram471_run32 : Option (Grid 12) := box27031_11_gram471_run32Rows.map Grid.ofRows
private theorem box27031_11_gram471_run32_eq : (box27031_11_gram471_run0.bind (run row27031Orientation.signs 5 0x31949180984098749074)) = box27031_11_gram471_run32 := by decide +kernel

private theorem box27031_11_gram471_run : box27031_11_gram470_left.bind (run row27031Orientation.signs 37 0x319491809840987490748143804384a08740804384a0a480a483804384a084708740a3408073907287a09274807387a04270807387a042a0a470a43080a3a37073407341a27071407130) = box27031_11_gram471_run32 :=
  run_from_eq row27031Orientation.signs 32 5 0x319491809840987490748143804384a08740804384a0a480a483804384a084708740a3408073907287a09274807387a04270807387a042a0a470a43080a3a37073407341a27071407130 box27031_11_gram471_run0_eq (box27031_11_gram471_run32_eq)

def box27031_11_gram471 : Tree 12 := .close 37 0x319491809840987490748143804384a08740804384a0a480a483804384a084708740a3408073907287a09274807387a04270807387a042a0a470a43080a3a37073407341a27071407130
private theorem box27031_11_gram471_checked : box27031_11_gram471.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram470_left = true :=
  Tree.checkToFrom_close_eq box27031_11_gram471_run (by decide +kernel)

private def box27031_11_gram472_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram470_right.bind (run row27031Orientation.signs 7 0x4230327073407341714071307320))).map Grid.toRows)
private def box27031_11_gram472_run0 : Option (Grid 12) := box27031_11_gram472_run0Rows.map Grid.ofRows
private theorem box27031_11_gram472_run0_eq : (box27031_11_gram470_right.bind (run row27031Orientation.signs 7 0x4230327073407341714071307320)) = box27031_11_gram472_run0 := by decide +kernel

private theorem box27031_11_gram472_run : box27031_11_gram470_right.bind (run row27031Orientation.signs 7 0x4230327073407341714071307320) = box27031_11_gram472_run0 :=
  box27031_11_gram472_run0_eq

private def box27031_11_gram472_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram472_run0 0 0 0 10 (2309230584299) false).map Grid.toRows)
private def box27031_11_gram472_left : Option (Grid 12) := box27031_11_gram472_leftRows.map Grid.ofRows
private theorem box27031_11_gram472_left_eq : splitChild? row27031Orientation.signs box27031_11_gram472_run0 0 0 0 10 (2309230584299) false = box27031_11_gram472_left := by decide +kernel

private def box27031_11_gram472_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram472_run0 0 0 0 10 (2309230584299) true).map Grid.toRows)
private def box27031_11_gram472_right : Option (Grid 12) := box27031_11_gram472_rightRows.map Grid.ofRows
private theorem box27031_11_gram472_right_eq : splitChild? row27031Orientation.signs box27031_11_gram472_run0 0 0 0 10 (2309230584299) true = box27031_11_gram472_right := by decide +kernel

private def box27031_11_gram473_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram472_left.bind (run row27031Orientation.signs 31 0x31949180984081438043907298a084a0a480a94092748043907284a042a0a4809274804384a0a470a2704270a43080a370a2847142a0a370a270a410a310))).map Grid.toRows)
private def box27031_11_gram473_run0 : Option (Grid 12) := box27031_11_gram473_run0Rows.map Grid.ofRows
private theorem box27031_11_gram473_run0_eq : (box27031_11_gram472_left.bind (run row27031Orientation.signs 31 0x31949180984081438043907298a084a0a480a94092748043907284a042a0a4809274804384a0a470a2704270a43080a370a2847142a0a370a270a410a310)) = box27031_11_gram473_run0 := by decide +kernel

private theorem box27031_11_gram473_run : box27031_11_gram472_left.bind (run row27031Orientation.signs 31 0x31949180984081438043907298a084a0a480a94092748043907284a042a0a4809274804384a0a470a2704270a43080a370a2847142a0a370a270a410a310) = box27031_11_gram473_run0 :=
  box27031_11_gram473_run0_eq

def box27031_11_gram473 : Tree 12 := .close 31 0x31949180984081438043907298a084a0a480a94092748043907284a042a0a4809274804384a0a470a2704270a43080a370a2847142a0a370a270a410a310
private theorem box27031_11_gram473_checked : box27031_11_gram473.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram472_left = true :=
  Tree.checkToFrom_close_eq box27031_11_gram473_run (by decide +kernel)

private def box27031_11_gram474_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram472_right.bind (run row27031Orientation.signs 32 0x10939143907292819341918098409143814380439341903198a084a0a4809143804391729341903184a082a021a0a480a180a970a1409143804391729072934184a0927491748043917284a021a0a470a2704270a14071409274807370a28471a470a27042707340714070a242a0a470a270a430))).map Grid.toRows)
private def box27031_11_gram474_run0 : Option (Grid 12) := box27031_11_gram474_run0Rows.map Grid.ofRows
private theorem box27031_11_gram474_run0_eq : (box27031_11_gram472_right.bind (run row27031Orientation.signs 32 0x10939143907292819341918098409143814380439341903198a084a0a4809143804391729341903184a082a021a0a480a180a970a1409143804391729072934184a0927491748043917284a021a0a470a2704270a14071409274807370a28471a470a27042707340714070a242a0a470a270a430)) = box27031_11_gram474_run0 := by decide +kernel

private def box27031_11_gram474_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram474_run0.bind (run row27031Orientation.signs 26 0x10939143907292819341918098409143814380439341903198a084a0a4809143804391729341903184a082a021a0a480a180a970))).map Grid.toRows)
private def box27031_11_gram474_run32 : Option (Grid 12) := box27031_11_gram474_run32Rows.map Grid.ofRows
private theorem box27031_11_gram474_run32_eq : (box27031_11_gram474_run0.bind (run row27031Orientation.signs 26 0x10939143907292819341918098409143814380439341903198a084a0a4809143804391729341903184a082a021a0a480a180a970)) = box27031_11_gram474_run32 := by decide +kernel

private theorem box27031_11_gram474_run : box27031_11_gram472_right.bind (run row27031Orientation.signs 58 0x10939143907292819341918098409143814380439341903198a084a0a4809143804391729341903184a082a021a0a480a180a970a1409143804391729072934184a0927491748043917284a021a0a470a2704270a14071409274807370a28471a470a27042707340714070a242a0a470a270a430) = box27031_11_gram474_run32 :=
  run_from_eq row27031Orientation.signs 32 26 0x10939143907292819341918098409143814380439341903198a084a0a4809143804391729341903184a082a021a0a480a180a970a1409143804391729072934184a0927491748043917284a021a0a470a2704270a14071409274807370a28471a470a27042707340714070a242a0a470a270a430 box27031_11_gram474_run0_eq (box27031_11_gram474_run32_eq)

def box27031_11_gram474 : Tree 12 := .close 58 0x10939143907292819341918098409143814380439341903198a084a0a4809143804391729341903184a082a021a0a480a180a970a1409143804391729072934184a0927491748043917284a021a0a470a2704270a14071409274807370a28471a470a27042707340714070a242a0a470a270a430
private theorem box27031_11_gram474_checked : box27031_11_gram474.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram472_right = true :=
  Tree.checkToFrom_close_eq box27031_11_gram474_run (by decide +kernel)

def box27031_11_gram472 : Tree 12 := .split 7 0x4230327073407341714071307320 0 10 (2309230584299) box27031_11_gram473 box27031_11_gram474
private theorem box27031_11_gram472_checked : box27031_11_gram472.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram470_right = true :=
  Tree.checkToFrom_split_eq box27031_11_gram472_run box27031_11_gram472_left_eq box27031_11_gram472_right_eq box27031_11_gram473_checked box27031_11_gram474_checked

def box27031_11_gram470 : Tree 12 := .split 1 0x4297 0 7 (123791839788829) box27031_11_gram471 box27031_11_gram472
private theorem box27031_11_gram470_checked : box27031_11_gram470.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram458_right = true :=
  Tree.checkToFrom_split_eq box27031_11_gram470_run box27031_11_gram470_left_eq box27031_11_gram470_right_eq box27031_11_gram471_checked box27031_11_gram472_checked

def box27031_11_gram458 : Tree 12 := .split 5 0x734070a273a0a430a410 4 7 (-71177256309251) box27031_11_gram459 box27031_11_gram470
private theorem box27031_11_gram458_checked : box27031_11_gram458.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram457_left = true :=
  Tree.checkToFrom_split_eq box27031_11_gram458_run box27031_11_gram458_left_eq box27031_11_gram458_right_eq box27031_11_gram459_checked box27031_11_gram470_checked

private def box27031_11_gram475_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram457_right.bind (run row27031Orientation.signs 9 0x42317130421032107340213070a273a032a0))).map Grid.toRows)
private def box27031_11_gram475_run0 : Option (Grid 12) := box27031_11_gram475_run0Rows.map Grid.ofRows
private theorem box27031_11_gram475_run0_eq : (box27031_11_gram457_right.bind (run row27031Orientation.signs 9 0x42317130421032107340213070a273a032a0)) = box27031_11_gram475_run0 := by decide +kernel

private theorem box27031_11_gram475_run : box27031_11_gram457_right.bind (run row27031Orientation.signs 9 0x42317130421032107340213070a273a032a0) = box27031_11_gram475_run0 :=
  box27031_11_gram475_run0_eq

private def box27031_11_gram475_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram475_run0 0 0 4 7 (-71177256309251) false).map Grid.toRows)
private def box27031_11_gram475_left : Option (Grid 12) := box27031_11_gram475_leftRows.map Grid.ofRows
private theorem box27031_11_gram475_left_eq : splitChild? row27031Orientation.signs box27031_11_gram475_run0 0 0 4 7 (-71177256309251) false = box27031_11_gram475_left := by decide +kernel

private def box27031_11_gram475_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram475_run0 0 0 4 7 (-71177256309251) true).map Grid.toRows)
private def box27031_11_gram475_right : Option (Grid 12) := box27031_11_gram475_rightRows.map Grid.ofRows
private theorem box27031_11_gram475_right_eq : splitChild? row27031Orientation.signs box27031_11_gram475_run0 0 0 4 7 (-71177256309251) true = box27031_11_gram475_right := by decide +kernel

private theorem box27031_11_gram476_run : box27031_11_gram475_left.bind (run row27031Orientation.signs 0 0x0) = box27031_11_gram475_left :=
  run_from_zero row27031Orientation.signs 0 box27031_11_gram475_left

private def box27031_11_gram476_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram475_left 0 0 0 10 (49093751607856) false).map Grid.toRows)
private def box27031_11_gram476_left : Option (Grid 12) := box27031_11_gram476_leftRows.map Grid.ofRows
private theorem box27031_11_gram476_left_eq : splitChild? row27031Orientation.signs box27031_11_gram475_left 0 0 0 10 (49093751607856) false = box27031_11_gram476_left := by decide +kernel

private def box27031_11_gram476_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram475_left 0 0 0 10 (49093751607856) true).map Grid.toRows)
private def box27031_11_gram476_right : Option (Grid 12) := box27031_11_gram476_rightRows.map Grid.ofRows
private theorem box27031_11_gram476_right_eq : splitChild? row27031Orientation.signs box27031_11_gram475_left 0 0 0 10 (49093751607856) true = box27031_11_gram476_right := by decide +kernel

private def box27031_11_gram477_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram476_left.bind (run row27031Orientation.signs 6 0xa27070a2a27070a2a270a430))).map Grid.toRows)
private def box27031_11_gram477_run0 : Option (Grid 12) := box27031_11_gram477_run0Rows.map Grid.ofRows
private theorem box27031_11_gram477_run0_eq : (box27031_11_gram476_left.bind (run row27031Orientation.signs 6 0xa27070a2a27070a2a270a430)) = box27031_11_gram477_run0 := by decide +kernel

private theorem box27031_11_gram477_run : box27031_11_gram476_left.bind (run row27031Orientation.signs 6 0xa27070a2a27070a2a270a430) = box27031_11_gram477_run0 :=
  box27031_11_gram477_run0_eq

private def box27031_11_gram477_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram477_run0 0 0 4 7 (-94017899261327) false).map Grid.toRows)
private def box27031_11_gram477_left : Option (Grid 12) := box27031_11_gram477_leftRows.map Grid.ofRows
private theorem box27031_11_gram477_left_eq : splitChild? row27031Orientation.signs box27031_11_gram477_run0 0 0 4 7 (-94017899261327) false = box27031_11_gram477_left := by decide +kernel

private def box27031_11_gram477_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram477_run0 0 0 4 7 (-94017899261327) true).map Grid.toRows)
private def box27031_11_gram477_right : Option (Grid 12) := box27031_11_gram477_rightRows.map Grid.ofRows
private theorem box27031_11_gram477_right_eq : splitChild? row27031Orientation.signs box27031_11_gram477_run0 0 0 4 7 (-94017899261327) true = box27031_11_gram477_right := by decide +kernel

private def box27031_11_gram478_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram477_left.bind (run row27031Orientation.signs 6 0x7420429792a7a974a4704270))).map Grid.toRows)
private def box27031_11_gram478_run0 : Option (Grid 12) := box27031_11_gram478_run0Rows.map Grid.ofRows
private theorem box27031_11_gram478_run0_eq : (box27031_11_gram477_left.bind (run row27031Orientation.signs 6 0x7420429792a7a974a4704270)) = box27031_11_gram478_run0 := by decide +kernel

private theorem box27031_11_gram478_run : box27031_11_gram477_left.bind (run row27031Orientation.signs 6 0x7420429792a7a974a4704270) = box27031_11_gram478_run0 :=
  box27031_11_gram478_run0_eq

def box27031_11_gram478 : Tree 12 := .close 6 0x7420429792a7a974a4704270
private theorem box27031_11_gram478_checked : box27031_11_gram478.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram477_left = true :=
  Tree.checkToFrom_close_eq box27031_11_gram478_run (by decide +kernel)

private def box27031_11_gram479_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram477_right.bind (run row27031Orientation.signs 4 0x7420429792744270))).map Grid.toRows)
private def box27031_11_gram479_run0 : Option (Grid 12) := box27031_11_gram479_run0Rows.map Grid.ofRows
private theorem box27031_11_gram479_run0_eq : (box27031_11_gram477_right.bind (run row27031Orientation.signs 4 0x7420429792744270)) = box27031_11_gram479_run0 := by decide +kernel

private theorem box27031_11_gram479_run : box27031_11_gram477_right.bind (run row27031Orientation.signs 4 0x7420429792744270) = box27031_11_gram479_run0 :=
  box27031_11_gram479_run0_eq

def box27031_11_gram479 : Tree 12 := .close 4 0x7420429792744270
private theorem box27031_11_gram479_checked : box27031_11_gram479.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram477_right = true :=
  Tree.checkToFrom_close_eq box27031_11_gram479_run (by decide +kernel)

def box27031_11_gram477 : Tree 12 := .split 6 0xa27070a2a27070a2a270a430 4 7 (-94017899261327) box27031_11_gram478 box27031_11_gram479
private theorem box27031_11_gram477_checked : box27031_11_gram477.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram476_left = true :=
  Tree.checkToFrom_split_eq box27031_11_gram477_run box27031_11_gram477_left_eq box27031_11_gram477_right_eq box27031_11_gram478_checked box27031_11_gram479_checked

private def box27031_11_gram480_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram476_right.bind (run row27031Orientation.signs 15 0x429770a292a7a974a27070a2a470a27070a2a27070a2a27070a2a430a230))).map Grid.toRows)
private def box27031_11_gram480_run0 : Option (Grid 12) := box27031_11_gram480_run0Rows.map Grid.ofRows
private theorem box27031_11_gram480_run0_eq : (box27031_11_gram476_right.bind (run row27031Orientation.signs 15 0x429770a292a7a974a27070a2a470a27070a2a27070a2a27070a2a430a230)) = box27031_11_gram480_run0 := by decide +kernel

private theorem box27031_11_gram480_run : box27031_11_gram476_right.bind (run row27031Orientation.signs 15 0x429770a292a7a974a27070a2a470a27070a2a27070a2a27070a2a430a230) = box27031_11_gram480_run0 :=
  box27031_11_gram480_run0_eq

private def box27031_11_gram480_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram480_run0 0 0 4 7 (-94017899261327) false).map Grid.toRows)
private def box27031_11_gram480_left : Option (Grid 12) := box27031_11_gram480_leftRows.map Grid.ofRows
private theorem box27031_11_gram480_left_eq : splitChild? row27031Orientation.signs box27031_11_gram480_run0 0 0 4 7 (-94017899261327) false = box27031_11_gram480_left := by decide +kernel

private def box27031_11_gram480_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram480_run0 0 0 4 7 (-94017899261327) true).map Grid.toRows)
private def box27031_11_gram480_right : Option (Grid 12) := box27031_11_gram480_rightRows.map Grid.ofRows
private theorem box27031_11_gram480_right_eq : splitChild? row27031Orientation.signs box27031_11_gram480_run0 0 0 4 7 (-94017899261327) true = box27031_11_gram480_right := by decide +kernel

private def box27031_11_gram481_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram480_left.bind (run row27031Orientation.signs 4 0x7420429792744270))).map Grid.toRows)
private def box27031_11_gram481_run0 : Option (Grid 12) := box27031_11_gram481_run0Rows.map Grid.ofRows
private theorem box27031_11_gram481_run0_eq : (box27031_11_gram480_left.bind (run row27031Orientation.signs 4 0x7420429792744270)) = box27031_11_gram481_run0 := by decide +kernel

private theorem box27031_11_gram481_run : box27031_11_gram480_left.bind (run row27031Orientation.signs 4 0x7420429792744270) = box27031_11_gram481_run0 :=
  box27031_11_gram481_run0_eq

def box27031_11_gram481 : Tree 12 := .close 4 0x7420429792744270
private theorem box27031_11_gram481_checked : box27031_11_gram481.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram480_left = true :=
  Tree.checkToFrom_close_eq box27031_11_gram481_run (by decide +kernel)

private def box27031_11_gram482_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram480_right.bind (run row27031Orientation.signs 3 0x429792744270))).map Grid.toRows)
private def box27031_11_gram482_run0 : Option (Grid 12) := box27031_11_gram482_run0Rows.map Grid.ofRows
private theorem box27031_11_gram482_run0_eq : (box27031_11_gram480_right.bind (run row27031Orientation.signs 3 0x429792744270)) = box27031_11_gram482_run0 := by decide +kernel

private theorem box27031_11_gram482_run : box27031_11_gram480_right.bind (run row27031Orientation.signs 3 0x429792744270) = box27031_11_gram482_run0 :=
  box27031_11_gram482_run0_eq

def box27031_11_gram482 : Tree 12 := .close 3 0x429792744270
private theorem box27031_11_gram482_checked : box27031_11_gram482.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram480_right = true :=
  Tree.checkToFrom_close_eq box27031_11_gram482_run (by decide +kernel)

def box27031_11_gram480 : Tree 12 := .split 15 0x429770a292a7a974a27070a2a470a27070a2a27070a2a27070a2a430a230 4 7 (-94017899261327) box27031_11_gram481 box27031_11_gram482
private theorem box27031_11_gram480_checked : box27031_11_gram480.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram476_right = true :=
  Tree.checkToFrom_split_eq box27031_11_gram480_run box27031_11_gram480_left_eq box27031_11_gram480_right_eq box27031_11_gram481_checked box27031_11_gram482_checked

def box27031_11_gram476 : Tree 12 := .split 0 0x0 0 10 (49093751607856) box27031_11_gram477 box27031_11_gram480
private theorem box27031_11_gram476_checked : box27031_11_gram476.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram475_left = true :=
  Tree.checkToFrom_split_eq box27031_11_gram476_run box27031_11_gram476_left_eq box27031_11_gram476_right_eq box27031_11_gram477_checked box27031_11_gram480_checked

private theorem box27031_11_gram483_run : box27031_11_gram475_right.bind (run row27031Orientation.signs 0 0x0) = box27031_11_gram475_right :=
  run_from_zero row27031Orientation.signs 0 box27031_11_gram475_right

private def box27031_11_gram483_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram475_right 0 0 0 10 (49093751607856) false).map Grid.toRows)
private def box27031_11_gram483_left : Option (Grid 12) := box27031_11_gram483_leftRows.map Grid.ofRows
private theorem box27031_11_gram483_left_eq : splitChild? row27031Orientation.signs box27031_11_gram475_right 0 0 0 10 (49093751607856) false = box27031_11_gram483_left := by decide +kernel

private def box27031_11_gram483_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram475_right 0 0 0 10 (49093751607856) true).map Grid.toRows)
private def box27031_11_gram483_right : Option (Grid 12) := box27031_11_gram483_rightRows.map Grid.ofRows
private theorem box27031_11_gram483_right_eq : splitChild? row27031Orientation.signs box27031_11_gram475_right 0 0 0 10 (49093751607856) true = box27031_11_gram483_right := by decide +kernel

private def box27031_11_gram484_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram483_left.bind (run row27031Orientation.signs 6 0x70a2a27070a2a27070a2a270))).map Grid.toRows)
private def box27031_11_gram484_run0 : Option (Grid 12) := box27031_11_gram484_run0Rows.map Grid.ofRows
private theorem box27031_11_gram484_run0_eq : (box27031_11_gram483_left.bind (run row27031Orientation.signs 6 0x70a2a27070a2a27070a2a270)) = box27031_11_gram484_run0 := by decide +kernel

private theorem box27031_11_gram484_run : box27031_11_gram483_left.bind (run row27031Orientation.signs 6 0x70a2a27070a2a27070a2a270) = box27031_11_gram484_run0 :=
  box27031_11_gram484_run0_eq

private def box27031_11_gram484_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram484_run0 0 0 4 7 (-48336613357175) false).map Grid.toRows)
private def box27031_11_gram484_left : Option (Grid 12) := box27031_11_gram484_leftRows.map Grid.ofRows
private theorem box27031_11_gram484_left_eq : splitChild? row27031Orientation.signs box27031_11_gram484_run0 0 0 4 7 (-48336613357175) false = box27031_11_gram484_left := by decide +kernel

private def box27031_11_gram484_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram484_run0 0 0 4 7 (-48336613357175) true).map Grid.toRows)
private def box27031_11_gram484_right : Option (Grid 12) := box27031_11_gram484_rightRows.map Grid.ofRows
private theorem box27031_11_gram484_right_eq : splitChild? row27031Orientation.signs box27031_11_gram484_run0 0 0 4 7 (-48336613357175) true = box27031_11_gram484_right := by decide +kernel

private def box27031_11_gram485_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram484_left.bind (run row27031Orientation.signs 4 0x7420429792744270))).map Grid.toRows)
private def box27031_11_gram485_run0 : Option (Grid 12) := box27031_11_gram485_run0Rows.map Grid.ofRows
private theorem box27031_11_gram485_run0_eq : (box27031_11_gram484_left.bind (run row27031Orientation.signs 4 0x7420429792744270)) = box27031_11_gram485_run0 := by decide +kernel

private theorem box27031_11_gram485_run : box27031_11_gram484_left.bind (run row27031Orientation.signs 4 0x7420429792744270) = box27031_11_gram485_run0 :=
  box27031_11_gram485_run0_eq

def box27031_11_gram485 : Tree 12 := .close 4 0x7420429792744270
private theorem box27031_11_gram485_checked : box27031_11_gram485.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram484_left = true :=
  Tree.checkToFrom_close_eq box27031_11_gram485_run (by decide +kernel)

private def box27031_11_gram486_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram484_right.bind (run row27031Orientation.signs 15 0x914091439072934190419031927491439072934142979274917442707140))).map Grid.toRows)
private def box27031_11_gram486_run0 : Option (Grid 12) := box27031_11_gram486_run0Rows.map Grid.ofRows
private theorem box27031_11_gram486_run0_eq : (box27031_11_gram484_right.bind (run row27031Orientation.signs 15 0x914091439072934190419031927491439072934142979274917442707140)) = box27031_11_gram486_run0 := by decide +kernel

private theorem box27031_11_gram486_run : box27031_11_gram484_right.bind (run row27031Orientation.signs 15 0x914091439072934190419031927491439072934142979274917442707140) = box27031_11_gram486_run0 :=
  box27031_11_gram486_run0_eq

def box27031_11_gram486 : Tree 12 := .close 15 0x914091439072934190419031927491439072934142979274917442707140
private theorem box27031_11_gram486_checked : box27031_11_gram486.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram484_right = true :=
  Tree.checkToFrom_close_eq box27031_11_gram486_run (by decide +kernel)

def box27031_11_gram484 : Tree 12 := .split 6 0x70a2a27070a2a27070a2a270 4 7 (-48336613357175) box27031_11_gram485 box27031_11_gram486
private theorem box27031_11_gram484_checked : box27031_11_gram484.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram483_left = true :=
  Tree.checkToFrom_split_eq box27031_11_gram484_run box27031_11_gram484_left_eq box27031_11_gram484_right_eq box27031_11_gram485_checked box27031_11_gram486_checked

private def box27031_11_gram487_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram483_right.bind (run row27031Orientation.signs 30 0x9174914370a29341a27071409174914370a29341a27071409174914370a29341a27071409174914370a29341a2707140917470a2a270714070a2a270))).map Grid.toRows)
private def box27031_11_gram487_run0 : Option (Grid 12) := box27031_11_gram487_run0Rows.map Grid.ofRows
private theorem box27031_11_gram487_run0_eq : (box27031_11_gram483_right.bind (run row27031Orientation.signs 30 0x9174914370a29341a27071409174914370a29341a27071409174914370a29341a27071409174914370a29341a2707140917470a2a270714070a2a270)) = box27031_11_gram487_run0 := by decide +kernel

private theorem box27031_11_gram487_run : box27031_11_gram483_right.bind (run row27031Orientation.signs 30 0x9174914370a29341a27071409174914370a29341a27071409174914370a29341a27071409174914370a29341a2707140917470a2a270714070a2a270) = box27031_11_gram487_run0 :=
  box27031_11_gram487_run0_eq

private def box27031_11_gram487_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram487_run0 0 0 4 7 (-48336613357175) false).map Grid.toRows)
private def box27031_11_gram487_left : Option (Grid 12) := box27031_11_gram487_leftRows.map Grid.ofRows
private theorem box27031_11_gram487_left_eq : splitChild? row27031Orientation.signs box27031_11_gram487_run0 0 0 4 7 (-48336613357175) false = box27031_11_gram487_left := by decide +kernel

private def box27031_11_gram487_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram487_run0 0 0 4 7 (-48336613357175) true).map Grid.toRows)
private def box27031_11_gram487_right : Option (Grid 12) := box27031_11_gram487_rightRows.map Grid.ofRows
private theorem box27031_11_gram487_right_eq : splitChild? row27031Orientation.signs box27031_11_gram487_run0 0 0 4 7 (-48336613357175) true = box27031_11_gram487_right := by decide +kernel

private def box27031_11_gram488_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram487_left.bind (run row27031Orientation.signs 4 0x7420429792744270))).map Grid.toRows)
private def box27031_11_gram488_run0 : Option (Grid 12) := box27031_11_gram488_run0Rows.map Grid.ofRows
private theorem box27031_11_gram488_run0_eq : (box27031_11_gram487_left.bind (run row27031Orientation.signs 4 0x7420429792744270)) = box27031_11_gram488_run0 := by decide +kernel

private theorem box27031_11_gram488_run : box27031_11_gram487_left.bind (run row27031Orientation.signs 4 0x7420429792744270) = box27031_11_gram488_run0 :=
  box27031_11_gram488_run0_eq

def box27031_11_gram488 : Tree 12 := .close 4 0x7420429792744270
private theorem box27031_11_gram488_checked : box27031_11_gram488.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram487_left = true :=
  Tree.checkToFrom_close_eq box27031_11_gram488_run (by decide +kernel)

private def box27031_11_gram489_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram487_right.bind (run row27031Orientation.signs 12 0x914091439072934190419274917490749143934142707140))).map Grid.toRows)
private def box27031_11_gram489_run0 : Option (Grid 12) := box27031_11_gram489_run0Rows.map Grid.ofRows
private theorem box27031_11_gram489_run0_eq : (box27031_11_gram487_right.bind (run row27031Orientation.signs 12 0x914091439072934190419274917490749143934142707140)) = box27031_11_gram489_run0 := by decide +kernel

private theorem box27031_11_gram489_run : box27031_11_gram487_right.bind (run row27031Orientation.signs 12 0x914091439072934190419274917490749143934142707140) = box27031_11_gram489_run0 :=
  box27031_11_gram489_run0_eq

def box27031_11_gram489 : Tree 12 := .close 12 0x914091439072934190419274917490749143934142707140
private theorem box27031_11_gram489_checked : box27031_11_gram489.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram487_right = true :=
  Tree.checkToFrom_close_eq box27031_11_gram489_run (by decide +kernel)

def box27031_11_gram487 : Tree 12 := .split 30 0x9174914370a29341a27071409174914370a29341a27071409174914370a29341a27071409174914370a29341a2707140917470a2a270714070a2a270 4 7 (-48336613357175) box27031_11_gram488 box27031_11_gram489
private theorem box27031_11_gram487_checked : box27031_11_gram487.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram483_right = true :=
  Tree.checkToFrom_split_eq box27031_11_gram487_run box27031_11_gram487_left_eq box27031_11_gram487_right_eq box27031_11_gram488_checked box27031_11_gram489_checked

def box27031_11_gram483 : Tree 12 := .split 0 0x0 0 10 (49093751607856) box27031_11_gram484 box27031_11_gram487
private theorem box27031_11_gram483_checked : box27031_11_gram483.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram475_right = true :=
  Tree.checkToFrom_split_eq box27031_11_gram483_run box27031_11_gram483_left_eq box27031_11_gram483_right_eq box27031_11_gram484_checked box27031_11_gram487_checked

def box27031_11_gram475 : Tree 12 := .split 9 0x42317130421032107340213070a273a032a0 4 7 (-71177256309251) box27031_11_gram476 box27031_11_gram483
private theorem box27031_11_gram475_checked : box27031_11_gram475.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram457_right = true :=
  Tree.checkToFrom_split_eq box27031_11_gram475_run box27031_11_gram475_left_eq box27031_11_gram475_right_eq box27031_11_gram476_checked box27031_11_gram483_checked

def box27031_11_gram457 : Tree 12 := .split 0 0x0 0 10 (25701491096078) box27031_11_gram458 box27031_11_gram475
private theorem box27031_11_gram457_checked : box27031_11_gram457.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram435_right = true :=
  Tree.checkToFrom_split_eq box27031_11_gram457_run box27031_11_gram457_left_eq box27031_11_gram457_right_eq box27031_11_gram458_checked box27031_11_gram475_checked

def box27031_11_gram435 : Tree 12 := .split 0 0x0 0 7 (91422947199284) box27031_11_gram436 box27031_11_gram457
theorem box27031_11_gram435_checked : box27031_11_gram435.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram357_right = true :=
  Tree.checkToFrom_split_eq box27031_11_gram435_run box27031_11_gram435_left_eq box27031_11_gram435_right_eq box27031_11_gram436_checked box27031_11_gram457_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
