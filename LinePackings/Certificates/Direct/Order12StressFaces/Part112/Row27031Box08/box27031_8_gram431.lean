module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box08.Bounds

/-! # Gram checks for row 27031 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27031_8_gram431_run : box27031_8_gram357_right.bind (run row27031Orientation.signs 0 0x0) = box27031_8_gram357_right :=
  run_from_zero row27031Orientation.signs 0 box27031_8_gram357_right

private def box27031_8_gram431_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram357_right 0 0 0 7 (89076809054364) false).map Grid.toRows)
private def box27031_8_gram431_left : Option (Grid 12) := box27031_8_gram431_leftRows.map Grid.ofRows
private theorem box27031_8_gram431_left_eq : splitChild? row27031Orientation.signs box27031_8_gram357_right 0 0 0 7 (89076809054364) false = box27031_8_gram431_left := by decide +kernel

private def box27031_8_gram431_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram357_right 0 0 0 7 (89076809054364) true).map Grid.toRows)
private def box27031_8_gram431_right : Option (Grid 12) := box27031_8_gram431_rightRows.map Grid.ofRows
private theorem box27031_8_gram431_right_eq : splitChild? row27031Orientation.signs box27031_8_gram357_right 0 0 0 7 (89076809054364) true = box27031_8_gram431_right := by decide +kernel

private theorem box27031_8_gram432_run : box27031_8_gram431_left.bind (run row27031Orientation.signs 0 0x0) = box27031_8_gram431_left :=
  run_from_zero row27031Orientation.signs 0 box27031_8_gram431_left

private def box27031_8_gram432_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram431_left 0 0 0 10 (28377220054539) false).map Grid.toRows)
private def box27031_8_gram432_left : Option (Grid 12) := box27031_8_gram432_leftRows.map Grid.ofRows
private theorem box27031_8_gram432_left_eq : splitChild? row27031Orientation.signs box27031_8_gram431_left 0 0 0 10 (28377220054539) false = box27031_8_gram432_left := by decide +kernel

private def box27031_8_gram432_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram431_left 0 0 0 10 (28377220054539) true).map Grid.toRows)
private def box27031_8_gram432_right : Option (Grid 12) := box27031_8_gram432_rightRows.map Grid.ofRows
private theorem box27031_8_gram432_right_eq : splitChild? row27031Orientation.signs box27031_8_gram431_left 0 0 0 10 (28377220054539) true = box27031_8_gram432_right := by decide +kernel

private def box27031_8_gram433_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram432_left.bind (run row27031Orientation.signs 5 0x87a080a3a430a410a310))).map Grid.toRows)
private def box27031_8_gram433_run0 : Option (Grid 12) := box27031_8_gram433_run0Rows.map Grid.ofRows
private theorem box27031_8_gram433_run0_eq : (box27031_8_gram432_left.bind (run row27031Orientation.signs 5 0x87a080a3a430a410a310)) = box27031_8_gram433_run0 := by decide +kernel

private theorem box27031_8_gram433_run : box27031_8_gram432_left.bind (run row27031Orientation.signs 5 0x87a080a3a430a410a310) = box27031_8_gram433_run0 :=
  box27031_8_gram433_run0_eq

private def box27031_8_gram433_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram433_run0 0 0 4 7 (-68451477373796) false).map Grid.toRows)
private def box27031_8_gram433_left : Option (Grid 12) := box27031_8_gram433_leftRows.map Grid.ofRows
private theorem box27031_8_gram433_left_eq : splitChild? row27031Orientation.signs box27031_8_gram433_run0 0 0 4 7 (-68451477373796) false = box27031_8_gram433_left := by decide +kernel

private def box27031_8_gram433_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram433_run0 0 0 4 7 (-68451477373796) true).map Grid.toRows)
private def box27031_8_gram433_right : Option (Grid 12) := box27031_8_gram433_rightRows.map Grid.ofRows
private theorem box27031_8_gram433_right_eq : splitChild? row27031Orientation.signs box27031_8_gram433_run0 0 0 4 7 (-68451477373796) true = box27031_8_gram433_right := by decide +kernel

private def box27031_8_gram434_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram433_left.bind (run row27031Orientation.signs 27 0x7094907274a0a480927090a470a4a974804384a074a0a48090a7a974804384a0a480804384a0804384a0847087a080a3a340a497a470))).map Grid.toRows)
private def box27031_8_gram434_run0 : Option (Grid 12) := box27031_8_gram434_run0Rows.map Grid.ofRows
private theorem box27031_8_gram434_run0_eq : (box27031_8_gram433_left.bind (run row27031Orientation.signs 27 0x7094907274a0a480927090a470a4a974804384a074a0a48090a7a974804384a0a480804384a0804384a0847087a080a3a340a497a470)) = box27031_8_gram434_run0 := by decide +kernel

private theorem box27031_8_gram434_run : box27031_8_gram433_left.bind (run row27031Orientation.signs 27 0x7094907274a0a480927090a470a4a974804384a074a0a48090a7a974804384a0a480804384a0804384a0847087a080a3a340a497a470) = box27031_8_gram434_run0 :=
  box27031_8_gram434_run0_eq

def box27031_8_gram434 : Tree 12 := .close 27 0x7094907274a0a480927090a470a4a974804384a074a0a48090a7a974804384a0a480804384a0804384a0847087a080a3a340a497a470
private theorem box27031_8_gram434_checked : box27031_8_gram434.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram433_left = true :=
  Tree.checkToFrom_close_eq box27031_8_gram434_run (by decide +kernel)

private def box27031_8_gram435_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram433_right.bind (run row27031Orientation.signs 8 0x40a8804384a084708043a47084708740))).map Grid.toRows)
private def box27031_8_gram435_run0 : Option (Grid 12) := box27031_8_gram435_run0Rows.map Grid.ofRows
private theorem box27031_8_gram435_run0_eq : (box27031_8_gram433_right.bind (run row27031Orientation.signs 8 0x40a8804384a084708043a47084708740)) = box27031_8_gram435_run0 := by decide +kernel

private theorem box27031_8_gram435_run : box27031_8_gram433_right.bind (run row27031Orientation.signs 8 0x40a8804384a084708043a47084708740) = box27031_8_gram435_run0 :=
  box27031_8_gram435_run0_eq

def box27031_8_gram435 : Tree 12 := .close 8 0x40a8804384a084708043a47084708740
private theorem box27031_8_gram435_checked : box27031_8_gram435.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram433_right = true :=
  Tree.checkToFrom_close_eq box27031_8_gram435_run (by decide +kernel)

def box27031_8_gram433 : Tree 12 := .split 5 0x87a080a3a430a410a310 4 7 (-68451477373796) box27031_8_gram434 box27031_8_gram435
private theorem box27031_8_gram433_checked : box27031_8_gram433.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram432_left = true :=
  Tree.checkToFrom_split_eq box27031_8_gram433_run box27031_8_gram433_left_eq box27031_8_gram433_right_eq box27031_8_gram434_checked box27031_8_gram435_checked

private def box27031_8_gram436_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram432_right.bind (run row27031Orientation.signs 5 0x71203210213032a0a430))).map Grid.toRows)
private def box27031_8_gram436_run0 : Option (Grid 12) := box27031_8_gram436_run0Rows.map Grid.ofRows
private theorem box27031_8_gram436_run0_eq : (box27031_8_gram432_right.bind (run row27031Orientation.signs 5 0x71203210213032a0a430)) = box27031_8_gram436_run0 := by decide +kernel

private theorem box27031_8_gram436_run : box27031_8_gram432_right.bind (run row27031Orientation.signs 5 0x71203210213032a0a430) = box27031_8_gram436_run0 :=
  box27031_8_gram436_run0_eq

private def box27031_8_gram436_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram436_run0 0 0 4 7 (-68451477373796) false).map Grid.toRows)
private def box27031_8_gram436_left : Option (Grid 12) := box27031_8_gram436_leftRows.map Grid.ofRows
private theorem box27031_8_gram436_left_eq : splitChild? row27031Orientation.signs box27031_8_gram436_run0 0 0 4 7 (-68451477373796) false = box27031_8_gram436_left := by decide +kernel

private def box27031_8_gram436_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram436_run0 0 0 4 7 (-68451477373796) true).map Grid.toRows)
private def box27031_8_gram436_right : Option (Grid 12) := box27031_8_gram436_rightRows.map Grid.ofRows
private theorem box27031_8_gram436_right_eq : splitChild? row27031Orientation.signs box27031_8_gram436_run0 0 0 4 7 (-68451477373796) true = box27031_8_gram436_right := by decide +kernel

private def box27031_8_gram437_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram436_left.bind (run row27031Orientation.signs 5 0x73417130734173407140))).map Grid.toRows)
private def box27031_8_gram437_run0 : Option (Grid 12) := box27031_8_gram437_run0Rows.map Grid.ofRows
private theorem box27031_8_gram437_run0_eq : (box27031_8_gram436_left.bind (run row27031Orientation.signs 5 0x73417130734173407140)) = box27031_8_gram437_run0 := by decide +kernel

private theorem box27031_8_gram437_run : box27031_8_gram436_left.bind (run row27031Orientation.signs 5 0x73417130734173407140) = box27031_8_gram437_run0 :=
  box27031_8_gram437_run0_eq

private def box27031_8_gram437_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram437_run0 0 0 0 7 (55653921726228) false).map Grid.toRows)
private def box27031_8_gram437_left : Option (Grid 12) := box27031_8_gram437_leftRows.map Grid.ofRows
private theorem box27031_8_gram437_left_eq : splitChild? row27031Orientation.signs box27031_8_gram437_run0 0 0 0 7 (55653921726228) false = box27031_8_gram437_left := by decide +kernel

private def box27031_8_gram437_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram437_run0 0 0 0 7 (55653921726228) true).map Grid.toRows)
private def box27031_8_gram437_right : Option (Grid 12) := box27031_8_gram437_rightRows.map Grid.ofRows
private theorem box27031_8_gram437_right_eq : splitChild? row27031Orientation.signs box27031_8_gram437_run0 0 0 0 7 (55653921726228) true = box27031_8_gram437_right := by decide +kernel

private def box27031_8_gram438_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram437_left.bind (run row27031Orientation.signs 32 0x42303210429792313240213074203210429792749174934142313240714021307420321042979274917442317130213073203210429792744231213032102130327073407140))).map Grid.toRows)
private def box27031_8_gram438_run0 : Option (Grid 12) := box27031_8_gram438_run0Rows.map Grid.ofRows
private theorem box27031_8_gram438_run0_eq : (box27031_8_gram437_left.bind (run row27031Orientation.signs 32 0x42303210429792313240213074203210429792749174934142313240714021307420321042979274917442317130213073203210429792744231213032102130327073407140)) = box27031_8_gram438_run0 := by decide +kernel

private def box27031_8_gram438_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram438_run0.bind (run row27031Orientation.signs 3 0x423032104297))).map Grid.toRows)
private def box27031_8_gram438_run32 : Option (Grid 12) := box27031_8_gram438_run32Rows.map Grid.ofRows
private theorem box27031_8_gram438_run32_eq : (box27031_8_gram438_run0.bind (run row27031Orientation.signs 3 0x423032104297)) = box27031_8_gram438_run32 := by decide +kernel

private theorem box27031_8_gram438_run : box27031_8_gram437_left.bind (run row27031Orientation.signs 35 0x42303210429792313240213074203210429792749174934142313240714021307420321042979274917442317130213073203210429792744231213032102130327073407140) = box27031_8_gram438_run32 :=
  run_from_eq row27031Orientation.signs 32 3 0x42303210429792313240213074203210429792749174934142313240714021307420321042979274917442317130213073203210429792744231213032102130327073407140 box27031_8_gram438_run0_eq (box27031_8_gram438_run32_eq)

def box27031_8_gram438 : Tree 12 := .close 35 0x42303210429792313240213074203210429792749174934142313240714021307420321042979274917442317130213073203210429792744231213032102130327073407140
private theorem box27031_8_gram438_checked : box27031_8_gram438.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram437_left = true :=
  Tree.checkToFrom_close_eq box27031_8_gram438_run (by decide +kernel)

private def box27031_8_gram439_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram437_right.bind (run row27031Orientation.signs 10 0x2130321021303210213032102130427032707340))).map Grid.toRows)
private def box27031_8_gram439_run0 : Option (Grid 12) := box27031_8_gram439_run0Rows.map Grid.ofRows
private theorem box27031_8_gram439_run0_eq : (box27031_8_gram437_right.bind (run row27031Orientation.signs 10 0x2130321021303210213032102130427032707340)) = box27031_8_gram439_run0 := by decide +kernel

private theorem box27031_8_gram439_run : box27031_8_gram437_right.bind (run row27031Orientation.signs 10 0x2130321021303210213032102130427032707340) = box27031_8_gram439_run0 :=
  box27031_8_gram439_run0_eq

private def box27031_8_gram439_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram439_run0 0 0 0 10 (51926222690084) false).map Grid.toRows)
private def box27031_8_gram439_left : Option (Grid 12) := box27031_8_gram439_leftRows.map Grid.ofRows
private theorem box27031_8_gram439_left_eq : splitChild? row27031Orientation.signs box27031_8_gram439_run0 0 0 0 10 (51926222690084) false = box27031_8_gram439_left := by decide +kernel

private def box27031_8_gram439_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram439_run0 0 0 0 10 (51926222690084) true).map Grid.toRows)
private def box27031_8_gram439_right : Option (Grid 12) := box27031_8_gram439_rightRows.map Grid.ofRows
private theorem box27031_8_gram439_right_eq : splitChild? row27031Orientation.signs box27031_8_gram439_run0 0 0 0 10 (51926222690084) true = box27031_8_gram439_right := by decide +kernel

private def box27031_8_gram440_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram439_left.bind (run row27031Orientation.signs 3 0x42a0a470a270))).map Grid.toRows)
private def box27031_8_gram440_run0 : Option (Grid 12) := box27031_8_gram440_run0Rows.map Grid.ofRows
private theorem box27031_8_gram440_run0_eq : (box27031_8_gram439_left.bind (run row27031Orientation.signs 3 0x42a0a470a270)) = box27031_8_gram440_run0 := by decide +kernel

private theorem box27031_8_gram440_run : box27031_8_gram439_left.bind (run row27031Orientation.signs 3 0x42a0a470a270) = box27031_8_gram440_run0 :=
  box27031_8_gram440_run0_eq

private def box27031_8_gram440_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram440_run0 0 0 4 7 (-91561698861648) false).map Grid.toRows)
private def box27031_8_gram440_left : Option (Grid 12) := box27031_8_gram440_leftRows.map Grid.ofRows
private theorem box27031_8_gram440_left_eq : splitChild? row27031Orientation.signs box27031_8_gram440_run0 0 0 4 7 (-91561698861648) false = box27031_8_gram440_left := by decide +kernel

private def box27031_8_gram440_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram440_run0 0 0 4 7 (-91561698861648) true).map Grid.toRows)
private def box27031_8_gram440_right : Option (Grid 12) := box27031_8_gram440_rightRows.map Grid.ofRows
private theorem box27031_8_gram440_right_eq : splitChild? row27031Orientation.signs box27031_8_gram440_run0 0 0 4 7 (-91561698861648) true = box27031_8_gram440_right := by decide +kernel

private def box27031_8_gram441_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram440_left.bind (run row27031Orientation.signs 10 0x709490749043907292a19341a140a97491747140))).map Grid.toRows)
private def box27031_8_gram441_run0 : Option (Grid 12) := box27031_8_gram441_run0Rows.map Grid.ofRows
private theorem box27031_8_gram441_run0_eq : (box27031_8_gram440_left.bind (run row27031Orientation.signs 10 0x709490749043907292a19341a140a97491747140)) = box27031_8_gram441_run0 := by decide +kernel

private theorem box27031_8_gram441_run : box27031_8_gram440_left.bind (run row27031Orientation.signs 10 0x709490749043907292a19341a140a97491747140) = box27031_8_gram441_run0 :=
  box27031_8_gram441_run0_eq

def box27031_8_gram441 : Tree 12 := .close 10 0x709490749043907292a19341a140a97491747140
private theorem box27031_8_gram441_checked : box27031_8_gram441.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram440_left = true :=
  Tree.checkToFrom_close_eq box27031_8_gram441_run (by decide +kernel)

private def box27031_8_gram442_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram440_right.bind (run row27031Orientation.signs 16 0x914393729172934192413240214092a74297a974927491744270327073407140))).map Grid.toRows)
private def box27031_8_gram442_run0 : Option (Grid 12) := box27031_8_gram442_run0Rows.map Grid.ofRows
private theorem box27031_8_gram442_run0_eq : (box27031_8_gram440_right.bind (run row27031Orientation.signs 16 0x914393729172934192413240214092a74297a974927491744270327073407140)) = box27031_8_gram442_run0 := by decide +kernel

private theorem box27031_8_gram442_run : box27031_8_gram440_right.bind (run row27031Orientation.signs 16 0x914393729172934192413240214092a74297a974927491744270327073407140) = box27031_8_gram442_run0 :=
  box27031_8_gram442_run0_eq

def box27031_8_gram442 : Tree 12 := .close 16 0x914393729172934192413240214092a74297a974927491744270327073407140
private theorem box27031_8_gram442_checked : box27031_8_gram442.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram440_right = true :=
  Tree.checkToFrom_close_eq box27031_8_gram442_run (by decide +kernel)

def box27031_8_gram440 : Tree 12 := .split 3 0x42a0a470a270 4 7 (-91561698861648) box27031_8_gram441 box27031_8_gram442
private theorem box27031_8_gram440_checked : box27031_8_gram440.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram439_left = true :=
  Tree.checkToFrom_split_eq box27031_8_gram440_run box27031_8_gram440_left_eq box27031_8_gram440_right_eq box27031_8_gram441_checked box27031_8_gram442_checked

private def box27031_8_gram443_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram439_right.bind (run row27031Orientation.signs 32 0x429792a4a974a451423154a0a1402140321092a74297a974a45142315021a140214092a74297a974a4514231a14092a7a974a451a140a451a140a451a140a451a470a270a120))).map Grid.toRows)
private def box27031_8_gram443_run0 : Option (Grid 12) := box27031_8_gram443_run0Rows.map Grid.ofRows
private theorem box27031_8_gram443_run0_eq : (box27031_8_gram439_right.bind (run row27031Orientation.signs 32 0x429792a4a974a451423154a0a1402140321092a74297a974a45142315021a140214092a74297a974a4514231a14092a7a974a451a140a451a140a451a140a451a470a270a120)) = box27031_8_gram443_run0 := by decide +kernel

private def box27031_8_gram443_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram443_run0.bind (run row27031Orientation.signs 3 0x429792a4a974))).map Grid.toRows)
private def box27031_8_gram443_run32 : Option (Grid 12) := box27031_8_gram443_run32Rows.map Grid.ofRows
private theorem box27031_8_gram443_run32_eq : (box27031_8_gram443_run0.bind (run row27031Orientation.signs 3 0x429792a4a974)) = box27031_8_gram443_run32 := by decide +kernel

private theorem box27031_8_gram443_run : box27031_8_gram439_right.bind (run row27031Orientation.signs 35 0x429792a4a974a451423154a0a1402140321092a74297a974a45142315021a140214092a74297a974a4514231a14092a7a974a451a140a451a140a451a140a451a470a270a120) = box27031_8_gram443_run32 :=
  run_from_eq row27031Orientation.signs 32 3 0x429792a4a974a451423154a0a1402140321092a74297a974a45142315021a140214092a74297a974a4514231a14092a7a974a451a140a451a140a451a140a451a470a270a120 box27031_8_gram443_run0_eq (box27031_8_gram443_run32_eq)

def box27031_8_gram443 : Tree 12 := .close 35 0x429792a4a974a451423154a0a1402140321092a74297a974a45142315021a140214092a74297a974a4514231a14092a7a974a451a140a451a140a451a140a451a470a270a120
private theorem box27031_8_gram443_checked : box27031_8_gram443.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram439_right = true :=
  Tree.checkToFrom_close_eq box27031_8_gram443_run (by decide +kernel)

def box27031_8_gram439 : Tree 12 := .split 10 0x2130321021303210213032102130427032707340 0 10 (51926222690084) box27031_8_gram440 box27031_8_gram443
private theorem box27031_8_gram439_checked : box27031_8_gram439.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram437_right = true :=
  Tree.checkToFrom_split_eq box27031_8_gram439_run box27031_8_gram439_left_eq box27031_8_gram439_right_eq box27031_8_gram440_checked box27031_8_gram443_checked

def box27031_8_gram437 : Tree 12 := .split 5 0x73417130734173407140 0 7 (55653921726228) box27031_8_gram438 box27031_8_gram439
private theorem box27031_8_gram437_checked : box27031_8_gram437.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram436_left = true :=
  Tree.checkToFrom_split_eq box27031_8_gram437_run box27031_8_gram437_left_eq box27031_8_gram437_right_eq box27031_8_gram438_checked box27031_8_gram439_checked

private def box27031_8_gram444_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram436_right.bind (run row27031Orientation.signs 22 0x9143934121303210914393419031213091439341914393419143904393419143934132707340917473417140))).map Grid.toRows)
private def box27031_8_gram444_run0 : Option (Grid 12) := box27031_8_gram444_run0Rows.map Grid.ofRows
private theorem box27031_8_gram444_run0_eq : (box27031_8_gram436_right.bind (run row27031Orientation.signs 22 0x9143934121303210914393419031213091439341914393419143904393419143934132707340917473417140)) = box27031_8_gram444_run0 := by decide +kernel

private theorem box27031_8_gram444_run : box27031_8_gram436_right.bind (run row27031Orientation.signs 22 0x9143934121303210914393419031213091439341914393419143904393419143934132707340917473417140) = box27031_8_gram444_run0 :=
  box27031_8_gram444_run0_eq

private def box27031_8_gram444_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram444_run0 0 0 0 7 (55653921726228) false).map Grid.toRows)
private def box27031_8_gram444_left : Option (Grid 12) := box27031_8_gram444_leftRows.map Grid.ofRows
private theorem box27031_8_gram444_left_eq : splitChild? row27031Orientation.signs box27031_8_gram444_run0 0 0 0 7 (55653921726228) false = box27031_8_gram444_left := by decide +kernel

private def box27031_8_gram444_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram444_run0 0 0 0 7 (55653921726228) true).map Grid.toRows)
private def box27031_8_gram444_right : Option (Grid 12) := box27031_8_gram444_rightRows.map Grid.ofRows
private theorem box27031_8_gram444_right_eq : splitChild? row27031Orientation.signs box27031_8_gram444_run0 0 0 0 7 (55653921726228) true = box27031_8_gram444_right := by decide +kernel

private def box27031_8_gram445_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram444_left.bind (run row27031Orientation.signs 10 0x9043937290727032904192313270734073203210))).map Grid.toRows)
private def box27031_8_gram445_run0 : Option (Grid 12) := box27031_8_gram445_run0Rows.map Grid.ofRows
private theorem box27031_8_gram445_run0_eq : (box27031_8_gram444_left.bind (run row27031Orientation.signs 10 0x9043937290727032904192313270734073203210)) = box27031_8_gram445_run0 := by decide +kernel

private theorem box27031_8_gram445_run : box27031_8_gram444_left.bind (run row27031Orientation.signs 10 0x9043937290727032904192313270734073203210) = box27031_8_gram445_run0 :=
  box27031_8_gram445_run0_eq

def box27031_8_gram445 : Tree 12 := .close 10 0x9043937290727032904192313270734073203210
private theorem box27031_8_gram445_checked : box27031_8_gram445.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram444_left = true :=
  Tree.checkToFrom_close_eq box27031_8_gram445_run (by decide +kernel)

private def box27031_8_gram446_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram444_right.bind (run row27031Orientation.signs 8 0x90419140913091439072934192313210))).map Grid.toRows)
private def box27031_8_gram446_run0 : Option (Grid 12) := box27031_8_gram446_run0Rows.map Grid.ofRows
private theorem box27031_8_gram446_run0_eq : (box27031_8_gram444_right.bind (run row27031Orientation.signs 8 0x90419140913091439072934192313210)) = box27031_8_gram446_run0 := by decide +kernel

private theorem box27031_8_gram446_run : box27031_8_gram444_right.bind (run row27031Orientation.signs 8 0x90419140913091439072934192313210) = box27031_8_gram446_run0 :=
  box27031_8_gram446_run0_eq

def box27031_8_gram446 : Tree 12 := .close 8 0x90419140913091439072934192313210
private theorem box27031_8_gram446_checked : box27031_8_gram446.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram444_right = true :=
  Tree.checkToFrom_close_eq box27031_8_gram446_run (by decide +kernel)

def box27031_8_gram444 : Tree 12 := .split 22 0x9143934121303210914393419031213091439341914393419143904393419143934132707340917473417140 0 7 (55653921726228) box27031_8_gram445 box27031_8_gram446
private theorem box27031_8_gram444_checked : box27031_8_gram444.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram436_right = true :=
  Tree.checkToFrom_split_eq box27031_8_gram444_run box27031_8_gram444_left_eq box27031_8_gram444_right_eq box27031_8_gram445_checked box27031_8_gram446_checked

def box27031_8_gram436 : Tree 12 := .split 5 0x71203210213032a0a430 4 7 (-68451477373796) box27031_8_gram437 box27031_8_gram444
private theorem box27031_8_gram436_checked : box27031_8_gram436.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram432_right = true :=
  Tree.checkToFrom_split_eq box27031_8_gram436_run box27031_8_gram436_left_eq box27031_8_gram436_right_eq box27031_8_gram437_checked box27031_8_gram444_checked

def box27031_8_gram432 : Tree 12 := .split 0 0x0 0 10 (28377220054539) box27031_8_gram433 box27031_8_gram436
private theorem box27031_8_gram432_checked : box27031_8_gram432.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram431_left = true :=
  Tree.checkToFrom_split_eq box27031_8_gram432_run box27031_8_gram432_left_eq box27031_8_gram432_right_eq box27031_8_gram433_checked box27031_8_gram436_checked

private theorem box27031_8_gram447_run : box27031_8_gram431_right.bind (run row27031Orientation.signs 0 0x0) = box27031_8_gram431_right :=
  run_from_zero row27031Orientation.signs 0 box27031_8_gram431_right

private def box27031_8_gram447_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram431_right 0 0 0 10 (28377220054539) false).map Grid.toRows)
private def box27031_8_gram447_left : Option (Grid 12) := box27031_8_gram447_leftRows.map Grid.ofRows
private theorem box27031_8_gram447_left_eq : splitChild? row27031Orientation.signs box27031_8_gram431_right 0 0 0 10 (28377220054539) false = box27031_8_gram447_left := by decide +kernel

private def box27031_8_gram447_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram431_right 0 0 0 10 (28377220054539) true).map Grid.toRows)
private def box27031_8_gram447_right : Option (Grid 12) := box27031_8_gram447_rightRows.map Grid.ofRows
private theorem box27031_8_gram447_right_eq : splitChild? row27031Orientation.signs box27031_8_gram431_right 0 0 0 10 (28377220054539) true = box27031_8_gram447_right := by decide +kernel

private def box27031_8_gram448_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram447_left.bind (run row27031Orientation.signs 6 0x70a2a27070a273a0a430a310))).map Grid.toRows)
private def box27031_8_gram448_run0 : Option (Grid 12) := box27031_8_gram448_run0Rows.map Grid.ofRows
private theorem box27031_8_gram448_run0_eq : (box27031_8_gram447_left.bind (run row27031Orientation.signs 6 0x70a2a27070a273a0a430a310)) = box27031_8_gram448_run0 := by decide +kernel

private theorem box27031_8_gram448_run : box27031_8_gram447_left.bind (run row27031Orientation.signs 6 0x70a2a27070a273a0a430a310) = box27031_8_gram448_run0 :=
  box27031_8_gram448_run0_eq

private def box27031_8_gram448_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram448_run0 0 0 4 7 (-68451477373796) false).map Grid.toRows)
private def box27031_8_gram448_left : Option (Grid 12) := box27031_8_gram448_leftRows.map Grid.ofRows
private theorem box27031_8_gram448_left_eq : splitChild? row27031Orientation.signs box27031_8_gram448_run0 0 0 4 7 (-68451477373796) false = box27031_8_gram448_left := by decide +kernel

private def box27031_8_gram448_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram448_run0 0 0 4 7 (-68451477373796) true).map Grid.toRows)
private def box27031_8_gram448_right : Option (Grid 12) := box27031_8_gram448_rightRows.map Grid.ofRows
private theorem box27031_8_gram448_right_eq : splitChild? row27031Orientation.signs box27031_8_gram448_run0 0 0 4 7 (-68451477373796) true = box27031_8_gram448_right := by decide +kernel

private def box27031_8_gram449_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram448_left.bind (run row27031Orientation.signs 2 0x42977340))).map Grid.toRows)
private def box27031_8_gram449_run0 : Option (Grid 12) := box27031_8_gram449_run0Rows.map Grid.ofRows
private theorem box27031_8_gram449_run0_eq : (box27031_8_gram448_left.bind (run row27031Orientation.signs 2 0x42977340)) = box27031_8_gram449_run0 := by decide +kernel

private theorem box27031_8_gram449_run : box27031_8_gram448_left.bind (run row27031Orientation.signs 2 0x42977340) = box27031_8_gram449_run0 :=
  box27031_8_gram449_run0_eq

private def box27031_8_gram449_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram449_run0 0 0 0 7 (121855506507688) false).map Grid.toRows)
private def box27031_8_gram449_left : Option (Grid 12) := box27031_8_gram449_leftRows.map Grid.ofRows
private theorem box27031_8_gram449_left_eq : splitChild? row27031Orientation.signs box27031_8_gram449_run0 0 0 0 7 (121855506507688) false = box27031_8_gram449_left := by decide +kernel

private def box27031_8_gram449_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram449_run0 0 0 0 7 (121855506507688) true).map Grid.toRows)
private def box27031_8_gram449_right : Option (Grid 12) := box27031_8_gram449_rightRows.map Grid.ofRows
private theorem box27031_8_gram449_right_eq : splitChild? row27031Orientation.signs box27031_8_gram449_run0 0 0 0 7 (121855506507688) true = box27031_8_gram449_right := by decide +kernel

private def box27031_8_gram450_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram449_left.bind (run row27031Orientation.signs 4 0x9174a47071407130))).map Grid.toRows)
private def box27031_8_gram450_run0 : Option (Grid 12) := box27031_8_gram450_run0Rows.map Grid.ofRows
private theorem box27031_8_gram450_run0_eq : (box27031_8_gram449_left.bind (run row27031Orientation.signs 4 0x9174a47071407130)) = box27031_8_gram450_run0 := by decide +kernel

private theorem box27031_8_gram450_run : box27031_8_gram449_left.bind (run row27031Orientation.signs 4 0x9174a47071407130) = box27031_8_gram450_run0 :=
  box27031_8_gram450_run0_eq

private def box27031_8_gram450_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram450_run0 0 0 0 10 (4828217418994) false).map Grid.toRows)
private def box27031_8_gram450_left : Option (Grid 12) := box27031_8_gram450_leftRows.map Grid.ofRows
private theorem box27031_8_gram450_left_eq : splitChild? row27031Orientation.signs box27031_8_gram450_run0 0 0 0 10 (4828217418994) false = box27031_8_gram450_left := by decide +kernel

private def box27031_8_gram450_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram450_run0 0 0 0 10 (4828217418994) true).map Grid.toRows)
private def box27031_8_gram450_right : Option (Grid 12) := box27031_8_gram450_rightRows.map Grid.ofRows
private theorem box27031_8_gram450_right_eq : splitChild? row27031Orientation.signs box27031_8_gram450_run0 0 0 0 10 (4828217418994) true = box27031_8_gram450_right := by decide +kernel

private def box27031_8_gram451_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram450_left.bind (run row27031Orientation.signs 8 0x7420429792a1a97142a021a0a270a140))).map Grid.toRows)
private def box27031_8_gram451_run0 : Option (Grid 12) := box27031_8_gram451_run0Rows.map Grid.ofRows
private theorem box27031_8_gram451_run0_eq : (box27031_8_gram450_left.bind (run row27031Orientation.signs 8 0x7420429792a1a97142a021a0a270a140)) = box27031_8_gram451_run0 := by decide +kernel

private theorem box27031_8_gram451_run : box27031_8_gram450_left.bind (run row27031Orientation.signs 8 0x7420429792a1a97142a021a0a270a140) = box27031_8_gram451_run0 :=
  box27031_8_gram451_run0_eq

def box27031_8_gram451 : Tree 12 := .close 8 0x7420429792a1a97142a021a0a270a140
private theorem box27031_8_gram451_checked : box27031_8_gram451.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram450_left = true :=
  Tree.checkToFrom_close_eq box27031_8_gram451_run (by decide +kernel)

private def box27031_8_gram452_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram450_right.bind (run row27031Orientation.signs 23 0x7420429792a1a97442a021a0a480804384a0a480a180804384a0804384a0804384a080a3a470a270a340a140a310))).map Grid.toRows)
private def box27031_8_gram452_run0 : Option (Grid 12) := box27031_8_gram452_run0Rows.map Grid.ofRows
private theorem box27031_8_gram452_run0_eq : (box27031_8_gram450_right.bind (run row27031Orientation.signs 23 0x7420429792a1a97442a021a0a480804384a0a480a180804384a0804384a0804384a080a3a470a270a340a140a310)) = box27031_8_gram452_run0 := by decide +kernel

private theorem box27031_8_gram452_run : box27031_8_gram450_right.bind (run row27031Orientation.signs 23 0x7420429792a1a97442a021a0a480804384a0a480a180804384a0804384a0804384a080a3a470a270a340a140a310) = box27031_8_gram452_run0 :=
  box27031_8_gram452_run0_eq

def box27031_8_gram452 : Tree 12 := .close 23 0x7420429792a1a97442a021a0a480804384a0a480a180804384a0804384a0804384a080a3a470a270a340a140a310
private theorem box27031_8_gram452_checked : box27031_8_gram452.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram450_right = true :=
  Tree.checkToFrom_close_eq box27031_8_gram452_run (by decide +kernel)

def box27031_8_gram450 : Tree 12 := .split 4 0x9174a47071407130 0 10 (4828217418994) box27031_8_gram451 box27031_8_gram452
private theorem box27031_8_gram450_checked : box27031_8_gram450.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram449_left = true :=
  Tree.checkToFrom_split_eq box27031_8_gram450_run box27031_8_gram450_left_eq box27031_8_gram450_right_eq box27031_8_gram451_checked box27031_8_gram452_checked

private def box27031_8_gram453_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram449_right.bind (run row27031Orientation.signs 12 0x42a0a470a270423070a2a2703270734073417140713073a0))).map Grid.toRows)
private def box27031_8_gram453_run0 : Option (Grid 12) := box27031_8_gram453_run0Rows.map Grid.ofRows
private theorem box27031_8_gram453_run0_eq : (box27031_8_gram449_right.bind (run row27031Orientation.signs 12 0x42a0a470a270423070a2a2703270734073417140713073a0)) = box27031_8_gram453_run0 := by decide +kernel

private theorem box27031_8_gram453_run : box27031_8_gram449_right.bind (run row27031Orientation.signs 12 0x42a0a470a270423070a2a2703270734073417140713073a0) = box27031_8_gram453_run0 :=
  box27031_8_gram453_run0_eq

private def box27031_8_gram453_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram453_run0 0 0 0 10 (4828217418994) false).map Grid.toRows)
private def box27031_8_gram453_left : Option (Grid 12) := box27031_8_gram453_leftRows.map Grid.ofRows
private theorem box27031_8_gram453_left_eq : splitChild? row27031Orientation.signs box27031_8_gram453_run0 0 0 0 10 (4828217418994) false = box27031_8_gram453_left := by decide +kernel

private def box27031_8_gram453_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram453_run0 0 0 0 10 (4828217418994) true).map Grid.toRows)
private def box27031_8_gram453_right : Option (Grid 12) := box27031_8_gram453_rightRows.map Grid.ofRows
private theorem box27031_8_gram453_right_eq : splitChild? row27031Orientation.signs box27031_8_gram453_run0 0 0 0 10 (4828217418994) true = box27031_8_gram453_right := by decide +kernel

private def box27031_8_gram454_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram453_left.bind (run row27031Orientation.signs 19 0x7420429792a1a97121a0a140a42042979274429792744297927491744297927442a0a470a270))).map Grid.toRows)
private def box27031_8_gram454_run0 : Option (Grid 12) := box27031_8_gram454_run0Rows.map Grid.ofRows
private theorem box27031_8_gram454_run0_eq : (box27031_8_gram453_left.bind (run row27031Orientation.signs 19 0x7420429792a1a97121a0a140a42042979274429792744297927491744297927442a0a470a270)) = box27031_8_gram454_run0 := by decide +kernel

private theorem box27031_8_gram454_run : box27031_8_gram453_left.bind (run row27031Orientation.signs 19 0x7420429792a1a97121a0a140a42042979274429792744297927491744297927442a0a470a270) = box27031_8_gram454_run0 :=
  box27031_8_gram454_run0_eq

def box27031_8_gram454 : Tree 12 := .close 19 0x7420429792a1a97121a0a140a42042979274429792744297927491744297927442a0a470a270
private theorem box27031_8_gram454_checked : box27031_8_gram454.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram453_left = true :=
  Tree.checkToFrom_close_eq box27031_8_gram454_run (by decide +kernel)

private def box27031_8_gram455_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram453_right.bind (run row27031Orientation.signs 19 0xa094a9749074907292a1a97121a0a1407140a4207420429792749174a470a270427070a2a270))).map Grid.toRows)
private def box27031_8_gram455_run0 : Option (Grid 12) := box27031_8_gram455_run0Rows.map Grid.ofRows
private theorem box27031_8_gram455_run0_eq : (box27031_8_gram453_right.bind (run row27031Orientation.signs 19 0xa094a9749074907292a1a97121a0a1407140a4207420429792749174a470a270427070a2a270)) = box27031_8_gram455_run0 := by decide +kernel

private theorem box27031_8_gram455_run : box27031_8_gram453_right.bind (run row27031Orientation.signs 19 0xa094a9749074907292a1a97121a0a1407140a4207420429792749174a470a270427070a2a270) = box27031_8_gram455_run0 :=
  box27031_8_gram455_run0_eq

def box27031_8_gram455 : Tree 12 := .close 19 0xa094a9749074907292a1a97121a0a1407140a4207420429792749174a470a270427070a2a270
private theorem box27031_8_gram455_checked : box27031_8_gram455.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram453_right = true :=
  Tree.checkToFrom_close_eq box27031_8_gram455_run (by decide +kernel)

def box27031_8_gram453 : Tree 12 := .split 12 0x42a0a470a270423070a2a2703270734073417140713073a0 0 10 (4828217418994) box27031_8_gram454 box27031_8_gram455
private theorem box27031_8_gram453_checked : box27031_8_gram453.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram449_right = true :=
  Tree.checkToFrom_split_eq box27031_8_gram453_run box27031_8_gram453_left_eq box27031_8_gram453_right_eq box27031_8_gram454_checked box27031_8_gram455_checked

def box27031_8_gram449 : Tree 12 := .split 2 0x42977340 0 7 (121855506507688) box27031_8_gram450 box27031_8_gram453
private theorem box27031_8_gram449_checked : box27031_8_gram449.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram448_left = true :=
  Tree.checkToFrom_split_eq box27031_8_gram449_run box27031_8_gram449_left_eq box27031_8_gram449_right_eq box27031_8_gram450_checked box27031_8_gram453_checked

private def box27031_8_gram456_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram448_right.bind (run row27031Orientation.signs 1 0x4297))).map Grid.toRows)
private def box27031_8_gram456_run0 : Option (Grid 12) := box27031_8_gram456_run0Rows.map Grid.ofRows
private theorem box27031_8_gram456_run0_eq : (box27031_8_gram448_right.bind (run row27031Orientation.signs 1 0x4297)) = box27031_8_gram456_run0 := by decide +kernel

private theorem box27031_8_gram456_run : box27031_8_gram448_right.bind (run row27031Orientation.signs 1 0x4297) = box27031_8_gram456_run0 :=
  box27031_8_gram456_run0_eq

private def box27031_8_gram456_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram456_run0 0 0 0 7 (121855506507688) false).map Grid.toRows)
private def box27031_8_gram456_left : Option (Grid 12) := box27031_8_gram456_leftRows.map Grid.ofRows
private theorem box27031_8_gram456_left_eq : splitChild? row27031Orientation.signs box27031_8_gram456_run0 0 0 0 7 (121855506507688) false = box27031_8_gram456_left := by decide +kernel

private def box27031_8_gram456_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram456_run0 0 0 0 7 (121855506507688) true).map Grid.toRows)
private def box27031_8_gram456_right : Option (Grid 12) := box27031_8_gram456_rightRows.map Grid.ofRows
private theorem box27031_8_gram456_right_eq : splitChild? row27031Orientation.signs box27031_8_gram456_run0 0 0 0 7 (121855506507688) true = box27031_8_gram456_right := by decide +kernel

private def box27031_8_gram457_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram456_left.bind (run row27031Orientation.signs 29 0xa480a470742042979274a074804384a074a042a0a480804384a0a4838073847187a0a340807387a0a470a4308073a37073407341a27071407130))).map Grid.toRows)
private def box27031_8_gram457_run0 : Option (Grid 12) := box27031_8_gram457_run0Rows.map Grid.ofRows
private theorem box27031_8_gram457_run0_eq : (box27031_8_gram456_left.bind (run row27031Orientation.signs 29 0xa480a470742042979274a074804384a074a042a0a480804384a0a4838073847187a0a340807387a0a470a4308073a37073407341a27071407130)) = box27031_8_gram457_run0 := by decide +kernel

private theorem box27031_8_gram457_run : box27031_8_gram456_left.bind (run row27031Orientation.signs 29 0xa480a470742042979274a074804384a074a042a0a480804384a0a4838073847187a0a340807387a0a470a4308073a37073407341a27071407130) = box27031_8_gram457_run0 :=
  box27031_8_gram457_run0_eq

def box27031_8_gram457 : Tree 12 := .close 29 0xa480a470742042979274a074804384a074a042a0a480804384a0a4838073847187a0a340807387a0a470a4308073a37073407341a27071407130
private theorem box27031_8_gram457_checked : box27031_8_gram457.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram456_left = true :=
  Tree.checkToFrom_close_eq box27031_8_gram457_run (by decide +kernel)

private def box27031_8_gram458_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram456_right.bind (run row27031Orientation.signs 7 0x4230327073407341714071307320))).map Grid.toRows)
private def box27031_8_gram458_run0 : Option (Grid 12) := box27031_8_gram458_run0Rows.map Grid.ofRows
private theorem box27031_8_gram458_run0_eq : (box27031_8_gram456_right.bind (run row27031Orientation.signs 7 0x4230327073407341714071307320)) = box27031_8_gram458_run0 := by decide +kernel

private theorem box27031_8_gram458_run : box27031_8_gram456_right.bind (run row27031Orientation.signs 7 0x4230327073407341714071307320) = box27031_8_gram458_run0 :=
  box27031_8_gram458_run0_eq

private def box27031_8_gram458_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram458_run0 0 0 0 10 (4828217418994) false).map Grid.toRows)
private def box27031_8_gram458_left : Option (Grid 12) := box27031_8_gram458_leftRows.map Grid.ofRows
private theorem box27031_8_gram458_left_eq : splitChild? row27031Orientation.signs box27031_8_gram458_run0 0 0 0 10 (4828217418994) false = box27031_8_gram458_left := by decide +kernel

private def box27031_8_gram458_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram458_run0 0 0 0 10 (4828217418994) true).map Grid.toRows)
private def box27031_8_gram458_right : Option (Grid 12) := box27031_8_gram458_rightRows.map Grid.ofRows
private theorem box27031_8_gram458_right_eq : splitChild? row27031Orientation.signs box27031_8_gram458_run0 0 0 0 10 (4828217418994) true = box27031_8_gram458_right := by decide +kernel

private def box27031_8_gram459_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram458_left.bind (run row27031Orientation.signs 18 0x4297927474a042a0a480804370a284a0a480a270804384a0a470a43080a38471a370a410))).map Grid.toRows)
private def box27031_8_gram459_run0 : Option (Grid 12) := box27031_8_gram459_run0Rows.map Grid.ofRows
private theorem box27031_8_gram459_run0_eq : (box27031_8_gram458_left.bind (run row27031Orientation.signs 18 0x4297927474a042a0a480804370a284a0a480a270804384a0a470a43080a38471a370a410)) = box27031_8_gram459_run0 := by decide +kernel

private theorem box27031_8_gram459_run : box27031_8_gram458_left.bind (run row27031Orientation.signs 18 0x4297927474a042a0a480804370a284a0a480a270804384a0a470a43080a38471a370a410) = box27031_8_gram459_run0 :=
  box27031_8_gram459_run0_eq

def box27031_8_gram459 : Tree 12 := .close 18 0x4297927474a042a0a480804370a284a0a480a270804384a0a470a43080a38471a370a410
private theorem box27031_8_gram459_checked : box27031_8_gram459.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram458_left = true :=
  Tree.checkToFrom_close_eq box27031_8_gram459_run (by decide +kernel)

private def box27031_8_gram460_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram458_right.bind (run row27031Orientation.signs 32 0x9310914391729072934190419231903121a0a180a1409143804391729072934184a021a0a18091438043917284a021a0a470a27032707340a140714093749274807370a28471a470a2704270734070a242a0a470a270a430))).map Grid.toRows)
private def box27031_8_gram460_run0 : Option (Grid 12) := box27031_8_gram460_run0Rows.map Grid.ofRows
private theorem box27031_8_gram460_run0_eq : (box27031_8_gram458_right.bind (run row27031Orientation.signs 32 0x9310914391729072934190419231903121a0a180a1409143804391729072934184a021a0a18091438043917284a021a0a470a27032707340a140714093749274807370a28471a470a2704270734070a242a0a470a270a430)) = box27031_8_gram460_run0 := by decide +kernel

private def box27031_8_gram460_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram460_run0.bind (run row27031Orientation.signs 12 0x9310914391729072934190419231903121a0a180a1409143))).map Grid.toRows)
private def box27031_8_gram460_run32 : Option (Grid 12) := box27031_8_gram460_run32Rows.map Grid.ofRows
private theorem box27031_8_gram460_run32_eq : (box27031_8_gram460_run0.bind (run row27031Orientation.signs 12 0x9310914391729072934190419231903121a0a180a1409143)) = box27031_8_gram460_run32 := by decide +kernel

private theorem box27031_8_gram460_run : box27031_8_gram458_right.bind (run row27031Orientation.signs 44 0x9310914391729072934190419231903121a0a180a1409143804391729072934184a021a0a18091438043917284a021a0a470a27032707340a140714093749274807370a28471a470a2704270734070a242a0a470a270a430) = box27031_8_gram460_run32 :=
  run_from_eq row27031Orientation.signs 32 12 0x9310914391729072934190419231903121a0a180a1409143804391729072934184a021a0a18091438043917284a021a0a470a27032707340a140714093749274807370a28471a470a2704270734070a242a0a470a270a430 box27031_8_gram460_run0_eq (box27031_8_gram460_run32_eq)

def box27031_8_gram460 : Tree 12 := .close 44 0x9310914391729072934190419231903121a0a180a1409143804391729072934184a021a0a18091438043917284a021a0a470a27032707340a140714093749274807370a28471a470a2704270734070a242a0a470a270a430
private theorem box27031_8_gram460_checked : box27031_8_gram460.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram458_right = true :=
  Tree.checkToFrom_close_eq box27031_8_gram460_run (by decide +kernel)

def box27031_8_gram458 : Tree 12 := .split 7 0x4230327073407341714071307320 0 10 (4828217418994) box27031_8_gram459 box27031_8_gram460
private theorem box27031_8_gram458_checked : box27031_8_gram458.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram456_right = true :=
  Tree.checkToFrom_split_eq box27031_8_gram458_run box27031_8_gram458_left_eq box27031_8_gram458_right_eq box27031_8_gram459_checked box27031_8_gram460_checked

def box27031_8_gram456 : Tree 12 := .split 1 0x4297 0 7 (121855506507688) box27031_8_gram457 box27031_8_gram458
private theorem box27031_8_gram456_checked : box27031_8_gram456.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram448_right = true :=
  Tree.checkToFrom_split_eq box27031_8_gram456_run box27031_8_gram456_left_eq box27031_8_gram456_right_eq box27031_8_gram457_checked box27031_8_gram458_checked

def box27031_8_gram448 : Tree 12 := .split 6 0x70a2a27070a273a0a430a310 4 7 (-68451477373796) box27031_8_gram449 box27031_8_gram456
private theorem box27031_8_gram448_checked : box27031_8_gram448.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram447_left = true :=
  Tree.checkToFrom_split_eq box27031_8_gram448_run box27031_8_gram448_left_eq box27031_8_gram448_right_eq box27031_8_gram449_checked box27031_8_gram456_checked

private def box27031_8_gram461_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram447_right.bind (run row27031Orientation.signs 13 0x70a24231a270421070a2a270713021303210213070a273a032a0))).map Grid.toRows)
private def box27031_8_gram461_run0 : Option (Grid 12) := box27031_8_gram461_run0Rows.map Grid.ofRows
private theorem box27031_8_gram461_run0_eq : (box27031_8_gram447_right.bind (run row27031Orientation.signs 13 0x70a24231a270421070a2a270713021303210213070a273a032a0)) = box27031_8_gram461_run0 := by decide +kernel

private theorem box27031_8_gram461_run : box27031_8_gram447_right.bind (run row27031Orientation.signs 13 0x70a24231a270421070a2a270713021303210213070a273a032a0) = box27031_8_gram461_run0 :=
  box27031_8_gram461_run0_eq

private def box27031_8_gram461_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram461_run0 0 0 4 7 (-68451477373796) false).map Grid.toRows)
private def box27031_8_gram461_left : Option (Grid 12) := box27031_8_gram461_leftRows.map Grid.ofRows
private theorem box27031_8_gram461_left_eq : splitChild? row27031Orientation.signs box27031_8_gram461_run0 0 0 4 7 (-68451477373796) false = box27031_8_gram461_left := by decide +kernel

private def box27031_8_gram461_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram461_run0 0 0 4 7 (-68451477373796) true).map Grid.toRows)
private def box27031_8_gram461_right : Option (Grid 12) := box27031_8_gram461_rightRows.map Grid.ofRows
private theorem box27031_8_gram461_right_eq : splitChild? row27031Orientation.signs box27031_8_gram461_run0 0 0 4 7 (-68451477373796) true = box27031_8_gram461_right := by decide +kernel

private theorem box27031_8_gram462_run : box27031_8_gram461_left.bind (run row27031Orientation.signs 0 0x0) = box27031_8_gram461_left :=
  run_from_zero row27031Orientation.signs 0 box27031_8_gram461_left

private def box27031_8_gram462_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram461_left 0 0 0 10 (51926222690084) false).map Grid.toRows)
private def box27031_8_gram462_left : Option (Grid 12) := box27031_8_gram462_leftRows.map Grid.ofRows
private theorem box27031_8_gram462_left_eq : splitChild? row27031Orientation.signs box27031_8_gram461_left 0 0 0 10 (51926222690084) false = box27031_8_gram462_left := by decide +kernel

private def box27031_8_gram462_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram461_left 0 0 0 10 (51926222690084) true).map Grid.toRows)
private def box27031_8_gram462_right : Option (Grid 12) := box27031_8_gram462_rightRows.map Grid.ofRows
private theorem box27031_8_gram462_right_eq : splitChild? row27031Orientation.signs box27031_8_gram461_left 0 0 0 10 (51926222690084) true = box27031_8_gram462_right := by decide +kernel

private def box27031_8_gram463_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram462_left.bind (run row27031Orientation.signs 4 0xa27070a2a270a430))).map Grid.toRows)
private def box27031_8_gram463_run0 : Option (Grid 12) := box27031_8_gram463_run0Rows.map Grid.ofRows
private theorem box27031_8_gram463_run0_eq : (box27031_8_gram462_left.bind (run row27031Orientation.signs 4 0xa27070a2a270a430)) = box27031_8_gram463_run0 := by decide +kernel

private theorem box27031_8_gram463_run : box27031_8_gram462_left.bind (run row27031Orientation.signs 4 0xa27070a2a270a430) = box27031_8_gram463_run0 :=
  box27031_8_gram463_run0_eq

private def box27031_8_gram463_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram463_run0 0 0 4 7 (-91561698861648) false).map Grid.toRows)
private def box27031_8_gram463_left : Option (Grid 12) := box27031_8_gram463_leftRows.map Grid.ofRows
private theorem box27031_8_gram463_left_eq : splitChild? row27031Orientation.signs box27031_8_gram463_run0 0 0 4 7 (-91561698861648) false = box27031_8_gram463_left := by decide +kernel

private def box27031_8_gram463_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram463_run0 0 0 4 7 (-91561698861648) true).map Grid.toRows)
private def box27031_8_gram463_right : Option (Grid 12) := box27031_8_gram463_rightRows.map Grid.ofRows
private theorem box27031_8_gram463_right_eq : splitChild? row27031Orientation.signs box27031_8_gram463_run0 0 0 4 7 (-91561698861648) true = box27031_8_gram463_right := by decide +kernel

private def box27031_8_gram464_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram463_left.bind (run row27031Orientation.signs 6 0x7420429792a7a974a4704270))).map Grid.toRows)
private def box27031_8_gram464_run0 : Option (Grid 12) := box27031_8_gram464_run0Rows.map Grid.ofRows
private theorem box27031_8_gram464_run0_eq : (box27031_8_gram463_left.bind (run row27031Orientation.signs 6 0x7420429792a7a974a4704270)) = box27031_8_gram464_run0 := by decide +kernel

private theorem box27031_8_gram464_run : box27031_8_gram463_left.bind (run row27031Orientation.signs 6 0x7420429792a7a974a4704270) = box27031_8_gram464_run0 :=
  box27031_8_gram464_run0_eq

def box27031_8_gram464 : Tree 12 := .close 6 0x7420429792a7a974a4704270
private theorem box27031_8_gram464_checked : box27031_8_gram464.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram463_left = true :=
  Tree.checkToFrom_close_eq box27031_8_gram464_run (by decide +kernel)

private def box27031_8_gram465_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram463_right.bind (run row27031Orientation.signs 4 0x7420429792744270))).map Grid.toRows)
private def box27031_8_gram465_run0 : Option (Grid 12) := box27031_8_gram465_run0Rows.map Grid.ofRows
private theorem box27031_8_gram465_run0_eq : (box27031_8_gram463_right.bind (run row27031Orientation.signs 4 0x7420429792744270)) = box27031_8_gram465_run0 := by decide +kernel

private theorem box27031_8_gram465_run : box27031_8_gram463_right.bind (run row27031Orientation.signs 4 0x7420429792744270) = box27031_8_gram465_run0 :=
  box27031_8_gram465_run0_eq

def box27031_8_gram465 : Tree 12 := .close 4 0x7420429792744270
private theorem box27031_8_gram465_checked : box27031_8_gram465.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram463_right = true :=
  Tree.checkToFrom_close_eq box27031_8_gram465_run (by decide +kernel)

def box27031_8_gram463 : Tree 12 := .split 4 0xa27070a2a270a430 4 7 (-91561698861648) box27031_8_gram464 box27031_8_gram465
private theorem box27031_8_gram463_checked : box27031_8_gram463.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram462_left = true :=
  Tree.checkToFrom_split_eq box27031_8_gram463_run box27031_8_gram463_left_eq box27031_8_gram463_right_eq box27031_8_gram464_checked box27031_8_gram465_checked

private def box27031_8_gram466_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram462_right.bind (run row27031Orientation.signs 32 0xa094a9749074907270424270742092a74297a974a451a140742092a74297a974a451a2704270a14092a7a97470a2a451a270a14070a2a451a270a14070a2a451a270a14070a2a451a270a14070a2a470a270a430))).map Grid.toRows)
private def box27031_8_gram466_run0 : Option (Grid 12) := box27031_8_gram466_run0Rows.map Grid.ofRows
private theorem box27031_8_gram466_run0_eq : (box27031_8_gram462_right.bind (run row27031Orientation.signs 32 0xa094a9749074907270424270742092a74297a974a451a140742092a74297a974a451a2704270a14092a7a97470a2a451a270a14070a2a451a270a14070a2a451a270a14070a2a451a270a14070a2a470a270a430)) = box27031_8_gram466_run0 := by decide +kernel

private def box27031_8_gram466_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram466_run0.bind (run row27031Orientation.signs 10 0xa094a9749074907270424270742092a74297a974))).map Grid.toRows)
private def box27031_8_gram466_run32 : Option (Grid 12) := box27031_8_gram466_run32Rows.map Grid.ofRows
private theorem box27031_8_gram466_run32_eq : (box27031_8_gram466_run0.bind (run row27031Orientation.signs 10 0xa094a9749074907270424270742092a74297a974)) = box27031_8_gram466_run32 := by decide +kernel

private theorem box27031_8_gram466_run : box27031_8_gram462_right.bind (run row27031Orientation.signs 42 0xa094a9749074907270424270742092a74297a974a451a140742092a74297a974a451a2704270a14092a7a97470a2a451a270a14070a2a451a270a14070a2a451a270a14070a2a451a270a14070a2a470a270a430) = box27031_8_gram466_run32 :=
  run_from_eq row27031Orientation.signs 32 10 0xa094a9749074907270424270742092a74297a974a451a140742092a74297a974a451a2704270a14092a7a97470a2a451a270a14070a2a451a270a14070a2a451a270a14070a2a451a270a14070a2a470a270a430 box27031_8_gram466_run0_eq (box27031_8_gram466_run32_eq)

def box27031_8_gram466 : Tree 12 := .close 42 0xa094a9749074907270424270742092a74297a974a451a140742092a74297a974a451a2704270a14092a7a97470a2a451a270a14070a2a451a270a14070a2a451a270a14070a2a451a270a14070a2a470a270a430
private theorem box27031_8_gram466_checked : box27031_8_gram466.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram462_right = true :=
  Tree.checkToFrom_close_eq box27031_8_gram466_run (by decide +kernel)

def box27031_8_gram462 : Tree 12 := .split 0 0x0 0 10 (51926222690084) box27031_8_gram463 box27031_8_gram466
private theorem box27031_8_gram462_checked : box27031_8_gram462.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram461_left = true :=
  Tree.checkToFrom_split_eq box27031_8_gram462_run box27031_8_gram462_left_eq box27031_8_gram462_right_eq box27031_8_gram463_checked box27031_8_gram466_checked

private def box27031_8_gram467_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram461_right.bind (run row27031Orientation.signs 1 0x4297))).map Grid.toRows)
private def box27031_8_gram467_run0 : Option (Grid 12) := box27031_8_gram467_run0Rows.map Grid.ofRows
private theorem box27031_8_gram467_run0_eq : (box27031_8_gram461_right.bind (run row27031Orientation.signs 1 0x4297)) = box27031_8_gram467_run0 := by decide +kernel

private theorem box27031_8_gram467_run : box27031_8_gram461_right.bind (run row27031Orientation.signs 1 0x4297) = box27031_8_gram467_run0 :=
  box27031_8_gram467_run0_eq

private def box27031_8_gram467_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram467_run0 0 0 0 10 (51926222690084) false).map Grid.toRows)
private def box27031_8_gram467_left : Option (Grid 12) := box27031_8_gram467_leftRows.map Grid.ofRows
private theorem box27031_8_gram467_left_eq : splitChild? row27031Orientation.signs box27031_8_gram467_run0 0 0 0 10 (51926222690084) false = box27031_8_gram467_left := by decide +kernel

private def box27031_8_gram467_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram467_run0 0 0 0 10 (51926222690084) true).map Grid.toRows)
private def box27031_8_gram467_right : Option (Grid 12) := box27031_8_gram467_rightRows.map Grid.ofRows
private theorem box27031_8_gram467_right_eq : splitChild? row27031Orientation.signs box27031_8_gram467_run0 0 0 0 10 (51926222690084) true = box27031_8_gram467_right := by decide +kernel

private def box27031_8_gram468_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram467_left.bind (run row27031Orientation.signs 13 0xa12070a221a0a27070a2a270a14070a2a470a27070a2a270a430))).map Grid.toRows)
private def box27031_8_gram468_run0 : Option (Grid 12) := box27031_8_gram468_run0Rows.map Grid.ofRows
private theorem box27031_8_gram468_run0_eq : (box27031_8_gram467_left.bind (run row27031Orientation.signs 13 0xa12070a221a0a27070a2a270a14070a2a470a27070a2a270a430)) = box27031_8_gram468_run0 := by decide +kernel

private theorem box27031_8_gram468_run : box27031_8_gram467_left.bind (run row27031Orientation.signs 13 0xa12070a221a0a27070a2a270a14070a2a470a27070a2a270a430) = box27031_8_gram468_run0 :=
  box27031_8_gram468_run0_eq

private def box27031_8_gram468_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram468_run0 0 0 4 7 (-45341255885944) false).map Grid.toRows)
private def box27031_8_gram468_left : Option (Grid 12) := box27031_8_gram468_leftRows.map Grid.ofRows
private theorem box27031_8_gram468_left_eq : splitChild? row27031Orientation.signs box27031_8_gram468_run0 0 0 4 7 (-45341255885944) false = box27031_8_gram468_left := by decide +kernel

private def box27031_8_gram468_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram468_run0 0 0 4 7 (-45341255885944) true).map Grid.toRows)
private def box27031_8_gram468_right : Option (Grid 12) := box27031_8_gram468_rightRows.map Grid.ofRows
private theorem box27031_8_gram468_right_eq : splitChild? row27031Orientation.signs box27031_8_gram468_run0 0 0 4 7 (-45341255885944) true = box27031_8_gram468_right := by decide +kernel

private def box27031_8_gram469_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram468_left.bind (run row27031Orientation.signs 4 0x7420429792744270))).map Grid.toRows)
private def box27031_8_gram469_run0 : Option (Grid 12) := box27031_8_gram469_run0Rows.map Grid.ofRows
private theorem box27031_8_gram469_run0_eq : (box27031_8_gram468_left.bind (run row27031Orientation.signs 4 0x7420429792744270)) = box27031_8_gram469_run0 := by decide +kernel

private theorem box27031_8_gram469_run : box27031_8_gram468_left.bind (run row27031Orientation.signs 4 0x7420429792744270) = box27031_8_gram469_run0 :=
  box27031_8_gram469_run0_eq

def box27031_8_gram469 : Tree 12 := .close 4 0x7420429792744270
private theorem box27031_8_gram469_checked : box27031_8_gram469.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram468_left = true :=
  Tree.checkToFrom_close_eq box27031_8_gram469_run (by decide +kernel)

private def box27031_8_gram470_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram468_right.bind (run row27031Orientation.signs 22 0x93109143917293419041903121402130321091439072934132a021a0a340a140429792749174a47042707140))).map Grid.toRows)
private def box27031_8_gram470_run0 : Option (Grid 12) := box27031_8_gram470_run0Rows.map Grid.ofRows
private theorem box27031_8_gram470_run0_eq : (box27031_8_gram468_right.bind (run row27031Orientation.signs 22 0x93109143917293419041903121402130321091439072934132a021a0a340a140429792749174a47042707140)) = box27031_8_gram470_run0 := by decide +kernel

private theorem box27031_8_gram470_run : box27031_8_gram468_right.bind (run row27031Orientation.signs 22 0x93109143917293419041903121402130321091439072934132a021a0a340a140429792749174a47042707140) = box27031_8_gram470_run0 :=
  box27031_8_gram470_run0_eq

def box27031_8_gram470 : Tree 12 := .close 22 0x93109143917293419041903121402130321091439072934132a021a0a340a140429792749174a47042707140
private theorem box27031_8_gram470_checked : box27031_8_gram470.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram468_right = true :=
  Tree.checkToFrom_close_eq box27031_8_gram470_run (by decide +kernel)

def box27031_8_gram468 : Tree 12 := .split 13 0xa12070a221a0a27070a2a270a14070a2a470a27070a2a270a430 4 7 (-45341255885944) box27031_8_gram469 box27031_8_gram470
private theorem box27031_8_gram468_checked : box27031_8_gram468.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram467_left = true :=
  Tree.checkToFrom_split_eq box27031_8_gram468_run box27031_8_gram468_left_eq box27031_8_gram468_right_eq box27031_8_gram469_checked box27031_8_gram470_checked

private def box27031_8_gram471_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram467_right.bind (run row27031Orientation.signs 32 0xa05454a1a451504154a050a454a1a451502154a0a470a1402130321070a2a4515021a470a2703270a1402130321070a2a451a27032707340a1402130321070a2a451a14021303210a451a270327073402130a120321070a2a2702130321070a2a270327073402130321070a2a270327073402130321070a2a270213070a232a0a270a430))).map Grid.toRows)
private def box27031_8_gram471_run0 : Option (Grid 12) := box27031_8_gram471_run0Rows.map Grid.ofRows
private theorem box27031_8_gram471_run0_eq : (box27031_8_gram467_right.bind (run row27031Orientation.signs 32 0xa05454a1a451504154a050a454a1a451502154a0a470a1402130321070a2a4515021a470a2703270a1402130321070a2a451a27032707340a1402130321070a2a451a14021303210a451a270327073402130a120321070a2a2702130321070a2a270327073402130321070a2a270327073402130321070a2a270213070a232a0a270a430)) = box27031_8_gram471_run0 := by decide +kernel

private def box27031_8_gram471_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram471_run0.bind (run row27031Orientation.signs 32 0xa05454a1a451504154a050a454a1a451502154a0a470a1402130321070a2a4515021a470a2703270a1402130321070a2a451a27032707340a1402130321070a2a451a140))).map Grid.toRows)
private def box27031_8_gram471_run32 : Option (Grid 12) := box27031_8_gram471_run32Rows.map Grid.ofRows
private theorem box27031_8_gram471_run32_eq : (box27031_8_gram471_run0.bind (run row27031Orientation.signs 32 0xa05454a1a451504154a050a454a1a451502154a0a470a1402130321070a2a4515021a470a2703270a1402130321070a2a451a27032707340a1402130321070a2a451a140)) = box27031_8_gram471_run32 := by decide +kernel

private def box27031_8_gram471_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram471_run32.bind (run row27031Orientation.signs 2 0xa05454a1))).map Grid.toRows)
private def box27031_8_gram471_run64 : Option (Grid 12) := box27031_8_gram471_run64Rows.map Grid.ofRows
private theorem box27031_8_gram471_run64_eq : (box27031_8_gram471_run32.bind (run row27031Orientation.signs 2 0xa05454a1)) = box27031_8_gram471_run64 := by decide +kernel

private theorem box27031_8_gram471_run : box27031_8_gram467_right.bind (run row27031Orientation.signs 66 0xa05454a1a451504154a050a454a1a451502154a0a470a1402130321070a2a4515021a470a2703270a1402130321070a2a451a27032707340a1402130321070a2a451a14021303210a451a270327073402130a120321070a2a2702130321070a2a270327073402130321070a2a270327073402130321070a2a270213070a232a0a270a430) = box27031_8_gram471_run64 :=
  run_from_eq row27031Orientation.signs 32 34 0xa05454a1a451504154a050a454a1a451502154a0a470a1402130321070a2a4515021a470a2703270a1402130321070a2a451a27032707340a1402130321070a2a451a14021303210a451a270327073402130a120321070a2a2702130321070a2a270327073402130321070a2a270327073402130321070a2a270213070a232a0a270a430 box27031_8_gram471_run0_eq (run_from_eq row27031Orientation.signs 32 2 0xa05454a1a451504154a050a454a1a451502154a0a470a1402130321070a2a4515021a470a2703270a1402130321070a2a451a27032707340a1402130321070a2a451a140 box27031_8_gram471_run32_eq (box27031_8_gram471_run64_eq))

def box27031_8_gram471 : Tree 12 := .close 66 0xa05454a1a451504154a050a454a1a451502154a0a470a1402130321070a2a4515021a470a2703270a1402130321070a2a451a27032707340a1402130321070a2a451a14021303210a451a270327073402130a120321070a2a2702130321070a2a270327073402130321070a2a270327073402130321070a2a270213070a232a0a270a430
private theorem box27031_8_gram471_checked : box27031_8_gram471.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram467_right = true :=
  Tree.checkToFrom_close_eq box27031_8_gram471_run (by decide +kernel)

def box27031_8_gram467 : Tree 12 := .split 1 0x4297 0 10 (51926222690084) box27031_8_gram468 box27031_8_gram471
private theorem box27031_8_gram467_checked : box27031_8_gram467.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram461_right = true :=
  Tree.checkToFrom_split_eq box27031_8_gram467_run box27031_8_gram467_left_eq box27031_8_gram467_right_eq box27031_8_gram468_checked box27031_8_gram471_checked

def box27031_8_gram461 : Tree 12 := .split 13 0x70a24231a270421070a2a270713021303210213070a273a032a0 4 7 (-68451477373796) box27031_8_gram462 box27031_8_gram467
private theorem box27031_8_gram461_checked : box27031_8_gram461.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram447_right = true :=
  Tree.checkToFrom_split_eq box27031_8_gram461_run box27031_8_gram461_left_eq box27031_8_gram461_right_eq box27031_8_gram462_checked box27031_8_gram467_checked

def box27031_8_gram447 : Tree 12 := .split 0 0x0 0 10 (28377220054539) box27031_8_gram448 box27031_8_gram461
private theorem box27031_8_gram447_checked : box27031_8_gram447.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram431_right = true :=
  Tree.checkToFrom_split_eq box27031_8_gram447_run box27031_8_gram447_left_eq box27031_8_gram447_right_eq box27031_8_gram448_checked box27031_8_gram461_checked

def box27031_8_gram431 : Tree 12 := .split 0 0x0 0 7 (89076809054364) box27031_8_gram432 box27031_8_gram447
theorem box27031_8_gram431_checked : box27031_8_gram431.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram357_right = true :=
  Tree.checkToFrom_split_eq box27031_8_gram431_run box27031_8_gram431_left_eq box27031_8_gram431_right_eq box27031_8_gram432_checked box27031_8_gram447_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
