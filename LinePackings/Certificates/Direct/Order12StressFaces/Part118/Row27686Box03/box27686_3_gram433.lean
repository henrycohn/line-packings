module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box03.Bounds

/-! # Gram checks for row 27686 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_3_gram433_run : box27686_3_gram432_left.bind (run row27686Orientation.signs 0 0x0) = box27686_3_gram432_left :=
  run_from_zero row27686Orientation.signs 0 box27686_3_gram432_left

private def box27686_3_gram433_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram432_left 0 0 1 10 (62544355963930) false).map Grid.toRows)
private def box27686_3_gram433_left : Option (Grid 12) := box27686_3_gram433_leftRows.map Grid.ofRows
private theorem box27686_3_gram433_left_eq : splitChild? row27686Orientation.signs box27686_3_gram432_left 0 0 1 10 (62544355963930) false = box27686_3_gram433_left := by decide +kernel

private def box27686_3_gram433_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram432_left 0 0 1 10 (62544355963930) true).map Grid.toRows)
private def box27686_3_gram433_right : Option (Grid 12) := box27686_3_gram433_rightRows.map Grid.ofRows
private theorem box27686_3_gram433_right_eq : splitChild? row27686Orientation.signs box27686_3_gram432_left 0 0 1 10 (62544355963930) true = box27686_3_gram433_right := by decide +kernel

private theorem box27686_3_gram434_run : box27686_3_gram433_left.bind (run row27686Orientation.signs 0 0x0) = box27686_3_gram433_left :=
  run_from_zero row27686Orientation.signs 0 box27686_3_gram433_left

private def box27686_3_gram434_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram433_left 0 0 3 7 (83357684625590) false).map Grid.toRows)
private def box27686_3_gram434_left : Option (Grid 12) := box27686_3_gram434_leftRows.map Grid.ofRows
private theorem box27686_3_gram434_left_eq : splitChild? row27686Orientation.signs box27686_3_gram433_left 0 0 3 7 (83357684625590) false = box27686_3_gram434_left := by decide +kernel

private def box27686_3_gram434_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram433_left 0 0 3 7 (83357684625590) true).map Grid.toRows)
private def box27686_3_gram434_right : Option (Grid 12) := box27686_3_gram434_rightRows.map Grid.ofRows
private theorem box27686_3_gram434_right_eq : splitChild? row27686Orientation.signs box27686_3_gram433_left 0 0 3 7 (83357684625590) true = box27686_3_gram434_right := by decide +kernel

private theorem box27686_3_gram435_run : box27686_3_gram434_left.bind (run row27686Orientation.signs 0 0x0) = box27686_3_gram434_left :=
  run_from_zero row27686Orientation.signs 0 box27686_3_gram434_left

private def box27686_3_gram435_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram434_left 0 0 1 7 (-86208089128673) false).map Grid.toRows)
private def box27686_3_gram435_left : Option (Grid 12) := box27686_3_gram435_leftRows.map Grid.ofRows
private theorem box27686_3_gram435_left_eq : splitChild? row27686Orientation.signs box27686_3_gram434_left 0 0 1 7 (-86208089128673) false = box27686_3_gram435_left := by decide +kernel

private def box27686_3_gram435_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram434_left 0 0 1 7 (-86208089128673) true).map Grid.toRows)
private def box27686_3_gram435_right : Option (Grid 12) := box27686_3_gram435_rightRows.map Grid.ofRows
private theorem box27686_3_gram435_right_eq : splitChild? row27686Orientation.signs box27686_3_gram434_left 0 0 1 7 (-86208089128673) true = box27686_3_gram435_right := by decide +kernel

private def box27686_3_gram436_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram435_left.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_3_gram436_run0 : Option (Grid 12) := box27686_3_gram436_run0Rows.map Grid.ofRows
private theorem box27686_3_gram436_run0_eq : (box27686_3_gram435_left.bind (run row27686Orientation.signs 1 0x7031)) = box27686_3_gram436_run0 := by decide +kernel

private theorem box27686_3_gram436_run : box27686_3_gram435_left.bind (run row27686Orientation.signs 1 0x7031) = box27686_3_gram436_run0 :=
  box27686_3_gram436_run0_eq

private def box27686_3_gram436_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram436_run0 0 0 1 10 (38880622799189) false).map Grid.toRows)
private def box27686_3_gram436_left : Option (Grid 12) := box27686_3_gram436_leftRows.map Grid.ofRows
private theorem box27686_3_gram436_left_eq : splitChild? row27686Orientation.signs box27686_3_gram436_run0 0 0 1 10 (38880622799189) false = box27686_3_gram436_left := by decide +kernel

private def box27686_3_gram436_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram436_run0 0 0 1 10 (38880622799189) true).map Grid.toRows)
private def box27686_3_gram436_right : Option (Grid 12) := box27686_3_gram436_rightRows.map Grid.ofRows
private theorem box27686_3_gram436_right_eq : splitChild? row27686Orientation.signs box27686_3_gram436_run0 0 0 1 10 (38880622799189) true = box27686_3_gram436_right := by decide +kernel

private def box27686_3_gram437_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram436_left.bind (run row27686Orientation.signs 6 0x8490983084a7807387a1a471))).map Grid.toRows)
private def box27686_3_gram437_run0 : Option (Grid 12) := box27686_3_gram437_run0Rows.map Grid.ofRows
private theorem box27686_3_gram437_run0_eq : (box27686_3_gram436_left.bind (run row27686Orientation.signs 6 0x8490983084a7807387a1a471)) = box27686_3_gram437_run0 := by decide +kernel

private theorem box27686_3_gram437_run : box27686_3_gram436_left.bind (run row27686Orientation.signs 6 0x8490983084a7807387a1a471) = box27686_3_gram437_run0 :=
  box27686_3_gram437_run0_eq

def box27686_3_gram437 : Tree 12 := .close 6 0x8490983084a7807387a1a471
private theorem box27686_3_gram437_checked : box27686_3_gram437.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram436_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram437_run (by decide +kernel)

private def box27686_3_gram438_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram436_right.bind (run row27686Orientation.signs 6 0x8490983084a7807387a1a471))).map Grid.toRows)
private def box27686_3_gram438_run0 : Option (Grid 12) := box27686_3_gram438_run0Rows.map Grid.ofRows
private theorem box27686_3_gram438_run0_eq : (box27686_3_gram436_right.bind (run row27686Orientation.signs 6 0x8490983084a7807387a1a471)) = box27686_3_gram438_run0 := by decide +kernel

private theorem box27686_3_gram438_run : box27686_3_gram436_right.bind (run row27686Orientation.signs 6 0x8490983084a7807387a1a471) = box27686_3_gram438_run0 :=
  box27686_3_gram438_run0_eq

def box27686_3_gram438 : Tree 12 := .close 6 0x8490983084a7807387a1a471
private theorem box27686_3_gram438_checked : box27686_3_gram438.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram436_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram438_run (by decide +kernel)

def box27686_3_gram436 : Tree 12 := .split 1 0x7031 1 10 (38880622799189) box27686_3_gram437 box27686_3_gram438
private theorem box27686_3_gram436_checked : box27686_3_gram436.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram435_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram436_run box27686_3_gram436_left_eq box27686_3_gram436_right_eq box27686_3_gram437_checked box27686_3_gram438_checked

private def box27686_3_gram439_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram435_right.bind (run row27686Orientation.signs 9 0x87418490984084a7807387a1a47184717031))).map Grid.toRows)
private def box27686_3_gram439_run0 : Option (Grid 12) := box27686_3_gram439_run0Rows.map Grid.ofRows
private theorem box27686_3_gram439_run0_eq : (box27686_3_gram435_right.bind (run row27686Orientation.signs 9 0x87418490984084a7807387a1a47184717031)) = box27686_3_gram439_run0 := by decide +kernel

private theorem box27686_3_gram439_run : box27686_3_gram435_right.bind (run row27686Orientation.signs 9 0x87418490984084a7807387a1a47184717031) = box27686_3_gram439_run0 :=
  box27686_3_gram439_run0_eq

def box27686_3_gram439 : Tree 12 := .close 9 0x87418490984084a7807387a1a47184717031
private theorem box27686_3_gram439_checked : box27686_3_gram439.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram435_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram439_run (by decide +kernel)

def box27686_3_gram435 : Tree 12 := .split 0 0x0 1 7 (-86208089128673) box27686_3_gram436 box27686_3_gram439
private theorem box27686_3_gram435_checked : box27686_3_gram435.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram434_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram435_run box27686_3_gram435_left_eq box27686_3_gram435_right_eq box27686_3_gram436_checked box27686_3_gram439_checked

private theorem box27686_3_gram440_run : box27686_3_gram434_right.bind (run row27686Orientation.signs 0 0x0) = box27686_3_gram434_right :=
  run_from_zero row27686Orientation.signs 0 box27686_3_gram434_right

private def box27686_3_gram440_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram434_right 0 0 1 7 (-86208089128673) false).map Grid.toRows)
private def box27686_3_gram440_left : Option (Grid 12) := box27686_3_gram440_leftRows.map Grid.ofRows
private theorem box27686_3_gram440_left_eq : splitChild? row27686Orientation.signs box27686_3_gram434_right 0 0 1 7 (-86208089128673) false = box27686_3_gram440_left := by decide +kernel

private def box27686_3_gram440_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram434_right 0 0 1 7 (-86208089128673) true).map Grid.toRows)
private def box27686_3_gram440_right : Option (Grid 12) := box27686_3_gram440_rightRows.map Grid.ofRows
private theorem box27686_3_gram440_right_eq : splitChild? row27686Orientation.signs box27686_3_gram434_right 0 0 1 7 (-86208089128673) true = box27686_3_gram440_right := by decide +kernel

private def box27686_3_gram441_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram440_left.bind (run row27686Orientation.signs 15 0x873287a182a1a281a271827132712130321071a881a78273217332718731))).map Grid.toRows)
private def box27686_3_gram441_run0 : Option (Grid 12) := box27686_3_gram441_run0Rows.map Grid.ofRows
private theorem box27686_3_gram441_run0_eq : (box27686_3_gram440_left.bind (run row27686Orientation.signs 15 0x873287a182a1a281a271827132712130321071a881a78273217332718731)) = box27686_3_gram441_run0 := by decide +kernel

private theorem box27686_3_gram441_run : box27686_3_gram440_left.bind (run row27686Orientation.signs 15 0x873287a182a1a281a271827132712130321071a881a78273217332718731) = box27686_3_gram441_run0 :=
  box27686_3_gram441_run0_eq

def box27686_3_gram441 : Tree 12 := .close 15 0x873287a182a1a281a271827132712130321071a881a78273217332718731
private theorem box27686_3_gram441_checked : box27686_3_gram441.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram440_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram441_run (by decide +kernel)

private def box27686_3_gram442_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram440_right.bind (run row27686Orientation.signs 9 0x87418490984084a78173807387a1a4718471))).map Grid.toRows)
private def box27686_3_gram442_run0 : Option (Grid 12) := box27686_3_gram442_run0Rows.map Grid.ofRows
private theorem box27686_3_gram442_run0_eq : (box27686_3_gram440_right.bind (run row27686Orientation.signs 9 0x87418490984084a78173807387a1a4718471)) = box27686_3_gram442_run0 := by decide +kernel

private theorem box27686_3_gram442_run : box27686_3_gram440_right.bind (run row27686Orientation.signs 9 0x87418490984084a78173807387a1a4718471) = box27686_3_gram442_run0 :=
  box27686_3_gram442_run0_eq

def box27686_3_gram442 : Tree 12 := .close 9 0x87418490984084a78173807387a1a4718471
private theorem box27686_3_gram442_checked : box27686_3_gram442.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram440_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram442_run (by decide +kernel)

def box27686_3_gram440 : Tree 12 := .split 0 0x0 1 7 (-86208089128673) box27686_3_gram441 box27686_3_gram442
private theorem box27686_3_gram440_checked : box27686_3_gram440.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram434_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram440_run box27686_3_gram440_left_eq box27686_3_gram440_right_eq box27686_3_gram441_checked box27686_3_gram442_checked

def box27686_3_gram434 : Tree 12 := .split 0 0x0 3 7 (83357684625590) box27686_3_gram435 box27686_3_gram440
private theorem box27686_3_gram434_checked : box27686_3_gram434.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram433_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram434_run box27686_3_gram434_left_eq box27686_3_gram434_right_eq box27686_3_gram435_checked box27686_3_gram440_checked

private def box27686_3_gram443_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram433_right.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
private def box27686_3_gram443_run0 : Option (Grid 12) := box27686_3_gram443_run0Rows.map Grid.ofRows
private theorem box27686_3_gram443_run0_eq : (box27686_3_gram433_right.bind (run row27686Orientation.signs 1 0xa471)) = box27686_3_gram443_run0 := by decide +kernel

private theorem box27686_3_gram443_run : box27686_3_gram433_right.bind (run row27686Orientation.signs 1 0xa471) = box27686_3_gram443_run0 :=
  box27686_3_gram443_run0_eq

private def box27686_3_gram443_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram443_run0 0 0 3 7 (83357684625590) false).map Grid.toRows)
private def box27686_3_gram443_left : Option (Grid 12) := box27686_3_gram443_leftRows.map Grid.ofRows
private theorem box27686_3_gram443_left_eq : splitChild? row27686Orientation.signs box27686_3_gram443_run0 0 0 3 7 (83357684625590) false = box27686_3_gram443_left := by decide +kernel

private def box27686_3_gram443_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram443_run0 0 0 3 7 (83357684625590) true).map Grid.toRows)
private def box27686_3_gram443_right : Option (Grid 12) := box27686_3_gram443_rightRows.map Grid.ofRows
private theorem box27686_3_gram443_right_eq : splitChild? row27686Orientation.signs box27686_3_gram443_run0 0 0 3 7 (83357684625590) true = box27686_3_gram443_right := by decide +kernel

private theorem box27686_3_gram444_run : box27686_3_gram443_left.bind (run row27686Orientation.signs 0 0x0) = box27686_3_gram443_left :=
  run_from_zero row27686Orientation.signs 0 box27686_3_gram443_left

private def box27686_3_gram444_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram443_left 0 0 1 7 (-86208089128673) false).map Grid.toRows)
private def box27686_3_gram444_left : Option (Grid 12) := box27686_3_gram444_leftRows.map Grid.ofRows
private theorem box27686_3_gram444_left_eq : splitChild? row27686Orientation.signs box27686_3_gram443_left 0 0 1 7 (-86208089128673) false = box27686_3_gram444_left := by decide +kernel

private def box27686_3_gram444_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram443_left 0 0 1 7 (-86208089128673) true).map Grid.toRows)
private def box27686_3_gram444_right : Option (Grid 12) := box27686_3_gram444_rightRows.map Grid.ofRows
private theorem box27686_3_gram444_right_eq : splitChild? row27686Orientation.signs box27686_3_gram443_left 0 0 1 7 (-86208089128673) true = box27686_3_gram444_right := by decide +kernel

private def box27686_3_gram445_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram444_left.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_3_gram445_run0 : Option (Grid 12) := box27686_3_gram445_run0Rows.map Grid.ofRows
private theorem box27686_3_gram445_run0_eq : (box27686_3_gram444_left.bind (run row27686Orientation.signs 1 0x7031)) = box27686_3_gram445_run0 := by decide +kernel

private theorem box27686_3_gram445_run : box27686_3_gram444_left.bind (run row27686Orientation.signs 1 0x7031) = box27686_3_gram445_run0 :=
  box27686_3_gram445_run0_eq

private def box27686_3_gram445_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram445_run0 0 0 1 10 (86208089128671) false).map Grid.toRows)
private def box27686_3_gram445_left : Option (Grid 12) := box27686_3_gram445_leftRows.map Grid.ofRows
private theorem box27686_3_gram445_left_eq : splitChild? row27686Orientation.signs box27686_3_gram445_run0 0 0 1 10 (86208089128671) false = box27686_3_gram445_left := by decide +kernel

private def box27686_3_gram445_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram445_run0 0 0 1 10 (86208089128671) true).map Grid.toRows)
private def box27686_3_gram445_right : Option (Grid 12) := box27686_3_gram445_rightRows.map Grid.ofRows
private theorem box27686_3_gram445_right_eq : splitChild? row27686Orientation.signs box27686_3_gram445_run0 0 0 1 10 (86208089128671) true = box27686_3_gram445_right := by decide +kernel

private def box27686_3_gram446_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram445_left.bind (run row27686Orientation.signs 16 0x84a0849098308493807387a187a3a073a34143714351a051507375a154a1a471))).map Grid.toRows)
private def box27686_3_gram446_run0 : Option (Grid 12) := box27686_3_gram446_run0Rows.map Grid.ofRows
private theorem box27686_3_gram446_run0_eq : (box27686_3_gram445_left.bind (run row27686Orientation.signs 16 0x84a0849098308493807387a187a3a073a34143714351a051507375a154a1a471)) = box27686_3_gram446_run0 := by decide +kernel

private theorem box27686_3_gram446_run : box27686_3_gram445_left.bind (run row27686Orientation.signs 16 0x84a0849098308493807387a187a3a073a34143714351a051507375a154a1a471) = box27686_3_gram446_run0 :=
  box27686_3_gram446_run0_eq

def box27686_3_gram446 : Tree 12 := .close 16 0x84a0849098308493807387a187a3a073a34143714351a051507375a154a1a471
private theorem box27686_3_gram446_checked : box27686_3_gram446.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram445_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram446_run (by decide +kernel)

private def box27686_3_gram447_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram445_right.bind (run row27686Orientation.signs 8 0xa3414351a051507375a154a1a471a941))).map Grid.toRows)
private def box27686_3_gram447_run0 : Option (Grid 12) := box27686_3_gram447_run0Rows.map Grid.ofRows
private theorem box27686_3_gram447_run0_eq : (box27686_3_gram445_right.bind (run row27686Orientation.signs 8 0xa3414351a051507375a154a1a471a941)) = box27686_3_gram447_run0 := by decide +kernel

private theorem box27686_3_gram447_run : box27686_3_gram445_right.bind (run row27686Orientation.signs 8 0xa3414351a051507375a154a1a471a941) = box27686_3_gram447_run0 :=
  box27686_3_gram447_run0_eq

private def box27686_3_gram447_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram447_run0 0 0 3 7 (71240777592911) false).map Grid.toRows)
private def box27686_3_gram447_left : Option (Grid 12) := box27686_3_gram447_leftRows.map Grid.ofRows
private theorem box27686_3_gram447_left_eq : splitChild? row27686Orientation.signs box27686_3_gram447_run0 0 0 3 7 (71240777592911) false = box27686_3_gram447_left := by decide +kernel

private def box27686_3_gram447_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram447_run0 0 0 3 7 (71240777592911) true).map Grid.toRows)
private def box27686_3_gram447_right : Option (Grid 12) := box27686_3_gram447_rightRows.map Grid.ofRows
private theorem box27686_3_gram447_right_eq : splitChild? row27686Orientation.signs box27686_3_gram447_run0 0 0 3 7 (71240777592911) true = box27686_3_gram447_right := by decide +kernel

private def box27686_3_gram448_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram447_left.bind (run row27686Orientation.signs 15 0x90a8a983807387a1a341a940984084a787a38493a0738073a37143717031))).map Grid.toRows)
private def box27686_3_gram448_run0 : Option (Grid 12) := box27686_3_gram448_run0Rows.map Grid.ofRows
private theorem box27686_3_gram448_run0_eq : (box27686_3_gram447_left.bind (run row27686Orientation.signs 15 0x90a8a983807387a1a341a940984084a787a38493a0738073a37143717031)) = box27686_3_gram448_run0 := by decide +kernel

private theorem box27686_3_gram448_run : box27686_3_gram447_left.bind (run row27686Orientation.signs 15 0x90a8a983807387a1a341a940984084a787a38493a0738073a37143717031) = box27686_3_gram448_run0 :=
  box27686_3_gram448_run0_eq

def box27686_3_gram448 : Tree 12 := .close 15 0x90a8a983807387a1a341a940984084a787a38493a0738073a37143717031
private theorem box27686_3_gram448_checked : box27686_3_gram448.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram447_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram448_run (by decide +kernel)

private def box27686_3_gram449_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram447_right.bind (run row27686Orientation.signs 16 0x9074978387a19841403187a084a0984084a784939173a0738073437187317031))).map Grid.toRows)
private def box27686_3_gram449_run0 : Option (Grid 12) := box27686_3_gram449_run0Rows.map Grid.ofRows
private theorem box27686_3_gram449_run0_eq : (box27686_3_gram447_right.bind (run row27686Orientation.signs 16 0x9074978387a19841403187a084a0984084a784939173a0738073437187317031)) = box27686_3_gram449_run0 := by decide +kernel

private theorem box27686_3_gram449_run : box27686_3_gram447_right.bind (run row27686Orientation.signs 16 0x9074978387a19841403187a084a0984084a784939173a0738073437187317031) = box27686_3_gram449_run0 :=
  box27686_3_gram449_run0_eq

def box27686_3_gram449 : Tree 12 := .close 16 0x9074978387a19841403187a084a0984084a784939173a0738073437187317031
private theorem box27686_3_gram449_checked : box27686_3_gram449.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram447_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram449_run (by decide +kernel)

def box27686_3_gram447 : Tree 12 := .split 8 0xa3414351a051507375a154a1a471a941 3 7 (71240777592911) box27686_3_gram448 box27686_3_gram449
private theorem box27686_3_gram447_checked : box27686_3_gram447.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram445_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram447_run box27686_3_gram447_left_eq box27686_3_gram447_right_eq box27686_3_gram448_checked box27686_3_gram449_checked

def box27686_3_gram445 : Tree 12 := .split 1 0x7031 1 10 (86208089128671) box27686_3_gram446 box27686_3_gram447
private theorem box27686_3_gram445_checked : box27686_3_gram445.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram444_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram445_run box27686_3_gram445_left_eq box27686_3_gram445_right_eq box27686_3_gram446_checked box27686_3_gram447_checked

private def box27686_3_gram450_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram444_right.bind (run row27686Orientation.signs 2 0x84717031))).map Grid.toRows)
private def box27686_3_gram450_run0 : Option (Grid 12) := box27686_3_gram450_run0Rows.map Grid.ofRows
private theorem box27686_3_gram450_run0_eq : (box27686_3_gram444_right.bind (run row27686Orientation.signs 2 0x84717031)) = box27686_3_gram450_run0 := by decide +kernel

private theorem box27686_3_gram450_run : box27686_3_gram444_right.bind (run row27686Orientation.signs 2 0x84717031) = box27686_3_gram450_run0 :=
  box27686_3_gram450_run0_eq

private def box27686_3_gram450_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram450_run0 0 0 1 10 (86208089128671) false).map Grid.toRows)
private def box27686_3_gram450_left : Option (Grid 12) := box27686_3_gram450_leftRows.map Grid.ofRows
private theorem box27686_3_gram450_left_eq : splitChild? row27686Orientation.signs box27686_3_gram450_run0 0 0 1 10 (86208089128671) false = box27686_3_gram450_left := by decide +kernel

private def box27686_3_gram450_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram450_run0 0 0 1 10 (86208089128671) true).map Grid.toRows)
private def box27686_3_gram450_right : Option (Grid 12) := box27686_3_gram450_rightRows.map Grid.ofRows
private theorem box27686_3_gram450_right_eq : splitChild? row27686Orientation.signs box27686_3_gram450_run0 0 0 1 10 (86208089128671) true = box27686_3_gram450_right := by decide +kernel

private def box27686_3_gram451_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram450_left.bind (run row27686Orientation.signs 7 0x87418490984084a7807387a1a471))).map Grid.toRows)
private def box27686_3_gram451_run0 : Option (Grid 12) := box27686_3_gram451_run0Rows.map Grid.ofRows
private theorem box27686_3_gram451_run0_eq : (box27686_3_gram450_left.bind (run row27686Orientation.signs 7 0x87418490984084a7807387a1a471)) = box27686_3_gram451_run0 := by decide +kernel

private theorem box27686_3_gram451_run : box27686_3_gram450_left.bind (run row27686Orientation.signs 7 0x87418490984084a7807387a1a471) = box27686_3_gram451_run0 :=
  box27686_3_gram451_run0_eq

def box27686_3_gram451 : Tree 12 := .close 7 0x87418490984084a7807387a1a471
private theorem box27686_3_gram451_checked : box27686_3_gram451.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram450_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram451_run (by decide +kernel)

private def box27686_3_gram452_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram450_right.bind (run row27686Orientation.signs 16 0x817484a08490984084a7807387a187a3a073a341403184934371435154a1a471))).map Grid.toRows)
private def box27686_3_gram452_run0 : Option (Grid 12) := box27686_3_gram452_run0Rows.map Grid.ofRows
private theorem box27686_3_gram452_run0_eq : (box27686_3_gram450_right.bind (run row27686Orientation.signs 16 0x817484a08490984084a7807387a187a3a073a341403184934371435154a1a471)) = box27686_3_gram452_run0 := by decide +kernel

private theorem box27686_3_gram452_run : box27686_3_gram450_right.bind (run row27686Orientation.signs 16 0x817484a08490984084a7807387a187a3a073a341403184934371435154a1a471) = box27686_3_gram452_run0 :=
  box27686_3_gram452_run0_eq

def box27686_3_gram452 : Tree 12 := .close 16 0x817484a08490984084a7807387a187a3a073a341403184934371435154a1a471
private theorem box27686_3_gram452_checked : box27686_3_gram452.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram450_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram452_run (by decide +kernel)

def box27686_3_gram450 : Tree 12 := .split 2 0x84717031 1 10 (86208089128671) box27686_3_gram451 box27686_3_gram452
private theorem box27686_3_gram450_checked : box27686_3_gram450.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram444_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram450_run box27686_3_gram450_left_eq box27686_3_gram450_right_eq box27686_3_gram451_checked box27686_3_gram452_checked

def box27686_3_gram444 : Tree 12 := .split 0 0x0 1 7 (-86208089128673) box27686_3_gram445 box27686_3_gram450
private theorem box27686_3_gram444_checked : box27686_3_gram444.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram443_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram444_run box27686_3_gram444_left_eq box27686_3_gram444_right_eq box27686_3_gram445_checked box27686_3_gram450_checked

private def box27686_3_gram453_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram443_right.bind (run row27686Orientation.signs 1 0xa941))).map Grid.toRows)
private def box27686_3_gram453_run0 : Option (Grid 12) := box27686_3_gram453_run0Rows.map Grid.ofRows
private theorem box27686_3_gram453_run0_eq : (box27686_3_gram443_right.bind (run row27686Orientation.signs 1 0xa941)) = box27686_3_gram453_run0 := by decide +kernel

private theorem box27686_3_gram453_run : box27686_3_gram443_right.bind (run row27686Orientation.signs 1 0xa941) = box27686_3_gram453_run0 :=
  box27686_3_gram453_run0_eq

private def box27686_3_gram453_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram453_run0 0 0 1 7 (-86208089128673) false).map Grid.toRows)
private def box27686_3_gram453_left : Option (Grid 12) := box27686_3_gram453_leftRows.map Grid.ofRows
private theorem box27686_3_gram453_left_eq : splitChild? row27686Orientation.signs box27686_3_gram453_run0 0 0 1 7 (-86208089128673) false = box27686_3_gram453_left := by decide +kernel

private def box27686_3_gram453_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram453_run0 0 0 1 7 (-86208089128673) true).map Grid.toRows)
private def box27686_3_gram453_right : Option (Grid 12) := box27686_3_gram453_rightRows.map Grid.ofRows
private theorem box27686_3_gram453_right_eq : splitChild? row27686Orientation.signs box27686_3_gram453_run0 0 0 1 7 (-86208089128673) true = box27686_3_gram453_right := by decide +kernel

private def box27686_3_gram454_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram453_left.bind (run row27686Orientation.signs 32 0x874184a0a490849084a7a983827398a0a490a9409840a983a07370324031a321984021303210a27143512130321084935471a0519830213084a7a2738073507375a1a4714371327187317031))).map Grid.toRows)
private def box27686_3_gram454_run0 : Option (Grid 12) := box27686_3_gram454_run0Rows.map Grid.ofRows
private theorem box27686_3_gram454_run0_eq : (box27686_3_gram453_left.bind (run row27686Orientation.signs 32 0x874184a0a490849084a7a983827398a0a490a9409840a983a07370324031a321984021303210a27143512130321084935471a0519830213084a7a2738073507375a1a4714371327187317031)) = box27686_3_gram454_run0 := by decide +kernel

private def box27686_3_gram454_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram454_run0.bind (run row27686Orientation.signs 6 0x874184a0a490849084a7a983))).map Grid.toRows)
private def box27686_3_gram454_run32 : Option (Grid 12) := box27686_3_gram454_run32Rows.map Grid.ofRows
private theorem box27686_3_gram454_run32_eq : (box27686_3_gram454_run0.bind (run row27686Orientation.signs 6 0x874184a0a490849084a7a983)) = box27686_3_gram454_run32 := by decide +kernel

private theorem box27686_3_gram454_run : box27686_3_gram453_left.bind (run row27686Orientation.signs 38 0x874184a0a490849084a7a983827398a0a490a9409840a983a07370324031a321984021303210a27143512130321084935471a0519830213084a7a2738073507375a1a4714371327187317031) = box27686_3_gram454_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x874184a0a490849084a7a983827398a0a490a9409840a983a07370324031a321984021303210a27143512130321084935471a0519830213084a7a2738073507375a1a4714371327187317031 box27686_3_gram454_run0_eq (box27686_3_gram454_run32_eq)

private def box27686_3_gram454_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram454_run32 0 0 1 10 (86208089128671) false).map Grid.toRows)
private def box27686_3_gram454_left : Option (Grid 12) := box27686_3_gram454_leftRows.map Grid.ofRows
private theorem box27686_3_gram454_left_eq : splitChild? row27686Orientation.signs box27686_3_gram454_run32 0 0 1 10 (86208089128671) false = box27686_3_gram454_left := by decide +kernel

private def box27686_3_gram454_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram454_run32 0 0 1 10 (86208089128671) true).map Grid.toRows)
private def box27686_3_gram454_right : Option (Grid 12) := box27686_3_gram454_rightRows.map Grid.ofRows
private theorem box27686_3_gram454_right_eq : splitChild? row27686Orientation.signs box27686_3_gram454_run32 0 0 1 10 (86208089128671) true = box27686_3_gram454_right := by decide +kernel

private def box27686_3_gram455_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram454_left.bind (run row27686Orientation.signs 3 0x873287a182a1))).map Grid.toRows)
private def box27686_3_gram455_run0 : Option (Grid 12) := box27686_3_gram455_run0Rows.map Grid.ofRows
private theorem box27686_3_gram455_run0_eq : (box27686_3_gram454_left.bind (run row27686Orientation.signs 3 0x873287a182a1)) = box27686_3_gram455_run0 := by decide +kernel

private theorem box27686_3_gram455_run : box27686_3_gram454_left.bind (run row27686Orientation.signs 3 0x873287a182a1) = box27686_3_gram455_run0 :=
  box27686_3_gram455_run0_eq

def box27686_3_gram455 : Tree 12 := .close 3 0x873287a182a1
private theorem box27686_3_gram455_checked : box27686_3_gram455.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram454_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram455_run (by decide +kernel)

private def box27686_3_gram456_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram454_right.bind (run row27686Orientation.signs 9 0x40a8a073807387a282a1a471a271a051a321))).map Grid.toRows)
private def box27686_3_gram456_run0 : Option (Grid 12) := box27686_3_gram456_run0Rows.map Grid.ofRows
private theorem box27686_3_gram456_run0_eq : (box27686_3_gram454_right.bind (run row27686Orientation.signs 9 0x40a8a073807387a282a1a471a271a051a321)) = box27686_3_gram456_run0 := by decide +kernel

private theorem box27686_3_gram456_run : box27686_3_gram454_right.bind (run row27686Orientation.signs 9 0x40a8a073807387a282a1a471a271a051a321) = box27686_3_gram456_run0 :=
  box27686_3_gram456_run0_eq

def box27686_3_gram456 : Tree 12 := .close 9 0x40a8a073807387a282a1a471a271a051a321
private theorem box27686_3_gram456_checked : box27686_3_gram456.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram454_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram456_run (by decide +kernel)

def box27686_3_gram454 : Tree 12 := .split 38 0x874184a0a490849084a7a983827398a0a490a9409840a983a07370324031a321984021303210a27143512130321084935471a0519830213084a7a2738073507375a1a4714371327187317031 1 10 (86208089128671) box27686_3_gram455 box27686_3_gram456
private theorem box27686_3_gram454_checked : box27686_3_gram454.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram453_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram454_run box27686_3_gram454_left_eq box27686_3_gram454_right_eq box27686_3_gram455_checked box27686_3_gram456_checked

private def box27686_3_gram457_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram453_right.bind (run row27686Orientation.signs 4 0x8073437187317031))).map Grid.toRows)
private def box27686_3_gram457_run0 : Option (Grid 12) := box27686_3_gram457_run0Rows.map Grid.ofRows
private theorem box27686_3_gram457_run0_eq : (box27686_3_gram453_right.bind (run row27686Orientation.signs 4 0x8073437187317031)) = box27686_3_gram457_run0 := by decide +kernel

private theorem box27686_3_gram457_run : box27686_3_gram453_right.bind (run row27686Orientation.signs 4 0x8073437187317031) = box27686_3_gram457_run0 :=
  box27686_3_gram457_run0_eq

private def box27686_3_gram457_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram457_run0 0 0 1 10 (86208089128671) false).map Grid.toRows)
private def box27686_3_gram457_left : Option (Grid 12) := box27686_3_gram457_leftRows.map Grid.ofRows
private theorem box27686_3_gram457_left_eq : splitChild? row27686Orientation.signs box27686_3_gram457_run0 0 0 1 10 (86208089128671) false = box27686_3_gram457_left := by decide +kernel

private def box27686_3_gram457_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram457_run0 0 0 1 10 (86208089128671) true).map Grid.toRows)
private def box27686_3_gram457_right : Option (Grid 12) := box27686_3_gram457_rightRows.map Grid.ofRows
private theorem box27686_3_gram457_right_eq : splitChild? row27686Orientation.signs box27686_3_gram457_run0 0 0 1 10 (86208089128671) true = box27686_3_gram457_right := by decide +kernel

private def box27686_3_gram458_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram457_left.bind (run row27686Orientation.signs 7 0x87418490983084a78493807387a1))).map Grid.toRows)
private def box27686_3_gram458_run0 : Option (Grid 12) := box27686_3_gram458_run0Rows.map Grid.ofRows
private theorem box27686_3_gram458_run0_eq : (box27686_3_gram457_left.bind (run row27686Orientation.signs 7 0x87418490983084a78493807387a1)) = box27686_3_gram458_run0 := by decide +kernel

private theorem box27686_3_gram458_run : box27686_3_gram457_left.bind (run row27686Orientation.signs 7 0x87418490983084a78493807387a1) = box27686_3_gram458_run0 :=
  box27686_3_gram458_run0_eq

def box27686_3_gram458 : Tree 12 := .close 7 0x87418490983084a78493807387a1
private theorem box27686_3_gram458_checked : box27686_3_gram458.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram457_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram458_run (by decide +kernel)

private def box27686_3_gram459_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram457_right.bind (run row27686Orientation.signs 10 0x98408493a05140315073435184a775a154a1a471))).map Grid.toRows)
private def box27686_3_gram459_run0 : Option (Grid 12) := box27686_3_gram459_run0Rows.map Grid.ofRows
private theorem box27686_3_gram459_run0_eq : (box27686_3_gram457_right.bind (run row27686Orientation.signs 10 0x98408493a05140315073435184a775a154a1a471)) = box27686_3_gram459_run0 := by decide +kernel

private theorem box27686_3_gram459_run : box27686_3_gram457_right.bind (run row27686Orientation.signs 10 0x98408493a05140315073435184a775a154a1a471) = box27686_3_gram459_run0 :=
  box27686_3_gram459_run0_eq

private def box27686_3_gram459_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram459_run0 0 0 3 7 (95474591658269) false).map Grid.toRows)
private def box27686_3_gram459_left : Option (Grid 12) := box27686_3_gram459_leftRows.map Grid.ofRows
private theorem box27686_3_gram459_left_eq : splitChild? row27686Orientation.signs box27686_3_gram459_run0 0 0 3 7 (95474591658269) false = box27686_3_gram459_left := by decide +kernel

private def box27686_3_gram459_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram459_run0 0 0 3 7 (95474591658269) true).map Grid.toRows)
private def box27686_3_gram459_right : Option (Grid 12) := box27686_3_gram459_rightRows.map Grid.ofRows
private theorem box27686_3_gram459_right_eq : splitChild? row27686Orientation.signs box27686_3_gram459_run0 0 0 3 7 (95474591658269) true = box27686_3_gram459_right := by decide +kernel

private def box27686_3_gram460_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram459_left.bind (run row27686Orientation.signs 14 0x981091749783807387a198a0a940984087a3a983a0738073a3717031))).map Grid.toRows)
private def box27686_3_gram460_run0 : Option (Grid 12) := box27686_3_gram460_run0Rows.map Grid.ofRows
private theorem box27686_3_gram460_run0_eq : (box27686_3_gram459_left.bind (run row27686Orientation.signs 14 0x981091749783807387a198a0a940984087a3a983a0738073a3717031)) = box27686_3_gram460_run0 := by decide +kernel

private theorem box27686_3_gram460_run : box27686_3_gram459_left.bind (run row27686Orientation.signs 14 0x981091749783807387a198a0a940984087a3a983a0738073a3717031) = box27686_3_gram460_run0 :=
  box27686_3_gram460_run0_eq

def box27686_3_gram460 : Tree 12 := .close 14 0x981091749783807387a198a0a940984087a3a983a0738073a3717031
private theorem box27686_3_gram460_checked : box27686_3_gram460.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram459_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram460_run (by decide +kernel)

private def box27686_3_gram461_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram459_right.bind (run row27686Orientation.signs 14 0x917497839183817387a198a087a0a940a9839173a0738073a3717031))).map Grid.toRows)
private def box27686_3_gram461_run0 : Option (Grid 12) := box27686_3_gram461_run0Rows.map Grid.ofRows
private theorem box27686_3_gram461_run0_eq : (box27686_3_gram459_right.bind (run row27686Orientation.signs 14 0x917497839183817387a198a087a0a940a9839173a0738073a3717031)) = box27686_3_gram461_run0 := by decide +kernel

private theorem box27686_3_gram461_run : box27686_3_gram459_right.bind (run row27686Orientation.signs 14 0x917497839183817387a198a087a0a940a9839173a0738073a3717031) = box27686_3_gram461_run0 :=
  box27686_3_gram461_run0_eq

def box27686_3_gram461 : Tree 12 := .close 14 0x917497839183817387a198a087a0a940a9839173a0738073a3717031
private theorem box27686_3_gram461_checked : box27686_3_gram461.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram459_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram461_run (by decide +kernel)

def box27686_3_gram459 : Tree 12 := .split 10 0x98408493a05140315073435184a775a154a1a471 3 7 (95474591658269) box27686_3_gram460 box27686_3_gram461
private theorem box27686_3_gram459_checked : box27686_3_gram459.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram457_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram459_run box27686_3_gram459_left_eq box27686_3_gram459_right_eq box27686_3_gram460_checked box27686_3_gram461_checked

def box27686_3_gram457 : Tree 12 := .split 4 0x8073437187317031 1 10 (86208089128671) box27686_3_gram458 box27686_3_gram459
private theorem box27686_3_gram457_checked : box27686_3_gram457.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram453_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram457_run box27686_3_gram457_left_eq box27686_3_gram457_right_eq box27686_3_gram458_checked box27686_3_gram459_checked

def box27686_3_gram453 : Tree 12 := .split 1 0xa941 1 7 (-86208089128673) box27686_3_gram454 box27686_3_gram457
private theorem box27686_3_gram453_checked : box27686_3_gram453.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram443_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram453_run box27686_3_gram453_left_eq box27686_3_gram453_right_eq box27686_3_gram454_checked box27686_3_gram457_checked

def box27686_3_gram443 : Tree 12 := .split 1 0xa471 3 7 (83357684625590) box27686_3_gram444 box27686_3_gram453
private theorem box27686_3_gram443_checked : box27686_3_gram443.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram433_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram443_run box27686_3_gram443_left_eq box27686_3_gram443_right_eq box27686_3_gram444_checked box27686_3_gram453_checked

def box27686_3_gram433 : Tree 12 := .split 0 0x0 1 10 (62544355963930) box27686_3_gram434 box27686_3_gram443
theorem box27686_3_gram433_checked : box27686_3_gram433.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram432_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram433_run box27686_3_gram433_left_eq box27686_3_gram433_right_eq box27686_3_gram434_checked box27686_3_gram443_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
