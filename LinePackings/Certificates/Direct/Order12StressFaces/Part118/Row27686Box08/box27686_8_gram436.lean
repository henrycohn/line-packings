module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box08.Bounds

/-! # Gram checks for row 27686 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_8_gram436_run : box27686_8_gram435_left.bind (run row27686Orientation.signs 0 0x0) = box27686_8_gram435_left :=
  run_from_zero row27686Orientation.signs 0 box27686_8_gram435_left

private def box27686_8_gram436_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram435_left 0 0 1 10 (64791291125860) false).map Grid.toRows)
private def box27686_8_gram436_left : Option (Grid 12) := box27686_8_gram436_leftRows.map Grid.ofRows
private theorem box27686_8_gram436_left_eq : splitChild? row27686Orientation.signs box27686_8_gram435_left 0 0 1 10 (64791291125860) false = box27686_8_gram436_left := by decide +kernel

private def box27686_8_gram436_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram435_left 0 0 1 10 (64791291125860) true).map Grid.toRows)
private def box27686_8_gram436_right : Option (Grid 12) := box27686_8_gram436_rightRows.map Grid.ofRows
private theorem box27686_8_gram436_right_eq : splitChild? row27686Orientation.signs box27686_8_gram435_left 0 0 1 10 (64791291125860) true = box27686_8_gram436_right := by decide +kernel

private theorem box27686_8_gram437_run : box27686_8_gram436_left.bind (run row27686Orientation.signs 0 0x0) = box27686_8_gram436_left :=
  run_from_zero row27686Orientation.signs 0 box27686_8_gram436_left

private def box27686_8_gram437_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram436_left 0 0 3 7 (36761313329966) false).map Grid.toRows)
private def box27686_8_gram437_left : Option (Grid 12) := box27686_8_gram437_leftRows.map Grid.ofRows
private theorem box27686_8_gram437_left_eq : splitChild? row27686Orientation.signs box27686_8_gram436_left 0 0 3 7 (36761313329966) false = box27686_8_gram437_left := by decide +kernel

private def box27686_8_gram437_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram436_left 0 0 3 7 (36761313329966) true).map Grid.toRows)
private def box27686_8_gram437_right : Option (Grid 12) := box27686_8_gram437_rightRows.map Grid.ofRows
private theorem box27686_8_gram437_right_eq : splitChild? row27686Orientation.signs box27686_8_gram436_left 0 0 3 7 (36761313329966) true = box27686_8_gram437_right := by decide +kernel

private theorem box27686_8_gram438_run : box27686_8_gram437_left.bind (run row27686Orientation.signs 0 0x0) = box27686_8_gram437_left :=
  run_from_zero row27686Orientation.signs 0 box27686_8_gram437_left

private def box27686_8_gram438_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram437_left 0 0 1 7 (-88234466724836) false).map Grid.toRows)
private def box27686_8_gram438_left : Option (Grid 12) := box27686_8_gram438_leftRows.map Grid.ofRows
private theorem box27686_8_gram438_left_eq : splitChild? row27686Orientation.signs box27686_8_gram437_left 0 0 1 7 (-88234466724836) false = box27686_8_gram438_left := by decide +kernel

private def box27686_8_gram438_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram437_left 0 0 1 7 (-88234466724836) true).map Grid.toRows)
private def box27686_8_gram438_right : Option (Grid 12) := box27686_8_gram438_rightRows.map Grid.ofRows
private theorem box27686_8_gram438_right_eq : splitChild? row27686Orientation.signs box27686_8_gram437_left 0 0 1 7 (-88234466724836) true = box27686_8_gram438_right := by decide +kernel

private def box27686_8_gram439_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram438_left.bind (run row27686Orientation.signs 2 0x84717031))).map Grid.toRows)
private def box27686_8_gram439_run0 : Option (Grid 12) := box27686_8_gram439_run0Rows.map Grid.ofRows
private theorem box27686_8_gram439_run0_eq : (box27686_8_gram438_left.bind (run row27686Orientation.signs 2 0x84717031)) = box27686_8_gram439_run0 := by decide +kernel

private theorem box27686_8_gram439_run : box27686_8_gram438_left.bind (run row27686Orientation.signs 2 0x84717031) = box27686_8_gram439_run0 :=
  box27686_8_gram439_run0_eq

private def box27686_8_gram439_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram439_run0 0 0 1 10 (41348115526885) false).map Grid.toRows)
private def box27686_8_gram439_left : Option (Grid 12) := box27686_8_gram439_leftRows.map Grid.ofRows
private theorem box27686_8_gram439_left_eq : splitChild? row27686Orientation.signs box27686_8_gram439_run0 0 0 1 10 (41348115526885) false = box27686_8_gram439_left := by decide +kernel

private def box27686_8_gram439_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram439_run0 0 0 1 10 (41348115526885) true).map Grid.toRows)
private def box27686_8_gram439_right : Option (Grid 12) := box27686_8_gram439_rightRows.map Grid.ofRows
private theorem box27686_8_gram439_right_eq : splitChild? row27686Orientation.signs box27686_8_gram439_run0 0 0 1 10 (41348115526885) true = box27686_8_gram439_right := by decide +kernel

private def box27686_8_gram440_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram439_left.bind (run row27686Orientation.signs 8 0x874184909840983084a7807387a1a471))).map Grid.toRows)
private def box27686_8_gram440_run0 : Option (Grid 12) := box27686_8_gram440_run0Rows.map Grid.ofRows
private theorem box27686_8_gram440_run0_eq : (box27686_8_gram439_left.bind (run row27686Orientation.signs 8 0x874184909840983084a7807387a1a471)) = box27686_8_gram440_run0 := by decide +kernel

private theorem box27686_8_gram440_run : box27686_8_gram439_left.bind (run row27686Orientation.signs 8 0x874184909840983084a7807387a1a471) = box27686_8_gram440_run0 :=
  box27686_8_gram440_run0_eq

def box27686_8_gram440 : Tree 12 := .close 8 0x874184909840983084a7807387a1a471
private theorem box27686_8_gram440_checked : box27686_8_gram440.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram439_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram440_run (by decide +kernel)

private def box27686_8_gram441_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram439_right.bind (run row27686Orientation.signs 10 0x874184909840983084a7807387a187a3a471a371))).map Grid.toRows)
private def box27686_8_gram441_run0 : Option (Grid 12) := box27686_8_gram441_run0Rows.map Grid.ofRows
private theorem box27686_8_gram441_run0_eq : (box27686_8_gram439_right.bind (run row27686Orientation.signs 10 0x874184909840983084a7807387a187a3a471a371)) = box27686_8_gram441_run0 := by decide +kernel

private theorem box27686_8_gram441_run : box27686_8_gram439_right.bind (run row27686Orientation.signs 10 0x874184909840983084a7807387a187a3a471a371) = box27686_8_gram441_run0 :=
  box27686_8_gram441_run0_eq

def box27686_8_gram441 : Tree 12 := .close 10 0x874184909840983084a7807387a187a3a471a371
private theorem box27686_8_gram441_checked : box27686_8_gram441.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram439_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram441_run (by decide +kernel)

def box27686_8_gram439 : Tree 12 := .split 2 0x84717031 1 10 (41348115526885) box27686_8_gram440 box27686_8_gram441
private theorem box27686_8_gram439_checked : box27686_8_gram439.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram438_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram439_run box27686_8_gram439_left_eq box27686_8_gram439_right_eq box27686_8_gram440_checked box27686_8_gram441_checked

private def box27686_8_gram442_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram438_right.bind (run row27686Orientation.signs 13 0x9174978387a197419180984084a78173807387a1a47184717031))).map Grid.toRows)
private def box27686_8_gram442_run0 : Option (Grid 12) := box27686_8_gram442_run0Rows.map Grid.ofRows
private theorem box27686_8_gram442_run0_eq : (box27686_8_gram438_right.bind (run row27686Orientation.signs 13 0x9174978387a197419180984084a78173807387a1a47184717031)) = box27686_8_gram442_run0 := by decide +kernel

private theorem box27686_8_gram442_run : box27686_8_gram438_right.bind (run row27686Orientation.signs 13 0x9174978387a197419180984084a78173807387a1a47184717031) = box27686_8_gram442_run0 :=
  box27686_8_gram442_run0_eq

def box27686_8_gram442 : Tree 12 := .close 13 0x9174978387a197419180984084a78173807387a1a47184717031
private theorem box27686_8_gram442_checked : box27686_8_gram442.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram438_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram442_run (by decide +kernel)

def box27686_8_gram438 : Tree 12 := .split 0 0x0 1 7 (-88234466724836) box27686_8_gram439 box27686_8_gram442
private theorem box27686_8_gram438_checked : box27686_8_gram438.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram437_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram438_run box27686_8_gram438_left_eq box27686_8_gram438_right_eq box27686_8_gram439_checked box27686_8_gram442_checked

private theorem box27686_8_gram443_run : box27686_8_gram437_right.bind (run row27686Orientation.signs 0 0x0) = box27686_8_gram437_right :=
  run_from_zero row27686Orientation.signs 0 box27686_8_gram437_right

private def box27686_8_gram443_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram437_right 0 0 1 7 (-88234466724836) false).map Grid.toRows)
private def box27686_8_gram443_left : Option (Grid 12) := box27686_8_gram443_leftRows.map Grid.ofRows
private theorem box27686_8_gram443_left_eq : splitChild? row27686Orientation.signs box27686_8_gram437_right 0 0 1 7 (-88234466724836) false = box27686_8_gram443_left := by decide +kernel

private def box27686_8_gram443_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram437_right 0 0 1 7 (-88234466724836) true).map Grid.toRows)
private def box27686_8_gram443_right : Option (Grid 12) := box27686_8_gram443_rightRows.map Grid.ofRows
private theorem box27686_8_gram443_right_eq : splitChild? row27686Orientation.signs box27686_8_gram437_right 0 0 1 7 (-88234466724836) true = box27686_8_gram443_right := by decide +kernel

private def box27686_8_gram444_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram443_left.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_8_gram444_run0 : Option (Grid 12) := box27686_8_gram444_run0Rows.map Grid.ofRows
private theorem box27686_8_gram444_run0_eq : (box27686_8_gram443_left.bind (run row27686Orientation.signs 1 0x7031)) = box27686_8_gram444_run0 := by decide +kernel

private theorem box27686_8_gram444_run : box27686_8_gram443_left.bind (run row27686Orientation.signs 1 0x7031) = box27686_8_gram444_run0 :=
  box27686_8_gram444_run0_eq

private def box27686_8_gram444_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram444_run0 0 0 1 10 (41348115526885) false).map Grid.toRows)
private def box27686_8_gram444_left : Option (Grid 12) := box27686_8_gram444_leftRows.map Grid.ofRows
private theorem box27686_8_gram444_left_eq : splitChild? row27686Orientation.signs box27686_8_gram444_run0 0 0 1 10 (41348115526885) false = box27686_8_gram444_left := by decide +kernel

private def box27686_8_gram444_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram444_run0 0 0 1 10 (41348115526885) true).map Grid.toRows)
private def box27686_8_gram444_right : Option (Grid 12) := box27686_8_gram444_rightRows.map Grid.ofRows
private theorem box27686_8_gram444_right_eq : splitChild? row27686Orientation.signs box27686_8_gram444_run0 0 0 1 10 (41348115526885) true = box27686_8_gram444_right := by decide +kernel

private def box27686_8_gram445_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram444_left.bind (run row27686Orientation.signs 7 0x84909840983084a7807387a1a471))).map Grid.toRows)
private def box27686_8_gram445_run0 : Option (Grid 12) := box27686_8_gram445_run0Rows.map Grid.ofRows
private theorem box27686_8_gram445_run0_eq : (box27686_8_gram444_left.bind (run row27686Orientation.signs 7 0x84909840983084a7807387a1a471)) = box27686_8_gram445_run0 := by decide +kernel

private theorem box27686_8_gram445_run : box27686_8_gram444_left.bind (run row27686Orientation.signs 7 0x84909840983084a7807387a1a471) = box27686_8_gram445_run0 :=
  box27686_8_gram445_run0_eq

def box27686_8_gram445 : Tree 12 := .close 7 0x84909840983084a7807387a1a471
private theorem box27686_8_gram445_checked : box27686_8_gram445.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram444_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram445_run (by decide +kernel)

private def box27686_8_gram446_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram444_right.bind (run row27686Orientation.signs 3 0x435154a1a471))).map Grid.toRows)
private def box27686_8_gram446_run0 : Option (Grid 12) := box27686_8_gram446_run0Rows.map Grid.ofRows
private theorem box27686_8_gram446_run0_eq : (box27686_8_gram444_right.bind (run row27686Orientation.signs 3 0x435154a1a471)) = box27686_8_gram446_run0 := by decide +kernel

private theorem box27686_8_gram446_run : box27686_8_gram444_right.bind (run row27686Orientation.signs 3 0x435154a1a471) = box27686_8_gram446_run0 :=
  box27686_8_gram446_run0_eq

private def box27686_8_gram446_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram446_run0 0 0 3 7 (48810529857805) false).map Grid.toRows)
private def box27686_8_gram446_left : Option (Grid 12) := box27686_8_gram446_leftRows.map Grid.ofRows
private theorem box27686_8_gram446_left_eq : splitChild? row27686Orientation.signs box27686_8_gram446_run0 0 0 3 7 (48810529857805) false = box27686_8_gram446_left := by decide +kernel

private def box27686_8_gram446_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram446_run0 0 0 3 7 (48810529857805) true).map Grid.toRows)
private def box27686_8_gram446_right : Option (Grid 12) := box27686_8_gram446_rightRows.map Grid.ofRows
private theorem box27686_8_gram446_right_eq : splitChild? row27686Orientation.signs box27686_8_gram446_run0 0 0 3 7 (48810529857805) true = box27686_8_gram446_right := by decide +kernel

private def box27686_8_gram447_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram446_left.bind (run row27686Orientation.signs 14 0x84a084909840983084a7a073807387a1a341403187a3a37143717031))).map Grid.toRows)
private def box27686_8_gram447_run0 : Option (Grid 12) := box27686_8_gram447_run0Rows.map Grid.ofRows
private theorem box27686_8_gram447_run0_eq : (box27686_8_gram446_left.bind (run row27686Orientation.signs 14 0x84a084909840983084a7a073807387a1a341403187a3a37143717031)) = box27686_8_gram447_run0 := by decide +kernel

private theorem box27686_8_gram447_run : box27686_8_gram446_left.bind (run row27686Orientation.signs 14 0x84a084909840983084a7a073807387a1a341403187a3a37143717031) = box27686_8_gram447_run0 :=
  box27686_8_gram447_run0_eq

def box27686_8_gram447 : Tree 12 := .close 14 0x84a084909840983084a7a073807387a1a341403187a3a37143717031
private theorem box27686_8_gram447_checked : box27686_8_gram447.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram446_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram447_run (by decide +kernel)

private def box27686_8_gram448_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram446_right.bind (run row27686Orientation.signs 17 0xa980a9409840a983a0838473a073807387a1a941a341403187a38493a37143717031))).map Grid.toRows)
private def box27686_8_gram448_run0 : Option (Grid 12) := box27686_8_gram448_run0Rows.map Grid.ofRows
private theorem box27686_8_gram448_run0_eq : (box27686_8_gram446_right.bind (run row27686Orientation.signs 17 0xa980a9409840a983a0838473a073807387a1a941a341403187a38493a37143717031)) = box27686_8_gram448_run0 := by decide +kernel

private theorem box27686_8_gram448_run : box27686_8_gram446_right.bind (run row27686Orientation.signs 17 0xa980a9409840a983a0838473a073807387a1a941a341403187a38493a37143717031) = box27686_8_gram448_run0 :=
  box27686_8_gram448_run0_eq

def box27686_8_gram448 : Tree 12 := .close 17 0xa980a9409840a983a0838473a073807387a1a941a341403187a38493a37143717031
private theorem box27686_8_gram448_checked : box27686_8_gram448.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram446_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram448_run (by decide +kernel)

def box27686_8_gram446 : Tree 12 := .split 3 0x435154a1a471 3 7 (48810529857805) box27686_8_gram447 box27686_8_gram448
private theorem box27686_8_gram446_checked : box27686_8_gram446.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram444_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram446_run box27686_8_gram446_left_eq box27686_8_gram446_right_eq box27686_8_gram447_checked box27686_8_gram448_checked

def box27686_8_gram444 : Tree 12 := .split 1 0x7031 1 10 (41348115526885) box27686_8_gram445 box27686_8_gram446
private theorem box27686_8_gram444_checked : box27686_8_gram444.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram443_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram444_run box27686_8_gram444_left_eq box27686_8_gram444_right_eq box27686_8_gram445_checked box27686_8_gram446_checked

private def box27686_8_gram449_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram443_right.bind (run row27686Orientation.signs 9 0x81748490984084a7807387a1a47184717031))).map Grid.toRows)
private def box27686_8_gram449_run0 : Option (Grid 12) := box27686_8_gram449_run0Rows.map Grid.ofRows
private theorem box27686_8_gram449_run0_eq : (box27686_8_gram443_right.bind (run row27686Orientation.signs 9 0x81748490984084a7807387a1a47184717031)) = box27686_8_gram449_run0 := by decide +kernel

private theorem box27686_8_gram449_run : box27686_8_gram443_right.bind (run row27686Orientation.signs 9 0x81748490984084a7807387a1a47184717031) = box27686_8_gram449_run0 :=
  box27686_8_gram449_run0_eq

def box27686_8_gram449 : Tree 12 := .close 9 0x81748490984084a7807387a1a47184717031
private theorem box27686_8_gram449_checked : box27686_8_gram449.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram443_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram449_run (by decide +kernel)

def box27686_8_gram443 : Tree 12 := .split 0 0x0 1 7 (-88234466724836) box27686_8_gram444 box27686_8_gram449
private theorem box27686_8_gram443_checked : box27686_8_gram443.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram437_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram443_run box27686_8_gram443_left_eq box27686_8_gram443_right_eq box27686_8_gram444_checked box27686_8_gram449_checked

def box27686_8_gram437 : Tree 12 := .split 0 0x0 3 7 (36761313329966) box27686_8_gram438 box27686_8_gram443
private theorem box27686_8_gram437_checked : box27686_8_gram437.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram436_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram437_run box27686_8_gram437_left_eq box27686_8_gram437_right_eq box27686_8_gram438_checked box27686_8_gram443_checked

private def box27686_8_gram450_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram436_right.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box27686_8_gram450_run0 : Option (Grid 12) := box27686_8_gram450_run0Rows.map Grid.ofRows
private theorem box27686_8_gram450_run0_eq : (box27686_8_gram436_right.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_8_gram450_run0 := by decide +kernel

private theorem box27686_8_gram450_run : box27686_8_gram436_right.bind (run row27686Orientation.signs 1 0x75a1) = box27686_8_gram450_run0 :=
  box27686_8_gram450_run0_eq

private def box27686_8_gram450_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram450_run0 0 0 3 7 (36761313329966) false).map Grid.toRows)
private def box27686_8_gram450_left : Option (Grid 12) := box27686_8_gram450_leftRows.map Grid.ofRows
private theorem box27686_8_gram450_left_eq : splitChild? row27686Orientation.signs box27686_8_gram450_run0 0 0 3 7 (36761313329966) false = box27686_8_gram450_left := by decide +kernel

private def box27686_8_gram450_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram450_run0 0 0 3 7 (36761313329966) true).map Grid.toRows)
private def box27686_8_gram450_right : Option (Grid 12) := box27686_8_gram450_rightRows.map Grid.ofRows
private theorem box27686_8_gram450_right_eq : splitChild? row27686Orientation.signs box27686_8_gram450_run0 0 0 3 7 (36761313329966) true = box27686_8_gram450_right := by decide +kernel

private theorem box27686_8_gram451_run : box27686_8_gram450_left.bind (run row27686Orientation.signs 0 0x0) = box27686_8_gram450_left :=
  run_from_zero row27686Orientation.signs 0 box27686_8_gram450_left

private def box27686_8_gram451_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram450_left 0 0 1 7 (-88234466724836) false).map Grid.toRows)
private def box27686_8_gram451_left : Option (Grid 12) := box27686_8_gram451_leftRows.map Grid.ofRows
private theorem box27686_8_gram451_left_eq : splitChild? row27686Orientation.signs box27686_8_gram450_left 0 0 1 7 (-88234466724836) false = box27686_8_gram451_left := by decide +kernel

private def box27686_8_gram451_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram450_left 0 0 1 7 (-88234466724836) true).map Grid.toRows)
private def box27686_8_gram451_right : Option (Grid 12) := box27686_8_gram451_rightRows.map Grid.ofRows
private theorem box27686_8_gram451_right_eq : splitChild? row27686Orientation.signs box27686_8_gram450_left 0 0 1 7 (-88234466724836) true = box27686_8_gram451_right := by decide +kernel

private def box27686_8_gram452_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram451_left.bind (run row27686Orientation.signs 8 0x849343714351547175a1a471a3717031))).map Grid.toRows)
private def box27686_8_gram452_run0 : Option (Grid 12) := box27686_8_gram452_run0Rows.map Grid.ofRows
private theorem box27686_8_gram452_run0_eq : (box27686_8_gram451_left.bind (run row27686Orientation.signs 8 0x849343714351547175a1a471a3717031)) = box27686_8_gram452_run0 := by decide +kernel

private theorem box27686_8_gram452_run : box27686_8_gram451_left.bind (run row27686Orientation.signs 8 0x849343714351547175a1a471a3717031) = box27686_8_gram452_run0 :=
  box27686_8_gram452_run0_eq

private def box27686_8_gram452_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram452_run0 0 0 1 10 (88234466724835) false).map Grid.toRows)
private def box27686_8_gram452_left : Option (Grid 12) := box27686_8_gram452_leftRows.map Grid.ofRows
private theorem box27686_8_gram452_left_eq : splitChild? row27686Orientation.signs box27686_8_gram452_run0 0 0 1 10 (88234466724835) false = box27686_8_gram452_left := by decide +kernel

private def box27686_8_gram452_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram452_run0 0 0 1 10 (88234466724835) true).map Grid.toRows)
private def box27686_8_gram452_right : Option (Grid 12) := box27686_8_gram452_rightRows.map Grid.ofRows
private theorem box27686_8_gram452_right_eq : splitChild? row27686Orientation.signs box27686_8_gram452_run0 0 0 1 10 (88234466724835) true = box27686_8_gram452_right := by decide +kernel

private def box27686_8_gram453_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram452_left.bind (run row27686Orientation.signs 8 0x87418490984084a7807387a187a3a371))).map Grid.toRows)
private def box27686_8_gram453_run0 : Option (Grid 12) := box27686_8_gram453_run0Rows.map Grid.ofRows
private theorem box27686_8_gram453_run0_eq : (box27686_8_gram452_left.bind (run row27686Orientation.signs 8 0x87418490984084a7807387a187a3a371)) = box27686_8_gram453_run0 := by decide +kernel

private theorem box27686_8_gram453_run : box27686_8_gram452_left.bind (run row27686Orientation.signs 8 0x87418490984084a7807387a187a3a371) = box27686_8_gram453_run0 :=
  box27686_8_gram453_run0_eq

def box27686_8_gram453 : Tree 12 := .close 8 0x87418490984084a7807387a187a3a371
private theorem box27686_8_gram453_checked : box27686_8_gram453.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram452_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram453_run (by decide +kernel)

private def box27686_8_gram454_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram452_right.bind (run row27686Orientation.signs 15 0x98108094917497838471984084a58573807387a187a375a154a1a471a341))).map Grid.toRows)
private def box27686_8_gram454_run0 : Option (Grid 12) := box27686_8_gram454_run0Rows.map Grid.ofRows
private theorem box27686_8_gram454_run0_eq : (box27686_8_gram452_right.bind (run row27686Orientation.signs 15 0x98108094917497838471984084a58573807387a187a375a154a1a471a341)) = box27686_8_gram454_run0 := by decide +kernel

private theorem box27686_8_gram454_run : box27686_8_gram452_right.bind (run row27686Orientation.signs 15 0x98108094917497838471984084a58573807387a187a375a154a1a471a341) = box27686_8_gram454_run0 :=
  box27686_8_gram454_run0_eq

def box27686_8_gram454 : Tree 12 := .close 15 0x98108094917497838471984084a58573807387a187a375a154a1a471a341
private theorem box27686_8_gram454_checked : box27686_8_gram454.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram452_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram454_run (by decide +kernel)

def box27686_8_gram452 : Tree 12 := .split 8 0x849343714351547175a1a471a3717031 1 10 (88234466724835) box27686_8_gram453 box27686_8_gram454
private theorem box27686_8_gram452_checked : box27686_8_gram452.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram451_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram452_run box27686_8_gram452_left_eq box27686_8_gram452_right_eq box27686_8_gram453_checked box27686_8_gram454_checked

private def box27686_8_gram455_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram451_right.bind (run row27686Orientation.signs 5 0x87a38471a37143717031))).map Grid.toRows)
private def box27686_8_gram455_run0 : Option (Grid 12) := box27686_8_gram455_run0Rows.map Grid.ofRows
private theorem box27686_8_gram455_run0_eq : (box27686_8_gram451_right.bind (run row27686Orientation.signs 5 0x87a38471a37143717031)) = box27686_8_gram455_run0 := by decide +kernel

private theorem box27686_8_gram455_run : box27686_8_gram451_right.bind (run row27686Orientation.signs 5 0x87a38471a37143717031) = box27686_8_gram455_run0 :=
  box27686_8_gram455_run0_eq

private def box27686_8_gram455_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram455_run0 0 0 1 10 (88234466724835) false).map Grid.toRows)
private def box27686_8_gram455_left : Option (Grid 12) := box27686_8_gram455_leftRows.map Grid.ofRows
private theorem box27686_8_gram455_left_eq : splitChild? row27686Orientation.signs box27686_8_gram455_run0 0 0 1 10 (88234466724835) false = box27686_8_gram455_left := by decide +kernel

private def box27686_8_gram455_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram455_run0 0 0 1 10 (88234466724835) true).map Grid.toRows)
private def box27686_8_gram455_right : Option (Grid 12) := box27686_8_gram455_rightRows.map Grid.ofRows
private theorem box27686_8_gram455_right_eq : splitChild? row27686Orientation.signs box27686_8_gram455_run0 0 0 1 10 (88234466724835) true = box27686_8_gram455_right := by decide +kernel

private def box27686_8_gram456_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram455_left.bind (run row27686Orientation.signs 16 0x9810809491749783807387a18471974191809840983084a78173807387a1a471))).map Grid.toRows)
private def box27686_8_gram456_run0 : Option (Grid 12) := box27686_8_gram456_run0Rows.map Grid.ofRows
private theorem box27686_8_gram456_run0_eq : (box27686_8_gram455_left.bind (run row27686Orientation.signs 16 0x9810809491749783807387a18471974191809840983084a78173807387a1a471)) = box27686_8_gram456_run0 := by decide +kernel

private theorem box27686_8_gram456_run : box27686_8_gram455_left.bind (run row27686Orientation.signs 16 0x9810809491749783807387a18471974191809840983084a78173807387a1a471) = box27686_8_gram456_run0 :=
  box27686_8_gram456_run0_eq

def box27686_8_gram456 : Tree 12 := .close 16 0x9810809491749783807387a18471974191809840983084a78173807387a1a471
private theorem box27686_8_gram456_checked : box27686_8_gram456.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram455_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram456_run (by decide +kernel)

private def box27686_8_gram457_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram455_right.bind (run row27686Orientation.signs 32 0xa9719731a190a980a098719491749783908398739173807387a1a0918091a981a97197318130981091749783807387a1809181309174978390839173807387a180919174819397839173981091749783807387a19810917497838173807387a19840981084a58493857381738073914387a15471537143714031437587a375a154a1a471a371))).map Grid.toRows)
private def box27686_8_gram457_run0 : Option (Grid 12) := box27686_8_gram457_run0Rows.map Grid.ofRows
private theorem box27686_8_gram457_run0_eq : (box27686_8_gram455_right.bind (run row27686Orientation.signs 32 0xa9719731a190a980a098719491749783908398739173807387a1a0918091a981a97197318130981091749783807387a1809181309174978390839173807387a180919174819397839173981091749783807387a19810917497838173807387a19840981084a58493857381738073914387a15471537143714031437587a375a154a1a471a371)) = box27686_8_gram457_run0 := by decide +kernel

private def box27686_8_gram457_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram457_run0.bind (run row27686Orientation.signs 32 0xa9719731a190a980a098719491749783908398739173807387a1a0918091a981a97197318130981091749783807387a1809181309174978390839173807387a1809191748193))).map Grid.toRows)
private def box27686_8_gram457_run32 : Option (Grid 12) := box27686_8_gram457_run32Rows.map Grid.ofRows
private theorem box27686_8_gram457_run32_eq : (box27686_8_gram457_run0.bind (run row27686Orientation.signs 32 0xa9719731a190a980a098719491749783908398739173807387a1a0918091a981a97197318130981091749783807387a1809181309174978390839173807387a1809191748193)) = box27686_8_gram457_run32 := by decide +kernel

private def box27686_8_gram457_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram457_run32.bind (run row27686Orientation.signs 3 0xa9719731a190))).map Grid.toRows)
private def box27686_8_gram457_run64 : Option (Grid 12) := box27686_8_gram457_run64Rows.map Grid.ofRows
private theorem box27686_8_gram457_run64_eq : (box27686_8_gram457_run32.bind (run row27686Orientation.signs 3 0xa9719731a190)) = box27686_8_gram457_run64 := by decide +kernel

private theorem box27686_8_gram457_run : box27686_8_gram455_right.bind (run row27686Orientation.signs 67 0xa9719731a190a980a098719491749783908398739173807387a1a0918091a981a97197318130981091749783807387a1809181309174978390839173807387a180919174819397839173981091749783807387a19810917497838173807387a19840981084a58493857381738073914387a15471537143714031437587a375a154a1a471a371) = box27686_8_gram457_run64 :=
  run_from_eq row27686Orientation.signs 32 35 0xa9719731a190a980a098719491749783908398739173807387a1a0918091a981a97197318130981091749783807387a1809181309174978390839173807387a180919174819397839173981091749783807387a19810917497838173807387a19840981084a58493857381738073914387a15471537143714031437587a375a154a1a471a371 box27686_8_gram457_run0_eq (run_from_eq row27686Orientation.signs 32 3 0xa9719731a190a980a098719491749783908398739173807387a1a0918091a981a97197318130981091749783807387a1809181309174978390839173807387a1809191748193 box27686_8_gram457_run32_eq (box27686_8_gram457_run64_eq))

def box27686_8_gram457 : Tree 12 := .close 67 0xa9719731a190a980a098719491749783908398739173807387a1a0918091a981a97197318130981091749783807387a1809181309174978390839173807387a180919174819397839173981091749783807387a19810917497838173807387a19840981084a58493857381738073914387a15471537143714031437587a375a154a1a471a371
private theorem box27686_8_gram457_checked : box27686_8_gram457.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram455_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram457_run (by decide +kernel)

def box27686_8_gram455 : Tree 12 := .split 5 0x87a38471a37143717031 1 10 (88234466724835) box27686_8_gram456 box27686_8_gram457
private theorem box27686_8_gram455_checked : box27686_8_gram455.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram451_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram455_run box27686_8_gram455_left_eq box27686_8_gram455_right_eq box27686_8_gram456_checked box27686_8_gram457_checked

def box27686_8_gram451 : Tree 12 := .split 0 0x0 1 7 (-88234466724836) box27686_8_gram452 box27686_8_gram455
private theorem box27686_8_gram451_checked : box27686_8_gram451.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram450_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram451_run box27686_8_gram451_left_eq box27686_8_gram451_right_eq box27686_8_gram452_checked box27686_8_gram455_checked

private theorem box27686_8_gram458_run : box27686_8_gram450_right.bind (run row27686Orientation.signs 0 0x0) = box27686_8_gram450_right :=
  run_from_zero row27686Orientation.signs 0 box27686_8_gram450_right

private def box27686_8_gram458_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram450_right 0 0 1 7 (-88234466724836) false).map Grid.toRows)
private def box27686_8_gram458_left : Option (Grid 12) := box27686_8_gram458_leftRows.map Grid.ofRows
private theorem box27686_8_gram458_left_eq : splitChild? row27686Orientation.signs box27686_8_gram450_right 0 0 1 7 (-88234466724836) false = box27686_8_gram458_left := by decide +kernel

private def box27686_8_gram458_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram450_right 0 0 1 7 (-88234466724836) true).map Grid.toRows)
private def box27686_8_gram458_right : Option (Grid 12) := box27686_8_gram458_rightRows.map Grid.ofRows
private theorem box27686_8_gram458_right_eq : splitChild? row27686Orientation.signs box27686_8_gram450_right 0 0 1 7 (-88234466724836) true = box27686_8_gram458_right := by decide +kernel

private def box27686_8_gram459_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram458_left.bind (run row27686Orientation.signs 9 0x974097419140403143714351a47154717031))).map Grid.toRows)
private def box27686_8_gram459_run0 : Option (Grid 12) := box27686_8_gram459_run0Rows.map Grid.ofRows
private theorem box27686_8_gram459_run0_eq : (box27686_8_gram458_left.bind (run row27686Orientation.signs 9 0x974097419140403143714351a47154717031)) = box27686_8_gram459_run0 := by decide +kernel

private theorem box27686_8_gram459_run : box27686_8_gram458_left.bind (run row27686Orientation.signs 9 0x974097419140403143714351a47154717031) = box27686_8_gram459_run0 :=
  box27686_8_gram459_run0_eq

private def box27686_8_gram459_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram459_run0 0 0 1 10 (88234466724835) false).map Grid.toRows)
private def box27686_8_gram459_left : Option (Grid 12) := box27686_8_gram459_leftRows.map Grid.ofRows
private theorem box27686_8_gram459_left_eq : splitChild? row27686Orientation.signs box27686_8_gram459_run0 0 0 1 10 (88234466724835) false = box27686_8_gram459_left := by decide +kernel

private def box27686_8_gram459_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram459_run0 0 0 1 10 (88234466724835) true).map Grid.toRows)
private def box27686_8_gram459_right : Option (Grid 12) := box27686_8_gram459_rightRows.map Grid.ofRows
private theorem box27686_8_gram459_right_eq : splitChild? row27686Orientation.signs box27686_8_gram459_run0 0 0 1 10 (88234466724835) true = box27686_8_gram459_right := by decide +kernel

private def box27686_8_gram460_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram459_left.bind (run row27686Orientation.signs 11 0x874184a084908493a073807387a1987184a787a3a341))).map Grid.toRows)
private def box27686_8_gram460_run0 : Option (Grid 12) := box27686_8_gram460_run0Rows.map Grid.ofRows
private theorem box27686_8_gram460_run0_eq : (box27686_8_gram459_left.bind (run row27686Orientation.signs 11 0x874184a084908493a073807387a1987184a787a3a341)) = box27686_8_gram460_run0 := by decide +kernel

private theorem box27686_8_gram460_run : box27686_8_gram459_left.bind (run row27686Orientation.signs 11 0x874184a084908493a073807387a1987184a787a3a341) = box27686_8_gram460_run0 :=
  box27686_8_gram460_run0_eq

def box27686_8_gram460 : Tree 12 := .close 11 0x874184a084908493a073807387a1987184a787a3a341
private theorem box27686_8_gram460_checked : box27686_8_gram460.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram459_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram460_run (by decide +kernel)

private def box27686_8_gram461_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram459_right.bind (run row27686Orientation.signs 9 0x8174849084a78493807387a1987187a3a341))).map Grid.toRows)
private def box27686_8_gram461_run0 : Option (Grid 12) := box27686_8_gram461_run0Rows.map Grid.ofRows
private theorem box27686_8_gram461_run0_eq : (box27686_8_gram459_right.bind (run row27686Orientation.signs 9 0x8174849084a78493807387a1987187a3a341)) = box27686_8_gram461_run0 := by decide +kernel

private theorem box27686_8_gram461_run : box27686_8_gram459_right.bind (run row27686Orientation.signs 9 0x8174849084a78493807387a1987187a3a341) = box27686_8_gram461_run0 :=
  box27686_8_gram461_run0_eq

def box27686_8_gram461 : Tree 12 := .close 9 0x8174849084a78493807387a1987187a3a341
private theorem box27686_8_gram461_checked : box27686_8_gram461.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram459_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram461_run (by decide +kernel)

def box27686_8_gram459 : Tree 12 := .split 9 0x974097419140403143714351a47154717031 1 10 (88234466724835) box27686_8_gram460 box27686_8_gram461
private theorem box27686_8_gram459_checked : box27686_8_gram459.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram458_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram459_run box27686_8_gram459_left_eq box27686_8_gram459_right_eq box27686_8_gram460_checked box27686_8_gram461_checked

private def box27686_8_gram462_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram458_right.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_8_gram462_run0 : Option (Grid 12) := box27686_8_gram462_run0Rows.map Grid.ofRows
private theorem box27686_8_gram462_run0_eq : (box27686_8_gram458_right.bind (run row27686Orientation.signs 1 0x7031)) = box27686_8_gram462_run0 := by decide +kernel

private theorem box27686_8_gram462_run : box27686_8_gram458_right.bind (run row27686Orientation.signs 1 0x7031) = box27686_8_gram462_run0 :=
  box27686_8_gram462_run0_eq

private def box27686_8_gram462_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram462_run0 0 0 1 10 (88234466724835) false).map Grid.toRows)
private def box27686_8_gram462_left : Option (Grid 12) := box27686_8_gram462_leftRows.map Grid.ofRows
private theorem box27686_8_gram462_left_eq : splitChild? row27686Orientation.signs box27686_8_gram462_run0 0 0 1 10 (88234466724835) false = box27686_8_gram462_left := by decide +kernel

private def box27686_8_gram462_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram462_run0 0 0 1 10 (88234466724835) true).map Grid.toRows)
private def box27686_8_gram462_right : Option (Grid 12) := box27686_8_gram462_rightRows.map Grid.ofRows
private theorem box27686_8_gram462_right_eq : splitChild? row27686Orientation.signs box27686_8_gram462_run0 0 0 1 10 (88234466724835) true = box27686_8_gram462_right := by decide +kernel

private def box27686_8_gram463_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram462_left.bind (run row27686Orientation.signs 14 0x81748490984084a78493807387a14371437587a375a154a1a471a371))).map Grid.toRows)
private def box27686_8_gram463_run0 : Option (Grid 12) := box27686_8_gram463_run0Rows.map Grid.ofRows
private theorem box27686_8_gram463_run0_eq : (box27686_8_gram462_left.bind (run row27686Orientation.signs 14 0x81748490984084a78493807387a14371437587a375a154a1a471a371)) = box27686_8_gram463_run0 := by decide +kernel

private theorem box27686_8_gram463_run : box27686_8_gram462_left.bind (run row27686Orientation.signs 14 0x81748490984084a78493807387a14371437587a375a154a1a471a371) = box27686_8_gram463_run0 :=
  box27686_8_gram463_run0_eq

def box27686_8_gram463 : Tree 12 := .close 14 0x81748490984084a78493807387a14371437587a375a154a1a471a371
private theorem box27686_8_gram463_checked : box27686_8_gram463.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram462_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram463_run (by decide +kernel)

private def box27686_8_gram464_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram462_right.bind (run row27686Orientation.signs 32 0xa087a0847083807387a1a0918091a98187418490981091748193a9839783917380918471874190318490918098109174978384a0984084a58573807387a187a3a073a051a34150414031849354714371437575a154a1a471))).map Grid.toRows)
private def box27686_8_gram464_run0 : Option (Grid 12) := box27686_8_gram464_run0Rows.map Grid.ofRows
private theorem box27686_8_gram464_run0_eq : (box27686_8_gram462_right.bind (run row27686Orientation.signs 32 0xa087a0847083807387a1a0918091a98187418490981091748193a9839783917380918471874190318490918098109174978384a0984084a58573807387a187a3a073a051a34150414031849354714371437575a154a1a471)) = box27686_8_gram464_run0 := by decide +kernel

private def box27686_8_gram464_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram464_run0.bind (run row27686Orientation.signs 12 0xa087a0847083807387a1a0918091a9818741849098109174))).map Grid.toRows)
private def box27686_8_gram464_run32 : Option (Grid 12) := box27686_8_gram464_run32Rows.map Grid.ofRows
private theorem box27686_8_gram464_run32_eq : (box27686_8_gram464_run0.bind (run row27686Orientation.signs 12 0xa087a0847083807387a1a0918091a9818741849098109174)) = box27686_8_gram464_run32 := by decide +kernel

private theorem box27686_8_gram464_run : box27686_8_gram462_right.bind (run row27686Orientation.signs 44 0xa087a0847083807387a1a0918091a98187418490981091748193a9839783917380918471874190318490918098109174978384a0984084a58573807387a187a3a073a051a34150414031849354714371437575a154a1a471) = box27686_8_gram464_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0xa087a0847083807387a1a0918091a98187418490981091748193a9839783917380918471874190318490918098109174978384a0984084a58573807387a187a3a073a051a34150414031849354714371437575a154a1a471 box27686_8_gram464_run0_eq (box27686_8_gram464_run32_eq)

def box27686_8_gram464 : Tree 12 := .close 44 0xa087a0847083807387a1a0918091a98187418490981091748193a9839783917380918471874190318490918098109174978384a0984084a58573807387a187a3a073a051a34150414031849354714371437575a154a1a471
private theorem box27686_8_gram464_checked : box27686_8_gram464.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram462_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram464_run (by decide +kernel)

def box27686_8_gram462 : Tree 12 := .split 1 0x7031 1 10 (88234466724835) box27686_8_gram463 box27686_8_gram464
private theorem box27686_8_gram462_checked : box27686_8_gram462.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram458_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram462_run box27686_8_gram462_left_eq box27686_8_gram462_right_eq box27686_8_gram463_checked box27686_8_gram464_checked

def box27686_8_gram458 : Tree 12 := .split 0 0x0 1 7 (-88234466724836) box27686_8_gram459 box27686_8_gram462
private theorem box27686_8_gram458_checked : box27686_8_gram458.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram450_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram458_run box27686_8_gram458_left_eq box27686_8_gram458_right_eq box27686_8_gram459_checked box27686_8_gram462_checked

def box27686_8_gram450 : Tree 12 := .split 1 0x75a1 3 7 (36761313329966) box27686_8_gram451 box27686_8_gram458
private theorem box27686_8_gram450_checked : box27686_8_gram450.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram436_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram450_run box27686_8_gram450_left_eq box27686_8_gram450_right_eq box27686_8_gram451_checked box27686_8_gram458_checked

def box27686_8_gram436 : Tree 12 := .split 0 0x0 1 10 (64791291125860) box27686_8_gram437 box27686_8_gram450
theorem box27686_8_gram436_checked : box27686_8_gram436.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram435_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram436_run box27686_8_gram436_left_eq box27686_8_gram436_right_eq box27686_8_gram437_checked box27686_8_gram450_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
