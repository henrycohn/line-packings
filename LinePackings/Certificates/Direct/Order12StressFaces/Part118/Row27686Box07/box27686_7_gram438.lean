module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box07.Bounds

/-! # Gram checks for row 27686 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_7_gram438_run : box27686_7_gram437_left.bind (run row27686Orientation.signs 0 0x0) = box27686_7_gram437_left :=
  run_from_zero row27686Orientation.signs 0 box27686_7_gram437_left

private def box27686_7_gram438_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram437_left 0 0 1 10 (64341176766531) false).map Grid.toRows)
private def box27686_7_gram438_left : Option (Grid 12) := box27686_7_gram438_leftRows.map Grid.ofRows
private theorem box27686_7_gram438_left_eq : splitChild? row27686Orientation.signs box27686_7_gram437_left 0 0 1 10 (64341176766531) false = box27686_7_gram438_left := by decide +kernel

private def box27686_7_gram438_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram437_left 0 0 1 10 (64341176766531) true).map Grid.toRows)
private def box27686_7_gram438_right : Option (Grid 12) := box27686_7_gram438_rightRows.map Grid.ofRows
private theorem box27686_7_gram438_right_eq : splitChild? row27686Orientation.signs box27686_7_gram437_left 0 0 1 10 (64341176766531) true = box27686_7_gram438_right := by decide +kernel

private theorem box27686_7_gram439_run : box27686_7_gram438_left.bind (run row27686Orientation.signs 0 0x0) = box27686_7_gram438_left :=
  run_from_zero row27686Orientation.signs 0 box27686_7_gram438_left

private def box27686_7_gram439_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram438_left 0 0 3 7 (36385210052191) false).map Grid.toRows)
private def box27686_7_gram439_left : Option (Grid 12) := box27686_7_gram439_leftRows.map Grid.ofRows
private theorem box27686_7_gram439_left_eq : splitChild? row27686Orientation.signs box27686_7_gram438_left 0 0 3 7 (36385210052191) false = box27686_7_gram439_left := by decide +kernel

private def box27686_7_gram439_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram438_left 0 0 3 7 (36385210052191) true).map Grid.toRows)
private def box27686_7_gram439_right : Option (Grid 12) := box27686_7_gram439_rightRows.map Grid.ofRows
private theorem box27686_7_gram439_right_eq : splitChild? row27686Orientation.signs box27686_7_gram438_left 0 0 3 7 (36385210052191) true = box27686_7_gram439_right := by decide +kernel

private theorem box27686_7_gram440_run : box27686_7_gram439_left.bind (run row27686Orientation.signs 0 0x0) = box27686_7_gram439_left :=
  run_from_zero row27686Orientation.signs 0 box27686_7_gram439_left

private def box27686_7_gram440_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram439_left 0 0 1 7 (-87828585099818) false).map Grid.toRows)
private def box27686_7_gram440_left : Option (Grid 12) := box27686_7_gram440_leftRows.map Grid.ofRows
private theorem box27686_7_gram440_left_eq : splitChild? row27686Orientation.signs box27686_7_gram439_left 0 0 1 7 (-87828585099818) false = box27686_7_gram440_left := by decide +kernel

private def box27686_7_gram440_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram439_left 0 0 1 7 (-87828585099818) true).map Grid.toRows)
private def box27686_7_gram440_right : Option (Grid 12) := box27686_7_gram440_rightRows.map Grid.ofRows
private theorem box27686_7_gram440_right_eq : splitChild? row27686Orientation.signs box27686_7_gram439_left 0 0 1 7 (-87828585099818) true = box27686_7_gram440_right := by decide +kernel

private def box27686_7_gram441_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram440_left.bind (run row27686Orientation.signs 2 0x84717031))).map Grid.toRows)
private def box27686_7_gram441_run0 : Option (Grid 12) := box27686_7_gram441_run0Rows.map Grid.ofRows
private theorem box27686_7_gram441_run0_eq : (box27686_7_gram440_left.bind (run row27686Orientation.signs 2 0x84717031)) = box27686_7_gram441_run0 := by decide +kernel

private theorem box27686_7_gram441_run : box27686_7_gram440_left.bind (run row27686Orientation.signs 2 0x84717031) = box27686_7_gram441_run0 :=
  box27686_7_gram441_run0_eq

private def box27686_7_gram441_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram441_run0 0 0 1 10 (40853768433245) false).map Grid.toRows)
private def box27686_7_gram441_left : Option (Grid 12) := box27686_7_gram441_leftRows.map Grid.ofRows
private theorem box27686_7_gram441_left_eq : splitChild? row27686Orientation.signs box27686_7_gram441_run0 0 0 1 10 (40853768433245) false = box27686_7_gram441_left := by decide +kernel

private def box27686_7_gram441_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram441_run0 0 0 1 10 (40853768433245) true).map Grid.toRows)
private def box27686_7_gram441_right : Option (Grid 12) := box27686_7_gram441_rightRows.map Grid.ofRows
private theorem box27686_7_gram441_right_eq : splitChild? row27686Orientation.signs box27686_7_gram441_run0 0 0 1 10 (40853768433245) true = box27686_7_gram441_right := by decide +kernel

private def box27686_7_gram442_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram441_left.bind (run row27686Orientation.signs 7 0x84909840983084a7807387a1a471))).map Grid.toRows)
private def box27686_7_gram442_run0 : Option (Grid 12) := box27686_7_gram442_run0Rows.map Grid.ofRows
private theorem box27686_7_gram442_run0_eq : (box27686_7_gram441_left.bind (run row27686Orientation.signs 7 0x84909840983084a7807387a1a471)) = box27686_7_gram442_run0 := by decide +kernel

private theorem box27686_7_gram442_run : box27686_7_gram441_left.bind (run row27686Orientation.signs 7 0x84909840983084a7807387a1a471) = box27686_7_gram442_run0 :=
  box27686_7_gram442_run0_eq

def box27686_7_gram442 : Tree 12 := .close 7 0x84909840983084a7807387a1a471
private theorem box27686_7_gram442_checked : box27686_7_gram442.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram441_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram442_run (by decide +kernel)

private def box27686_7_gram443_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram441_right.bind (run row27686Orientation.signs 10 0x874184909840983084a7807387a187a3a471a371))).map Grid.toRows)
private def box27686_7_gram443_run0 : Option (Grid 12) := box27686_7_gram443_run0Rows.map Grid.ofRows
private theorem box27686_7_gram443_run0_eq : (box27686_7_gram441_right.bind (run row27686Orientation.signs 10 0x874184909840983084a7807387a187a3a471a371)) = box27686_7_gram443_run0 := by decide +kernel

private theorem box27686_7_gram443_run : box27686_7_gram441_right.bind (run row27686Orientation.signs 10 0x874184909840983084a7807387a187a3a471a371) = box27686_7_gram443_run0 :=
  box27686_7_gram443_run0_eq

def box27686_7_gram443 : Tree 12 := .close 10 0x874184909840983084a7807387a187a3a471a371
private theorem box27686_7_gram443_checked : box27686_7_gram443.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram441_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram443_run (by decide +kernel)

def box27686_7_gram441 : Tree 12 := .split 2 0x84717031 1 10 (40853768433245) box27686_7_gram442 box27686_7_gram443
private theorem box27686_7_gram441_checked : box27686_7_gram441.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram440_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram441_run box27686_7_gram441_left_eq box27686_7_gram441_right_eq box27686_7_gram442_checked box27686_7_gram443_checked

private def box27686_7_gram444_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram440_right.bind (run row27686Orientation.signs 11 0x9174978397419180984084a7807387a1a47184717031))).map Grid.toRows)
private def box27686_7_gram444_run0 : Option (Grid 12) := box27686_7_gram444_run0Rows.map Grid.ofRows
private theorem box27686_7_gram444_run0_eq : (box27686_7_gram440_right.bind (run row27686Orientation.signs 11 0x9174978397419180984084a7807387a1a47184717031)) = box27686_7_gram444_run0 := by decide +kernel

private theorem box27686_7_gram444_run : box27686_7_gram440_right.bind (run row27686Orientation.signs 11 0x9174978397419180984084a7807387a1a47184717031) = box27686_7_gram444_run0 :=
  box27686_7_gram444_run0_eq

def box27686_7_gram444 : Tree 12 := .close 11 0x9174978397419180984084a7807387a1a47184717031
private theorem box27686_7_gram444_checked : box27686_7_gram444.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram440_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram444_run (by decide +kernel)

def box27686_7_gram440 : Tree 12 := .split 0 0x0 1 7 (-87828585099818) box27686_7_gram441 box27686_7_gram444
private theorem box27686_7_gram440_checked : box27686_7_gram440.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram439_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram440_run box27686_7_gram440_left_eq box27686_7_gram440_right_eq box27686_7_gram441_checked box27686_7_gram444_checked

private theorem box27686_7_gram445_run : box27686_7_gram439_right.bind (run row27686Orientation.signs 0 0x0) = box27686_7_gram439_right :=
  run_from_zero row27686Orientation.signs 0 box27686_7_gram439_right

private def box27686_7_gram445_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram439_right 0 0 1 7 (-87828585099818) false).map Grid.toRows)
private def box27686_7_gram445_left : Option (Grid 12) := box27686_7_gram445_leftRows.map Grid.ofRows
private theorem box27686_7_gram445_left_eq : splitChild? row27686Orientation.signs box27686_7_gram439_right 0 0 1 7 (-87828585099818) false = box27686_7_gram445_left := by decide +kernel

private def box27686_7_gram445_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram439_right 0 0 1 7 (-87828585099818) true).map Grid.toRows)
private def box27686_7_gram445_right : Option (Grid 12) := box27686_7_gram445_rightRows.map Grid.ofRows
private theorem box27686_7_gram445_right_eq : splitChild? row27686Orientation.signs box27686_7_gram439_right 0 0 1 7 (-87828585099818) true = box27686_7_gram445_right := by decide +kernel

private def box27686_7_gram446_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram445_left.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_7_gram446_run0 : Option (Grid 12) := box27686_7_gram446_run0Rows.map Grid.ofRows
private theorem box27686_7_gram446_run0_eq : (box27686_7_gram445_left.bind (run row27686Orientation.signs 1 0x7031)) = box27686_7_gram446_run0 := by decide +kernel

private theorem box27686_7_gram446_run : box27686_7_gram445_left.bind (run row27686Orientation.signs 1 0x7031) = box27686_7_gram446_run0 :=
  box27686_7_gram446_run0_eq

private def box27686_7_gram446_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram446_run0 0 0 1 10 (40853768433245) false).map Grid.toRows)
private def box27686_7_gram446_left : Option (Grid 12) := box27686_7_gram446_leftRows.map Grid.ofRows
private theorem box27686_7_gram446_left_eq : splitChild? row27686Orientation.signs box27686_7_gram446_run0 0 0 1 10 (40853768433245) false = box27686_7_gram446_left := by decide +kernel

private def box27686_7_gram446_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram446_run0 0 0 1 10 (40853768433245) true).map Grid.toRows)
private def box27686_7_gram446_right : Option (Grid 12) := box27686_7_gram446_rightRows.map Grid.ofRows
private theorem box27686_7_gram446_right_eq : splitChild? row27686Orientation.signs box27686_7_gram446_run0 0 0 1 10 (40853768433245) true = box27686_7_gram446_right := by decide +kernel

private def box27686_7_gram447_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram446_left.bind (run row27686Orientation.signs 7 0x84909840983084a7807387a1a471))).map Grid.toRows)
private def box27686_7_gram447_run0 : Option (Grid 12) := box27686_7_gram447_run0Rows.map Grid.ofRows
private theorem box27686_7_gram447_run0_eq : (box27686_7_gram446_left.bind (run row27686Orientation.signs 7 0x84909840983084a7807387a1a471)) = box27686_7_gram447_run0 := by decide +kernel

private theorem box27686_7_gram447_run : box27686_7_gram446_left.bind (run row27686Orientation.signs 7 0x84909840983084a7807387a1a471) = box27686_7_gram447_run0 :=
  box27686_7_gram447_run0_eq

def box27686_7_gram447 : Tree 12 := .close 7 0x84909840983084a7807387a1a471
private theorem box27686_7_gram447_checked : box27686_7_gram447.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram446_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram447_run (by decide +kernel)

private def box27686_7_gram448_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram446_right.bind (run row27686Orientation.signs 3 0x435154a1a471))).map Grid.toRows)
private def box27686_7_gram448_run0 : Option (Grid 12) := box27686_7_gram448_run0Rows.map Grid.ofRows
private theorem box27686_7_gram448_run0_eq : (box27686_7_gram446_right.bind (run row27686Orientation.signs 3 0x435154a1a471)) = box27686_7_gram448_run0 := by decide +kernel

private theorem box27686_7_gram448_run : box27686_7_gram446_right.bind (run row27686Orientation.signs 3 0x435154a1a471) = box27686_7_gram448_run0 :=
  box27686_7_gram448_run0_eq

private def box27686_7_gram448_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram448_run0 0 0 3 7 (48448096960337) false).map Grid.toRows)
private def box27686_7_gram448_left : Option (Grid 12) := box27686_7_gram448_leftRows.map Grid.ofRows
private theorem box27686_7_gram448_left_eq : splitChild? row27686Orientation.signs box27686_7_gram448_run0 0 0 3 7 (48448096960337) false = box27686_7_gram448_left := by decide +kernel

private def box27686_7_gram448_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram448_run0 0 0 3 7 (48448096960337) true).map Grid.toRows)
private def box27686_7_gram448_right : Option (Grid 12) := box27686_7_gram448_rightRows.map Grid.ofRows
private theorem box27686_7_gram448_right_eq : splitChild? row27686Orientation.signs box27686_7_gram448_run0 0 0 3 7 (48448096960337) true = box27686_7_gram448_right := by decide +kernel

private def box27686_7_gram449_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram448_left.bind (run row27686Orientation.signs 14 0x84a084909840983084a7a073807387a1a341403187a3a37143717031))).map Grid.toRows)
private def box27686_7_gram449_run0 : Option (Grid 12) := box27686_7_gram449_run0Rows.map Grid.ofRows
private theorem box27686_7_gram449_run0_eq : (box27686_7_gram448_left.bind (run row27686Orientation.signs 14 0x84a084909840983084a7a073807387a1a341403187a3a37143717031)) = box27686_7_gram449_run0 := by decide +kernel

private theorem box27686_7_gram449_run : box27686_7_gram448_left.bind (run row27686Orientation.signs 14 0x84a084909840983084a7a073807387a1a341403187a3a37143717031) = box27686_7_gram449_run0 :=
  box27686_7_gram449_run0_eq

def box27686_7_gram449 : Tree 12 := .close 14 0x84a084909840983084a7a073807387a1a341403187a3a37143717031
private theorem box27686_7_gram449_checked : box27686_7_gram449.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram448_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram449_run (by decide +kernel)

private def box27686_7_gram450_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram448_right.bind (run row27686Orientation.signs 17 0xa980a9409840a983a0838473a073807387a1a941a341403187a38493a37143717031))).map Grid.toRows)
private def box27686_7_gram450_run0 : Option (Grid 12) := box27686_7_gram450_run0Rows.map Grid.ofRows
private theorem box27686_7_gram450_run0_eq : (box27686_7_gram448_right.bind (run row27686Orientation.signs 17 0xa980a9409840a983a0838473a073807387a1a941a341403187a38493a37143717031)) = box27686_7_gram450_run0 := by decide +kernel

private theorem box27686_7_gram450_run : box27686_7_gram448_right.bind (run row27686Orientation.signs 17 0xa980a9409840a983a0838473a073807387a1a941a341403187a38493a37143717031) = box27686_7_gram450_run0 :=
  box27686_7_gram450_run0_eq

def box27686_7_gram450 : Tree 12 := .close 17 0xa980a9409840a983a0838473a073807387a1a941a341403187a38493a37143717031
private theorem box27686_7_gram450_checked : box27686_7_gram450.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram448_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram450_run (by decide +kernel)

def box27686_7_gram448 : Tree 12 := .split 3 0x435154a1a471 3 7 (48448096960337) box27686_7_gram449 box27686_7_gram450
private theorem box27686_7_gram448_checked : box27686_7_gram448.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram446_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram448_run box27686_7_gram448_left_eq box27686_7_gram448_right_eq box27686_7_gram449_checked box27686_7_gram450_checked

def box27686_7_gram446 : Tree 12 := .split 1 0x7031 1 10 (40853768433245) box27686_7_gram447 box27686_7_gram448
private theorem box27686_7_gram446_checked : box27686_7_gram446.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram445_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram446_run box27686_7_gram446_left_eq box27686_7_gram446_right_eq box27686_7_gram447_checked box27686_7_gram448_checked

private def box27686_7_gram451_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram445_right.bind (run row27686Orientation.signs 9 0x81748490984084a7807387a1a47184717031))).map Grid.toRows)
private def box27686_7_gram451_run0 : Option (Grid 12) := box27686_7_gram451_run0Rows.map Grid.ofRows
private theorem box27686_7_gram451_run0_eq : (box27686_7_gram445_right.bind (run row27686Orientation.signs 9 0x81748490984084a7807387a1a47184717031)) = box27686_7_gram451_run0 := by decide +kernel

private theorem box27686_7_gram451_run : box27686_7_gram445_right.bind (run row27686Orientation.signs 9 0x81748490984084a7807387a1a47184717031) = box27686_7_gram451_run0 :=
  box27686_7_gram451_run0_eq

def box27686_7_gram451 : Tree 12 := .close 9 0x81748490984084a7807387a1a47184717031
private theorem box27686_7_gram451_checked : box27686_7_gram451.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram445_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram451_run (by decide +kernel)

def box27686_7_gram445 : Tree 12 := .split 0 0x0 1 7 (-87828585099818) box27686_7_gram446 box27686_7_gram451
private theorem box27686_7_gram445_checked : box27686_7_gram445.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram439_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram445_run box27686_7_gram445_left_eq box27686_7_gram445_right_eq box27686_7_gram446_checked box27686_7_gram451_checked

def box27686_7_gram439 : Tree 12 := .split 0 0x0 3 7 (36385210052191) box27686_7_gram440 box27686_7_gram445
private theorem box27686_7_gram439_checked : box27686_7_gram439.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram438_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram439_run box27686_7_gram439_left_eq box27686_7_gram439_right_eq box27686_7_gram440_checked box27686_7_gram445_checked

private def box27686_7_gram452_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram438_right.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box27686_7_gram452_run0 : Option (Grid 12) := box27686_7_gram452_run0Rows.map Grid.ofRows
private theorem box27686_7_gram452_run0_eq : (box27686_7_gram438_right.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_7_gram452_run0 := by decide +kernel

private theorem box27686_7_gram452_run : box27686_7_gram438_right.bind (run row27686Orientation.signs 1 0x75a1) = box27686_7_gram452_run0 :=
  box27686_7_gram452_run0_eq

private def box27686_7_gram452_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram452_run0 0 0 3 7 (36385210052191) false).map Grid.toRows)
private def box27686_7_gram452_left : Option (Grid 12) := box27686_7_gram452_leftRows.map Grid.ofRows
private theorem box27686_7_gram452_left_eq : splitChild? row27686Orientation.signs box27686_7_gram452_run0 0 0 3 7 (36385210052191) false = box27686_7_gram452_left := by decide +kernel

private def box27686_7_gram452_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram452_run0 0 0 3 7 (36385210052191) true).map Grid.toRows)
private def box27686_7_gram452_right : Option (Grid 12) := box27686_7_gram452_rightRows.map Grid.ofRows
private theorem box27686_7_gram452_right_eq : splitChild? row27686Orientation.signs box27686_7_gram452_run0 0 0 3 7 (36385210052191) true = box27686_7_gram452_right := by decide +kernel

private theorem box27686_7_gram453_run : box27686_7_gram452_left.bind (run row27686Orientation.signs 0 0x0) = box27686_7_gram452_left :=
  run_from_zero row27686Orientation.signs 0 box27686_7_gram452_left

private def box27686_7_gram453_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram452_left 0 0 1 7 (-87828585099818) false).map Grid.toRows)
private def box27686_7_gram453_left : Option (Grid 12) := box27686_7_gram453_leftRows.map Grid.ofRows
private theorem box27686_7_gram453_left_eq : splitChild? row27686Orientation.signs box27686_7_gram452_left 0 0 1 7 (-87828585099818) false = box27686_7_gram453_left := by decide +kernel

private def box27686_7_gram453_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram452_left 0 0 1 7 (-87828585099818) true).map Grid.toRows)
private def box27686_7_gram453_right : Option (Grid 12) := box27686_7_gram453_rightRows.map Grid.ofRows
private theorem box27686_7_gram453_right_eq : splitChild? row27686Orientation.signs box27686_7_gram452_left 0 0 1 7 (-87828585099818) true = box27686_7_gram453_right := by decide +kernel

private def box27686_7_gram454_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram453_left.bind (run row27686Orientation.signs 7 0x849343714351a4715471a3717031))).map Grid.toRows)
private def box27686_7_gram454_run0 : Option (Grid 12) := box27686_7_gram454_run0Rows.map Grid.ofRows
private theorem box27686_7_gram454_run0_eq : (box27686_7_gram453_left.bind (run row27686Orientation.signs 7 0x849343714351a4715471a3717031)) = box27686_7_gram454_run0 := by decide +kernel

private theorem box27686_7_gram454_run : box27686_7_gram453_left.bind (run row27686Orientation.signs 7 0x849343714351a4715471a3717031) = box27686_7_gram454_run0 :=
  box27686_7_gram454_run0_eq

private def box27686_7_gram454_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram454_run0 0 0 1 10 (87828585099816) false).map Grid.toRows)
private def box27686_7_gram454_left : Option (Grid 12) := box27686_7_gram454_leftRows.map Grid.ofRows
private theorem box27686_7_gram454_left_eq : splitChild? row27686Orientation.signs box27686_7_gram454_run0 0 0 1 10 (87828585099816) false = box27686_7_gram454_left := by decide +kernel

private def box27686_7_gram454_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram454_run0 0 0 1 10 (87828585099816) true).map Grid.toRows)
private def box27686_7_gram454_right : Option (Grid 12) := box27686_7_gram454_rightRows.map Grid.ofRows
private theorem box27686_7_gram454_right_eq : splitChild? row27686Orientation.signs box27686_7_gram454_run0 0 0 1 10 (87828585099816) true = box27686_7_gram454_right := by decide +kernel

private def box27686_7_gram455_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram454_left.bind (run row27686Orientation.signs 8 0x87418490984084a7807387a187a3a371))).map Grid.toRows)
private def box27686_7_gram455_run0 : Option (Grid 12) := box27686_7_gram455_run0Rows.map Grid.ofRows
private theorem box27686_7_gram455_run0_eq : (box27686_7_gram454_left.bind (run row27686Orientation.signs 8 0x87418490984084a7807387a187a3a371)) = box27686_7_gram455_run0 := by decide +kernel

private theorem box27686_7_gram455_run : box27686_7_gram454_left.bind (run row27686Orientation.signs 8 0x87418490984084a7807387a187a3a371) = box27686_7_gram455_run0 :=
  box27686_7_gram455_run0_eq

def box27686_7_gram455 : Tree 12 := .close 8 0x87418490984084a7807387a187a3a371
private theorem box27686_7_gram455_checked : box27686_7_gram455.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram454_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram455_run (by decide +kernel)

private def box27686_7_gram456_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram454_right.bind (run row27686Orientation.signs 13 0x981091749783984084a58573807387a187a375a154a1a471a341))).map Grid.toRows)
private def box27686_7_gram456_run0 : Option (Grid 12) := box27686_7_gram456_run0Rows.map Grid.ofRows
private theorem box27686_7_gram456_run0_eq : (box27686_7_gram454_right.bind (run row27686Orientation.signs 13 0x981091749783984084a58573807387a187a375a154a1a471a341)) = box27686_7_gram456_run0 := by decide +kernel

private theorem box27686_7_gram456_run : box27686_7_gram454_right.bind (run row27686Orientation.signs 13 0x981091749783984084a58573807387a187a375a154a1a471a341) = box27686_7_gram456_run0 :=
  box27686_7_gram456_run0_eq

def box27686_7_gram456 : Tree 12 := .close 13 0x981091749783984084a58573807387a187a375a154a1a471a341
private theorem box27686_7_gram456_checked : box27686_7_gram456.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram454_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram456_run (by decide +kernel)

def box27686_7_gram454 : Tree 12 := .split 7 0x849343714351a4715471a3717031 1 10 (87828585099816) box27686_7_gram455 box27686_7_gram456
private theorem box27686_7_gram454_checked : box27686_7_gram454.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram453_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram454_run box27686_7_gram454_left_eq box27686_7_gram454_right_eq box27686_7_gram455_checked box27686_7_gram456_checked

private def box27686_7_gram457_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram453_right.bind (run row27686Orientation.signs 2 0x84717031))).map Grid.toRows)
private def box27686_7_gram457_run0 : Option (Grid 12) := box27686_7_gram457_run0Rows.map Grid.ofRows
private theorem box27686_7_gram457_run0_eq : (box27686_7_gram453_right.bind (run row27686Orientation.signs 2 0x84717031)) = box27686_7_gram457_run0 := by decide +kernel

private theorem box27686_7_gram457_run : box27686_7_gram453_right.bind (run row27686Orientation.signs 2 0x84717031) = box27686_7_gram457_run0 :=
  box27686_7_gram457_run0_eq

private def box27686_7_gram457_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram457_run0 0 0 1 10 (87828585099816) false).map Grid.toRows)
private def box27686_7_gram457_left : Option (Grid 12) := box27686_7_gram457_leftRows.map Grid.ofRows
private theorem box27686_7_gram457_left_eq : splitChild? row27686Orientation.signs box27686_7_gram457_run0 0 0 1 10 (87828585099816) false = box27686_7_gram457_left := by decide +kernel

private def box27686_7_gram457_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram457_run0 0 0 1 10 (87828585099816) true).map Grid.toRows)
private def box27686_7_gram457_right : Option (Grid 12) := box27686_7_gram457_rightRows.map Grid.ofRows
private theorem box27686_7_gram457_right_eq : splitChild? row27686Orientation.signs box27686_7_gram457_run0 0 0 1 10 (87828585099816) true = box27686_7_gram457_right := by decide +kernel

private def box27686_7_gram458_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram457_left.bind (run row27686Orientation.signs 14 0x9810809491749783807387a184719840983084a78173807387a1a471))).map Grid.toRows)
private def box27686_7_gram458_run0 : Option (Grid 12) := box27686_7_gram458_run0Rows.map Grid.ofRows
private theorem box27686_7_gram458_run0_eq : (box27686_7_gram457_left.bind (run row27686Orientation.signs 14 0x9810809491749783807387a184719840983084a78173807387a1a471)) = box27686_7_gram458_run0 := by decide +kernel

private theorem box27686_7_gram458_run : box27686_7_gram457_left.bind (run row27686Orientation.signs 14 0x9810809491749783807387a184719840983084a78173807387a1a471) = box27686_7_gram458_run0 :=
  box27686_7_gram458_run0_eq

def box27686_7_gram458 : Tree 12 := .close 14 0x9810809491749783807387a184719840983084a78173807387a1a471
private theorem box27686_7_gram458_checked : box27686_7_gram458.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram457_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram458_run (by decide +kernel)

private def box27686_7_gram459_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram457_right.bind (run row27686Orientation.signs 32 0x52b6b573b2735273b75375a1b781537187418490819032709810b398b198b79471949174b193819397839083708398739173807387a18471973140318130b39880919810917497839173807387a1981091749783817387a19840983084a5849385738173807387a1547153714371437587a375a154a1a471a371))).map Grid.toRows)
private def box27686_7_gram459_run0 : Option (Grid 12) := box27686_7_gram459_run0Rows.map Grid.ofRows
private theorem box27686_7_gram459_run0_eq : (box27686_7_gram457_right.bind (run row27686Orientation.signs 32 0x52b6b573b2735273b75375a1b781537187418490819032709810b398b198b79471949174b193819397839083708398739173807387a18471973140318130b39880919810917497839173807387a1981091749783817387a19840983084a5849385738173807387a1547153714371437587a375a154a1a471a371)) = box27686_7_gram459_run0 := by decide +kernel

private def box27686_7_gram459_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram459_run0.bind (run row27686Orientation.signs 29 0x52b6b573b2735273b75375a1b781537187418490819032709810b398b198b79471949174b193819397839083708398739173807387a184719731))).map Grid.toRows)
private def box27686_7_gram459_run32 : Option (Grid 12) := box27686_7_gram459_run32Rows.map Grid.ofRows
private theorem box27686_7_gram459_run32_eq : (box27686_7_gram459_run0.bind (run row27686Orientation.signs 29 0x52b6b573b2735273b75375a1b781537187418490819032709810b398b198b79471949174b193819397839083708398739173807387a184719731)) = box27686_7_gram459_run32 := by decide +kernel

private theorem box27686_7_gram459_run : box27686_7_gram457_right.bind (run row27686Orientation.signs 61 0x52b6b573b2735273b75375a1b781537187418490819032709810b398b198b79471949174b193819397839083708398739173807387a18471973140318130b39880919810917497839173807387a1981091749783817387a19840983084a5849385738173807387a1547153714371437587a375a154a1a471a371) = box27686_7_gram459_run32 :=
  run_from_eq row27686Orientation.signs 32 29 0x52b6b573b2735273b75375a1b781537187418490819032709810b398b198b79471949174b193819397839083708398739173807387a18471973140318130b39880919810917497839173807387a1981091749783817387a19840983084a5849385738173807387a1547153714371437587a375a154a1a471a371 box27686_7_gram459_run0_eq (box27686_7_gram459_run32_eq)

def box27686_7_gram459 : Tree 12 := .close 61 0x52b6b573b2735273b75375a1b781537187418490819032709810b398b198b79471949174b193819397839083708398739173807387a18471973140318130b39880919810917497839173807387a1981091749783817387a19840983084a5849385738173807387a1547153714371437587a375a154a1a471a371
private theorem box27686_7_gram459_checked : box27686_7_gram459.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram457_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram459_run (by decide +kernel)

def box27686_7_gram457 : Tree 12 := .split 2 0x84717031 1 10 (87828585099816) box27686_7_gram458 box27686_7_gram459
private theorem box27686_7_gram457_checked : box27686_7_gram457.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram453_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram457_run box27686_7_gram457_left_eq box27686_7_gram457_right_eq box27686_7_gram458_checked box27686_7_gram459_checked

def box27686_7_gram453 : Tree 12 := .split 0 0x0 1 7 (-87828585099818) box27686_7_gram454 box27686_7_gram457
private theorem box27686_7_gram453_checked : box27686_7_gram453.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram452_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram453_run box27686_7_gram453_left_eq box27686_7_gram453_right_eq box27686_7_gram454_checked box27686_7_gram457_checked

private theorem box27686_7_gram460_run : box27686_7_gram452_right.bind (run row27686Orientation.signs 0 0x0) = box27686_7_gram452_right :=
  run_from_zero row27686Orientation.signs 0 box27686_7_gram452_right

private def box27686_7_gram460_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram452_right 0 0 1 7 (-87828585099818) false).map Grid.toRows)
private def box27686_7_gram460_left : Option (Grid 12) := box27686_7_gram460_leftRows.map Grid.ofRows
private theorem box27686_7_gram460_left_eq : splitChild? row27686Orientation.signs box27686_7_gram452_right 0 0 1 7 (-87828585099818) false = box27686_7_gram460_left := by decide +kernel

private def box27686_7_gram460_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram452_right 0 0 1 7 (-87828585099818) true).map Grid.toRows)
private def box27686_7_gram460_right : Option (Grid 12) := box27686_7_gram460_rightRows.map Grid.ofRows
private theorem box27686_7_gram460_right_eq : splitChild? row27686Orientation.signs box27686_7_gram452_right 0 0 1 7 (-87828585099818) true = box27686_7_gram460_right := by decide +kernel

private def box27686_7_gram461_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram460_left.bind (run row27686Orientation.signs 11 0x9740974191405041403143714351a941a47154717031))).map Grid.toRows)
private def box27686_7_gram461_run0 : Option (Grid 12) := box27686_7_gram461_run0Rows.map Grid.ofRows
private theorem box27686_7_gram461_run0_eq : (box27686_7_gram460_left.bind (run row27686Orientation.signs 11 0x9740974191405041403143714351a941a47154717031)) = box27686_7_gram461_run0 := by decide +kernel

private theorem box27686_7_gram461_run : box27686_7_gram460_left.bind (run row27686Orientation.signs 11 0x9740974191405041403143714351a941a47154717031) = box27686_7_gram461_run0 :=
  box27686_7_gram461_run0_eq

private def box27686_7_gram461_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram461_run0 0 0 1 10 (87828585099816) false).map Grid.toRows)
private def box27686_7_gram461_left : Option (Grid 12) := box27686_7_gram461_leftRows.map Grid.ofRows
private theorem box27686_7_gram461_left_eq : splitChild? row27686Orientation.signs box27686_7_gram461_run0 0 0 1 10 (87828585099816) false = box27686_7_gram461_left := by decide +kernel

private def box27686_7_gram461_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram461_run0 0 0 1 10 (87828585099816) true).map Grid.toRows)
private def box27686_7_gram461_right : Option (Grid 12) := box27686_7_gram461_rightRows.map Grid.ofRows
private theorem box27686_7_gram461_right_eq : splitChild? row27686Orientation.signs box27686_7_gram461_run0 0 0 1 10 (87828585099816) true = box27686_7_gram461_right := by decide +kernel

private def box27686_7_gram462_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram461_left.bind (run row27686Orientation.signs 18 0x981090a891a49174a9839783a083a073807387a19871a341a94087a3a073a471a051a341))).map Grid.toRows)
private def box27686_7_gram462_run0 : Option (Grid 12) := box27686_7_gram462_run0Rows.map Grid.ofRows
private theorem box27686_7_gram462_run0_eq : (box27686_7_gram461_left.bind (run row27686Orientation.signs 18 0x981090a891a49174a9839783a083a073807387a19871a341a94087a3a073a471a051a341)) = box27686_7_gram462_run0 := by decide +kernel

private theorem box27686_7_gram462_run : box27686_7_gram461_left.bind (run row27686Orientation.signs 18 0x981090a891a49174a9839783a083a073807387a19871a341a94087a3a073a471a051a341) = box27686_7_gram462_run0 :=
  box27686_7_gram462_run0_eq

def box27686_7_gram462 : Tree 12 := .close 18 0x981090a891a49174a9839783a083a073807387a19871a341a94087a3a073a471a051a341
private theorem box27686_7_gram462_checked : box27686_7_gram462.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram461_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram462_run (by decide +kernel)

private def box27686_7_gram463_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram461_right.bind (run row27686Orientation.signs 18 0x874184a0a4908490819084a591748493a98397838573807387a19871a05187a3a341a041))).map Grid.toRows)
private def box27686_7_gram463_run0 : Option (Grid 12) := box27686_7_gram463_run0Rows.map Grid.ofRows
private theorem box27686_7_gram463_run0_eq : (box27686_7_gram461_right.bind (run row27686Orientation.signs 18 0x874184a0a4908490819084a591748493a98397838573807387a19871a05187a3a341a041)) = box27686_7_gram463_run0 := by decide +kernel

private theorem box27686_7_gram463_run : box27686_7_gram461_right.bind (run row27686Orientation.signs 18 0x874184a0a4908490819084a591748493a98397838573807387a19871a05187a3a341a041) = box27686_7_gram463_run0 :=
  box27686_7_gram463_run0_eq

def box27686_7_gram463 : Tree 12 := .close 18 0x874184a0a4908490819084a591748493a98397838573807387a19871a05187a3a341a041
private theorem box27686_7_gram463_checked : box27686_7_gram463.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram461_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram463_run (by decide +kernel)

def box27686_7_gram461 : Tree 12 := .split 11 0x9740974191405041403143714351a941a47154717031 1 10 (87828585099816) box27686_7_gram462 box27686_7_gram463
private theorem box27686_7_gram461_checked : box27686_7_gram461.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram460_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram461_run box27686_7_gram461_left_eq box27686_7_gram461_right_eq box27686_7_gram462_checked box27686_7_gram463_checked

private def box27686_7_gram464_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram460_right.bind (run row27686Orientation.signs 2 0x84717031))).map Grid.toRows)
private def box27686_7_gram464_run0 : Option (Grid 12) := box27686_7_gram464_run0Rows.map Grid.ofRows
private theorem box27686_7_gram464_run0_eq : (box27686_7_gram460_right.bind (run row27686Orientation.signs 2 0x84717031)) = box27686_7_gram464_run0 := by decide +kernel

private theorem box27686_7_gram464_run : box27686_7_gram460_right.bind (run row27686Orientation.signs 2 0x84717031) = box27686_7_gram464_run0 :=
  box27686_7_gram464_run0_eq

private def box27686_7_gram464_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram464_run0 0 0 1 10 (87828585099816) false).map Grid.toRows)
private def box27686_7_gram464_left : Option (Grid 12) := box27686_7_gram464_leftRows.map Grid.ofRows
private theorem box27686_7_gram464_left_eq : splitChild? row27686Orientation.signs box27686_7_gram464_run0 0 0 1 10 (87828585099816) false = box27686_7_gram464_left := by decide +kernel

private def box27686_7_gram464_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram464_run0 0 0 1 10 (87828585099816) true).map Grid.toRows)
private def box27686_7_gram464_right : Option (Grid 12) := box27686_7_gram464_rightRows.map Grid.ofRows
private theorem box27686_7_gram464_right_eq : splitChild? row27686Orientation.signs box27686_7_gram464_run0 0 0 1 10 (87828585099816) true = box27686_7_gram464_right := by decide +kernel

private def box27686_7_gram465_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram464_left.bind (run row27686Orientation.signs 8 0x917497839180984084a7807387a1a471))).map Grid.toRows)
private def box27686_7_gram465_run0 : Option (Grid 12) := box27686_7_gram465_run0Rows.map Grid.ofRows
private theorem box27686_7_gram465_run0_eq : (box27686_7_gram464_left.bind (run row27686Orientation.signs 8 0x917497839180984084a7807387a1a471)) = box27686_7_gram465_run0 := by decide +kernel

private theorem box27686_7_gram465_run : box27686_7_gram464_left.bind (run row27686Orientation.signs 8 0x917497839180984084a7807387a1a471) = box27686_7_gram465_run0 :=
  box27686_7_gram465_run0_eq

def box27686_7_gram465 : Tree 12 := .close 8 0x917497839180984084a7807387a1a471
private theorem box27686_7_gram465_checked : box27686_7_gram465.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram464_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram465_run (by decide +kernel)

private def box27686_7_gram466_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram464_right.bind (run row27686Orientation.signs 28 0x817487a1849081939173807387a1809181909180981091749783984084a58573807387a187a3a3414031849354714371437575a154a1a471))).map Grid.toRows)
private def box27686_7_gram466_run0 : Option (Grid 12) := box27686_7_gram466_run0Rows.map Grid.ofRows
private theorem box27686_7_gram466_run0_eq : (box27686_7_gram464_right.bind (run row27686Orientation.signs 28 0x817487a1849081939173807387a1809181909180981091749783984084a58573807387a187a3a3414031849354714371437575a154a1a471)) = box27686_7_gram466_run0 := by decide +kernel

private theorem box27686_7_gram466_run : box27686_7_gram464_right.bind (run row27686Orientation.signs 28 0x817487a1849081939173807387a1809181909180981091749783984084a58573807387a187a3a3414031849354714371437575a154a1a471) = box27686_7_gram466_run0 :=
  box27686_7_gram466_run0_eq

def box27686_7_gram466 : Tree 12 := .close 28 0x817487a1849081939173807387a1809181909180981091749783984084a58573807387a187a3a3414031849354714371437575a154a1a471
private theorem box27686_7_gram466_checked : box27686_7_gram466.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram464_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram466_run (by decide +kernel)

def box27686_7_gram464 : Tree 12 := .split 2 0x84717031 1 10 (87828585099816) box27686_7_gram465 box27686_7_gram466
private theorem box27686_7_gram464_checked : box27686_7_gram464.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram460_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram464_run box27686_7_gram464_left_eq box27686_7_gram464_right_eq box27686_7_gram465_checked box27686_7_gram466_checked

def box27686_7_gram460 : Tree 12 := .split 0 0x0 1 7 (-87828585099818) box27686_7_gram461 box27686_7_gram464
private theorem box27686_7_gram460_checked : box27686_7_gram460.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram452_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram460_run box27686_7_gram460_left_eq box27686_7_gram460_right_eq box27686_7_gram461_checked box27686_7_gram464_checked

def box27686_7_gram452 : Tree 12 := .split 1 0x75a1 3 7 (36385210052191) box27686_7_gram453 box27686_7_gram460
private theorem box27686_7_gram452_checked : box27686_7_gram452.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram438_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram452_run box27686_7_gram452_left_eq box27686_7_gram452_right_eq box27686_7_gram453_checked box27686_7_gram460_checked

def box27686_7_gram438 : Tree 12 := .split 0 0x0 1 10 (64341176766531) box27686_7_gram439 box27686_7_gram452
theorem box27686_7_gram438_checked : box27686_7_gram438.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram437_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram438_run box27686_7_gram438_left_eq box27686_7_gram438_right_eq box27686_7_gram439_checked box27686_7_gram452_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
