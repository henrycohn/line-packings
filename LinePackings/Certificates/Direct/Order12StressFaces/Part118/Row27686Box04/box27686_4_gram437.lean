module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box04.Bounds

/-! # Gram checks for row 27686 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_4_gram437_run : box27686_4_gram436_left.bind (run row27686Orientation.signs 0 0x0) = box27686_4_gram436_left :=
  run_from_zero row27686Orientation.signs 0 box27686_4_gram436_left

private def box27686_4_gram437_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram436_left 0 0 1 10 (62993015669375) false).map Grid.toRows)
private def box27686_4_gram437_left : Option (Grid 12) := box27686_4_gram437_leftRows.map Grid.ofRows
private theorem box27686_4_gram437_left_eq : splitChild? row27686Orientation.signs box27686_4_gram436_left 0 0 1 10 (62993015669375) false = box27686_4_gram437_left := by decide +kernel

private def box27686_4_gram437_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram436_left 0 0 1 10 (62993015669375) true).map Grid.toRows)
private def box27686_4_gram437_right : Option (Grid 12) := box27686_4_gram437_rightRows.map Grid.ofRows
private theorem box27686_4_gram437_right_eq : splitChild? row27686Orientation.signs box27686_4_gram436_left 0 0 1 10 (62993015669375) true = box27686_4_gram437_right := by decide +kernel

private theorem box27686_4_gram438_run : box27686_4_gram437_left.bind (run row27686Orientation.signs 0 0x0) = box27686_4_gram437_left :=
  run_from_zero row27686Orientation.signs 0 box27686_4_gram437_left

private def box27686_4_gram438_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram437_left 0 0 3 7 (83676461988377) false).map Grid.toRows)
private def box27686_4_gram438_left : Option (Grid 12) := box27686_4_gram438_leftRows.map Grid.ofRows
private theorem box27686_4_gram438_left_eq : splitChild? row27686Orientation.signs box27686_4_gram437_left 0 0 3 7 (83676461988377) false = box27686_4_gram438_left := by decide +kernel

private def box27686_4_gram438_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram437_left 0 0 3 7 (83676461988377) true).map Grid.toRows)
private def box27686_4_gram438_right : Option (Grid 12) := box27686_4_gram438_rightRows.map Grid.ofRows
private theorem box27686_4_gram438_right_eq : splitChild? row27686Orientation.signs box27686_4_gram437_left 0 0 3 7 (83676461988377) true = box27686_4_gram438_right := by decide +kernel

private theorem box27686_4_gram439_run : box27686_4_gram438_left.bind (run row27686Orientation.signs 0 0x0) = box27686_4_gram438_left :=
  run_from_zero row27686Orientation.signs 0 box27686_4_gram438_left

private def box27686_4_gram439_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram438_left 0 0 1 7 (-86612758542121) false).map Grid.toRows)
private def box27686_4_gram439_left : Option (Grid 12) := box27686_4_gram439_leftRows.map Grid.ofRows
private theorem box27686_4_gram439_left_eq : splitChild? row27686Orientation.signs box27686_4_gram438_left 0 0 1 7 (-86612758542121) false = box27686_4_gram439_left := by decide +kernel

private def box27686_4_gram439_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram438_left 0 0 1 7 (-86612758542121) true).map Grid.toRows)
private def box27686_4_gram439_right : Option (Grid 12) := box27686_4_gram439_rightRows.map Grid.ofRows
private theorem box27686_4_gram439_right_eq : splitChild? row27686Orientation.signs box27686_4_gram438_left 0 0 1 7 (-86612758542121) true = box27686_4_gram439_right := by decide +kernel

private def box27686_4_gram440_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram439_left.bind (run row27686Orientation.signs 5 0x32102130327197317031))).map Grid.toRows)
private def box27686_4_gram440_run0 : Option (Grid 12) := box27686_4_gram440_run0Rows.map Grid.ofRows
private theorem box27686_4_gram440_run0_eq : (box27686_4_gram439_left.bind (run row27686Orientation.signs 5 0x32102130327197317031)) = box27686_4_gram440_run0 := by decide +kernel

private theorem box27686_4_gram440_run : box27686_4_gram439_left.bind (run row27686Orientation.signs 5 0x32102130327197317031) = box27686_4_gram440_run0 :=
  box27686_4_gram440_run0_eq

private def box27686_4_gram440_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram440_run0 0 0 1 10 (39373272796630) false).map Grid.toRows)
private def box27686_4_gram440_left : Option (Grid 12) := box27686_4_gram440_leftRows.map Grid.ofRows
private theorem box27686_4_gram440_left_eq : splitChild? row27686Orientation.signs box27686_4_gram440_run0 0 0 1 10 (39373272796630) false = box27686_4_gram440_left := by decide +kernel

private def box27686_4_gram440_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram440_run0 0 0 1 10 (39373272796630) true).map Grid.toRows)
private def box27686_4_gram440_right : Option (Grid 12) := box27686_4_gram440_rightRows.map Grid.ofRows
private theorem box27686_4_gram440_right_eq : splitChild? row27686Orientation.signs box27686_4_gram440_run0 0 0 1 10 (39373272796630) true = box27686_4_gram440_right := by decide +kernel

private def box27686_4_gram441_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram440_left.bind (run row27686Orientation.signs 6 0x8490983084a7807387a1a471))).map Grid.toRows)
private def box27686_4_gram441_run0 : Option (Grid 12) := box27686_4_gram441_run0Rows.map Grid.ofRows
private theorem box27686_4_gram441_run0_eq : (box27686_4_gram440_left.bind (run row27686Orientation.signs 6 0x8490983084a7807387a1a471)) = box27686_4_gram441_run0 := by decide +kernel

private theorem box27686_4_gram441_run : box27686_4_gram440_left.bind (run row27686Orientation.signs 6 0x8490983084a7807387a1a471) = box27686_4_gram441_run0 :=
  box27686_4_gram441_run0_eq

def box27686_4_gram441 : Tree 12 := .close 6 0x8490983084a7807387a1a471
private theorem box27686_4_gram441_checked : box27686_4_gram441.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram440_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram441_run (by decide +kernel)

private def box27686_4_gram442_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram440_right.bind (run row27686Orientation.signs 4 0xa341435154a1a471))).map Grid.toRows)
private def box27686_4_gram442_run0 : Option (Grid 12) := box27686_4_gram442_run0Rows.map Grid.ofRows
private theorem box27686_4_gram442_run0_eq : (box27686_4_gram440_right.bind (run row27686Orientation.signs 4 0xa341435154a1a471)) = box27686_4_gram442_run0 := by decide +kernel

private theorem box27686_4_gram442_run : box27686_4_gram440_right.bind (run row27686Orientation.signs 4 0xa341435154a1a471) = box27686_4_gram442_run0 :=
  box27686_4_gram442_run0_eq

private def box27686_4_gram442_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram442_run0 0 0 3 7 (71572960896630) false).map Grid.toRows)
private def box27686_4_gram442_left : Option (Grid 12) := box27686_4_gram442_leftRows.map Grid.ofRows
private theorem box27686_4_gram442_left_eq : splitChild? row27686Orientation.signs box27686_4_gram442_run0 0 0 3 7 (71572960896630) false = box27686_4_gram442_left := by decide +kernel

private def box27686_4_gram442_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram442_run0 0 0 3 7 (71572960896630) true).map Grid.toRows)
private def box27686_4_gram442_right : Option (Grid 12) := box27686_4_gram442_rightRows.map Grid.ofRows
private theorem box27686_4_gram442_right_eq : splitChild? row27686Orientation.signs box27686_4_gram442_run0 0 0 3 7 (71572960896630) true = box27686_4_gram442_right := by decide +kernel

private def box27686_4_gram443_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram442_left.bind (run row27686Orientation.signs 9 0x97809740807387a1403187a3a37143717031))).map Grid.toRows)
private def box27686_4_gram443_run0 : Option (Grid 12) := box27686_4_gram443_run0Rows.map Grid.ofRows
private theorem box27686_4_gram443_run0_eq : (box27686_4_gram442_left.bind (run row27686Orientation.signs 9 0x97809740807387a1403187a3a37143717031)) = box27686_4_gram443_run0 := by decide +kernel

private theorem box27686_4_gram443_run : box27686_4_gram442_left.bind (run row27686Orientation.signs 9 0x97809740807387a1403187a3a37143717031) = box27686_4_gram443_run0 :=
  box27686_4_gram443_run0_eq

def box27686_4_gram443 : Tree 12 := .close 9 0x97809740807387a1403187a3a37143717031
private theorem box27686_4_gram443_checked : box27686_4_gram443.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram442_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram443_run (by decide +kernel)

private def box27686_4_gram444_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram442_right.bind (run row27686Orientation.signs 21 0x9187917497837183817387a19871872182a1a271213032108273974121303210a2739173217332718731))).map Grid.toRows)
private def box27686_4_gram444_run0 : Option (Grid 12) := box27686_4_gram444_run0Rows.map Grid.ofRows
private theorem box27686_4_gram444_run0_eq : (box27686_4_gram442_right.bind (run row27686Orientation.signs 21 0x9187917497837183817387a19871872182a1a271213032108273974121303210a2739173217332718731)) = box27686_4_gram444_run0 := by decide +kernel

private theorem box27686_4_gram444_run : box27686_4_gram442_right.bind (run row27686Orientation.signs 21 0x9187917497837183817387a19871872182a1a271213032108273974121303210a2739173217332718731) = box27686_4_gram444_run0 :=
  box27686_4_gram444_run0_eq

def box27686_4_gram444 : Tree 12 := .close 21 0x9187917497837183817387a19871872182a1a271213032108273974121303210a2739173217332718731
private theorem box27686_4_gram444_checked : box27686_4_gram444.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram442_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram444_run (by decide +kernel)

def box27686_4_gram442 : Tree 12 := .split 4 0xa341435154a1a471 3 7 (71572960896630) box27686_4_gram443 box27686_4_gram444
private theorem box27686_4_gram442_checked : box27686_4_gram442.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram440_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram442_run box27686_4_gram442_left_eq box27686_4_gram442_right_eq box27686_4_gram443_checked box27686_4_gram444_checked

def box27686_4_gram440 : Tree 12 := .split 5 0x32102130327197317031 1 10 (39373272796630) box27686_4_gram441 box27686_4_gram442
private theorem box27686_4_gram440_checked : box27686_4_gram440.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram439_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram440_run box27686_4_gram440_left_eq box27686_4_gram440_right_eq box27686_4_gram441_checked box27686_4_gram442_checked

private def box27686_4_gram445_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram439_right.bind (run row27686Orientation.signs 9 0x87418490984084a7807387a1a47184717031))).map Grid.toRows)
private def box27686_4_gram445_run0 : Option (Grid 12) := box27686_4_gram445_run0Rows.map Grid.ofRows
private theorem box27686_4_gram445_run0_eq : (box27686_4_gram439_right.bind (run row27686Orientation.signs 9 0x87418490984084a7807387a1a47184717031)) = box27686_4_gram445_run0 := by decide +kernel

private theorem box27686_4_gram445_run : box27686_4_gram439_right.bind (run row27686Orientation.signs 9 0x87418490984084a7807387a1a47184717031) = box27686_4_gram445_run0 :=
  box27686_4_gram445_run0_eq

def box27686_4_gram445 : Tree 12 := .close 9 0x87418490984084a7807387a1a47184717031
private theorem box27686_4_gram445_checked : box27686_4_gram445.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram439_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram445_run (by decide +kernel)

def box27686_4_gram439 : Tree 12 := .split 0 0x0 1 7 (-86612758542121) box27686_4_gram440 box27686_4_gram445
private theorem box27686_4_gram439_checked : box27686_4_gram439.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram438_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram439_run box27686_4_gram439_left_eq box27686_4_gram439_right_eq box27686_4_gram440_checked box27686_4_gram445_checked

private theorem box27686_4_gram446_run : box27686_4_gram438_right.bind (run row27686Orientation.signs 0 0x0) = box27686_4_gram438_right :=
  run_from_zero row27686Orientation.signs 0 box27686_4_gram438_right

private def box27686_4_gram446_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram438_right 0 0 1 7 (-86612758542121) false).map Grid.toRows)
private def box27686_4_gram446_left : Option (Grid 12) := box27686_4_gram446_leftRows.map Grid.ofRows
private theorem box27686_4_gram446_left_eq : splitChild? row27686Orientation.signs box27686_4_gram438_right 0 0 1 7 (-86612758542121) false = box27686_4_gram446_left := by decide +kernel

private def box27686_4_gram446_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram438_right 0 0 1 7 (-86612758542121) true).map Grid.toRows)
private def box27686_4_gram446_right : Option (Grid 12) := box27686_4_gram446_rightRows.map Grid.ofRows
private theorem box27686_4_gram446_right_eq : splitChild? row27686Orientation.signs box27686_4_gram438_right 0 0 1 7 (-86612758542121) true = box27686_4_gram446_right := by decide +kernel

private def box27686_4_gram447_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram446_left.bind (run row27686Orientation.signs 15 0x873287a182a1a281a271827132712130321071a881a78273217332718731))).map Grid.toRows)
private def box27686_4_gram447_run0 : Option (Grid 12) := box27686_4_gram447_run0Rows.map Grid.ofRows
private theorem box27686_4_gram447_run0_eq : (box27686_4_gram446_left.bind (run row27686Orientation.signs 15 0x873287a182a1a281a271827132712130321071a881a78273217332718731)) = box27686_4_gram447_run0 := by decide +kernel

private theorem box27686_4_gram447_run : box27686_4_gram446_left.bind (run row27686Orientation.signs 15 0x873287a182a1a281a271827132712130321071a881a78273217332718731) = box27686_4_gram447_run0 :=
  box27686_4_gram447_run0_eq

def box27686_4_gram447 : Tree 12 := .close 15 0x873287a182a1a281a271827132712130321071a881a78273217332718731
private theorem box27686_4_gram447_checked : box27686_4_gram447.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram446_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram447_run (by decide +kernel)

private def box27686_4_gram448_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram446_right.bind (run row27686Orientation.signs 9 0x87418490984084a78173807387a1a4718471))).map Grid.toRows)
private def box27686_4_gram448_run0 : Option (Grid 12) := box27686_4_gram448_run0Rows.map Grid.ofRows
private theorem box27686_4_gram448_run0_eq : (box27686_4_gram446_right.bind (run row27686Orientation.signs 9 0x87418490984084a78173807387a1a4718471)) = box27686_4_gram448_run0 := by decide +kernel

private theorem box27686_4_gram448_run : box27686_4_gram446_right.bind (run row27686Orientation.signs 9 0x87418490984084a78173807387a1a4718471) = box27686_4_gram448_run0 :=
  box27686_4_gram448_run0_eq

def box27686_4_gram448 : Tree 12 := .close 9 0x87418490984084a78173807387a1a4718471
private theorem box27686_4_gram448_checked : box27686_4_gram448.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram446_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram448_run (by decide +kernel)

def box27686_4_gram446 : Tree 12 := .split 0 0x0 1 7 (-86612758542121) box27686_4_gram447 box27686_4_gram448
private theorem box27686_4_gram446_checked : box27686_4_gram446.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram438_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram446_run box27686_4_gram446_left_eq box27686_4_gram446_right_eq box27686_4_gram447_checked box27686_4_gram448_checked

def box27686_4_gram438 : Tree 12 := .split 0 0x0 3 7 (83676461988377) box27686_4_gram439 box27686_4_gram446
private theorem box27686_4_gram438_checked : box27686_4_gram438.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram437_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram438_run box27686_4_gram438_left_eq box27686_4_gram438_right_eq box27686_4_gram439_checked box27686_4_gram446_checked

private def box27686_4_gram449_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram437_right.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
private def box27686_4_gram449_run0 : Option (Grid 12) := box27686_4_gram449_run0Rows.map Grid.ofRows
private theorem box27686_4_gram449_run0_eq : (box27686_4_gram437_right.bind (run row27686Orientation.signs 1 0xa471)) = box27686_4_gram449_run0 := by decide +kernel

private theorem box27686_4_gram449_run : box27686_4_gram437_right.bind (run row27686Orientation.signs 1 0xa471) = box27686_4_gram449_run0 :=
  box27686_4_gram449_run0_eq

private def box27686_4_gram449_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram449_run0 0 0 3 7 (83676461988377) false).map Grid.toRows)
private def box27686_4_gram449_left : Option (Grid 12) := box27686_4_gram449_leftRows.map Grid.ofRows
private theorem box27686_4_gram449_left_eq : splitChild? row27686Orientation.signs box27686_4_gram449_run0 0 0 3 7 (83676461988377) false = box27686_4_gram449_left := by decide +kernel

private def box27686_4_gram449_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram449_run0 0 0 3 7 (83676461988377) true).map Grid.toRows)
private def box27686_4_gram449_right : Option (Grid 12) := box27686_4_gram449_rightRows.map Grid.ofRows
private theorem box27686_4_gram449_right_eq : splitChild? row27686Orientation.signs box27686_4_gram449_run0 0 0 3 7 (83676461988377) true = box27686_4_gram449_right := by decide +kernel

private theorem box27686_4_gram450_run : box27686_4_gram449_left.bind (run row27686Orientation.signs 0 0x0) = box27686_4_gram449_left :=
  run_from_zero row27686Orientation.signs 0 box27686_4_gram449_left

private def box27686_4_gram450_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram449_left 0 0 1 7 (-86612758542121) false).map Grid.toRows)
private def box27686_4_gram450_left : Option (Grid 12) := box27686_4_gram450_leftRows.map Grid.ofRows
private theorem box27686_4_gram450_left_eq : splitChild? row27686Orientation.signs box27686_4_gram449_left 0 0 1 7 (-86612758542121) false = box27686_4_gram450_left := by decide +kernel

private def box27686_4_gram450_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram449_left 0 0 1 7 (-86612758542121) true).map Grid.toRows)
private def box27686_4_gram450_right : Option (Grid 12) := box27686_4_gram450_rightRows.map Grid.ofRows
private theorem box27686_4_gram450_right_eq : splitChild? row27686Orientation.signs box27686_4_gram449_left 0 0 1 7 (-86612758542121) true = box27686_4_gram450_right := by decide +kernel

private def box27686_4_gram451_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram450_left.bind (run row27686Orientation.signs 2 0x43717031))).map Grid.toRows)
private def box27686_4_gram451_run0 : Option (Grid 12) := box27686_4_gram451_run0Rows.map Grid.ofRows
private theorem box27686_4_gram451_run0_eq : (box27686_4_gram450_left.bind (run row27686Orientation.signs 2 0x43717031)) = box27686_4_gram451_run0 := by decide +kernel

private theorem box27686_4_gram451_run : box27686_4_gram450_left.bind (run row27686Orientation.signs 2 0x43717031) = box27686_4_gram451_run0 :=
  box27686_4_gram451_run0_eq

private def box27686_4_gram451_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram451_run0 0 0 1 10 (86612758542120) false).map Grid.toRows)
private def box27686_4_gram451_left : Option (Grid 12) := box27686_4_gram451_leftRows.map Grid.ofRows
private theorem box27686_4_gram451_left_eq : splitChild? row27686Orientation.signs box27686_4_gram451_run0 0 0 1 10 (86612758542120) false = box27686_4_gram451_left := by decide +kernel

private def box27686_4_gram451_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram451_run0 0 0 1 10 (86612758542120) true).map Grid.toRows)
private def box27686_4_gram451_right : Option (Grid 12) := box27686_4_gram451_rightRows.map Grid.ofRows
private theorem box27686_4_gram451_right_eq : splitChild? row27686Orientation.signs box27686_4_gram451_run0 0 0 1 10 (86612758542120) true = box27686_4_gram451_right := by decide +kernel

private def box27686_4_gram452_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram451_left.bind (run row27686Orientation.signs 17 0x84a0849098408473807387a187a3a073a341849343714351a051507375a154a1a471))).map Grid.toRows)
private def box27686_4_gram452_run0 : Option (Grid 12) := box27686_4_gram452_run0Rows.map Grid.ofRows
private theorem box27686_4_gram452_run0_eq : (box27686_4_gram451_left.bind (run row27686Orientation.signs 17 0x84a0849098408473807387a187a3a073a341849343714351a051507375a154a1a471)) = box27686_4_gram452_run0 := by decide +kernel

private theorem box27686_4_gram452_run : box27686_4_gram451_left.bind (run row27686Orientation.signs 17 0x84a0849098408473807387a187a3a073a341849343714351a051507375a154a1a471) = box27686_4_gram452_run0 :=
  box27686_4_gram452_run0_eq

def box27686_4_gram452 : Tree 12 := .close 17 0x84a0849098408473807387a187a3a073a341849343714351a051507375a154a1a471
private theorem box27686_4_gram452_checked : box27686_4_gram452.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram451_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram452_run (by decide +kernel)

private def box27686_4_gram453_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram451_right.bind (run row27686Orientation.signs 9 0xa34140314351a051507375a154a1a471a941))).map Grid.toRows)
private def box27686_4_gram453_run0 : Option (Grid 12) := box27686_4_gram453_run0Rows.map Grid.ofRows
private theorem box27686_4_gram453_run0_eq : (box27686_4_gram451_right.bind (run row27686Orientation.signs 9 0xa34140314351a051507375a154a1a471a941)) = box27686_4_gram453_run0 := by decide +kernel

private theorem box27686_4_gram453_run : box27686_4_gram451_right.bind (run row27686Orientation.signs 9 0xa34140314351a051507375a154a1a471a941) = box27686_4_gram453_run0 :=
  box27686_4_gram453_run0_eq

private def box27686_4_gram453_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram453_run0 0 0 3 7 (71572960896630) false).map Grid.toRows)
private def box27686_4_gram453_left : Option (Grid 12) := box27686_4_gram453_leftRows.map Grid.ofRows
private theorem box27686_4_gram453_left_eq : splitChild? row27686Orientation.signs box27686_4_gram453_run0 0 0 3 7 (71572960896630) false = box27686_4_gram453_left := by decide +kernel

private def box27686_4_gram453_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram453_run0 0 0 3 7 (71572960896630) true).map Grid.toRows)
private def box27686_4_gram453_right : Option (Grid 12) := box27686_4_gram453_rightRows.map Grid.ofRows
private theorem box27686_4_gram453_right_eq : splitChild? row27686Orientation.signs box27686_4_gram453_run0 0 0 3 7 (71572960896630) true = box27686_4_gram453_right := by decide +kernel

private def box27686_4_gram454_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram453_left.bind (run row27686Orientation.signs 14 0x90a8a983807387a1a341a940984084a787a38493a0738073a3714371))).map Grid.toRows)
private def box27686_4_gram454_run0 : Option (Grid 12) := box27686_4_gram454_run0Rows.map Grid.ofRows
private theorem box27686_4_gram454_run0_eq : (box27686_4_gram453_left.bind (run row27686Orientation.signs 14 0x90a8a983807387a1a341a940984084a787a38493a0738073a3714371)) = box27686_4_gram454_run0 := by decide +kernel

private theorem box27686_4_gram454_run : box27686_4_gram453_left.bind (run row27686Orientation.signs 14 0x90a8a983807387a1a341a940984084a787a38493a0738073a3714371) = box27686_4_gram454_run0 :=
  box27686_4_gram454_run0_eq

def box27686_4_gram454 : Tree 12 := .close 14 0x90a8a983807387a1a341a940984084a787a38493a0738073a3714371
private theorem box27686_4_gram454_checked : box27686_4_gram454.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram453_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram454_run (by decide +kernel)

private def box27686_4_gram455_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram453_right.bind (run row27686Orientation.signs 16 0x9074978387a19841403187a084a0984084a784939173a0738073437187317031))).map Grid.toRows)
private def box27686_4_gram455_run0 : Option (Grid 12) := box27686_4_gram455_run0Rows.map Grid.ofRows
private theorem box27686_4_gram455_run0_eq : (box27686_4_gram453_right.bind (run row27686Orientation.signs 16 0x9074978387a19841403187a084a0984084a784939173a0738073437187317031)) = box27686_4_gram455_run0 := by decide +kernel

private theorem box27686_4_gram455_run : box27686_4_gram453_right.bind (run row27686Orientation.signs 16 0x9074978387a19841403187a084a0984084a784939173a0738073437187317031) = box27686_4_gram455_run0 :=
  box27686_4_gram455_run0_eq

def box27686_4_gram455 : Tree 12 := .close 16 0x9074978387a19841403187a084a0984084a784939173a0738073437187317031
private theorem box27686_4_gram455_checked : box27686_4_gram455.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram453_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram455_run (by decide +kernel)

def box27686_4_gram453 : Tree 12 := .split 9 0xa34140314351a051507375a154a1a471a941 3 7 (71572960896630) box27686_4_gram454 box27686_4_gram455
private theorem box27686_4_gram453_checked : box27686_4_gram453.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram451_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram453_run box27686_4_gram453_left_eq box27686_4_gram453_right_eq box27686_4_gram454_checked box27686_4_gram455_checked

def box27686_4_gram451 : Tree 12 := .split 2 0x43717031 1 10 (86612758542120) box27686_4_gram452 box27686_4_gram453
private theorem box27686_4_gram451_checked : box27686_4_gram451.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram450_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram451_run box27686_4_gram451_left_eq box27686_4_gram451_right_eq box27686_4_gram452_checked box27686_4_gram453_checked

private def box27686_4_gram456_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram450_right.bind (run row27686Orientation.signs 2 0x84717031))).map Grid.toRows)
private def box27686_4_gram456_run0 : Option (Grid 12) := box27686_4_gram456_run0Rows.map Grid.ofRows
private theorem box27686_4_gram456_run0_eq : (box27686_4_gram450_right.bind (run row27686Orientation.signs 2 0x84717031)) = box27686_4_gram456_run0 := by decide +kernel

private theorem box27686_4_gram456_run : box27686_4_gram450_right.bind (run row27686Orientation.signs 2 0x84717031) = box27686_4_gram456_run0 :=
  box27686_4_gram456_run0_eq

private def box27686_4_gram456_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram456_run0 0 0 1 10 (86612758542120) false).map Grid.toRows)
private def box27686_4_gram456_left : Option (Grid 12) := box27686_4_gram456_leftRows.map Grid.ofRows
private theorem box27686_4_gram456_left_eq : splitChild? row27686Orientation.signs box27686_4_gram456_run0 0 0 1 10 (86612758542120) false = box27686_4_gram456_left := by decide +kernel

private def box27686_4_gram456_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram456_run0 0 0 1 10 (86612758542120) true).map Grid.toRows)
private def box27686_4_gram456_right : Option (Grid 12) := box27686_4_gram456_rightRows.map Grid.ofRows
private theorem box27686_4_gram456_right_eq : splitChild? row27686Orientation.signs box27686_4_gram456_run0 0 0 1 10 (86612758542120) true = box27686_4_gram456_right := by decide +kernel

private def box27686_4_gram457_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram456_left.bind (run row27686Orientation.signs 7 0x87418490984084a7807387a1a471))).map Grid.toRows)
private def box27686_4_gram457_run0 : Option (Grid 12) := box27686_4_gram457_run0Rows.map Grid.ofRows
private theorem box27686_4_gram457_run0_eq : (box27686_4_gram456_left.bind (run row27686Orientation.signs 7 0x87418490984084a7807387a1a471)) = box27686_4_gram457_run0 := by decide +kernel

private theorem box27686_4_gram457_run : box27686_4_gram456_left.bind (run row27686Orientation.signs 7 0x87418490984084a7807387a1a471) = box27686_4_gram457_run0 :=
  box27686_4_gram457_run0_eq

def box27686_4_gram457 : Tree 12 := .close 7 0x87418490984084a7807387a1a471
private theorem box27686_4_gram457_checked : box27686_4_gram457.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram456_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram457_run (by decide +kernel)

private def box27686_4_gram458_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram456_right.bind (run row27686Orientation.signs 15 0x817487418490984084a7807387a187a3a341403184934371435154a1a471))).map Grid.toRows)
private def box27686_4_gram458_run0 : Option (Grid 12) := box27686_4_gram458_run0Rows.map Grid.ofRows
private theorem box27686_4_gram458_run0_eq : (box27686_4_gram456_right.bind (run row27686Orientation.signs 15 0x817487418490984084a7807387a187a3a341403184934371435154a1a471)) = box27686_4_gram458_run0 := by decide +kernel

private theorem box27686_4_gram458_run : box27686_4_gram456_right.bind (run row27686Orientation.signs 15 0x817487418490984084a7807387a187a3a341403184934371435154a1a471) = box27686_4_gram458_run0 :=
  box27686_4_gram458_run0_eq

def box27686_4_gram458 : Tree 12 := .close 15 0x817487418490984084a7807387a187a3a341403184934371435154a1a471
private theorem box27686_4_gram458_checked : box27686_4_gram458.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram456_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram458_run (by decide +kernel)

def box27686_4_gram456 : Tree 12 := .split 2 0x84717031 1 10 (86612758542120) box27686_4_gram457 box27686_4_gram458
private theorem box27686_4_gram456_checked : box27686_4_gram456.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram450_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram456_run box27686_4_gram456_left_eq box27686_4_gram456_right_eq box27686_4_gram457_checked box27686_4_gram458_checked

def box27686_4_gram450 : Tree 12 := .split 0 0x0 1 7 (-86612758542121) box27686_4_gram451 box27686_4_gram456
private theorem box27686_4_gram450_checked : box27686_4_gram450.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram449_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram450_run box27686_4_gram450_left_eq box27686_4_gram450_right_eq box27686_4_gram451_checked box27686_4_gram456_checked

private def box27686_4_gram459_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram449_right.bind (run row27686Orientation.signs 1 0xa941))).map Grid.toRows)
private def box27686_4_gram459_run0 : Option (Grid 12) := box27686_4_gram459_run0Rows.map Grid.ofRows
private theorem box27686_4_gram459_run0_eq : (box27686_4_gram449_right.bind (run row27686Orientation.signs 1 0xa941)) = box27686_4_gram459_run0 := by decide +kernel

private theorem box27686_4_gram459_run : box27686_4_gram449_right.bind (run row27686Orientation.signs 1 0xa941) = box27686_4_gram459_run0 :=
  box27686_4_gram459_run0_eq

private def box27686_4_gram459_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram459_run0 0 0 1 7 (-86612758542121) false).map Grid.toRows)
private def box27686_4_gram459_left : Option (Grid 12) := box27686_4_gram459_leftRows.map Grid.ofRows
private theorem box27686_4_gram459_left_eq : splitChild? row27686Orientation.signs box27686_4_gram459_run0 0 0 1 7 (-86612758542121) false = box27686_4_gram459_left := by decide +kernel

private def box27686_4_gram459_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram459_run0 0 0 1 7 (-86612758542121) true).map Grid.toRows)
private def box27686_4_gram459_right : Option (Grid 12) := box27686_4_gram459_rightRows.map Grid.ofRows
private theorem box27686_4_gram459_right_eq : splitChild? row27686Orientation.signs box27686_4_gram459_run0 0 0 1 7 (-86612758542121) true = box27686_4_gram459_right := by decide +kernel

private def box27686_4_gram460_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram459_left.bind (run row27686Orientation.signs 32 0x84a7a9838273a073a32198a0a490a940984084a7a983a073a2714031a32121303210a271435121303210849380735471a051705198302130a2738073507375a1a4714371327187317031))).map Grid.toRows)
private def box27686_4_gram460_run0 : Option (Grid 12) := box27686_4_gram460_run0Rows.map Grid.ofRows
private theorem box27686_4_gram460_run0_eq : (box27686_4_gram459_left.bind (run row27686Orientation.signs 32 0x84a7a9838273a073a32198a0a490a940984084a7a983a073a2714031a32121303210a271435121303210849380735471a051705198302130a2738073507375a1a4714371327187317031)) = box27686_4_gram460_run0 := by decide +kernel

private def box27686_4_gram460_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram460_run0.bind (run row27686Orientation.signs 5 0x84a7a9838273a073a321))).map Grid.toRows)
private def box27686_4_gram460_run32 : Option (Grid 12) := box27686_4_gram460_run32Rows.map Grid.ofRows
private theorem box27686_4_gram460_run32_eq : (box27686_4_gram460_run0.bind (run row27686Orientation.signs 5 0x84a7a9838273a073a321)) = box27686_4_gram460_run32 := by decide +kernel

private theorem box27686_4_gram460_run : box27686_4_gram459_left.bind (run row27686Orientation.signs 37 0x84a7a9838273a073a32198a0a490a940984084a7a983a073a2714031a32121303210a271435121303210849380735471a051705198302130a2738073507375a1a4714371327187317031) = box27686_4_gram460_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x84a7a9838273a073a32198a0a490a940984084a7a983a073a2714031a32121303210a271435121303210849380735471a051705198302130a2738073507375a1a4714371327187317031 box27686_4_gram460_run0_eq (box27686_4_gram460_run32_eq)

private def box27686_4_gram460_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram460_run32 0 0 1 10 (86612758542120) false).map Grid.toRows)
private def box27686_4_gram460_left : Option (Grid 12) := box27686_4_gram460_leftRows.map Grid.ofRows
private theorem box27686_4_gram460_left_eq : splitChild? row27686Orientation.signs box27686_4_gram460_run32 0 0 1 10 (86612758542120) false = box27686_4_gram460_left := by decide +kernel

private def box27686_4_gram460_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram460_run32 0 0 1 10 (86612758542120) true).map Grid.toRows)
private def box27686_4_gram460_right : Option (Grid 12) := box27686_4_gram460_rightRows.map Grid.ofRows
private theorem box27686_4_gram460_right_eq : splitChild? row27686Orientation.signs box27686_4_gram460_run32 0 0 1 10 (86612758542120) true = box27686_4_gram460_right := by decide +kernel

private def box27686_4_gram461_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram460_left.bind (run row27686Orientation.signs 7 0x873287a182a1874184a0a4908490))).map Grid.toRows)
private def box27686_4_gram461_run0 : Option (Grid 12) := box27686_4_gram461_run0Rows.map Grid.ofRows
private theorem box27686_4_gram461_run0_eq : (box27686_4_gram460_left.bind (run row27686Orientation.signs 7 0x873287a182a1874184a0a4908490)) = box27686_4_gram461_run0 := by decide +kernel

private theorem box27686_4_gram461_run : box27686_4_gram460_left.bind (run row27686Orientation.signs 7 0x873287a182a1874184a0a4908490) = box27686_4_gram461_run0 :=
  box27686_4_gram461_run0_eq

def box27686_4_gram461 : Tree 12 := .close 7 0x873287a182a1874184a0a4908490
private theorem box27686_4_gram461_checked : box27686_4_gram461.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram460_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram461_run (by decide +kernel)

private def box27686_4_gram462_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram460_right.bind (run row27686Orientation.signs 10 0x40a884a7a073807387a282a1a471a051a3218490))).map Grid.toRows)
private def box27686_4_gram462_run0 : Option (Grid 12) := box27686_4_gram462_run0Rows.map Grid.ofRows
private theorem box27686_4_gram462_run0_eq : (box27686_4_gram460_right.bind (run row27686Orientation.signs 10 0x40a884a7a073807387a282a1a471a051a3218490)) = box27686_4_gram462_run0 := by decide +kernel

private theorem box27686_4_gram462_run : box27686_4_gram460_right.bind (run row27686Orientation.signs 10 0x40a884a7a073807387a282a1a471a051a3218490) = box27686_4_gram462_run0 :=
  box27686_4_gram462_run0_eq

def box27686_4_gram462 : Tree 12 := .close 10 0x40a884a7a073807387a282a1a471a051a3218490
private theorem box27686_4_gram462_checked : box27686_4_gram462.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram460_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram462_run (by decide +kernel)

def box27686_4_gram460 : Tree 12 := .split 37 0x84a7a9838273a073a32198a0a490a940984084a7a983a073a2714031a32121303210a271435121303210849380735471a051705198302130a2738073507375a1a4714371327187317031 1 10 (86612758542120) box27686_4_gram461 box27686_4_gram462
private theorem box27686_4_gram460_checked : box27686_4_gram460.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram459_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram460_run box27686_4_gram460_left_eq box27686_4_gram460_right_eq box27686_4_gram461_checked box27686_4_gram462_checked

private def box27686_4_gram463_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram459_right.bind (run row27686Orientation.signs 4 0x8073437187317031))).map Grid.toRows)
private def box27686_4_gram463_run0 : Option (Grid 12) := box27686_4_gram463_run0Rows.map Grid.ofRows
private theorem box27686_4_gram463_run0_eq : (box27686_4_gram459_right.bind (run row27686Orientation.signs 4 0x8073437187317031)) = box27686_4_gram463_run0 := by decide +kernel

private theorem box27686_4_gram463_run : box27686_4_gram459_right.bind (run row27686Orientation.signs 4 0x8073437187317031) = box27686_4_gram463_run0 :=
  box27686_4_gram463_run0_eq

private def box27686_4_gram463_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram463_run0 0 0 1 10 (86612758542120) false).map Grid.toRows)
private def box27686_4_gram463_left : Option (Grid 12) := box27686_4_gram463_leftRows.map Grid.ofRows
private theorem box27686_4_gram463_left_eq : splitChild? row27686Orientation.signs box27686_4_gram463_run0 0 0 1 10 (86612758542120) false = box27686_4_gram463_left := by decide +kernel

private def box27686_4_gram463_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram463_run0 0 0 1 10 (86612758542120) true).map Grid.toRows)
private def box27686_4_gram463_right : Option (Grid 12) := box27686_4_gram463_rightRows.map Grid.ofRows
private theorem box27686_4_gram463_right_eq : splitChild? row27686Orientation.signs box27686_4_gram463_run0 0 0 1 10 (86612758542120) true = box27686_4_gram463_right := by decide +kernel

private def box27686_4_gram464_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram463_left.bind (run row27686Orientation.signs 8 0x87418490984084a784938173807387a1))).map Grid.toRows)
private def box27686_4_gram464_run0 : Option (Grid 12) := box27686_4_gram464_run0Rows.map Grid.ofRows
private theorem box27686_4_gram464_run0_eq : (box27686_4_gram463_left.bind (run row27686Orientation.signs 8 0x87418490984084a784938173807387a1)) = box27686_4_gram464_run0 := by decide +kernel

private theorem box27686_4_gram464_run : box27686_4_gram463_left.bind (run row27686Orientation.signs 8 0x87418490984084a784938173807387a1) = box27686_4_gram464_run0 :=
  box27686_4_gram464_run0_eq

def box27686_4_gram464 : Tree 12 := .close 8 0x87418490984084a784938173807387a1
private theorem box27686_4_gram464_checked : box27686_4_gram464.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram463_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram464_run (by decide +kernel)

private def box27686_4_gram465_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram463_right.bind (run row27686Orientation.signs 10 0x98408493a05140315073435184a775a154a1a471))).map Grid.toRows)
private def box27686_4_gram465_run0 : Option (Grid 12) := box27686_4_gram465_run0Rows.map Grid.ofRows
private theorem box27686_4_gram465_run0_eq : (box27686_4_gram463_right.bind (run row27686Orientation.signs 10 0x98408493a05140315073435184a775a154a1a471)) = box27686_4_gram465_run0 := by decide +kernel

private theorem box27686_4_gram465_run : box27686_4_gram463_right.bind (run row27686Orientation.signs 10 0x98408493a05140315073435184a775a154a1a471) = box27686_4_gram465_run0 :=
  box27686_4_gram465_run0_eq

private def box27686_4_gram465_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram465_run0 0 0 3 7 (95779963080124) false).map Grid.toRows)
private def box27686_4_gram465_left : Option (Grid 12) := box27686_4_gram465_leftRows.map Grid.ofRows
private theorem box27686_4_gram465_left_eq : splitChild? row27686Orientation.signs box27686_4_gram465_run0 0 0 3 7 (95779963080124) false = box27686_4_gram465_left := by decide +kernel

private def box27686_4_gram465_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram465_run0 0 0 3 7 (95779963080124) true).map Grid.toRows)
private def box27686_4_gram465_right : Option (Grid 12) := box27686_4_gram465_rightRows.map Grid.ofRows
private theorem box27686_4_gram465_right_eq : splitChild? row27686Orientation.signs box27686_4_gram465_run0 0 0 3 7 (95779963080124) true = box27686_4_gram465_right := by decide +kernel

private def box27686_4_gram466_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram465_left.bind (run row27686Orientation.signs 32 0x81a77184817487a181a487a384a1a4818741a34181a4a48184909840804384a184a0a4908493a9838073403198a0a940984087a3a983a0738073a37143717031))).map Grid.toRows)
private def box27686_4_gram466_run0 : Option (Grid 12) := box27686_4_gram466_run0Rows.map Grid.ofRows
private theorem box27686_4_gram466_run0_eq : (box27686_4_gram465_left.bind (run row27686Orientation.signs 32 0x81a77184817487a181a487a384a1a4818741a34181a4a48184909840804384a184a0a4908493a9838073403198a0a940984087a3a983a0738073a37143717031)) = box27686_4_gram466_run0 := by decide +kernel

private theorem box27686_4_gram466_run : box27686_4_gram465_left.bind (run row27686Orientation.signs 32 0x81a77184817487a181a487a384a1a4818741a34181a4a48184909840804384a184a0a4908493a9838073403198a0a940984087a3a983a0738073a37143717031) = box27686_4_gram466_run0 :=
  box27686_4_gram466_run0_eq

def box27686_4_gram466 : Tree 12 := .close 32 0x81a77184817487a181a487a384a1a4818741a34181a4a48184909840804384a184a0a4908493a9838073403198a0a940984087a3a983a0738073a37143717031
private theorem box27686_4_gram466_checked : box27686_4_gram466.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram465_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram466_run (by decide +kernel)

private def box27686_4_gram467_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram465_right.bind (run row27686Orientation.signs 14 0x917497839183817387a198a087a0a940a9839173a0738073a3717031))).map Grid.toRows)
private def box27686_4_gram467_run0 : Option (Grid 12) := box27686_4_gram467_run0Rows.map Grid.ofRows
private theorem box27686_4_gram467_run0_eq : (box27686_4_gram465_right.bind (run row27686Orientation.signs 14 0x917497839183817387a198a087a0a940a9839173a0738073a3717031)) = box27686_4_gram467_run0 := by decide +kernel

private theorem box27686_4_gram467_run : box27686_4_gram465_right.bind (run row27686Orientation.signs 14 0x917497839183817387a198a087a0a940a9839173a0738073a3717031) = box27686_4_gram467_run0 :=
  box27686_4_gram467_run0_eq

def box27686_4_gram467 : Tree 12 := .close 14 0x917497839183817387a198a087a0a940a9839173a0738073a3717031
private theorem box27686_4_gram467_checked : box27686_4_gram467.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram465_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram467_run (by decide +kernel)

def box27686_4_gram465 : Tree 12 := .split 10 0x98408493a05140315073435184a775a154a1a471 3 7 (95779963080124) box27686_4_gram466 box27686_4_gram467
private theorem box27686_4_gram465_checked : box27686_4_gram465.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram463_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram465_run box27686_4_gram465_left_eq box27686_4_gram465_right_eq box27686_4_gram466_checked box27686_4_gram467_checked

def box27686_4_gram463 : Tree 12 := .split 4 0x8073437187317031 1 10 (86612758542120) box27686_4_gram464 box27686_4_gram465
private theorem box27686_4_gram463_checked : box27686_4_gram463.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram459_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram463_run box27686_4_gram463_left_eq box27686_4_gram463_right_eq box27686_4_gram464_checked box27686_4_gram465_checked

def box27686_4_gram459 : Tree 12 := .split 1 0xa941 1 7 (-86612758542121) box27686_4_gram460 box27686_4_gram463
private theorem box27686_4_gram459_checked : box27686_4_gram459.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram449_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram459_run box27686_4_gram459_left_eq box27686_4_gram459_right_eq box27686_4_gram460_checked box27686_4_gram463_checked

def box27686_4_gram449 : Tree 12 := .split 1 0xa471 3 7 (83676461988377) box27686_4_gram450 box27686_4_gram459
private theorem box27686_4_gram449_checked : box27686_4_gram449.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram437_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram449_run box27686_4_gram449_left_eq box27686_4_gram449_right_eq box27686_4_gram450_checked box27686_4_gram459_checked

def box27686_4_gram437 : Tree 12 := .split 0 0x0 1 10 (62993015669375) box27686_4_gram438 box27686_4_gram449
theorem box27686_4_gram437_checked : box27686_4_gram437.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram436_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram437_run box27686_4_gram437_left_eq box27686_4_gram437_right_eq box27686_4_gram438_checked box27686_4_gram449_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
