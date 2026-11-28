module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box05.Bounds

/-! # Gram checks for row 27686 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_5_gram461_run : box27686_5_gram460_left.bind (run row27686Orientation.signs 0 0x0) = box27686_5_gram460_left :=
  run_from_zero row27686Orientation.signs 0 box27686_5_gram460_left

private def box27686_5_gram461_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram460_left 0 0 1 10 (63442039038289) false).map Grid.toRows)
private def box27686_5_gram461_left : Option (Grid 12) := box27686_5_gram461_leftRows.map Grid.ofRows
private theorem box27686_5_gram461_left_eq : splitChild? row27686Orientation.signs box27686_5_gram460_left 0 0 1 10 (63442039038289) false = box27686_5_gram461_left := by decide +kernel

private def box27686_5_gram461_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram460_left 0 0 1 10 (63442039038289) true).map Grid.toRows)
private def box27686_5_gram461_right : Option (Grid 12) := box27686_5_gram461_rightRows.map Grid.ofRows
private theorem box27686_5_gram461_right_eq : splitChild? row27686Orientation.signs box27686_5_gram460_left 0 0 1 10 (63442039038289) true = box27686_5_gram461_right := by decide +kernel

private theorem box27686_5_gram462_run : box27686_5_gram461_left.bind (run row27686Orientation.signs 0 0x0) = box27686_5_gram461_left :=
  run_from_zero row27686Orientation.signs 0 box27686_5_gram461_left

private def box27686_5_gram462_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram461_left 0 0 3 7 (83995899554822) false).map Grid.toRows)
private def box27686_5_gram462_left : Option (Grid 12) := box27686_5_gram462_leftRows.map Grid.ofRows
private theorem box27686_5_gram462_left_eq : splitChild? row27686Orientation.signs box27686_5_gram461_left 0 0 3 7 (83995899554822) false = box27686_5_gram462_left := by decide +kernel

private def box27686_5_gram462_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram461_left 0 0 3 7 (83995899554822) true).map Grid.toRows)
private def box27686_5_gram462_right : Option (Grid 12) := box27686_5_gram462_rightRows.map Grid.ofRows
private theorem box27686_5_gram462_right_eq : splitChild? row27686Orientation.signs box27686_5_gram461_left 0 0 3 7 (83995899554822) true = box27686_5_gram462_right := by decide +kernel

private theorem box27686_5_gram463_run : box27686_5_gram462_left.bind (run row27686Orientation.signs 0 0x0) = box27686_5_gram462_left :=
  run_from_zero row27686Orientation.signs 0 box27686_5_gram462_left

private def box27686_5_gram463_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram462_left 0 0 1 7 (-87017731008460) false).map Grid.toRows)
private def box27686_5_gram463_left : Option (Grid 12) := box27686_5_gram463_leftRows.map Grid.ofRows
private theorem box27686_5_gram463_left_eq : splitChild? row27686Orientation.signs box27686_5_gram462_left 0 0 1 7 (-87017731008460) false = box27686_5_gram463_left := by decide +kernel

private def box27686_5_gram463_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram462_left 0 0 1 7 (-87017731008460) true).map Grid.toRows)
private def box27686_5_gram463_right : Option (Grid 12) := box27686_5_gram463_rightRows.map Grid.ofRows
private theorem box27686_5_gram463_right_eq : splitChild? row27686Orientation.signs box27686_5_gram462_left 0 0 1 7 (-87017731008460) true = box27686_5_gram463_right := by decide +kernel

private def box27686_5_gram464_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram463_left.bind (run row27686Orientation.signs 7 0x3210213032102130327197317031))).map Grid.toRows)
private def box27686_5_gram464_run0 : Option (Grid 12) := box27686_5_gram464_run0Rows.map Grid.ofRows
private theorem box27686_5_gram464_run0_eq : (box27686_5_gram463_left.bind (run row27686Orientation.signs 7 0x3210213032102130327197317031)) = box27686_5_gram464_run0 := by decide +kernel

private theorem box27686_5_gram464_run : box27686_5_gram463_left.bind (run row27686Orientation.signs 7 0x3210213032102130327197317031) = box27686_5_gram464_run0 :=
  box27686_5_gram464_run0_eq

private def box27686_5_gram464_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram464_run0 0 0 1 10 (39866347068118) false).map Grid.toRows)
private def box27686_5_gram464_left : Option (Grid 12) := box27686_5_gram464_leftRows.map Grid.ofRows
private theorem box27686_5_gram464_left_eq : splitChild? row27686Orientation.signs box27686_5_gram464_run0 0 0 1 10 (39866347068118) false = box27686_5_gram464_left := by decide +kernel

private def box27686_5_gram464_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram464_run0 0 0 1 10 (39866347068118) true).map Grid.toRows)
private def box27686_5_gram464_right : Option (Grid 12) := box27686_5_gram464_rightRows.map Grid.ofRows
private theorem box27686_5_gram464_right_eq : splitChild? row27686Orientation.signs box27686_5_gram464_run0 0 0 1 10 (39866347068118) true = box27686_5_gram464_right := by decide +kernel

private def box27686_5_gram465_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram464_left.bind (run row27686Orientation.signs 6 0x8490983084a7807387a1a471))).map Grid.toRows)
private def box27686_5_gram465_run0 : Option (Grid 12) := box27686_5_gram465_run0Rows.map Grid.ofRows
private theorem box27686_5_gram465_run0_eq : (box27686_5_gram464_left.bind (run row27686Orientation.signs 6 0x8490983084a7807387a1a471)) = box27686_5_gram465_run0 := by decide +kernel

private theorem box27686_5_gram465_run : box27686_5_gram464_left.bind (run row27686Orientation.signs 6 0x8490983084a7807387a1a471) = box27686_5_gram465_run0 :=
  box27686_5_gram465_run0_eq

def box27686_5_gram465 : Tree 12 := .close 6 0x8490983084a7807387a1a471
private theorem box27686_5_gram465_checked : box27686_5_gram465.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram464_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram465_run (by decide +kernel)

private def box27686_5_gram466_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram464_right.bind (run row27686Orientation.signs 4 0xa341435154a1a471))).map Grid.toRows)
private def box27686_5_gram466_run0 : Option (Grid 12) := box27686_5_gram466_run0Rows.map Grid.ofRows
private theorem box27686_5_gram466_run0_eq : (box27686_5_gram464_right.bind (run row27686Orientation.signs 4 0xa341435154a1a471)) = box27686_5_gram466_run0 := by decide +kernel

private theorem box27686_5_gram466_run : box27686_5_gram464_right.bind (run row27686Orientation.signs 4 0xa341435154a1a471) = box27686_5_gram466_run0 :=
  box27686_5_gram466_run0_eq

private def box27686_5_gram466_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram466_run0 0 0 3 7 (71905870424373) false).map Grid.toRows)
private def box27686_5_gram466_left : Option (Grid 12) := box27686_5_gram466_leftRows.map Grid.ofRows
private theorem box27686_5_gram466_left_eq : splitChild? row27686Orientation.signs box27686_5_gram466_run0 0 0 3 7 (71905870424373) false = box27686_5_gram466_left := by decide +kernel

private def box27686_5_gram466_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram466_run0 0 0 3 7 (71905870424373) true).map Grid.toRows)
private def box27686_5_gram466_right : Option (Grid 12) := box27686_5_gram466_rightRows.map Grid.ofRows
private theorem box27686_5_gram466_right_eq : splitChild? row27686Orientation.signs box27686_5_gram466_run0 0 0 3 7 (71905870424373) true = box27686_5_gram466_right := by decide +kernel

private def box27686_5_gram467_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram466_left.bind (run row27686Orientation.signs 12 0x978098409740807387a1403184a787a38493a37143717031))).map Grid.toRows)
private def box27686_5_gram467_run0 : Option (Grid 12) := box27686_5_gram467_run0Rows.map Grid.ofRows
private theorem box27686_5_gram467_run0_eq : (box27686_5_gram466_left.bind (run row27686Orientation.signs 12 0x978098409740807387a1403184a787a38493a37143717031)) = box27686_5_gram467_run0 := by decide +kernel

private theorem box27686_5_gram467_run : box27686_5_gram466_left.bind (run row27686Orientation.signs 12 0x978098409740807387a1403184a787a38493a37143717031) = box27686_5_gram467_run0 :=
  box27686_5_gram467_run0_eq

def box27686_5_gram467 : Tree 12 := .close 12 0x978098409740807387a1403184a787a38493a37143717031
private theorem box27686_5_gram467_checked : box27686_5_gram467.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram466_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram467_run (by decide +kernel)

private def box27686_5_gram468_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram466_right.bind (run row27686Orientation.signs 13 0xa18787a1872182a1a2712130321081a7a2738273217332718731))).map Grid.toRows)
private def box27686_5_gram468_run0 : Option (Grid 12) := box27686_5_gram468_run0Rows.map Grid.ofRows
private theorem box27686_5_gram468_run0_eq : (box27686_5_gram466_right.bind (run row27686Orientation.signs 13 0xa18787a1872182a1a2712130321081a7a2738273217332718731)) = box27686_5_gram468_run0 := by decide +kernel

private theorem box27686_5_gram468_run : box27686_5_gram466_right.bind (run row27686Orientation.signs 13 0xa18787a1872182a1a2712130321081a7a2738273217332718731) = box27686_5_gram468_run0 :=
  box27686_5_gram468_run0_eq

def box27686_5_gram468 : Tree 12 := .close 13 0xa18787a1872182a1a2712130321081a7a2738273217332718731
private theorem box27686_5_gram468_checked : box27686_5_gram468.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram466_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram468_run (by decide +kernel)

def box27686_5_gram466 : Tree 12 := .split 4 0xa341435154a1a471 3 7 (71905870424373) box27686_5_gram467 box27686_5_gram468
private theorem box27686_5_gram466_checked : box27686_5_gram466.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram464_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram466_run box27686_5_gram466_left_eq box27686_5_gram466_right_eq box27686_5_gram467_checked box27686_5_gram468_checked

def box27686_5_gram464 : Tree 12 := .split 7 0x3210213032102130327197317031 1 10 (39866347068118) box27686_5_gram465 box27686_5_gram466
private theorem box27686_5_gram464_checked : box27686_5_gram464.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram463_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram464_run box27686_5_gram464_left_eq box27686_5_gram464_right_eq box27686_5_gram465_checked box27686_5_gram466_checked

private def box27686_5_gram469_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram463_right.bind (run row27686Orientation.signs 9 0x87418490984084a7807387a1a47184717031))).map Grid.toRows)
private def box27686_5_gram469_run0 : Option (Grid 12) := box27686_5_gram469_run0Rows.map Grid.ofRows
private theorem box27686_5_gram469_run0_eq : (box27686_5_gram463_right.bind (run row27686Orientation.signs 9 0x87418490984084a7807387a1a47184717031)) = box27686_5_gram469_run0 := by decide +kernel

private theorem box27686_5_gram469_run : box27686_5_gram463_right.bind (run row27686Orientation.signs 9 0x87418490984084a7807387a1a47184717031) = box27686_5_gram469_run0 :=
  box27686_5_gram469_run0_eq

def box27686_5_gram469 : Tree 12 := .close 9 0x87418490984084a7807387a1a47184717031
private theorem box27686_5_gram469_checked : box27686_5_gram469.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram463_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram469_run (by decide +kernel)

def box27686_5_gram463 : Tree 12 := .split 0 0x0 1 7 (-87017731008460) box27686_5_gram464 box27686_5_gram469
private theorem box27686_5_gram463_checked : box27686_5_gram463.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram462_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram463_run box27686_5_gram463_left_eq box27686_5_gram463_right_eq box27686_5_gram464_checked box27686_5_gram469_checked

private theorem box27686_5_gram470_run : box27686_5_gram462_right.bind (run row27686Orientation.signs 0 0x0) = box27686_5_gram462_right :=
  run_from_zero row27686Orientation.signs 0 box27686_5_gram462_right

private def box27686_5_gram470_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram462_right 0 0 1 7 (-87017731008460) false).map Grid.toRows)
private def box27686_5_gram470_left : Option (Grid 12) := box27686_5_gram470_leftRows.map Grid.ofRows
private theorem box27686_5_gram470_left_eq : splitChild? row27686Orientation.signs box27686_5_gram462_right 0 0 1 7 (-87017731008460) false = box27686_5_gram470_left := by decide +kernel

private def box27686_5_gram470_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram462_right 0 0 1 7 (-87017731008460) true).map Grid.toRows)
private def box27686_5_gram470_right : Option (Grid 12) := box27686_5_gram470_rightRows.map Grid.ofRows
private theorem box27686_5_gram470_right_eq : splitChild? row27686Orientation.signs box27686_5_gram462_right 0 0 1 7 (-87017731008460) true = box27686_5_gram470_right := by decide +kernel

private def box27686_5_gram471_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram470_left.bind (run row27686Orientation.signs 16 0x873287a182a1a281a2718271327187312130321071a881a78273217332718731))).map Grid.toRows)
private def box27686_5_gram471_run0 : Option (Grid 12) := box27686_5_gram471_run0Rows.map Grid.ofRows
private theorem box27686_5_gram471_run0_eq : (box27686_5_gram470_left.bind (run row27686Orientation.signs 16 0x873287a182a1a281a2718271327187312130321071a881a78273217332718731)) = box27686_5_gram471_run0 := by decide +kernel

private theorem box27686_5_gram471_run : box27686_5_gram470_left.bind (run row27686Orientation.signs 16 0x873287a182a1a281a2718271327187312130321071a881a78273217332718731) = box27686_5_gram471_run0 :=
  box27686_5_gram471_run0_eq

def box27686_5_gram471 : Tree 12 := .close 16 0x873287a182a1a281a2718271327187312130321071a881a78273217332718731
private theorem box27686_5_gram471_checked : box27686_5_gram471.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram470_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram471_run (by decide +kernel)

private def box27686_5_gram472_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram470_right.bind (run row27686Orientation.signs 9 0x87418490984084a78173807387a1a4718471))).map Grid.toRows)
private def box27686_5_gram472_run0 : Option (Grid 12) := box27686_5_gram472_run0Rows.map Grid.ofRows
private theorem box27686_5_gram472_run0_eq : (box27686_5_gram470_right.bind (run row27686Orientation.signs 9 0x87418490984084a78173807387a1a4718471)) = box27686_5_gram472_run0 := by decide +kernel

private theorem box27686_5_gram472_run : box27686_5_gram470_right.bind (run row27686Orientation.signs 9 0x87418490984084a78173807387a1a4718471) = box27686_5_gram472_run0 :=
  box27686_5_gram472_run0_eq

def box27686_5_gram472 : Tree 12 := .close 9 0x87418490984084a78173807387a1a4718471
private theorem box27686_5_gram472_checked : box27686_5_gram472.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram470_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram472_run (by decide +kernel)

def box27686_5_gram470 : Tree 12 := .split 0 0x0 1 7 (-87017731008460) box27686_5_gram471 box27686_5_gram472
private theorem box27686_5_gram470_checked : box27686_5_gram470.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram462_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram470_run box27686_5_gram470_left_eq box27686_5_gram470_right_eq box27686_5_gram471_checked box27686_5_gram472_checked

def box27686_5_gram462 : Tree 12 := .split 0 0x0 3 7 (83995899554822) box27686_5_gram463 box27686_5_gram470
private theorem box27686_5_gram462_checked : box27686_5_gram462.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram461_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram462_run box27686_5_gram462_left_eq box27686_5_gram462_right_eq box27686_5_gram463_checked box27686_5_gram470_checked

private def box27686_5_gram473_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram461_right.bind (run row27686Orientation.signs 2 0x75a1a471))).map Grid.toRows)
private def box27686_5_gram473_run0 : Option (Grid 12) := box27686_5_gram473_run0Rows.map Grid.ofRows
private theorem box27686_5_gram473_run0_eq : (box27686_5_gram461_right.bind (run row27686Orientation.signs 2 0x75a1a471)) = box27686_5_gram473_run0 := by decide +kernel

private theorem box27686_5_gram473_run : box27686_5_gram461_right.bind (run row27686Orientation.signs 2 0x75a1a471) = box27686_5_gram473_run0 :=
  box27686_5_gram473_run0_eq

private def box27686_5_gram473_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram473_run0 0 0 3 7 (83995899554822) false).map Grid.toRows)
private def box27686_5_gram473_left : Option (Grid 12) := box27686_5_gram473_leftRows.map Grid.ofRows
private theorem box27686_5_gram473_left_eq : splitChild? row27686Orientation.signs box27686_5_gram473_run0 0 0 3 7 (83995899554822) false = box27686_5_gram473_left := by decide +kernel

private def box27686_5_gram473_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram473_run0 0 0 3 7 (83995899554822) true).map Grid.toRows)
private def box27686_5_gram473_right : Option (Grid 12) := box27686_5_gram473_rightRows.map Grid.ofRows
private theorem box27686_5_gram473_right_eq : splitChild? row27686Orientation.signs box27686_5_gram473_run0 0 0 3 7 (83995899554822) true = box27686_5_gram473_right := by decide +kernel

private theorem box27686_5_gram474_run : box27686_5_gram473_left.bind (run row27686Orientation.signs 0 0x0) = box27686_5_gram473_left :=
  run_from_zero row27686Orientation.signs 0 box27686_5_gram473_left

private def box27686_5_gram474_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram473_left 0 0 1 7 (-87017731008460) false).map Grid.toRows)
private def box27686_5_gram474_left : Option (Grid 12) := box27686_5_gram474_leftRows.map Grid.ofRows
private theorem box27686_5_gram474_left_eq : splitChild? row27686Orientation.signs box27686_5_gram473_left 0 0 1 7 (-87017731008460) false = box27686_5_gram474_left := by decide +kernel

private def box27686_5_gram474_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram473_left 0 0 1 7 (-87017731008460) true).map Grid.toRows)
private def box27686_5_gram474_right : Option (Grid 12) := box27686_5_gram474_rightRows.map Grid.ofRows
private theorem box27686_5_gram474_right_eq : splitChild? row27686Orientation.signs box27686_5_gram473_left 0 0 1 7 (-87017731008460) true = box27686_5_gram474_right := by decide +kernel

private def box27686_5_gram475_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram474_left.bind (run row27686Orientation.signs 3 0x437197317031))).map Grid.toRows)
private def box27686_5_gram475_run0 : Option (Grid 12) := box27686_5_gram475_run0Rows.map Grid.ofRows
private theorem box27686_5_gram475_run0_eq : (box27686_5_gram474_left.bind (run row27686Orientation.signs 3 0x437197317031)) = box27686_5_gram475_run0 := by decide +kernel

private theorem box27686_5_gram475_run : box27686_5_gram474_left.bind (run row27686Orientation.signs 3 0x437197317031) = box27686_5_gram475_run0 :=
  box27686_5_gram475_run0_eq

private def box27686_5_gram475_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram475_run0 0 0 1 10 (87017731008459) false).map Grid.toRows)
private def box27686_5_gram475_left : Option (Grid 12) := box27686_5_gram475_leftRows.map Grid.ofRows
private theorem box27686_5_gram475_left_eq : splitChild? row27686Orientation.signs box27686_5_gram475_run0 0 0 1 10 (87017731008459) false = box27686_5_gram475_left := by decide +kernel

private def box27686_5_gram475_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram475_run0 0 0 1 10 (87017731008459) true).map Grid.toRows)
private def box27686_5_gram475_right : Option (Grid 12) := box27686_5_gram475_rightRows.map Grid.ofRows
private theorem box27686_5_gram475_right_eq : splitChild? row27686Orientation.signs box27686_5_gram475_run0 0 0 1 10 (87017731008459) true = box27686_5_gram475_right := by decide +kernel

private def box27686_5_gram476_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram475_left.bind (run row27686Orientation.signs 9 0xa341403143714351a051507375a154a1a471))).map Grid.toRows)
private def box27686_5_gram476_run0 : Option (Grid 12) := box27686_5_gram476_run0Rows.map Grid.ofRows
private theorem box27686_5_gram476_run0_eq : (box27686_5_gram475_left.bind (run row27686Orientation.signs 9 0xa341403143714351a051507375a154a1a471)) = box27686_5_gram476_run0 := by decide +kernel

private theorem box27686_5_gram476_run : box27686_5_gram475_left.bind (run row27686Orientation.signs 9 0xa341403143714351a051507375a154a1a471) = box27686_5_gram476_run0 :=
  box27686_5_gram476_run0_eq

private def box27686_5_gram476_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram476_run0 0 0 3 7 (71905870424373) false).map Grid.toRows)
private def box27686_5_gram476_left : Option (Grid 12) := box27686_5_gram476_leftRows.map Grid.ofRows
private theorem box27686_5_gram476_left_eq : splitChild? row27686Orientation.signs box27686_5_gram476_run0 0 0 3 7 (71905870424373) false = box27686_5_gram476_left := by decide +kernel

private def box27686_5_gram476_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram476_run0 0 0 3 7 (71905870424373) true).map Grid.toRows)
private def box27686_5_gram476_right : Option (Grid 12) := box27686_5_gram476_rightRows.map Grid.ofRows
private theorem box27686_5_gram476_right_eq : splitChild? row27686Orientation.signs box27686_5_gram476_run0 0 0 3 7 (71905870424373) true = box27686_5_gram476_right := by decide +kernel

private def box27686_5_gram477_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram476_left.bind (run row27686Orientation.signs 11 0x817484938473817387a19871974087a39173a3714371))).map Grid.toRows)
private def box27686_5_gram477_run0 : Option (Grid 12) := box27686_5_gram477_run0Rows.map Grid.ofRows
private theorem box27686_5_gram477_run0_eq : (box27686_5_gram476_left.bind (run row27686Orientation.signs 11 0x817484938473817387a19871974087a39173a3714371)) = box27686_5_gram477_run0 := by decide +kernel

private theorem box27686_5_gram477_run : box27686_5_gram476_left.bind (run row27686Orientation.signs 11 0x817484938473817387a19871974087a39173a3714371) = box27686_5_gram477_run0 :=
  box27686_5_gram477_run0_eq

def box27686_5_gram477 : Tree 12 := .close 11 0x817484938473817387a19871974087a39173a3714371
private theorem box27686_5_gram477_checked : box27686_5_gram477.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram476_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram477_run (by decide +kernel)

private def box27686_5_gram478_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram476_right.bind (run row27686Orientation.signs 16 0x879387a1984184a09840974084a787a384939173a0738073a371437187317031))).map Grid.toRows)
private def box27686_5_gram478_run0 : Option (Grid 12) := box27686_5_gram478_run0Rows.map Grid.ofRows
private theorem box27686_5_gram478_run0_eq : (box27686_5_gram476_right.bind (run row27686Orientation.signs 16 0x879387a1984184a09840974084a787a384939173a0738073a371437187317031)) = box27686_5_gram478_run0 := by decide +kernel

private theorem box27686_5_gram478_run : box27686_5_gram476_right.bind (run row27686Orientation.signs 16 0x879387a1984184a09840974084a787a384939173a0738073a371437187317031) = box27686_5_gram478_run0 :=
  box27686_5_gram478_run0_eq

def box27686_5_gram478 : Tree 12 := .close 16 0x879387a1984184a09840974084a787a384939173a0738073a371437187317031
private theorem box27686_5_gram478_checked : box27686_5_gram478.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram476_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram478_run (by decide +kernel)

def box27686_5_gram476 : Tree 12 := .split 9 0xa341403143714351a051507375a154a1a471 3 7 (71905870424373) box27686_5_gram477 box27686_5_gram478
private theorem box27686_5_gram476_checked : box27686_5_gram476.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram475_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram476_run box27686_5_gram476_left_eq box27686_5_gram476_right_eq box27686_5_gram477_checked box27686_5_gram478_checked

private def box27686_5_gram479_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram475_right.bind (run row27686Orientation.signs 9 0xa34140314351a051507375a154a1a471a941))).map Grid.toRows)
private def box27686_5_gram479_run0 : Option (Grid 12) := box27686_5_gram479_run0Rows.map Grid.ofRows
private theorem box27686_5_gram479_run0_eq : (box27686_5_gram475_right.bind (run row27686Orientation.signs 9 0xa34140314351a051507375a154a1a471a941)) = box27686_5_gram479_run0 := by decide +kernel

private theorem box27686_5_gram479_run : box27686_5_gram475_right.bind (run row27686Orientation.signs 9 0xa34140314351a051507375a154a1a471a941) = box27686_5_gram479_run0 :=
  box27686_5_gram479_run0_eq

private def box27686_5_gram479_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram479_run0 0 0 3 7 (71905870424373) false).map Grid.toRows)
private def box27686_5_gram479_left : Option (Grid 12) := box27686_5_gram479_leftRows.map Grid.ofRows
private theorem box27686_5_gram479_left_eq : splitChild? row27686Orientation.signs box27686_5_gram479_run0 0 0 3 7 (71905870424373) false = box27686_5_gram479_left := by decide +kernel

private def box27686_5_gram479_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram479_run0 0 0 3 7 (71905870424373) true).map Grid.toRows)
private def box27686_5_gram479_right : Option (Grid 12) := box27686_5_gram479_rightRows.map Grid.ofRows
private theorem box27686_5_gram479_right_eq : splitChild? row27686Orientation.signs box27686_5_gram479_run0 0 0 3 7 (71905870424373) true = box27686_5_gram479_right := by decide +kernel

private def box27686_5_gram480_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram479_left.bind (run row27686Orientation.signs 15 0x90a8a983807387a1a341a940984084a787a38493a0738073a37143717031))).map Grid.toRows)
private def box27686_5_gram480_run0 : Option (Grid 12) := box27686_5_gram480_run0Rows.map Grid.ofRows
private theorem box27686_5_gram480_run0_eq : (box27686_5_gram479_left.bind (run row27686Orientation.signs 15 0x90a8a983807387a1a341a940984084a787a38493a0738073a37143717031)) = box27686_5_gram480_run0 := by decide +kernel

private theorem box27686_5_gram480_run : box27686_5_gram479_left.bind (run row27686Orientation.signs 15 0x90a8a983807387a1a341a940984084a787a38493a0738073a37143717031) = box27686_5_gram480_run0 :=
  box27686_5_gram480_run0_eq

def box27686_5_gram480 : Tree 12 := .close 15 0x90a8a983807387a1a341a940984084a787a38493a0738073a37143717031
private theorem box27686_5_gram480_checked : box27686_5_gram480.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram479_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram480_run (by decide +kernel)

private def box27686_5_gram481_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram479_right.bind (run row27686Orientation.signs 16 0x9074978387a19841403187a084a0984084a784939173a0738073437187317031))).map Grid.toRows)
private def box27686_5_gram481_run0 : Option (Grid 12) := box27686_5_gram481_run0Rows.map Grid.ofRows
private theorem box27686_5_gram481_run0_eq : (box27686_5_gram479_right.bind (run row27686Orientation.signs 16 0x9074978387a19841403187a084a0984084a784939173a0738073437187317031)) = box27686_5_gram481_run0 := by decide +kernel

private theorem box27686_5_gram481_run : box27686_5_gram479_right.bind (run row27686Orientation.signs 16 0x9074978387a19841403187a084a0984084a784939173a0738073437187317031) = box27686_5_gram481_run0 :=
  box27686_5_gram481_run0_eq

def box27686_5_gram481 : Tree 12 := .close 16 0x9074978387a19841403187a084a0984084a784939173a0738073437187317031
private theorem box27686_5_gram481_checked : box27686_5_gram481.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram479_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram481_run (by decide +kernel)

def box27686_5_gram479 : Tree 12 := .split 9 0xa34140314351a051507375a154a1a471a941 3 7 (71905870424373) box27686_5_gram480 box27686_5_gram481
private theorem box27686_5_gram479_checked : box27686_5_gram479.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram475_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram479_run box27686_5_gram479_left_eq box27686_5_gram479_right_eq box27686_5_gram480_checked box27686_5_gram481_checked

def box27686_5_gram475 : Tree 12 := .split 3 0x437197317031 1 10 (87017731008459) box27686_5_gram476 box27686_5_gram479
private theorem box27686_5_gram475_checked : box27686_5_gram475.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram474_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram475_run box27686_5_gram475_left_eq box27686_5_gram475_right_eq box27686_5_gram476_checked box27686_5_gram479_checked

private def box27686_5_gram482_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram474_right.bind (run row27686Orientation.signs 2 0x84717031))).map Grid.toRows)
private def box27686_5_gram482_run0 : Option (Grid 12) := box27686_5_gram482_run0Rows.map Grid.ofRows
private theorem box27686_5_gram482_run0_eq : (box27686_5_gram474_right.bind (run row27686Orientation.signs 2 0x84717031)) = box27686_5_gram482_run0 := by decide +kernel

private theorem box27686_5_gram482_run : box27686_5_gram474_right.bind (run row27686Orientation.signs 2 0x84717031) = box27686_5_gram482_run0 :=
  box27686_5_gram482_run0_eq

private def box27686_5_gram482_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram482_run0 0 0 1 10 (87017731008459) false).map Grid.toRows)
private def box27686_5_gram482_left : Option (Grid 12) := box27686_5_gram482_leftRows.map Grid.ofRows
private theorem box27686_5_gram482_left_eq : splitChild? row27686Orientation.signs box27686_5_gram482_run0 0 0 1 10 (87017731008459) false = box27686_5_gram482_left := by decide +kernel

private def box27686_5_gram482_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram482_run0 0 0 1 10 (87017731008459) true).map Grid.toRows)
private def box27686_5_gram482_right : Option (Grid 12) := box27686_5_gram482_rightRows.map Grid.ofRows
private theorem box27686_5_gram482_right_eq : splitChild? row27686Orientation.signs box27686_5_gram482_run0 0 0 1 10 (87017731008459) true = box27686_5_gram482_right := by decide +kernel

private def box27686_5_gram483_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram482_left.bind (run row27686Orientation.signs 8 0x87418490984084a78173807387a1a471))).map Grid.toRows)
private def box27686_5_gram483_run0 : Option (Grid 12) := box27686_5_gram483_run0Rows.map Grid.ofRows
private theorem box27686_5_gram483_run0_eq : (box27686_5_gram482_left.bind (run row27686Orientation.signs 8 0x87418490984084a78173807387a1a471)) = box27686_5_gram483_run0 := by decide +kernel

private theorem box27686_5_gram483_run : box27686_5_gram482_left.bind (run row27686Orientation.signs 8 0x87418490984084a78173807387a1a471) = box27686_5_gram483_run0 :=
  box27686_5_gram483_run0_eq

def box27686_5_gram483 : Tree 12 := .close 8 0x87418490984084a78173807387a1a471
private theorem box27686_5_gram483_checked : box27686_5_gram483.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram482_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram483_run (by decide +kernel)

private def box27686_5_gram484_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram482_right.bind (run row27686Orientation.signs 2 0x435154a1))).map Grid.toRows)
private def box27686_5_gram484_run0 : Option (Grid 12) := box27686_5_gram484_run0Rows.map Grid.ofRows
private theorem box27686_5_gram484_run0_eq : (box27686_5_gram482_right.bind (run row27686Orientation.signs 2 0x435154a1)) = box27686_5_gram484_run0 := by decide +kernel

private theorem box27686_5_gram484_run : box27686_5_gram482_right.bind (run row27686Orientation.signs 2 0x435154a1) = box27686_5_gram484_run0 :=
  box27686_5_gram484_run0_eq

private def box27686_5_gram484_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram484_run0 0 0 3 7 (71905870424373) false).map Grid.toRows)
private def box27686_5_gram484_left : Option (Grid 12) := box27686_5_gram484_leftRows.map Grid.ofRows
private theorem box27686_5_gram484_left_eq : splitChild? row27686Orientation.signs box27686_5_gram484_run0 0 0 3 7 (71905870424373) false = box27686_5_gram484_left := by decide +kernel

private def box27686_5_gram484_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram484_run0 0 0 3 7 (71905870424373) true).map Grid.toRows)
private def box27686_5_gram484_right : Option (Grid 12) := box27686_5_gram484_rightRows.map Grid.ofRows
private theorem box27686_5_gram484_right_eq : splitChild? row27686Orientation.signs box27686_5_gram484_run0 0 0 3 7 (71905870424373) true = box27686_5_gram484_right := by decide +kernel

private def box27686_5_gram485_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram484_left.bind (run row27686Orientation.signs 11 0x81748741849098408473807387a1403187a3a3714371))).map Grid.toRows)
private def box27686_5_gram485_run0 : Option (Grid 12) := box27686_5_gram485_run0Rows.map Grid.ofRows
private theorem box27686_5_gram485_run0_eq : (box27686_5_gram484_left.bind (run row27686Orientation.signs 11 0x81748741849098408473807387a1403187a3a3714371)) = box27686_5_gram485_run0 := by decide +kernel

private theorem box27686_5_gram485_run : box27686_5_gram484_left.bind (run row27686Orientation.signs 11 0x81748741849098408473807387a1403187a3a3714371) = box27686_5_gram485_run0 :=
  box27686_5_gram485_run0_eq

def box27686_5_gram485 : Tree 12 := .close 11 0x81748741849098408473807387a1403187a3a3714371
private theorem box27686_5_gram485_checked : box27686_5_gram485.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram484_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram485_run (by decide +kernel)

private def box27686_5_gram486_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram484_right.bind (run row27686Orientation.signs 11 0x81748741849098408473807387a1403187a3a3714371))).map Grid.toRows)
private def box27686_5_gram486_run0 : Option (Grid 12) := box27686_5_gram486_run0Rows.map Grid.ofRows
private theorem box27686_5_gram486_run0_eq : (box27686_5_gram484_right.bind (run row27686Orientation.signs 11 0x81748741849098408473807387a1403187a3a3714371)) = box27686_5_gram486_run0 := by decide +kernel

private theorem box27686_5_gram486_run : box27686_5_gram484_right.bind (run row27686Orientation.signs 11 0x81748741849098408473807387a1403187a3a3714371) = box27686_5_gram486_run0 :=
  box27686_5_gram486_run0_eq

def box27686_5_gram486 : Tree 12 := .close 11 0x81748741849098408473807387a1403187a3a3714371
private theorem box27686_5_gram486_checked : box27686_5_gram486.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram484_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram486_run (by decide +kernel)

def box27686_5_gram484 : Tree 12 := .split 2 0x435154a1 3 7 (71905870424373) box27686_5_gram485 box27686_5_gram486
private theorem box27686_5_gram484_checked : box27686_5_gram484.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram482_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram484_run box27686_5_gram484_left_eq box27686_5_gram484_right_eq box27686_5_gram485_checked box27686_5_gram486_checked

def box27686_5_gram482 : Tree 12 := .split 2 0x84717031 1 10 (87017731008459) box27686_5_gram483 box27686_5_gram484
private theorem box27686_5_gram482_checked : box27686_5_gram482.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram474_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram482_run box27686_5_gram482_left_eq box27686_5_gram482_right_eq box27686_5_gram483_checked box27686_5_gram484_checked

def box27686_5_gram474 : Tree 12 := .split 0 0x0 1 7 (-87017731008460) box27686_5_gram475 box27686_5_gram482
private theorem box27686_5_gram474_checked : box27686_5_gram474.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram473_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram474_run box27686_5_gram474_left_eq box27686_5_gram474_right_eq box27686_5_gram475_checked box27686_5_gram482_checked

private def box27686_5_gram487_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram473_right.bind (run row27686Orientation.signs 4 0x3210a94121303271))).map Grid.toRows)
private def box27686_5_gram487_run0 : Option (Grid 12) := box27686_5_gram487_run0Rows.map Grid.ofRows
private theorem box27686_5_gram487_run0_eq : (box27686_5_gram473_right.bind (run row27686Orientation.signs 4 0x3210a94121303271)) = box27686_5_gram487_run0 := by decide +kernel

private theorem box27686_5_gram487_run : box27686_5_gram473_right.bind (run row27686Orientation.signs 4 0x3210a94121303271) = box27686_5_gram487_run0 :=
  box27686_5_gram487_run0_eq

private def box27686_5_gram487_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram487_run0 0 0 1 7 (-87017731008460) false).map Grid.toRows)
private def box27686_5_gram487_left : Option (Grid 12) := box27686_5_gram487_leftRows.map Grid.ofRows
private theorem box27686_5_gram487_left_eq : splitChild? row27686Orientation.signs box27686_5_gram487_run0 0 0 1 7 (-87017731008460) false = box27686_5_gram487_left := by decide +kernel

private def box27686_5_gram487_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram487_run0 0 0 1 7 (-87017731008460) true).map Grid.toRows)
private def box27686_5_gram487_right : Option (Grid 12) := box27686_5_gram487_rightRows.map Grid.ofRows
private theorem box27686_5_gram487_right_eq : splitChild? row27686Orientation.signs box27686_5_gram487_run0 0 0 1 7 (-87017731008460) true = box27686_5_gram487_right := by decide +kernel

private def box27686_5_gram488_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram487_left.bind (run row27686Orientation.signs 32 0x87a1874184a0849090a881a780a4807387a282a1874184a08490a94098408273a0738073a32187a084a0a4903210a983a073a2714031a32198a08490a940984021303210a983a073a27143514031a321984021303210849380735471a2714351a0517051983082302130321084a7a27321738073507375a1a47154714371327187317031))).map Grid.toRows)
private def box27686_5_gram488_run0 : Option (Grid 12) := box27686_5_gram488_run0Rows.map Grid.ofRows
private theorem box27686_5_gram488_run0_eq : (box27686_5_gram487_left.bind (run row27686Orientation.signs 32 0x87a1874184a0849090a881a780a4807387a282a1874184a08490a94098408273a0738073a32187a084a0a4903210a983a073a2714031a32198a08490a940984021303210a983a073a27143514031a321984021303210849380735471a2714351a0517051983082302130321084a7a27321738073507375a1a47154714371327187317031)) = box27686_5_gram488_run0 := by decide +kernel

private def box27686_5_gram488_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram488_run0.bind (run row27686Orientation.signs 32 0x87a1874184a0849090a881a780a4807387a282a1874184a08490a94098408273a0738073a32187a084a0a4903210a983a073a2714031a32198a08490a940984021303210))).map Grid.toRows)
private def box27686_5_gram488_run32 : Option (Grid 12) := box27686_5_gram488_run32Rows.map Grid.ofRows
private theorem box27686_5_gram488_run32_eq : (box27686_5_gram488_run0.bind (run row27686Orientation.signs 32 0x87a1874184a0849090a881a780a4807387a282a1874184a08490a94098408273a0738073a32187a084a0a4903210a983a073a2714031a32198a08490a940984021303210)) = box27686_5_gram488_run32 := by decide +kernel

private def box27686_5_gram488_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram488_run32.bind (run row27686Orientation.signs 2 0x87a18741))).map Grid.toRows)
private def box27686_5_gram488_run64 : Option (Grid 12) := box27686_5_gram488_run64Rows.map Grid.ofRows
private theorem box27686_5_gram488_run64_eq : (box27686_5_gram488_run32.bind (run row27686Orientation.signs 2 0x87a18741)) = box27686_5_gram488_run64 := by decide +kernel

private theorem box27686_5_gram488_run : box27686_5_gram487_left.bind (run row27686Orientation.signs 66 0x87a1874184a0849090a881a780a4807387a282a1874184a08490a94098408273a0738073a32187a084a0a4903210a983a073a2714031a32198a08490a940984021303210a983a073a27143514031a321984021303210849380735471a2714351a0517051983082302130321084a7a27321738073507375a1a47154714371327187317031) = box27686_5_gram488_run64 :=
  run_from_eq row27686Orientation.signs 32 34 0x87a1874184a0849090a881a780a4807387a282a1874184a08490a94098408273a0738073a32187a084a0a4903210a983a073a2714031a32198a08490a940984021303210a983a073a27143514031a321984021303210849380735471a2714351a0517051983082302130321084a7a27321738073507375a1a47154714371327187317031 box27686_5_gram488_run0_eq (run_from_eq row27686Orientation.signs 32 2 0x87a1874184a0849090a881a780a4807387a282a1874184a08490a94098408273a0738073a32187a084a0a4903210a983a073a2714031a32198a08490a940984021303210 box27686_5_gram488_run32_eq (box27686_5_gram488_run64_eq))

def box27686_5_gram488 : Tree 12 := .close 66 0x87a1874184a0849090a881a780a4807387a282a1874184a08490a94098408273a0738073a32187a084a0a4903210a983a073a2714031a32198a08490a940984021303210a983a073a27143514031a321984021303210849380735471a2714351a0517051983082302130321084a7a27321738073507375a1a47154714371327187317031
private theorem box27686_5_gram488_checked : box27686_5_gram488.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram487_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram488_run (by decide +kernel)

private def box27686_5_gram489_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram487_right.bind (run row27686Orientation.signs 4 0x8073437187317031))).map Grid.toRows)
private def box27686_5_gram489_run0 : Option (Grid 12) := box27686_5_gram489_run0Rows.map Grid.ofRows
private theorem box27686_5_gram489_run0_eq : (box27686_5_gram487_right.bind (run row27686Orientation.signs 4 0x8073437187317031)) = box27686_5_gram489_run0 := by decide +kernel

private theorem box27686_5_gram489_run : box27686_5_gram487_right.bind (run row27686Orientation.signs 4 0x8073437187317031) = box27686_5_gram489_run0 :=
  box27686_5_gram489_run0_eq

private def box27686_5_gram489_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram489_run0 0 0 1 10 (87017731008459) false).map Grid.toRows)
private def box27686_5_gram489_left : Option (Grid 12) := box27686_5_gram489_leftRows.map Grid.ofRows
private theorem box27686_5_gram489_left_eq : splitChild? row27686Orientation.signs box27686_5_gram489_run0 0 0 1 10 (87017731008459) false = box27686_5_gram489_left := by decide +kernel

private def box27686_5_gram489_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram489_run0 0 0 1 10 (87017731008459) true).map Grid.toRows)
private def box27686_5_gram489_right : Option (Grid 12) := box27686_5_gram489_rightRows.map Grid.ofRows
private theorem box27686_5_gram489_right_eq : splitChild? row27686Orientation.signs box27686_5_gram489_run0 0 0 1 10 (87017731008459) true = box27686_5_gram489_right := by decide +kernel

private def box27686_5_gram490_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram489_left.bind (run row27686Orientation.signs 8 0x87418490984084a784938173807387a1))).map Grid.toRows)
private def box27686_5_gram490_run0 : Option (Grid 12) := box27686_5_gram490_run0Rows.map Grid.ofRows
private theorem box27686_5_gram490_run0_eq : (box27686_5_gram489_left.bind (run row27686Orientation.signs 8 0x87418490984084a784938173807387a1)) = box27686_5_gram490_run0 := by decide +kernel

private theorem box27686_5_gram490_run : box27686_5_gram489_left.bind (run row27686Orientation.signs 8 0x87418490984084a784938173807387a1) = box27686_5_gram490_run0 :=
  box27686_5_gram490_run0_eq

def box27686_5_gram490 : Tree 12 := .close 8 0x87418490984084a784938173807387a1
private theorem box27686_5_gram490_checked : box27686_5_gram490.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram489_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram490_run (by decide +kernel)

private def box27686_5_gram491_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram489_right.bind (run row27686Orientation.signs 11 0x98408493a051a34140315073435184a775a154a1a471))).map Grid.toRows)
private def box27686_5_gram491_run0 : Option (Grid 12) := box27686_5_gram491_run0Rows.map Grid.ofRows
private theorem box27686_5_gram491_run0_eq : (box27686_5_gram489_right.bind (run row27686Orientation.signs 11 0x98408493a051a34140315073435184a775a154a1a471)) = box27686_5_gram491_run0 := by decide +kernel

private theorem box27686_5_gram491_run : box27686_5_gram489_right.bind (run row27686Orientation.signs 11 0x98408493a051a34140315073435184a775a154a1a471) = box27686_5_gram491_run0 :=
  box27686_5_gram491_run0_eq

private def box27686_5_gram491_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram491_run0 0 0 3 7 (96085928685271) false).map Grid.toRows)
private def box27686_5_gram491_left : Option (Grid 12) := box27686_5_gram491_leftRows.map Grid.ofRows
private theorem box27686_5_gram491_left_eq : splitChild? row27686Orientation.signs box27686_5_gram491_run0 0 0 3 7 (96085928685271) false = box27686_5_gram491_left := by decide +kernel

private def box27686_5_gram491_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram491_run0 0 0 3 7 (96085928685271) true).map Grid.toRows)
private def box27686_5_gram491_right : Option (Grid 12) := box27686_5_gram491_rightRows.map Grid.ofRows
private theorem box27686_5_gram491_right_eq : splitChild? row27686Orientation.signs box27686_5_gram491_run0 0 0 3 7 (96085928685271) true = box27686_5_gram491_right := by decide +kernel

private def box27686_5_gram492_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram491_left.bind (run row27686Orientation.signs 17 0xa48184a0a4908493a9838073403198a0a940984087a3a983a0738073a37143717031))).map Grid.toRows)
private def box27686_5_gram492_run0 : Option (Grid 12) := box27686_5_gram492_run0Rows.map Grid.ofRows
private theorem box27686_5_gram492_run0_eq : (box27686_5_gram491_left.bind (run row27686Orientation.signs 17 0xa48184a0a4908493a9838073403198a0a940984087a3a983a0738073a37143717031)) = box27686_5_gram492_run0 := by decide +kernel

private theorem box27686_5_gram492_run : box27686_5_gram491_left.bind (run row27686Orientation.signs 17 0xa48184a0a4908493a9838073403198a0a940984087a3a983a0738073a37143717031) = box27686_5_gram492_run0 :=
  box27686_5_gram492_run0_eq

private def box27686_5_gram492_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram492_run0 0 0 1 7 (-75229885023375) false).map Grid.toRows)
private def box27686_5_gram492_left : Option (Grid 12) := box27686_5_gram492_leftRows.map Grid.ofRows
private theorem box27686_5_gram492_left_eq : splitChild? row27686Orientation.signs box27686_5_gram492_run0 0 0 1 7 (-75229885023375) false = box27686_5_gram492_left := by decide +kernel

private def box27686_5_gram492_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram492_run0 0 0 1 7 (-75229885023375) true).map Grid.toRows)
private def box27686_5_gram492_right : Option (Grid 12) := box27686_5_gram492_rightRows.map Grid.ofRows
private theorem box27686_5_gram492_right_eq : splitChild? row27686Orientation.signs box27686_5_gram492_run0 0 0 1 7 (-75229885023375) true = box27686_5_gram492_right := by decide +kernel

private def box27686_5_gram493_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram492_left.bind (run row27686Orientation.signs 5 0xa084804384a1a4714371))).map Grid.toRows)
private def box27686_5_gram493_run0 : Option (Grid 12) := box27686_5_gram493_run0Rows.map Grid.ofRows
private theorem box27686_5_gram493_run0_eq : (box27686_5_gram492_left.bind (run row27686Orientation.signs 5 0xa084804384a1a4714371)) = box27686_5_gram493_run0 := by decide +kernel

private theorem box27686_5_gram493_run : box27686_5_gram492_left.bind (run row27686Orientation.signs 5 0xa084804384a1a4714371) = box27686_5_gram493_run0 :=
  box27686_5_gram493_run0_eq

def box27686_5_gram493 : Tree 12 := .close 5 0xa084804384a1a4714371
private theorem box27686_5_gram493_checked : box27686_5_gram493.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram492_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram493_run (by decide +kernel)

private def box27686_5_gram494_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram492_right.bind (run row27686Orientation.signs 10 0x40a940a5a094a0848493a983a4715471a3714371))).map Grid.toRows)
private def box27686_5_gram494_run0 : Option (Grid 12) := box27686_5_gram494_run0Rows.map Grid.ofRows
private theorem box27686_5_gram494_run0_eq : (box27686_5_gram492_right.bind (run row27686Orientation.signs 10 0x40a940a5a094a0848493a983a4715471a3714371)) = box27686_5_gram494_run0 := by decide +kernel

private theorem box27686_5_gram494_run : box27686_5_gram492_right.bind (run row27686Orientation.signs 10 0x40a940a5a094a0848493a983a4715471a3714371) = box27686_5_gram494_run0 :=
  box27686_5_gram494_run0_eq

def box27686_5_gram494 : Tree 12 := .close 10 0x40a940a5a094a0848493a983a4715471a3714371
private theorem box27686_5_gram494_checked : box27686_5_gram494.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram492_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram494_run (by decide +kernel)

def box27686_5_gram492 : Tree 12 := .split 17 0xa48184a0a4908493a9838073403198a0a940984087a3a983a0738073a37143717031 1 7 (-75229885023375) box27686_5_gram493 box27686_5_gram494
private theorem box27686_5_gram492_checked : box27686_5_gram492.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram491_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram492_run box27686_5_gram492_left_eq box27686_5_gram492_right_eq box27686_5_gram493_checked box27686_5_gram494_checked

private def box27686_5_gram495_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram491_right.bind (run row27686Orientation.signs 14 0x917497839183817387a198a087a0a940a9839173a0738073a3717031))).map Grid.toRows)
private def box27686_5_gram495_run0 : Option (Grid 12) := box27686_5_gram495_run0Rows.map Grid.ofRows
private theorem box27686_5_gram495_run0_eq : (box27686_5_gram491_right.bind (run row27686Orientation.signs 14 0x917497839183817387a198a087a0a940a9839173a0738073a3717031)) = box27686_5_gram495_run0 := by decide +kernel

private theorem box27686_5_gram495_run : box27686_5_gram491_right.bind (run row27686Orientation.signs 14 0x917497839183817387a198a087a0a940a9839173a0738073a3717031) = box27686_5_gram495_run0 :=
  box27686_5_gram495_run0_eq

def box27686_5_gram495 : Tree 12 := .close 14 0x917497839183817387a198a087a0a940a9839173a0738073a3717031
private theorem box27686_5_gram495_checked : box27686_5_gram495.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram491_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram495_run (by decide +kernel)

def box27686_5_gram491 : Tree 12 := .split 11 0x98408493a051a34140315073435184a775a154a1a471 3 7 (96085928685271) box27686_5_gram492 box27686_5_gram495
private theorem box27686_5_gram491_checked : box27686_5_gram491.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram489_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram491_run box27686_5_gram491_left_eq box27686_5_gram491_right_eq box27686_5_gram492_checked box27686_5_gram495_checked

def box27686_5_gram489 : Tree 12 := .split 4 0x8073437187317031 1 10 (87017731008459) box27686_5_gram490 box27686_5_gram491
private theorem box27686_5_gram489_checked : box27686_5_gram489.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram487_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram489_run box27686_5_gram489_left_eq box27686_5_gram489_right_eq box27686_5_gram490_checked box27686_5_gram491_checked

def box27686_5_gram487 : Tree 12 := .split 4 0x3210a94121303271 1 7 (-87017731008460) box27686_5_gram488 box27686_5_gram489
private theorem box27686_5_gram487_checked : box27686_5_gram487.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram473_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram487_run box27686_5_gram487_left_eq box27686_5_gram487_right_eq box27686_5_gram488_checked box27686_5_gram489_checked

def box27686_5_gram473 : Tree 12 := .split 2 0x75a1a471 3 7 (83995899554822) box27686_5_gram474 box27686_5_gram487
private theorem box27686_5_gram473_checked : box27686_5_gram473.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram461_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram473_run box27686_5_gram473_left_eq box27686_5_gram473_right_eq box27686_5_gram474_checked box27686_5_gram487_checked

def box27686_5_gram461 : Tree 12 := .split 0 0x0 1 10 (63442039038289) box27686_5_gram462 box27686_5_gram473
theorem box27686_5_gram461_checked : box27686_5_gram461.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram460_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram461_run box27686_5_gram461_left_eq box27686_5_gram461_right_eq box27686_5_gram462_checked box27686_5_gram473_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
