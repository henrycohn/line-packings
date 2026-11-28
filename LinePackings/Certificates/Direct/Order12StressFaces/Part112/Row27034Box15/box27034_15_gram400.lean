module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box15.Bounds

/-! # Gram checks for row 27034 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27034_15_gram400_run : box27034_15_gram152_right.bind (run row27034Orientation.signs 0 0x0) = box27034_15_gram152_right :=
  run_from_zero row27034Orientation.signs 0 box27034_15_gram152_right

private def box27034_15_gram400_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram152_right 0 0 0 6 (119787614801520) false).map Grid.toRows)
private def box27034_15_gram400_left : Option (Grid 12) := box27034_15_gram400_leftRows.map Grid.ofRows
private theorem box27034_15_gram400_left_eq : splitChild? row27034Orientation.signs box27034_15_gram152_right 0 0 0 6 (119787614801520) false = box27034_15_gram400_left := by decide +kernel

private def box27034_15_gram400_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram152_right 0 0 0 6 (119787614801520) true).map Grid.toRows)
private def box27034_15_gram400_right : Option (Grid 12) := box27034_15_gram400_rightRows.map Grid.ofRows
private theorem box27034_15_gram400_right_eq : splitChild? row27034Orientation.signs box27034_15_gram152_right 0 0 0 6 (119787614801520) true = box27034_15_gram400_right := by decide +kernel

private def box27034_15_gram401_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram400_left.bind (run row27034Orientation.signs 1 0x6320))).map Grid.toRows)
private def box27034_15_gram401_run0 : Option (Grid 12) := box27034_15_gram401_run0Rows.map Grid.ofRows
private theorem box27034_15_gram401_run0_eq : (box27034_15_gram400_left.bind (run row27034Orientation.signs 1 0x6320)) = box27034_15_gram401_run0 := by decide +kernel

private theorem box27034_15_gram401_run : box27034_15_gram400_left.bind (run row27034Orientation.signs 1 0x6320) = box27034_15_gram401_run0 :=
  box27034_15_gram401_run0_eq

private def box27034_15_gram401_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram401_run0 0 0 4 6 (-119787614801521) false).map Grid.toRows)
private def box27034_15_gram401_left : Option (Grid 12) := box27034_15_gram401_leftRows.map Grid.ofRows
private theorem box27034_15_gram401_left_eq : splitChild? row27034Orientation.signs box27034_15_gram401_run0 0 0 4 6 (-119787614801521) false = box27034_15_gram401_left := by decide +kernel

private def box27034_15_gram401_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram401_run0 0 0 4 6 (-119787614801521) true).map Grid.toRows)
private def box27034_15_gram401_right : Option (Grid 12) := box27034_15_gram401_rightRows.map Grid.ofRows
private theorem box27034_15_gram401_right_eq : splitChild? row27034Orientation.signs box27034_15_gram401_run0 0 0 4 6 (-119787614801521) true = box27034_15_gram401_right := by decide +kernel

private theorem box27034_15_gram402_run : box27034_15_gram401_left.bind (run row27034Orientation.signs 0 0x0) = box27034_15_gram401_left :=
  run_from_zero row27034Orientation.signs 0 box27034_15_gram401_left

private def box27034_15_gram402_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram401_left 0 0 0 11 (163348515599410) false).map Grid.toRows)
private def box27034_15_gram402_left : Option (Grid 12) := box27034_15_gram402_leftRows.map Grid.ofRows
private theorem box27034_15_gram402_left_eq : splitChild? row27034Orientation.signs box27034_15_gram401_left 0 0 0 11 (163348515599410) false = box27034_15_gram402_left := by decide +kernel

private def box27034_15_gram402_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram401_left 0 0 0 11 (163348515599410) true).map Grid.toRows)
private def box27034_15_gram402_right : Option (Grid 12) := box27034_15_gram402_rightRows.map Grid.ofRows
private theorem box27034_15_gram402_right_eq : splitChild? row27034Orientation.signs box27034_15_gram401_left 0 0 0 11 (163348515599410) true = box27034_15_gram402_right := by decide +kernel

private theorem box27034_15_gram403_run : box27034_15_gram402_left.bind (run row27034Orientation.signs 0 0x0) = box27034_15_gram402_left :=
  run_from_zero row27034Orientation.signs 0 box27034_15_gram402_left

private def box27034_15_gram403_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram402_left 0 0 0 6 (74831993377561) false).map Grid.toRows)
private def box27034_15_gram403_left : Option (Grid 12) := box27034_15_gram403_leftRows.map Grid.ofRows
private theorem box27034_15_gram403_left_eq : splitChild? row27034Orientation.signs box27034_15_gram402_left 0 0 0 6 (74831993377561) false = box27034_15_gram403_left := by decide +kernel

private def box27034_15_gram403_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram402_left 0 0 0 6 (74831993377561) true).map Grid.toRows)
private def box27034_15_gram403_right : Option (Grid 12) := box27034_15_gram403_rightRows.map Grid.ofRows
private theorem box27034_15_gram403_right_eq : splitChild? row27034Orientation.signs box27034_15_gram402_left 0 0 0 6 (74831993377561) true = box27034_15_gram403_right := by decide +kernel

private theorem box27034_15_gram404_run : box27034_15_gram403_left.bind (run row27034Orientation.signs 0 0x0) = box27034_15_gram403_left :=
  run_from_zero row27034Orientation.signs 0 box27034_15_gram403_left

private def box27034_15_gram404_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram403_left 0 0 4 6 (-164743236225480) false).map Grid.toRows)
private def box27034_15_gram404_left : Option (Grid 12) := box27034_15_gram404_leftRows.map Grid.ofRows
private theorem box27034_15_gram404_left_eq : splitChild? row27034Orientation.signs box27034_15_gram403_left 0 0 4 6 (-164743236225480) false = box27034_15_gram404_left := by decide +kernel

private def box27034_15_gram404_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram403_left 0 0 4 6 (-164743236225480) true).map Grid.toRows)
private def box27034_15_gram404_right : Option (Grid 12) := box27034_15_gram404_rightRows.map Grid.ofRows
private theorem box27034_15_gram404_right_eq : splitChild? row27034Orientation.signs box27034_15_gram403_left 0 0 4 6 (-164743236225480) true = box27034_15_gram404_right := by decide +kernel

private def box27034_15_gram405_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram404_left.bind (run row27034Orientation.signs 2 0xb4966394))).map Grid.toRows)
private def box27034_15_gram405_run0 : Option (Grid 12) := box27034_15_gram405_run0Rows.map Grid.ofRows
private theorem box27034_15_gram405_run0_eq : (box27034_15_gram404_left.bind (run row27034Orientation.signs 2 0xb4966394)) = box27034_15_gram405_run0 := by decide +kernel

private theorem box27034_15_gram405_run : box27034_15_gram404_left.bind (run row27034Orientation.signs 2 0xb4966394) = box27034_15_gram405_run0 :=
  box27034_15_gram405_run0_eq

private def box27034_15_gram405_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram405_run0 0 0 0 11 (140173344574395) false).map Grid.toRows)
private def box27034_15_gram405_left : Option (Grid 12) := box27034_15_gram405_leftRows.map Grid.ofRows
private theorem box27034_15_gram405_left_eq : splitChild? row27034Orientation.signs box27034_15_gram405_run0 0 0 0 11 (140173344574395) false = box27034_15_gram405_left := by decide +kernel

private def box27034_15_gram405_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram405_run0 0 0 0 11 (140173344574395) true).map Grid.toRows)
private def box27034_15_gram405_right : Option (Grid 12) := box27034_15_gram405_rightRows.map Grid.ofRows
private theorem box27034_15_gram405_right_eq : splitChild? row27034Orientation.signs box27034_15_gram405_run0 0 0 0 11 (140173344574395) true = box27034_15_gram405_right := by decide +kernel

private def box27034_15_gram406_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram405_left.bind (run row27034Orientation.signs 1 0xb310))).map Grid.toRows)
private def box27034_15_gram406_run0 : Option (Grid 12) := box27034_15_gram406_run0Rows.map Grid.ofRows
private theorem box27034_15_gram406_run0_eq : (box27034_15_gram405_left.bind (run row27034Orientation.signs 1 0xb310)) = box27034_15_gram406_run0 := by decide +kernel

private theorem box27034_15_gram406_run : box27034_15_gram405_left.bind (run row27034Orientation.signs 1 0xb310) = box27034_15_gram406_run0 :=
  box27034_15_gram406_run0_eq

private def box27034_15_gram406_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram406_run0 0 0 0 6 (52354182665581) false).map Grid.toRows)
private def box27034_15_gram406_left : Option (Grid 12) := box27034_15_gram406_leftRows.map Grid.ofRows
private theorem box27034_15_gram406_left_eq : splitChild? row27034Orientation.signs box27034_15_gram406_run0 0 0 0 6 (52354182665581) false = box27034_15_gram406_left := by decide +kernel

private def box27034_15_gram406_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram406_run0 0 0 0 6 (52354182665581) true).map Grid.toRows)
private def box27034_15_gram406_right : Option (Grid 12) := box27034_15_gram406_rightRows.map Grid.ofRows
private theorem box27034_15_gram406_right_eq : splitChild? row27034Orientation.signs box27034_15_gram406_run0 0 0 0 6 (52354182665581) true = box27034_15_gram406_right := by decide +kernel

private theorem box27034_15_gram407_run : box27034_15_gram406_left.bind (run row27034Orientation.signs 0 0x0) = box27034_15_gram406_left :=
  run_from_zero row27034Orientation.signs 0 box27034_15_gram406_left

private def box27034_15_gram407_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram406_left 0 0 4 6 (-187221046937460) false).map Grid.toRows)
private def box27034_15_gram407_left : Option (Grid 12) := box27034_15_gram407_leftRows.map Grid.ofRows
private theorem box27034_15_gram407_left_eq : splitChild? row27034Orientation.signs box27034_15_gram406_left 0 0 4 6 (-187221046937460) false = box27034_15_gram407_left := by decide +kernel

private def box27034_15_gram407_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram406_left 0 0 4 6 (-187221046937460) true).map Grid.toRows)
private def box27034_15_gram407_right : Option (Grid 12) := box27034_15_gram407_rightRows.map Grid.ofRows
private theorem box27034_15_gram407_right_eq : splitChild? row27034Orientation.signs box27034_15_gram406_left 0 0 4 6 (-187221046937460) true = box27034_15_gram407_right := by decide +kernel

private def box27034_15_gram408_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram407_left.bind (run row27034Orientation.signs 5 0xb463b4606340b4966394))).map Grid.toRows)
private def box27034_15_gram408_run0 : Option (Grid 12) := box27034_15_gram408_run0Rows.map Grid.ofRows
private theorem box27034_15_gram408_run0_eq : (box27034_15_gram407_left.bind (run row27034Orientation.signs 5 0xb463b4606340b4966394)) = box27034_15_gram408_run0 := by decide +kernel

private theorem box27034_15_gram408_run : box27034_15_gram407_left.bind (run row27034Orientation.signs 5 0xb463b4606340b4966394) = box27034_15_gram408_run0 :=
  box27034_15_gram408_run0_eq

def box27034_15_gram408 : Tree 12 := .close 5 0xb463b4606340b4966394
private theorem box27034_15_gram408_checked : box27034_15_gram408.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram407_left = true :=
  Tree.checkToFrom_close_eq box27034_15_gram408_run (by decide +kernel)

private def box27034_15_gram409_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram407_right.bind (run row27034Orientation.signs 3 0xb463b4606340))).map Grid.toRows)
private def box27034_15_gram409_run0 : Option (Grid 12) := box27034_15_gram409_run0Rows.map Grid.ofRows
private theorem box27034_15_gram409_run0_eq : (box27034_15_gram407_right.bind (run row27034Orientation.signs 3 0xb463b4606340)) = box27034_15_gram409_run0 := by decide +kernel

private theorem box27034_15_gram409_run : box27034_15_gram407_right.bind (run row27034Orientation.signs 3 0xb463b4606340) = box27034_15_gram409_run0 :=
  box27034_15_gram409_run0_eq

def box27034_15_gram409 : Tree 12 := .close 3 0xb463b4606340
private theorem box27034_15_gram409_checked : box27034_15_gram409.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram407_right = true :=
  Tree.checkToFrom_close_eq box27034_15_gram409_run (by decide +kernel)

def box27034_15_gram407 : Tree 12 := .split 0 0x0 4 6 (-187221046937460) box27034_15_gram408 box27034_15_gram409
private theorem box27034_15_gram407_checked : box27034_15_gram407.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram406_left = true :=
  Tree.checkToFrom_split_eq box27034_15_gram407_run box27034_15_gram407_left_eq box27034_15_gram407_right_eq box27034_15_gram408_checked box27034_15_gram409_checked

private theorem box27034_15_gram410_run : box27034_15_gram406_right.bind (run row27034Orientation.signs 0 0x0) = box27034_15_gram406_right :=
  run_from_zero row27034Orientation.signs 0 box27034_15_gram406_right

private def box27034_15_gram410_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram406_right 0 0 4 6 (-187221046937460) false).map Grid.toRows)
private def box27034_15_gram410_left : Option (Grid 12) := box27034_15_gram410_leftRows.map Grid.ofRows
private theorem box27034_15_gram410_left_eq : splitChild? row27034Orientation.signs box27034_15_gram406_right 0 0 4 6 (-187221046937460) false = box27034_15_gram410_left := by decide +kernel

private def box27034_15_gram410_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram406_right 0 0 4 6 (-187221046937460) true).map Grid.toRows)
private def box27034_15_gram410_right : Option (Grid 12) := box27034_15_gram410_rightRows.map Grid.ofRows
private theorem box27034_15_gram410_right_eq : splitChild? row27034Orientation.signs box27034_15_gram406_right 0 0 4 6 (-187221046937460) true = box27034_15_gram410_right := by decide +kernel

private def box27034_15_gram411_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram410_left.bind (run row27034Orientation.signs 4 0xb364b460b4966394))).map Grid.toRows)
private def box27034_15_gram411_run0 : Option (Grid 12) := box27034_15_gram411_run0Rows.map Grid.ofRows
private theorem box27034_15_gram411_run0_eq : (box27034_15_gram410_left.bind (run row27034Orientation.signs 4 0xb364b460b4966394)) = box27034_15_gram411_run0 := by decide +kernel

private theorem box27034_15_gram411_run : box27034_15_gram410_left.bind (run row27034Orientation.signs 4 0xb364b460b4966394) = box27034_15_gram411_run0 :=
  box27034_15_gram411_run0_eq

def box27034_15_gram411 : Tree 12 := .close 4 0xb364b460b4966394
private theorem box27034_15_gram411_checked : box27034_15_gram411.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram410_left = true :=
  Tree.checkToFrom_close_eq box27034_15_gram411_run (by decide +kernel)

private def box27034_15_gram412_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram410_right.bind (run row27034Orientation.signs 3 0xb463b4606340))).map Grid.toRows)
private def box27034_15_gram412_run0 : Option (Grid 12) := box27034_15_gram412_run0Rows.map Grid.ofRows
private theorem box27034_15_gram412_run0_eq : (box27034_15_gram410_right.bind (run row27034Orientation.signs 3 0xb463b4606340)) = box27034_15_gram412_run0 := by decide +kernel

private theorem box27034_15_gram412_run : box27034_15_gram410_right.bind (run row27034Orientation.signs 3 0xb463b4606340) = box27034_15_gram412_run0 :=
  box27034_15_gram412_run0_eq

def box27034_15_gram412 : Tree 12 := .close 3 0xb463b4606340
private theorem box27034_15_gram412_checked : box27034_15_gram412.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram410_right = true :=
  Tree.checkToFrom_close_eq box27034_15_gram412_run (by decide +kernel)

def box27034_15_gram410 : Tree 12 := .split 0 0x0 4 6 (-187221046937460) box27034_15_gram411 box27034_15_gram412
private theorem box27034_15_gram410_checked : box27034_15_gram410.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram406_right = true :=
  Tree.checkToFrom_split_eq box27034_15_gram410_run box27034_15_gram410_left_eq box27034_15_gram410_right_eq box27034_15_gram411_checked box27034_15_gram412_checked

def box27034_15_gram406 : Tree 12 := .split 1 0xb310 0 6 (52354182665581) box27034_15_gram407 box27034_15_gram410
private theorem box27034_15_gram406_checked : box27034_15_gram406.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram405_left = true :=
  Tree.checkToFrom_split_eq box27034_15_gram406_run box27034_15_gram406_left_eq box27034_15_gram406_right_eq box27034_15_gram407_checked box27034_15_gram410_checked

private def box27034_15_gram413_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram405_right.bind (run row27034Orientation.signs 1 0xb310))).map Grid.toRows)
private def box27034_15_gram413_run0 : Option (Grid 12) := box27034_15_gram413_run0Rows.map Grid.ofRows
private theorem box27034_15_gram413_run0_eq : (box27034_15_gram405_right.bind (run row27034Orientation.signs 1 0xb310)) = box27034_15_gram413_run0 := by decide +kernel

private theorem box27034_15_gram413_run : box27034_15_gram405_right.bind (run row27034Orientation.signs 1 0xb310) = box27034_15_gram413_run0 :=
  box27034_15_gram413_run0_eq

private def box27034_15_gram413_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram413_run0 0 0 0 6 (52354182665581) false).map Grid.toRows)
private def box27034_15_gram413_left : Option (Grid 12) := box27034_15_gram413_leftRows.map Grid.ofRows
private theorem box27034_15_gram413_left_eq : splitChild? row27034Orientation.signs box27034_15_gram413_run0 0 0 0 6 (52354182665581) false = box27034_15_gram413_left := by decide +kernel

private def box27034_15_gram413_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram413_run0 0 0 0 6 (52354182665581) true).map Grid.toRows)
private def box27034_15_gram413_right : Option (Grid 12) := box27034_15_gram413_rightRows.map Grid.ofRows
private theorem box27034_15_gram413_right_eq : splitChild? row27034Orientation.signs box27034_15_gram413_run0 0 0 0 6 (52354182665581) true = box27034_15_gram413_right := by decide +kernel

private theorem box27034_15_gram414_run : box27034_15_gram413_left.bind (run row27034Orientation.signs 0 0x0) = box27034_15_gram413_left :=
  run_from_zero row27034Orientation.signs 0 box27034_15_gram413_left

private def box27034_15_gram414_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram413_left 0 0 4 6 (-187221046937460) false).map Grid.toRows)
private def box27034_15_gram414_left : Option (Grid 12) := box27034_15_gram414_leftRows.map Grid.ofRows
private theorem box27034_15_gram414_left_eq : splitChild? row27034Orientation.signs box27034_15_gram413_left 0 0 4 6 (-187221046937460) false = box27034_15_gram414_left := by decide +kernel

private def box27034_15_gram414_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram413_left 0 0 4 6 (-187221046937460) true).map Grid.toRows)
private def box27034_15_gram414_right : Option (Grid 12) := box27034_15_gram414_rightRows.map Grid.ofRows
private theorem box27034_15_gram414_right_eq : splitChild? row27034Orientation.signs box27034_15_gram413_left 0 0 4 6 (-187221046937460) true = box27034_15_gram414_right := by decide +kernel

private def box27034_15_gram415_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram414_left.bind (run row27034Orientation.signs 4 0xb364b460b4966394))).map Grid.toRows)
private def box27034_15_gram415_run0 : Option (Grid 12) := box27034_15_gram415_run0Rows.map Grid.ofRows
private theorem box27034_15_gram415_run0_eq : (box27034_15_gram414_left.bind (run row27034Orientation.signs 4 0xb364b460b4966394)) = box27034_15_gram415_run0 := by decide +kernel

private theorem box27034_15_gram415_run : box27034_15_gram414_left.bind (run row27034Orientation.signs 4 0xb364b460b4966394) = box27034_15_gram415_run0 :=
  box27034_15_gram415_run0_eq

def box27034_15_gram415 : Tree 12 := .close 4 0xb364b460b4966394
private theorem box27034_15_gram415_checked : box27034_15_gram415.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram414_left = true :=
  Tree.checkToFrom_close_eq box27034_15_gram415_run (by decide +kernel)

private def box27034_15_gram416_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram414_right.bind (run row27034Orientation.signs 3 0xb463b4606340))).map Grid.toRows)
private def box27034_15_gram416_run0 : Option (Grid 12) := box27034_15_gram416_run0Rows.map Grid.ofRows
private theorem box27034_15_gram416_run0_eq : (box27034_15_gram414_right.bind (run row27034Orientation.signs 3 0xb463b4606340)) = box27034_15_gram416_run0 := by decide +kernel

private theorem box27034_15_gram416_run : box27034_15_gram414_right.bind (run row27034Orientation.signs 3 0xb463b4606340) = box27034_15_gram416_run0 :=
  box27034_15_gram416_run0_eq

def box27034_15_gram416 : Tree 12 := .close 3 0xb463b4606340
private theorem box27034_15_gram416_checked : box27034_15_gram416.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram414_right = true :=
  Tree.checkToFrom_close_eq box27034_15_gram416_run (by decide +kernel)

def box27034_15_gram414 : Tree 12 := .split 0 0x0 4 6 (-187221046937460) box27034_15_gram415 box27034_15_gram416
private theorem box27034_15_gram414_checked : box27034_15_gram414.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram413_left = true :=
  Tree.checkToFrom_split_eq box27034_15_gram414_run box27034_15_gram414_left_eq box27034_15_gram414_right_eq box27034_15_gram415_checked box27034_15_gram416_checked

private theorem box27034_15_gram417_run : box27034_15_gram413_right.bind (run row27034Orientation.signs 0 0x0) = box27034_15_gram413_right :=
  run_from_zero row27034Orientation.signs 0 box27034_15_gram413_right

private def box27034_15_gram417_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram413_right 0 0 4 6 (-187221046937460) false).map Grid.toRows)
private def box27034_15_gram417_left : Option (Grid 12) := box27034_15_gram417_leftRows.map Grid.ofRows
private theorem box27034_15_gram417_left_eq : splitChild? row27034Orientation.signs box27034_15_gram413_right 0 0 4 6 (-187221046937460) false = box27034_15_gram417_left := by decide +kernel

private def box27034_15_gram417_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram413_right 0 0 4 6 (-187221046937460) true).map Grid.toRows)
private def box27034_15_gram417_right : Option (Grid 12) := box27034_15_gram417_rightRows.map Grid.ofRows
private theorem box27034_15_gram417_right_eq : splitChild? row27034Orientation.signs box27034_15_gram413_right 0 0 4 6 (-187221046937460) true = box27034_15_gram417_right := by decide +kernel

private def box27034_15_gram418_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram417_left.bind (run row27034Orientation.signs 4 0xb364b460b4966394))).map Grid.toRows)
private def box27034_15_gram418_run0 : Option (Grid 12) := box27034_15_gram418_run0Rows.map Grid.ofRows
private theorem box27034_15_gram418_run0_eq : (box27034_15_gram417_left.bind (run row27034Orientation.signs 4 0xb364b460b4966394)) = box27034_15_gram418_run0 := by decide +kernel

private theorem box27034_15_gram418_run : box27034_15_gram417_left.bind (run row27034Orientation.signs 4 0xb364b460b4966394) = box27034_15_gram418_run0 :=
  box27034_15_gram418_run0_eq

def box27034_15_gram418 : Tree 12 := .close 4 0xb364b460b4966394
private theorem box27034_15_gram418_checked : box27034_15_gram418.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram417_left = true :=
  Tree.checkToFrom_close_eq box27034_15_gram418_run (by decide +kernel)

private def box27034_15_gram419_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram417_right.bind (run row27034Orientation.signs 3 0xb463b4606340))).map Grid.toRows)
private def box27034_15_gram419_run0 : Option (Grid 12) := box27034_15_gram419_run0Rows.map Grid.ofRows
private theorem box27034_15_gram419_run0_eq : (box27034_15_gram417_right.bind (run row27034Orientation.signs 3 0xb463b4606340)) = box27034_15_gram419_run0 := by decide +kernel

private theorem box27034_15_gram419_run : box27034_15_gram417_right.bind (run row27034Orientation.signs 3 0xb463b4606340) = box27034_15_gram419_run0 :=
  box27034_15_gram419_run0_eq

def box27034_15_gram419 : Tree 12 := .close 3 0xb463b4606340
private theorem box27034_15_gram419_checked : box27034_15_gram419.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram417_right = true :=
  Tree.checkToFrom_close_eq box27034_15_gram419_run (by decide +kernel)

def box27034_15_gram417 : Tree 12 := .split 0 0x0 4 6 (-187221046937460) box27034_15_gram418 box27034_15_gram419
private theorem box27034_15_gram417_checked : box27034_15_gram417.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram413_right = true :=
  Tree.checkToFrom_split_eq box27034_15_gram417_run box27034_15_gram417_left_eq box27034_15_gram417_right_eq box27034_15_gram418_checked box27034_15_gram419_checked

def box27034_15_gram413 : Tree 12 := .split 1 0xb310 0 6 (52354182665581) box27034_15_gram414 box27034_15_gram417
private theorem box27034_15_gram413_checked : box27034_15_gram413.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram405_right = true :=
  Tree.checkToFrom_split_eq box27034_15_gram413_run box27034_15_gram413_left_eq box27034_15_gram413_right_eq box27034_15_gram414_checked box27034_15_gram417_checked

def box27034_15_gram405 : Tree 12 := .split 2 0xb4966394 0 11 (140173344574395) box27034_15_gram406 box27034_15_gram413
private theorem box27034_15_gram405_checked : box27034_15_gram405.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram404_left = true :=
  Tree.checkToFrom_split_eq box27034_15_gram405_run box27034_15_gram405_left_eq box27034_15_gram405_right_eq box27034_15_gram406_checked box27034_15_gram413_checked

private def box27034_15_gram420_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram404_right.bind (run row27034Orientation.signs 2 0x42606340))).map Grid.toRows)
private def box27034_15_gram420_run0 : Option (Grid 12) := box27034_15_gram420_run0Rows.map Grid.ofRows
private theorem box27034_15_gram420_run0_eq : (box27034_15_gram404_right.bind (run row27034Orientation.signs 2 0x42606340)) = box27034_15_gram420_run0 := by decide +kernel

private theorem box27034_15_gram420_run : box27034_15_gram404_right.bind (run row27034Orientation.signs 2 0x42606340) = box27034_15_gram420_run0 :=
  box27034_15_gram420_run0_eq

private def box27034_15_gram420_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram420_run0 0 0 0 11 (140173344574395) false).map Grid.toRows)
private def box27034_15_gram420_left : Option (Grid 12) := box27034_15_gram420_leftRows.map Grid.ofRows
private theorem box27034_15_gram420_left_eq : splitChild? row27034Orientation.signs box27034_15_gram420_run0 0 0 0 11 (140173344574395) false = box27034_15_gram420_left := by decide +kernel

private def box27034_15_gram420_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram420_run0 0 0 0 11 (140173344574395) true).map Grid.toRows)
private def box27034_15_gram420_right : Option (Grid 12) := box27034_15_gram420_rightRows.map Grid.ofRows
private theorem box27034_15_gram420_right_eq : splitChild? row27034Orientation.signs box27034_15_gram420_run0 0 0 0 11 (140173344574395) true = box27034_15_gram420_right := by decide +kernel

private def box27034_15_gram421_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram420_left.bind (run row27034Orientation.signs 15 0x6043635163406140613063b461b0b460b140b42042b6b260b430b410b310))).map Grid.toRows)
private def box27034_15_gram421_run0 : Option (Grid 12) := box27034_15_gram421_run0Rows.map Grid.ofRows
private theorem box27034_15_gram421_run0_eq : (box27034_15_gram420_left.bind (run row27034Orientation.signs 15 0x6043635163406140613063b461b0b460b140b42042b6b260b430b410b310)) = box27034_15_gram421_run0 := by decide +kernel

private theorem box27034_15_gram421_run : box27034_15_gram420_left.bind (run row27034Orientation.signs 15 0x6043635163406140613063b461b0b460b140b42042b6b260b430b410b310) = box27034_15_gram421_run0 :=
  box27034_15_gram421_run0_eq

def box27034_15_gram421 : Tree 12 := .close 15 0x6043635163406140613063b461b0b460b140b42042b6b260b430b410b310
private theorem box27034_15_gram421_checked : box27034_15_gram421.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram420_left = true :=
  Tree.checkToFrom_close_eq box27034_15_gram421_run (by decide +kernel)

private def box27034_15_gram422_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram420_right.bind (run row27034Orientation.signs 13 0x6431634061306310614361b0b14063b463b0b460b430b410b310))).map Grid.toRows)
private def box27034_15_gram422_run0 : Option (Grid 12) := box27034_15_gram422_run0Rows.map Grid.ofRows
private theorem box27034_15_gram422_run0_eq : (box27034_15_gram420_right.bind (run row27034Orientation.signs 13 0x6431634061306310614361b0b14063b463b0b460b430b410b310)) = box27034_15_gram422_run0 := by decide +kernel

private theorem box27034_15_gram422_run : box27034_15_gram420_right.bind (run row27034Orientation.signs 13 0x6431634061306310614361b0b14063b463b0b460b430b410b310) = box27034_15_gram422_run0 :=
  box27034_15_gram422_run0_eq

def box27034_15_gram422 : Tree 12 := .close 13 0x6431634061306310614361b0b14063b463b0b460b430b410b310
private theorem box27034_15_gram422_checked : box27034_15_gram422.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram420_right = true :=
  Tree.checkToFrom_close_eq box27034_15_gram422_run (by decide +kernel)

def box27034_15_gram420 : Tree 12 := .split 2 0x42606340 0 11 (140173344574395) box27034_15_gram421 box27034_15_gram422
private theorem box27034_15_gram420_checked : box27034_15_gram420.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram404_right = true :=
  Tree.checkToFrom_split_eq box27034_15_gram420_run box27034_15_gram420_left_eq box27034_15_gram420_right_eq box27034_15_gram421_checked box27034_15_gram422_checked

def box27034_15_gram404 : Tree 12 := .split 0 0x0 4 6 (-164743236225480) box27034_15_gram405 box27034_15_gram420
private theorem box27034_15_gram404_checked : box27034_15_gram404.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram403_left = true :=
  Tree.checkToFrom_split_eq box27034_15_gram404_run box27034_15_gram404_left_eq box27034_15_gram404_right_eq box27034_15_gram405_checked box27034_15_gram420_checked

private def box27034_15_gram423_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram403_right.bind (run row27034Orientation.signs 1 0x4260))).map Grid.toRows)
private def box27034_15_gram423_run0 : Option (Grid 12) := box27034_15_gram423_run0Rows.map Grid.ofRows
private theorem box27034_15_gram423_run0_eq : (box27034_15_gram403_right.bind (run row27034Orientation.signs 1 0x4260)) = box27034_15_gram423_run0 := by decide +kernel

private theorem box27034_15_gram423_run : box27034_15_gram403_right.bind (run row27034Orientation.signs 1 0x4260) = box27034_15_gram423_run0 :=
  box27034_15_gram423_run0_eq

private def box27034_15_gram423_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram423_run0 0 0 4 6 (-164743236225480) false).map Grid.toRows)
private def box27034_15_gram423_left : Option (Grid 12) := box27034_15_gram423_leftRows.map Grid.ofRows
private theorem box27034_15_gram423_left_eq : splitChild? row27034Orientation.signs box27034_15_gram423_run0 0 0 4 6 (-164743236225480) false = box27034_15_gram423_left := by decide +kernel

private def box27034_15_gram423_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram423_run0 0 0 4 6 (-164743236225480) true).map Grid.toRows)
private def box27034_15_gram423_right : Option (Grid 12) := box27034_15_gram423_rightRows.map Grid.ofRows
private theorem box27034_15_gram423_right_eq : splitChild? row27034Orientation.signs box27034_15_gram423_run0 0 0 4 6 (-164743236225480) true = box27034_15_gram423_right := by decide +kernel

private def box27034_15_gram424_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram423_left.bind (run row27034Orientation.signs 2 0xb4966394))).map Grid.toRows)
private def box27034_15_gram424_run0 : Option (Grid 12) := box27034_15_gram424_run0Rows.map Grid.ofRows
private theorem box27034_15_gram424_run0_eq : (box27034_15_gram423_left.bind (run row27034Orientation.signs 2 0xb4966394)) = box27034_15_gram424_run0 := by decide +kernel

private theorem box27034_15_gram424_run : box27034_15_gram423_left.bind (run row27034Orientation.signs 2 0xb4966394) = box27034_15_gram424_run0 :=
  box27034_15_gram424_run0_eq

private def box27034_15_gram424_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram424_run0 0 0 0 11 (140173344574395) false).map Grid.toRows)
private def box27034_15_gram424_left : Option (Grid 12) := box27034_15_gram424_leftRows.map Grid.ofRows
private theorem box27034_15_gram424_left_eq : splitChild? row27034Orientation.signs box27034_15_gram424_run0 0 0 0 11 (140173344574395) false = box27034_15_gram424_left := by decide +kernel

private def box27034_15_gram424_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram424_run0 0 0 0 11 (140173344574395) true).map Grid.toRows)
private def box27034_15_gram424_right : Option (Grid 12) := box27034_15_gram424_rightRows.map Grid.ofRows
private theorem box27034_15_gram424_right_eq : splitChild? row27034Orientation.signs box27034_15_gram424_run0 0 0 0 11 (140173344574395) true = box27034_15_gram424_right := by decide +kernel

private def box27034_15_gram425_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram424_left.bind (run row27034Orientation.signs 1 0xb310))).map Grid.toRows)
private def box27034_15_gram425_run0 : Option (Grid 12) := box27034_15_gram425_run0Rows.map Grid.ofRows
private theorem box27034_15_gram425_run0_eq : (box27034_15_gram424_left.bind (run row27034Orientation.signs 1 0xb310)) = box27034_15_gram425_run0 := by decide +kernel

private theorem box27034_15_gram425_run : box27034_15_gram424_left.bind (run row27034Orientation.signs 1 0xb310) = box27034_15_gram425_run0 :=
  box27034_15_gram425_run0_eq

private def box27034_15_gram425_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram425_run0 0 0 0 6 (97309804089540) false).map Grid.toRows)
private def box27034_15_gram425_left : Option (Grid 12) := box27034_15_gram425_leftRows.map Grid.ofRows
private theorem box27034_15_gram425_left_eq : splitChild? row27034Orientation.signs box27034_15_gram425_run0 0 0 0 6 (97309804089540) false = box27034_15_gram425_left := by decide +kernel

private def box27034_15_gram425_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram425_run0 0 0 0 6 (97309804089540) true).map Grid.toRows)
private def box27034_15_gram425_right : Option (Grid 12) := box27034_15_gram425_rightRows.map Grid.ofRows
private theorem box27034_15_gram425_right_eq : splitChild? row27034Orientation.signs box27034_15_gram425_run0 0 0 0 6 (97309804089540) true = box27034_15_gram425_right := by decide +kernel

private theorem box27034_15_gram426_run : box27034_15_gram425_left.bind (run row27034Orientation.signs 0 0x0) = box27034_15_gram425_left :=
  run_from_zero row27034Orientation.signs 0 box27034_15_gram425_left

private def box27034_15_gram426_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram425_left 0 0 4 6 (-187221046937460) false).map Grid.toRows)
private def box27034_15_gram426_left : Option (Grid 12) := box27034_15_gram426_leftRows.map Grid.ofRows
private theorem box27034_15_gram426_left_eq : splitChild? row27034Orientation.signs box27034_15_gram425_left 0 0 4 6 (-187221046937460) false = box27034_15_gram426_left := by decide +kernel

private def box27034_15_gram426_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram425_left 0 0 4 6 (-187221046937460) true).map Grid.toRows)
private def box27034_15_gram426_right : Option (Grid 12) := box27034_15_gram426_rightRows.map Grid.ofRows
private theorem box27034_15_gram426_right_eq : splitChild? row27034Orientation.signs box27034_15_gram425_left 0 0 4 6 (-187221046937460) true = box27034_15_gram426_right := by decide +kernel

private def box27034_15_gram427_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram426_left.bind (run row27034Orientation.signs 10 0x60949064903190b6b96391439043936463406394))).map Grid.toRows)
private def box27034_15_gram427_run0 : Option (Grid 12) := box27034_15_gram427_run0Rows.map Grid.ofRows
private theorem box27034_15_gram427_run0_eq : (box27034_15_gram426_left.bind (run row27034Orientation.signs 10 0x60949064903190b6b96391439043936463406394)) = box27034_15_gram427_run0 := by decide +kernel

private theorem box27034_15_gram427_run : box27034_15_gram426_left.bind (run row27034Orientation.signs 10 0x60949064903190b6b96391439043936463406394) = box27034_15_gram427_run0 :=
  box27034_15_gram427_run0_eq

def box27034_15_gram427 : Tree 12 := .close 10 0x60949064903190b6b96391439043936463406394
private theorem box27034_15_gram427_checked : box27034_15_gram427.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram426_left = true :=
  Tree.checkToFrom_close_eq box27034_15_gram427_run (by decide +kernel)

private def box27034_15_gram428_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram426_right.bind (run row27034Orientation.signs 7 0x9064906390b6b9649364b4636340))).map Grid.toRows)
private def box27034_15_gram428_run0 : Option (Grid 12) := box27034_15_gram428_run0Rows.map Grid.ofRows
private theorem box27034_15_gram428_run0_eq : (box27034_15_gram426_right.bind (run row27034Orientation.signs 7 0x9064906390b6b9649364b4636340)) = box27034_15_gram428_run0 := by decide +kernel

private theorem box27034_15_gram428_run : box27034_15_gram426_right.bind (run row27034Orientation.signs 7 0x9064906390b6b9649364b4636340) = box27034_15_gram428_run0 :=
  box27034_15_gram428_run0_eq

def box27034_15_gram428 : Tree 12 := .close 7 0x9064906390b6b9649364b4636340
private theorem box27034_15_gram428_checked : box27034_15_gram428.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram426_right = true :=
  Tree.checkToFrom_close_eq box27034_15_gram428_run (by decide +kernel)

def box27034_15_gram426 : Tree 12 := .split 0 0x0 4 6 (-187221046937460) box27034_15_gram427 box27034_15_gram428
private theorem box27034_15_gram426_checked : box27034_15_gram426.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram425_left = true :=
  Tree.checkToFrom_split_eq box27034_15_gram426_run box27034_15_gram426_left_eq box27034_15_gram426_right_eq box27034_15_gram427_checked box27034_15_gram428_checked

private def box27034_15_gram429_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram425_right.bind (run row27034Orientation.signs 4 0xb1209364b2606340))).map Grid.toRows)
private def box27034_15_gram429_run0 : Option (Grid 12) := box27034_15_gram429_run0Rows.map Grid.ofRows
private theorem box27034_15_gram429_run0_eq : (box27034_15_gram425_right.bind (run row27034Orientation.signs 4 0xb1209364b2606340)) = box27034_15_gram429_run0 := by decide +kernel

private theorem box27034_15_gram429_run : box27034_15_gram425_right.bind (run row27034Orientation.signs 4 0xb1209364b2606340) = box27034_15_gram429_run0 :=
  box27034_15_gram429_run0_eq

private def box27034_15_gram429_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram429_run0 0 0 4 6 (-187221046937460) false).map Grid.toRows)
private def box27034_15_gram429_left : Option (Grid 12) := box27034_15_gram429_leftRows.map Grid.ofRows
private theorem box27034_15_gram429_left_eq : splitChild? row27034Orientation.signs box27034_15_gram429_run0 0 0 4 6 (-187221046937460) false = box27034_15_gram429_left := by decide +kernel

private def box27034_15_gram429_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram429_run0 0 0 4 6 (-187221046937460) true).map Grid.toRows)
private def box27034_15_gram429_right : Option (Grid 12) := box27034_15_gram429_rightRows.map Grid.ofRows
private theorem box27034_15_gram429_right_eq : splitChild? row27034Orientation.signs box27034_15_gram429_run0 0 0 4 6 (-187221046937460) true = box27034_15_gram429_right := by decide +kernel

private def box27034_15_gram430_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram429_left.bind (run row27034Orientation.signs 22 0x90419140913090629231903191b0214090b6429692b3b9639063914342313210936421b0b140b49663946340))).map Grid.toRows)
private def box27034_15_gram430_run0 : Option (Grid 12) := box27034_15_gram430_run0Rows.map Grid.ofRows
private theorem box27034_15_gram430_run0_eq : (box27034_15_gram429_left.bind (run row27034Orientation.signs 22 0x90419140913090629231903191b0214090b6429692b3b9639063914342313210936421b0b140b49663946340)) = box27034_15_gram430_run0 := by decide +kernel

private theorem box27034_15_gram430_run : box27034_15_gram429_left.bind (run row27034Orientation.signs 22 0x90419140913090629231903191b0214090b6429692b3b9639063914342313210936421b0b140b49663946340) = box27034_15_gram430_run0 :=
  box27034_15_gram430_run0_eq

def box27034_15_gram430 : Tree 12 := .close 22 0x90419140913090629231903191b0214090b6429692b3b9639063914342313210936421b0b140b49663946340
private theorem box27034_15_gram430_checked : box27034_15_gram430.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram429_left = true :=
  Tree.checkToFrom_close_eq box27034_15_gram430_run (by decide +kernel)

private def box27034_15_gram431_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram429_right.bind (run row27034Orientation.signs 15 0x209692b490b460b4b094b964b0649063b46042b690b69364b963b4636340))).map Grid.toRows)
private def box27034_15_gram431_run0 : Option (Grid 12) := box27034_15_gram431_run0Rows.map Grid.ofRows
private theorem box27034_15_gram431_run0_eq : (box27034_15_gram429_right.bind (run row27034Orientation.signs 15 0x209692b490b460b4b094b964b0649063b46042b690b69364b963b4636340)) = box27034_15_gram431_run0 := by decide +kernel

private theorem box27034_15_gram431_run : box27034_15_gram429_right.bind (run row27034Orientation.signs 15 0x209692b490b460b4b094b964b0649063b46042b690b69364b963b4636340) = box27034_15_gram431_run0 :=
  box27034_15_gram431_run0_eq

def box27034_15_gram431 : Tree 12 := .close 15 0x209692b490b460b4b094b964b0649063b46042b690b69364b963b4636340
private theorem box27034_15_gram431_checked : box27034_15_gram431.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram429_right = true :=
  Tree.checkToFrom_close_eq box27034_15_gram431_run (by decide +kernel)

def box27034_15_gram429 : Tree 12 := .split 4 0xb1209364b2606340 4 6 (-187221046937460) box27034_15_gram430 box27034_15_gram431
private theorem box27034_15_gram429_checked : box27034_15_gram429.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram425_right = true :=
  Tree.checkToFrom_split_eq box27034_15_gram429_run box27034_15_gram429_left_eq box27034_15_gram429_right_eq box27034_15_gram430_checked box27034_15_gram431_checked

def box27034_15_gram425 : Tree 12 := .split 1 0xb310 0 6 (97309804089540) box27034_15_gram426 box27034_15_gram429
private theorem box27034_15_gram425_checked : box27034_15_gram425.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram424_left = true :=
  Tree.checkToFrom_split_eq box27034_15_gram425_run box27034_15_gram425_left_eq box27034_15_gram425_right_eq box27034_15_gram426_checked box27034_15_gram429_checked

private def box27034_15_gram432_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram424_right.bind (run row27034Orientation.signs 3 0xb430b130b310))).map Grid.toRows)
private def box27034_15_gram432_run0 : Option (Grid 12) := box27034_15_gram432_run0Rows.map Grid.ofRows
private theorem box27034_15_gram432_run0_eq : (box27034_15_gram424_right.bind (run row27034Orientation.signs 3 0xb430b130b310)) = box27034_15_gram432_run0 := by decide +kernel

private theorem box27034_15_gram432_run : box27034_15_gram424_right.bind (run row27034Orientation.signs 3 0xb430b130b310) = box27034_15_gram432_run0 :=
  box27034_15_gram432_run0_eq

private def box27034_15_gram432_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram432_run0 0 0 0 6 (97309804089540) false).map Grid.toRows)
private def box27034_15_gram432_left : Option (Grid 12) := box27034_15_gram432_leftRows.map Grid.ofRows
private theorem box27034_15_gram432_left_eq : splitChild? row27034Orientation.signs box27034_15_gram432_run0 0 0 0 6 (97309804089540) false = box27034_15_gram432_left := by decide +kernel

private def box27034_15_gram432_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram432_run0 0 0 0 6 (97309804089540) true).map Grid.toRows)
private def box27034_15_gram432_right : Option (Grid 12) := box27034_15_gram432_rightRows.map Grid.ofRows
private theorem box27034_15_gram432_right_eq : splitChild? row27034Orientation.signs box27034_15_gram432_run0 0 0 0 6 (97309804089540) true = box27034_15_gram432_right := by decide +kernel

private theorem box27034_15_gram433_run : box27034_15_gram432_left.bind (run row27034Orientation.signs 0 0x0) = box27034_15_gram432_left :=
  run_from_zero row27034Orientation.signs 0 box27034_15_gram432_left

private def box27034_15_gram433_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram432_left 0 0 4 6 (-187221046937460) false).map Grid.toRows)
private def box27034_15_gram433_left : Option (Grid 12) := box27034_15_gram433_leftRows.map Grid.ofRows
private theorem box27034_15_gram433_left_eq : splitChild? row27034Orientation.signs box27034_15_gram432_left 0 0 4 6 (-187221046937460) false = box27034_15_gram433_left := by decide +kernel

private def box27034_15_gram433_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram432_left 0 0 4 6 (-187221046937460) true).map Grid.toRows)
private def box27034_15_gram433_right : Option (Grid 12) := box27034_15_gram433_rightRows.map Grid.ofRows
private theorem box27034_15_gram433_right_eq : splitChild? row27034Orientation.signs box27034_15_gram432_left 0 0 4 6 (-187221046937460) true = box27034_15_gram433_right := by decide +kernel

private def box27034_15_gram434_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram433_left.bind (run row27034Orientation.signs 10 0xb396b94393b69364b963b4636340b49663949364))).map Grid.toRows)
private def box27034_15_gram434_run0 : Option (Grid 12) := box27034_15_gram434_run0Rows.map Grid.ofRows
private theorem box27034_15_gram434_run0_eq : (box27034_15_gram433_left.bind (run row27034Orientation.signs 10 0xb396b94393b69364b963b4636340b49663949364)) = box27034_15_gram434_run0 := by decide +kernel

private theorem box27034_15_gram434_run : box27034_15_gram433_left.bind (run row27034Orientation.signs 10 0xb396b94393b69364b963b4636340b49663949364) = box27034_15_gram434_run0 :=
  box27034_15_gram434_run0_eq

def box27034_15_gram434 : Tree 12 := .close 10 0xb396b94393b69364b963b4636340b49663949364
private theorem box27034_15_gram434_checked : box27034_15_gram434.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram433_left = true :=
  Tree.checkToFrom_close_eq box27034_15_gram434_run (by decide +kernel)

private def box27034_15_gram435_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram433_right.bind (run row27034Orientation.signs 3 0xb463b4606340))).map Grid.toRows)
private def box27034_15_gram435_run0 : Option (Grid 12) := box27034_15_gram435_run0Rows.map Grid.ofRows
private theorem box27034_15_gram435_run0_eq : (box27034_15_gram433_right.bind (run row27034Orientation.signs 3 0xb463b4606340)) = box27034_15_gram435_run0 := by decide +kernel

private theorem box27034_15_gram435_run : box27034_15_gram433_right.bind (run row27034Orientation.signs 3 0xb463b4606340) = box27034_15_gram435_run0 :=
  box27034_15_gram435_run0_eq

def box27034_15_gram435 : Tree 12 := .close 3 0xb463b4606340
private theorem box27034_15_gram435_checked : box27034_15_gram435.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram433_right = true :=
  Tree.checkToFrom_close_eq box27034_15_gram435_run (by decide +kernel)

def box27034_15_gram433 : Tree 12 := .split 0 0x0 4 6 (-187221046937460) box27034_15_gram434 box27034_15_gram435
private theorem box27034_15_gram433_checked : box27034_15_gram433.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram432_left = true :=
  Tree.checkToFrom_split_eq box27034_15_gram433_run box27034_15_gram433_left_eq box27034_15_gram433_right_eq box27034_15_gram434_checked box27034_15_gram435_checked

private def box27034_15_gram436_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram432_right.bind (run row27034Orientation.signs 5 0xb310321021b0b120b260))).map Grid.toRows)
private def box27034_15_gram436_run0 : Option (Grid 12) := box27034_15_gram436_run0Rows.map Grid.ofRows
private theorem box27034_15_gram436_run0_eq : (box27034_15_gram432_right.bind (run row27034Orientation.signs 5 0xb310321021b0b120b260)) = box27034_15_gram436_run0 := by decide +kernel

private theorem box27034_15_gram436_run : box27034_15_gram432_right.bind (run row27034Orientation.signs 5 0xb310321021b0b120b260) = box27034_15_gram436_run0 :=
  box27034_15_gram436_run0_eq

private def box27034_15_gram436_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram436_run0 0 0 4 6 (-187221046937460) false).map Grid.toRows)
private def box27034_15_gram436_left : Option (Grid 12) := box27034_15_gram436_leftRows.map Grid.ofRows
private theorem box27034_15_gram436_left_eq : splitChild? row27034Orientation.signs box27034_15_gram436_run0 0 0 4 6 (-187221046937460) false = box27034_15_gram436_left := by decide +kernel

private def box27034_15_gram436_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram436_run0 0 0 4 6 (-187221046937460) true).map Grid.toRows)
private def box27034_15_gram436_right : Option (Grid 12) := box27034_15_gram436_rightRows.map Grid.ofRows
private theorem box27034_15_gram436_right_eq : splitChild? row27034Orientation.signs box27034_15_gram436_run0 0 0 4 6 (-187221046937460) true = box27034_15_gram436_right := by decide +kernel

private def box27034_15_gram437_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram436_left.bind (run row27034Orientation.signs 12 0x9041914091309062903192b3b96390639143936463946340))).map Grid.toRows)
private def box27034_15_gram437_run0 : Option (Grid 12) := box27034_15_gram437_run0Rows.map Grid.ofRows
private theorem box27034_15_gram437_run0_eq : (box27034_15_gram436_left.bind (run row27034Orientation.signs 12 0x9041914091309062903192b3b96390639143936463946340)) = box27034_15_gram437_run0 := by decide +kernel

private theorem box27034_15_gram437_run : box27034_15_gram436_left.bind (run row27034Orientation.signs 12 0x9041914091309062903192b3b96390639143936463946340) = box27034_15_gram437_run0 :=
  box27034_15_gram437_run0_eq

def box27034_15_gram437 : Tree 12 := .close 12 0x9041914091309062903192b3b96390639143936463946340
private theorem box27034_15_gram437_checked : box27034_15_gram437.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram436_left = true :=
  Tree.checkToFrom_close_eq box27034_15_gram437_run (by decide +kernel)

private def box27034_15_gram438_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram436_right.bind (run row27034Orientation.signs 4 0xb043b460b4636340))).map Grid.toRows)
private def box27034_15_gram438_run0 : Option (Grid 12) := box27034_15_gram438_run0Rows.map Grid.ofRows
private theorem box27034_15_gram438_run0_eq : (box27034_15_gram436_right.bind (run row27034Orientation.signs 4 0xb043b460b4636340)) = box27034_15_gram438_run0 := by decide +kernel

private theorem box27034_15_gram438_run : box27034_15_gram436_right.bind (run row27034Orientation.signs 4 0xb043b460b4636340) = box27034_15_gram438_run0 :=
  box27034_15_gram438_run0_eq

def box27034_15_gram438 : Tree 12 := .close 4 0xb043b460b4636340
private theorem box27034_15_gram438_checked : box27034_15_gram438.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram436_right = true :=
  Tree.checkToFrom_close_eq box27034_15_gram438_run (by decide +kernel)

def box27034_15_gram436 : Tree 12 := .split 5 0xb310321021b0b120b260 4 6 (-187221046937460) box27034_15_gram437 box27034_15_gram438
private theorem box27034_15_gram436_checked : box27034_15_gram436.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram432_right = true :=
  Tree.checkToFrom_split_eq box27034_15_gram436_run box27034_15_gram436_left_eq box27034_15_gram436_right_eq box27034_15_gram437_checked box27034_15_gram438_checked

def box27034_15_gram432 : Tree 12 := .split 3 0xb430b130b310 0 6 (97309804089540) box27034_15_gram433 box27034_15_gram436
private theorem box27034_15_gram432_checked : box27034_15_gram432.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram424_right = true :=
  Tree.checkToFrom_split_eq box27034_15_gram432_run box27034_15_gram432_left_eq box27034_15_gram432_right_eq box27034_15_gram433_checked box27034_15_gram436_checked

def box27034_15_gram424 : Tree 12 := .split 2 0xb4966394 0 11 (140173344574395) box27034_15_gram425 box27034_15_gram432
private theorem box27034_15_gram424_checked : box27034_15_gram424.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram423_left = true :=
  Tree.checkToFrom_split_eq box27034_15_gram424_run box27034_15_gram424_left_eq box27034_15_gram424_right_eq box27034_15_gram425_checked box27034_15_gram432_checked

private theorem box27034_15_gram439_run : box27034_15_gram423_right.bind (run row27034Orientation.signs 0 0x0) = box27034_15_gram423_right :=
  run_from_zero row27034Orientation.signs 0 box27034_15_gram423_right

private def box27034_15_gram439_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram423_right 0 0 0 11 (140173344574395) false).map Grid.toRows)
private def box27034_15_gram439_left : Option (Grid 12) := box27034_15_gram439_leftRows.map Grid.ofRows
private theorem box27034_15_gram439_left_eq : splitChild? row27034Orientation.signs box27034_15_gram423_right 0 0 0 11 (140173344574395) false = box27034_15_gram439_left := by decide +kernel

private def box27034_15_gram439_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram423_right 0 0 0 11 (140173344574395) true).map Grid.toRows)
private def box27034_15_gram439_right : Option (Grid 12) := box27034_15_gram439_rightRows.map Grid.ofRows
private theorem box27034_15_gram439_right_eq : splitChild? row27034Orientation.signs box27034_15_gram423_right 0 0 0 11 (140173344574395) true = box27034_15_gram439_right := by decide +kernel

private def box27034_15_gram440_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram439_left.bind (run row27034Orientation.signs 6 0x4231321021b0b260b430b130))).map Grid.toRows)
private def box27034_15_gram440_run0 : Option (Grid 12) := box27034_15_gram440_run0Rows.map Grid.ofRows
private theorem box27034_15_gram440_run0_eq : (box27034_15_gram439_left.bind (run row27034Orientation.signs 6 0x4231321021b0b260b430b130)) = box27034_15_gram440_run0 := by decide +kernel

private theorem box27034_15_gram440_run : box27034_15_gram439_left.bind (run row27034Orientation.signs 6 0x4231321021b0b260b430b130) = box27034_15_gram440_run0 :=
  box27034_15_gram440_run0_eq

private def box27034_15_gram440_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram440_run0 0 0 0 6 (97309804089540) false).map Grid.toRows)
private def box27034_15_gram440_left : Option (Grid 12) := box27034_15_gram440_leftRows.map Grid.ofRows
private theorem box27034_15_gram440_left_eq : splitChild? row27034Orientation.signs box27034_15_gram440_run0 0 0 0 6 (97309804089540) false = box27034_15_gram440_left := by decide +kernel

private def box27034_15_gram440_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram440_run0 0 0 0 6 (97309804089540) true).map Grid.toRows)
private def box27034_15_gram440_right : Option (Grid 12) := box27034_15_gram440_rightRows.map Grid.ofRows
private theorem box27034_15_gram440_right_eq : splitChild? row27034Orientation.signs box27034_15_gram440_run0 0 0 0 6 (97309804089540) true = box27034_15_gram440_right := by decide +kernel

private def box27034_15_gram441_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram440_left.bind (run row27034Orientation.signs 6 0x642042b6423121b0b460b260))).map Grid.toRows)
private def box27034_15_gram441_run0 : Option (Grid 12) := box27034_15_gram441_run0Rows.map Grid.ofRows
private theorem box27034_15_gram441_run0_eq : (box27034_15_gram440_left.bind (run row27034Orientation.signs 6 0x642042b6423121b0b460b260)) = box27034_15_gram441_run0 := by decide +kernel

private theorem box27034_15_gram441_run : box27034_15_gram440_left.bind (run row27034Orientation.signs 6 0x642042b6423121b0b460b260) = box27034_15_gram441_run0 :=
  box27034_15_gram441_run0_eq

def box27034_15_gram441 : Tree 12 := .close 6 0x642042b6423121b0b460b260
private theorem box27034_15_gram441_checked : box27034_15_gram441.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram440_left = true :=
  Tree.checkToFrom_close_eq box27034_15_gram441_run (by decide +kernel)

private def box27034_15_gram442_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram440_right.bind (run row27034Orientation.signs 3 0xb310b120b260))).map Grid.toRows)
private def box27034_15_gram442_run0 : Option (Grid 12) := box27034_15_gram442_run0Rows.map Grid.ofRows
private theorem box27034_15_gram442_run0_eq : (box27034_15_gram440_right.bind (run row27034Orientation.signs 3 0xb310b120b260)) = box27034_15_gram442_run0 := by decide +kernel

private theorem box27034_15_gram442_run : box27034_15_gram440_right.bind (run row27034Orientation.signs 3 0xb310b120b260) = box27034_15_gram442_run0 :=
  box27034_15_gram442_run0_eq

private def box27034_15_gram442_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram442_run0 0 0 4 6 (-142265425513501) false).map Grid.toRows)
private def box27034_15_gram442_left : Option (Grid 12) := box27034_15_gram442_leftRows.map Grid.ofRows
private theorem box27034_15_gram442_left_eq : splitChild? row27034Orientation.signs box27034_15_gram442_run0 0 0 4 6 (-142265425513501) false = box27034_15_gram442_left := by decide +kernel

private def box27034_15_gram442_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram442_run0 0 0 4 6 (-142265425513501) true).map Grid.toRows)
private def box27034_15_gram442_right : Option (Grid 12) := box27034_15_gram442_rightRows.map Grid.ofRows
private theorem box27034_15_gram442_right_eq : splitChild? row27034Orientation.signs box27034_15_gram442_run0 0 0 4 6 (-142265425513501) true = box27034_15_gram442_right := by decide +kernel

private def box27034_15_gram443_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram442_left.bind (run row27034Orientation.signs 4 0xb064b46363406394))).map Grid.toRows)
private def box27034_15_gram443_run0 : Option (Grid 12) := box27034_15_gram443_run0Rows.map Grid.ofRows
private theorem box27034_15_gram443_run0_eq : (box27034_15_gram442_left.bind (run row27034Orientation.signs 4 0xb064b46363406394)) = box27034_15_gram443_run0 := by decide +kernel

private theorem box27034_15_gram443_run : box27034_15_gram442_left.bind (run row27034Orientation.signs 4 0xb064b46363406394) = box27034_15_gram443_run0 :=
  box27034_15_gram443_run0_eq

def box27034_15_gram443 : Tree 12 := .close 4 0xb064b46363406394
private theorem box27034_15_gram443_checked : box27034_15_gram443.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram442_left = true :=
  Tree.checkToFrom_close_eq box27034_15_gram443_run (by decide +kernel)

private def box27034_15_gram444_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram442_right.bind (run row27034Orientation.signs 4 0xb062b241b4604260))).map Grid.toRows)
private def box27034_15_gram444_run0 : Option (Grid 12) := box27034_15_gram444_run0Rows.map Grid.ofRows
private theorem box27034_15_gram444_run0_eq : (box27034_15_gram442_right.bind (run row27034Orientation.signs 4 0xb062b241b4604260)) = box27034_15_gram444_run0 := by decide +kernel

private theorem box27034_15_gram444_run : box27034_15_gram442_right.bind (run row27034Orientation.signs 4 0xb062b241b4604260) = box27034_15_gram444_run0 :=
  box27034_15_gram444_run0_eq

def box27034_15_gram444 : Tree 12 := .close 4 0xb062b241b4604260
private theorem box27034_15_gram444_checked : box27034_15_gram444.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram442_right = true :=
  Tree.checkToFrom_close_eq box27034_15_gram444_run (by decide +kernel)

def box27034_15_gram442 : Tree 12 := .split 3 0xb310b120b260 4 6 (-142265425513501) box27034_15_gram443 box27034_15_gram444
private theorem box27034_15_gram442_checked : box27034_15_gram442.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram440_right = true :=
  Tree.checkToFrom_split_eq box27034_15_gram442_run box27034_15_gram442_left_eq box27034_15_gram442_right_eq box27034_15_gram443_checked box27034_15_gram444_checked

def box27034_15_gram440 : Tree 12 := .split 6 0x4231321021b0b260b430b130 0 6 (97309804089540) box27034_15_gram441 box27034_15_gram442
private theorem box27034_15_gram440_checked : box27034_15_gram440.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram439_left = true :=
  Tree.checkToFrom_split_eq box27034_15_gram440_run box27034_15_gram440_left_eq box27034_15_gram440_right_eq box27034_15_gram441_checked box27034_15_gram442_checked

private def box27034_15_gram445_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram439_right.bind (run row27034Orientation.signs 20 0x6042423121406420321042b642312140b210321042b6b143423121b0b460b260b430b130b410b310))).map Grid.toRows)
private def box27034_15_gram445_run0 : Option (Grid 12) := box27034_15_gram445_run0Rows.map Grid.ofRows
private theorem box27034_15_gram445_run0_eq : (box27034_15_gram439_right.bind (run row27034Orientation.signs 20 0x6042423121406420321042b642312140b210321042b6b143423121b0b460b260b430b130b410b310)) = box27034_15_gram445_run0 := by decide +kernel

private theorem box27034_15_gram445_run : box27034_15_gram439_right.bind (run row27034Orientation.signs 20 0x6042423121406420321042b642312140b210321042b6b143423121b0b460b260b430b130b410b310) = box27034_15_gram445_run0 :=
  box27034_15_gram445_run0_eq

def box27034_15_gram445 : Tree 12 := .close 20 0x6042423121406420321042b642312140b210321042b6b143423121b0b460b260b430b130b410b310
private theorem box27034_15_gram445_checked : box27034_15_gram445.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram439_right = true :=
  Tree.checkToFrom_close_eq box27034_15_gram445_run (by decide +kernel)

def box27034_15_gram439 : Tree 12 := .split 0 0x0 0 11 (140173344574395) box27034_15_gram440 box27034_15_gram445
private theorem box27034_15_gram439_checked : box27034_15_gram439.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram423_right = true :=
  Tree.checkToFrom_split_eq box27034_15_gram439_run box27034_15_gram439_left_eq box27034_15_gram439_right_eq box27034_15_gram440_checked box27034_15_gram445_checked

def box27034_15_gram423 : Tree 12 := .split 1 0x4260 4 6 (-164743236225480) box27034_15_gram424 box27034_15_gram439
private theorem box27034_15_gram423_checked : box27034_15_gram423.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram403_right = true :=
  Tree.checkToFrom_split_eq box27034_15_gram423_run box27034_15_gram423_left_eq box27034_15_gram423_right_eq box27034_15_gram424_checked box27034_15_gram439_checked

def box27034_15_gram403 : Tree 12 := .split 0 0x0 0 6 (74831993377561) box27034_15_gram404 box27034_15_gram423
private theorem box27034_15_gram403_checked : box27034_15_gram403.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram402_left = true :=
  Tree.checkToFrom_split_eq box27034_15_gram403_run box27034_15_gram403_left_eq box27034_15_gram403_right_eq box27034_15_gram404_checked box27034_15_gram423_checked

private def box27034_15_gram446_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram402_right.bind (run row27034Orientation.signs 1 0xb180))).map Grid.toRows)
private def box27034_15_gram446_run0 : Option (Grid 12) := box27034_15_gram446_run0Rows.map Grid.ofRows
private theorem box27034_15_gram446_run0_eq : (box27034_15_gram402_right.bind (run row27034Orientation.signs 1 0xb180)) = box27034_15_gram446_run0 := by decide +kernel

private theorem box27034_15_gram446_run : box27034_15_gram402_right.bind (run row27034Orientation.signs 1 0xb180) = box27034_15_gram446_run0 :=
  box27034_15_gram446_run0_eq

def box27034_15_gram446 : Tree 12 := .close 1 0xb180
private theorem box27034_15_gram446_checked : box27034_15_gram446.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram402_right = true :=
  Tree.checkToFrom_close_eq box27034_15_gram446_run (by decide +kernel)

def box27034_15_gram402 : Tree 12 := .split 0 0x0 0 11 (163348515599410) box27034_15_gram403 box27034_15_gram446
private theorem box27034_15_gram402_checked : box27034_15_gram402.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram401_left = true :=
  Tree.checkToFrom_split_eq box27034_15_gram402_run box27034_15_gram402_left_eq box27034_15_gram402_right_eq box27034_15_gram403_checked box27034_15_gram446_checked

private theorem box27034_15_gram447_run : box27034_15_gram401_right.bind (run row27034Orientation.signs 0 0x0) = box27034_15_gram401_right :=
  run_from_zero row27034Orientation.signs 0 box27034_15_gram401_right

private def box27034_15_gram447_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram401_right 0 0 0 11 (163348515599410) false).map Grid.toRows)
private def box27034_15_gram447_left : Option (Grid 12) := box27034_15_gram447_leftRows.map Grid.ofRows
private theorem box27034_15_gram447_left_eq : splitChild? row27034Orientation.signs box27034_15_gram401_right 0 0 0 11 (163348515599410) false = box27034_15_gram447_left := by decide +kernel

private def box27034_15_gram447_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram401_right 0 0 0 11 (163348515599410) true).map Grid.toRows)
private def box27034_15_gram447_right : Option (Grid 12) := box27034_15_gram447_rightRows.map Grid.ofRows
private theorem box27034_15_gram447_right_eq : splitChild? row27034Orientation.signs box27034_15_gram401_right 0 0 0 11 (163348515599410) true = box27034_15_gram447_right := by decide +kernel

private def box27034_15_gram448_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram447_left.bind (run row27034Orientation.signs 4 0x61b0b143b430b310))).map Grid.toRows)
private def box27034_15_gram448_run0 : Option (Grid 12) := box27034_15_gram448_run0Rows.map Grid.ofRows
private theorem box27034_15_gram448_run0_eq : (box27034_15_gram447_left.bind (run row27034Orientation.signs 4 0x61b0b143b430b310)) = box27034_15_gram448_run0 := by decide +kernel

private theorem box27034_15_gram448_run : box27034_15_gram447_left.bind (run row27034Orientation.signs 4 0x61b0b143b430b310) = box27034_15_gram448_run0 :=
  box27034_15_gram448_run0_eq

private def box27034_15_gram448_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram448_run0 0 0 4 6 (-74831993377562) false).map Grid.toRows)
private def box27034_15_gram448_left : Option (Grid 12) := box27034_15_gram448_leftRows.map Grid.ofRows
private theorem box27034_15_gram448_left_eq : splitChild? row27034Orientation.signs box27034_15_gram448_run0 0 0 4 6 (-74831993377562) false = box27034_15_gram448_left := by decide +kernel

private def box27034_15_gram448_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram448_run0 0 0 4 6 (-74831993377562) true).map Grid.toRows)
private def box27034_15_gram448_right : Option (Grid 12) := box27034_15_gram448_rightRows.map Grid.ofRows
private theorem box27034_15_gram448_right_eq : splitChild? row27034Orientation.signs box27034_15_gram448_run0 0 0 4 6 (-74831993377562) true = box27034_15_gram448_right := by decide +kernel

private theorem box27034_15_gram449_run : box27034_15_gram448_left.bind (run row27034Orientation.signs 0 0x0) = box27034_15_gram448_left :=
  run_from_zero row27034Orientation.signs 0 box27034_15_gram448_left

private def box27034_15_gram449_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram448_left 0 0 0 6 (74831993377561) false).map Grid.toRows)
private def box27034_15_gram449_left : Option (Grid 12) := box27034_15_gram449_leftRows.map Grid.ofRows
private theorem box27034_15_gram449_left_eq : splitChild? row27034Orientation.signs box27034_15_gram448_left 0 0 0 6 (74831993377561) false = box27034_15_gram449_left := by decide +kernel

private def box27034_15_gram449_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram448_left 0 0 0 6 (74831993377561) true).map Grid.toRows)
private def box27034_15_gram449_right : Option (Grid 12) := box27034_15_gram449_rightRows.map Grid.ofRows
private theorem box27034_15_gram449_right_eq : splitChild? row27034Orientation.signs box27034_15_gram448_left 0 0 0 6 (74831993377561) true = box27034_15_gram449_right := by decide +kernel

private def box27034_15_gram450_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram449_left.bind (run row27034Orientation.signs 8 0xb46363406310614361b0b46063406320))).map Grid.toRows)
private def box27034_15_gram450_run0 : Option (Grid 12) := box27034_15_gram450_run0Rows.map Grid.ofRows
private theorem box27034_15_gram450_run0_eq : (box27034_15_gram449_left.bind (run row27034Orientation.signs 8 0xb46363406310614361b0b46063406320)) = box27034_15_gram450_run0 := by decide +kernel

private theorem box27034_15_gram450_run : box27034_15_gram449_left.bind (run row27034Orientation.signs 8 0xb46363406310614361b0b46063406320) = box27034_15_gram450_run0 :=
  box27034_15_gram450_run0_eq

def box27034_15_gram450 : Tree 12 := .close 8 0xb46363406310614361b0b46063406320
private theorem box27034_15_gram450_checked : box27034_15_gram450.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram449_left = true :=
  Tree.checkToFrom_close_eq box27034_15_gram450_run (by decide +kernel)

private def box27034_15_gram451_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram449_right.bind (run row27034Orientation.signs 6 0x4210321021b0b140b460b260))).map Grid.toRows)
private def box27034_15_gram451_run0 : Option (Grid 12) := box27034_15_gram451_run0Rows.map Grid.ofRows
private theorem box27034_15_gram451_run0_eq : (box27034_15_gram449_right.bind (run row27034Orientation.signs 6 0x4210321021b0b140b460b260)) = box27034_15_gram451_run0 := by decide +kernel

private theorem box27034_15_gram451_run : box27034_15_gram449_right.bind (run row27034Orientation.signs 6 0x4210321021b0b140b460b260) = box27034_15_gram451_run0 :=
  box27034_15_gram451_run0_eq

private def box27034_15_gram451_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram451_run0 0 0 0 11 (140173344574395) false).map Grid.toRows)
private def box27034_15_gram451_left : Option (Grid 12) := box27034_15_gram451_leftRows.map Grid.ofRows
private theorem box27034_15_gram451_left_eq : splitChild? row27034Orientation.signs box27034_15_gram451_run0 0 0 0 11 (140173344574395) false = box27034_15_gram451_left := by decide +kernel

private def box27034_15_gram451_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram451_run0 0 0 0 11 (140173344574395) true).map Grid.toRows)
private def box27034_15_gram451_right : Option (Grid 12) := box27034_15_gram451_rightRows.map Grid.ofRows
private theorem box27034_15_gram451_right_eq : splitChild? row27034Orientation.signs box27034_15_gram451_run0 0 0 0 11 (140173344574395) true = box27034_15_gram451_right := by decide +kernel

private def box27034_15_gram452_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram451_left.bind (run row27034Orientation.signs 5 0x642042b6423121b0b260))).map Grid.toRows)
private def box27034_15_gram452_run0 : Option (Grid 12) := box27034_15_gram452_run0Rows.map Grid.ofRows
private theorem box27034_15_gram452_run0_eq : (box27034_15_gram451_left.bind (run row27034Orientation.signs 5 0x642042b6423121b0b260)) = box27034_15_gram452_run0 := by decide +kernel

private theorem box27034_15_gram452_run : box27034_15_gram451_left.bind (run row27034Orientation.signs 5 0x642042b6423121b0b260) = box27034_15_gram452_run0 :=
  box27034_15_gram452_run0_eq

def box27034_15_gram452 : Tree 12 := .close 5 0x642042b6423121b0b260
private theorem box27034_15_gram452_checked : box27034_15_gram452.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram451_left = true :=
  Tree.checkToFrom_close_eq box27034_15_gram452_run (by decide +kernel)

private def box27034_15_gram453_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram451_right.bind (run row27034Orientation.signs 6 0x642042b6423121b0b410b210))).map Grid.toRows)
private def box27034_15_gram453_run0 : Option (Grid 12) := box27034_15_gram453_run0Rows.map Grid.ofRows
private theorem box27034_15_gram453_run0_eq : (box27034_15_gram451_right.bind (run row27034Orientation.signs 6 0x642042b6423121b0b410b210)) = box27034_15_gram453_run0 := by decide +kernel

private theorem box27034_15_gram453_run : box27034_15_gram451_right.bind (run row27034Orientation.signs 6 0x642042b6423121b0b410b210) = box27034_15_gram453_run0 :=
  box27034_15_gram453_run0_eq

def box27034_15_gram453 : Tree 12 := .close 6 0x642042b6423121b0b410b210
private theorem box27034_15_gram453_checked : box27034_15_gram453.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram451_right = true :=
  Tree.checkToFrom_close_eq box27034_15_gram453_run (by decide +kernel)

def box27034_15_gram451 : Tree 12 := .split 6 0x4210321021b0b140b460b260 0 11 (140173344574395) box27034_15_gram452 box27034_15_gram453
private theorem box27034_15_gram451_checked : box27034_15_gram451.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram449_right = true :=
  Tree.checkToFrom_split_eq box27034_15_gram451_run box27034_15_gram451_left_eq box27034_15_gram451_right_eq box27034_15_gram452_checked box27034_15_gram453_checked

def box27034_15_gram449 : Tree 12 := .split 0 0x0 0 6 (74831993377561) box27034_15_gram450 box27034_15_gram451
private theorem box27034_15_gram449_checked : box27034_15_gram449.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram448_left = true :=
  Tree.checkToFrom_split_eq box27034_15_gram449_run box27034_15_gram449_left_eq box27034_15_gram449_right_eq box27034_15_gram450_checked box27034_15_gram451_checked

private def box27034_15_gram454_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram448_right.bind (run row27034Orientation.signs 11 0xb463634163406310614361b06310b1436143b4606340))).map Grid.toRows)
private def box27034_15_gram454_run0 : Option (Grid 12) := box27034_15_gram454_run0Rows.map Grid.ofRows
private theorem box27034_15_gram454_run0_eq : (box27034_15_gram448_right.bind (run row27034Orientation.signs 11 0xb463634163406310614361b06310b1436143b4606340)) = box27034_15_gram454_run0 := by decide +kernel

private theorem box27034_15_gram454_run : box27034_15_gram448_right.bind (run row27034Orientation.signs 11 0xb463634163406310614361b06310b1436143b4606340) = box27034_15_gram454_run0 :=
  box27034_15_gram454_run0_eq

def box27034_15_gram454 : Tree 12 := .close 11 0xb463634163406310614361b06310b1436143b4606340
private theorem box27034_15_gram454_checked : box27034_15_gram454.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram448_right = true :=
  Tree.checkToFrom_close_eq box27034_15_gram454_run (by decide +kernel)

def box27034_15_gram448 : Tree 12 := .split 4 0x61b0b143b430b310 4 6 (-74831993377562) box27034_15_gram449 box27034_15_gram454
private theorem box27034_15_gram448_checked : box27034_15_gram448.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram447_left = true :=
  Tree.checkToFrom_split_eq box27034_15_gram448_run box27034_15_gram448_left_eq box27034_15_gram448_right_eq box27034_15_gram449_checked box27034_15_gram454_checked

private def box27034_15_gram455_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram447_right.bind (run row27034Orientation.signs 1 0xb180))).map Grid.toRows)
private def box27034_15_gram455_run0 : Option (Grid 12) := box27034_15_gram455_run0Rows.map Grid.ofRows
private theorem box27034_15_gram455_run0_eq : (box27034_15_gram447_right.bind (run row27034Orientation.signs 1 0xb180)) = box27034_15_gram455_run0 := by decide +kernel

private theorem box27034_15_gram455_run : box27034_15_gram447_right.bind (run row27034Orientation.signs 1 0xb180) = box27034_15_gram455_run0 :=
  box27034_15_gram455_run0_eq

def box27034_15_gram455 : Tree 12 := .close 1 0xb180
private theorem box27034_15_gram455_checked : box27034_15_gram455.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram447_right = true :=
  Tree.checkToFrom_close_eq box27034_15_gram455_run (by decide +kernel)

def box27034_15_gram447 : Tree 12 := .split 0 0x0 0 11 (163348515599410) box27034_15_gram448 box27034_15_gram455
private theorem box27034_15_gram447_checked : box27034_15_gram447.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram401_right = true :=
  Tree.checkToFrom_split_eq box27034_15_gram447_run box27034_15_gram447_left_eq box27034_15_gram447_right_eq box27034_15_gram448_checked box27034_15_gram455_checked

def box27034_15_gram401 : Tree 12 := .split 1 0x6320 4 6 (-119787614801521) box27034_15_gram402 box27034_15_gram447
private theorem box27034_15_gram401_checked : box27034_15_gram401.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram400_left = true :=
  Tree.checkToFrom_split_eq box27034_15_gram401_run box27034_15_gram401_left_eq box27034_15_gram401_right_eq box27034_15_gram402_checked box27034_15_gram447_checked

private def box27034_15_gram456_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram400_right.bind (run row27034Orientation.signs 1 0x6120))).map Grid.toRows)
private def box27034_15_gram456_run0 : Option (Grid 12) := box27034_15_gram456_run0Rows.map Grid.ofRows
private theorem box27034_15_gram456_run0_eq : (box27034_15_gram400_right.bind (run row27034Orientation.signs 1 0x6120)) = box27034_15_gram456_run0 := by decide +kernel

private theorem box27034_15_gram456_run : box27034_15_gram400_right.bind (run row27034Orientation.signs 1 0x6120) = box27034_15_gram456_run0 :=
  box27034_15_gram456_run0_eq

private def box27034_15_gram456_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram456_run0 0 0 4 6 (-119787614801521) false).map Grid.toRows)
private def box27034_15_gram456_left : Option (Grid 12) := box27034_15_gram456_leftRows.map Grid.ofRows
private theorem box27034_15_gram456_left_eq : splitChild? row27034Orientation.signs box27034_15_gram456_run0 0 0 4 6 (-119787614801521) false = box27034_15_gram456_left := by decide +kernel

private def box27034_15_gram456_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram456_run0 0 0 4 6 (-119787614801521) true).map Grid.toRows)
private def box27034_15_gram456_right : Option (Grid 12) := box27034_15_gram456_rightRows.map Grid.ofRows
private theorem box27034_15_gram456_right_eq : splitChild? row27034Orientation.signs box27034_15_gram456_run0 0 0 4 6 (-119787614801521) true = box27034_15_gram456_right := by decide +kernel

private def box27034_15_gram457_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram456_left.bind (run row27034Orientation.signs 1 0x6394))).map Grid.toRows)
private def box27034_15_gram457_run0 : Option (Grid 12) := box27034_15_gram457_run0Rows.map Grid.ofRows
private theorem box27034_15_gram457_run0_eq : (box27034_15_gram456_left.bind (run row27034Orientation.signs 1 0x6394)) = box27034_15_gram457_run0 := by decide +kernel

private theorem box27034_15_gram457_run : box27034_15_gram456_left.bind (run row27034Orientation.signs 1 0x6394) = box27034_15_gram457_run0 :=
  box27034_15_gram457_run0_eq

private def box27034_15_gram457_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram457_run0 0 0 0 11 (163348515599410) false).map Grid.toRows)
private def box27034_15_gram457_left : Option (Grid 12) := box27034_15_gram457_leftRows.map Grid.ofRows
private theorem box27034_15_gram457_left_eq : splitChild? row27034Orientation.signs box27034_15_gram457_run0 0 0 0 11 (163348515599410) false = box27034_15_gram457_left := by decide +kernel

private def box27034_15_gram457_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram457_run0 0 0 0 11 (163348515599410) true).map Grid.toRows)
private def box27034_15_gram457_right : Option (Grid 12) := box27034_15_gram457_rightRows.map Grid.ofRows
private theorem box27034_15_gram457_right_eq : splitChild? row27034Orientation.signs box27034_15_gram457_run0 0 0 0 11 (163348515599410) true = box27034_15_gram457_right := by decide +kernel

private theorem box27034_15_gram458_run : box27034_15_gram457_left.bind (run row27034Orientation.signs 0 0x0) = box27034_15_gram457_left :=
  run_from_zero row27034Orientation.signs 0 box27034_15_gram457_left

private def box27034_15_gram458_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram457_left 0 0 0 6 (164743236225479) false).map Grid.toRows)
private def box27034_15_gram458_left : Option (Grid 12) := box27034_15_gram458_leftRows.map Grid.ofRows
private theorem box27034_15_gram458_left_eq : splitChild? row27034Orientation.signs box27034_15_gram457_left 0 0 0 6 (164743236225479) false = box27034_15_gram458_left := by decide +kernel

private def box27034_15_gram458_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram457_left 0 0 0 6 (164743236225479) true).map Grid.toRows)
private def box27034_15_gram458_right : Option (Grid 12) := box27034_15_gram458_rightRows.map Grid.ofRows
private theorem box27034_15_gram458_right_eq : splitChild? row27034Orientation.signs box27034_15_gram457_left 0 0 0 6 (164743236225479) true = box27034_15_gram458_right := by decide +kernel

private def box27034_15_gram459_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram458_left.bind (run row27034Orientation.signs 2 0xb2604260))).map Grid.toRows)
private def box27034_15_gram459_run0 : Option (Grid 12) := box27034_15_gram459_run0Rows.map Grid.ofRows
private theorem box27034_15_gram459_run0_eq : (box27034_15_gram458_left.bind (run row27034Orientation.signs 2 0xb2604260)) = box27034_15_gram459_run0 := by decide +kernel

private theorem box27034_15_gram459_run : box27034_15_gram458_left.bind (run row27034Orientation.signs 2 0xb2604260) = box27034_15_gram459_run0 :=
  box27034_15_gram459_run0_eq

private def box27034_15_gram459_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram459_run0 0 0 4 6 (-164743236225480) false).map Grid.toRows)
private def box27034_15_gram459_left : Option (Grid 12) := box27034_15_gram459_leftRows.map Grid.ofRows
private theorem box27034_15_gram459_left_eq : splitChild? row27034Orientation.signs box27034_15_gram459_run0 0 0 4 6 (-164743236225480) false = box27034_15_gram459_left := by decide +kernel

private def box27034_15_gram459_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram459_run0 0 0 4 6 (-164743236225480) true).map Grid.toRows)
private def box27034_15_gram459_right : Option (Grid 12) := box27034_15_gram459_rightRows.map Grid.ofRows
private theorem box27034_15_gram459_right_eq : splitChild? row27034Orientation.signs box27034_15_gram459_run0 0 0 4 6 (-164743236225480) true = box27034_15_gram459_right := by decide +kernel

private def box27034_15_gram460_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram459_left.bind (run row27034Orientation.signs 4 0x9364b49663946340))).map Grid.toRows)
private def box27034_15_gram460_run0 : Option (Grid 12) := box27034_15_gram460_run0Rows.map Grid.ofRows
private theorem box27034_15_gram460_run0_eq : (box27034_15_gram459_left.bind (run row27034Orientation.signs 4 0x9364b49663946340)) = box27034_15_gram460_run0 := by decide +kernel

private theorem box27034_15_gram460_run : box27034_15_gram459_left.bind (run row27034Orientation.signs 4 0x9364b49663946340) = box27034_15_gram460_run0 :=
  box27034_15_gram460_run0_eq

private def box27034_15_gram460_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram460_run0 0 0 0 11 (140173344574395) false).map Grid.toRows)
private def box27034_15_gram460_left : Option (Grid 12) := box27034_15_gram460_leftRows.map Grid.ofRows
private theorem box27034_15_gram460_left_eq : splitChild? row27034Orientation.signs box27034_15_gram460_run0 0 0 0 11 (140173344574395) false = box27034_15_gram460_left := by decide +kernel

private def box27034_15_gram460_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram460_run0 0 0 0 11 (140173344574395) true).map Grid.toRows)
private def box27034_15_gram460_right : Option (Grid 12) := box27034_15_gram460_rightRows.map Grid.ofRows
private theorem box27034_15_gram460_right_eq : splitChild? row27034Orientation.signs box27034_15_gram460_run0 0 0 0 11 (140173344574395) true = box27034_15_gram460_right := by decide +kernel

private def box27034_15_gram461_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram460_left.bind (run row27034Orientation.signs 4 0x321021b0b140b310))).map Grid.toRows)
private def box27034_15_gram461_run0 : Option (Grid 12) := box27034_15_gram461_run0Rows.map Grid.ofRows
private theorem box27034_15_gram461_run0_eq : (box27034_15_gram460_left.bind (run row27034Orientation.signs 4 0x321021b0b140b310)) = box27034_15_gram461_run0 := by decide +kernel

private theorem box27034_15_gram461_run : box27034_15_gram460_left.bind (run row27034Orientation.signs 4 0x321021b0b140b310) = box27034_15_gram461_run0 :=
  box27034_15_gram461_run0_eq

private def box27034_15_gram461_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram461_run0 0 0 0 6 (142265425513499) false).map Grid.toRows)
private def box27034_15_gram461_left : Option (Grid 12) := box27034_15_gram461_leftRows.map Grid.ofRows
private theorem box27034_15_gram461_left_eq : splitChild? row27034Orientation.signs box27034_15_gram461_run0 0 0 0 6 (142265425513499) false = box27034_15_gram461_left := by decide +kernel

private def box27034_15_gram461_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram461_run0 0 0 0 6 (142265425513499) true).map Grid.toRows)
private def box27034_15_gram461_right : Option (Grid 12) := box27034_15_gram461_rightRows.map Grid.ofRows
private theorem box27034_15_gram461_right_eq : splitChild? row27034Orientation.signs box27034_15_gram461_run0 0 0 0 6 (142265425513499) true = box27034_15_gram461_right := by decide +kernel

private def box27034_15_gram462_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram461_left.bind (run row27034Orientation.signs 18 0x429693b492b4429692b3b96393b4b96393b4b9634231b410b310321021b0b120b2606340))).map Grid.toRows)
private def box27034_15_gram462_run0 : Option (Grid 12) := box27034_15_gram462_run0Rows.map Grid.ofRows
private theorem box27034_15_gram462_run0_eq : (box27034_15_gram461_left.bind (run row27034Orientation.signs 18 0x429693b492b4429692b3b96393b4b96393b4b9634231b410b310321021b0b120b2606340)) = box27034_15_gram462_run0 := by decide +kernel

private theorem box27034_15_gram462_run : box27034_15_gram461_left.bind (run row27034Orientation.signs 18 0x429693b492b4429692b3b96393b4b96393b4b9634231b410b310321021b0b120b2606340) = box27034_15_gram462_run0 :=
  box27034_15_gram462_run0_eq

private def box27034_15_gram462_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram462_run0 0 0 4 6 (-187221046937460) false).map Grid.toRows)
private def box27034_15_gram462_left : Option (Grid 12) := box27034_15_gram462_leftRows.map Grid.ofRows
private theorem box27034_15_gram462_left_eq : splitChild? row27034Orientation.signs box27034_15_gram462_run0 0 0 4 6 (-187221046937460) false = box27034_15_gram462_left := by decide +kernel

private def box27034_15_gram462_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram462_run0 0 0 4 6 (-187221046937460) true).map Grid.toRows)
private def box27034_15_gram462_right : Option (Grid 12) := box27034_15_gram462_rightRows.map Grid.ofRows
private theorem box27034_15_gram462_right_eq : splitChild? row27034Orientation.signs box27034_15_gram462_run0 0 0 4 6 (-187221046937460) true = box27034_15_gram462_right := by decide +kernel

private def box27034_15_gram463_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram462_left.bind (run row27034Orientation.signs 15 0x603232403210429692b4b463324142312140b496429692b46394b9636340))).map Grid.toRows)
private def box27034_15_gram463_run0 : Option (Grid 12) := box27034_15_gram463_run0Rows.map Grid.ofRows
private theorem box27034_15_gram463_run0_eq : (box27034_15_gram462_left.bind (run row27034Orientation.signs 15 0x603232403210429692b4b463324142312140b496429692b46394b9636340)) = box27034_15_gram463_run0 := by decide +kernel

private theorem box27034_15_gram463_run : box27034_15_gram462_left.bind (run row27034Orientation.signs 15 0x603232403210429692b4b463324142312140b496429692b46394b9636340) = box27034_15_gram463_run0 :=
  box27034_15_gram463_run0_eq

def box27034_15_gram463 : Tree 12 := .close 15 0x603232403210429692b4b463324142312140b496429692b46394b9636340
private theorem box27034_15_gram463_checked : box27034_15_gram463.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram462_left = true :=
  Tree.checkToFrom_close_eq box27034_15_gram463_run (by decide +kernel)

private def box27034_15_gram464_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram462_right.bind (run row27034Orientation.signs 8 0x43213240429692b4b963b46342606340))).map Grid.toRows)
private def box27034_15_gram464_run0 : Option (Grid 12) := box27034_15_gram464_run0Rows.map Grid.ofRows
private theorem box27034_15_gram464_run0_eq : (box27034_15_gram462_right.bind (run row27034Orientation.signs 8 0x43213240429692b4b963b46342606340)) = box27034_15_gram464_run0 := by decide +kernel

private theorem box27034_15_gram464_run : box27034_15_gram462_right.bind (run row27034Orientation.signs 8 0x43213240429692b4b963b46342606340) = box27034_15_gram464_run0 :=
  box27034_15_gram464_run0_eq

def box27034_15_gram464 : Tree 12 := .close 8 0x43213240429692b4b963b46342606340
private theorem box27034_15_gram464_checked : box27034_15_gram464.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram462_right = true :=
  Tree.checkToFrom_close_eq box27034_15_gram464_run (by decide +kernel)

def box27034_15_gram462 : Tree 12 := .split 18 0x429693b492b4429692b3b96393b4b96393b4b9634231b410b310321021b0b120b2606340 4 6 (-187221046937460) box27034_15_gram463 box27034_15_gram464
private theorem box27034_15_gram462_checked : box27034_15_gram462.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram461_left = true :=
  Tree.checkToFrom_split_eq box27034_15_gram462_run box27034_15_gram462_left_eq box27034_15_gram462_right_eq box27034_15_gram463_checked box27034_15_gram464_checked

private def box27034_15_gram465_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram461_right.bind (run row27034Orientation.signs 32 0x914393629142934192414231632132402140423032109143916232412140429693b492b442312140b4103210429692b4b963423121b0b120b410b310631032104296936492b3b96321b0b260b160634061406120))).map Grid.toRows)
private def box27034_15_gram465_run0 : Option (Grid 12) := box27034_15_gram465_run0Rows.map Grid.ofRows
private theorem box27034_15_gram465_run0_eq : (box27034_15_gram461_right.bind (run row27034Orientation.signs 32 0x914393629142934192414231632132402140423032109143916232412140429693b492b442312140b4103210429692b4b963423121b0b120b410b310631032104296936492b3b96321b0b260b160634061406120)) = box27034_15_gram465_run0 := by decide +kernel

private def box27034_15_gram465_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram465_run0.bind (run row27034Orientation.signs 10 0x9143936291429341924142316321324021404230))).map Grid.toRows)
private def box27034_15_gram465_run32 : Option (Grid 12) := box27034_15_gram465_run32Rows.map Grid.ofRows
private theorem box27034_15_gram465_run32_eq : (box27034_15_gram465_run0.bind (run row27034Orientation.signs 10 0x9143936291429341924142316321324021404230)) = box27034_15_gram465_run32 := by decide +kernel

private theorem box27034_15_gram465_run : box27034_15_gram461_right.bind (run row27034Orientation.signs 42 0x914393629142934192414231632132402140423032109143916232412140429693b492b442312140b4103210429692b4b963423121b0b120b410b310631032104296936492b3b96321b0b260b160634061406120) = box27034_15_gram465_run32 :=
  run_from_eq row27034Orientation.signs 32 10 0x914393629142934192414231632132402140423032109143916232412140429693b492b442312140b4103210429692b4b963423121b0b120b410b310631032104296936492b3b96321b0b260b160634061406120 box27034_15_gram465_run0_eq (box27034_15_gram465_run32_eq)

def box27034_15_gram465 : Tree 12 := .close 42 0x914393629142934192414231632132402140423032109143916232412140429693b492b442312140b4103210429692b4b963423121b0b120b410b310631032104296936492b3b96321b0b260b160634061406120
private theorem box27034_15_gram465_checked : box27034_15_gram465.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram461_right = true :=
  Tree.checkToFrom_close_eq box27034_15_gram465_run (by decide +kernel)

def box27034_15_gram461 : Tree 12 := .split 4 0x321021b0b140b310 0 6 (142265425513499) box27034_15_gram462 box27034_15_gram465
private theorem box27034_15_gram461_checked : box27034_15_gram461.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram460_left = true :=
  Tree.checkToFrom_split_eq box27034_15_gram461_run box27034_15_gram461_left_eq box27034_15_gram461_right_eq box27034_15_gram462_checked box27034_15_gram465_checked

private def box27034_15_gram466_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram460_right.bind (run row27034Orientation.signs 2 0xb430b130))).map Grid.toRows)
private def box27034_15_gram466_run0 : Option (Grid 12) := box27034_15_gram466_run0Rows.map Grid.ofRows
private theorem box27034_15_gram466_run0_eq : (box27034_15_gram460_right.bind (run row27034Orientation.signs 2 0xb430b130)) = box27034_15_gram466_run0 := by decide +kernel

private theorem box27034_15_gram466_run : box27034_15_gram460_right.bind (run row27034Orientation.signs 2 0xb430b130) = box27034_15_gram466_run0 :=
  box27034_15_gram466_run0_eq

private def box27034_15_gram466_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram466_run0 0 0 0 6 (142265425513499) false).map Grid.toRows)
private def box27034_15_gram466_left : Option (Grid 12) := box27034_15_gram466_leftRows.map Grid.ofRows
private theorem box27034_15_gram466_left_eq : splitChild? row27034Orientation.signs box27034_15_gram466_run0 0 0 0 6 (142265425513499) false = box27034_15_gram466_left := by decide +kernel

private def box27034_15_gram466_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram466_run0 0 0 0 6 (142265425513499) true).map Grid.toRows)
private def box27034_15_gram466_right : Option (Grid 12) := box27034_15_gram466_rightRows.map Grid.ofRows
private theorem box27034_15_gram466_right_eq : splitChild? row27034Orientation.signs box27034_15_gram466_run0 0 0 0 6 (142265425513499) true = box27034_15_gram466_right := by decide +kernel

private def box27034_15_gram467_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram466_left.bind (run row27034Orientation.signs 32 0x10949143914293419241904142319031214042303210914391629062934132412140429692b391439162423161b02140429693b492b3b963b1434231b410b310321093b4b96321b0b120b410b310b260b1606340))).map Grid.toRows)
private def box27034_15_gram467_run0 : Option (Grid 12) := box27034_15_gram467_run0Rows.map Grid.ofRows
private theorem box27034_15_gram467_run0_eq : (box27034_15_gram466_left.bind (run row27034Orientation.signs 32 0x10949143914293419241904142319031214042303210914391629062934132412140429692b391439162423161b02140429693b492b3b963b1434231b410b310321093b4b96321b0b120b410b310b260b1606340)) = box27034_15_gram467_run0 := by decide +kernel

private def box27034_15_gram467_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram467_run0.bind (run row27034Orientation.signs 10 0x1094914391429341924190414231903121404230))).map Grid.toRows)
private def box27034_15_gram467_run32 : Option (Grid 12) := box27034_15_gram467_run32Rows.map Grid.ofRows
private theorem box27034_15_gram467_run32_eq : (box27034_15_gram467_run0.bind (run row27034Orientation.signs 10 0x1094914391429341924190414231903121404230)) = box27034_15_gram467_run32 := by decide +kernel

private theorem box27034_15_gram467_run : box27034_15_gram466_left.bind (run row27034Orientation.signs 42 0x10949143914293419241904142319031214042303210914391629062934132412140429692b391439162423161b02140429693b492b3b963b1434231b410b310321093b4b96321b0b120b410b310b260b1606340) = box27034_15_gram467_run32 :=
  run_from_eq row27034Orientation.signs 32 10 0x10949143914293419241904142319031214042303210914391629062934132412140429692b391439162423161b02140429693b492b3b963b1434231b410b310321093b4b96321b0b120b410b310b260b1606340 box27034_15_gram467_run0_eq (box27034_15_gram467_run32_eq)

def box27034_15_gram467 : Tree 12 := .close 42 0x10949143914293419241904142319031214042303210914391629062934132412140429692b391439162423161b02140429693b492b3b963b1434231b410b310321093b4b96321b0b120b410b310b260b1606340
private theorem box27034_15_gram467_checked : box27034_15_gram467.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram466_left = true :=
  Tree.checkToFrom_close_eq box27034_15_gram467_run (by decide +kernel)

private def box27034_15_gram468_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram466_right.bind (run row27034Orientation.signs 16 0x312032404230429692b3b963423132b0b3103210936421b0b260b16063406120))).map Grid.toRows)
private def box27034_15_gram468_run0 : Option (Grid 12) := box27034_15_gram468_run0Rows.map Grid.ofRows
private theorem box27034_15_gram468_run0_eq : (box27034_15_gram466_right.bind (run row27034Orientation.signs 16 0x312032404230429692b3b963423132b0b3103210936421b0b260b16063406120)) = box27034_15_gram468_run0 := by decide +kernel

private theorem box27034_15_gram468_run : box27034_15_gram466_right.bind (run row27034Orientation.signs 16 0x312032404230429692b3b963423132b0b3103210936421b0b260b16063406120) = box27034_15_gram468_run0 :=
  box27034_15_gram468_run0_eq

def box27034_15_gram468 : Tree 12 := .close 16 0x312032404230429692b3b963423132b0b3103210936421b0b260b16063406120
private theorem box27034_15_gram468_checked : box27034_15_gram468.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram466_right = true :=
  Tree.checkToFrom_close_eq box27034_15_gram468_run (by decide +kernel)

def box27034_15_gram466 : Tree 12 := .split 2 0xb430b130 0 6 (142265425513499) box27034_15_gram467 box27034_15_gram468
private theorem box27034_15_gram466_checked : box27034_15_gram466.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram460_right = true :=
  Tree.checkToFrom_split_eq box27034_15_gram466_run box27034_15_gram466_left_eq box27034_15_gram466_right_eq box27034_15_gram467_checked box27034_15_gram468_checked

def box27034_15_gram460 : Tree 12 := .split 4 0x9364b49663946340 0 11 (140173344574395) box27034_15_gram461 box27034_15_gram466
private theorem box27034_15_gram460_checked : box27034_15_gram460.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram459_left = true :=
  Tree.checkToFrom_split_eq box27034_15_gram460_run box27034_15_gram460_left_eq box27034_15_gram460_right_eq box27034_15_gram461_checked box27034_15_gram466_checked

private theorem box27034_15_gram469_run : box27034_15_gram459_right.bind (run row27034Orientation.signs 0 0x0) = box27034_15_gram459_right :=
  run_from_zero row27034Orientation.signs 0 box27034_15_gram459_right

private def box27034_15_gram469_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram459_right 0 0 0 11 (140173344574395) false).map Grid.toRows)
private def box27034_15_gram469_left : Option (Grid 12) := box27034_15_gram469_leftRows.map Grid.ofRows
private theorem box27034_15_gram469_left_eq : splitChild? row27034Orientation.signs box27034_15_gram459_right 0 0 0 11 (140173344574395) false = box27034_15_gram469_left := by decide +kernel

private def box27034_15_gram469_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram459_right 0 0 0 11 (140173344574395) true).map Grid.toRows)
private def box27034_15_gram469_right : Option (Grid 12) := box27034_15_gram469_rightRows.map Grid.ofRows
private theorem box27034_15_gram469_right_eq : splitChild? row27034Orientation.signs box27034_15_gram459_right 0 0 0 11 (140173344574395) true = box27034_15_gram469_right := by decide +kernel

private def box27034_15_gram470_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram469_left.bind (run row27034Orientation.signs 8 0x423121b0b120321021b0b260b430b130))).map Grid.toRows)
private def box27034_15_gram470_run0 : Option (Grid 12) := box27034_15_gram470_run0Rows.map Grid.ofRows
private theorem box27034_15_gram470_run0_eq : (box27034_15_gram469_left.bind (run row27034Orientation.signs 8 0x423121b0b120321021b0b260b430b130)) = box27034_15_gram470_run0 := by decide +kernel

private theorem box27034_15_gram470_run : box27034_15_gram469_left.bind (run row27034Orientation.signs 8 0x423121b0b120321021b0b260b430b130) = box27034_15_gram470_run0 :=
  box27034_15_gram470_run0_eq

private def box27034_15_gram470_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram470_run0 0 0 0 6 (142265425513499) false).map Grid.toRows)
private def box27034_15_gram470_left : Option (Grid 12) := box27034_15_gram470_leftRows.map Grid.ofRows
private theorem box27034_15_gram470_left_eq : splitChild? row27034Orientation.signs box27034_15_gram470_run0 0 0 0 6 (142265425513499) false = box27034_15_gram470_left := by decide +kernel

private def box27034_15_gram470_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram470_run0 0 0 0 6 (142265425513499) true).map Grid.toRows)
private def box27034_15_gram470_right : Option (Grid 12) := box27034_15_gram470_rightRows.map Grid.ofRows
private theorem box27034_15_gram470_right_eq : splitChild? row27034Orientation.signs box27034_15_gram470_run0 0 0 0 6 (142265425513499) true = box27034_15_gram470_right := by decide +kernel

private def box27034_15_gram471_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram470_left.bind (run row27034Orientation.signs 3 0x631061b0b260))).map Grid.toRows)
private def box27034_15_gram471_run0 : Option (Grid 12) := box27034_15_gram471_run0Rows.map Grid.ofRows
private theorem box27034_15_gram471_run0_eq : (box27034_15_gram470_left.bind (run row27034Orientation.signs 3 0x631061b0b260)) = box27034_15_gram471_run0 := by decide +kernel

private theorem box27034_15_gram471_run : box27034_15_gram470_left.bind (run row27034Orientation.signs 3 0x631061b0b260) = box27034_15_gram471_run0 :=
  box27034_15_gram471_run0_eq

private def box27034_15_gram471_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram471_run0 0 0 4 6 (-142265425513501) false).map Grid.toRows)
private def box27034_15_gram471_left : Option (Grid 12) := box27034_15_gram471_leftRows.map Grid.ofRows
private theorem box27034_15_gram471_left_eq : splitChild? row27034Orientation.signs box27034_15_gram471_run0 0 0 4 6 (-142265425513501) false = box27034_15_gram471_left := by decide +kernel

private def box27034_15_gram471_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram471_run0 0 0 4 6 (-142265425513501) true).map Grid.toRows)
private def box27034_15_gram471_right : Option (Grid 12) := box27034_15_gram471_rightRows.map Grid.ofRows
private theorem box27034_15_gram471_right_eq : splitChild? row27034Orientation.signs box27034_15_gram471_run0 0 0 4 6 (-142265425513501) true = box27034_15_gram471_right := by decide +kernel

private def box27034_15_gram472_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram471_left.bind (run row27034Orientation.signs 15 0xb294b96492b3b96342b0b4606340b410b310631093644260b16063406140))).map Grid.toRows)
private def box27034_15_gram472_run0 : Option (Grid 12) := box27034_15_gram472_run0Rows.map Grid.ofRows
private theorem box27034_15_gram472_run0_eq : (box27034_15_gram471_left.bind (run row27034Orientation.signs 15 0xb294b96492b3b96342b0b4606340b410b310631093644260b16063406140)) = box27034_15_gram472_run0 := by decide +kernel

private theorem box27034_15_gram472_run : box27034_15_gram471_left.bind (run row27034Orientation.signs 15 0xb294b96492b3b96342b0b4606340b410b310631093644260b16063406140) = box27034_15_gram472_run0 :=
  box27034_15_gram472_run0_eq

def box27034_15_gram472 : Tree 12 := .close 15 0xb294b96492b3b96342b0b4606340b410b310631093644260b16063406140
private theorem box27034_15_gram472_checked : box27034_15_gram472.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram471_left = true :=
  Tree.checkToFrom_close_eq box27034_15_gram472_run (by decide +kernel)

private def box27034_15_gram473_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram471_right.bind (run row27034Orientation.signs 4 0x41b0b460b1606140))).map Grid.toRows)
private def box27034_15_gram473_run0 : Option (Grid 12) := box27034_15_gram473_run0Rows.map Grid.ofRows
private theorem box27034_15_gram473_run0_eq : (box27034_15_gram471_right.bind (run row27034Orientation.signs 4 0x41b0b460b1606140)) = box27034_15_gram473_run0 := by decide +kernel

private theorem box27034_15_gram473_run : box27034_15_gram471_right.bind (run row27034Orientation.signs 4 0x41b0b460b1606140) = box27034_15_gram473_run0 :=
  box27034_15_gram473_run0_eq

def box27034_15_gram473 : Tree 12 := .close 4 0x41b0b460b1606140
private theorem box27034_15_gram473_checked : box27034_15_gram473.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram471_right = true :=
  Tree.checkToFrom_close_eq box27034_15_gram473_run (by decide +kernel)

def box27034_15_gram471 : Tree 12 := .split 3 0x631061b0b260 4 6 (-142265425513501) box27034_15_gram472 box27034_15_gram473
private theorem box27034_15_gram471_checked : box27034_15_gram471.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram470_left = true :=
  Tree.checkToFrom_split_eq box27034_15_gram471_run box27034_15_gram471_left_eq box27034_15_gram471_right_eq box27034_15_gram472_checked box27034_15_gram473_checked

private def box27034_15_gram474_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram470_right.bind (run row27034Orientation.signs 7 0xb310321021b0b1209364b2606340))).map Grid.toRows)
private def box27034_15_gram474_run0 : Option (Grid 12) := box27034_15_gram474_run0Rows.map Grid.ofRows
private theorem box27034_15_gram474_run0_eq : (box27034_15_gram470_right.bind (run row27034Orientation.signs 7 0xb310321021b0b1209364b2606340)) = box27034_15_gram474_run0 := by decide +kernel

private theorem box27034_15_gram474_run : box27034_15_gram470_right.bind (run row27034Orientation.signs 7 0xb310321021b0b1209364b2606340) = box27034_15_gram474_run0 :=
  box27034_15_gram474_run0_eq

private def box27034_15_gram474_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram474_run0 0 0 4 6 (-142265425513501) false).map Grid.toRows)
private def box27034_15_gram474_left : Option (Grid 12) := box27034_15_gram474_leftRows.map Grid.ofRows
private theorem box27034_15_gram474_left_eq : splitChild? row27034Orientation.signs box27034_15_gram474_run0 0 0 4 6 (-142265425513501) false = box27034_15_gram474_left := by decide +kernel

private def box27034_15_gram474_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram474_run0 0 0 4 6 (-142265425513501) true).map Grid.toRows)
private def box27034_15_gram474_right : Option (Grid 12) := box27034_15_gram474_rightRows.map Grid.ofRows
private theorem box27034_15_gram474_right_eq : splitChild? row27034Orientation.signs box27034_15_gram474_run0 0 0 4 6 (-142265425513501) true = box27034_15_gram474_right := by decide +kernel

private def box27034_15_gram475_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram474_left.bind (run row27034Orientation.signs 8 0x6240429692b3b9636394936442606340))).map Grid.toRows)
private def box27034_15_gram475_run0 : Option (Grid 12) := box27034_15_gram475_run0Rows.map Grid.ofRows
private theorem box27034_15_gram475_run0_eq : (box27034_15_gram474_left.bind (run row27034Orientation.signs 8 0x6240429692b3b9636394936442606340)) = box27034_15_gram475_run0 := by decide +kernel

private theorem box27034_15_gram475_run : box27034_15_gram474_left.bind (run row27034Orientation.signs 8 0x6240429692b3b9636394936442606340) = box27034_15_gram475_run0 :=
  box27034_15_gram475_run0_eq

def box27034_15_gram475 : Tree 12 := .close 8 0x6240429692b3b9636394936442606340
private theorem box27034_15_gram475_checked : box27034_15_gram475.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram474_left = true :=
  Tree.checkToFrom_close_eq box27034_15_gram475_run (by decide +kernel)

private def box27034_15_gram476_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram474_right.bind (run row27034Orientation.signs 6 0x6420429692b3b96342606340))).map Grid.toRows)
private def box27034_15_gram476_run0 : Option (Grid 12) := box27034_15_gram476_run0Rows.map Grid.ofRows
private theorem box27034_15_gram476_run0_eq : (box27034_15_gram474_right.bind (run row27034Orientation.signs 6 0x6420429692b3b96342606340)) = box27034_15_gram476_run0 := by decide +kernel

private theorem box27034_15_gram476_run : box27034_15_gram474_right.bind (run row27034Orientation.signs 6 0x6420429692b3b96342606340) = box27034_15_gram476_run0 :=
  box27034_15_gram476_run0_eq

def box27034_15_gram476 : Tree 12 := .close 6 0x6420429692b3b96342606340
private theorem box27034_15_gram476_checked : box27034_15_gram476.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram474_right = true :=
  Tree.checkToFrom_close_eq box27034_15_gram476_run (by decide +kernel)

def box27034_15_gram474 : Tree 12 := .split 7 0xb310321021b0b1209364b2606340 4 6 (-142265425513501) box27034_15_gram475 box27034_15_gram476
private theorem box27034_15_gram474_checked : box27034_15_gram474.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram470_right = true :=
  Tree.checkToFrom_split_eq box27034_15_gram474_run box27034_15_gram474_left_eq box27034_15_gram474_right_eq box27034_15_gram475_checked box27034_15_gram476_checked

def box27034_15_gram470 : Tree 12 := .split 8 0x423121b0b120321021b0b260b430b130 0 6 (142265425513499) box27034_15_gram471 box27034_15_gram474
private theorem box27034_15_gram470_checked : box27034_15_gram470.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram469_left = true :=
  Tree.checkToFrom_split_eq box27034_15_gram470_run box27034_15_gram470_left_eq box27034_15_gram470_right_eq box27034_15_gram471_checked box27034_15_gram474_checked

private def box27034_15_gram477_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram469_right.bind (run row27034Orientation.signs 32 0x429692b4b26492b3b963b4634230632032403210936460423241423163216340214032104231214032104231214032104231214032104231214042b642312140b410b310321042b6423161b021b0b120b410b210321021b0b260b430b130b120))).map Grid.toRows)
private def box27034_15_gram477_run0 : Option (Grid 12) := box27034_15_gram477_run0Rows.map Grid.ofRows
private theorem box27034_15_gram477_run0_eq : (box27034_15_gram469_right.bind (run row27034Orientation.signs 32 0x429692b4b26492b3b963b4634230632032403210936460423241423163216340214032104231214032104231214032104231214032104231214042b642312140b410b310321042b6423161b021b0b120b410b210321021b0b260b430b130b120)) = box27034_15_gram477_run0 := by decide +kernel

private def box27034_15_gram477_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram477_run0.bind (run row27034Orientation.signs 16 0x429692b4b26492b3b963b4634230632032403210936460423241423163216340))).map Grid.toRows)
private def box27034_15_gram477_run32 : Option (Grid 12) := box27034_15_gram477_run32Rows.map Grid.ofRows
private theorem box27034_15_gram477_run32_eq : (box27034_15_gram477_run0.bind (run row27034Orientation.signs 16 0x429692b4b26492b3b963b4634230632032403210936460423241423163216340)) = box27034_15_gram477_run32 := by decide +kernel

private theorem box27034_15_gram477_run : box27034_15_gram469_right.bind (run row27034Orientation.signs 48 0x429692b4b26492b3b963b4634230632032403210936460423241423163216340214032104231214032104231214032104231214032104231214042b642312140b410b310321042b6423161b021b0b120b410b210321021b0b260b430b130b120) = box27034_15_gram477_run32 :=
  run_from_eq row27034Orientation.signs 32 16 0x429692b4b26492b3b963b4634230632032403210936460423241423163216340214032104231214032104231214032104231214032104231214042b642312140b410b310321042b6423161b021b0b120b410b210321021b0b260b430b130b120 box27034_15_gram477_run0_eq (box27034_15_gram477_run32_eq)

def box27034_15_gram477 : Tree 12 := .close 48 0x429692b4b26492b3b963b4634230632032403210936460423241423163216340214032104231214032104231214032104231214032104231214042b642312140b410b310321042b6423161b021b0b120b410b210321021b0b260b430b130b120
private theorem box27034_15_gram477_checked : box27034_15_gram477.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram469_right = true :=
  Tree.checkToFrom_close_eq box27034_15_gram477_run (by decide +kernel)

def box27034_15_gram469 : Tree 12 := .split 0 0x0 0 11 (140173344574395) box27034_15_gram470 box27034_15_gram477
private theorem box27034_15_gram469_checked : box27034_15_gram469.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram459_right = true :=
  Tree.checkToFrom_split_eq box27034_15_gram469_run box27034_15_gram469_left_eq box27034_15_gram469_right_eq box27034_15_gram470_checked box27034_15_gram477_checked

def box27034_15_gram459 : Tree 12 := .split 2 0xb2604260 4 6 (-164743236225480) box27034_15_gram460 box27034_15_gram469
private theorem box27034_15_gram459_checked : box27034_15_gram459.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram458_left = true :=
  Tree.checkToFrom_split_eq box27034_15_gram459_run box27034_15_gram459_left_eq box27034_15_gram459_right_eq box27034_15_gram460_checked box27034_15_gram469_checked

private def box27034_15_gram478_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram458_right.bind (run row27034Orientation.signs 2 0xb2606120))).map Grid.toRows)
private def box27034_15_gram478_run0 : Option (Grid 12) := box27034_15_gram478_run0Rows.map Grid.ofRows
private theorem box27034_15_gram478_run0_eq : (box27034_15_gram458_right.bind (run row27034Orientation.signs 2 0xb2606120)) = box27034_15_gram478_run0 := by decide +kernel

private theorem box27034_15_gram478_run : box27034_15_gram458_right.bind (run row27034Orientation.signs 2 0xb2606120) = box27034_15_gram478_run0 :=
  box27034_15_gram478_run0_eq

private def box27034_15_gram478_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram478_run0 0 0 4 6 (-164743236225480) false).map Grid.toRows)
private def box27034_15_gram478_left : Option (Grid 12) := box27034_15_gram478_leftRows.map Grid.ofRows
private theorem box27034_15_gram478_left_eq : splitChild? row27034Orientation.signs box27034_15_gram478_run0 0 0 4 6 (-164743236225480) false = box27034_15_gram478_left := by decide +kernel

private def box27034_15_gram478_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram478_run0 0 0 4 6 (-164743236225480) true).map Grid.toRows)
private def box27034_15_gram478_right : Option (Grid 12) := box27034_15_gram478_rightRows.map Grid.ofRows
private theorem box27034_15_gram478_right_eq : splitChild? row27034Orientation.signs box27034_15_gram478_run0 0 0 4 6 (-164743236225480) true = box27034_15_gram478_right := by decide +kernel

private def box27034_15_gram479_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram478_left.bind (run row27034Orientation.signs 1 0x6041))).map Grid.toRows)
private def box27034_15_gram479_run0 : Option (Grid 12) := box27034_15_gram479_run0Rows.map Grid.ofRows
private theorem box27034_15_gram479_run0_eq : (box27034_15_gram478_left.bind (run row27034Orientation.signs 1 0x6041)) = box27034_15_gram479_run0 := by decide +kernel

private theorem box27034_15_gram479_run : box27034_15_gram478_left.bind (run row27034Orientation.signs 1 0x6041) = box27034_15_gram479_run0 :=
  box27034_15_gram479_run0_eq

def box27034_15_gram479 : Tree 12 := .close 1 0x6041
private theorem box27034_15_gram479_checked : box27034_15_gram479.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram478_left = true :=
  Tree.checkToFrom_close_eq box27034_15_gram479_run (by decide +kernel)

private theorem box27034_15_gram480_run : box27034_15_gram478_right.bind (run row27034Orientation.signs 0 0x0) = box27034_15_gram478_right :=
  run_from_zero row27034Orientation.signs 0 box27034_15_gram478_right

private def box27034_15_gram480_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram478_right 0 0 0 11 (140173344574395) false).map Grid.toRows)
private def box27034_15_gram480_left : Option (Grid 12) := box27034_15_gram480_leftRows.map Grid.ofRows
private theorem box27034_15_gram480_left_eq : splitChild? row27034Orientation.signs box27034_15_gram478_right 0 0 0 11 (140173344574395) false = box27034_15_gram480_left := by decide +kernel

private def box27034_15_gram480_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram478_right 0 0 0 11 (140173344574395) true).map Grid.toRows)
private def box27034_15_gram480_right : Option (Grid 12) := box27034_15_gram480_rightRows.map Grid.ofRows
private theorem box27034_15_gram480_right_eq : splitChild? row27034Orientation.signs box27034_15_gram478_right 0 0 0 11 (140173344574395) true = box27034_15_gram480_right := by decide +kernel

private def box27034_15_gram481_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram480_left.bind (run row27034Orientation.signs 1 0xb130))).map Grid.toRows)
private def box27034_15_gram481_run0 : Option (Grid 12) := box27034_15_gram481_run0Rows.map Grid.ofRows
private theorem box27034_15_gram481_run0_eq : (box27034_15_gram480_left.bind (run row27034Orientation.signs 1 0xb130)) = box27034_15_gram481_run0 := by decide +kernel

private theorem box27034_15_gram481_run : box27034_15_gram480_left.bind (run row27034Orientation.signs 1 0xb130) = box27034_15_gram481_run0 :=
  box27034_15_gram481_run0_eq

private def box27034_15_gram481_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram481_run0 0 0 0 6 (187221046937459) false).map Grid.toRows)
private def box27034_15_gram481_left : Option (Grid 12) := box27034_15_gram481_leftRows.map Grid.ofRows
private theorem box27034_15_gram481_left_eq : splitChild? row27034Orientation.signs box27034_15_gram481_run0 0 0 0 6 (187221046937459) false = box27034_15_gram481_left := by decide +kernel

private def box27034_15_gram481_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram481_run0 0 0 0 6 (187221046937459) true).map Grid.toRows)
private def box27034_15_gram481_right : Option (Grid 12) := box27034_15_gram481_rightRows.map Grid.ofRows
private theorem box27034_15_gram481_right_eq : splitChild? row27034Orientation.signs box27034_15_gram481_run0 0 0 0 6 (187221046937459) true = box27034_15_gram481_right := by decide +kernel

private def box27034_15_gram482_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram481_left.bind (run row27034Orientation.signs 9 0x423132b0b310321021b0b1209364b2606340))).map Grid.toRows)
private def box27034_15_gram482_run0 : Option (Grid 12) := box27034_15_gram482_run0Rows.map Grid.ofRows
private theorem box27034_15_gram482_run0_eq : (box27034_15_gram481_left.bind (run row27034Orientation.signs 9 0x423132b0b310321021b0b1209364b2606340)) = box27034_15_gram482_run0 := by decide +kernel

private theorem box27034_15_gram482_run : box27034_15_gram481_left.bind (run row27034Orientation.signs 9 0x423132b0b310321021b0b1209364b2606340) = box27034_15_gram482_run0 :=
  box27034_15_gram482_run0_eq

private def box27034_15_gram482_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram482_run0 0 0 4 6 (-142265425513501) false).map Grid.toRows)
private def box27034_15_gram482_left : Option (Grid 12) := box27034_15_gram482_leftRows.map Grid.ofRows
private theorem box27034_15_gram482_left_eq : splitChild? row27034Orientation.signs box27034_15_gram482_run0 0 0 4 6 (-142265425513501) false = box27034_15_gram482_left := by decide +kernel

private def box27034_15_gram482_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram482_run0 0 0 4 6 (-142265425513501) true).map Grid.toRows)
private def box27034_15_gram482_right : Option (Grid 12) := box27034_15_gram482_rightRows.map Grid.ofRows
private theorem box27034_15_gram482_right_eq : splitChild? row27034Orientation.signs box27034_15_gram482_run0 0 0 4 6 (-142265425513501) true = box27034_15_gram482_right := by decide +kernel

private def box27034_15_gram483_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram482_left.bind (run row27034Orientation.signs 9 0x423042963296936492b3b963639493646340))).map Grid.toRows)
private def box27034_15_gram483_run0 : Option (Grid 12) := box27034_15_gram483_run0Rows.map Grid.ofRows
private theorem box27034_15_gram483_run0_eq : (box27034_15_gram482_left.bind (run row27034Orientation.signs 9 0x423042963296936492b3b963639493646340)) = box27034_15_gram483_run0 := by decide +kernel

private theorem box27034_15_gram483_run : box27034_15_gram482_left.bind (run row27034Orientation.signs 9 0x423042963296936492b3b963639493646340) = box27034_15_gram483_run0 :=
  box27034_15_gram483_run0_eq

def box27034_15_gram483 : Tree 12 := .close 9 0x423042963296936492b3b963639493646340
private theorem box27034_15_gram483_checked : box27034_15_gram483.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram482_left = true :=
  Tree.checkToFrom_close_eq box27034_15_gram483_run (by decide +kernel)

private def box27034_15_gram484_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram482_right.bind (run row27034Orientation.signs 9 0x429692b3423121404296936492b3b9636340))).map Grid.toRows)
private def box27034_15_gram484_run0 : Option (Grid 12) := box27034_15_gram484_run0Rows.map Grid.ofRows
private theorem box27034_15_gram484_run0_eq : (box27034_15_gram482_right.bind (run row27034Orientation.signs 9 0x429692b3423121404296936492b3b9636340)) = box27034_15_gram484_run0 := by decide +kernel

private theorem box27034_15_gram484_run : box27034_15_gram482_right.bind (run row27034Orientation.signs 9 0x429692b3423121404296936492b3b9636340) = box27034_15_gram484_run0 :=
  box27034_15_gram484_run0_eq

def box27034_15_gram484 : Tree 12 := .close 9 0x429692b3423121404296936492b3b9636340
private theorem box27034_15_gram484_checked : box27034_15_gram484.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram482_right = true :=
  Tree.checkToFrom_close_eq box27034_15_gram484_run (by decide +kernel)

def box27034_15_gram482 : Tree 12 := .split 9 0x423132b0b310321021b0b1209364b2606340 4 6 (-142265425513501) box27034_15_gram483 box27034_15_gram484
private theorem box27034_15_gram482_checked : box27034_15_gram482.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram481_left = true :=
  Tree.checkToFrom_split_eq box27034_15_gram482_run box27034_15_gram482_left_eq box27034_15_gram482_right_eq box27034_15_gram483_checked box27034_15_gram484_checked

private def box27034_15_gram485_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram481_right.bind (run row27034Orientation.signs 16 0x3240429692b3b9634231b31032109364643132b021b0b260b160634061406120))).map Grid.toRows)
private def box27034_15_gram485_run0 : Option (Grid 12) := box27034_15_gram485_run0Rows.map Grid.ofRows
private theorem box27034_15_gram485_run0_eq : (box27034_15_gram481_right.bind (run row27034Orientation.signs 16 0x3240429692b3b9634231b31032109364643132b021b0b260b160634061406120)) = box27034_15_gram485_run0 := by decide +kernel

private theorem box27034_15_gram485_run : box27034_15_gram481_right.bind (run row27034Orientation.signs 16 0x3240429692b3b9634231b31032109364643132b021b0b260b160634061406120) = box27034_15_gram485_run0 :=
  box27034_15_gram485_run0_eq

def box27034_15_gram485 : Tree 12 := .close 16 0x3240429692b3b9634231b31032109364643132b021b0b260b160634061406120
private theorem box27034_15_gram485_checked : box27034_15_gram485.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram481_right = true :=
  Tree.checkToFrom_close_eq box27034_15_gram485_run (by decide +kernel)

def box27034_15_gram481 : Tree 12 := .split 1 0xb130 0 6 (187221046937459) box27034_15_gram482 box27034_15_gram485
private theorem box27034_15_gram481_checked : box27034_15_gram481.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram480_left = true :=
  Tree.checkToFrom_split_eq box27034_15_gram481_run box27034_15_gram481_left_eq box27034_15_gram481_right_eq box27034_15_gram482_checked box27034_15_gram485_checked

private def box27034_15_gram486_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram480_right.bind (run row27034Orientation.signs 23 0x3240429692b4b96492b3423132b0b410321042b693b4b964b16261b021b0b120b410b310b210b260b430b130b120))).map Grid.toRows)
private def box27034_15_gram486_run0 : Option (Grid 12) := box27034_15_gram486_run0Rows.map Grid.ofRows
private theorem box27034_15_gram486_run0_eq : (box27034_15_gram480_right.bind (run row27034Orientation.signs 23 0x3240429692b4b96492b3423132b0b410321042b693b4b964b16261b021b0b120b410b310b210b260b430b130b120)) = box27034_15_gram486_run0 := by decide +kernel

private theorem box27034_15_gram486_run : box27034_15_gram480_right.bind (run row27034Orientation.signs 23 0x3240429692b4b96492b3423132b0b410321042b693b4b964b16261b021b0b120b410b310b210b260b430b130b120) = box27034_15_gram486_run0 :=
  box27034_15_gram486_run0_eq

def box27034_15_gram486 : Tree 12 := .close 23 0x3240429692b4b96492b3423132b0b410321042b693b4b964b16261b021b0b120b410b310b210b260b430b130b120
private theorem box27034_15_gram486_checked : box27034_15_gram486.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram480_right = true :=
  Tree.checkToFrom_close_eq box27034_15_gram486_run (by decide +kernel)

def box27034_15_gram480 : Tree 12 := .split 0 0x0 0 11 (140173344574395) box27034_15_gram481 box27034_15_gram486
private theorem box27034_15_gram480_checked : box27034_15_gram480.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram478_right = true :=
  Tree.checkToFrom_split_eq box27034_15_gram480_run box27034_15_gram480_left_eq box27034_15_gram480_right_eq box27034_15_gram481_checked box27034_15_gram486_checked

def box27034_15_gram478 : Tree 12 := .split 2 0xb2606120 4 6 (-164743236225480) box27034_15_gram479 box27034_15_gram480
private theorem box27034_15_gram478_checked : box27034_15_gram478.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram458_right = true :=
  Tree.checkToFrom_split_eq box27034_15_gram478_run box27034_15_gram478_left_eq box27034_15_gram478_right_eq box27034_15_gram479_checked box27034_15_gram480_checked

def box27034_15_gram458 : Tree 12 := .split 0 0x0 0 6 (164743236225479) box27034_15_gram459 box27034_15_gram478
private theorem box27034_15_gram458_checked : box27034_15_gram458.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram457_left = true :=
  Tree.checkToFrom_split_eq box27034_15_gram458_run box27034_15_gram458_left_eq box27034_15_gram458_right_eq box27034_15_gram459_checked box27034_15_gram478_checked

private def box27034_15_gram487_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram457_right.bind (run row27034Orientation.signs 1 0xb180))).map Grid.toRows)
private def box27034_15_gram487_run0 : Option (Grid 12) := box27034_15_gram487_run0Rows.map Grid.ofRows
private theorem box27034_15_gram487_run0_eq : (box27034_15_gram457_right.bind (run row27034Orientation.signs 1 0xb180)) = box27034_15_gram487_run0 := by decide +kernel

private theorem box27034_15_gram487_run : box27034_15_gram457_right.bind (run row27034Orientation.signs 1 0xb180) = box27034_15_gram487_run0 :=
  box27034_15_gram487_run0_eq

def box27034_15_gram487 : Tree 12 := .close 1 0xb180
private theorem box27034_15_gram487_checked : box27034_15_gram487.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram457_right = true :=
  Tree.checkToFrom_close_eq box27034_15_gram487_run (by decide +kernel)

def box27034_15_gram457 : Tree 12 := .split 1 0x6394 0 11 (163348515599410) box27034_15_gram458 box27034_15_gram487
private theorem box27034_15_gram457_checked : box27034_15_gram457.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram456_left = true :=
  Tree.checkToFrom_split_eq box27034_15_gram457_run box27034_15_gram457_left_eq box27034_15_gram457_right_eq box27034_15_gram458_checked box27034_15_gram487_checked

private theorem box27034_15_gram488_run : box27034_15_gram456_right.bind (run row27034Orientation.signs 0 0x0) = box27034_15_gram456_right :=
  run_from_zero row27034Orientation.signs 0 box27034_15_gram456_right

private def box27034_15_gram488_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram456_right 0 0 0 11 (163348515599410) false).map Grid.toRows)
private def box27034_15_gram488_left : Option (Grid 12) := box27034_15_gram488_leftRows.map Grid.ofRows
private theorem box27034_15_gram488_left_eq : splitChild? row27034Orientation.signs box27034_15_gram456_right 0 0 0 11 (163348515599410) false = box27034_15_gram488_left := by decide +kernel

private def box27034_15_gram488_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram456_right 0 0 0 11 (163348515599410) true).map Grid.toRows)
private def box27034_15_gram488_right : Option (Grid 12) := box27034_15_gram488_rightRows.map Grid.ofRows
private theorem box27034_15_gram488_right_eq : splitChild? row27034Orientation.signs box27034_15_gram456_right 0 0 0 11 (163348515599410) true = box27034_15_gram488_right := by decide +kernel

private def box27034_15_gram489_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram488_left.bind (run row27034Orientation.signs 3 0xb430b130b310))).map Grid.toRows)
private def box27034_15_gram489_run0 : Option (Grid 12) := box27034_15_gram489_run0Rows.map Grid.ofRows
private theorem box27034_15_gram489_run0_eq : (box27034_15_gram488_left.bind (run row27034Orientation.signs 3 0xb430b130b310)) = box27034_15_gram489_run0 := by decide +kernel

private theorem box27034_15_gram489_run : box27034_15_gram488_left.bind (run row27034Orientation.signs 3 0xb430b130b310) = box27034_15_gram489_run0 :=
  box27034_15_gram489_run0_eq

private def box27034_15_gram489_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram489_run0 0 0 0 6 (164743236225479) false).map Grid.toRows)
private def box27034_15_gram489_left : Option (Grid 12) := box27034_15_gram489_leftRows.map Grid.ofRows
private theorem box27034_15_gram489_left_eq : splitChild? row27034Orientation.signs box27034_15_gram489_run0 0 0 0 6 (164743236225479) false = box27034_15_gram489_left := by decide +kernel

private def box27034_15_gram489_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram489_run0 0 0 0 6 (164743236225479) true).map Grid.toRows)
private def box27034_15_gram489_right : Option (Grid 12) := box27034_15_gram489_rightRows.map Grid.ofRows
private theorem box27034_15_gram489_right_eq : splitChild? row27034Orientation.signs box27034_15_gram489_run0 0 0 0 6 (164743236225479) true = box27034_15_gram489_right := by decide +kernel

private def box27034_15_gram490_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram489_left.bind (run row27034Orientation.signs 4 0x4210321021b0b260))).map Grid.toRows)
private def box27034_15_gram490_run0 : Option (Grid 12) := box27034_15_gram490_run0Rows.map Grid.ofRows
private theorem box27034_15_gram490_run0_eq : (box27034_15_gram489_left.bind (run row27034Orientation.signs 4 0x4210321021b0b260)) = box27034_15_gram490_run0 := by decide +kernel

private theorem box27034_15_gram490_run : box27034_15_gram489_left.bind (run row27034Orientation.signs 4 0x4210321021b0b260) = box27034_15_gram490_run0 :=
  box27034_15_gram490_run0_eq

private def box27034_15_gram490_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram490_run0 0 0 4 6 (-74831993377562) false).map Grid.toRows)
private def box27034_15_gram490_left : Option (Grid 12) := box27034_15_gram490_leftRows.map Grid.ofRows
private theorem box27034_15_gram490_left_eq : splitChild? row27034Orientation.signs box27034_15_gram490_run0 0 0 4 6 (-74831993377562) false = box27034_15_gram490_left := by decide +kernel

private def box27034_15_gram490_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram490_run0 0 0 4 6 (-74831993377562) true).map Grid.toRows)
private def box27034_15_gram490_right : Option (Grid 12) := box27034_15_gram490_rightRows.map Grid.ofRows
private theorem box27034_15_gram490_right_eq : splitChild? row27034Orientation.signs box27034_15_gram490_run0 0 0 4 6 (-74831993377562) true = box27034_15_gram490_right := by decide +kernel

private theorem box27034_15_gram491_run : box27034_15_gram490_left.bind (run row27034Orientation.signs 0 0x0) = box27034_15_gram490_left :=
  run_from_zero row27034Orientation.signs 0 box27034_15_gram490_left

private def box27034_15_gram491_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram490_left 0 0 0 11 (140173344574395) false).map Grid.toRows)
private def box27034_15_gram491_left : Option (Grid 12) := box27034_15_gram491_leftRows.map Grid.ofRows
private theorem box27034_15_gram491_left_eq : splitChild? row27034Orientation.signs box27034_15_gram490_left 0 0 0 11 (140173344574395) false = box27034_15_gram491_left := by decide +kernel

private def box27034_15_gram491_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram490_left 0 0 0 11 (140173344574395) true).map Grid.toRows)
private def box27034_15_gram491_right : Option (Grid 12) := box27034_15_gram491_rightRows.map Grid.ofRows
private theorem box27034_15_gram491_right_eq : splitChild? row27034Orientation.signs box27034_15_gram490_left 0 0 0 11 (140173344574395) true = box27034_15_gram491_right := by decide +kernel

private def box27034_15_gram492_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram491_left.bind (run row27034Orientation.signs 7 0x6042426042b6423121b0b460b260))).map Grid.toRows)
private def box27034_15_gram492_run0 : Option (Grid 12) := box27034_15_gram492_run0Rows.map Grid.ofRows
private theorem box27034_15_gram492_run0_eq : (box27034_15_gram491_left.bind (run row27034Orientation.signs 7 0x6042426042b6423121b0b460b260)) = box27034_15_gram492_run0 := by decide +kernel

private theorem box27034_15_gram492_run : box27034_15_gram491_left.bind (run row27034Orientation.signs 7 0x6042426042b6423121b0b460b260) = box27034_15_gram492_run0 :=
  box27034_15_gram492_run0_eq

def box27034_15_gram492 : Tree 12 := .close 7 0x6042426042b6423121b0b460b260
private theorem box27034_15_gram492_checked : box27034_15_gram492.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram491_left = true :=
  Tree.checkToFrom_close_eq box27034_15_gram492_run (by decide +kernel)

private def box27034_15_gram493_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram491_right.bind (run row27034Orientation.signs 10 0x40626042423121b0b120b21042b6b143b460b260))).map Grid.toRows)
private def box27034_15_gram493_run0 : Option (Grid 12) := box27034_15_gram493_run0Rows.map Grid.ofRows
private theorem box27034_15_gram493_run0_eq : (box27034_15_gram491_right.bind (run row27034Orientation.signs 10 0x40626042423121b0b120b21042b6b143b460b260)) = box27034_15_gram493_run0 := by decide +kernel

private theorem box27034_15_gram493_run : box27034_15_gram491_right.bind (run row27034Orientation.signs 10 0x40626042423121b0b120b21042b6b143b460b260) = box27034_15_gram493_run0 :=
  box27034_15_gram493_run0_eq

def box27034_15_gram493 : Tree 12 := .close 10 0x40626042423121b0b120b21042b6b143b460b260
private theorem box27034_15_gram493_checked : box27034_15_gram493.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram491_right = true :=
  Tree.checkToFrom_close_eq box27034_15_gram493_run (by decide +kernel)

def box27034_15_gram491 : Tree 12 := .split 0 0x0 0 11 (140173344574395) box27034_15_gram492 box27034_15_gram493
private theorem box27034_15_gram491_checked : box27034_15_gram491.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram490_left = true :=
  Tree.checkToFrom_split_eq box27034_15_gram491_run box27034_15_gram491_left_eq box27034_15_gram491_right_eq box27034_15_gram492_checked box27034_15_gram493_checked

private def box27034_15_gram494_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram490_right.bind (run row27034Orientation.signs 11 0x6042423121b0b210421021b0b140b21042b6b143b460))).map Grid.toRows)
private def box27034_15_gram494_run0 : Option (Grid 12) := box27034_15_gram494_run0Rows.map Grid.ofRows
private theorem box27034_15_gram494_run0_eq : (box27034_15_gram490_right.bind (run row27034Orientation.signs 11 0x6042423121b0b210421021b0b140b21042b6b143b460)) = box27034_15_gram494_run0 := by decide +kernel

private theorem box27034_15_gram494_run : box27034_15_gram490_right.bind (run row27034Orientation.signs 11 0x6042423121b0b210421021b0b140b21042b6b143b460) = box27034_15_gram494_run0 :=
  box27034_15_gram494_run0_eq

def box27034_15_gram494 : Tree 12 := .close 11 0x6042423121b0b210421021b0b140b21042b6b143b460
private theorem box27034_15_gram494_checked : box27034_15_gram494.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram490_right = true :=
  Tree.checkToFrom_close_eq box27034_15_gram494_run (by decide +kernel)

def box27034_15_gram490 : Tree 12 := .split 4 0x4210321021b0b260 4 6 (-74831993377562) box27034_15_gram491 box27034_15_gram494
private theorem box27034_15_gram490_checked : box27034_15_gram490.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram489_left = true :=
  Tree.checkToFrom_split_eq box27034_15_gram490_run box27034_15_gram490_left_eq box27034_15_gram490_right_eq box27034_15_gram491_checked box27034_15_gram494_checked

private def box27034_15_gram495_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram489_right.bind (run row27034Orientation.signs 5 0x4210321021b0b2606120))).map Grid.toRows)
private def box27034_15_gram495_run0 : Option (Grid 12) := box27034_15_gram495_run0Rows.map Grid.ofRows
private theorem box27034_15_gram495_run0_eq : (box27034_15_gram489_right.bind (run row27034Orientation.signs 5 0x4210321021b0b2606120)) = box27034_15_gram495_run0 := by decide +kernel

private theorem box27034_15_gram495_run : box27034_15_gram489_right.bind (run row27034Orientation.signs 5 0x4210321021b0b2606120) = box27034_15_gram495_run0 :=
  box27034_15_gram495_run0_eq

private def box27034_15_gram495_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram495_run0 0 0 4 6 (-74831993377562) false).map Grid.toRows)
private def box27034_15_gram495_left : Option (Grid 12) := box27034_15_gram495_leftRows.map Grid.ofRows
private theorem box27034_15_gram495_left_eq : splitChild? row27034Orientation.signs box27034_15_gram495_run0 0 0 4 6 (-74831993377562) false = box27034_15_gram495_left := by decide +kernel

private def box27034_15_gram495_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram495_run0 0 0 4 6 (-74831993377562) true).map Grid.toRows)
private def box27034_15_gram495_right : Option (Grid 12) := box27034_15_gram495_rightRows.map Grid.ofRows
private theorem box27034_15_gram495_right_eq : splitChild? row27034Orientation.signs box27034_15_gram495_run0 0 0 4 6 (-74831993377562) true = box27034_15_gram495_right := by decide +kernel

private theorem box27034_15_gram496_run : box27034_15_gram495_left.bind (run row27034Orientation.signs 0 0x0) = box27034_15_gram495_left :=
  run_from_zero row27034Orientation.signs 0 box27034_15_gram495_left

private def box27034_15_gram496_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram495_left 0 0 0 11 (140173344574395) false).map Grid.toRows)
private def box27034_15_gram496_left : Option (Grid 12) := box27034_15_gram496_leftRows.map Grid.ofRows
private theorem box27034_15_gram496_left_eq : splitChild? row27034Orientation.signs box27034_15_gram495_left 0 0 0 11 (140173344574395) false = box27034_15_gram496_left := by decide +kernel

private def box27034_15_gram496_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram495_left 0 0 0 11 (140173344574395) true).map Grid.toRows)
private def box27034_15_gram496_right : Option (Grid 12) := box27034_15_gram496_rightRows.map Grid.ofRows
private theorem box27034_15_gram496_right_eq : splitChild? row27034Orientation.signs box27034_15_gram495_left 0 0 0 11 (140173344574395) true = box27034_15_gram496_right := by decide +kernel

private def box27034_15_gram497_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram496_left.bind (run row27034Orientation.signs 3 0x61b0b430b130))).map Grid.toRows)
private def box27034_15_gram497_run0 : Option (Grid 12) := box27034_15_gram497_run0Rows.map Grid.ofRows
private theorem box27034_15_gram497_run0_eq : (box27034_15_gram496_left.bind (run row27034Orientation.signs 3 0x61b0b430b130)) = box27034_15_gram497_run0 := by decide +kernel

private theorem box27034_15_gram497_run : box27034_15_gram496_left.bind (run row27034Orientation.signs 3 0x61b0b430b130) = box27034_15_gram497_run0 :=
  box27034_15_gram497_run0_eq

private def box27034_15_gram497_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram497_run0 0 0 0 6 (187221046937459) false).map Grid.toRows)
private def box27034_15_gram497_left : Option (Grid 12) := box27034_15_gram497_leftRows.map Grid.ofRows
private theorem box27034_15_gram497_left_eq : splitChild? row27034Orientation.signs box27034_15_gram497_run0 0 0 0 6 (187221046937459) false = box27034_15_gram497_left := by decide +kernel

private def box27034_15_gram497_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram497_run0 0 0 0 6 (187221046937459) true).map Grid.toRows)
private def box27034_15_gram497_right : Option (Grid 12) := box27034_15_gram497_rightRows.map Grid.ofRows
private theorem box27034_15_gram497_right_eq : splitChild? row27034Orientation.signs box27034_15_gram497_run0 0 0 0 6 (187221046937459) true = box27034_15_gram497_right := by decide +kernel

private def box27034_15_gram498_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram497_left.bind (run row27034Orientation.signs 17 0xb294b96492b3b96364b042b0b460b410b31063103210936421b0b260b16061406310))).map Grid.toRows)
private def box27034_15_gram498_run0 : Option (Grid 12) := box27034_15_gram498_run0Rows.map Grid.ofRows
private theorem box27034_15_gram498_run0_eq : (box27034_15_gram497_left.bind (run row27034Orientation.signs 17 0xb294b96492b3b96364b042b0b460b410b31063103210936421b0b260b16061406310)) = box27034_15_gram498_run0 := by decide +kernel

private theorem box27034_15_gram498_run : box27034_15_gram497_left.bind (run row27034Orientation.signs 17 0xb294b96492b3b96364b042b0b460b410b31063103210936421b0b260b16061406310) = box27034_15_gram498_run0 :=
  box27034_15_gram498_run0_eq

def box27034_15_gram498 : Tree 12 := .close 17 0xb294b96492b3b96364b042b0b460b410b31063103210936421b0b260b16061406310
private theorem box27034_15_gram498_checked : box27034_15_gram498.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram497_left = true :=
  Tree.checkToFrom_close_eq box27034_15_gram498_run (by decide +kernel)

private def box27034_15_gram499_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram497_right.bind (run row27034Orientation.signs 26 0x31203240429692b33241423121404296b96492b3423121b0b410b3103210b9649364b120b410631061b021b0b260b16063406120))).map Grid.toRows)
private def box27034_15_gram499_run0 : Option (Grid 12) := box27034_15_gram499_run0Rows.map Grid.ofRows
private theorem box27034_15_gram499_run0_eq : (box27034_15_gram497_right.bind (run row27034Orientation.signs 26 0x31203240429692b33241423121404296b96492b3423121b0b410b3103210b9649364b120b410631061b021b0b260b16063406120)) = box27034_15_gram499_run0 := by decide +kernel

private theorem box27034_15_gram499_run : box27034_15_gram497_right.bind (run row27034Orientation.signs 26 0x31203240429692b33241423121404296b96492b3423121b0b410b3103210b9649364b120b410631061b021b0b260b16063406120) = box27034_15_gram499_run0 :=
  box27034_15_gram499_run0_eq

def box27034_15_gram499 : Tree 12 := .close 26 0x31203240429692b33241423121404296b96492b3423121b0b410b3103210b9649364b120b410631061b021b0b260b16063406120
private theorem box27034_15_gram499_checked : box27034_15_gram499.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram497_right = true :=
  Tree.checkToFrom_close_eq box27034_15_gram499_run (by decide +kernel)

def box27034_15_gram497 : Tree 12 := .split 3 0x61b0b430b130 0 6 (187221046937459) box27034_15_gram498 box27034_15_gram499
private theorem box27034_15_gram497_checked : box27034_15_gram497.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram496_left = true :=
  Tree.checkToFrom_split_eq box27034_15_gram497_run box27034_15_gram497_left_eq box27034_15_gram497_right_eq box27034_15_gram498_checked box27034_15_gram499_checked

private def box27034_15_gram500_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram496_right.bind (run row27034Orientation.signs 10 0x42b6423121b0b410b210321021b0b430b130b120))).map Grid.toRows)
private def box27034_15_gram500_run0 : Option (Grid 12) := box27034_15_gram500_run0Rows.map Grid.ofRows
private theorem box27034_15_gram500_run0_eq : (box27034_15_gram496_right.bind (run row27034Orientation.signs 10 0x42b6423121b0b410b210321021b0b430b130b120)) = box27034_15_gram500_run0 := by decide +kernel

private theorem box27034_15_gram500_run : box27034_15_gram496_right.bind (run row27034Orientation.signs 10 0x42b6423121b0b410b210321021b0b430b130b120) = box27034_15_gram500_run0 :=
  box27034_15_gram500_run0_eq

def box27034_15_gram500 : Tree 12 := .close 10 0x42b6423121b0b410b210321021b0b430b130b120
private theorem box27034_15_gram500_checked : box27034_15_gram500.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram496_right = true :=
  Tree.checkToFrom_close_eq box27034_15_gram500_run (by decide +kernel)

def box27034_15_gram496 : Tree 12 := .split 0 0x0 0 11 (140173344574395) box27034_15_gram497 box27034_15_gram500
private theorem box27034_15_gram496_checked : box27034_15_gram496.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram495_left = true :=
  Tree.checkToFrom_split_eq box27034_15_gram496_run box27034_15_gram496_left_eq box27034_15_gram496_right_eq box27034_15_gram497_checked box27034_15_gram500_checked

private theorem box27034_15_gram501_run : box27034_15_gram495_right.bind (run row27034Orientation.signs 0 0x0) = box27034_15_gram495_right :=
  run_from_zero row27034Orientation.signs 0 box27034_15_gram495_right

private def box27034_15_gram501_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram495_right 0 0 0 11 (140173344574395) false).map Grid.toRows)
private def box27034_15_gram501_left : Option (Grid 12) := box27034_15_gram501_leftRows.map Grid.ofRows
private theorem box27034_15_gram501_left_eq : splitChild? row27034Orientation.signs box27034_15_gram495_right 0 0 0 11 (140173344574395) false = box27034_15_gram501_left := by decide +kernel

private def box27034_15_gram501_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram495_right 0 0 0 11 (140173344574395) true).map Grid.toRows)
private def box27034_15_gram501_right : Option (Grid 12) := box27034_15_gram501_rightRows.map Grid.ofRows
private theorem box27034_15_gram501_right_eq : splitChild? row27034Orientation.signs box27034_15_gram495_right 0 0 0 11 (140173344574395) true = box27034_15_gram501_right := by decide +kernel

private def box27034_15_gram502_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram501_left.bind (run row27034Orientation.signs 6 0x642042b6423121b0b460b430))).map Grid.toRows)
private def box27034_15_gram502_run0 : Option (Grid 12) := box27034_15_gram502_run0Rows.map Grid.ofRows
private theorem box27034_15_gram502_run0_eq : (box27034_15_gram501_left.bind (run row27034Orientation.signs 6 0x642042b6423121b0b460b430)) = box27034_15_gram502_run0 := by decide +kernel

private theorem box27034_15_gram502_run : box27034_15_gram501_left.bind (run row27034Orientation.signs 6 0x642042b6423121b0b460b430) = box27034_15_gram502_run0 :=
  box27034_15_gram502_run0_eq

def box27034_15_gram502 : Tree 12 := .close 6 0x642042b6423121b0b460b430
private theorem box27034_15_gram502_checked : box27034_15_gram502.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram501_left = true :=
  Tree.checkToFrom_close_eq box27034_15_gram502_run (by decide +kernel)

private def box27034_15_gram503_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram501_right.bind (run row27034Orientation.signs 6 0x642042b6423121b0b460b120))).map Grid.toRows)
private def box27034_15_gram503_run0 : Option (Grid 12) := box27034_15_gram503_run0Rows.map Grid.ofRows
private theorem box27034_15_gram503_run0_eq : (box27034_15_gram501_right.bind (run row27034Orientation.signs 6 0x642042b6423121b0b460b120)) = box27034_15_gram503_run0 := by decide +kernel

private theorem box27034_15_gram503_run : box27034_15_gram501_right.bind (run row27034Orientation.signs 6 0x642042b6423121b0b460b120) = box27034_15_gram503_run0 :=
  box27034_15_gram503_run0_eq

def box27034_15_gram503 : Tree 12 := .close 6 0x642042b6423121b0b460b120
private theorem box27034_15_gram503_checked : box27034_15_gram503.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram501_right = true :=
  Tree.checkToFrom_close_eq box27034_15_gram503_run (by decide +kernel)

def box27034_15_gram501 : Tree 12 := .split 0 0x0 0 11 (140173344574395) box27034_15_gram502 box27034_15_gram503
private theorem box27034_15_gram501_checked : box27034_15_gram501.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram495_right = true :=
  Tree.checkToFrom_split_eq box27034_15_gram501_run box27034_15_gram501_left_eq box27034_15_gram501_right_eq box27034_15_gram502_checked box27034_15_gram503_checked

def box27034_15_gram495 : Tree 12 := .split 5 0x4210321021b0b2606120 4 6 (-74831993377562) box27034_15_gram496 box27034_15_gram501
private theorem box27034_15_gram495_checked : box27034_15_gram495.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram489_right = true :=
  Tree.checkToFrom_split_eq box27034_15_gram495_run box27034_15_gram495_left_eq box27034_15_gram495_right_eq box27034_15_gram496_checked box27034_15_gram501_checked

def box27034_15_gram489 : Tree 12 := .split 3 0xb430b130b310 0 6 (164743236225479) box27034_15_gram490 box27034_15_gram495
private theorem box27034_15_gram489_checked : box27034_15_gram489.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram488_left = true :=
  Tree.checkToFrom_split_eq box27034_15_gram489_run box27034_15_gram489_left_eq box27034_15_gram489_right_eq box27034_15_gram490_checked box27034_15_gram495_checked

private def box27034_15_gram504_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram488_right.bind (run row27034Orientation.signs 1 0xb180))).map Grid.toRows)
private def box27034_15_gram504_run0 : Option (Grid 12) := box27034_15_gram504_run0Rows.map Grid.ofRows
private theorem box27034_15_gram504_run0_eq : (box27034_15_gram488_right.bind (run row27034Orientation.signs 1 0xb180)) = box27034_15_gram504_run0 := by decide +kernel

private theorem box27034_15_gram504_run : box27034_15_gram488_right.bind (run row27034Orientation.signs 1 0xb180) = box27034_15_gram504_run0 :=
  box27034_15_gram504_run0_eq

def box27034_15_gram504 : Tree 12 := .close 1 0xb180
private theorem box27034_15_gram504_checked : box27034_15_gram504.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram488_right = true :=
  Tree.checkToFrom_close_eq box27034_15_gram504_run (by decide +kernel)

def box27034_15_gram488 : Tree 12 := .split 0 0x0 0 11 (163348515599410) box27034_15_gram489 box27034_15_gram504
private theorem box27034_15_gram488_checked : box27034_15_gram488.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram456_right = true :=
  Tree.checkToFrom_split_eq box27034_15_gram488_run box27034_15_gram488_left_eq box27034_15_gram488_right_eq box27034_15_gram489_checked box27034_15_gram504_checked

def box27034_15_gram456 : Tree 12 := .split 1 0x6120 4 6 (-119787614801521) box27034_15_gram457 box27034_15_gram488
private theorem box27034_15_gram456_checked : box27034_15_gram456.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram400_right = true :=
  Tree.checkToFrom_split_eq box27034_15_gram456_run box27034_15_gram456_left_eq box27034_15_gram456_right_eq box27034_15_gram457_checked box27034_15_gram488_checked

def box27034_15_gram400 : Tree 12 := .split 0 0x0 0 6 (119787614801520) box27034_15_gram401 box27034_15_gram456
theorem box27034_15_gram400_checked : box27034_15_gram400.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram152_right = true :=
  Tree.checkToFrom_split_eq box27034_15_gram400_run box27034_15_gram400_left_eq box27034_15_gram400_right_eq box27034_15_gram401_checked box27034_15_gram456_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
