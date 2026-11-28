module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box04.Bounds

/-! # Gram checks for row 27034 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27034_4_gram406_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram326_right.bind (run row27034Orientation.signs 1 0x6120))).map Grid.toRows)
private def box27034_4_gram406_run0 : Option (Grid 12) := box27034_4_gram406_run0Rows.map Grid.ofRows
private theorem box27034_4_gram406_run0_eq : (box27034_4_gram326_right.bind (run row27034Orientation.signs 1 0x6120)) = box27034_4_gram406_run0 := by decide +kernel

private theorem box27034_4_gram406_run : box27034_4_gram326_right.bind (run row27034Orientation.signs 1 0x6120) = box27034_4_gram406_run0 :=
  box27034_4_gram406_run0_eq

private def box27034_4_gram406_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram406_run0 0 0 4 6 (-111770001300544) false).map Grid.toRows)
private def box27034_4_gram406_left : Option (Grid 12) := box27034_4_gram406_leftRows.map Grid.ofRows
private theorem box27034_4_gram406_left_eq : splitChild? row27034Orientation.signs box27034_4_gram406_run0 0 0 4 6 (-111770001300544) false = box27034_4_gram406_left := by decide +kernel

private def box27034_4_gram406_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram406_run0 0 0 4 6 (-111770001300544) true).map Grid.toRows)
private def box27034_4_gram406_right : Option (Grid 12) := box27034_4_gram406_rightRows.map Grid.ofRows
private theorem box27034_4_gram406_right_eq : splitChild? row27034Orientation.signs box27034_4_gram406_run0 0 0 4 6 (-111770001300544) true = box27034_4_gram406_right := by decide +kernel

private def box27034_4_gram407_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram406_left.bind (run row27034Orientation.signs 1 0x6394))).map Grid.toRows)
private def box27034_4_gram407_run0 : Option (Grid 12) := box27034_4_gram407_run0Rows.map Grid.ofRows
private theorem box27034_4_gram407_run0_eq : (box27034_4_gram406_left.bind (run row27034Orientation.signs 1 0x6394)) = box27034_4_gram407_run0 := by decide +kernel

private theorem box27034_4_gram407_run : box27034_4_gram406_left.bind (run row27034Orientation.signs 1 0x6394) = box27034_4_gram407_run0 :=
  box27034_4_gram407_run0_eq

private def box27034_4_gram407_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram407_run0 0 0 0 11 (158135183724393) false).map Grid.toRows)
private def box27034_4_gram407_left : Option (Grid 12) := box27034_4_gram407_leftRows.map Grid.ofRows
private theorem box27034_4_gram407_left_eq : splitChild? row27034Orientation.signs box27034_4_gram407_run0 0 0 0 11 (158135183724393) false = box27034_4_gram407_left := by decide +kernel

private def box27034_4_gram407_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram407_run0 0 0 0 11 (158135183724393) true).map Grid.toRows)
private def box27034_4_gram407_right : Option (Grid 12) := box27034_4_gram407_rightRows.map Grid.ofRows
private theorem box27034_4_gram407_right_eq : splitChild? row27034Orientation.signs box27034_4_gram407_run0 0 0 0 11 (158135183724393) true = box27034_4_gram407_right := by decide +kernel

private theorem box27034_4_gram408_run : box27034_4_gram407_left.bind (run row27034Orientation.signs 0 0x0) = box27034_4_gram407_left :=
  run_from_zero row27034Orientation.signs 0 box27034_4_gram407_left

private def box27034_4_gram408_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram407_left 0 0 0 6 (158702531986860) false).map Grid.toRows)
private def box27034_4_gram408_left : Option (Grid 12) := box27034_4_gram408_leftRows.map Grid.ofRows
private theorem box27034_4_gram408_left_eq : splitChild? row27034Orientation.signs box27034_4_gram407_left 0 0 0 6 (158702531986860) false = box27034_4_gram408_left := by decide +kernel

private def box27034_4_gram408_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram407_left 0 0 0 6 (158702531986860) true).map Grid.toRows)
private def box27034_4_gram408_right : Option (Grid 12) := box27034_4_gram408_rightRows.map Grid.ofRows
private theorem box27034_4_gram408_right_eq : splitChild? row27034Orientation.signs box27034_4_gram407_left 0 0 0 6 (158702531986860) true = box27034_4_gram408_right := by decide +kernel

private theorem box27034_4_gram409_run : box27034_4_gram408_left.bind (run row27034Orientation.signs 0 0x0) = box27034_4_gram408_left :=
  run_from_zero row27034Orientation.signs 0 box27034_4_gram408_left

private def box27034_4_gram409_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram408_left 0 0 4 6 (-158702531986861) false).map Grid.toRows)
private def box27034_4_gram409_left : Option (Grid 12) := box27034_4_gram409_leftRows.map Grid.ofRows
private theorem box27034_4_gram409_left_eq : splitChild? row27034Orientation.signs box27034_4_gram408_left 0 0 4 6 (-158702531986861) false = box27034_4_gram409_left := by decide +kernel

private def box27034_4_gram409_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram408_left 0 0 4 6 (-158702531986861) true).map Grid.toRows)
private def box27034_4_gram409_right : Option (Grid 12) := box27034_4_gram409_rightRows.map Grid.ofRows
private theorem box27034_4_gram409_right_eq : splitChild? row27034Orientation.signs box27034_4_gram408_left 0 0 4 6 (-158702531986861) true = box27034_4_gram409_right := by decide +kernel

private def box27034_4_gram410_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram409_left.bind (run row27034Orientation.signs 5 0x9364b496429663946340))).map Grid.toRows)
private def box27034_4_gram410_run0 : Option (Grid 12) := box27034_4_gram410_run0Rows.map Grid.ofRows
private theorem box27034_4_gram410_run0_eq : (box27034_4_gram409_left.bind (run row27034Orientation.signs 5 0x9364b496429663946340)) = box27034_4_gram410_run0 := by decide +kernel

private theorem box27034_4_gram410_run : box27034_4_gram409_left.bind (run row27034Orientation.signs 5 0x9364b496429663946340) = box27034_4_gram410_run0 :=
  box27034_4_gram410_run0_eq

private def box27034_4_gram410_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram410_run0 0 0 0 11 (134385244250001) false).map Grid.toRows)
private def box27034_4_gram410_left : Option (Grid 12) := box27034_4_gram410_leftRows.map Grid.ofRows
private theorem box27034_4_gram410_left_eq : splitChild? row27034Orientation.signs box27034_4_gram410_run0 0 0 0 11 (134385244250001) false = box27034_4_gram410_left := by decide +kernel

private def box27034_4_gram410_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram410_run0 0 0 0 11 (134385244250001) true).map Grid.toRows)
private def box27034_4_gram410_right : Option (Grid 12) := box27034_4_gram410_rightRows.map Grid.ofRows
private theorem box27034_4_gram410_right_eq : splitChild? row27034Orientation.signs box27034_4_gram410_run0 0 0 0 11 (134385244250001) true = box27034_4_gram410_right := by decide +kernel

private def box27034_4_gram411_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram410_left.bind (run row27034Orientation.signs 6 0xb310321021b0b120b260b140))).map Grid.toRows)
private def box27034_4_gram411_run0 : Option (Grid 12) := box27034_4_gram411_run0Rows.map Grid.ofRows
private theorem box27034_4_gram411_run0_eq : (box27034_4_gram410_left.bind (run row27034Orientation.signs 6 0xb310321021b0b120b260b140)) = box27034_4_gram411_run0 := by decide +kernel

private theorem box27034_4_gram411_run : box27034_4_gram410_left.bind (run row27034Orientation.signs 6 0xb310321021b0b120b260b140) = box27034_4_gram411_run0 :=
  box27034_4_gram411_run0_eq

private def box27034_4_gram411_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram411_run0 0 0 0 6 (135236266643701) false).map Grid.toRows)
private def box27034_4_gram411_left : Option (Grid 12) := box27034_4_gram411_leftRows.map Grid.ofRows
private theorem box27034_4_gram411_left_eq : splitChild? row27034Orientation.signs box27034_4_gram411_run0 0 0 0 6 (135236266643701) false = box27034_4_gram411_left := by decide +kernel

private def box27034_4_gram411_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram411_run0 0 0 0 6 (135236266643701) true).map Grid.toRows)
private def box27034_4_gram411_right : Option (Grid 12) := box27034_4_gram411_rightRows.map Grid.ofRows
private theorem box27034_4_gram411_right_eq : splitChild? row27034Orientation.signs box27034_4_gram411_run0 0 0 0 6 (135236266643701) true = box27034_4_gram411_right := by decide +kernel

private def box27034_4_gram412_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram411_left.bind (run row27034Orientation.signs 32 0x43203210429692b492b3b963423163213240214042303210429692b3324121403210429692b3b96342312140b410b3103210429692b3b963423121b0b120b3103210936421b0b260b16063406140))).map Grid.toRows)
private def box27034_4_gram412_run0 : Option (Grid 12) := box27034_4_gram412_run0Rows.map Grid.ofRows
private theorem box27034_4_gram412_run0_eq : (box27034_4_gram411_left.bind (run row27034Orientation.signs 32 0x43203210429692b492b3b963423163213240214042303210429692b3324121403210429692b3b96342312140b410b3103210429692b3b963423121b0b120b3103210936421b0b260b16063406140)) = box27034_4_gram412_run0 := by decide +kernel

private def box27034_4_gram412_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram412_run0.bind (run row27034Orientation.signs 7 0x43203210429692b492b3b9634231))).map Grid.toRows)
private def box27034_4_gram412_run32 : Option (Grid 12) := box27034_4_gram412_run32Rows.map Grid.ofRows
private theorem box27034_4_gram412_run32_eq : (box27034_4_gram412_run0.bind (run row27034Orientation.signs 7 0x43203210429692b492b3b9634231)) = box27034_4_gram412_run32 := by decide +kernel

private theorem box27034_4_gram412_run : box27034_4_gram411_left.bind (run row27034Orientation.signs 39 0x43203210429692b492b3b963423163213240214042303210429692b3324121403210429692b3b96342312140b410b3103210429692b3b963423121b0b120b3103210936421b0b260b16063406140) = box27034_4_gram412_run32 :=
  run_from_eq row27034Orientation.signs 32 7 0x43203210429692b492b3b963423163213240214042303210429692b3324121403210429692b3b96342312140b410b3103210429692b3b963423121b0b120b3103210936421b0b260b16063406140 box27034_4_gram412_run0_eq (box27034_4_gram412_run32_eq)

def box27034_4_gram412 : Tree 12 := .close 39 0x43203210429692b492b3b963423163213240214042303210429692b3324121403210429692b3b96342312140b410b3103210429692b3b963423121b0b120b3103210936421b0b260b16063406140
private theorem box27034_4_gram412_checked : box27034_4_gram412.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram411_left = true :=
  Tree.checkToFrom_close_eq box27034_4_gram412_run (by decide +kernel)

private def box27034_4_gram413_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram411_right.bind (run row27034Orientation.signs 19 0x3240429692b4b963324142312140b410b3103210429692b3b963423121b0b260b16063406120))).map Grid.toRows)
private def box27034_4_gram413_run0 : Option (Grid 12) := box27034_4_gram413_run0Rows.map Grid.ofRows
private theorem box27034_4_gram413_run0_eq : (box27034_4_gram411_right.bind (run row27034Orientation.signs 19 0x3240429692b4b963324142312140b410b3103210429692b3b963423121b0b260b16063406120)) = box27034_4_gram413_run0 := by decide +kernel

private theorem box27034_4_gram413_run : box27034_4_gram411_right.bind (run row27034Orientation.signs 19 0x3240429692b4b963324142312140b410b3103210429692b3b963423121b0b260b16063406120) = box27034_4_gram413_run0 :=
  box27034_4_gram413_run0_eq

def box27034_4_gram413 : Tree 12 := .close 19 0x3240429692b4b963324142312140b410b3103210429692b3b963423121b0b260b16063406120
private theorem box27034_4_gram413_checked : box27034_4_gram413.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram411_right = true :=
  Tree.checkToFrom_close_eq box27034_4_gram413_run (by decide +kernel)

def box27034_4_gram411 : Tree 12 := .split 6 0xb310321021b0b120b260b140 0 6 (135236266643701) box27034_4_gram412 box27034_4_gram413
private theorem box27034_4_gram411_checked : box27034_4_gram411.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram410_left = true :=
  Tree.checkToFrom_split_eq box27034_4_gram411_run box27034_4_gram411_left_eq box27034_4_gram411_right_eq box27034_4_gram412_checked box27034_4_gram413_checked

private def box27034_4_gram414_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram410_right.bind (run row27034Orientation.signs 6 0xb310321021b0b120b260b140))).map Grid.toRows)
private def box27034_4_gram414_run0 : Option (Grid 12) := box27034_4_gram414_run0Rows.map Grid.ofRows
private theorem box27034_4_gram414_run0_eq : (box27034_4_gram410_right.bind (run row27034Orientation.signs 6 0xb310321021b0b120b260b140)) = box27034_4_gram414_run0 := by decide +kernel

private theorem box27034_4_gram414_run : box27034_4_gram410_right.bind (run row27034Orientation.signs 6 0xb310321021b0b120b260b140) = box27034_4_gram414_run0 :=
  box27034_4_gram414_run0_eq

private def box27034_4_gram414_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram414_run0 0 0 0 6 (135236266643701) false).map Grid.toRows)
private def box27034_4_gram414_left : Option (Grid 12) := box27034_4_gram414_leftRows.map Grid.ofRows
private theorem box27034_4_gram414_left_eq : splitChild? row27034Orientation.signs box27034_4_gram414_run0 0 0 0 6 (135236266643701) false = box27034_4_gram414_left := by decide +kernel

private def box27034_4_gram414_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram414_run0 0 0 0 6 (135236266643701) true).map Grid.toRows)
private def box27034_4_gram414_right : Option (Grid 12) := box27034_4_gram414_rightRows.map Grid.ofRows
private theorem box27034_4_gram414_right_eq : splitChild? row27034Orientation.signs box27034_4_gram414_run0 0 0 0 6 (135236266643701) true = box27034_4_gram414_right := by decide +kernel

private def box27034_4_gram415_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram414_left.bind (run row27034Orientation.signs 18 0x32403210429692b4324142312140b410429692b3b9634231b120b310321021b0b260b160))).map Grid.toRows)
private def box27034_4_gram415_run0 : Option (Grid 12) := box27034_4_gram415_run0Rows.map Grid.ofRows
private theorem box27034_4_gram415_run0_eq : (box27034_4_gram414_left.bind (run row27034Orientation.signs 18 0x32403210429692b4324142312140b410429692b3b9634231b120b310321021b0b260b160)) = box27034_4_gram415_run0 := by decide +kernel

private theorem box27034_4_gram415_run : box27034_4_gram414_left.bind (run row27034Orientation.signs 18 0x32403210429692b4324142312140b410429692b3b9634231b120b310321021b0b260b160) = box27034_4_gram415_run0 :=
  box27034_4_gram415_run0_eq

def box27034_4_gram415 : Tree 12 := .close 18 0x32403210429692b4324142312140b410429692b3b9634231b120b310321021b0b260b160
private theorem box27034_4_gram415_checked : box27034_4_gram415.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram414_left = true :=
  Tree.checkToFrom_close_eq box27034_4_gram415_run (by decide +kernel)

private def box27034_4_gram416_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram414_right.bind (run row27034Orientation.signs 16 0x324042303210429692b3b963324121404296936492b3b963423121b0b2606340))).map Grid.toRows)
private def box27034_4_gram416_run0 : Option (Grid 12) := box27034_4_gram416_run0Rows.map Grid.ofRows
private theorem box27034_4_gram416_run0_eq : (box27034_4_gram414_right.bind (run row27034Orientation.signs 16 0x324042303210429692b3b963324121404296936492b3b963423121b0b2606340)) = box27034_4_gram416_run0 := by decide +kernel

private theorem box27034_4_gram416_run : box27034_4_gram414_right.bind (run row27034Orientation.signs 16 0x324042303210429692b3b963324121404296936492b3b963423121b0b2606340) = box27034_4_gram416_run0 :=
  box27034_4_gram416_run0_eq

def box27034_4_gram416 : Tree 12 := .close 16 0x324042303210429692b3b963324121404296936492b3b963423121b0b2606340
private theorem box27034_4_gram416_checked : box27034_4_gram416.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram414_right = true :=
  Tree.checkToFrom_close_eq box27034_4_gram416_run (by decide +kernel)

def box27034_4_gram414 : Tree 12 := .split 6 0xb310321021b0b120b260b140 0 6 (135236266643701) box27034_4_gram415 box27034_4_gram416
private theorem box27034_4_gram414_checked : box27034_4_gram414.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram410_right = true :=
  Tree.checkToFrom_split_eq box27034_4_gram414_run box27034_4_gram414_left_eq box27034_4_gram414_right_eq box27034_4_gram415_checked box27034_4_gram416_checked

def box27034_4_gram410 : Tree 12 := .split 5 0x9364b496429663946340 0 11 (134385244250001) box27034_4_gram411 box27034_4_gram414
private theorem box27034_4_gram410_checked : box27034_4_gram410.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram409_left = true :=
  Tree.checkToFrom_split_eq box27034_4_gram410_run box27034_4_gram410_left_eq box27034_4_gram410_right_eq box27034_4_gram411_checked box27034_4_gram414_checked

private theorem box27034_4_gram417_run : box27034_4_gram409_right.bind (run row27034Orientation.signs 0 0x0) = box27034_4_gram409_right :=
  run_from_zero row27034Orientation.signs 0 box27034_4_gram409_right

private def box27034_4_gram417_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram409_right 0 0 0 11 (134385244250001) false).map Grid.toRows)
private def box27034_4_gram417_left : Option (Grid 12) := box27034_4_gram417_leftRows.map Grid.ofRows
private theorem box27034_4_gram417_left_eq : splitChild? row27034Orientation.signs box27034_4_gram409_right 0 0 0 11 (134385244250001) false = box27034_4_gram417_left := by decide +kernel

private def box27034_4_gram417_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram409_right 0 0 0 11 (134385244250001) true).map Grid.toRows)
private def box27034_4_gram417_right : Option (Grid 12) := box27034_4_gram417_rightRows.map Grid.ofRows
private theorem box27034_4_gram417_right_eq : splitChild? row27034Orientation.signs box27034_4_gram409_right 0 0 0 11 (134385244250001) true = box27034_4_gram417_right := by decide +kernel

private def box27034_4_gram418_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram417_left.bind (run row27034Orientation.signs 6 0x4231421061b021b0b260b130))).map Grid.toRows)
private def box27034_4_gram418_run0 : Option (Grid 12) := box27034_4_gram418_run0Rows.map Grid.ofRows
private theorem box27034_4_gram418_run0_eq : (box27034_4_gram417_left.bind (run row27034Orientation.signs 6 0x4231421061b021b0b260b130)) = box27034_4_gram418_run0 := by decide +kernel

private theorem box27034_4_gram418_run : box27034_4_gram417_left.bind (run row27034Orientation.signs 6 0x4231421061b021b0b260b130) = box27034_4_gram418_run0 :=
  box27034_4_gram418_run0_eq

private def box27034_4_gram418_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram418_run0 0 0 0 6 (135236266643701) false).map Grid.toRows)
private def box27034_4_gram418_left : Option (Grid 12) := box27034_4_gram418_leftRows.map Grid.ofRows
private theorem box27034_4_gram418_left_eq : splitChild? row27034Orientation.signs box27034_4_gram418_run0 0 0 0 6 (135236266643701) false = box27034_4_gram418_left := by decide +kernel

private def box27034_4_gram418_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram418_run0 0 0 0 6 (135236266643701) true).map Grid.toRows)
private def box27034_4_gram418_right : Option (Grid 12) := box27034_4_gram418_rightRows.map Grid.ofRows
private theorem box27034_4_gram418_right_eq : splitChild? row27034Orientation.signs box27034_4_gram418_run0 0 0 0 6 (135236266643701) true = box27034_4_gram418_right := by decide +kernel

private def box27034_4_gram419_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram418_left.bind (run row27034Orientation.signs 16 0x6420429692b3b9636340b31063103210936461b021b0b2604260b16063406310))).map Grid.toRows)
private def box27034_4_gram419_run0 : Option (Grid 12) := box27034_4_gram419_run0Rows.map Grid.ofRows
private theorem box27034_4_gram419_run0_eq : (box27034_4_gram418_left.bind (run row27034Orientation.signs 16 0x6420429692b3b9636340b31063103210936461b021b0b2604260b16063406310)) = box27034_4_gram419_run0 := by decide +kernel

private theorem box27034_4_gram419_run : box27034_4_gram418_left.bind (run row27034Orientation.signs 16 0x6420429692b3b9636340b31063103210936461b021b0b2604260b16063406310) = box27034_4_gram419_run0 :=
  box27034_4_gram419_run0_eq

def box27034_4_gram419 : Tree 12 := .close 16 0x6420429692b3b9636340b31063103210936461b021b0b2604260b16063406310
private theorem box27034_4_gram419_checked : box27034_4_gram419.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram418_left = true :=
  Tree.checkToFrom_close_eq box27034_4_gram419_run (by decide +kernel)

private def box27034_4_gram420_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram418_right.bind (run row27034Orientation.signs 17 0x6420429692b3b96342b0b4606340b410b310631032109364b260b160634061406120))).map Grid.toRows)
private def box27034_4_gram420_run0 : Option (Grid 12) := box27034_4_gram420_run0Rows.map Grid.ofRows
private theorem box27034_4_gram420_run0_eq : (box27034_4_gram418_right.bind (run row27034Orientation.signs 17 0x6420429692b3b96342b0b4606340b410b310631032109364b260b160634061406120)) = box27034_4_gram420_run0 := by decide +kernel

private theorem box27034_4_gram420_run : box27034_4_gram418_right.bind (run row27034Orientation.signs 17 0x6420429692b3b96342b0b4606340b410b310631032109364b260b160634061406120) = box27034_4_gram420_run0 :=
  box27034_4_gram420_run0_eq

def box27034_4_gram420 : Tree 12 := .close 17 0x6420429692b3b96342b0b4606340b410b310631032109364b260b160634061406120
private theorem box27034_4_gram420_checked : box27034_4_gram420.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram418_right = true :=
  Tree.checkToFrom_close_eq box27034_4_gram420_run (by decide +kernel)

def box27034_4_gram418 : Tree 12 := .split 6 0x4231421061b021b0b260b130 0 6 (135236266643701) box27034_4_gram419 box27034_4_gram420
private theorem box27034_4_gram418_checked : box27034_4_gram418.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram417_left = true :=
  Tree.checkToFrom_split_eq box27034_4_gram418_run box27034_4_gram418_left_eq box27034_4_gram418_right_eq box27034_4_gram419_checked box27034_4_gram420_checked

private def box27034_4_gram421_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram417_right.bind (run row27034Orientation.signs 6 0xb310b12061b0b260b430b130))).map Grid.toRows)
private def box27034_4_gram421_run0 : Option (Grid 12) := box27034_4_gram421_run0Rows.map Grid.ofRows
private theorem box27034_4_gram421_run0_eq : (box27034_4_gram417_right.bind (run row27034Orientation.signs 6 0xb310b12061b0b260b430b130)) = box27034_4_gram421_run0 := by decide +kernel

private theorem box27034_4_gram421_run : box27034_4_gram417_right.bind (run row27034Orientation.signs 6 0xb310b12061b0b260b430b130) = box27034_4_gram421_run0 :=
  box27034_4_gram421_run0_eq

private def box27034_4_gram421_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram421_run0 0 0 0 6 (135236266643701) false).map Grid.toRows)
private def box27034_4_gram421_left : Option (Grid 12) := box27034_4_gram421_leftRows.map Grid.ofRows
private theorem box27034_4_gram421_left_eq : splitChild? row27034Orientation.signs box27034_4_gram421_run0 0 0 0 6 (135236266643701) false = box27034_4_gram421_left := by decide +kernel

private def box27034_4_gram421_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram421_run0 0 0 0 6 (135236266643701) true).map Grid.toRows)
private def box27034_4_gram421_right : Option (Grid 12) := box27034_4_gram421_rightRows.map Grid.ofRows
private theorem box27034_4_gram421_right_eq : splitChild? row27034Orientation.signs box27034_4_gram421_run0 0 0 0 6 (135236266643701) true = box27034_4_gram421_right := by decide +kernel

private def box27034_4_gram422_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram421_left.bind (run row27034Orientation.signs 4 0xb463b46063406310))).map Grid.toRows)
private def box27034_4_gram422_run0 : Option (Grid 12) := box27034_4_gram422_run0Rows.map Grid.ofRows
private theorem box27034_4_gram422_run0_eq : (box27034_4_gram421_left.bind (run row27034Orientation.signs 4 0xb463b46063406310)) = box27034_4_gram422_run0 := by decide +kernel

private theorem box27034_4_gram422_run : box27034_4_gram421_left.bind (run row27034Orientation.signs 4 0xb463b46063406310) = box27034_4_gram422_run0 :=
  box27034_4_gram422_run0_eq

def box27034_4_gram422 : Tree 12 := .close 4 0xb463b46063406310
private theorem box27034_4_gram422_checked : box27034_4_gram422.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram421_left = true :=
  Tree.checkToFrom_close_eq box27034_4_gram422_run (by decide +kernel)

private def box27034_4_gram423_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram421_right.bind (run row27034Orientation.signs 20 0xb294b96492b3b96364b042b0b4606340b410b3106310321093b4b964b43121b0b260b16061406120))).map Grid.toRows)
private def box27034_4_gram423_run0 : Option (Grid 12) := box27034_4_gram423_run0Rows.map Grid.ofRows
private theorem box27034_4_gram423_run0_eq : (box27034_4_gram421_right.bind (run row27034Orientation.signs 20 0xb294b96492b3b96364b042b0b4606340b410b3106310321093b4b964b43121b0b260b16061406120)) = box27034_4_gram423_run0 := by decide +kernel

private theorem box27034_4_gram423_run : box27034_4_gram421_right.bind (run row27034Orientation.signs 20 0xb294b96492b3b96364b042b0b4606340b410b3106310321093b4b964b43121b0b260b16061406120) = box27034_4_gram423_run0 :=
  box27034_4_gram423_run0_eq

def box27034_4_gram423 : Tree 12 := .close 20 0xb294b96492b3b96364b042b0b4606340b410b3106310321093b4b964b43121b0b260b16061406120
private theorem box27034_4_gram423_checked : box27034_4_gram423.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram421_right = true :=
  Tree.checkToFrom_close_eq box27034_4_gram423_run (by decide +kernel)

def box27034_4_gram421 : Tree 12 := .split 6 0xb310b12061b0b260b430b130 0 6 (135236266643701) box27034_4_gram422 box27034_4_gram423
private theorem box27034_4_gram421_checked : box27034_4_gram421.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram417_right = true :=
  Tree.checkToFrom_split_eq box27034_4_gram421_run box27034_4_gram421_left_eq box27034_4_gram421_right_eq box27034_4_gram422_checked box27034_4_gram423_checked

def box27034_4_gram417 : Tree 12 := .split 0 0x0 0 11 (134385244250001) box27034_4_gram418 box27034_4_gram421
private theorem box27034_4_gram417_checked : box27034_4_gram417.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram409_right = true :=
  Tree.checkToFrom_split_eq box27034_4_gram417_run box27034_4_gram417_left_eq box27034_4_gram417_right_eq box27034_4_gram418_checked box27034_4_gram421_checked

def box27034_4_gram409 : Tree 12 := .split 0 0x0 4 6 (-158702531986861) box27034_4_gram410 box27034_4_gram417
private theorem box27034_4_gram409_checked : box27034_4_gram409.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram408_left = true :=
  Tree.checkToFrom_split_eq box27034_4_gram409_run box27034_4_gram409_left_eq box27034_4_gram409_right_eq box27034_4_gram410_checked box27034_4_gram417_checked

private def box27034_4_gram424_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram408_right.bind (run row27034Orientation.signs 3 0xb120b2606120))).map Grid.toRows)
private def box27034_4_gram424_run0 : Option (Grid 12) := box27034_4_gram424_run0Rows.map Grid.ofRows
private theorem box27034_4_gram424_run0_eq : (box27034_4_gram408_right.bind (run row27034Orientation.signs 3 0xb120b2606120)) = box27034_4_gram424_run0 := by decide +kernel

private theorem box27034_4_gram424_run : box27034_4_gram408_right.bind (run row27034Orientation.signs 3 0xb120b2606120) = box27034_4_gram424_run0 :=
  box27034_4_gram424_run0_eq

private def box27034_4_gram424_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram424_run0 0 0 4 6 (-158702531986861) false).map Grid.toRows)
private def box27034_4_gram424_left : Option (Grid 12) := box27034_4_gram424_leftRows.map Grid.ofRows
private theorem box27034_4_gram424_left_eq : splitChild? row27034Orientation.signs box27034_4_gram424_run0 0 0 4 6 (-158702531986861) false = box27034_4_gram424_left := by decide +kernel

private def box27034_4_gram424_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram424_run0 0 0 4 6 (-158702531986861) true).map Grid.toRows)
private def box27034_4_gram424_right : Option (Grid 12) := box27034_4_gram424_rightRows.map Grid.ofRows
private theorem box27034_4_gram424_right_eq : splitChild? row27034Orientation.signs box27034_4_gram424_run0 0 0 4 6 (-158702531986861) true = box27034_4_gram424_right := by decide +kernel

private def box27034_4_gram425_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram424_left.bind (run row27034Orientation.signs 8 0x93643210b49642966394216063406140))).map Grid.toRows)
private def box27034_4_gram425_run0 : Option (Grid 12) := box27034_4_gram425_run0Rows.map Grid.ofRows
private theorem box27034_4_gram425_run0_eq : (box27034_4_gram424_left.bind (run row27034Orientation.signs 8 0x93643210b49642966394216063406140)) = box27034_4_gram425_run0 := by decide +kernel

private theorem box27034_4_gram425_run : box27034_4_gram424_left.bind (run row27034Orientation.signs 8 0x93643210b49642966394216063406140) = box27034_4_gram425_run0 :=
  box27034_4_gram425_run0_eq

private def box27034_4_gram425_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram425_run0 0 0 0 11 (134385244250001) false).map Grid.toRows)
private def box27034_4_gram425_left : Option (Grid 12) := box27034_4_gram425_leftRows.map Grid.ofRows
private theorem box27034_4_gram425_left_eq : splitChild? row27034Orientation.signs box27034_4_gram425_run0 0 0 0 11 (134385244250001) false = box27034_4_gram425_left := by decide +kernel

private def box27034_4_gram425_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram425_run0 0 0 0 11 (134385244250001) true).map Grid.toRows)
private def box27034_4_gram425_right : Option (Grid 12) := box27034_4_gram425_rightRows.map Grid.ofRows
private theorem box27034_4_gram425_right_eq : splitChild? row27034Orientation.signs box27034_4_gram425_run0 0 0 0 11 (134385244250001) true = box27034_4_gram425_right := by decide +kernel

private def box27034_4_gram426_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram425_left.bind (run row27034Orientation.signs 20 0x42303210429692b4324142312140b4103210429692b3423121b0b1203210b96321b0b260b140b310))).map Grid.toRows)
private def box27034_4_gram426_run0 : Option (Grid 12) := box27034_4_gram426_run0Rows.map Grid.ofRows
private theorem box27034_4_gram426_run0_eq : (box27034_4_gram425_left.bind (run row27034Orientation.signs 20 0x42303210429692b4324142312140b4103210429692b3423121b0b1203210b96321b0b260b140b310)) = box27034_4_gram426_run0 := by decide +kernel

private theorem box27034_4_gram426_run : box27034_4_gram425_left.bind (run row27034Orientation.signs 20 0x42303210429692b4324142312140b4103210429692b3423121b0b1203210b96321b0b260b140b310) = box27034_4_gram426_run0 :=
  box27034_4_gram426_run0_eq

def box27034_4_gram426 : Tree 12 := .close 20 0x42303210429692b4324142312140b4103210429692b3423121b0b1203210b96321b0b260b140b310
private theorem box27034_4_gram426_checked : box27034_4_gram426.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram425_left = true :=
  Tree.checkToFrom_close_eq box27034_4_gram426_run (by decide +kernel)

private def box27034_4_gram427_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram425_right.bind (run row27034Orientation.signs 19 0x324042303210429692b3b963324142312140b310429692b3b963423121b0b260b140b120b310))).map Grid.toRows)
private def box27034_4_gram427_run0 : Option (Grid 12) := box27034_4_gram427_run0Rows.map Grid.ofRows
private theorem box27034_4_gram427_run0_eq : (box27034_4_gram425_right.bind (run row27034Orientation.signs 19 0x324042303210429692b3b963324142312140b310429692b3b963423121b0b260b140b120b310)) = box27034_4_gram427_run0 := by decide +kernel

private theorem box27034_4_gram427_run : box27034_4_gram425_right.bind (run row27034Orientation.signs 19 0x324042303210429692b3b963324142312140b310429692b3b963423121b0b260b140b120b310) = box27034_4_gram427_run0 :=
  box27034_4_gram427_run0_eq

def box27034_4_gram427 : Tree 12 := .close 19 0x324042303210429692b3b963324142312140b310429692b3b963423121b0b260b140b120b310
private theorem box27034_4_gram427_checked : box27034_4_gram427.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram425_right = true :=
  Tree.checkToFrom_close_eq box27034_4_gram427_run (by decide +kernel)

def box27034_4_gram425 : Tree 12 := .split 8 0x93643210b49642966394216063406140 0 11 (134385244250001) box27034_4_gram426 box27034_4_gram427
private theorem box27034_4_gram425_checked : box27034_4_gram425.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram424_left = true :=
  Tree.checkToFrom_split_eq box27034_4_gram425_run box27034_4_gram425_left_eq box27034_4_gram425_right_eq box27034_4_gram426_checked box27034_4_gram427_checked

private def box27034_4_gram428_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram424_right.bind (run row27034Orientation.signs 2 0x93646340))).map Grid.toRows)
private def box27034_4_gram428_run0 : Option (Grid 12) := box27034_4_gram428_run0Rows.map Grid.ofRows
private theorem box27034_4_gram428_run0_eq : (box27034_4_gram424_right.bind (run row27034Orientation.signs 2 0x93646340)) = box27034_4_gram428_run0 := by decide +kernel

private theorem box27034_4_gram428_run : box27034_4_gram424_right.bind (run row27034Orientation.signs 2 0x93646340) = box27034_4_gram428_run0 :=
  box27034_4_gram428_run0_eq

private def box27034_4_gram428_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram428_run0 0 0 0 11 (134385244250001) false).map Grid.toRows)
private def box27034_4_gram428_left : Option (Grid 12) := box27034_4_gram428_leftRows.map Grid.ofRows
private theorem box27034_4_gram428_left_eq : splitChild? row27034Orientation.signs box27034_4_gram428_run0 0 0 0 11 (134385244250001) false = box27034_4_gram428_left := by decide +kernel

private def box27034_4_gram428_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram428_run0 0 0 0 11 (134385244250001) true).map Grid.toRows)
private def box27034_4_gram428_right : Option (Grid 12) := box27034_4_gram428_rightRows.map Grid.ofRows
private theorem box27034_4_gram428_right_eq : splitChild? row27034Orientation.signs box27034_4_gram428_run0 0 0 0 11 (134385244250001) true = box27034_4_gram428_right := by decide +kernel

private def box27034_4_gram429_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram428_left.bind (run row27034Orientation.signs 4 0x426121b0b430b130))).map Grid.toRows)
private def box27034_4_gram429_run0 : Option (Grid 12) := box27034_4_gram429_run0Rows.map Grid.ofRows
private theorem box27034_4_gram429_run0_eq : (box27034_4_gram428_left.bind (run row27034Orientation.signs 4 0x426121b0b430b130)) = box27034_4_gram429_run0 := by decide +kernel

private theorem box27034_4_gram429_run : box27034_4_gram428_left.bind (run row27034Orientation.signs 4 0x426121b0b430b130) = box27034_4_gram429_run0 :=
  box27034_4_gram429_run0_eq

private def box27034_4_gram429_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram429_run0 0 0 0 6 (182168797330018) false).map Grid.toRows)
private def box27034_4_gram429_left : Option (Grid 12) := box27034_4_gram429_leftRows.map Grid.ofRows
private theorem box27034_4_gram429_left_eq : splitChild? row27034Orientation.signs box27034_4_gram429_run0 0 0 0 6 (182168797330018) false = box27034_4_gram429_left := by decide +kernel

private def box27034_4_gram429_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram429_run0 0 0 0 6 (182168797330018) true).map Grid.toRows)
private def box27034_4_gram429_right : Option (Grid 12) := box27034_4_gram429_rightRows.map Grid.ofRows
private theorem box27034_4_gram429_right_eq : splitChild? row27034Orientation.signs box27034_4_gram429_run0 0 0 0 6 (182168797330018) true = box27034_4_gram429_right := by decide +kernel

private def box27034_4_gram430_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram429_left.bind (run row27034Orientation.signs 32 0x6294926492b3b963423163213240214042306420632032104296936492b3b96332414231634021406420429692b3b963b31032109364423121b0b1206310321021b0b260b16063406140))).map Grid.toRows)
private def box27034_4_gram430_run0 : Option (Grid 12) := box27034_4_gram430_run0Rows.map Grid.ofRows
private theorem box27034_4_gram430_run0_eq : (box27034_4_gram429_left.bind (run row27034Orientation.signs 32 0x6294926492b3b963423163213240214042306420632032104296936492b3b96332414231634021406420429692b3b963b31032109364423121b0b1206310321021b0b260b16063406140)) = box27034_4_gram430_run0 := by decide +kernel

private def box27034_4_gram430_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram430_run0.bind (run row27034Orientation.signs 5 0x6294926492b3b9634231))).map Grid.toRows)
private def box27034_4_gram430_run32 : Option (Grid 12) := box27034_4_gram430_run32Rows.map Grid.ofRows
private theorem box27034_4_gram430_run32_eq : (box27034_4_gram430_run0.bind (run row27034Orientation.signs 5 0x6294926492b3b9634231)) = box27034_4_gram430_run32 := by decide +kernel

private theorem box27034_4_gram430_run : box27034_4_gram429_left.bind (run row27034Orientation.signs 37 0x6294926492b3b963423163213240214042306420632032104296936492b3b96332414231634021406420429692b3b963b31032109364423121b0b1206310321021b0b260b16063406140) = box27034_4_gram430_run32 :=
  run_from_eq row27034Orientation.signs 32 5 0x6294926492b3b963423163213240214042306420632032104296936492b3b96332414231634021406420429692b3b963b31032109364423121b0b1206310321021b0b260b16063406140 box27034_4_gram430_run0_eq (box27034_4_gram430_run32_eq)

def box27034_4_gram430 : Tree 12 := .close 37 0x6294926492b3b963423163213240214042306420632032104296936492b3b96332414231634021406420429692b3b963b31032109364423121b0b1206310321021b0b260b16063406140
private theorem box27034_4_gram430_checked : box27034_4_gram430.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram429_left = true :=
  Tree.checkToFrom_close_eq box27034_4_gram430_run (by decide +kernel)

private def box27034_4_gram431_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram429_right.bind (run row27034Orientation.signs 19 0x429692b442312140b420b410429692b3b9634231b31063103210936421b0b260b16063406120))).map Grid.toRows)
private def box27034_4_gram431_run0 : Option (Grid 12) := box27034_4_gram431_run0Rows.map Grid.ofRows
private theorem box27034_4_gram431_run0_eq : (box27034_4_gram429_right.bind (run row27034Orientation.signs 19 0x429692b442312140b420b410429692b3b9634231b31063103210936421b0b260b16063406120)) = box27034_4_gram431_run0 := by decide +kernel

private theorem box27034_4_gram431_run : box27034_4_gram429_right.bind (run row27034Orientation.signs 19 0x429692b442312140b420b410429692b3b9634231b31063103210936421b0b260b16063406120) = box27034_4_gram431_run0 :=
  box27034_4_gram431_run0_eq

def box27034_4_gram431 : Tree 12 := .close 19 0x429692b442312140b420b410429692b3b9634231b31063103210936421b0b260b16063406120
private theorem box27034_4_gram431_checked : box27034_4_gram431.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram429_right = true :=
  Tree.checkToFrom_close_eq box27034_4_gram431_run (by decide +kernel)

def box27034_4_gram429 : Tree 12 := .split 4 0x426121b0b430b130 0 6 (182168797330018) box27034_4_gram430 box27034_4_gram431
private theorem box27034_4_gram429_checked : box27034_4_gram429.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram428_left = true :=
  Tree.checkToFrom_split_eq box27034_4_gram429_run box27034_4_gram429_left_eq box27034_4_gram429_right_eq box27034_4_gram430_checked box27034_4_gram431_checked

private def box27034_4_gram432_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram428_right.bind (run row27034Orientation.signs 24 0x31203240429692b3324142312140321042312140429692b3b9644231b410b310321021b0b120421021b0b260b430b130))).map Grid.toRows)
private def box27034_4_gram432_run0 : Option (Grid 12) := box27034_4_gram432_run0Rows.map Grid.ofRows
private theorem box27034_4_gram432_run0_eq : (box27034_4_gram428_right.bind (run row27034Orientation.signs 24 0x31203240429692b3324142312140321042312140429692b3b9644231b410b310321021b0b120421021b0b260b430b130)) = box27034_4_gram432_run0 := by decide +kernel

private theorem box27034_4_gram432_run : box27034_4_gram428_right.bind (run row27034Orientation.signs 24 0x31203240429692b3324142312140321042312140429692b3b9644231b410b310321021b0b120421021b0b260b430b130) = box27034_4_gram432_run0 :=
  box27034_4_gram432_run0_eq

def box27034_4_gram432 : Tree 12 := .close 24 0x31203240429692b3324142312140321042312140429692b3b9644231b410b310321021b0b120421021b0b260b430b130
private theorem box27034_4_gram432_checked : box27034_4_gram432.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram428_right = true :=
  Tree.checkToFrom_close_eq box27034_4_gram432_run (by decide +kernel)

def box27034_4_gram428 : Tree 12 := .split 2 0x93646340 0 11 (134385244250001) box27034_4_gram429 box27034_4_gram432
private theorem box27034_4_gram428_checked : box27034_4_gram428.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram424_right = true :=
  Tree.checkToFrom_split_eq box27034_4_gram428_run box27034_4_gram428_left_eq box27034_4_gram428_right_eq box27034_4_gram429_checked box27034_4_gram432_checked

def box27034_4_gram424 : Tree 12 := .split 3 0xb120b2606120 4 6 (-158702531986861) box27034_4_gram425 box27034_4_gram428
private theorem box27034_4_gram424_checked : box27034_4_gram424.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram408_right = true :=
  Tree.checkToFrom_split_eq box27034_4_gram424_run box27034_4_gram424_left_eq box27034_4_gram424_right_eq box27034_4_gram425_checked box27034_4_gram428_checked

def box27034_4_gram408 : Tree 12 := .split 0 0x0 0 6 (158702531986860) box27034_4_gram409 box27034_4_gram424
private theorem box27034_4_gram408_checked : box27034_4_gram408.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram407_left = true :=
  Tree.checkToFrom_split_eq box27034_4_gram408_run box27034_4_gram408_left_eq box27034_4_gram408_right_eq box27034_4_gram409_checked box27034_4_gram424_checked

private def box27034_4_gram433_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram407_right.bind (run row27034Orientation.signs 1 0xb430))).map Grid.toRows)
private def box27034_4_gram433_run0 : Option (Grid 12) := box27034_4_gram433_run0Rows.map Grid.ofRows
private theorem box27034_4_gram433_run0_eq : (box27034_4_gram407_right.bind (run row27034Orientation.signs 1 0xb430)) = box27034_4_gram433_run0 := by decide +kernel

private theorem box27034_4_gram433_run : box27034_4_gram407_right.bind (run row27034Orientation.signs 1 0xb430) = box27034_4_gram433_run0 :=
  box27034_4_gram433_run0_eq

private def box27034_4_gram433_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram433_run0 0 0 0 6 (158702531986860) false).map Grid.toRows)
private def box27034_4_gram433_left : Option (Grid 12) := box27034_4_gram433_leftRows.map Grid.ofRows
private theorem box27034_4_gram433_left_eq : splitChild? row27034Orientation.signs box27034_4_gram433_run0 0 0 0 6 (158702531986860) false = box27034_4_gram433_left := by decide +kernel

private def box27034_4_gram433_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram433_run0 0 0 0 6 (158702531986860) true).map Grid.toRows)
private def box27034_4_gram433_right : Option (Grid 12) := box27034_4_gram433_rightRows.map Grid.ofRows
private theorem box27034_4_gram433_right_eq : splitChild? row27034Orientation.signs box27034_4_gram433_run0 0 0 0 6 (158702531986860) true = box27034_4_gram433_right := by decide +kernel

private def box27034_4_gram434_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram433_left.bind (run row27034Orientation.signs 5 0xb210b143b310b120b260))).map Grid.toRows)
private def box27034_4_gram434_run0 : Option (Grid 12) := box27034_4_gram434_run0Rows.map Grid.ofRows
private theorem box27034_4_gram434_run0_eq : (box27034_4_gram433_left.bind (run row27034Orientation.signs 5 0xb210b143b310b120b260)) = box27034_4_gram434_run0 := by decide +kernel

private theorem box27034_4_gram434_run : box27034_4_gram433_left.bind (run row27034Orientation.signs 5 0xb210b143b310b120b260) = box27034_4_gram434_run0 :=
  box27034_4_gram434_run0_eq

private def box27034_4_gram434_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram434_run0 0 0 4 6 (-158702531986861) false).map Grid.toRows)
private def box27034_4_gram434_left : Option (Grid 12) := box27034_4_gram434_leftRows.map Grid.ofRows
private theorem box27034_4_gram434_left_eq : splitChild? row27034Orientation.signs box27034_4_gram434_run0 0 0 4 6 (-158702531986861) false = box27034_4_gram434_left := by decide +kernel

private def box27034_4_gram434_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram434_run0 0 0 4 6 (-158702531986861) true).map Grid.toRows)
private def box27034_4_gram434_right : Option (Grid 12) := box27034_4_gram434_rightRows.map Grid.ofRows
private theorem box27034_4_gram434_right_eq : splitChild? row27034Orientation.signs box27034_4_gram434_run0 0 0 4 6 (-158702531986861) true = box27034_4_gram434_right := by decide +kernel

private def box27034_4_gram435_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram434_left.bind (run row27034Orientation.signs 3 0x936463946340))).map Grid.toRows)
private def box27034_4_gram435_run0 : Option (Grid 12) := box27034_4_gram435_run0Rows.map Grid.ofRows
private theorem box27034_4_gram435_run0_eq : (box27034_4_gram434_left.bind (run row27034Orientation.signs 3 0x936463946340)) = box27034_4_gram435_run0 := by decide +kernel

private theorem box27034_4_gram435_run : box27034_4_gram434_left.bind (run row27034Orientation.signs 3 0x936463946340) = box27034_4_gram435_run0 :=
  box27034_4_gram435_run0_eq

private def box27034_4_gram435_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram435_run0 0 0 0 11 (181885123198785) false).map Grid.toRows)
private def box27034_4_gram435_left : Option (Grid 12) := box27034_4_gram435_leftRows.map Grid.ofRows
private theorem box27034_4_gram435_left_eq : splitChild? row27034Orientation.signs box27034_4_gram435_run0 0 0 0 11 (181885123198785) false = box27034_4_gram435_left := by decide +kernel

private def box27034_4_gram435_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram435_run0 0 0 0 11 (181885123198785) true).map Grid.toRows)
private def box27034_4_gram435_right : Option (Grid 12) := box27034_4_gram435_rightRows.map Grid.ofRows
private theorem box27034_4_gram435_right_eq : splitChild? row27034Orientation.signs box27034_4_gram435_run0 0 0 0 11 (181885123198785) true = box27034_4_gram435_right := by decide +kernel

private def box27034_4_gram436_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram435_left.bind (run row27034Orientation.signs 18 0x312032404230321032412140429692b3b9634231b310321042b621b0b120b210b260b130))).map Grid.toRows)
private def box27034_4_gram436_run0 : Option (Grid 12) := box27034_4_gram436_run0Rows.map Grid.ofRows
private theorem box27034_4_gram436_run0_eq : (box27034_4_gram435_left.bind (run row27034Orientation.signs 18 0x312032404230321032412140429692b3b9634231b310321042b621b0b120b210b260b130)) = box27034_4_gram436_run0 := by decide +kernel

private theorem box27034_4_gram436_run : box27034_4_gram435_left.bind (run row27034Orientation.signs 18 0x312032404230321032412140429692b3b9634231b310321042b621b0b120b210b260b130) = box27034_4_gram436_run0 :=
  box27034_4_gram436_run0_eq

def box27034_4_gram436 : Tree 12 := .close 18 0x312032404230321032412140429692b3b9634231b310321042b621b0b120b210b260b130
private theorem box27034_4_gram436_checked : box27034_4_gram436.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram435_left = true :=
  Tree.checkToFrom_close_eq box27034_4_gram436_run (by decide +kernel)

private def box27034_4_gram437_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram435_right.bind (run row27034Orientation.signs 1 0xb130))).map Grid.toRows)
private def box27034_4_gram437_run0 : Option (Grid 12) := box27034_4_gram437_run0Rows.map Grid.ofRows
private theorem box27034_4_gram437_run0_eq : (box27034_4_gram435_right.bind (run row27034Orientation.signs 1 0xb130)) = box27034_4_gram437_run0 := by decide +kernel

private theorem box27034_4_gram437_run : box27034_4_gram435_right.bind (run row27034Orientation.signs 1 0xb130) = box27034_4_gram437_run0 :=
  box27034_4_gram437_run0_eq

def box27034_4_gram437 : Tree 12 := .close 1 0xb130
private theorem box27034_4_gram437_checked : box27034_4_gram437.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram435_right = true :=
  Tree.checkToFrom_close_eq box27034_4_gram437_run (by decide +kernel)

def box27034_4_gram435 : Tree 12 := .split 3 0x936463946340 0 11 (181885123198785) box27034_4_gram436 box27034_4_gram437
private theorem box27034_4_gram435_checked : box27034_4_gram435.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram434_left = true :=
  Tree.checkToFrom_split_eq box27034_4_gram435_run box27034_4_gram435_left_eq box27034_4_gram435_right_eq box27034_4_gram436_checked box27034_4_gram437_checked

private theorem box27034_4_gram438_run : box27034_4_gram434_right.bind (run row27034Orientation.signs 0 0x0) = box27034_4_gram434_right :=
  run_from_zero row27034Orientation.signs 0 box27034_4_gram434_right

private def box27034_4_gram438_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram434_right 0 0 0 11 (181885123198785) false).map Grid.toRows)
private def box27034_4_gram438_left : Option (Grid 12) := box27034_4_gram438_leftRows.map Grid.ofRows
private theorem box27034_4_gram438_left_eq : splitChild? row27034Orientation.signs box27034_4_gram434_right 0 0 0 11 (181885123198785) false = box27034_4_gram438_left := by decide +kernel

private def box27034_4_gram438_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram434_right 0 0 0 11 (181885123198785) true).map Grid.toRows)
private def box27034_4_gram438_right : Option (Grid 12) := box27034_4_gram438_rightRows.map Grid.ofRows
private theorem box27034_4_gram438_right_eq : splitChild? row27034Orientation.signs box27034_4_gram434_right 0 0 0 11 (181885123198785) true = box27034_4_gram438_right := by decide +kernel

private def box27034_4_gram439_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram438_left.bind (run row27034Orientation.signs 11 0x6042423121b03240b1204210321042b621b0b460b260))).map Grid.toRows)
private def box27034_4_gram439_run0 : Option (Grid 12) := box27034_4_gram439_run0Rows.map Grid.ofRows
private theorem box27034_4_gram439_run0_eq : (box27034_4_gram438_left.bind (run row27034Orientation.signs 11 0x6042423121b03240b1204210321042b621b0b460b260)) = box27034_4_gram439_run0 := by decide +kernel

private theorem box27034_4_gram439_run : box27034_4_gram438_left.bind (run row27034Orientation.signs 11 0x6042423121b03240b1204210321042b621b0b460b260) = box27034_4_gram439_run0 :=
  box27034_4_gram439_run0_eq

def box27034_4_gram439 : Tree 12 := .close 11 0x6042423121b03240b1204210321042b621b0b460b260
private theorem box27034_4_gram439_checked : box27034_4_gram439.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram438_left = true :=
  Tree.checkToFrom_close_eq box27034_4_gram439_run (by decide +kernel)

private def box27034_4_gram440_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram438_right.bind (run row27034Orientation.signs 1 0xb130))).map Grid.toRows)
private def box27034_4_gram440_run0 : Option (Grid 12) := box27034_4_gram440_run0Rows.map Grid.ofRows
private theorem box27034_4_gram440_run0_eq : (box27034_4_gram438_right.bind (run row27034Orientation.signs 1 0xb130)) = box27034_4_gram440_run0 := by decide +kernel

private theorem box27034_4_gram440_run : box27034_4_gram438_right.bind (run row27034Orientation.signs 1 0xb130) = box27034_4_gram440_run0 :=
  box27034_4_gram440_run0_eq

def box27034_4_gram440 : Tree 12 := .close 1 0xb130
private theorem box27034_4_gram440_checked : box27034_4_gram440.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram438_right = true :=
  Tree.checkToFrom_close_eq box27034_4_gram440_run (by decide +kernel)

def box27034_4_gram438 : Tree 12 := .split 0 0x0 0 11 (181885123198785) box27034_4_gram439 box27034_4_gram440
private theorem box27034_4_gram438_checked : box27034_4_gram438.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram434_right = true :=
  Tree.checkToFrom_split_eq box27034_4_gram438_run box27034_4_gram438_left_eq box27034_4_gram438_right_eq box27034_4_gram439_checked box27034_4_gram440_checked

def box27034_4_gram434 : Tree 12 := .split 5 0xb210b143b310b120b260 4 6 (-158702531986861) box27034_4_gram435 box27034_4_gram438
private theorem box27034_4_gram434_checked : box27034_4_gram434.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram433_left = true :=
  Tree.checkToFrom_split_eq box27034_4_gram434_run box27034_4_gram434_left_eq box27034_4_gram434_right_eq box27034_4_gram435_checked box27034_4_gram438_checked

private def box27034_4_gram441_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram433_right.bind (run row27034Orientation.signs 16 0xb2612130b1206120b210321032b621b661b0b210b143b310b1206310b2606120))).map Grid.toRows)
private def box27034_4_gram441_run0 : Option (Grid 12) := box27034_4_gram441_run0Rows.map Grid.ofRows
private theorem box27034_4_gram441_run0_eq : (box27034_4_gram433_right.bind (run row27034Orientation.signs 16 0xb2612130b1206120b210321032b621b661b0b210b143b310b1206310b2606120)) = box27034_4_gram441_run0 := by decide +kernel

private theorem box27034_4_gram441_run : box27034_4_gram433_right.bind (run row27034Orientation.signs 16 0xb2612130b1206120b210321032b621b661b0b210b143b310b1206310b2606120) = box27034_4_gram441_run0 :=
  box27034_4_gram441_run0_eq

def box27034_4_gram441 : Tree 12 := .close 16 0xb2612130b1206120b210321032b621b661b0b210b143b310b1206310b2606120
private theorem box27034_4_gram441_checked : box27034_4_gram441.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram433_right = true :=
  Tree.checkToFrom_close_eq box27034_4_gram441_run (by decide +kernel)

def box27034_4_gram433 : Tree 12 := .split 1 0xb430 0 6 (158702531986860) box27034_4_gram434 box27034_4_gram441
private theorem box27034_4_gram433_checked : box27034_4_gram433.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram407_right = true :=
  Tree.checkToFrom_split_eq box27034_4_gram433_run box27034_4_gram433_left_eq box27034_4_gram433_right_eq box27034_4_gram434_checked box27034_4_gram441_checked

def box27034_4_gram407 : Tree 12 := .split 1 0x6394 0 11 (158135183724393) box27034_4_gram408 box27034_4_gram433
private theorem box27034_4_gram407_checked : box27034_4_gram407.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram406_left = true :=
  Tree.checkToFrom_split_eq box27034_4_gram407_run box27034_4_gram407_left_eq box27034_4_gram407_right_eq box27034_4_gram408_checked box27034_4_gram433_checked

private theorem box27034_4_gram442_run : box27034_4_gram406_right.bind (run row27034Orientation.signs 0 0x0) = box27034_4_gram406_right :=
  run_from_zero row27034Orientation.signs 0 box27034_4_gram406_right

private def box27034_4_gram442_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram406_right 0 0 0 11 (158135183724393) false).map Grid.toRows)
private def box27034_4_gram442_left : Option (Grid 12) := box27034_4_gram442_leftRows.map Grid.ofRows
private theorem box27034_4_gram442_left_eq : splitChild? row27034Orientation.signs box27034_4_gram406_right 0 0 0 11 (158135183724393) false = box27034_4_gram442_left := by decide +kernel

private def box27034_4_gram442_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram406_right 0 0 0 11 (158135183724393) true).map Grid.toRows)
private def box27034_4_gram442_right : Option (Grid 12) := box27034_4_gram442_rightRows.map Grid.ofRows
private theorem box27034_4_gram442_right_eq : splitChild? row27034Orientation.signs box27034_4_gram406_right 0 0 0 11 (158135183724393) true = box27034_4_gram442_right := by decide +kernel

private def box27034_4_gram443_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram442_left.bind (run row27034Orientation.signs 1 0xb430))).map Grid.toRows)
private def box27034_4_gram443_run0 : Option (Grid 12) := box27034_4_gram443_run0Rows.map Grid.ofRows
private theorem box27034_4_gram443_run0_eq : (box27034_4_gram442_left.bind (run row27034Orientation.signs 1 0xb430)) = box27034_4_gram443_run0 := by decide +kernel

private theorem box27034_4_gram443_run : box27034_4_gram442_left.bind (run row27034Orientation.signs 1 0xb430) = box27034_4_gram443_run0 :=
  box27034_4_gram443_run0_eq

private def box27034_4_gram443_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram443_run0 0 0 0 6 (158702531986860) false).map Grid.toRows)
private def box27034_4_gram443_left : Option (Grid 12) := box27034_4_gram443_leftRows.map Grid.ofRows
private theorem box27034_4_gram443_left_eq : splitChild? row27034Orientation.signs box27034_4_gram443_run0 0 0 0 6 (158702531986860) false = box27034_4_gram443_left := by decide +kernel

private def box27034_4_gram443_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram443_run0 0 0 0 6 (158702531986860) true).map Grid.toRows)
private def box27034_4_gram443_right : Option (Grid 12) := box27034_4_gram443_rightRows.map Grid.ofRows
private theorem box27034_4_gram443_right_eq : splitChild? row27034Orientation.signs box27034_4_gram443_run0 0 0 0 6 (158702531986860) true = box27034_4_gram443_right := by decide +kernel

private def box27034_4_gram444_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram443_left.bind (run row27034Orientation.signs 3 0x421021b0b260))).map Grid.toRows)
private def box27034_4_gram444_run0 : Option (Grid 12) := box27034_4_gram444_run0Rows.map Grid.ofRows
private theorem box27034_4_gram444_run0_eq : (box27034_4_gram443_left.bind (run row27034Orientation.signs 3 0x421021b0b260)) = box27034_4_gram444_run0 := by decide +kernel

private theorem box27034_4_gram444_run : box27034_4_gram443_left.bind (run row27034Orientation.signs 3 0x421021b0b260) = box27034_4_gram444_run0 :=
  box27034_4_gram444_run0_eq

private def box27034_4_gram444_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram444_run0 0 0 4 6 (-64837470614227) false).map Grid.toRows)
private def box27034_4_gram444_left : Option (Grid 12) := box27034_4_gram444_leftRows.map Grid.ofRows
private theorem box27034_4_gram444_left_eq : splitChild? row27034Orientation.signs box27034_4_gram444_run0 0 0 4 6 (-64837470614227) false = box27034_4_gram444_left := by decide +kernel

private def box27034_4_gram444_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram444_run0 0 0 4 6 (-64837470614227) true).map Grid.toRows)
private def box27034_4_gram444_right : Option (Grid 12) := box27034_4_gram444_rightRows.map Grid.ofRows
private theorem box27034_4_gram444_right_eq : splitChild? row27034Orientation.signs box27034_4_gram444_run0 0 0 4 6 (-64837470614227) true = box27034_4_gram444_right := by decide +kernel

private def box27034_4_gram445_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram444_left.bind (run row27034Orientation.signs 1 0x6340))).map Grid.toRows)
private def box27034_4_gram445_run0 : Option (Grid 12) := box27034_4_gram445_run0Rows.map Grid.ofRows
private theorem box27034_4_gram445_run0_eq : (box27034_4_gram444_left.bind (run row27034Orientation.signs 1 0x6340)) = box27034_4_gram445_run0 := by decide +kernel

private theorem box27034_4_gram445_run : box27034_4_gram444_left.bind (run row27034Orientation.signs 1 0x6340) = box27034_4_gram445_run0 :=
  box27034_4_gram445_run0_eq

private def box27034_4_gram445_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram445_run0 0 0 0 11 (134385244250001) false).map Grid.toRows)
private def box27034_4_gram445_left : Option (Grid 12) := box27034_4_gram445_leftRows.map Grid.ofRows
private theorem box27034_4_gram445_left_eq : splitChild? row27034Orientation.signs box27034_4_gram445_run0 0 0 0 11 (134385244250001) false = box27034_4_gram445_left := by decide +kernel

private def box27034_4_gram445_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram445_run0 0 0 0 11 (134385244250001) true).map Grid.toRows)
private def box27034_4_gram445_right : Option (Grid 12) := box27034_4_gram445_rightRows.map Grid.ofRows
private theorem box27034_4_gram445_right_eq : splitChild? row27034Orientation.signs box27034_4_gram445_run0 0 0 0 11 (134385244250001) true = box27034_4_gram445_right := by decide +kernel

private def box27034_4_gram446_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram445_left.bind (run row27034Orientation.signs 21 0x403242613241423161b021b03240b1406420b120b2104210321042b6b14321b0b460b260b430b130b310))).map Grid.toRows)
private def box27034_4_gram446_run0 : Option (Grid 12) := box27034_4_gram446_run0Rows.map Grid.ofRows
private theorem box27034_4_gram446_run0_eq : (box27034_4_gram445_left.bind (run row27034Orientation.signs 21 0x403242613241423161b021b03240b1406420b120b2104210321042b6b14321b0b460b260b430b130b310)) = box27034_4_gram446_run0 := by decide +kernel

private theorem box27034_4_gram446_run : box27034_4_gram445_left.bind (run row27034Orientation.signs 21 0x403242613241423161b021b03240b1406420b120b2104210321042b6b14321b0b460b260b430b130b310) = box27034_4_gram446_run0 :=
  box27034_4_gram446_run0_eq

def box27034_4_gram446 : Tree 12 := .close 21 0x403242613241423161b021b03240b1406420b120b2104210321042b6b14321b0b460b260b430b130b310
private theorem box27034_4_gram446_checked : box27034_4_gram446.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram445_left = true :=
  Tree.checkToFrom_close_eq box27034_4_gram446_run (by decide +kernel)

private def box27034_4_gram447_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram445_right.bind (run row27034Orientation.signs 18 0x603232616341324161b021b0b1406320b120b210321042b6b14321b0b460b260b130b310))).map Grid.toRows)
private def box27034_4_gram447_run0 : Option (Grid 12) := box27034_4_gram447_run0Rows.map Grid.ofRows
private theorem box27034_4_gram447_run0_eq : (box27034_4_gram445_right.bind (run row27034Orientation.signs 18 0x603232616341324161b021b0b1406320b120b210321042b6b14321b0b460b260b130b310)) = box27034_4_gram447_run0 := by decide +kernel

private theorem box27034_4_gram447_run : box27034_4_gram445_right.bind (run row27034Orientation.signs 18 0x603232616341324161b021b0b1406320b120b210321042b6b14321b0b460b260b130b310) = box27034_4_gram447_run0 :=
  box27034_4_gram447_run0_eq

def box27034_4_gram447 : Tree 12 := .close 18 0x603232616341324161b021b0b1406320b120b210321042b6b14321b0b460b260b130b310
private theorem box27034_4_gram447_checked : box27034_4_gram447.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram445_right = true :=
  Tree.checkToFrom_close_eq box27034_4_gram447_run (by decide +kernel)

def box27034_4_gram445 : Tree 12 := .split 1 0x6340 0 11 (134385244250001) box27034_4_gram446 box27034_4_gram447
private theorem box27034_4_gram445_checked : box27034_4_gram445.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram444_left = true :=
  Tree.checkToFrom_split_eq box27034_4_gram445_run box27034_4_gram445_left_eq box27034_4_gram445_right_eq box27034_4_gram446_checked box27034_4_gram447_checked

private def box27034_4_gram448_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram444_right.bind (run row27034Orientation.signs 8 0x3241423121b042603240b14042b6b460))).map Grid.toRows)
private def box27034_4_gram448_run0 : Option (Grid 12) := box27034_4_gram448_run0Rows.map Grid.ofRows
private theorem box27034_4_gram448_run0_eq : (box27034_4_gram444_right.bind (run row27034Orientation.signs 8 0x3241423121b042603240b14042b6b460)) = box27034_4_gram448_run0 := by decide +kernel

private theorem box27034_4_gram448_run : box27034_4_gram444_right.bind (run row27034Orientation.signs 8 0x3241423121b042603240b14042b6b460) = box27034_4_gram448_run0 :=
  box27034_4_gram448_run0_eq

def box27034_4_gram448 : Tree 12 := .close 8 0x3241423121b042603240b14042b6b460
private theorem box27034_4_gram448_checked : box27034_4_gram448.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram444_right = true :=
  Tree.checkToFrom_close_eq box27034_4_gram448_run (by decide +kernel)

def box27034_4_gram444 : Tree 12 := .split 3 0x421021b0b260 4 6 (-64837470614227) box27034_4_gram445 box27034_4_gram448
private theorem box27034_4_gram444_checked : box27034_4_gram444.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram443_left = true :=
  Tree.checkToFrom_split_eq box27034_4_gram444_run box27034_4_gram444_left_eq box27034_4_gram444_right_eq box27034_4_gram445_checked box27034_4_gram448_checked

private def box27034_4_gram449_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram443_right.bind (run row27034Orientation.signs 3 0xb120b2606120))).map Grid.toRows)
private def box27034_4_gram449_run0 : Option (Grid 12) := box27034_4_gram449_run0Rows.map Grid.ofRows
private theorem box27034_4_gram449_run0_eq : (box27034_4_gram443_right.bind (run row27034Orientation.signs 3 0xb120b2606120)) = box27034_4_gram449_run0 := by decide +kernel

private theorem box27034_4_gram449_run : box27034_4_gram443_right.bind (run row27034Orientation.signs 3 0xb120b2606120) = box27034_4_gram449_run0 :=
  box27034_4_gram449_run0_eq

private def box27034_4_gram449_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram449_run0 0 0 4 6 (-64837470614227) false).map Grid.toRows)
private def box27034_4_gram449_left : Option (Grid 12) := box27034_4_gram449_leftRows.map Grid.ofRows
private theorem box27034_4_gram449_left_eq : splitChild? row27034Orientation.signs box27034_4_gram449_run0 0 0 4 6 (-64837470614227) false = box27034_4_gram449_left := by decide +kernel

private def box27034_4_gram449_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram449_run0 0 0 4 6 (-64837470614227) true).map Grid.toRows)
private def box27034_4_gram449_right : Option (Grid 12) := box27034_4_gram449_rightRows.map Grid.ofRows
private theorem box27034_4_gram449_right_eq : splitChild? row27034Orientation.signs box27034_4_gram449_run0 0 0 4 6 (-64837470614227) true = box27034_4_gram449_right := by decide +kernel

private def box27034_4_gram450_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram449_left.bind (run row27034Orientation.signs 2 0x93646340))).map Grid.toRows)
private def box27034_4_gram450_run0 : Option (Grid 12) := box27034_4_gram450_run0Rows.map Grid.ofRows
private theorem box27034_4_gram450_run0_eq : (box27034_4_gram449_left.bind (run row27034Orientation.signs 2 0x93646340)) = box27034_4_gram450_run0 := by decide +kernel

private theorem box27034_4_gram450_run : box27034_4_gram449_left.bind (run row27034Orientation.signs 2 0x93646340) = box27034_4_gram450_run0 :=
  box27034_4_gram450_run0_eq

private def box27034_4_gram450_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram450_run0 0 0 0 11 (134385244250001) false).map Grid.toRows)
private def box27034_4_gram450_left : Option (Grid 12) := box27034_4_gram450_leftRows.map Grid.ofRows
private theorem box27034_4_gram450_left_eq : splitChild? row27034Orientation.signs box27034_4_gram450_run0 0 0 0 11 (134385244250001) false = box27034_4_gram450_left := by decide +kernel

private def box27034_4_gram450_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram450_run0 0 0 0 11 (134385244250001) true).map Grid.toRows)
private def box27034_4_gram450_right : Option (Grid 12) := box27034_4_gram450_rightRows.map Grid.ofRows
private theorem box27034_4_gram450_right_eq : splitChild? row27034Orientation.signs box27034_4_gram450_run0 0 0 0 11 (134385244250001) true = box27034_4_gram450_right := by decide +kernel

private def box27034_4_gram451_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram450_left.bind (run row27034Orientation.signs 6 0x42314210321061b021b0b130))).map Grid.toRows)
private def box27034_4_gram451_run0 : Option (Grid 12) := box27034_4_gram451_run0Rows.map Grid.ofRows
private theorem box27034_4_gram451_run0_eq : (box27034_4_gram450_left.bind (run row27034Orientation.signs 6 0x42314210321061b021b0b130)) = box27034_4_gram451_run0 := by decide +kernel

private theorem box27034_4_gram451_run : box27034_4_gram450_left.bind (run row27034Orientation.signs 6 0x42314210321061b021b0b130) = box27034_4_gram451_run0 :=
  box27034_4_gram451_run0_eq

private def box27034_4_gram451_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram451_run0 0 0 0 6 (182168797330018) false).map Grid.toRows)
private def box27034_4_gram451_left : Option (Grid 12) := box27034_4_gram451_leftRows.map Grid.ofRows
private theorem box27034_4_gram451_left_eq : splitChild? row27034Orientation.signs box27034_4_gram451_run0 0 0 0 6 (182168797330018) false = box27034_4_gram451_left := by decide +kernel

private def box27034_4_gram451_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram451_run0 0 0 0 6 (182168797330018) true).map Grid.toRows)
private def box27034_4_gram451_right : Option (Grid 12) := box27034_4_gram451_rightRows.map Grid.ofRows
private theorem box27034_4_gram451_right_eq : splitChild? row27034Orientation.signs box27034_4_gram451_run0 0 0 0 6 (182168797330018) true = box27034_4_gram451_right := by decide +kernel

private def box27034_4_gram452_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram451_left.bind (run row27034Orientation.signs 13 0x62406420429692b3b963b32121b0b2604260b160634061406310))).map Grid.toRows)
private def box27034_4_gram452_run0 : Option (Grid 12) := box27034_4_gram452_run0Rows.map Grid.ofRows
private theorem box27034_4_gram452_run0_eq : (box27034_4_gram451_left.bind (run row27034Orientation.signs 13 0x62406420429692b3b963b32121b0b2604260b160634061406310)) = box27034_4_gram452_run0 := by decide +kernel

private theorem box27034_4_gram452_run : box27034_4_gram451_left.bind (run row27034Orientation.signs 13 0x62406420429692b3b963b32121b0b2604260b160634061406310) = box27034_4_gram452_run0 :=
  box27034_4_gram452_run0_eq

def box27034_4_gram452 : Tree 12 := .close 13 0x62406420429692b3b963b32121b0b2604260b160634061406310
private theorem box27034_4_gram452_checked : box27034_4_gram452.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram451_left = true :=
  Tree.checkToFrom_close_eq box27034_4_gram452_run (by decide +kernel)

private def box27034_4_gram453_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram451_right.bind (run row27034Orientation.signs 16 0x62406420429692b3b9636340b31063103210936421b0b260b160634061406120))).map Grid.toRows)
private def box27034_4_gram453_run0 : Option (Grid 12) := box27034_4_gram453_run0Rows.map Grid.ofRows
private theorem box27034_4_gram453_run0_eq : (box27034_4_gram451_right.bind (run row27034Orientation.signs 16 0x62406420429692b3b9636340b31063103210936421b0b260b160634061406120)) = box27034_4_gram453_run0 := by decide +kernel

private theorem box27034_4_gram453_run : box27034_4_gram451_right.bind (run row27034Orientation.signs 16 0x62406420429692b3b9636340b31063103210936421b0b260b160634061406120) = box27034_4_gram453_run0 :=
  box27034_4_gram453_run0_eq

def box27034_4_gram453 : Tree 12 := .close 16 0x62406420429692b3b9636340b31063103210936421b0b260b160634061406120
private theorem box27034_4_gram453_checked : box27034_4_gram453.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram451_right = true :=
  Tree.checkToFrom_close_eq box27034_4_gram453_run (by decide +kernel)

def box27034_4_gram451 : Tree 12 := .split 6 0x42314210321061b021b0b130 0 6 (182168797330018) box27034_4_gram452 box27034_4_gram453
private theorem box27034_4_gram451_checked : box27034_4_gram451.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram450_left = true :=
  Tree.checkToFrom_split_eq box27034_4_gram451_run box27034_4_gram451_left_eq box27034_4_gram451_right_eq box27034_4_gram452_checked box27034_4_gram453_checked

private def box27034_4_gram454_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram450_right.bind (run row27034Orientation.signs 3 0xb430b130b310))).map Grid.toRows)
private def box27034_4_gram454_run0 : Option (Grid 12) := box27034_4_gram454_run0Rows.map Grid.ofRows
private theorem box27034_4_gram454_run0_eq : (box27034_4_gram450_right.bind (run row27034Orientation.signs 3 0xb430b130b310)) = box27034_4_gram454_run0 := by decide +kernel

private theorem box27034_4_gram454_run : box27034_4_gram450_right.bind (run row27034Orientation.signs 3 0xb430b130b310) = box27034_4_gram454_run0 :=
  box27034_4_gram454_run0_eq

private def box27034_4_gram454_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram454_run0 0 0 0 6 (182168797330018) false).map Grid.toRows)
private def box27034_4_gram454_left : Option (Grid 12) := box27034_4_gram454_leftRows.map Grid.ofRows
private theorem box27034_4_gram454_left_eq : splitChild? row27034Orientation.signs box27034_4_gram454_run0 0 0 0 6 (182168797330018) false = box27034_4_gram454_left := by decide +kernel

private def box27034_4_gram454_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram454_run0 0 0 0 6 (182168797330018) true).map Grid.toRows)
private def box27034_4_gram454_right : Option (Grid 12) := box27034_4_gram454_rightRows.map Grid.ofRows
private theorem box27034_4_gram454_right_eq : splitChild? row27034Orientation.signs box27034_4_gram454_run0 0 0 0 6 (182168797330018) true = box27034_4_gram454_right := by decide +kernel

private def box27034_4_gram455_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram454_left.bind (run row27034Orientation.signs 4 0x41b0b460b1606140))).map Grid.toRows)
private def box27034_4_gram455_run0 : Option (Grid 12) := box27034_4_gram455_run0Rows.map Grid.ofRows
private theorem box27034_4_gram455_run0_eq : (box27034_4_gram454_left.bind (run row27034Orientation.signs 4 0x41b0b460b1606140)) = box27034_4_gram455_run0 := by decide +kernel

private theorem box27034_4_gram455_run : box27034_4_gram454_left.bind (run row27034Orientation.signs 4 0x41b0b460b1606140) = box27034_4_gram455_run0 :=
  box27034_4_gram455_run0_eq

def box27034_4_gram455 : Tree 12 := .close 4 0x41b0b460b1606140
private theorem box27034_4_gram455_checked : box27034_4_gram455.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram454_left = true :=
  Tree.checkToFrom_close_eq box27034_4_gram455_run (by decide +kernel)

private def box27034_4_gram456_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram454_right.bind (run row27034Orientation.signs 8 0xb460b430b410b064b431b16061406120))).map Grid.toRows)
private def box27034_4_gram456_run0 : Option (Grid 12) := box27034_4_gram456_run0Rows.map Grid.ofRows
private theorem box27034_4_gram456_run0_eq : (box27034_4_gram454_right.bind (run row27034Orientation.signs 8 0xb460b430b410b064b431b16061406120)) = box27034_4_gram456_run0 := by decide +kernel

private theorem box27034_4_gram456_run : box27034_4_gram454_right.bind (run row27034Orientation.signs 8 0xb460b430b410b064b431b16061406120) = box27034_4_gram456_run0 :=
  box27034_4_gram456_run0_eq

def box27034_4_gram456 : Tree 12 := .close 8 0xb460b430b410b064b431b16061406120
private theorem box27034_4_gram456_checked : box27034_4_gram456.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram454_right = true :=
  Tree.checkToFrom_close_eq box27034_4_gram456_run (by decide +kernel)

def box27034_4_gram454 : Tree 12 := .split 3 0xb430b130b310 0 6 (182168797330018) box27034_4_gram455 box27034_4_gram456
private theorem box27034_4_gram454_checked : box27034_4_gram454.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram450_right = true :=
  Tree.checkToFrom_split_eq box27034_4_gram454_run box27034_4_gram454_left_eq box27034_4_gram454_right_eq box27034_4_gram455_checked box27034_4_gram456_checked

def box27034_4_gram450 : Tree 12 := .split 2 0x93646340 0 11 (134385244250001) box27034_4_gram451 box27034_4_gram454
private theorem box27034_4_gram450_checked : box27034_4_gram450.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram449_left = true :=
  Tree.checkToFrom_split_eq box27034_4_gram450_run box27034_4_gram450_left_eq box27034_4_gram450_right_eq box27034_4_gram451_checked box27034_4_gram454_checked

private def box27034_4_gram457_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram449_right.bind (run row27034Orientation.signs 7 0x2041423121b04260b14042b6b460))).map Grid.toRows)
private def box27034_4_gram457_run0 : Option (Grid 12) := box27034_4_gram457_run0Rows.map Grid.ofRows
private theorem box27034_4_gram457_run0_eq : (box27034_4_gram449_right.bind (run row27034Orientation.signs 7 0x2041423121b04260b14042b6b460)) = box27034_4_gram457_run0 := by decide +kernel

private theorem box27034_4_gram457_run : box27034_4_gram449_right.bind (run row27034Orientation.signs 7 0x2041423121b04260b14042b6b460) = box27034_4_gram457_run0 :=
  box27034_4_gram457_run0_eq

def box27034_4_gram457 : Tree 12 := .close 7 0x2041423121b04260b14042b6b460
private theorem box27034_4_gram457_checked : box27034_4_gram457.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram449_right = true :=
  Tree.checkToFrom_close_eq box27034_4_gram457_run (by decide +kernel)

def box27034_4_gram449 : Tree 12 := .split 3 0xb120b2606120 4 6 (-64837470614227) box27034_4_gram450 box27034_4_gram457
private theorem box27034_4_gram449_checked : box27034_4_gram449.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram443_right = true :=
  Tree.checkToFrom_split_eq box27034_4_gram449_run box27034_4_gram449_left_eq box27034_4_gram449_right_eq box27034_4_gram450_checked box27034_4_gram457_checked

def box27034_4_gram443 : Tree 12 := .split 1 0xb430 0 6 (158702531986860) box27034_4_gram444 box27034_4_gram449
private theorem box27034_4_gram443_checked : box27034_4_gram443.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram442_left = true :=
  Tree.checkToFrom_split_eq box27034_4_gram443_run box27034_4_gram443_left_eq box27034_4_gram443_right_eq box27034_4_gram444_checked box27034_4_gram449_checked

private def box27034_4_gram458_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram442_right.bind (run row27034Orientation.signs 1 0xb430))).map Grid.toRows)
private def box27034_4_gram458_run0 : Option (Grid 12) := box27034_4_gram458_run0Rows.map Grid.ofRows
private theorem box27034_4_gram458_run0_eq : (box27034_4_gram442_right.bind (run row27034Orientation.signs 1 0xb430)) = box27034_4_gram458_run0 := by decide +kernel

private theorem box27034_4_gram458_run : box27034_4_gram442_right.bind (run row27034Orientation.signs 1 0xb430) = box27034_4_gram458_run0 :=
  box27034_4_gram458_run0_eq

private def box27034_4_gram458_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram458_run0 0 0 0 6 (158702531986860) false).map Grid.toRows)
private def box27034_4_gram458_left : Option (Grid 12) := box27034_4_gram458_leftRows.map Grid.ofRows
private theorem box27034_4_gram458_left_eq : splitChild? row27034Orientation.signs box27034_4_gram458_run0 0 0 0 6 (158702531986860) false = box27034_4_gram458_left := by decide +kernel

private def box27034_4_gram458_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram458_run0 0 0 0 6 (158702531986860) true).map Grid.toRows)
private def box27034_4_gram458_right : Option (Grid 12) := box27034_4_gram458_rightRows.map Grid.ofRows
private theorem box27034_4_gram458_right_eq : splitChild? row27034Orientation.signs box27034_4_gram458_run0 0 0 0 6 (158702531986860) true = box27034_4_gram458_right := by decide +kernel

private def box27034_4_gram459_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram458_left.bind (run row27034Orientation.signs 5 0x843080b3b310b120b260))).map Grid.toRows)
private def box27034_4_gram459_run0 : Option (Grid 12) := box27034_4_gram459_run0Rows.map Grid.ofRows
private theorem box27034_4_gram459_run0_eq : (box27034_4_gram458_left.bind (run row27034Orientation.signs 5 0x843080b3b310b120b260)) = box27034_4_gram459_run0 := by decide +kernel

private theorem box27034_4_gram459_run : box27034_4_gram458_left.bind (run row27034Orientation.signs 5 0x843080b3b310b120b260) = box27034_4_gram459_run0 :=
  box27034_4_gram459_run0_eq

private def box27034_4_gram459_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram459_run0 0 0 4 6 (-64837470614227) false).map Grid.toRows)
private def box27034_4_gram459_left : Option (Grid 12) := box27034_4_gram459_leftRows.map Grid.ofRows
private theorem box27034_4_gram459_left_eq : splitChild? row27034Orientation.signs box27034_4_gram459_run0 0 0 4 6 (-64837470614227) false = box27034_4_gram459_left := by decide +kernel

private def box27034_4_gram459_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram459_run0 0 0 4 6 (-64837470614227) true).map Grid.toRows)
private def box27034_4_gram459_right : Option (Grid 12) := box27034_4_gram459_rightRows.map Grid.ofRows
private theorem box27034_4_gram459_right_eq : splitChild? row27034Orientation.signs box27034_4_gram459_run0 0 0 4 6 (-64837470614227) true = box27034_4_gram459_right := by decide +kernel

private def box27034_4_gram460_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram459_left.bind (run row27034Orientation.signs 8 0x423132402140426042b6b210b143b460))).map Grid.toRows)
private def box27034_4_gram460_run0 : Option (Grid 12) := box27034_4_gram460_run0Rows.map Grid.ofRows
private theorem box27034_4_gram460_run0_eq : (box27034_4_gram459_left.bind (run row27034Orientation.signs 8 0x423132402140426042b6b210b143b460)) = box27034_4_gram460_run0 := by decide +kernel

private theorem box27034_4_gram460_run : box27034_4_gram459_left.bind (run row27034Orientation.signs 8 0x423132402140426042b6b210b143b460) = box27034_4_gram460_run0 :=
  box27034_4_gram460_run0_eq

def box27034_4_gram460 : Tree 12 := .close 8 0x423132402140426042b6b210b143b460
private theorem box27034_4_gram460_checked : box27034_4_gram460.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram459_left = true :=
  Tree.checkToFrom_close_eq box27034_4_gram460_run (by decide +kernel)

private def box27034_4_gram461_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram459_right.bind (run row27034Orientation.signs 4 0xb463634063b88640))).map Grid.toRows)
private def box27034_4_gram461_run0 : Option (Grid 12) := box27034_4_gram461_run0Rows.map Grid.ofRows
private theorem box27034_4_gram461_run0_eq : (box27034_4_gram459_right.bind (run row27034Orientation.signs 4 0xb463634063b88640)) = box27034_4_gram461_run0 := by decide +kernel

private theorem box27034_4_gram461_run : box27034_4_gram459_right.bind (run row27034Orientation.signs 4 0xb463634063b88640) = box27034_4_gram461_run0 :=
  box27034_4_gram461_run0_eq

def box27034_4_gram461 : Tree 12 := .close 4 0xb463634063b88640
private theorem box27034_4_gram461_checked : box27034_4_gram461.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram459_right = true :=
  Tree.checkToFrom_close_eq box27034_4_gram461_run (by decide +kernel)

def box27034_4_gram459 : Tree 12 := .split 5 0x843080b3b310b120b260 4 6 (-64837470614227) box27034_4_gram460 box27034_4_gram461
private theorem box27034_4_gram459_checked : box27034_4_gram459.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram458_left = true :=
  Tree.checkToFrom_split_eq box27034_4_gram459_run box27034_4_gram459_left_eq box27034_4_gram459_right_eq box27034_4_gram460_checked box27034_4_gram461_checked

private def box27034_4_gram462_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram458_right.bind (run row27034Orientation.signs 20 0x4321426021404230321042b621406420b210421042b6b14321b0b410b310b210b143b120b310b260))).map Grid.toRows)
private def box27034_4_gram462_run0 : Option (Grid 12) := box27034_4_gram462_run0Rows.map Grid.ofRows
private theorem box27034_4_gram462_run0_eq : (box27034_4_gram458_right.bind (run row27034Orientation.signs 20 0x4321426021404230321042b621406420b210421042b6b14321b0b410b310b210b143b120b310b260)) = box27034_4_gram462_run0 := by decide +kernel

private theorem box27034_4_gram462_run : box27034_4_gram458_right.bind (run row27034Orientation.signs 20 0x4321426021404230321042b621406420b210421042b6b14321b0b410b310b210b143b120b310b260) = box27034_4_gram462_run0 :=
  box27034_4_gram462_run0_eq

def box27034_4_gram462 : Tree 12 := .close 20 0x4321426021404230321042b621406420b210421042b6b14321b0b410b310b210b143b120b310b260
private theorem box27034_4_gram462_checked : box27034_4_gram462.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram458_right = true :=
  Tree.checkToFrom_close_eq box27034_4_gram462_run (by decide +kernel)

def box27034_4_gram458 : Tree 12 := .split 1 0xb430 0 6 (158702531986860) box27034_4_gram459 box27034_4_gram462
private theorem box27034_4_gram458_checked : box27034_4_gram458.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram442_right = true :=
  Tree.checkToFrom_split_eq box27034_4_gram458_run box27034_4_gram458_left_eq box27034_4_gram458_right_eq box27034_4_gram459_checked box27034_4_gram462_checked

def box27034_4_gram442 : Tree 12 := .split 0 0x0 0 11 (158135183724393) box27034_4_gram443 box27034_4_gram458
private theorem box27034_4_gram442_checked : box27034_4_gram442.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram406_right = true :=
  Tree.checkToFrom_split_eq box27034_4_gram442_run box27034_4_gram442_left_eq box27034_4_gram442_right_eq box27034_4_gram443_checked box27034_4_gram458_checked

def box27034_4_gram406 : Tree 12 := .split 1 0x6120 4 6 (-111770001300544) box27034_4_gram407 box27034_4_gram442
theorem box27034_4_gram406_checked : box27034_4_gram406.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram326_right = true :=
  Tree.checkToFrom_split_eq box27034_4_gram406_run box27034_4_gram406_left_eq box27034_4_gram406_right_eq box27034_4_gram407_checked box27034_4_gram442_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
