module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box03.Bounds

/-! # Gram checks for row 27034 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27034_3_gram398_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram318_right.bind (run row27034Orientation.signs 1 0x6120))).map Grid.toRows)
private def box27034_3_gram398_run0 : Option (Grid 12) := box27034_3_gram398_run0Rows.map Grid.ofRows
private theorem box27034_3_gram398_run0_eq : (box27034_3_gram318_right.bind (run row27034Orientation.signs 1 0x6120)) = box27034_3_gram398_run0 := by decide +kernel

private theorem box27034_3_gram398_run : box27034_3_gram318_right.bind (run row27034Orientation.signs 1 0x6120) = box27034_3_gram398_run0 :=
  box27034_3_gram398_run0_eq

private def box27034_3_gram398_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram398_run0 0 0 4 6 (-111046945961444) false).map Grid.toRows)
private def box27034_3_gram398_left : Option (Grid 12) := box27034_3_gram398_leftRows.map Grid.ofRows
private theorem box27034_3_gram398_left_eq : splitChild? row27034Orientation.signs box27034_3_gram398_run0 0 0 4 6 (-111046945961444) false = box27034_3_gram398_left := by decide +kernel

private def box27034_3_gram398_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram398_run0 0 0 4 6 (-111046945961444) true).map Grid.toRows)
private def box27034_3_gram398_right : Option (Grid 12) := box27034_3_gram398_rightRows.map Grid.ofRows
private theorem box27034_3_gram398_right_eq : splitChild? row27034Orientation.signs box27034_3_gram398_run0 0 0 4 6 (-111046945961444) true = box27034_3_gram398_right := by decide +kernel

private def box27034_3_gram399_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram398_left.bind (run row27034Orientation.signs 1 0x6394))).map Grid.toRows)
private def box27034_3_gram399_run0 : Option (Grid 12) := box27034_3_gram399_run0Rows.map Grid.ofRows
private theorem box27034_3_gram399_run0_eq : (box27034_3_gram398_left.bind (run row27034Orientation.signs 1 0x6394)) = box27034_3_gram399_run0 := by decide +kernel

private theorem box27034_3_gram399_run : box27034_3_gram398_left.bind (run row27034Orientation.signs 1 0x6394) = box27034_3_gram399_run0 :=
  box27034_3_gram399_run0_eq

private def box27034_3_gram399_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram399_run0 0 0 0 11 (157668142971433) false).map Grid.toRows)
private def box27034_3_gram399_left : Option (Grid 12) := box27034_3_gram399_leftRows.map Grid.ofRows
private theorem box27034_3_gram399_left_eq : splitChild? row27034Orientation.signs box27034_3_gram399_run0 0 0 0 11 (157668142971433) false = box27034_3_gram399_left := by decide +kernel

private def box27034_3_gram399_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram399_run0 0 0 0 11 (157668142971433) true).map Grid.toRows)
private def box27034_3_gram399_right : Option (Grid 12) := box27034_3_gram399_rightRows.map Grid.ofRows
private theorem box27034_3_gram399_right_eq : splitChild? row27034Orientation.signs box27034_3_gram399_run0 0 0 0 11 (157668142971433) true = box27034_3_gram399_right := by decide +kernel

private theorem box27034_3_gram400_run : box27034_3_gram399_left.bind (run row27034Orientation.signs 0 0x0) = box27034_3_gram399_left :=
  run_from_zero row27034Orientation.signs 0 box27034_3_gram399_left

private def box27034_3_gram400_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram399_left 0 0 0 6 (158156286363844) false).map Grid.toRows)
private def box27034_3_gram400_left : Option (Grid 12) := box27034_3_gram400_leftRows.map Grid.ofRows
private theorem box27034_3_gram400_left_eq : splitChild? row27034Orientation.signs box27034_3_gram399_left 0 0 0 6 (158156286363844) false = box27034_3_gram400_left := by decide +kernel

private def box27034_3_gram400_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram399_left 0 0 0 6 (158156286363844) true).map Grid.toRows)
private def box27034_3_gram400_right : Option (Grid 12) := box27034_3_gram400_rightRows.map Grid.ofRows
private theorem box27034_3_gram400_right_eq : splitChild? row27034Orientation.signs box27034_3_gram399_left 0 0 0 6 (158156286363844) true = box27034_3_gram400_right := by decide +kernel

private theorem box27034_3_gram401_run : box27034_3_gram400_left.bind (run row27034Orientation.signs 0 0x0) = box27034_3_gram400_left :=
  run_from_zero row27034Orientation.signs 0 box27034_3_gram400_left

private def box27034_3_gram401_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram400_left 0 0 4 6 (-158156286363845) false).map Grid.toRows)
private def box27034_3_gram401_left : Option (Grid 12) := box27034_3_gram401_leftRows.map Grid.ofRows
private theorem box27034_3_gram401_left_eq : splitChild? row27034Orientation.signs box27034_3_gram400_left 0 0 4 6 (-158156286363845) false = box27034_3_gram401_left := by decide +kernel

private def box27034_3_gram401_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram400_left 0 0 4 6 (-158156286363845) true).map Grid.toRows)
private def box27034_3_gram401_right : Option (Grid 12) := box27034_3_gram401_rightRows.map Grid.ofRows
private theorem box27034_3_gram401_right_eq : splitChild? row27034Orientation.signs box27034_3_gram400_left 0 0 4 6 (-158156286363845) true = box27034_3_gram401_right := by decide +kernel

private def box27034_3_gram402_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram401_left.bind (run row27034Orientation.signs 5 0x9364b496429663946340))).map Grid.toRows)
private def box27034_3_gram402_run0 : Option (Grid 12) := box27034_3_gram402_run0Rows.map Grid.ofRows
private theorem box27034_3_gram402_run0_eq : (box27034_3_gram401_left.bind (run row27034Orientation.signs 5 0x9364b496429663946340)) = box27034_3_gram402_run0 := by decide +kernel

private theorem box27034_3_gram402_run : box27034_3_gram401_left.bind (run row27034Orientation.signs 5 0x9364b496429663946340) = box27034_3_gram402_run0 :=
  box27034_3_gram402_run0_eq

private def box27034_3_gram402_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram402_run0 0 0 0 11 (133869401074027) false).map Grid.toRows)
private def box27034_3_gram402_left : Option (Grid 12) := box27034_3_gram402_leftRows.map Grid.ofRows
private theorem box27034_3_gram402_left_eq : splitChild? row27034Orientation.signs box27034_3_gram402_run0 0 0 0 11 (133869401074027) false = box27034_3_gram402_left := by decide +kernel

private def box27034_3_gram402_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram402_run0 0 0 0 11 (133869401074027) true).map Grid.toRows)
private def box27034_3_gram402_right : Option (Grid 12) := box27034_3_gram402_rightRows.map Grid.ofRows
private theorem box27034_3_gram402_right_eq : splitChild? row27034Orientation.signs box27034_3_gram402_run0 0 0 0 11 (133869401074027) true = box27034_3_gram402_right := by decide +kernel

private def box27034_3_gram403_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram402_left.bind (run row27034Orientation.signs 6 0xb310321021b0b120b260b140))).map Grid.toRows)
private def box27034_3_gram403_run0 : Option (Grid 12) := box27034_3_gram403_run0Rows.map Grid.ofRows
private theorem box27034_3_gram403_run0_eq : (box27034_3_gram402_left.bind (run row27034Orientation.signs 6 0xb310321021b0b120b260b140)) = box27034_3_gram403_run0 := by decide +kernel

private theorem box27034_3_gram403_run : box27034_3_gram402_left.bind (run row27034Orientation.signs 6 0xb310321021b0b120b260b140) = box27034_3_gram403_run0 :=
  box27034_3_gram403_run0_eq

private def box27034_3_gram403_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram403_run0 0 0 0 6 (134601616162643) false).map Grid.toRows)
private def box27034_3_gram403_left : Option (Grid 12) := box27034_3_gram403_leftRows.map Grid.ofRows
private theorem box27034_3_gram403_left_eq : splitChild? row27034Orientation.signs box27034_3_gram403_run0 0 0 0 6 (134601616162643) false = box27034_3_gram403_left := by decide +kernel

private def box27034_3_gram403_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram403_run0 0 0 0 6 (134601616162643) true).map Grid.toRows)
private def box27034_3_gram403_right : Option (Grid 12) := box27034_3_gram403_rightRows.map Grid.ofRows
private theorem box27034_3_gram403_right_eq : splitChild? row27034Orientation.signs box27034_3_gram403_run0 0 0 0 6 (134601616162643) true = box27034_3_gram403_right := by decide +kernel

private def box27034_3_gram404_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram403_left.bind (run row27034Orientation.signs 32 0x429692b492b3b963423163213240614021404230321032412140429692b3b96342312140b410b3103210429692b3b963423121b0b120b3103210936421b0b260b1606340))).map Grid.toRows)
private def box27034_3_gram404_run0 : Option (Grid 12) := box27034_3_gram404_run0Rows.map Grid.ofRows
private theorem box27034_3_gram404_run0_eq : (box27034_3_gram403_left.bind (run row27034Orientation.signs 32 0x429692b492b3b963423163213240614021404230321032412140429692b3b96342312140b410b3103210429692b3b963423121b0b120b3103210936421b0b260b1606340)) = box27034_3_gram404_run0 := by decide +kernel

private def box27034_3_gram404_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram404_run0.bind (run row27034Orientation.signs 2 0x429692b4))).map Grid.toRows)
private def box27034_3_gram404_run32 : Option (Grid 12) := box27034_3_gram404_run32Rows.map Grid.ofRows
private theorem box27034_3_gram404_run32_eq : (box27034_3_gram404_run0.bind (run row27034Orientation.signs 2 0x429692b4)) = box27034_3_gram404_run32 := by decide +kernel

private theorem box27034_3_gram404_run : box27034_3_gram403_left.bind (run row27034Orientation.signs 34 0x429692b492b3b963423163213240614021404230321032412140429692b3b96342312140b410b3103210429692b3b963423121b0b120b3103210936421b0b260b1606340) = box27034_3_gram404_run32 :=
  run_from_eq row27034Orientation.signs 32 2 0x429692b492b3b963423163213240614021404230321032412140429692b3b96342312140b410b3103210429692b3b963423121b0b120b3103210936421b0b260b1606340 box27034_3_gram404_run0_eq (box27034_3_gram404_run32_eq)

def box27034_3_gram404 : Tree 12 := .close 34 0x429692b492b3b963423163213240614021404230321032412140429692b3b96342312140b410b3103210429692b3b963423121b0b120b3103210936421b0b260b1606340
private theorem box27034_3_gram404_checked : box27034_3_gram404.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram403_left = true :=
  Tree.checkToFrom_close_eq box27034_3_gram404_run (by decide +kernel)

private def box27034_3_gram405_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram403_right.bind (run row27034Orientation.signs 17 0x32403210429692b4324142312140b410429692b3b963423121b0b260b16063406120))).map Grid.toRows)
private def box27034_3_gram405_run0 : Option (Grid 12) := box27034_3_gram405_run0Rows.map Grid.ofRows
private theorem box27034_3_gram405_run0_eq : (box27034_3_gram403_right.bind (run row27034Orientation.signs 17 0x32403210429692b4324142312140b410429692b3b963423121b0b260b16063406120)) = box27034_3_gram405_run0 := by decide +kernel

private theorem box27034_3_gram405_run : box27034_3_gram403_right.bind (run row27034Orientation.signs 17 0x32403210429692b4324142312140b410429692b3b963423121b0b260b16063406120) = box27034_3_gram405_run0 :=
  box27034_3_gram405_run0_eq

def box27034_3_gram405 : Tree 12 := .close 17 0x32403210429692b4324142312140b410429692b3b963423121b0b260b16063406120
private theorem box27034_3_gram405_checked : box27034_3_gram405.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram403_right = true :=
  Tree.checkToFrom_close_eq box27034_3_gram405_run (by decide +kernel)

def box27034_3_gram403 : Tree 12 := .split 6 0xb310321021b0b120b260b140 0 6 (134601616162643) box27034_3_gram404 box27034_3_gram405
private theorem box27034_3_gram403_checked : box27034_3_gram403.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram402_left = true :=
  Tree.checkToFrom_split_eq box27034_3_gram403_run box27034_3_gram403_left_eq box27034_3_gram403_right_eq box27034_3_gram404_checked box27034_3_gram405_checked

private def box27034_3_gram406_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram402_right.bind (run row27034Orientation.signs 6 0xb310321021b0b120b260b140))).map Grid.toRows)
private def box27034_3_gram406_run0 : Option (Grid 12) := box27034_3_gram406_run0Rows.map Grid.ofRows
private theorem box27034_3_gram406_run0_eq : (box27034_3_gram402_right.bind (run row27034Orientation.signs 6 0xb310321021b0b120b260b140)) = box27034_3_gram406_run0 := by decide +kernel

private theorem box27034_3_gram406_run : box27034_3_gram402_right.bind (run row27034Orientation.signs 6 0xb310321021b0b120b260b140) = box27034_3_gram406_run0 :=
  box27034_3_gram406_run0_eq

private def box27034_3_gram406_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram406_run0 0 0 0 6 (134601616162643) false).map Grid.toRows)
private def box27034_3_gram406_left : Option (Grid 12) := box27034_3_gram406_leftRows.map Grid.ofRows
private theorem box27034_3_gram406_left_eq : splitChild? row27034Orientation.signs box27034_3_gram406_run0 0 0 0 6 (134601616162643) false = box27034_3_gram406_left := by decide +kernel

private def box27034_3_gram406_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram406_run0 0 0 0 6 (134601616162643) true).map Grid.toRows)
private def box27034_3_gram406_right : Option (Grid 12) := box27034_3_gram406_rightRows.map Grid.ofRows
private theorem box27034_3_gram406_right_eq : splitChild? row27034Orientation.signs box27034_3_gram406_run0 0 0 0 6 (134601616162643) true = box27034_3_gram406_right := by decide +kernel

private def box27034_3_gram407_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram406_left.bind (run row27034Orientation.signs 28 0x42303210429692b4b963324142312140b410b3103210429692b3b96342312140b120b31032104296936492b3b963423121b0b260b1606340))).map Grid.toRows)
private def box27034_3_gram407_run0 : Option (Grid 12) := box27034_3_gram407_run0Rows.map Grid.ofRows
private theorem box27034_3_gram407_run0_eq : (box27034_3_gram406_left.bind (run row27034Orientation.signs 28 0x42303210429692b4b963324142312140b410b3103210429692b3b96342312140b120b31032104296936492b3b963423121b0b260b1606340)) = box27034_3_gram407_run0 := by decide +kernel

private theorem box27034_3_gram407_run : box27034_3_gram406_left.bind (run row27034Orientation.signs 28 0x42303210429692b4b963324142312140b410b3103210429692b3b96342312140b120b31032104296936492b3b963423121b0b260b1606340) = box27034_3_gram407_run0 :=
  box27034_3_gram407_run0_eq

def box27034_3_gram407 : Tree 12 := .close 28 0x42303210429692b4b963324142312140b410b3103210429692b3b96342312140b120b31032104296936492b3b963423121b0b260b1606340
private theorem box27034_3_gram407_checked : box27034_3_gram407.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram406_left = true :=
  Tree.checkToFrom_close_eq box27034_3_gram407_run (by decide +kernel)

private def box27034_3_gram408_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram406_right.bind (run row27034Orientation.signs 15 0x324042303210429692b3b963324121404296936492b3b9634231b2606340))).map Grid.toRows)
private def box27034_3_gram408_run0 : Option (Grid 12) := box27034_3_gram408_run0Rows.map Grid.ofRows
private theorem box27034_3_gram408_run0_eq : (box27034_3_gram406_right.bind (run row27034Orientation.signs 15 0x324042303210429692b3b963324121404296936492b3b9634231b2606340)) = box27034_3_gram408_run0 := by decide +kernel

private theorem box27034_3_gram408_run : box27034_3_gram406_right.bind (run row27034Orientation.signs 15 0x324042303210429692b3b963324121404296936492b3b9634231b2606340) = box27034_3_gram408_run0 :=
  box27034_3_gram408_run0_eq

def box27034_3_gram408 : Tree 12 := .close 15 0x324042303210429692b3b963324121404296936492b3b9634231b2606340
private theorem box27034_3_gram408_checked : box27034_3_gram408.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram406_right = true :=
  Tree.checkToFrom_close_eq box27034_3_gram408_run (by decide +kernel)

def box27034_3_gram406 : Tree 12 := .split 6 0xb310321021b0b120b260b140 0 6 (134601616162643) box27034_3_gram407 box27034_3_gram408
private theorem box27034_3_gram406_checked : box27034_3_gram406.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram402_right = true :=
  Tree.checkToFrom_split_eq box27034_3_gram406_run box27034_3_gram406_left_eq box27034_3_gram406_right_eq box27034_3_gram407_checked box27034_3_gram408_checked

def box27034_3_gram402 : Tree 12 := .split 5 0x9364b496429663946340 0 11 (133869401074027) box27034_3_gram403 box27034_3_gram406
private theorem box27034_3_gram402_checked : box27034_3_gram402.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram401_left = true :=
  Tree.checkToFrom_split_eq box27034_3_gram402_run box27034_3_gram402_left_eq box27034_3_gram402_right_eq box27034_3_gram403_checked box27034_3_gram406_checked

private theorem box27034_3_gram409_run : box27034_3_gram401_right.bind (run row27034Orientation.signs 0 0x0) = box27034_3_gram401_right :=
  run_from_zero row27034Orientation.signs 0 box27034_3_gram401_right

private def box27034_3_gram409_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram401_right 0 0 0 11 (133869401074027) false).map Grid.toRows)
private def box27034_3_gram409_left : Option (Grid 12) := box27034_3_gram409_leftRows.map Grid.ofRows
private theorem box27034_3_gram409_left_eq : splitChild? row27034Orientation.signs box27034_3_gram401_right 0 0 0 11 (133869401074027) false = box27034_3_gram409_left := by decide +kernel

private def box27034_3_gram409_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram401_right 0 0 0 11 (133869401074027) true).map Grid.toRows)
private def box27034_3_gram409_right : Option (Grid 12) := box27034_3_gram409_rightRows.map Grid.ofRows
private theorem box27034_3_gram409_right_eq : splitChild? row27034Orientation.signs box27034_3_gram401_right 0 0 0 11 (133869401074027) true = box27034_3_gram409_right := by decide +kernel

private def box27034_3_gram410_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram409_left.bind (run row27034Orientation.signs 6 0x4231421061b021b0b260b130))).map Grid.toRows)
private def box27034_3_gram410_run0 : Option (Grid 12) := box27034_3_gram410_run0Rows.map Grid.ofRows
private theorem box27034_3_gram410_run0_eq : (box27034_3_gram409_left.bind (run row27034Orientation.signs 6 0x4231421061b021b0b260b130)) = box27034_3_gram410_run0 := by decide +kernel

private theorem box27034_3_gram410_run : box27034_3_gram409_left.bind (run row27034Orientation.signs 6 0x4231421061b021b0b260b130) = box27034_3_gram410_run0 :=
  box27034_3_gram410_run0_eq

private def box27034_3_gram410_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram410_run0 0 0 0 6 (134601616162643) false).map Grid.toRows)
private def box27034_3_gram410_left : Option (Grid 12) := box27034_3_gram410_leftRows.map Grid.ofRows
private theorem box27034_3_gram410_left_eq : splitChild? row27034Orientation.signs box27034_3_gram410_run0 0 0 0 6 (134601616162643) false = box27034_3_gram410_left := by decide +kernel

private def box27034_3_gram410_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram410_run0 0 0 0 6 (134601616162643) true).map Grid.toRows)
private def box27034_3_gram410_right : Option (Grid 12) := box27034_3_gram410_rightRows.map Grid.ofRows
private theorem box27034_3_gram410_right_eq : splitChild? row27034Orientation.signs box27034_3_gram410_run0 0 0 0 6 (134601616162643) true = box27034_3_gram410_right := by decide +kernel

private def box27034_3_gram411_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram410_left.bind (run row27034Orientation.signs 15 0x6420429692b3b9636340b31063103210936461b0b2604260b16063406310))).map Grid.toRows)
private def box27034_3_gram411_run0 : Option (Grid 12) := box27034_3_gram411_run0Rows.map Grid.ofRows
private theorem box27034_3_gram411_run0_eq : (box27034_3_gram410_left.bind (run row27034Orientation.signs 15 0x6420429692b3b9636340b31063103210936461b0b2604260b16063406310)) = box27034_3_gram411_run0 := by decide +kernel

private theorem box27034_3_gram411_run : box27034_3_gram410_left.bind (run row27034Orientation.signs 15 0x6420429692b3b9636340b31063103210936461b0b2604260b16063406310) = box27034_3_gram411_run0 :=
  box27034_3_gram411_run0_eq

def box27034_3_gram411 : Tree 12 := .close 15 0x6420429692b3b9636340b31063103210936461b0b2604260b16063406310
private theorem box27034_3_gram411_checked : box27034_3_gram411.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram410_left = true :=
  Tree.checkToFrom_close_eq box27034_3_gram411_run (by decide +kernel)

private def box27034_3_gram412_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram410_right.bind (run row27034Orientation.signs 16 0x6420429692b3b96342b0b460b410b310631032109364b260b160634061406120))).map Grid.toRows)
private def box27034_3_gram412_run0 : Option (Grid 12) := box27034_3_gram412_run0Rows.map Grid.ofRows
private theorem box27034_3_gram412_run0_eq : (box27034_3_gram410_right.bind (run row27034Orientation.signs 16 0x6420429692b3b96342b0b460b410b310631032109364b260b160634061406120)) = box27034_3_gram412_run0 := by decide +kernel

private theorem box27034_3_gram412_run : box27034_3_gram410_right.bind (run row27034Orientation.signs 16 0x6420429692b3b96342b0b460b410b310631032109364b260b160634061406120) = box27034_3_gram412_run0 :=
  box27034_3_gram412_run0_eq

def box27034_3_gram412 : Tree 12 := .close 16 0x6420429692b3b96342b0b460b410b310631032109364b260b160634061406120
private theorem box27034_3_gram412_checked : box27034_3_gram412.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram410_right = true :=
  Tree.checkToFrom_close_eq box27034_3_gram412_run (by decide +kernel)

def box27034_3_gram410 : Tree 12 := .split 6 0x4231421061b021b0b260b130 0 6 (134601616162643) box27034_3_gram411 box27034_3_gram412
private theorem box27034_3_gram410_checked : box27034_3_gram410.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram409_left = true :=
  Tree.checkToFrom_split_eq box27034_3_gram410_run box27034_3_gram410_left_eq box27034_3_gram410_right_eq box27034_3_gram411_checked box27034_3_gram412_checked

private def box27034_3_gram413_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram409_right.bind (run row27034Orientation.signs 4 0xb31061b0b430b130))).map Grid.toRows)
private def box27034_3_gram413_run0 : Option (Grid 12) := box27034_3_gram413_run0Rows.map Grid.ofRows
private theorem box27034_3_gram413_run0_eq : (box27034_3_gram409_right.bind (run row27034Orientation.signs 4 0xb31061b0b430b130)) = box27034_3_gram413_run0 := by decide +kernel

private theorem box27034_3_gram413_run : box27034_3_gram409_right.bind (run row27034Orientation.signs 4 0xb31061b0b430b130) = box27034_3_gram413_run0 :=
  box27034_3_gram413_run0_eq

private def box27034_3_gram413_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram413_run0 0 0 0 6 (134601616162643) false).map Grid.toRows)
private def box27034_3_gram413_left : Option (Grid 12) := box27034_3_gram413_leftRows.map Grid.ofRows
private theorem box27034_3_gram413_left_eq : splitChild? row27034Orientation.signs box27034_3_gram413_run0 0 0 0 6 (134601616162643) false = box27034_3_gram413_left := by decide +kernel

private def box27034_3_gram413_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram413_run0 0 0 0 6 (134601616162643) true).map Grid.toRows)
private def box27034_3_gram413_right : Option (Grid 12) := box27034_3_gram413_rightRows.map Grid.ofRows
private theorem box27034_3_gram413_right_eq : splitChild? row27034Orientation.signs box27034_3_gram413_run0 0 0 0 6 (134601616162643) true = box27034_3_gram413_right := by decide +kernel

private def box27034_3_gram414_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram413_left.bind (run row27034Orientation.signs 4 0xb463b46063406310))).map Grid.toRows)
private def box27034_3_gram414_run0 : Option (Grid 12) := box27034_3_gram414_run0Rows.map Grid.ofRows
private theorem box27034_3_gram414_run0_eq : (box27034_3_gram413_left.bind (run row27034Orientation.signs 4 0xb463b46063406310)) = box27034_3_gram414_run0 := by decide +kernel

private theorem box27034_3_gram414_run : box27034_3_gram413_left.bind (run row27034Orientation.signs 4 0xb463b46063406310) = box27034_3_gram414_run0 :=
  box27034_3_gram414_run0_eq

def box27034_3_gram414 : Tree 12 := .close 4 0xb463b46063406310
private theorem box27034_3_gram414_checked : box27034_3_gram414.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram413_left = true :=
  Tree.checkToFrom_close_eq box27034_3_gram414_run (by decide +kernel)

private def box27034_3_gram415_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram413_right.bind (run row27034Orientation.signs 13 0x209692b490b4b964906464b042b0b460b410b260b16061406120))).map Grid.toRows)
private def box27034_3_gram415_run0 : Option (Grid 12) := box27034_3_gram415_run0Rows.map Grid.ofRows
private theorem box27034_3_gram415_run0_eq : (box27034_3_gram413_right.bind (run row27034Orientation.signs 13 0x209692b490b4b964906464b042b0b460b410b260b16061406120)) = box27034_3_gram415_run0 := by decide +kernel

private theorem box27034_3_gram415_run : box27034_3_gram413_right.bind (run row27034Orientation.signs 13 0x209692b490b4b964906464b042b0b460b410b260b16061406120) = box27034_3_gram415_run0 :=
  box27034_3_gram415_run0_eq

def box27034_3_gram415 : Tree 12 := .close 13 0x209692b490b4b964906464b042b0b460b410b260b16061406120
private theorem box27034_3_gram415_checked : box27034_3_gram415.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram413_right = true :=
  Tree.checkToFrom_close_eq box27034_3_gram415_run (by decide +kernel)

def box27034_3_gram413 : Tree 12 := .split 4 0xb31061b0b430b130 0 6 (134601616162643) box27034_3_gram414 box27034_3_gram415
private theorem box27034_3_gram413_checked : box27034_3_gram413.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram409_right = true :=
  Tree.checkToFrom_split_eq box27034_3_gram413_run box27034_3_gram413_left_eq box27034_3_gram413_right_eq box27034_3_gram414_checked box27034_3_gram415_checked

def box27034_3_gram409 : Tree 12 := .split 0 0x0 0 11 (133869401074027) box27034_3_gram410 box27034_3_gram413
private theorem box27034_3_gram409_checked : box27034_3_gram409.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram401_right = true :=
  Tree.checkToFrom_split_eq box27034_3_gram409_run box27034_3_gram409_left_eq box27034_3_gram409_right_eq box27034_3_gram410_checked box27034_3_gram413_checked

def box27034_3_gram401 : Tree 12 := .split 0 0x0 4 6 (-158156286363845) box27034_3_gram402 box27034_3_gram409
private theorem box27034_3_gram401_checked : box27034_3_gram401.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram400_left = true :=
  Tree.checkToFrom_split_eq box27034_3_gram401_run box27034_3_gram401_left_eq box27034_3_gram401_right_eq box27034_3_gram402_checked box27034_3_gram409_checked

private def box27034_3_gram416_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram400_right.bind (run row27034Orientation.signs 3 0xb120b2606120))).map Grid.toRows)
private def box27034_3_gram416_run0 : Option (Grid 12) := box27034_3_gram416_run0Rows.map Grid.ofRows
private theorem box27034_3_gram416_run0_eq : (box27034_3_gram400_right.bind (run row27034Orientation.signs 3 0xb120b2606120)) = box27034_3_gram416_run0 := by decide +kernel

private theorem box27034_3_gram416_run : box27034_3_gram400_right.bind (run row27034Orientation.signs 3 0xb120b2606120) = box27034_3_gram416_run0 :=
  box27034_3_gram416_run0_eq

private def box27034_3_gram416_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram416_run0 0 0 4 6 (-158156286363845) false).map Grid.toRows)
private def box27034_3_gram416_left : Option (Grid 12) := box27034_3_gram416_leftRows.map Grid.ofRows
private theorem box27034_3_gram416_left_eq : splitChild? row27034Orientation.signs box27034_3_gram416_run0 0 0 4 6 (-158156286363845) false = box27034_3_gram416_left := by decide +kernel

private def box27034_3_gram416_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram416_run0 0 0 4 6 (-158156286363845) true).map Grid.toRows)
private def box27034_3_gram416_right : Option (Grid 12) := box27034_3_gram416_rightRows.map Grid.ofRows
private theorem box27034_3_gram416_right_eq : splitChild? row27034Orientation.signs box27034_3_gram416_run0 0 0 4 6 (-158156286363845) true = box27034_3_gram416_right := by decide +kernel

private def box27034_3_gram417_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram416_left.bind (run row27034Orientation.signs 8 0x32109364b49642966394216063406140))).map Grid.toRows)
private def box27034_3_gram417_run0 : Option (Grid 12) := box27034_3_gram417_run0Rows.map Grid.ofRows
private theorem box27034_3_gram417_run0_eq : (box27034_3_gram416_left.bind (run row27034Orientation.signs 8 0x32109364b49642966394216063406140)) = box27034_3_gram417_run0 := by decide +kernel

private theorem box27034_3_gram417_run : box27034_3_gram416_left.bind (run row27034Orientation.signs 8 0x32109364b49642966394216063406140) = box27034_3_gram417_run0 :=
  box27034_3_gram417_run0_eq

private def box27034_3_gram417_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram417_run0 0 0 0 11 (133869401074027) false).map Grid.toRows)
private def box27034_3_gram417_left : Option (Grid 12) := box27034_3_gram417_leftRows.map Grid.ofRows
private theorem box27034_3_gram417_left_eq : splitChild? row27034Orientation.signs box27034_3_gram417_run0 0 0 0 11 (133869401074027) false = box27034_3_gram417_left := by decide +kernel

private def box27034_3_gram417_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram417_run0 0 0 0 11 (133869401074027) true).map Grid.toRows)
private def box27034_3_gram417_right : Option (Grid 12) := box27034_3_gram417_rightRows.map Grid.ofRows
private theorem box27034_3_gram417_right_eq : splitChild? row27034Orientation.signs box27034_3_gram417_run0 0 0 0 11 (133869401074027) true = box27034_3_gram417_right := by decide +kernel

private def box27034_3_gram418_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram417_left.bind (run row27034Orientation.signs 18 0x42303210429692b4324142312140b410429692b34231b1203210b96321b0b260b140b310))).map Grid.toRows)
private def box27034_3_gram418_run0 : Option (Grid 12) := box27034_3_gram418_run0Rows.map Grid.ofRows
private theorem box27034_3_gram418_run0_eq : (box27034_3_gram417_left.bind (run row27034Orientation.signs 18 0x42303210429692b4324142312140b410429692b34231b1203210b96321b0b260b140b310)) = box27034_3_gram418_run0 := by decide +kernel

private theorem box27034_3_gram418_run : box27034_3_gram417_left.bind (run row27034Orientation.signs 18 0x42303210429692b4324142312140b410429692b34231b1203210b96321b0b260b140b310) = box27034_3_gram418_run0 :=
  box27034_3_gram418_run0_eq

def box27034_3_gram418 : Tree 12 := .close 18 0x42303210429692b4324142312140b410429692b34231b1203210b96321b0b260b140b310
private theorem box27034_3_gram418_checked : box27034_3_gram418.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram417_left = true :=
  Tree.checkToFrom_close_eq box27034_3_gram418_run (by decide +kernel)

private def box27034_3_gram419_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram417_right.bind (run row27034Orientation.signs 17 0x324042303210429692b332412140b310429692b3b963423121b0b260b140b120b310))).map Grid.toRows)
private def box27034_3_gram419_run0 : Option (Grid 12) := box27034_3_gram419_run0Rows.map Grid.ofRows
private theorem box27034_3_gram419_run0_eq : (box27034_3_gram417_right.bind (run row27034Orientation.signs 17 0x324042303210429692b332412140b310429692b3b963423121b0b260b140b120b310)) = box27034_3_gram419_run0 := by decide +kernel

private theorem box27034_3_gram419_run : box27034_3_gram417_right.bind (run row27034Orientation.signs 17 0x324042303210429692b332412140b310429692b3b963423121b0b260b140b120b310) = box27034_3_gram419_run0 :=
  box27034_3_gram419_run0_eq

def box27034_3_gram419 : Tree 12 := .close 17 0x324042303210429692b332412140b310429692b3b963423121b0b260b140b120b310
private theorem box27034_3_gram419_checked : box27034_3_gram419.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram417_right = true :=
  Tree.checkToFrom_close_eq box27034_3_gram419_run (by decide +kernel)

def box27034_3_gram417 : Tree 12 := .split 8 0x32109364b49642966394216063406140 0 11 (133869401074027) box27034_3_gram418 box27034_3_gram419
private theorem box27034_3_gram417_checked : box27034_3_gram417.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram416_left = true :=
  Tree.checkToFrom_split_eq box27034_3_gram417_run box27034_3_gram417_left_eq box27034_3_gram417_right_eq box27034_3_gram418_checked box27034_3_gram419_checked

private def box27034_3_gram420_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram416_right.bind (run row27034Orientation.signs 2 0x93646340))).map Grid.toRows)
private def box27034_3_gram420_run0 : Option (Grid 12) := box27034_3_gram420_run0Rows.map Grid.ofRows
private theorem box27034_3_gram420_run0_eq : (box27034_3_gram416_right.bind (run row27034Orientation.signs 2 0x93646340)) = box27034_3_gram420_run0 := by decide +kernel

private theorem box27034_3_gram420_run : box27034_3_gram416_right.bind (run row27034Orientation.signs 2 0x93646340) = box27034_3_gram420_run0 :=
  box27034_3_gram420_run0_eq

private def box27034_3_gram420_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram420_run0 0 0 0 11 (133869401074027) false).map Grid.toRows)
private def box27034_3_gram420_left : Option (Grid 12) := box27034_3_gram420_leftRows.map Grid.ofRows
private theorem box27034_3_gram420_left_eq : splitChild? row27034Orientation.signs box27034_3_gram420_run0 0 0 0 11 (133869401074027) false = box27034_3_gram420_left := by decide +kernel

private def box27034_3_gram420_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram420_run0 0 0 0 11 (133869401074027) true).map Grid.toRows)
private def box27034_3_gram420_right : Option (Grid 12) := box27034_3_gram420_rightRows.map Grid.ofRows
private theorem box27034_3_gram420_right_eq : splitChild? row27034Orientation.signs box27034_3_gram420_run0 0 0 0 11 (133869401074027) true = box27034_3_gram420_right := by decide +kernel

private def box27034_3_gram421_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram420_left.bind (run row27034Orientation.signs 6 0x42314210321021b0b430b130))).map Grid.toRows)
private def box27034_3_gram421_run0 : Option (Grid 12) := box27034_3_gram421_run0Rows.map Grid.ofRows
private theorem box27034_3_gram421_run0_eq : (box27034_3_gram420_left.bind (run row27034Orientation.signs 6 0x42314210321021b0b430b130)) = box27034_3_gram421_run0 := by decide +kernel

private theorem box27034_3_gram421_run : box27034_3_gram420_left.bind (run row27034Orientation.signs 6 0x42314210321021b0b430b130) = box27034_3_gram421_run0 :=
  box27034_3_gram421_run0_eq

private def box27034_3_gram421_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram421_run0 0 0 0 6 (181710956565044) false).map Grid.toRows)
private def box27034_3_gram421_left : Option (Grid 12) := box27034_3_gram421_leftRows.map Grid.ofRows
private theorem box27034_3_gram421_left_eq : splitChild? row27034Orientation.signs box27034_3_gram421_run0 0 0 0 6 (181710956565044) false = box27034_3_gram421_left := by decide +kernel

private def box27034_3_gram421_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram421_run0 0 0 0 6 (181710956565044) true).map Grid.toRows)
private def box27034_3_gram421_right : Option (Grid 12) := box27034_3_gram421_rightRows.map Grid.ofRows
private theorem box27034_3_gram421_right_eq : splitChild? row27034Orientation.signs box27034_3_gram421_run0 0 0 0 6 (181710956565044) true = box27034_3_gram421_right := by decide +kernel

private def box27034_3_gram422_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram421_left.bind (run row27034Orientation.signs 15 0x432132402140429692b3b963b3103210936421b0b1206310b26063406140))).map Grid.toRows)
private def box27034_3_gram422_run0 : Option (Grid 12) := box27034_3_gram422_run0Rows.map Grid.ofRows
private theorem box27034_3_gram422_run0_eq : (box27034_3_gram421_left.bind (run row27034Orientation.signs 15 0x432132402140429692b3b963b3103210936421b0b1206310b26063406140)) = box27034_3_gram422_run0 := by decide +kernel

private theorem box27034_3_gram422_run : box27034_3_gram421_left.bind (run row27034Orientation.signs 15 0x432132402140429692b3b963b3103210936421b0b1206310b26063406140) = box27034_3_gram422_run0 :=
  box27034_3_gram422_run0_eq

def box27034_3_gram422 : Tree 12 := .close 15 0x432132402140429692b3b963b3103210936421b0b1206310b26063406140
private theorem box27034_3_gram422_checked : box27034_3_gram422.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram421_left = true :=
  Tree.checkToFrom_close_eq box27034_3_gram422_run (by decide +kernel)

private def box27034_3_gram423_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram421_right.bind (run row27034Orientation.signs 18 0x429692b4b96442312140b420b410429692b3b963b3103210936421b0b260b16063406120))).map Grid.toRows)
private def box27034_3_gram423_run0 : Option (Grid 12) := box27034_3_gram423_run0Rows.map Grid.ofRows
private theorem box27034_3_gram423_run0_eq : (box27034_3_gram421_right.bind (run row27034Orientation.signs 18 0x429692b4b96442312140b420b410429692b3b963b3103210936421b0b260b16063406120)) = box27034_3_gram423_run0 := by decide +kernel

private theorem box27034_3_gram423_run : box27034_3_gram421_right.bind (run row27034Orientation.signs 18 0x429692b4b96442312140b420b410429692b3b963b3103210936421b0b260b16063406120) = box27034_3_gram423_run0 :=
  box27034_3_gram423_run0_eq

def box27034_3_gram423 : Tree 12 := .close 18 0x429692b4b96442312140b420b410429692b3b963b3103210936421b0b260b16063406120
private theorem box27034_3_gram423_checked : box27034_3_gram423.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram421_right = true :=
  Tree.checkToFrom_close_eq box27034_3_gram423_run (by decide +kernel)

def box27034_3_gram421 : Tree 12 := .split 6 0x42314210321021b0b430b130 0 6 (181710956565044) box27034_3_gram422 box27034_3_gram423
private theorem box27034_3_gram421_checked : box27034_3_gram421.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram420_left = true :=
  Tree.checkToFrom_split_eq box27034_3_gram421_run box27034_3_gram421_left_eq box27034_3_gram421_right_eq box27034_3_gram422_checked box27034_3_gram423_checked

private def box27034_3_gram424_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram420_right.bind (run row27034Orientation.signs 25 0x321032402140429692b3324142312140321042312140429692b3b9644231b410b310321021b0b120421021b0b260b430b130))).map Grid.toRows)
private def box27034_3_gram424_run0 : Option (Grid 12) := box27034_3_gram424_run0Rows.map Grid.ofRows
private theorem box27034_3_gram424_run0_eq : (box27034_3_gram420_right.bind (run row27034Orientation.signs 25 0x321032402140429692b3324142312140321042312140429692b3b9644231b410b310321021b0b120421021b0b260b430b130)) = box27034_3_gram424_run0 := by decide +kernel

private theorem box27034_3_gram424_run : box27034_3_gram420_right.bind (run row27034Orientation.signs 25 0x321032402140429692b3324142312140321042312140429692b3b9644231b410b310321021b0b120421021b0b260b430b130) = box27034_3_gram424_run0 :=
  box27034_3_gram424_run0_eq

def box27034_3_gram424 : Tree 12 := .close 25 0x321032402140429692b3324142312140321042312140429692b3b9644231b410b310321021b0b120421021b0b260b430b130
private theorem box27034_3_gram424_checked : box27034_3_gram424.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram420_right = true :=
  Tree.checkToFrom_close_eq box27034_3_gram424_run (by decide +kernel)

def box27034_3_gram420 : Tree 12 := .split 2 0x93646340 0 11 (133869401074027) box27034_3_gram421 box27034_3_gram424
private theorem box27034_3_gram420_checked : box27034_3_gram420.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram416_right = true :=
  Tree.checkToFrom_split_eq box27034_3_gram420_run box27034_3_gram420_left_eq box27034_3_gram420_right_eq box27034_3_gram421_checked box27034_3_gram424_checked

def box27034_3_gram416 : Tree 12 := .split 3 0xb120b2606120 4 6 (-158156286363845) box27034_3_gram417 box27034_3_gram420
private theorem box27034_3_gram416_checked : box27034_3_gram416.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram400_right = true :=
  Tree.checkToFrom_split_eq box27034_3_gram416_run box27034_3_gram416_left_eq box27034_3_gram416_right_eq box27034_3_gram417_checked box27034_3_gram420_checked

def box27034_3_gram400 : Tree 12 := .split 0 0x0 0 6 (158156286363844) box27034_3_gram401 box27034_3_gram416
private theorem box27034_3_gram400_checked : box27034_3_gram400.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram399_left = true :=
  Tree.checkToFrom_split_eq box27034_3_gram400_run box27034_3_gram400_left_eq box27034_3_gram400_right_eq box27034_3_gram401_checked box27034_3_gram416_checked

private def box27034_3_gram425_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram399_right.bind (run row27034Orientation.signs 1 0xb430))).map Grid.toRows)
private def box27034_3_gram425_run0 : Option (Grid 12) := box27034_3_gram425_run0Rows.map Grid.ofRows
private theorem box27034_3_gram425_run0_eq : (box27034_3_gram399_right.bind (run row27034Orientation.signs 1 0xb430)) = box27034_3_gram425_run0 := by decide +kernel

private theorem box27034_3_gram425_run : box27034_3_gram399_right.bind (run row27034Orientation.signs 1 0xb430) = box27034_3_gram425_run0 :=
  box27034_3_gram425_run0_eq

private def box27034_3_gram425_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram425_run0 0 0 0 6 (158156286363844) false).map Grid.toRows)
private def box27034_3_gram425_left : Option (Grid 12) := box27034_3_gram425_leftRows.map Grid.ofRows
private theorem box27034_3_gram425_left_eq : splitChild? row27034Orientation.signs box27034_3_gram425_run0 0 0 0 6 (158156286363844) false = box27034_3_gram425_left := by decide +kernel

private def box27034_3_gram425_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram425_run0 0 0 0 6 (158156286363844) true).map Grid.toRows)
private def box27034_3_gram425_right : Option (Grid 12) := box27034_3_gram425_rightRows.map Grid.ofRows
private theorem box27034_3_gram425_right_eq : splitChild? row27034Orientation.signs box27034_3_gram425_run0 0 0 0 6 (158156286363844) true = box27034_3_gram425_right := by decide +kernel

private def box27034_3_gram426_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram425_left.bind (run row27034Orientation.signs 5 0xb210b143b310b120b260))).map Grid.toRows)
private def box27034_3_gram426_run0 : Option (Grid 12) := box27034_3_gram426_run0Rows.map Grid.ofRows
private theorem box27034_3_gram426_run0_eq : (box27034_3_gram425_left.bind (run row27034Orientation.signs 5 0xb210b143b310b120b260)) = box27034_3_gram426_run0 := by decide +kernel

private theorem box27034_3_gram426_run : box27034_3_gram425_left.bind (run row27034Orientation.signs 5 0xb210b143b310b120b260) = box27034_3_gram426_run0 :=
  box27034_3_gram426_run0_eq

private def box27034_3_gram426_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram426_run0 0 0 4 6 (-158156286363845) false).map Grid.toRows)
private def box27034_3_gram426_left : Option (Grid 12) := box27034_3_gram426_leftRows.map Grid.ofRows
private theorem box27034_3_gram426_left_eq : splitChild? row27034Orientation.signs box27034_3_gram426_run0 0 0 4 6 (-158156286363845) false = box27034_3_gram426_left := by decide +kernel

private def box27034_3_gram426_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram426_run0 0 0 4 6 (-158156286363845) true).map Grid.toRows)
private def box27034_3_gram426_right : Option (Grid 12) := box27034_3_gram426_rightRows.map Grid.ofRows
private theorem box27034_3_gram426_right_eq : splitChild? row27034Orientation.signs box27034_3_gram426_run0 0 0 4 6 (-158156286363845) true = box27034_3_gram426_right := by decide +kernel

private def box27034_3_gram427_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram426_left.bind (run row27034Orientation.signs 3 0x936463946340))).map Grid.toRows)
private def box27034_3_gram427_run0 : Option (Grid 12) := box27034_3_gram427_run0Rows.map Grid.ofRows
private theorem box27034_3_gram427_run0_eq : (box27034_3_gram426_left.bind (run row27034Orientation.signs 3 0x936463946340)) = box27034_3_gram427_run0 := by decide +kernel

private theorem box27034_3_gram427_run : box27034_3_gram426_left.bind (run row27034Orientation.signs 3 0x936463946340) = box27034_3_gram427_run0 :=
  box27034_3_gram427_run0_eq

private def box27034_3_gram427_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram427_run0 0 0 0 11 (181466884868839) false).map Grid.toRows)
private def box27034_3_gram427_left : Option (Grid 12) := box27034_3_gram427_leftRows.map Grid.ofRows
private theorem box27034_3_gram427_left_eq : splitChild? row27034Orientation.signs box27034_3_gram427_run0 0 0 0 11 (181466884868839) false = box27034_3_gram427_left := by decide +kernel

private def box27034_3_gram427_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram427_run0 0 0 0 11 (181466884868839) true).map Grid.toRows)
private def box27034_3_gram427_right : Option (Grid 12) := box27034_3_gram427_rightRows.map Grid.ofRows
private theorem box27034_3_gram427_right_eq : splitChild? row27034Orientation.signs box27034_3_gram427_run0 0 0 0 11 (181466884868839) true = box27034_3_gram427_right := by decide +kernel

private def box27034_3_gram428_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram427_left.bind (run row27034Orientation.signs 17 0x31203240324142312140429692b3b9634231b310321042b621b0b120b210b260b130))).map Grid.toRows)
private def box27034_3_gram428_run0 : Option (Grid 12) := box27034_3_gram428_run0Rows.map Grid.ofRows
private theorem box27034_3_gram428_run0_eq : (box27034_3_gram427_left.bind (run row27034Orientation.signs 17 0x31203240324142312140429692b3b9634231b310321042b621b0b120b210b260b130)) = box27034_3_gram428_run0 := by decide +kernel

private theorem box27034_3_gram428_run : box27034_3_gram427_left.bind (run row27034Orientation.signs 17 0x31203240324142312140429692b3b9634231b310321042b621b0b120b210b260b130) = box27034_3_gram428_run0 :=
  box27034_3_gram428_run0_eq

def box27034_3_gram428 : Tree 12 := .close 17 0x31203240324142312140429692b3b9634231b310321042b621b0b120b210b260b130
private theorem box27034_3_gram428_checked : box27034_3_gram428.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram427_left = true :=
  Tree.checkToFrom_close_eq box27034_3_gram428_run (by decide +kernel)

private def box27034_3_gram429_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram427_right.bind (run row27034Orientation.signs 1 0xb130))).map Grid.toRows)
private def box27034_3_gram429_run0 : Option (Grid 12) := box27034_3_gram429_run0Rows.map Grid.ofRows
private theorem box27034_3_gram429_run0_eq : (box27034_3_gram427_right.bind (run row27034Orientation.signs 1 0xb130)) = box27034_3_gram429_run0 := by decide +kernel

private theorem box27034_3_gram429_run : box27034_3_gram427_right.bind (run row27034Orientation.signs 1 0xb130) = box27034_3_gram429_run0 :=
  box27034_3_gram429_run0_eq

def box27034_3_gram429 : Tree 12 := .close 1 0xb130
private theorem box27034_3_gram429_checked : box27034_3_gram429.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram427_right = true :=
  Tree.checkToFrom_close_eq box27034_3_gram429_run (by decide +kernel)

def box27034_3_gram427 : Tree 12 := .split 3 0x936463946340 0 11 (181466884868839) box27034_3_gram428 box27034_3_gram429
private theorem box27034_3_gram427_checked : box27034_3_gram427.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram426_left = true :=
  Tree.checkToFrom_split_eq box27034_3_gram427_run box27034_3_gram427_left_eq box27034_3_gram427_right_eq box27034_3_gram428_checked box27034_3_gram429_checked

private theorem box27034_3_gram430_run : box27034_3_gram426_right.bind (run row27034Orientation.signs 0 0x0) = box27034_3_gram426_right :=
  run_from_zero row27034Orientation.signs 0 box27034_3_gram426_right

private def box27034_3_gram430_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram426_right 0 0 0 11 (181466884868839) false).map Grid.toRows)
private def box27034_3_gram430_left : Option (Grid 12) := box27034_3_gram430_leftRows.map Grid.ofRows
private theorem box27034_3_gram430_left_eq : splitChild? row27034Orientation.signs box27034_3_gram426_right 0 0 0 11 (181466884868839) false = box27034_3_gram430_left := by decide +kernel

private def box27034_3_gram430_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram426_right 0 0 0 11 (181466884868839) true).map Grid.toRows)
private def box27034_3_gram430_right : Option (Grid 12) := box27034_3_gram430_rightRows.map Grid.ofRows
private theorem box27034_3_gram430_right_eq : splitChild? row27034Orientation.signs box27034_3_gram426_right 0 0 0 11 (181466884868839) true = box27034_3_gram430_right := by decide +kernel

private def box27034_3_gram431_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram430_left.bind (run row27034Orientation.signs 11 0x6042423121b03240b1204210321042b621b0b460b260))).map Grid.toRows)
private def box27034_3_gram431_run0 : Option (Grid 12) := box27034_3_gram431_run0Rows.map Grid.ofRows
private theorem box27034_3_gram431_run0_eq : (box27034_3_gram430_left.bind (run row27034Orientation.signs 11 0x6042423121b03240b1204210321042b621b0b460b260)) = box27034_3_gram431_run0 := by decide +kernel

private theorem box27034_3_gram431_run : box27034_3_gram430_left.bind (run row27034Orientation.signs 11 0x6042423121b03240b1204210321042b621b0b460b260) = box27034_3_gram431_run0 :=
  box27034_3_gram431_run0_eq

def box27034_3_gram431 : Tree 12 := .close 11 0x6042423121b03240b1204210321042b621b0b460b260
private theorem box27034_3_gram431_checked : box27034_3_gram431.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram430_left = true :=
  Tree.checkToFrom_close_eq box27034_3_gram431_run (by decide +kernel)

private def box27034_3_gram432_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram430_right.bind (run row27034Orientation.signs 1 0xb130))).map Grid.toRows)
private def box27034_3_gram432_run0 : Option (Grid 12) := box27034_3_gram432_run0Rows.map Grid.ofRows
private theorem box27034_3_gram432_run0_eq : (box27034_3_gram430_right.bind (run row27034Orientation.signs 1 0xb130)) = box27034_3_gram432_run0 := by decide +kernel

private theorem box27034_3_gram432_run : box27034_3_gram430_right.bind (run row27034Orientation.signs 1 0xb130) = box27034_3_gram432_run0 :=
  box27034_3_gram432_run0_eq

def box27034_3_gram432 : Tree 12 := .close 1 0xb130
private theorem box27034_3_gram432_checked : box27034_3_gram432.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram430_right = true :=
  Tree.checkToFrom_close_eq box27034_3_gram432_run (by decide +kernel)

def box27034_3_gram430 : Tree 12 := .split 0 0x0 0 11 (181466884868839) box27034_3_gram431 box27034_3_gram432
private theorem box27034_3_gram430_checked : box27034_3_gram430.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram426_right = true :=
  Tree.checkToFrom_split_eq box27034_3_gram430_run box27034_3_gram430_left_eq box27034_3_gram430_right_eq box27034_3_gram431_checked box27034_3_gram432_checked

def box27034_3_gram426 : Tree 12 := .split 5 0xb210b143b310b120b260 4 6 (-158156286363845) box27034_3_gram427 box27034_3_gram430
private theorem box27034_3_gram426_checked : box27034_3_gram426.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram425_left = true :=
  Tree.checkToFrom_split_eq box27034_3_gram426_run box27034_3_gram426_left_eq box27034_3_gram426_right_eq box27034_3_gram427_checked box27034_3_gram430_checked

private def box27034_3_gram433_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram425_right.bind (run row27034Orientation.signs 32 0x321032b621b66120b21021b6b143b310b210b143b16261b02130b310b210321032b6b143b16261b02130b310b210321032b6b143b16261b02130b3103210b1622130321032b661b02130b21032b6b143b310b210b143b120b3106310b260b1606120))).map Grid.toRows)
private def box27034_3_gram433_run0 : Option (Grid 12) := box27034_3_gram433_run0Rows.map Grid.ofRows
private theorem box27034_3_gram433_run0_eq : (box27034_3_gram425_right.bind (run row27034Orientation.signs 32 0x321032b621b66120b21021b6b143b310b210b143b16261b02130b310b210321032b6b143b16261b02130b310b210321032b6b143b16261b02130b3103210b1622130321032b661b02130b21032b6b143b310b210b143b120b3106310b260b1606120)) = box27034_3_gram433_run0 := by decide +kernel

private def box27034_3_gram433_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram433_run0.bind (run row27034Orientation.signs 17 0x321032b621b66120b21021b6b143b310b210b143b16261b02130b310b210321032b6))).map Grid.toRows)
private def box27034_3_gram433_run32 : Option (Grid 12) := box27034_3_gram433_run32Rows.map Grid.ofRows
private theorem box27034_3_gram433_run32_eq : (box27034_3_gram433_run0.bind (run row27034Orientation.signs 17 0x321032b621b66120b21021b6b143b310b210b143b16261b02130b310b210321032b6)) = box27034_3_gram433_run32 := by decide +kernel

private theorem box27034_3_gram433_run : box27034_3_gram425_right.bind (run row27034Orientation.signs 49 0x321032b621b66120b21021b6b143b310b210b143b16261b02130b310b210321032b6b143b16261b02130b310b210321032b6b143b16261b02130b3103210b1622130321032b661b02130b21032b6b143b310b210b143b120b3106310b260b1606120) = box27034_3_gram433_run32 :=
  run_from_eq row27034Orientation.signs 32 17 0x321032b621b66120b21021b6b143b310b210b143b16261b02130b310b210321032b6b143b16261b02130b310b210321032b6b143b16261b02130b3103210b1622130321032b661b02130b21032b6b143b310b210b143b120b3106310b260b1606120 box27034_3_gram433_run0_eq (box27034_3_gram433_run32_eq)

def box27034_3_gram433 : Tree 12 := .close 49 0x321032b621b66120b21021b6b143b310b210b143b16261b02130b310b210321032b6b143b16261b02130b310b210321032b6b143b16261b02130b3103210b1622130321032b661b02130b21032b6b143b310b210b143b120b3106310b260b1606120
private theorem box27034_3_gram433_checked : box27034_3_gram433.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram425_right = true :=
  Tree.checkToFrom_close_eq box27034_3_gram433_run (by decide +kernel)

def box27034_3_gram425 : Tree 12 := .split 1 0xb430 0 6 (158156286363844) box27034_3_gram426 box27034_3_gram433
private theorem box27034_3_gram425_checked : box27034_3_gram425.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram399_right = true :=
  Tree.checkToFrom_split_eq box27034_3_gram425_run box27034_3_gram425_left_eq box27034_3_gram425_right_eq box27034_3_gram426_checked box27034_3_gram433_checked

def box27034_3_gram399 : Tree 12 := .split 1 0x6394 0 11 (157668142971433) box27034_3_gram400 box27034_3_gram425
private theorem box27034_3_gram399_checked : box27034_3_gram399.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram398_left = true :=
  Tree.checkToFrom_split_eq box27034_3_gram399_run box27034_3_gram399_left_eq box27034_3_gram399_right_eq box27034_3_gram400_checked box27034_3_gram425_checked

private theorem box27034_3_gram434_run : box27034_3_gram398_right.bind (run row27034Orientation.signs 0 0x0) = box27034_3_gram398_right :=
  run_from_zero row27034Orientation.signs 0 box27034_3_gram398_right

private def box27034_3_gram434_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram398_right 0 0 0 11 (157668142971433) false).map Grid.toRows)
private def box27034_3_gram434_left : Option (Grid 12) := box27034_3_gram434_leftRows.map Grid.ofRows
private theorem box27034_3_gram434_left_eq : splitChild? row27034Orientation.signs box27034_3_gram398_right 0 0 0 11 (157668142971433) false = box27034_3_gram434_left := by decide +kernel

private def box27034_3_gram434_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram398_right 0 0 0 11 (157668142971433) true).map Grid.toRows)
private def box27034_3_gram434_right : Option (Grid 12) := box27034_3_gram434_rightRows.map Grid.ofRows
private theorem box27034_3_gram434_right_eq : splitChild? row27034Orientation.signs box27034_3_gram398_right 0 0 0 11 (157668142971433) true = box27034_3_gram434_right := by decide +kernel

private def box27034_3_gram435_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram434_left.bind (run row27034Orientation.signs 1 0xb430))).map Grid.toRows)
private def box27034_3_gram435_run0 : Option (Grid 12) := box27034_3_gram435_run0Rows.map Grid.ofRows
private theorem box27034_3_gram435_run0_eq : (box27034_3_gram434_left.bind (run row27034Orientation.signs 1 0xb430)) = box27034_3_gram435_run0 := by decide +kernel

private theorem box27034_3_gram435_run : box27034_3_gram434_left.bind (run row27034Orientation.signs 1 0xb430) = box27034_3_gram435_run0 :=
  box27034_3_gram435_run0_eq

private def box27034_3_gram435_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram435_run0 0 0 0 6 (158156286363844) false).map Grid.toRows)
private def box27034_3_gram435_left : Option (Grid 12) := box27034_3_gram435_leftRows.map Grid.ofRows
private theorem box27034_3_gram435_left_eq : splitChild? row27034Orientation.signs box27034_3_gram435_run0 0 0 0 6 (158156286363844) false = box27034_3_gram435_left := by decide +kernel

private def box27034_3_gram435_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram435_run0 0 0 0 6 (158156286363844) true).map Grid.toRows)
private def box27034_3_gram435_right : Option (Grid 12) := box27034_3_gram435_rightRows.map Grid.ofRows
private theorem box27034_3_gram435_right_eq : splitChild? row27034Orientation.signs box27034_3_gram435_run0 0 0 0 6 (158156286363844) true = box27034_3_gram435_right := by decide +kernel

private def box27034_3_gram436_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram435_left.bind (run row27034Orientation.signs 3 0x421021b0b260))).map Grid.toRows)
private def box27034_3_gram436_run0 : Option (Grid 12) := box27034_3_gram436_run0Rows.map Grid.ofRows
private theorem box27034_3_gram436_run0_eq : (box27034_3_gram435_left.bind (run row27034Orientation.signs 3 0x421021b0b260)) = box27034_3_gram436_run0 := by decide +kernel

private theorem box27034_3_gram436_run : box27034_3_gram435_left.bind (run row27034Orientation.signs 3 0x421021b0b260) = box27034_3_gram436_run0 :=
  box27034_3_gram436_run0_eq

private def box27034_3_gram436_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram436_run0 0 0 4 6 (-63937605559043) false).map Grid.toRows)
private def box27034_3_gram436_left : Option (Grid 12) := box27034_3_gram436_leftRows.map Grid.ofRows
private theorem box27034_3_gram436_left_eq : splitChild? row27034Orientation.signs box27034_3_gram436_run0 0 0 4 6 (-63937605559043) false = box27034_3_gram436_left := by decide +kernel

private def box27034_3_gram436_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram436_run0 0 0 4 6 (-63937605559043) true).map Grid.toRows)
private def box27034_3_gram436_right : Option (Grid 12) := box27034_3_gram436_rightRows.map Grid.ofRows
private theorem box27034_3_gram436_right_eq : splitChild? row27034Orientation.signs box27034_3_gram436_run0 0 0 4 6 (-63937605559043) true = box27034_3_gram436_right := by decide +kernel

private def box27034_3_gram437_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram436_left.bind (run row27034Orientation.signs 1 0x6340))).map Grid.toRows)
private def box27034_3_gram437_run0 : Option (Grid 12) := box27034_3_gram437_run0Rows.map Grid.ofRows
private theorem box27034_3_gram437_run0_eq : (box27034_3_gram436_left.bind (run row27034Orientation.signs 1 0x6340)) = box27034_3_gram437_run0 := by decide +kernel

private theorem box27034_3_gram437_run : box27034_3_gram436_left.bind (run row27034Orientation.signs 1 0x6340) = box27034_3_gram437_run0 :=
  box27034_3_gram437_run0_eq

private def box27034_3_gram437_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram437_run0 0 0 0 11 (133869401074027) false).map Grid.toRows)
private def box27034_3_gram437_left : Option (Grid 12) := box27034_3_gram437_leftRows.map Grid.ofRows
private theorem box27034_3_gram437_left_eq : splitChild? row27034Orientation.signs box27034_3_gram437_run0 0 0 0 11 (133869401074027) false = box27034_3_gram437_left := by decide +kernel

private def box27034_3_gram437_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram437_run0 0 0 0 11 (133869401074027) true).map Grid.toRows)
private def box27034_3_gram437_right : Option (Grid 12) := box27034_3_gram437_rightRows.map Grid.ofRows
private theorem box27034_3_gram437_right_eq : splitChild? row27034Orientation.signs box27034_3_gram437_run0 0 0 0 11 (133869401074027) true = box27034_3_gram437_right := by decide +kernel

private def box27034_3_gram438_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram437_left.bind (run row27034Orientation.signs 19 0x4032326163413241423161b021b03240b1406320b1204210321042b621b0b460b260b430b130))).map Grid.toRows)
private def box27034_3_gram438_run0 : Option (Grid 12) := box27034_3_gram438_run0Rows.map Grid.ofRows
private theorem box27034_3_gram438_run0_eq : (box27034_3_gram437_left.bind (run row27034Orientation.signs 19 0x4032326163413241423161b021b03240b1406320b1204210321042b621b0b460b260b430b130)) = box27034_3_gram438_run0 := by decide +kernel

private theorem box27034_3_gram438_run : box27034_3_gram437_left.bind (run row27034Orientation.signs 19 0x4032326163413241423161b021b03240b1406320b1204210321042b621b0b460b260b430b130) = box27034_3_gram438_run0 :=
  box27034_3_gram438_run0_eq

def box27034_3_gram438 : Tree 12 := .close 19 0x4032326163413241423161b021b03240b1406320b1204210321042b621b0b460b260b430b130
private theorem box27034_3_gram438_checked : box27034_3_gram438.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram437_left = true :=
  Tree.checkToFrom_close_eq box27034_3_gram438_run (by decide +kernel)

private def box27034_3_gram439_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram437_right.bind (run row27034Orientation.signs 17 0x603232616341324161b021b0b1406320b120b210321042b6b14321b0b460b260b310))).map Grid.toRows)
private def box27034_3_gram439_run0 : Option (Grid 12) := box27034_3_gram439_run0Rows.map Grid.ofRows
private theorem box27034_3_gram439_run0_eq : (box27034_3_gram437_right.bind (run row27034Orientation.signs 17 0x603232616341324161b021b0b1406320b120b210321042b6b14321b0b460b260b310)) = box27034_3_gram439_run0 := by decide +kernel

private theorem box27034_3_gram439_run : box27034_3_gram437_right.bind (run row27034Orientation.signs 17 0x603232616341324161b021b0b1406320b120b210321042b6b14321b0b460b260b310) = box27034_3_gram439_run0 :=
  box27034_3_gram439_run0_eq

def box27034_3_gram439 : Tree 12 := .close 17 0x603232616341324161b021b0b1406320b120b210321042b6b14321b0b460b260b310
private theorem box27034_3_gram439_checked : box27034_3_gram439.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram437_right = true :=
  Tree.checkToFrom_close_eq box27034_3_gram439_run (by decide +kernel)

def box27034_3_gram437 : Tree 12 := .split 1 0x6340 0 11 (133869401074027) box27034_3_gram438 box27034_3_gram439
private theorem box27034_3_gram437_checked : box27034_3_gram437.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram436_left = true :=
  Tree.checkToFrom_split_eq box27034_3_gram437_run box27034_3_gram437_left_eq box27034_3_gram437_right_eq box27034_3_gram438_checked box27034_3_gram439_checked

private def box27034_3_gram440_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram436_right.bind (run row27034Orientation.signs 8 0x3241423121b042603240b14042b6b460))).map Grid.toRows)
private def box27034_3_gram440_run0 : Option (Grid 12) := box27034_3_gram440_run0Rows.map Grid.ofRows
private theorem box27034_3_gram440_run0_eq : (box27034_3_gram436_right.bind (run row27034Orientation.signs 8 0x3241423121b042603240b14042b6b460)) = box27034_3_gram440_run0 := by decide +kernel

private theorem box27034_3_gram440_run : box27034_3_gram436_right.bind (run row27034Orientation.signs 8 0x3241423121b042603240b14042b6b460) = box27034_3_gram440_run0 :=
  box27034_3_gram440_run0_eq

def box27034_3_gram440 : Tree 12 := .close 8 0x3241423121b042603240b14042b6b460
private theorem box27034_3_gram440_checked : box27034_3_gram440.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram436_right = true :=
  Tree.checkToFrom_close_eq box27034_3_gram440_run (by decide +kernel)

def box27034_3_gram436 : Tree 12 := .split 3 0x421021b0b260 4 6 (-63937605559043) box27034_3_gram437 box27034_3_gram440
private theorem box27034_3_gram436_checked : box27034_3_gram436.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram435_left = true :=
  Tree.checkToFrom_split_eq box27034_3_gram436_run box27034_3_gram436_left_eq box27034_3_gram436_right_eq box27034_3_gram437_checked box27034_3_gram440_checked

private def box27034_3_gram441_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram435_right.bind (run row27034Orientation.signs 5 0x421021b0b120b2606120))).map Grid.toRows)
private def box27034_3_gram441_run0 : Option (Grid 12) := box27034_3_gram441_run0Rows.map Grid.ofRows
private theorem box27034_3_gram441_run0_eq : (box27034_3_gram435_right.bind (run row27034Orientation.signs 5 0x421021b0b120b2606120)) = box27034_3_gram441_run0 := by decide +kernel

private theorem box27034_3_gram441_run : box27034_3_gram435_right.bind (run row27034Orientation.signs 5 0x421021b0b120b2606120) = box27034_3_gram441_run0 :=
  box27034_3_gram441_run0_eq

private def box27034_3_gram441_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram441_run0 0 0 4 6 (-63937605559043) false).map Grid.toRows)
private def box27034_3_gram441_left : Option (Grid 12) := box27034_3_gram441_leftRows.map Grid.ofRows
private theorem box27034_3_gram441_left_eq : splitChild? row27034Orientation.signs box27034_3_gram441_run0 0 0 4 6 (-63937605559043) false = box27034_3_gram441_left := by decide +kernel

private def box27034_3_gram441_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram441_run0 0 0 4 6 (-63937605559043) true).map Grid.toRows)
private def box27034_3_gram441_right : Option (Grid 12) := box27034_3_gram441_rightRows.map Grid.ofRows
private theorem box27034_3_gram441_right_eq : splitChild? row27034Orientation.signs box27034_3_gram441_run0 0 0 4 6 (-63937605559043) true = box27034_3_gram441_right := by decide +kernel

private def box27034_3_gram442_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram441_left.bind (run row27034Orientation.signs 2 0x93646340))).map Grid.toRows)
private def box27034_3_gram442_run0 : Option (Grid 12) := box27034_3_gram442_run0Rows.map Grid.ofRows
private theorem box27034_3_gram442_run0_eq : (box27034_3_gram441_left.bind (run row27034Orientation.signs 2 0x93646340)) = box27034_3_gram442_run0 := by decide +kernel

private theorem box27034_3_gram442_run : box27034_3_gram441_left.bind (run row27034Orientation.signs 2 0x93646340) = box27034_3_gram442_run0 :=
  box27034_3_gram442_run0_eq

private def box27034_3_gram442_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram442_run0 0 0 0 11 (133869401074027) false).map Grid.toRows)
private def box27034_3_gram442_left : Option (Grid 12) := box27034_3_gram442_leftRows.map Grid.ofRows
private theorem box27034_3_gram442_left_eq : splitChild? row27034Orientation.signs box27034_3_gram442_run0 0 0 0 11 (133869401074027) false = box27034_3_gram442_left := by decide +kernel

private def box27034_3_gram442_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram442_run0 0 0 0 11 (133869401074027) true).map Grid.toRows)
private def box27034_3_gram442_right : Option (Grid 12) := box27034_3_gram442_rightRows.map Grid.ofRows
private theorem box27034_3_gram442_right_eq : splitChild? row27034Orientation.signs box27034_3_gram442_run0 0 0 0 11 (133869401074027) true = box27034_3_gram442_right := by decide +kernel

private def box27034_3_gram443_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram442_left.bind (run row27034Orientation.signs 5 0x4231321061b021b0b130))).map Grid.toRows)
private def box27034_3_gram443_run0 : Option (Grid 12) := box27034_3_gram443_run0Rows.map Grid.ofRows
private theorem box27034_3_gram443_run0_eq : (box27034_3_gram442_left.bind (run row27034Orientation.signs 5 0x4231321061b021b0b130)) = box27034_3_gram443_run0 := by decide +kernel

private theorem box27034_3_gram443_run : box27034_3_gram442_left.bind (run row27034Orientation.signs 5 0x4231321061b021b0b130) = box27034_3_gram443_run0 :=
  box27034_3_gram443_run0_eq

private def box27034_3_gram443_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram443_run0 0 0 0 6 (181710956565044) false).map Grid.toRows)
private def box27034_3_gram443_left : Option (Grid 12) := box27034_3_gram443_leftRows.map Grid.ofRows
private theorem box27034_3_gram443_left_eq : splitChild? row27034Orientation.signs box27034_3_gram443_run0 0 0 0 6 (181710956565044) false = box27034_3_gram443_left := by decide +kernel

private def box27034_3_gram443_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram443_run0 0 0 0 6 (181710956565044) true).map Grid.toRows)
private def box27034_3_gram443_right : Option (Grid 12) := box27034_3_gram443_rightRows.map Grid.ofRows
private theorem box27034_3_gram443_right_eq : splitChild? row27034Orientation.signs box27034_3_gram443_run0 0 0 0 6 (181710956565044) true = box27034_3_gram443_right := by decide +kernel

private def box27034_3_gram444_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram443_left.bind (run row27034Orientation.signs 12 0x6420429692b3b963b32121b0b2604260b160634061406310))).map Grid.toRows)
private def box27034_3_gram444_run0 : Option (Grid 12) := box27034_3_gram444_run0Rows.map Grid.ofRows
private theorem box27034_3_gram444_run0_eq : (box27034_3_gram443_left.bind (run row27034Orientation.signs 12 0x6420429692b3b963b32121b0b2604260b160634061406310)) = box27034_3_gram444_run0 := by decide +kernel

private theorem box27034_3_gram444_run : box27034_3_gram443_left.bind (run row27034Orientation.signs 12 0x6420429692b3b963b32121b0b2604260b160634061406310) = box27034_3_gram444_run0 :=
  box27034_3_gram444_run0_eq

def box27034_3_gram444 : Tree 12 := .close 12 0x6420429692b3b963b32121b0b2604260b160634061406310
private theorem box27034_3_gram444_checked : box27034_3_gram444.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram443_left = true :=
  Tree.checkToFrom_close_eq box27034_3_gram444_run (by decide +kernel)

private def box27034_3_gram445_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram443_right.bind (run row27034Orientation.signs 18 0x6420429692b3b96342b0b4606340b410b31063103210936421b0b260b160634061406120))).map Grid.toRows)
private def box27034_3_gram445_run0 : Option (Grid 12) := box27034_3_gram445_run0Rows.map Grid.ofRows
private theorem box27034_3_gram445_run0_eq : (box27034_3_gram443_right.bind (run row27034Orientation.signs 18 0x6420429692b3b96342b0b4606340b410b31063103210936421b0b260b160634061406120)) = box27034_3_gram445_run0 := by decide +kernel

private theorem box27034_3_gram445_run : box27034_3_gram443_right.bind (run row27034Orientation.signs 18 0x6420429692b3b96342b0b4606340b410b31063103210936421b0b260b160634061406120) = box27034_3_gram445_run0 :=
  box27034_3_gram445_run0_eq

def box27034_3_gram445 : Tree 12 := .close 18 0x6420429692b3b96342b0b4606340b410b31063103210936421b0b260b160634061406120
private theorem box27034_3_gram445_checked : box27034_3_gram445.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram443_right = true :=
  Tree.checkToFrom_close_eq box27034_3_gram445_run (by decide +kernel)

def box27034_3_gram443 : Tree 12 := .split 5 0x4231321061b021b0b130 0 6 (181710956565044) box27034_3_gram444 box27034_3_gram445
private theorem box27034_3_gram443_checked : box27034_3_gram443.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram442_left = true :=
  Tree.checkToFrom_split_eq box27034_3_gram443_run box27034_3_gram443_left_eq box27034_3_gram443_right_eq box27034_3_gram444_checked box27034_3_gram445_checked

private def box27034_3_gram446_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram442_right.bind (run row27034Orientation.signs 2 0xb430b310))).map Grid.toRows)
private def box27034_3_gram446_run0 : Option (Grid 12) := box27034_3_gram446_run0Rows.map Grid.ofRows
private theorem box27034_3_gram446_run0_eq : (box27034_3_gram442_right.bind (run row27034Orientation.signs 2 0xb430b310)) = box27034_3_gram446_run0 := by decide +kernel

private theorem box27034_3_gram446_run : box27034_3_gram442_right.bind (run row27034Orientation.signs 2 0xb430b310) = box27034_3_gram446_run0 :=
  box27034_3_gram446_run0_eq

private def box27034_3_gram446_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram446_run0 0 0 0 6 (181710956565044) false).map Grid.toRows)
private def box27034_3_gram446_left : Option (Grid 12) := box27034_3_gram446_leftRows.map Grid.ofRows
private theorem box27034_3_gram446_left_eq : splitChild? row27034Orientation.signs box27034_3_gram446_run0 0 0 0 6 (181710956565044) false = box27034_3_gram446_left := by decide +kernel

private def box27034_3_gram446_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram446_run0 0 0 0 6 (181710956565044) true).map Grid.toRows)
private def box27034_3_gram446_right : Option (Grid 12) := box27034_3_gram446_rightRows.map Grid.ofRows
private theorem box27034_3_gram446_right_eq : splitChild? row27034Orientation.signs box27034_3_gram446_run0 0 0 0 6 (181710956565044) true = box27034_3_gram446_right := by decide +kernel

private def box27034_3_gram447_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram446_left.bind (run row27034Orientation.signs 4 0x41b0b460b1606140))).map Grid.toRows)
private def box27034_3_gram447_run0 : Option (Grid 12) := box27034_3_gram447_run0Rows.map Grid.ofRows
private theorem box27034_3_gram447_run0_eq : (box27034_3_gram446_left.bind (run row27034Orientation.signs 4 0x41b0b460b1606140)) = box27034_3_gram447_run0 := by decide +kernel

private theorem box27034_3_gram447_run : box27034_3_gram446_left.bind (run row27034Orientation.signs 4 0x41b0b460b1606140) = box27034_3_gram447_run0 :=
  box27034_3_gram447_run0_eq

def box27034_3_gram447 : Tree 12 := .close 4 0x41b0b460b1606140
private theorem box27034_3_gram447_checked : box27034_3_gram447.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram446_left = true :=
  Tree.checkToFrom_close_eq box27034_3_gram447_run (by decide +kernel)

private def box27034_3_gram448_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram446_right.bind (run row27034Orientation.signs 8 0xb460b430b410b064b431b16061406120))).map Grid.toRows)
private def box27034_3_gram448_run0 : Option (Grid 12) := box27034_3_gram448_run0Rows.map Grid.ofRows
private theorem box27034_3_gram448_run0_eq : (box27034_3_gram446_right.bind (run row27034Orientation.signs 8 0xb460b430b410b064b431b16061406120)) = box27034_3_gram448_run0 := by decide +kernel

private theorem box27034_3_gram448_run : box27034_3_gram446_right.bind (run row27034Orientation.signs 8 0xb460b430b410b064b431b16061406120) = box27034_3_gram448_run0 :=
  box27034_3_gram448_run0_eq

def box27034_3_gram448 : Tree 12 := .close 8 0xb460b430b410b064b431b16061406120
private theorem box27034_3_gram448_checked : box27034_3_gram448.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram446_right = true :=
  Tree.checkToFrom_close_eq box27034_3_gram448_run (by decide +kernel)

def box27034_3_gram446 : Tree 12 := .split 2 0xb430b310 0 6 (181710956565044) box27034_3_gram447 box27034_3_gram448
private theorem box27034_3_gram446_checked : box27034_3_gram446.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram442_right = true :=
  Tree.checkToFrom_split_eq box27034_3_gram446_run box27034_3_gram446_left_eq box27034_3_gram446_right_eq box27034_3_gram447_checked box27034_3_gram448_checked

def box27034_3_gram442 : Tree 12 := .split 2 0x93646340 0 11 (133869401074027) box27034_3_gram443 box27034_3_gram446
private theorem box27034_3_gram442_checked : box27034_3_gram442.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram441_left = true :=
  Tree.checkToFrom_split_eq box27034_3_gram442_run box27034_3_gram442_left_eq box27034_3_gram442_right_eq box27034_3_gram443_checked box27034_3_gram446_checked

private def box27034_3_gram449_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram441_right.bind (run row27034Orientation.signs 8 0x423121b042603240b140214042b6b460))).map Grid.toRows)
private def box27034_3_gram449_run0 : Option (Grid 12) := box27034_3_gram449_run0Rows.map Grid.ofRows
private theorem box27034_3_gram449_run0_eq : (box27034_3_gram441_right.bind (run row27034Orientation.signs 8 0x423121b042603240b140214042b6b460)) = box27034_3_gram449_run0 := by decide +kernel

private theorem box27034_3_gram449_run : box27034_3_gram441_right.bind (run row27034Orientation.signs 8 0x423121b042603240b140214042b6b460) = box27034_3_gram449_run0 :=
  box27034_3_gram449_run0_eq

def box27034_3_gram449 : Tree 12 := .close 8 0x423121b042603240b140214042b6b460
private theorem box27034_3_gram449_checked : box27034_3_gram449.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram441_right = true :=
  Tree.checkToFrom_close_eq box27034_3_gram449_run (by decide +kernel)

def box27034_3_gram441 : Tree 12 := .split 5 0x421021b0b120b2606120 4 6 (-63937605559043) box27034_3_gram442 box27034_3_gram449
private theorem box27034_3_gram441_checked : box27034_3_gram441.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram435_right = true :=
  Tree.checkToFrom_split_eq box27034_3_gram441_run box27034_3_gram441_left_eq box27034_3_gram441_right_eq box27034_3_gram442_checked box27034_3_gram449_checked

def box27034_3_gram435 : Tree 12 := .split 1 0xb430 0 6 (158156286363844) box27034_3_gram436 box27034_3_gram441
private theorem box27034_3_gram435_checked : box27034_3_gram435.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram434_left = true :=
  Tree.checkToFrom_split_eq box27034_3_gram435_run box27034_3_gram435_left_eq box27034_3_gram435_right_eq box27034_3_gram436_checked box27034_3_gram441_checked

private def box27034_3_gram450_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram434_right.bind (run row27034Orientation.signs 1 0xb430))).map Grid.toRows)
private def box27034_3_gram450_run0 : Option (Grid 12) := box27034_3_gram450_run0Rows.map Grid.ofRows
private theorem box27034_3_gram450_run0_eq : (box27034_3_gram434_right.bind (run row27034Orientation.signs 1 0xb430)) = box27034_3_gram450_run0 := by decide +kernel

private theorem box27034_3_gram450_run : box27034_3_gram434_right.bind (run row27034Orientation.signs 1 0xb430) = box27034_3_gram450_run0 :=
  box27034_3_gram450_run0_eq

private def box27034_3_gram450_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram450_run0 0 0 0 6 (158156286363844) false).map Grid.toRows)
private def box27034_3_gram450_left : Option (Grid 12) := box27034_3_gram450_leftRows.map Grid.ofRows
private theorem box27034_3_gram450_left_eq : splitChild? row27034Orientation.signs box27034_3_gram450_run0 0 0 0 6 (158156286363844) false = box27034_3_gram450_left := by decide +kernel

private def box27034_3_gram450_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram450_run0 0 0 0 6 (158156286363844) true).map Grid.toRows)
private def box27034_3_gram450_right : Option (Grid 12) := box27034_3_gram450_rightRows.map Grid.ofRows
private theorem box27034_3_gram450_right_eq : splitChild? row27034Orientation.signs box27034_3_gram450_run0 0 0 0 6 (158156286363844) true = box27034_3_gram450_right := by decide +kernel

private def box27034_3_gram451_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram450_left.bind (run row27034Orientation.signs 7 0x61b0b210b143b310b120b2606320))).map Grid.toRows)
private def box27034_3_gram451_run0 : Option (Grid 12) := box27034_3_gram451_run0Rows.map Grid.ofRows
private theorem box27034_3_gram451_run0_eq : (box27034_3_gram450_left.bind (run row27034Orientation.signs 7 0x61b0b210b143b310b120b2606320)) = box27034_3_gram451_run0 := by decide +kernel

private theorem box27034_3_gram451_run : box27034_3_gram450_left.bind (run row27034Orientation.signs 7 0x61b0b210b143b310b120b2606320) = box27034_3_gram451_run0 :=
  box27034_3_gram451_run0_eq

private def box27034_3_gram451_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram451_run0 0 0 4 6 (-63937605559043) false).map Grid.toRows)
private def box27034_3_gram451_left : Option (Grid 12) := box27034_3_gram451_leftRows.map Grid.ofRows
private theorem box27034_3_gram451_left_eq : splitChild? row27034Orientation.signs box27034_3_gram451_run0 0 0 4 6 (-63937605559043) false = box27034_3_gram451_left := by decide +kernel

private def box27034_3_gram451_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram451_run0 0 0 4 6 (-63937605559043) true).map Grid.toRows)
private def box27034_3_gram451_right : Option (Grid 12) := box27034_3_gram451_rightRows.map Grid.ofRows
private theorem box27034_3_gram451_right_eq : splitChild? row27034Orientation.signs box27034_3_gram451_run0 0 0 4 6 (-63937605559043) true = box27034_3_gram451_right := by decide +kernel

private def box27034_3_gram452_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram451_left.bind (run row27034Orientation.signs 5 0x423132402140426042b6))).map Grid.toRows)
private def box27034_3_gram452_run0 : Option (Grid 12) := box27034_3_gram452_run0Rows.map Grid.ofRows
private theorem box27034_3_gram452_run0_eq : (box27034_3_gram451_left.bind (run row27034Orientation.signs 5 0x423132402140426042b6)) = box27034_3_gram452_run0 := by decide +kernel

private theorem box27034_3_gram452_run : box27034_3_gram451_left.bind (run row27034Orientation.signs 5 0x423132402140426042b6) = box27034_3_gram452_run0 :=
  box27034_3_gram452_run0_eq

def box27034_3_gram452 : Tree 12 := .close 5 0x423132402140426042b6
private theorem box27034_3_gram452_checked : box27034_3_gram452.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram451_left = true :=
  Tree.checkToFrom_close_eq box27034_3_gram452_run (by decide +kernel)

private def box27034_3_gram453_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram451_right.bind (run row27034Orientation.signs 11 0x6143634161b06340631063b4b463b1436143b4606340))).map Grid.toRows)
private def box27034_3_gram453_run0 : Option (Grid 12) := box27034_3_gram453_run0Rows.map Grid.ofRows
private theorem box27034_3_gram453_run0_eq : (box27034_3_gram451_right.bind (run row27034Orientation.signs 11 0x6143634161b06340631063b4b463b1436143b4606340)) = box27034_3_gram453_run0 := by decide +kernel

private theorem box27034_3_gram453_run : box27034_3_gram451_right.bind (run row27034Orientation.signs 11 0x6143634161b06340631063b4b463b1436143b4606340) = box27034_3_gram453_run0 :=
  box27034_3_gram453_run0_eq

def box27034_3_gram453 : Tree 12 := .close 11 0x6143634161b06340631063b4b463b1436143b4606340
private theorem box27034_3_gram453_checked : box27034_3_gram453.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram451_right = true :=
  Tree.checkToFrom_close_eq box27034_3_gram453_run (by decide +kernel)

def box27034_3_gram451 : Tree 12 := .split 7 0x61b0b210b143b310b120b2606320 4 6 (-63937605559043) box27034_3_gram452 box27034_3_gram453
private theorem box27034_3_gram451_checked : box27034_3_gram451.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram450_left = true :=
  Tree.checkToFrom_split_eq box27034_3_gram451_run box27034_3_gram451_left_eq box27034_3_gram451_right_eq box27034_3_gram452_checked box27034_3_gram453_checked

private def box27034_3_gram454_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram450_right.bind (run row27034Orientation.signs 24 0x43214260214042302130321042b6324021406420b210421042b6b14321b0b410b310b210b143b120b310b260b1606120))).map Grid.toRows)
private def box27034_3_gram454_run0 : Option (Grid 12) := box27034_3_gram454_run0Rows.map Grid.ofRows
private theorem box27034_3_gram454_run0_eq : (box27034_3_gram450_right.bind (run row27034Orientation.signs 24 0x43214260214042302130321042b6324021406420b210421042b6b14321b0b410b310b210b143b120b310b260b1606120)) = box27034_3_gram454_run0 := by decide +kernel

private theorem box27034_3_gram454_run : box27034_3_gram450_right.bind (run row27034Orientation.signs 24 0x43214260214042302130321042b6324021406420b210421042b6b14321b0b410b310b210b143b120b310b260b1606120) = box27034_3_gram454_run0 :=
  box27034_3_gram454_run0_eq

def box27034_3_gram454 : Tree 12 := .close 24 0x43214260214042302130321042b6324021406420b210421042b6b14321b0b410b310b210b143b120b310b260b1606120
private theorem box27034_3_gram454_checked : box27034_3_gram454.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram450_right = true :=
  Tree.checkToFrom_close_eq box27034_3_gram454_run (by decide +kernel)

def box27034_3_gram450 : Tree 12 := .split 1 0xb430 0 6 (158156286363844) box27034_3_gram451 box27034_3_gram454
private theorem box27034_3_gram450_checked : box27034_3_gram450.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram434_right = true :=
  Tree.checkToFrom_split_eq box27034_3_gram450_run box27034_3_gram450_left_eq box27034_3_gram450_right_eq box27034_3_gram451_checked box27034_3_gram454_checked

def box27034_3_gram434 : Tree 12 := .split 0 0x0 0 11 (157668142971433) box27034_3_gram435 box27034_3_gram450
private theorem box27034_3_gram434_checked : box27034_3_gram434.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram398_right = true :=
  Tree.checkToFrom_split_eq box27034_3_gram434_run box27034_3_gram434_left_eq box27034_3_gram434_right_eq box27034_3_gram435_checked box27034_3_gram450_checked

def box27034_3_gram398 : Tree 12 := .split 1 0x6120 4 6 (-111046945961444) box27034_3_gram399 box27034_3_gram434
theorem box27034_3_gram398_checked : box27034_3_gram398.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram318_right = true :=
  Tree.checkToFrom_split_eq box27034_3_gram398_run box27034_3_gram398_left_eq box27034_3_gram398_right_eq box27034_3_gram399_checked box27034_3_gram434_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
