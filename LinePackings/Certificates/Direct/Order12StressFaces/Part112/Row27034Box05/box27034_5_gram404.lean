module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box05.Bounds

/-! # Gram checks for row 27034 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27034_5_gram404_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram330_right.bind (run row27034Orientation.signs 1 0x6120))).map Grid.toRows)
private def box27034_5_gram404_run0 : Option (Grid 12) := box27034_5_gram404_run0Rows.map Grid.ofRows
private theorem box27034_5_gram404_run0_eq : (box27034_5_gram330_right.bind (run row27034Orientation.signs 1 0x6120)) = box27034_5_gram404_run0 := by decide +kernel

private theorem box27034_5_gram404_run : box27034_5_gram330_right.bind (run row27034Orientation.signs 1 0x6120) = box27034_5_gram404_run0 :=
  box27034_5_gram404_run0_eq

private def box27034_5_gram404_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram404_run0 0 0 4 6 (-112494026408898) false).map Grid.toRows)
private def box27034_5_gram404_left : Option (Grid 12) := box27034_5_gram404_leftRows.map Grid.ofRows
private theorem box27034_5_gram404_left_eq : splitChild? row27034Orientation.signs box27034_5_gram404_run0 0 0 4 6 (-112494026408898) false = box27034_5_gram404_left := by decide +kernel

private def box27034_5_gram404_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram404_run0 0 0 4 6 (-112494026408898) true).map Grid.toRows)
private def box27034_5_gram404_right : Option (Grid 12) := box27034_5_gram404_rightRows.map Grid.ofRows
private theorem box27034_5_gram404_right_eq : splitChild? row27034Orientation.signs box27034_5_gram404_run0 0 0 4 6 (-112494026408898) true = box27034_5_gram404_right := by decide +kernel

private def box27034_5_gram405_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram404_left.bind (run row27034Orientation.signs 1 0x6394))).map Grid.toRows)
private def box27034_5_gram405_run0 : Option (Grid 12) := box27034_5_gram405_run0Rows.map Grid.ofRows
private theorem box27034_5_gram405_run0_eq : (box27034_5_gram404_left.bind (run row27034Orientation.signs 1 0x6394)) = box27034_5_gram405_run0 := by decide +kernel

private theorem box27034_5_gram405_run : box27034_5_gram404_left.bind (run row27034Orientation.signs 1 0x6394) = box27034_5_gram405_run0 :=
  box27034_5_gram405_run0_eq

private def box27034_5_gram405_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram405_run0 0 0 0 11 (158603368043979) false).map Grid.toRows)
private def box27034_5_gram405_left : Option (Grid 12) := box27034_5_gram405_leftRows.map Grid.ofRows
private theorem box27034_5_gram405_left_eq : splitChild? row27034Orientation.signs box27034_5_gram405_run0 0 0 0 11 (158603368043979) false = box27034_5_gram405_left := by decide +kernel

private def box27034_5_gram405_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram405_run0 0 0 0 11 (158603368043979) true).map Grid.toRows)
private def box27034_5_gram405_right : Option (Grid 12) := box27034_5_gram405_rightRows.map Grid.ofRows
private theorem box27034_5_gram405_right_eq : splitChild? row27034Orientation.signs box27034_5_gram405_run0 0 0 0 11 (158603368043979) true = box27034_5_gram405_right := by decide +kernel

private theorem box27034_5_gram406_run : box27034_5_gram405_left.bind (run row27034Orientation.signs 0 0x0) = box27034_5_gram405_left :=
  run_from_zero row27034Orientation.signs 0 box27034_5_gram405_left

private def box27034_5_gram406_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram405_left 0 0 0 6 (159249262494504) false).map Grid.toRows)
private def box27034_5_gram406_left : Option (Grid 12) := box27034_5_gram406_leftRows.map Grid.ofRows
private theorem box27034_5_gram406_left_eq : splitChild? row27034Orientation.signs box27034_5_gram405_left 0 0 0 6 (159249262494504) false = box27034_5_gram406_left := by decide +kernel

private def box27034_5_gram406_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram405_left 0 0 0 6 (159249262494504) true).map Grid.toRows)
private def box27034_5_gram406_right : Option (Grid 12) := box27034_5_gram406_rightRows.map Grid.ofRows
private theorem box27034_5_gram406_right_eq : splitChild? row27034Orientation.signs box27034_5_gram405_left 0 0 0 6 (159249262494504) true = box27034_5_gram406_right := by decide +kernel

private theorem box27034_5_gram407_run : box27034_5_gram406_left.bind (run row27034Orientation.signs 0 0x0) = box27034_5_gram406_left :=
  run_from_zero row27034Orientation.signs 0 box27034_5_gram406_left

private def box27034_5_gram407_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram406_left 0 0 4 6 (-159249262494504) false).map Grid.toRows)
private def box27034_5_gram407_left : Option (Grid 12) := box27034_5_gram407_leftRows.map Grid.ofRows
private theorem box27034_5_gram407_left_eq : splitChild? row27034Orientation.signs box27034_5_gram406_left 0 0 4 6 (-159249262494504) false = box27034_5_gram407_left := by decide +kernel

private def box27034_5_gram407_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram406_left 0 0 4 6 (-159249262494504) true).map Grid.toRows)
private def box27034_5_gram407_right : Option (Grid 12) := box27034_5_gram407_rightRows.map Grid.ofRows
private theorem box27034_5_gram407_right_eq : splitChild? row27034Orientation.signs box27034_5_gram406_left 0 0 4 6 (-159249262494504) true = box27034_5_gram407_right := by decide +kernel

private def box27034_5_gram408_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram407_left.bind (run row27034Orientation.signs 4 0x9364b49663946340))).map Grid.toRows)
private def box27034_5_gram408_run0 : Option (Grid 12) := box27034_5_gram408_run0Rows.map Grid.ofRows
private theorem box27034_5_gram408_run0_eq : (box27034_5_gram407_left.bind (run row27034Orientation.signs 4 0x9364b49663946340)) = box27034_5_gram408_run0 := by decide +kernel

private theorem box27034_5_gram408_run : box27034_5_gram407_left.bind (run row27034Orientation.signs 4 0x9364b49663946340) = box27034_5_gram408_run0 :=
  box27034_5_gram408_run0_eq

private def box27034_5_gram408_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram408_run0 0 0 0 11 (134902802775913) false).map Grid.toRows)
private def box27034_5_gram408_left : Option (Grid 12) := box27034_5_gram408_leftRows.map Grid.ofRows
private theorem box27034_5_gram408_left_eq : splitChild? row27034Orientation.signs box27034_5_gram408_run0 0 0 0 11 (134902802775913) false = box27034_5_gram408_left := by decide +kernel

private def box27034_5_gram408_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram408_run0 0 0 0 11 (134902802775913) true).map Grid.toRows)
private def box27034_5_gram408_right : Option (Grid 12) := box27034_5_gram408_rightRows.map Grid.ofRows
private theorem box27034_5_gram408_right_eq : splitChild? row27034Orientation.signs box27034_5_gram408_run0 0 0 0 11 (134902802775913) true = box27034_5_gram408_right := by decide +kernel

private def box27034_5_gram409_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram408_left.bind (run row27034Orientation.signs 5 0x321021b0b260b140b310))).map Grid.toRows)
private def box27034_5_gram409_run0 : Option (Grid 12) := box27034_5_gram409_run0Rows.map Grid.ofRows
private theorem box27034_5_gram409_run0_eq : (box27034_5_gram408_left.bind (run row27034Orientation.signs 5 0x321021b0b260b140b310)) = box27034_5_gram409_run0 := by decide +kernel

private theorem box27034_5_gram409_run : box27034_5_gram408_left.bind (run row27034Orientation.signs 5 0x321021b0b260b140b310) = box27034_5_gram409_run0 :=
  box27034_5_gram409_run0_eq

private def box27034_5_gram409_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram409_run0 0 0 0 6 (135871644451701) false).map Grid.toRows)
private def box27034_5_gram409_left : Option (Grid 12) := box27034_5_gram409_leftRows.map Grid.ofRows
private theorem box27034_5_gram409_left_eq : splitChild? row27034Orientation.signs box27034_5_gram409_run0 0 0 0 6 (135871644451701) false = box27034_5_gram409_left := by decide +kernel

private def box27034_5_gram409_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram409_run0 0 0 0 6 (135871644451701) true).map Grid.toRows)
private def box27034_5_gram409_right : Option (Grid 12) := box27034_5_gram409_rightRows.map Grid.ofRows
private theorem box27034_5_gram409_right_eq : splitChild? row27034Orientation.signs box27034_5_gram409_run0 0 0 0 6 (135871644451701) true = box27034_5_gram409_right := by decide +kernel

private def box27034_5_gram410_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram409_left.bind (run row27034Orientation.signs 25 0x429692b492b3b96363214230213032403210324142312140429692b3b9634231b410b3103210429621b0b1209364b2606340))).map Grid.toRows)
private def box27034_5_gram410_run0 : Option (Grid 12) := box27034_5_gram410_run0Rows.map Grid.ofRows
private theorem box27034_5_gram410_run0_eq : (box27034_5_gram409_left.bind (run row27034Orientation.signs 25 0x429692b492b3b96363214230213032403210324142312140429692b3b9634231b410b3103210429621b0b1209364b2606340)) = box27034_5_gram410_run0 := by decide +kernel

private theorem box27034_5_gram410_run : box27034_5_gram409_left.bind (run row27034Orientation.signs 25 0x429692b492b3b96363214230213032403210324142312140429692b3b9634231b410b3103210429621b0b1209364b2606340) = box27034_5_gram410_run0 :=
  box27034_5_gram410_run0_eq

def box27034_5_gram410 : Tree 12 := .close 25 0x429692b492b3b96363214230213032403210324142312140429692b3b9634231b410b3103210429621b0b1209364b2606340
private theorem box27034_5_gram410_checked : box27034_5_gram410.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram409_left = true :=
  Tree.checkToFrom_close_eq box27034_5_gram410_run (by decide +kernel)

private def box27034_5_gram411_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram409_right.bind (run row27034Orientation.signs 19 0x43213240429692b492b3b9634231b410b31032104296936492b3b96321b0b260b16063406120))).map Grid.toRows)
private def box27034_5_gram411_run0 : Option (Grid 12) := box27034_5_gram411_run0Rows.map Grid.ofRows
private theorem box27034_5_gram411_run0_eq : (box27034_5_gram409_right.bind (run row27034Orientation.signs 19 0x43213240429692b492b3b9634231b410b31032104296936492b3b96321b0b260b16063406120)) = box27034_5_gram411_run0 := by decide +kernel

private theorem box27034_5_gram411_run : box27034_5_gram409_right.bind (run row27034Orientation.signs 19 0x43213240429692b492b3b9634231b410b31032104296936492b3b96321b0b260b16063406120) = box27034_5_gram411_run0 :=
  box27034_5_gram411_run0_eq

def box27034_5_gram411 : Tree 12 := .close 19 0x43213240429692b492b3b9634231b410b31032104296936492b3b96321b0b260b16063406120
private theorem box27034_5_gram411_checked : box27034_5_gram411.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram409_right = true :=
  Tree.checkToFrom_close_eq box27034_5_gram411_run (by decide +kernel)

def box27034_5_gram409 : Tree 12 := .split 5 0x321021b0b260b140b310 0 6 (135871644451701) box27034_5_gram410 box27034_5_gram411
private theorem box27034_5_gram409_checked : box27034_5_gram409.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram408_left = true :=
  Tree.checkToFrom_split_eq box27034_5_gram409_run box27034_5_gram409_left_eq box27034_5_gram409_right_eq box27034_5_gram410_checked box27034_5_gram411_checked

private def box27034_5_gram412_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram408_right.bind (run row27034Orientation.signs 7 0x4296b310321021b0b120b260b140))).map Grid.toRows)
private def box27034_5_gram412_run0 : Option (Grid 12) := box27034_5_gram412_run0Rows.map Grid.ofRows
private theorem box27034_5_gram412_run0_eq : (box27034_5_gram408_right.bind (run row27034Orientation.signs 7 0x4296b310321021b0b120b260b140)) = box27034_5_gram412_run0 := by decide +kernel

private theorem box27034_5_gram412_run : box27034_5_gram408_right.bind (run row27034Orientation.signs 7 0x4296b310321021b0b120b260b140) = box27034_5_gram412_run0 :=
  box27034_5_gram412_run0_eq

private def box27034_5_gram412_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram412_run0 0 0 0 6 (135871644451701) false).map Grid.toRows)
private def box27034_5_gram412_left : Option (Grid 12) := box27034_5_gram412_leftRows.map Grid.ofRows
private theorem box27034_5_gram412_left_eq : splitChild? row27034Orientation.signs box27034_5_gram412_run0 0 0 0 6 (135871644451701) false = box27034_5_gram412_left := by decide +kernel

private def box27034_5_gram412_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram412_run0 0 0 0 6 (135871644451701) true).map Grid.toRows)
private def box27034_5_gram412_right : Option (Grid 12) := box27034_5_gram412_rightRows.map Grid.ofRows
private theorem box27034_5_gram412_right_eq : splitChild? row27034Orientation.signs box27034_5_gram412_run0 0 0 0 6 (135871644451701) true = box27034_5_gram412_right := by decide +kernel

private def box27034_5_gram413_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram412_left.bind (run row27034Orientation.signs 24 0x32403210429692b4b963324142312140b410b310429692b342312140b120b3103210429692b3b963423121b0b260b160))).map Grid.toRows)
private def box27034_5_gram413_run0 : Option (Grid 12) := box27034_5_gram413_run0Rows.map Grid.ofRows
private theorem box27034_5_gram413_run0_eq : (box27034_5_gram412_left.bind (run row27034Orientation.signs 24 0x32403210429692b4b963324142312140b410b310429692b342312140b120b3103210429692b3b963423121b0b260b160)) = box27034_5_gram413_run0 := by decide +kernel

private theorem box27034_5_gram413_run : box27034_5_gram412_left.bind (run row27034Orientation.signs 24 0x32403210429692b4b963324142312140b410b310429692b342312140b120b3103210429692b3b963423121b0b260b160) = box27034_5_gram413_run0 :=
  box27034_5_gram413_run0_eq

def box27034_5_gram413 : Tree 12 := .close 24 0x32403210429692b4b963324142312140b410b310429692b342312140b120b3103210429692b3b963423121b0b260b160
private theorem box27034_5_gram413_checked : box27034_5_gram413.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram412_left = true :=
  Tree.checkToFrom_close_eq box27034_5_gram413_run (by decide +kernel)

private def box27034_5_gram414_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram412_right.bind (run row27034Orientation.signs 18 0x324042303210429692b4324142312140b410429692b3b963423132b0b260b16063406120))).map Grid.toRows)
private def box27034_5_gram414_run0 : Option (Grid 12) := box27034_5_gram414_run0Rows.map Grid.ofRows
private theorem box27034_5_gram414_run0_eq : (box27034_5_gram412_right.bind (run row27034Orientation.signs 18 0x324042303210429692b4324142312140b410429692b3b963423132b0b260b16063406120)) = box27034_5_gram414_run0 := by decide +kernel

private theorem box27034_5_gram414_run : box27034_5_gram412_right.bind (run row27034Orientation.signs 18 0x324042303210429692b4324142312140b410429692b3b963423132b0b260b16063406120) = box27034_5_gram414_run0 :=
  box27034_5_gram414_run0_eq

def box27034_5_gram414 : Tree 12 := .close 18 0x324042303210429692b4324142312140b410429692b3b963423132b0b260b16063406120
private theorem box27034_5_gram414_checked : box27034_5_gram414.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram412_right = true :=
  Tree.checkToFrom_close_eq box27034_5_gram414_run (by decide +kernel)

def box27034_5_gram412 : Tree 12 := .split 7 0x4296b310321021b0b120b260b140 0 6 (135871644451701) box27034_5_gram413 box27034_5_gram414
private theorem box27034_5_gram412_checked : box27034_5_gram412.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram408_right = true :=
  Tree.checkToFrom_split_eq box27034_5_gram412_run box27034_5_gram412_left_eq box27034_5_gram412_right_eq box27034_5_gram413_checked box27034_5_gram414_checked

def box27034_5_gram408 : Tree 12 := .split 4 0x9364b49663946340 0 11 (134902802775913) box27034_5_gram409 box27034_5_gram412
private theorem box27034_5_gram408_checked : box27034_5_gram408.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram407_left = true :=
  Tree.checkToFrom_split_eq box27034_5_gram408_run box27034_5_gram408_left_eq box27034_5_gram408_right_eq box27034_5_gram409_checked box27034_5_gram412_checked

private theorem box27034_5_gram415_run : box27034_5_gram407_right.bind (run row27034Orientation.signs 0 0x0) = box27034_5_gram407_right :=
  run_from_zero row27034Orientation.signs 0 box27034_5_gram407_right

private def box27034_5_gram415_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram407_right 0 0 0 11 (134902802775913) false).map Grid.toRows)
private def box27034_5_gram415_left : Option (Grid 12) := box27034_5_gram415_leftRows.map Grid.ofRows
private theorem box27034_5_gram415_left_eq : splitChild? row27034Orientation.signs box27034_5_gram407_right 0 0 0 11 (134902802775913) false = box27034_5_gram415_left := by decide +kernel

private def box27034_5_gram415_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram407_right 0 0 0 11 (134902802775913) true).map Grid.toRows)
private def box27034_5_gram415_right : Option (Grid 12) := box27034_5_gram415_rightRows.map Grid.ofRows
private theorem box27034_5_gram415_right_eq : splitChild? row27034Orientation.signs box27034_5_gram407_right 0 0 0 11 (134902802775913) true = box27034_5_gram415_right := by decide +kernel

private def box27034_5_gram416_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram415_left.bind (run row27034Orientation.signs 6 0x4231421061b021b0b260b130))).map Grid.toRows)
private def box27034_5_gram416_run0 : Option (Grid 12) := box27034_5_gram416_run0Rows.map Grid.ofRows
private theorem box27034_5_gram416_run0_eq : (box27034_5_gram415_left.bind (run row27034Orientation.signs 6 0x4231421061b021b0b260b130)) = box27034_5_gram416_run0 := by decide +kernel

private theorem box27034_5_gram416_run : box27034_5_gram415_left.bind (run row27034Orientation.signs 6 0x4231421061b021b0b260b130) = box27034_5_gram416_run0 :=
  box27034_5_gram416_run0_eq

private def box27034_5_gram416_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram416_run0 0 0 0 6 (135871644451701) false).map Grid.toRows)
private def box27034_5_gram416_left : Option (Grid 12) := box27034_5_gram416_leftRows.map Grid.ofRows
private theorem box27034_5_gram416_left_eq : splitChild? row27034Orientation.signs box27034_5_gram416_run0 0 0 0 6 (135871644451701) false = box27034_5_gram416_left := by decide +kernel

private def box27034_5_gram416_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram416_run0 0 0 0 6 (135871644451701) true).map Grid.toRows)
private def box27034_5_gram416_right : Option (Grid 12) := box27034_5_gram416_rightRows.map Grid.ofRows
private theorem box27034_5_gram416_right_eq : splitChild? row27034Orientation.signs box27034_5_gram416_run0 0 0 0 6 (135871644451701) true = box27034_5_gram416_right := by decide +kernel

private def box27034_5_gram417_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram416_left.bind (run row27034Orientation.signs 16 0x6420429692b3b9636340b31063103210936461b021b0b2604260b16063406310))).map Grid.toRows)
private def box27034_5_gram417_run0 : Option (Grid 12) := box27034_5_gram417_run0Rows.map Grid.ofRows
private theorem box27034_5_gram417_run0_eq : (box27034_5_gram416_left.bind (run row27034Orientation.signs 16 0x6420429692b3b9636340b31063103210936461b021b0b2604260b16063406310)) = box27034_5_gram417_run0 := by decide +kernel

private theorem box27034_5_gram417_run : box27034_5_gram416_left.bind (run row27034Orientation.signs 16 0x6420429692b3b9636340b31063103210936461b021b0b2604260b16063406310) = box27034_5_gram417_run0 :=
  box27034_5_gram417_run0_eq

def box27034_5_gram417 : Tree 12 := .close 16 0x6420429692b3b9636340b31063103210936461b021b0b2604260b16063406310
private theorem box27034_5_gram417_checked : box27034_5_gram417.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram416_left = true :=
  Tree.checkToFrom_close_eq box27034_5_gram417_run (by decide +kernel)

private def box27034_5_gram418_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram416_right.bind (run row27034Orientation.signs 17 0x6420429692b3b96342b0b4606340b410b310631032109364b260b160634061406120))).map Grid.toRows)
private def box27034_5_gram418_run0 : Option (Grid 12) := box27034_5_gram418_run0Rows.map Grid.ofRows
private theorem box27034_5_gram418_run0_eq : (box27034_5_gram416_right.bind (run row27034Orientation.signs 17 0x6420429692b3b96342b0b4606340b410b310631032109364b260b160634061406120)) = box27034_5_gram418_run0 := by decide +kernel

private theorem box27034_5_gram418_run : box27034_5_gram416_right.bind (run row27034Orientation.signs 17 0x6420429692b3b96342b0b4606340b410b310631032109364b260b160634061406120) = box27034_5_gram418_run0 :=
  box27034_5_gram418_run0_eq

def box27034_5_gram418 : Tree 12 := .close 17 0x6420429692b3b96342b0b4606340b410b310631032109364b260b160634061406120
private theorem box27034_5_gram418_checked : box27034_5_gram418.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram416_right = true :=
  Tree.checkToFrom_close_eq box27034_5_gram418_run (by decide +kernel)

def box27034_5_gram416 : Tree 12 := .split 6 0x4231421061b021b0b260b130 0 6 (135871644451701) box27034_5_gram417 box27034_5_gram418
private theorem box27034_5_gram416_checked : box27034_5_gram416.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram415_left = true :=
  Tree.checkToFrom_split_eq box27034_5_gram416_run box27034_5_gram416_left_eq box27034_5_gram416_right_eq box27034_5_gram417_checked box27034_5_gram418_checked

private def box27034_5_gram419_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram415_right.bind (run row27034Orientation.signs 6 0xb310b12061b0b260b430b130))).map Grid.toRows)
private def box27034_5_gram419_run0 : Option (Grid 12) := box27034_5_gram419_run0Rows.map Grid.ofRows
private theorem box27034_5_gram419_run0_eq : (box27034_5_gram415_right.bind (run row27034Orientation.signs 6 0xb310b12061b0b260b430b130)) = box27034_5_gram419_run0 := by decide +kernel

private theorem box27034_5_gram419_run : box27034_5_gram415_right.bind (run row27034Orientation.signs 6 0xb310b12061b0b260b430b130) = box27034_5_gram419_run0 :=
  box27034_5_gram419_run0_eq

private def box27034_5_gram419_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram419_run0 0 0 0 6 (135871644451701) false).map Grid.toRows)
private def box27034_5_gram419_left : Option (Grid 12) := box27034_5_gram419_leftRows.map Grid.ofRows
private theorem box27034_5_gram419_left_eq : splitChild? row27034Orientation.signs box27034_5_gram419_run0 0 0 0 6 (135871644451701) false = box27034_5_gram419_left := by decide +kernel

private def box27034_5_gram419_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram419_run0 0 0 0 6 (135871644451701) true).map Grid.toRows)
private def box27034_5_gram419_right : Option (Grid 12) := box27034_5_gram419_rightRows.map Grid.ofRows
private theorem box27034_5_gram419_right_eq : splitChild? row27034Orientation.signs box27034_5_gram419_run0 0 0 0 6 (135871644451701) true = box27034_5_gram419_right := by decide +kernel

private def box27034_5_gram420_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram419_left.bind (run row27034Orientation.signs 4 0xb463b46063406310))).map Grid.toRows)
private def box27034_5_gram420_run0 : Option (Grid 12) := box27034_5_gram420_run0Rows.map Grid.ofRows
private theorem box27034_5_gram420_run0_eq : (box27034_5_gram419_left.bind (run row27034Orientation.signs 4 0xb463b46063406310)) = box27034_5_gram420_run0 := by decide +kernel

private theorem box27034_5_gram420_run : box27034_5_gram419_left.bind (run row27034Orientation.signs 4 0xb463b46063406310) = box27034_5_gram420_run0 :=
  box27034_5_gram420_run0_eq

def box27034_5_gram420 : Tree 12 := .close 4 0xb463b46063406310
private theorem box27034_5_gram420_checked : box27034_5_gram420.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram419_left = true :=
  Tree.checkToFrom_close_eq box27034_5_gram420_run (by decide +kernel)

private def box27034_5_gram421_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram419_right.bind (run row27034Orientation.signs 19 0xb294b96492b3b96364b042b0b460b410b3106310321093b4b964b43121b0b260b16061406120))).map Grid.toRows)
private def box27034_5_gram421_run0 : Option (Grid 12) := box27034_5_gram421_run0Rows.map Grid.ofRows
private theorem box27034_5_gram421_run0_eq : (box27034_5_gram419_right.bind (run row27034Orientation.signs 19 0xb294b96492b3b96364b042b0b460b410b3106310321093b4b964b43121b0b260b16061406120)) = box27034_5_gram421_run0 := by decide +kernel

private theorem box27034_5_gram421_run : box27034_5_gram419_right.bind (run row27034Orientation.signs 19 0xb294b96492b3b96364b042b0b460b410b3106310321093b4b964b43121b0b260b16061406120) = box27034_5_gram421_run0 :=
  box27034_5_gram421_run0_eq

def box27034_5_gram421 : Tree 12 := .close 19 0xb294b96492b3b96364b042b0b460b410b3106310321093b4b964b43121b0b260b16061406120
private theorem box27034_5_gram421_checked : box27034_5_gram421.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram419_right = true :=
  Tree.checkToFrom_close_eq box27034_5_gram421_run (by decide +kernel)

def box27034_5_gram419 : Tree 12 := .split 6 0xb310b12061b0b260b430b130 0 6 (135871644451701) box27034_5_gram420 box27034_5_gram421
private theorem box27034_5_gram419_checked : box27034_5_gram419.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram415_right = true :=
  Tree.checkToFrom_split_eq box27034_5_gram419_run box27034_5_gram419_left_eq box27034_5_gram419_right_eq box27034_5_gram420_checked box27034_5_gram421_checked

def box27034_5_gram415 : Tree 12 := .split 0 0x0 0 11 (134902802775913) box27034_5_gram416 box27034_5_gram419
private theorem box27034_5_gram415_checked : box27034_5_gram415.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram407_right = true :=
  Tree.checkToFrom_split_eq box27034_5_gram415_run box27034_5_gram415_left_eq box27034_5_gram415_right_eq box27034_5_gram416_checked box27034_5_gram419_checked

def box27034_5_gram407 : Tree 12 := .split 0 0x0 4 6 (-159249262494504) box27034_5_gram408 box27034_5_gram415
private theorem box27034_5_gram407_checked : box27034_5_gram407.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram406_left = true :=
  Tree.checkToFrom_split_eq box27034_5_gram407_run box27034_5_gram407_left_eq box27034_5_gram407_right_eq box27034_5_gram408_checked box27034_5_gram415_checked

private def box27034_5_gram422_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram406_right.bind (run row27034Orientation.signs 2 0xb120b260))).map Grid.toRows)
private def box27034_5_gram422_run0 : Option (Grid 12) := box27034_5_gram422_run0Rows.map Grid.ofRows
private theorem box27034_5_gram422_run0_eq : (box27034_5_gram406_right.bind (run row27034Orientation.signs 2 0xb120b260)) = box27034_5_gram422_run0 := by decide +kernel

private theorem box27034_5_gram422_run : box27034_5_gram406_right.bind (run row27034Orientation.signs 2 0xb120b260) = box27034_5_gram422_run0 :=
  box27034_5_gram422_run0_eq

private def box27034_5_gram422_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram422_run0 0 0 4 6 (-159249262494504) false).map Grid.toRows)
private def box27034_5_gram422_left : Option (Grid 12) := box27034_5_gram422_leftRows.map Grid.ofRows
private theorem box27034_5_gram422_left_eq : splitChild? row27034Orientation.signs box27034_5_gram422_run0 0 0 4 6 (-159249262494504) false = box27034_5_gram422_left := by decide +kernel

private def box27034_5_gram422_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram422_run0 0 0 4 6 (-159249262494504) true).map Grid.toRows)
private def box27034_5_gram422_right : Option (Grid 12) := box27034_5_gram422_rightRows.map Grid.ofRows
private theorem box27034_5_gram422_right_eq : splitChild? row27034Orientation.signs box27034_5_gram422_run0 0 0 4 6 (-159249262494504) true = box27034_5_gram422_right := by decide +kernel

private def box27034_5_gram423_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram422_left.bind (run row27034Orientation.signs 7 0x3210936421b0b496429663946340))).map Grid.toRows)
private def box27034_5_gram423_run0 : Option (Grid 12) := box27034_5_gram423_run0Rows.map Grid.ofRows
private theorem box27034_5_gram423_run0_eq : (box27034_5_gram422_left.bind (run row27034Orientation.signs 7 0x3210936421b0b496429663946340)) = box27034_5_gram423_run0 := by decide +kernel

private theorem box27034_5_gram423_run : box27034_5_gram422_left.bind (run row27034Orientation.signs 7 0x3210936421b0b496429663946340) = box27034_5_gram423_run0 :=
  box27034_5_gram423_run0_eq

private def box27034_5_gram423_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram423_run0 0 0 0 11 (134902802775913) false).map Grid.toRows)
private def box27034_5_gram423_left : Option (Grid 12) := box27034_5_gram423_leftRows.map Grid.ofRows
private theorem box27034_5_gram423_left_eq : splitChild? row27034Orientation.signs box27034_5_gram423_run0 0 0 0 11 (134902802775913) false = box27034_5_gram423_left := by decide +kernel

private def box27034_5_gram423_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram423_run0 0 0 0 11 (134902802775913) true).map Grid.toRows)
private def box27034_5_gram423_right : Option (Grid 12) := box27034_5_gram423_rightRows.map Grid.ofRows
private theorem box27034_5_gram423_right_eq : splitChild? row27034Orientation.signs box27034_5_gram423_run0 0 0 0 11 (134902802775913) true = box27034_5_gram423_right := by decide +kernel

private def box27034_5_gram424_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram423_left.bind (run row27034Orientation.signs 18 0x32403210429692b4324142312140b410429692b34231b1203210b96321b0b260b140b310))).map Grid.toRows)
private def box27034_5_gram424_run0 : Option (Grid 12) := box27034_5_gram424_run0Rows.map Grid.ofRows
private theorem box27034_5_gram424_run0_eq : (box27034_5_gram423_left.bind (run row27034Orientation.signs 18 0x32403210429692b4324142312140b410429692b34231b1203210b96321b0b260b140b310)) = box27034_5_gram424_run0 := by decide +kernel

private theorem box27034_5_gram424_run : box27034_5_gram423_left.bind (run row27034Orientation.signs 18 0x32403210429692b4324142312140b410429692b34231b1203210b96321b0b260b140b310) = box27034_5_gram424_run0 :=
  box27034_5_gram424_run0_eq

def box27034_5_gram424 : Tree 12 := .close 18 0x32403210429692b4324142312140b410429692b34231b1203210b96321b0b260b140b310
private theorem box27034_5_gram424_checked : box27034_5_gram424.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram423_left = true :=
  Tree.checkToFrom_close_eq box27034_5_gram424_run (by decide +kernel)

private def box27034_5_gram425_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram423_right.bind (run row27034Orientation.signs 21 0x3240423032104296329693b492b342312140b410b3103210429692b3b963423121b0b260b140b120b310))).map Grid.toRows)
private def box27034_5_gram425_run0 : Option (Grid 12) := box27034_5_gram425_run0Rows.map Grid.ofRows
private theorem box27034_5_gram425_run0_eq : (box27034_5_gram423_right.bind (run row27034Orientation.signs 21 0x3240423032104296329693b492b342312140b410b3103210429692b3b963423121b0b260b140b120b310)) = box27034_5_gram425_run0 := by decide +kernel

private theorem box27034_5_gram425_run : box27034_5_gram423_right.bind (run row27034Orientation.signs 21 0x3240423032104296329693b492b342312140b410b3103210429692b3b963423121b0b260b140b120b310) = box27034_5_gram425_run0 :=
  box27034_5_gram425_run0_eq

def box27034_5_gram425 : Tree 12 := .close 21 0x3240423032104296329693b492b342312140b410b3103210429692b3b963423121b0b260b140b120b310
private theorem box27034_5_gram425_checked : box27034_5_gram425.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram423_right = true :=
  Tree.checkToFrom_close_eq box27034_5_gram425_run (by decide +kernel)

def box27034_5_gram423 : Tree 12 := .split 7 0x3210936421b0b496429663946340 0 11 (134902802775913) box27034_5_gram424 box27034_5_gram425
private theorem box27034_5_gram423_checked : box27034_5_gram423.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram422_left = true :=
  Tree.checkToFrom_split_eq box27034_5_gram423_run box27034_5_gram423_left_eq box27034_5_gram423_right_eq box27034_5_gram424_checked box27034_5_gram425_checked

private def box27034_5_gram426_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram422_right.bind (run row27034Orientation.signs 2 0x93646340))).map Grid.toRows)
private def box27034_5_gram426_run0 : Option (Grid 12) := box27034_5_gram426_run0Rows.map Grid.ofRows
private theorem box27034_5_gram426_run0_eq : (box27034_5_gram422_right.bind (run row27034Orientation.signs 2 0x93646340)) = box27034_5_gram426_run0 := by decide +kernel

private theorem box27034_5_gram426_run : box27034_5_gram422_right.bind (run row27034Orientation.signs 2 0x93646340) = box27034_5_gram426_run0 :=
  box27034_5_gram426_run0_eq

private def box27034_5_gram426_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram426_run0 0 0 0 11 (134902802775913) false).map Grid.toRows)
private def box27034_5_gram426_left : Option (Grid 12) := box27034_5_gram426_leftRows.map Grid.ofRows
private theorem box27034_5_gram426_left_eq : splitChild? row27034Orientation.signs box27034_5_gram426_run0 0 0 0 11 (134902802775913) false = box27034_5_gram426_left := by decide +kernel

private def box27034_5_gram426_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram426_run0 0 0 0 11 (134902802775913) true).map Grid.toRows)
private def box27034_5_gram426_right : Option (Grid 12) := box27034_5_gram426_rightRows.map Grid.ofRows
private theorem box27034_5_gram426_right_eq : splitChild? row27034Orientation.signs box27034_5_gram426_run0 0 0 0 11 (134902802775913) true = box27034_5_gram426_right := by decide +kernel

private def box27034_5_gram427_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram426_left.bind (run row27034Orientation.signs 4 0x421021b0b430b130))).map Grid.toRows)
private def box27034_5_gram427_run0 : Option (Grid 12) := box27034_5_gram427_run0Rows.map Grid.ofRows
private theorem box27034_5_gram427_run0_eq : (box27034_5_gram426_left.bind (run row27034Orientation.signs 4 0x421021b0b430b130)) = box27034_5_gram427_run0 := by decide +kernel

private theorem box27034_5_gram427_run : box27034_5_gram426_left.bind (run row27034Orientation.signs 4 0x421021b0b430b130) = box27034_5_gram427_run0 :=
  box27034_5_gram427_run0_eq

private def box27034_5_gram427_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram427_run0 0 0 0 6 (182626880537307) false).map Grid.toRows)
private def box27034_5_gram427_left : Option (Grid 12) := box27034_5_gram427_leftRows.map Grid.ofRows
private theorem box27034_5_gram427_left_eq : splitChild? row27034Orientation.signs box27034_5_gram427_run0 0 0 0 6 (182626880537307) false = box27034_5_gram427_left := by decide +kernel

private def box27034_5_gram427_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram427_run0 0 0 0 6 (182626880537307) true).map Grid.toRows)
private def box27034_5_gram427_right : Option (Grid 12) := box27034_5_gram427_rightRows.map Grid.ofRows
private theorem box27034_5_gram427_right_eq : splitChild? row27034Orientation.signs box27034_5_gram427_run0 0 0 0 6 (182626880537307) true = box27034_5_gram427_right := by decide +kernel

private def box27034_5_gram428_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram427_left.bind (run row27034Orientation.signs 8 0x4231b410b310321021b0b12090b6b260))).map Grid.toRows)
private def box27034_5_gram428_run0 : Option (Grid 12) := box27034_5_gram428_run0Rows.map Grid.ofRows
private theorem box27034_5_gram428_run0_eq : (box27034_5_gram427_left.bind (run row27034Orientation.signs 8 0x4231b410b310321021b0b12090b6b260)) = box27034_5_gram428_run0 := by decide +kernel

private theorem box27034_5_gram428_run : box27034_5_gram427_left.bind (run row27034Orientation.signs 8 0x4231b410b310321021b0b12090b6b260) = box27034_5_gram428_run0 :=
  box27034_5_gram428_run0_eq

private def box27034_5_gram428_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram428_run0 0 0 4 6 (-135871644451701) false).map Grid.toRows)
private def box27034_5_gram428_left : Option (Grid 12) := box27034_5_gram428_leftRows.map Grid.ofRows
private theorem box27034_5_gram428_left_eq : splitChild? row27034Orientation.signs box27034_5_gram428_run0 0 0 4 6 (-135871644451701) false = box27034_5_gram428_left := by decide +kernel

private def box27034_5_gram428_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram428_run0 0 0 4 6 (-135871644451701) true).map Grid.toRows)
private def box27034_5_gram428_right : Option (Grid 12) := box27034_5_gram428_rightRows.map Grid.ofRows
private theorem box27034_5_gram428_right_eq : splitChild? row27034Orientation.signs box27034_5_gram428_run0 0 0 4 6 (-135871644451701) true = box27034_5_gram428_right := by decide +kernel

private def box27034_5_gram429_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram428_left.bind (run row27034Orientation.signs 8 0x6420429692b3b9636394936442606340))).map Grid.toRows)
private def box27034_5_gram429_run0 : Option (Grid 12) := box27034_5_gram429_run0Rows.map Grid.ofRows
private theorem box27034_5_gram429_run0_eq : (box27034_5_gram428_left.bind (run row27034Orientation.signs 8 0x6420429692b3b9636394936442606340)) = box27034_5_gram429_run0 := by decide +kernel

private theorem box27034_5_gram429_run : box27034_5_gram428_left.bind (run row27034Orientation.signs 8 0x6420429692b3b9636394936442606340) = box27034_5_gram429_run0 :=
  box27034_5_gram429_run0_eq

def box27034_5_gram429 : Tree 12 := .close 8 0x6420429692b3b9636394936442606340
private theorem box27034_5_gram429_checked : box27034_5_gram429.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram428_left = true :=
  Tree.checkToFrom_close_eq box27034_5_gram429_run (by decide +kernel)

private def box27034_5_gram430_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram428_right.bind (run row27034Orientation.signs 8 0x209692b490b4b96492b3b963b4606340))).map Grid.toRows)
private def box27034_5_gram430_run0 : Option (Grid 12) := box27034_5_gram430_run0Rows.map Grid.ofRows
private theorem box27034_5_gram430_run0_eq : (box27034_5_gram428_right.bind (run row27034Orientation.signs 8 0x209692b490b4b96492b3b963b4606340)) = box27034_5_gram430_run0 := by decide +kernel

private theorem box27034_5_gram430_run : box27034_5_gram428_right.bind (run row27034Orientation.signs 8 0x209692b490b4b96492b3b963b4606340) = box27034_5_gram430_run0 :=
  box27034_5_gram430_run0_eq

def box27034_5_gram430 : Tree 12 := .close 8 0x209692b490b4b96492b3b963b4606340
private theorem box27034_5_gram430_checked : box27034_5_gram430.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram428_right = true :=
  Tree.checkToFrom_close_eq box27034_5_gram430_run (by decide +kernel)

def box27034_5_gram428 : Tree 12 := .split 8 0x4231b410b310321021b0b12090b6b260 4 6 (-135871644451701) box27034_5_gram429 box27034_5_gram430
private theorem box27034_5_gram428_checked : box27034_5_gram428.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram427_left = true :=
  Tree.checkToFrom_split_eq box27034_5_gram428_run box27034_5_gram428_left_eq box27034_5_gram428_right_eq box27034_5_gram429_checked box27034_5_gram430_checked

private def box27034_5_gram431_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram427_right.bind (run row27034Orientation.signs 19 0x429692b4b96442312140b420b410429692b3b9634231b3103210936421b0b260b16063406120))).map Grid.toRows)
private def box27034_5_gram431_run0 : Option (Grid 12) := box27034_5_gram431_run0Rows.map Grid.ofRows
private theorem box27034_5_gram431_run0_eq : (box27034_5_gram427_right.bind (run row27034Orientation.signs 19 0x429692b4b96442312140b420b410429692b3b9634231b3103210936421b0b260b16063406120)) = box27034_5_gram431_run0 := by decide +kernel

private theorem box27034_5_gram431_run : box27034_5_gram427_right.bind (run row27034Orientation.signs 19 0x429692b4b96442312140b420b410429692b3b9634231b3103210936421b0b260b16063406120) = box27034_5_gram431_run0 :=
  box27034_5_gram431_run0_eq

def box27034_5_gram431 : Tree 12 := .close 19 0x429692b4b96442312140b420b410429692b3b9634231b3103210936421b0b260b16063406120
private theorem box27034_5_gram431_checked : box27034_5_gram431.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram427_right = true :=
  Tree.checkToFrom_close_eq box27034_5_gram431_run (by decide +kernel)

def box27034_5_gram427 : Tree 12 := .split 4 0x421021b0b430b130 0 6 (182626880537307) box27034_5_gram428 box27034_5_gram431
private theorem box27034_5_gram427_checked : box27034_5_gram427.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram426_left = true :=
  Tree.checkToFrom_split_eq box27034_5_gram427_run box27034_5_gram427_left_eq box27034_5_gram427_right_eq box27034_5_gram428_checked box27034_5_gram431_checked

private def box27034_5_gram432_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram426_right.bind (run row27034Orientation.signs 28 0x32403210429692b3324121403210429692b342312140321042312140429692b3b9644231b410b310321021b0b120421021b0b260b430b130))).map Grid.toRows)
private def box27034_5_gram432_run0 : Option (Grid 12) := box27034_5_gram432_run0Rows.map Grid.ofRows
private theorem box27034_5_gram432_run0_eq : (box27034_5_gram426_right.bind (run row27034Orientation.signs 28 0x32403210429692b3324121403210429692b342312140321042312140429692b3b9644231b410b310321021b0b120421021b0b260b430b130)) = box27034_5_gram432_run0 := by decide +kernel

private theorem box27034_5_gram432_run : box27034_5_gram426_right.bind (run row27034Orientation.signs 28 0x32403210429692b3324121403210429692b342312140321042312140429692b3b9644231b410b310321021b0b120421021b0b260b430b130) = box27034_5_gram432_run0 :=
  box27034_5_gram432_run0_eq

def box27034_5_gram432 : Tree 12 := .close 28 0x32403210429692b3324121403210429692b342312140321042312140429692b3b9644231b410b310321021b0b120421021b0b260b430b130
private theorem box27034_5_gram432_checked : box27034_5_gram432.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram426_right = true :=
  Tree.checkToFrom_close_eq box27034_5_gram432_run (by decide +kernel)

def box27034_5_gram426 : Tree 12 := .split 2 0x93646340 0 11 (134902802775913) box27034_5_gram427 box27034_5_gram432
private theorem box27034_5_gram426_checked : box27034_5_gram426.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram422_right = true :=
  Tree.checkToFrom_split_eq box27034_5_gram426_run box27034_5_gram426_left_eq box27034_5_gram426_right_eq box27034_5_gram427_checked box27034_5_gram432_checked

def box27034_5_gram422 : Tree 12 := .split 2 0xb120b260 4 6 (-159249262494504) box27034_5_gram423 box27034_5_gram426
private theorem box27034_5_gram422_checked : box27034_5_gram422.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram406_right = true :=
  Tree.checkToFrom_split_eq box27034_5_gram422_run box27034_5_gram422_left_eq box27034_5_gram422_right_eq box27034_5_gram423_checked box27034_5_gram426_checked

def box27034_5_gram406 : Tree 12 := .split 0 0x0 0 6 (159249262494504) box27034_5_gram407 box27034_5_gram422
private theorem box27034_5_gram406_checked : box27034_5_gram406.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram405_left = true :=
  Tree.checkToFrom_split_eq box27034_5_gram406_run box27034_5_gram406_left_eq box27034_5_gram406_right_eq box27034_5_gram407_checked box27034_5_gram422_checked

private def box27034_5_gram433_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram405_right.bind (run row27034Orientation.signs 5 0xb210b143b310b430b120))).map Grid.toRows)
private def box27034_5_gram433_run0 : Option (Grid 12) := box27034_5_gram433_run0Rows.map Grid.ofRows
private theorem box27034_5_gram433_run0_eq : (box27034_5_gram405_right.bind (run row27034Orientation.signs 5 0xb210b143b310b430b120)) = box27034_5_gram433_run0 := by decide +kernel

private theorem box27034_5_gram433_run : box27034_5_gram405_right.bind (run row27034Orientation.signs 5 0xb210b143b310b430b120) = box27034_5_gram433_run0 :=
  box27034_5_gram433_run0_eq

private def box27034_5_gram433_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram433_run0 0 0 0 6 (159249262494504) false).map Grid.toRows)
private def box27034_5_gram433_left : Option (Grid 12) := box27034_5_gram433_leftRows.map Grid.ofRows
private theorem box27034_5_gram433_left_eq : splitChild? row27034Orientation.signs box27034_5_gram433_run0 0 0 0 6 (159249262494504) false = box27034_5_gram433_left := by decide +kernel

private def box27034_5_gram433_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram433_run0 0 0 0 6 (159249262494504) true).map Grid.toRows)
private def box27034_5_gram433_right : Option (Grid 12) := box27034_5_gram433_rightRows.map Grid.ofRows
private theorem box27034_5_gram433_right_eq : splitChild? row27034Orientation.signs box27034_5_gram433_run0 0 0 0 6 (159249262494504) true = box27034_5_gram433_right := by decide +kernel

private def box27034_5_gram434_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram433_left.bind (run row27034Orientation.signs 2 0xb120b260))).map Grid.toRows)
private def box27034_5_gram434_run0 : Option (Grid 12) := box27034_5_gram434_run0Rows.map Grid.ofRows
private theorem box27034_5_gram434_run0_eq : (box27034_5_gram433_left.bind (run row27034Orientation.signs 2 0xb120b260)) = box27034_5_gram434_run0 := by decide +kernel

private theorem box27034_5_gram434_run : box27034_5_gram433_left.bind (run row27034Orientation.signs 2 0xb120b260) = box27034_5_gram434_run0 :=
  box27034_5_gram434_run0_eq

private def box27034_5_gram434_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram434_run0 0 0 4 6 (-159249262494504) false).map Grid.toRows)
private def box27034_5_gram434_left : Option (Grid 12) := box27034_5_gram434_leftRows.map Grid.ofRows
private theorem box27034_5_gram434_left_eq : splitChild? row27034Orientation.signs box27034_5_gram434_run0 0 0 4 6 (-159249262494504) false = box27034_5_gram434_left := by decide +kernel

private def box27034_5_gram434_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram434_run0 0 0 4 6 (-159249262494504) true).map Grid.toRows)
private def box27034_5_gram434_right : Option (Grid 12) := box27034_5_gram434_rightRows.map Grid.ofRows
private theorem box27034_5_gram434_right_eq : splitChild? row27034Orientation.signs box27034_5_gram434_run0 0 0 4 6 (-159249262494504) true = box27034_5_gram434_right := by decide +kernel

private def box27034_5_gram435_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram434_left.bind (run row27034Orientation.signs 3 0x936463946340))).map Grid.toRows)
private def box27034_5_gram435_run0 : Option (Grid 12) := box27034_5_gram435_run0Rows.map Grid.ofRows
private theorem box27034_5_gram435_run0_eq : (box27034_5_gram434_left.bind (run row27034Orientation.signs 3 0x936463946340)) = box27034_5_gram435_run0 := by decide +kernel

private theorem box27034_5_gram435_run : box27034_5_gram434_left.bind (run row27034Orientation.signs 3 0x936463946340) = box27034_5_gram435_run0 :=
  box27034_5_gram435_run0_eq

private def box27034_5_gram435_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram435_run0 0 0 0 11 (182303933312044) false).map Grid.toRows)
private def box27034_5_gram435_left : Option (Grid 12) := box27034_5_gram435_leftRows.map Grid.ofRows
private theorem box27034_5_gram435_left_eq : splitChild? row27034Orientation.signs box27034_5_gram435_run0 0 0 0 11 (182303933312044) false = box27034_5_gram435_left := by decide +kernel

private def box27034_5_gram435_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram435_run0 0 0 0 11 (182303933312044) true).map Grid.toRows)
private def box27034_5_gram435_right : Option (Grid 12) := box27034_5_gram435_rightRows.map Grid.ofRows
private theorem box27034_5_gram435_right_eq : splitChild? row27034Orientation.signs box27034_5_gram435_run0 0 0 0 11 (182303933312044) true = box27034_5_gram435_right := by decide +kernel

private def box27034_5_gram436_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram435_left.bind (run row27034Orientation.signs 20 0x312032404230429692b3321032412140429692b3b9634231b310321042b621b0b120b210b260b130))).map Grid.toRows)
private def box27034_5_gram436_run0 : Option (Grid 12) := box27034_5_gram436_run0Rows.map Grid.ofRows
private theorem box27034_5_gram436_run0_eq : (box27034_5_gram435_left.bind (run row27034Orientation.signs 20 0x312032404230429692b3321032412140429692b3b9634231b310321042b621b0b120b210b260b130)) = box27034_5_gram436_run0 := by decide +kernel

private theorem box27034_5_gram436_run : box27034_5_gram435_left.bind (run row27034Orientation.signs 20 0x312032404230429692b3321032412140429692b3b9634231b310321042b621b0b120b210b260b130) = box27034_5_gram436_run0 :=
  box27034_5_gram436_run0_eq

def box27034_5_gram436 : Tree 12 := .close 20 0x312032404230429692b3321032412140429692b3b9634231b310321042b621b0b120b210b260b130
private theorem box27034_5_gram436_checked : box27034_5_gram436.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram435_left = true :=
  Tree.checkToFrom_close_eq box27034_5_gram436_run (by decide +kernel)

private def box27034_5_gram437_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram435_right.bind (run row27034Orientation.signs 1 0xb130))).map Grid.toRows)
private def box27034_5_gram437_run0 : Option (Grid 12) := box27034_5_gram437_run0Rows.map Grid.ofRows
private theorem box27034_5_gram437_run0_eq : (box27034_5_gram435_right.bind (run row27034Orientation.signs 1 0xb130)) = box27034_5_gram437_run0 := by decide +kernel

private theorem box27034_5_gram437_run : box27034_5_gram435_right.bind (run row27034Orientation.signs 1 0xb130) = box27034_5_gram437_run0 :=
  box27034_5_gram437_run0_eq

def box27034_5_gram437 : Tree 12 := .close 1 0xb130
private theorem box27034_5_gram437_checked : box27034_5_gram437.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram435_right = true :=
  Tree.checkToFrom_close_eq box27034_5_gram437_run (by decide +kernel)

def box27034_5_gram435 : Tree 12 := .split 3 0x936463946340 0 11 (182303933312044) box27034_5_gram436 box27034_5_gram437
private theorem box27034_5_gram435_checked : box27034_5_gram435.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram434_left = true :=
  Tree.checkToFrom_split_eq box27034_5_gram435_run box27034_5_gram435_left_eq box27034_5_gram435_right_eq box27034_5_gram436_checked box27034_5_gram437_checked

private theorem box27034_5_gram438_run : box27034_5_gram434_right.bind (run row27034Orientation.signs 0 0x0) = box27034_5_gram434_right :=
  run_from_zero row27034Orientation.signs 0 box27034_5_gram434_right

private def box27034_5_gram438_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram434_right 0 0 0 11 (182303933312044) false).map Grid.toRows)
private def box27034_5_gram438_left : Option (Grid 12) := box27034_5_gram438_leftRows.map Grid.ofRows
private theorem box27034_5_gram438_left_eq : splitChild? row27034Orientation.signs box27034_5_gram434_right 0 0 0 11 (182303933312044) false = box27034_5_gram438_left := by decide +kernel

private def box27034_5_gram438_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram434_right 0 0 0 11 (182303933312044) true).map Grid.toRows)
private def box27034_5_gram438_right : Option (Grid 12) := box27034_5_gram438_rightRows.map Grid.ofRows
private theorem box27034_5_gram438_right_eq : splitChild? row27034Orientation.signs box27034_5_gram434_right 0 0 0 11 (182303933312044) true = box27034_5_gram438_right := by decide +kernel

private def box27034_5_gram439_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram438_left.bind (run row27034Orientation.signs 13 0x6042423121b03240b120b2104210321042b6b14321b0b460b260))).map Grid.toRows)
private def box27034_5_gram439_run0 : Option (Grid 12) := box27034_5_gram439_run0Rows.map Grid.ofRows
private theorem box27034_5_gram439_run0_eq : (box27034_5_gram438_left.bind (run row27034Orientation.signs 13 0x6042423121b03240b120b2104210321042b6b14321b0b460b260)) = box27034_5_gram439_run0 := by decide +kernel

private theorem box27034_5_gram439_run : box27034_5_gram438_left.bind (run row27034Orientation.signs 13 0x6042423121b03240b120b2104210321042b6b14321b0b460b260) = box27034_5_gram439_run0 :=
  box27034_5_gram439_run0_eq

def box27034_5_gram439 : Tree 12 := .close 13 0x6042423121b03240b120b2104210321042b6b14321b0b460b260
private theorem box27034_5_gram439_checked : box27034_5_gram439.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram438_left = true :=
  Tree.checkToFrom_close_eq box27034_5_gram439_run (by decide +kernel)

private def box27034_5_gram440_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram438_right.bind (run row27034Orientation.signs 1 0xb130))).map Grid.toRows)
private def box27034_5_gram440_run0 : Option (Grid 12) := box27034_5_gram440_run0Rows.map Grid.ofRows
private theorem box27034_5_gram440_run0_eq : (box27034_5_gram438_right.bind (run row27034Orientation.signs 1 0xb130)) = box27034_5_gram440_run0 := by decide +kernel

private theorem box27034_5_gram440_run : box27034_5_gram438_right.bind (run row27034Orientation.signs 1 0xb130) = box27034_5_gram440_run0 :=
  box27034_5_gram440_run0_eq

def box27034_5_gram440 : Tree 12 := .close 1 0xb130
private theorem box27034_5_gram440_checked : box27034_5_gram440.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram438_right = true :=
  Tree.checkToFrom_close_eq box27034_5_gram440_run (by decide +kernel)

def box27034_5_gram438 : Tree 12 := .split 0 0x0 0 11 (182303933312044) box27034_5_gram439 box27034_5_gram440
private theorem box27034_5_gram438_checked : box27034_5_gram438.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram434_right = true :=
  Tree.checkToFrom_split_eq box27034_5_gram438_run box27034_5_gram438_left_eq box27034_5_gram438_right_eq box27034_5_gram439_checked box27034_5_gram440_checked

def box27034_5_gram434 : Tree 12 := .split 2 0xb120b260 4 6 (-159249262494504) box27034_5_gram435 box27034_5_gram438
private theorem box27034_5_gram434_checked : box27034_5_gram434.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram433_left = true :=
  Tree.checkToFrom_split_eq box27034_5_gram434_run box27034_5_gram434_left_eq box27034_5_gram434_right_eq box27034_5_gram435_checked box27034_5_gram438_checked

private def box27034_5_gram441_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram433_right.bind (run row27034Orientation.signs 16 0x10b3b162b06221306120b21032b621b6b143b120b3106310b260b16061406120))).map Grid.toRows)
private def box27034_5_gram441_run0 : Option (Grid 12) := box27034_5_gram441_run0Rows.map Grid.ofRows
private theorem box27034_5_gram441_run0_eq : (box27034_5_gram433_right.bind (run row27034Orientation.signs 16 0x10b3b162b06221306120b21032b621b6b143b120b3106310b260b16061406120)) = box27034_5_gram441_run0 := by decide +kernel

private theorem box27034_5_gram441_run : box27034_5_gram433_right.bind (run row27034Orientation.signs 16 0x10b3b162b06221306120b21032b621b6b143b120b3106310b260b16061406120) = box27034_5_gram441_run0 :=
  box27034_5_gram441_run0_eq

def box27034_5_gram441 : Tree 12 := .close 16 0x10b3b162b06221306120b21032b621b6b143b120b3106310b260b16061406120
private theorem box27034_5_gram441_checked : box27034_5_gram441.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram433_right = true :=
  Tree.checkToFrom_close_eq box27034_5_gram441_run (by decide +kernel)

def box27034_5_gram433 : Tree 12 := .split 5 0xb210b143b310b430b120 0 6 (159249262494504) box27034_5_gram434 box27034_5_gram441
private theorem box27034_5_gram433_checked : box27034_5_gram433.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram405_right = true :=
  Tree.checkToFrom_split_eq box27034_5_gram433_run box27034_5_gram433_left_eq box27034_5_gram433_right_eq box27034_5_gram434_checked box27034_5_gram441_checked

def box27034_5_gram405 : Tree 12 := .split 1 0x6394 0 11 (158603368043979) box27034_5_gram406 box27034_5_gram433
private theorem box27034_5_gram405_checked : box27034_5_gram405.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram404_left = true :=
  Tree.checkToFrom_split_eq box27034_5_gram405_run box27034_5_gram405_left_eq box27034_5_gram405_right_eq box27034_5_gram406_checked box27034_5_gram433_checked

private theorem box27034_5_gram442_run : box27034_5_gram404_right.bind (run row27034Orientation.signs 0 0x0) = box27034_5_gram404_right :=
  run_from_zero row27034Orientation.signs 0 box27034_5_gram404_right

private def box27034_5_gram442_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram404_right 0 0 0 11 (158603368043979) false).map Grid.toRows)
private def box27034_5_gram442_left : Option (Grid 12) := box27034_5_gram442_leftRows.map Grid.ofRows
private theorem box27034_5_gram442_left_eq : splitChild? row27034Orientation.signs box27034_5_gram404_right 0 0 0 11 (158603368043979) false = box27034_5_gram442_left := by decide +kernel

private def box27034_5_gram442_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram404_right 0 0 0 11 (158603368043979) true).map Grid.toRows)
private def box27034_5_gram442_right : Option (Grid 12) := box27034_5_gram442_rightRows.map Grid.ofRows
private theorem box27034_5_gram442_right_eq : splitChild? row27034Orientation.signs box27034_5_gram404_right 0 0 0 11 (158603368043979) true = box27034_5_gram442_right := by decide +kernel

private def box27034_5_gram443_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram442_left.bind (run row27034Orientation.signs 1 0xb430))).map Grid.toRows)
private def box27034_5_gram443_run0 : Option (Grid 12) := box27034_5_gram443_run0Rows.map Grid.ofRows
private theorem box27034_5_gram443_run0_eq : (box27034_5_gram442_left.bind (run row27034Orientation.signs 1 0xb430)) = box27034_5_gram443_run0 := by decide +kernel

private theorem box27034_5_gram443_run : box27034_5_gram442_left.bind (run row27034Orientation.signs 1 0xb430) = box27034_5_gram443_run0 :=
  box27034_5_gram443_run0_eq

private def box27034_5_gram443_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram443_run0 0 0 0 6 (159249262494504) false).map Grid.toRows)
private def box27034_5_gram443_left : Option (Grid 12) := box27034_5_gram443_leftRows.map Grid.ofRows
private theorem box27034_5_gram443_left_eq : splitChild? row27034Orientation.signs box27034_5_gram443_run0 0 0 0 6 (159249262494504) false = box27034_5_gram443_left := by decide +kernel

private def box27034_5_gram443_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram443_run0 0 0 0 6 (159249262494504) true).map Grid.toRows)
private def box27034_5_gram443_right : Option (Grid 12) := box27034_5_gram443_rightRows.map Grid.ofRows
private theorem box27034_5_gram443_right_eq : splitChild? row27034Orientation.signs box27034_5_gram443_run0 0 0 0 6 (159249262494504) true = box27034_5_gram443_right := by decide +kernel

private def box27034_5_gram444_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram443_left.bind (run row27034Orientation.signs 3 0x421021b0b260))).map Grid.toRows)
private def box27034_5_gram444_run0 : Option (Grid 12) := box27034_5_gram444_run0Rows.map Grid.ofRows
private theorem box27034_5_gram444_run0_eq : (box27034_5_gram443_left.bind (run row27034Orientation.signs 3 0x421021b0b260)) = box27034_5_gram444_run0 := by decide +kernel

private theorem box27034_5_gram444_run : box27034_5_gram443_left.bind (run row27034Orientation.signs 3 0x421021b0b260) = box27034_5_gram444_run0 :=
  box27034_5_gram444_run0_eq

private def box27034_5_gram444_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram444_run0 0 0 4 6 (-65738790323292) false).map Grid.toRows)
private def box27034_5_gram444_left : Option (Grid 12) := box27034_5_gram444_leftRows.map Grid.ofRows
private theorem box27034_5_gram444_left_eq : splitChild? row27034Orientation.signs box27034_5_gram444_run0 0 0 4 6 (-65738790323292) false = box27034_5_gram444_left := by decide +kernel

private def box27034_5_gram444_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram444_run0 0 0 4 6 (-65738790323292) true).map Grid.toRows)
private def box27034_5_gram444_right : Option (Grid 12) := box27034_5_gram444_rightRows.map Grid.ofRows
private theorem box27034_5_gram444_right_eq : splitChild? row27034Orientation.signs box27034_5_gram444_run0 0 0 4 6 (-65738790323292) true = box27034_5_gram444_right := by decide +kernel

private def box27034_5_gram445_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram444_left.bind (run row27034Orientation.signs 1 0x6340))).map Grid.toRows)
private def box27034_5_gram445_run0 : Option (Grid 12) := box27034_5_gram445_run0Rows.map Grid.ofRows
private theorem box27034_5_gram445_run0_eq : (box27034_5_gram444_left.bind (run row27034Orientation.signs 1 0x6340)) = box27034_5_gram445_run0 := by decide +kernel

private theorem box27034_5_gram445_run : box27034_5_gram444_left.bind (run row27034Orientation.signs 1 0x6340) = box27034_5_gram445_run0 :=
  box27034_5_gram445_run0_eq

private def box27034_5_gram445_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram445_run0 0 0 0 11 (134902802775913) false).map Grid.toRows)
private def box27034_5_gram445_left : Option (Grid 12) := box27034_5_gram445_leftRows.map Grid.ofRows
private theorem box27034_5_gram445_left_eq : splitChild? row27034Orientation.signs box27034_5_gram445_run0 0 0 0 11 (134902802775913) false = box27034_5_gram445_left := by decide +kernel

private def box27034_5_gram445_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram445_run0 0 0 0 11 (134902802775913) true).map Grid.toRows)
private def box27034_5_gram445_right : Option (Grid 12) := box27034_5_gram445_rightRows.map Grid.ofRows
private theorem box27034_5_gram445_right_eq : splitChild? row27034Orientation.signs box27034_5_gram445_run0 0 0 0 11 (134902802775913) true = box27034_5_gram445_right := by decide +kernel

private def box27034_5_gram446_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram445_left.bind (run row27034Orientation.signs 22 0x4032326163413241423161b021b03240b1406320b120b2104210321042b6b14321b0b460b260b430b130b310))).map Grid.toRows)
private def box27034_5_gram446_run0 : Option (Grid 12) := box27034_5_gram446_run0Rows.map Grid.ofRows
private theorem box27034_5_gram446_run0_eq : (box27034_5_gram445_left.bind (run row27034Orientation.signs 22 0x4032326163413241423161b021b03240b1406320b120b2104210321042b6b14321b0b460b260b430b130b310)) = box27034_5_gram446_run0 := by decide +kernel

private theorem box27034_5_gram446_run : box27034_5_gram445_left.bind (run row27034Orientation.signs 22 0x4032326163413241423161b021b03240b1406320b120b2104210321042b6b14321b0b460b260b430b130b310) = box27034_5_gram446_run0 :=
  box27034_5_gram446_run0_eq

def box27034_5_gram446 : Tree 12 := .close 22 0x4032326163413241423161b021b03240b1406320b120b2104210321042b6b14321b0b460b260b430b130b310
private theorem box27034_5_gram446_checked : box27034_5_gram446.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram445_left = true :=
  Tree.checkToFrom_close_eq box27034_5_gram446_run (by decide +kernel)

private def box27034_5_gram447_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram445_right.bind (run row27034Orientation.signs 18 0x603232616341324161b021b0b1406320b120b210321042b6b14321b0b460b260b120b310))).map Grid.toRows)
private def box27034_5_gram447_run0 : Option (Grid 12) := box27034_5_gram447_run0Rows.map Grid.ofRows
private theorem box27034_5_gram447_run0_eq : (box27034_5_gram445_right.bind (run row27034Orientation.signs 18 0x603232616341324161b021b0b1406320b120b210321042b6b14321b0b460b260b120b310)) = box27034_5_gram447_run0 := by decide +kernel

private theorem box27034_5_gram447_run : box27034_5_gram445_right.bind (run row27034Orientation.signs 18 0x603232616341324161b021b0b1406320b120b210321042b6b14321b0b460b260b120b310) = box27034_5_gram447_run0 :=
  box27034_5_gram447_run0_eq

def box27034_5_gram447 : Tree 12 := .close 18 0x603232616341324161b021b0b1406320b120b210321042b6b14321b0b460b260b120b310
private theorem box27034_5_gram447_checked : box27034_5_gram447.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram445_right = true :=
  Tree.checkToFrom_close_eq box27034_5_gram447_run (by decide +kernel)

def box27034_5_gram445 : Tree 12 := .split 1 0x6340 0 11 (134902802775913) box27034_5_gram446 box27034_5_gram447
private theorem box27034_5_gram445_checked : box27034_5_gram445.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram444_left = true :=
  Tree.checkToFrom_split_eq box27034_5_gram445_run box27034_5_gram445_left_eq box27034_5_gram445_right_eq box27034_5_gram446_checked box27034_5_gram447_checked

private def box27034_5_gram448_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram444_right.bind (run row27034Orientation.signs 8 0x3241423121b042603240b14042b6b460))).map Grid.toRows)
private def box27034_5_gram448_run0 : Option (Grid 12) := box27034_5_gram448_run0Rows.map Grid.ofRows
private theorem box27034_5_gram448_run0_eq : (box27034_5_gram444_right.bind (run row27034Orientation.signs 8 0x3241423121b042603240b14042b6b460)) = box27034_5_gram448_run0 := by decide +kernel

private theorem box27034_5_gram448_run : box27034_5_gram444_right.bind (run row27034Orientation.signs 8 0x3241423121b042603240b14042b6b460) = box27034_5_gram448_run0 :=
  box27034_5_gram448_run0_eq

def box27034_5_gram448 : Tree 12 := .close 8 0x3241423121b042603240b14042b6b460
private theorem box27034_5_gram448_checked : box27034_5_gram448.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram444_right = true :=
  Tree.checkToFrom_close_eq box27034_5_gram448_run (by decide +kernel)

def box27034_5_gram444 : Tree 12 := .split 3 0x421021b0b260 4 6 (-65738790323292) box27034_5_gram445 box27034_5_gram448
private theorem box27034_5_gram444_checked : box27034_5_gram444.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram443_left = true :=
  Tree.checkToFrom_split_eq box27034_5_gram444_run box27034_5_gram444_left_eq box27034_5_gram444_right_eq box27034_5_gram445_checked box27034_5_gram448_checked

private def box27034_5_gram449_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram443_right.bind (run row27034Orientation.signs 5 0xb120421021b0b2606120))).map Grid.toRows)
private def box27034_5_gram449_run0 : Option (Grid 12) := box27034_5_gram449_run0Rows.map Grid.ofRows
private theorem box27034_5_gram449_run0_eq : (box27034_5_gram443_right.bind (run row27034Orientation.signs 5 0xb120421021b0b2606120)) = box27034_5_gram449_run0 := by decide +kernel

private theorem box27034_5_gram449_run : box27034_5_gram443_right.bind (run row27034Orientation.signs 5 0xb120421021b0b2606120) = box27034_5_gram449_run0 :=
  box27034_5_gram449_run0_eq

private def box27034_5_gram449_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram449_run0 0 0 4 6 (-65738790323292) false).map Grid.toRows)
private def box27034_5_gram449_left : Option (Grid 12) := box27034_5_gram449_leftRows.map Grid.ofRows
private theorem box27034_5_gram449_left_eq : splitChild? row27034Orientation.signs box27034_5_gram449_run0 0 0 4 6 (-65738790323292) false = box27034_5_gram449_left := by decide +kernel

private def box27034_5_gram449_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram449_run0 0 0 4 6 (-65738790323292) true).map Grid.toRows)
private def box27034_5_gram449_right : Option (Grid 12) := box27034_5_gram449_rightRows.map Grid.ofRows
private theorem box27034_5_gram449_right_eq : splitChild? row27034Orientation.signs box27034_5_gram449_run0 0 0 4 6 (-65738790323292) true = box27034_5_gram449_right := by decide +kernel

private def box27034_5_gram450_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram449_left.bind (run row27034Orientation.signs 2 0x93646340))).map Grid.toRows)
private def box27034_5_gram450_run0 : Option (Grid 12) := box27034_5_gram450_run0Rows.map Grid.ofRows
private theorem box27034_5_gram450_run0_eq : (box27034_5_gram449_left.bind (run row27034Orientation.signs 2 0x93646340)) = box27034_5_gram450_run0 := by decide +kernel

private theorem box27034_5_gram450_run : box27034_5_gram449_left.bind (run row27034Orientation.signs 2 0x93646340) = box27034_5_gram450_run0 :=
  box27034_5_gram450_run0_eq

private def box27034_5_gram450_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram450_run0 0 0 0 11 (134902802775913) false).map Grid.toRows)
private def box27034_5_gram450_left : Option (Grid 12) := box27034_5_gram450_leftRows.map Grid.ofRows
private theorem box27034_5_gram450_left_eq : splitChild? row27034Orientation.signs box27034_5_gram450_run0 0 0 0 11 (134902802775913) false = box27034_5_gram450_left := by decide +kernel

private def box27034_5_gram450_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram450_run0 0 0 0 11 (134902802775913) true).map Grid.toRows)
private def box27034_5_gram450_right : Option (Grid 12) := box27034_5_gram450_rightRows.map Grid.ofRows
private theorem box27034_5_gram450_right_eq : splitChild? row27034Orientation.signs box27034_5_gram450_run0 0 0 0 11 (134902802775913) true = box27034_5_gram450_right := by decide +kernel

private def box27034_5_gram451_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram450_left.bind (run row27034Orientation.signs 8 0x4231321021b0b12061b0b260b430b130))).map Grid.toRows)
private def box27034_5_gram451_run0 : Option (Grid 12) := box27034_5_gram451_run0Rows.map Grid.ofRows
private theorem box27034_5_gram451_run0_eq : (box27034_5_gram450_left.bind (run row27034Orientation.signs 8 0x4231321021b0b12061b0b260b430b130)) = box27034_5_gram451_run0 := by decide +kernel

private theorem box27034_5_gram451_run : box27034_5_gram450_left.bind (run row27034Orientation.signs 8 0x4231321021b0b12061b0b260b430b130) = box27034_5_gram451_run0 :=
  box27034_5_gram451_run0_eq

private def box27034_5_gram451_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram451_run0 0 0 0 6 (182626880537307) false).map Grid.toRows)
private def box27034_5_gram451_left : Option (Grid 12) := box27034_5_gram451_leftRows.map Grid.ofRows
private theorem box27034_5_gram451_left_eq : splitChild? row27034Orientation.signs box27034_5_gram451_run0 0 0 0 6 (182626880537307) false = box27034_5_gram451_left := by decide +kernel

private def box27034_5_gram451_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram451_run0 0 0 0 6 (182626880537307) true).map Grid.toRows)
private def box27034_5_gram451_right : Option (Grid 12) := box27034_5_gram451_rightRows.map Grid.ofRows
private theorem box27034_5_gram451_right_eq : splitChild? row27034Orientation.signs box27034_5_gram451_run0 0 0 0 6 (182626880537307) true = box27034_5_gram451_right := by decide +kernel

private def box27034_5_gram452_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram451_left.bind (run row27034Orientation.signs 26 0xb963b942923163b042b032b021b0b460b260b430b130b310429693649164b06492b3b963b463b32121b0b260b160634061406310))).map Grid.toRows)
private def box27034_5_gram452_run0 : Option (Grid 12) := box27034_5_gram452_run0Rows.map Grid.ofRows
private theorem box27034_5_gram452_run0_eq : (box27034_5_gram451_left.bind (run row27034Orientation.signs 26 0xb963b942923163b042b032b021b0b460b260b430b130b310429693649164b06492b3b963b463b32121b0b260b160634061406310)) = box27034_5_gram452_run0 := by decide +kernel

private theorem box27034_5_gram452_run : box27034_5_gram451_left.bind (run row27034Orientation.signs 26 0xb963b942923163b042b032b021b0b460b260b430b130b310429693649164b06492b3b963b463b32121b0b260b160634061406310) = box27034_5_gram452_run0 :=
  box27034_5_gram452_run0_eq

def box27034_5_gram452 : Tree 12 := .close 26 0xb963b942923163b042b032b021b0b460b260b430b130b310429693649164b06492b3b963b463b32121b0b260b160634061406310
private theorem box27034_5_gram452_checked : box27034_5_gram452.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram451_left = true :=
  Tree.checkToFrom_close_eq box27034_5_gram452_run (by decide +kernel)

private def box27034_5_gram453_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram451_right.bind (run row27034Orientation.signs 22 0x429692b4b964b46042606420429692b3b9636340b410b31063103210936421b0b2604260b160634061406120))).map Grid.toRows)
private def box27034_5_gram453_run0 : Option (Grid 12) := box27034_5_gram453_run0Rows.map Grid.ofRows
private theorem box27034_5_gram453_run0_eq : (box27034_5_gram451_right.bind (run row27034Orientation.signs 22 0x429692b4b964b46042606420429692b3b9636340b410b31063103210936421b0b2604260b160634061406120)) = box27034_5_gram453_run0 := by decide +kernel

private theorem box27034_5_gram453_run : box27034_5_gram451_right.bind (run row27034Orientation.signs 22 0x429692b4b964b46042606420429692b3b9636340b410b31063103210936421b0b2604260b160634061406120) = box27034_5_gram453_run0 :=
  box27034_5_gram453_run0_eq

def box27034_5_gram453 : Tree 12 := .close 22 0x429692b4b964b46042606420429692b3b9636340b410b31063103210936421b0b2604260b160634061406120
private theorem box27034_5_gram453_checked : box27034_5_gram453.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram451_right = true :=
  Tree.checkToFrom_close_eq box27034_5_gram453_run (by decide +kernel)

def box27034_5_gram451 : Tree 12 := .split 8 0x4231321021b0b12061b0b260b430b130 0 6 (182626880537307) box27034_5_gram452 box27034_5_gram453
private theorem box27034_5_gram451_checked : box27034_5_gram451.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram450_left = true :=
  Tree.checkToFrom_split_eq box27034_5_gram451_run box27034_5_gram451_left_eq box27034_5_gram451_right_eq box27034_5_gram452_checked box27034_5_gram453_checked

private def box27034_5_gram454_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram450_right.bind (run row27034Orientation.signs 1 0xb430))).map Grid.toRows)
private def box27034_5_gram454_run0 : Option (Grid 12) := box27034_5_gram454_run0Rows.map Grid.ofRows
private theorem box27034_5_gram454_run0_eq : (box27034_5_gram450_right.bind (run row27034Orientation.signs 1 0xb430)) = box27034_5_gram454_run0 := by decide +kernel

private theorem box27034_5_gram454_run : box27034_5_gram450_right.bind (run row27034Orientation.signs 1 0xb430) = box27034_5_gram454_run0 :=
  box27034_5_gram454_run0_eq

private def box27034_5_gram454_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram454_run0 0 0 0 6 (182626880537307) false).map Grid.toRows)
private def box27034_5_gram454_left : Option (Grid 12) := box27034_5_gram454_leftRows.map Grid.ofRows
private theorem box27034_5_gram454_left_eq : splitChild? row27034Orientation.signs box27034_5_gram454_run0 0 0 0 6 (182626880537307) false = box27034_5_gram454_left := by decide +kernel

private def box27034_5_gram454_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram454_run0 0 0 0 6 (182626880537307) true).map Grid.toRows)
private def box27034_5_gram454_right : Option (Grid 12) := box27034_5_gram454_rightRows.map Grid.ofRows
private theorem box27034_5_gram454_right_eq : splitChild? row27034Orientation.signs box27034_5_gram454_run0 0 0 0 6 (182626880537307) true = box27034_5_gram454_right := by decide +kernel

private def box27034_5_gram455_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram454_left.bind (run row27034Orientation.signs 4 0x41b0b460b1606140))).map Grid.toRows)
private def box27034_5_gram455_run0 : Option (Grid 12) := box27034_5_gram455_run0Rows.map Grid.ofRows
private theorem box27034_5_gram455_run0_eq : (box27034_5_gram454_left.bind (run row27034Orientation.signs 4 0x41b0b460b1606140)) = box27034_5_gram455_run0 := by decide +kernel

private theorem box27034_5_gram455_run : box27034_5_gram454_left.bind (run row27034Orientation.signs 4 0x41b0b460b1606140) = box27034_5_gram455_run0 :=
  box27034_5_gram455_run0_eq

def box27034_5_gram455 : Tree 12 := .close 4 0x41b0b460b1606140
private theorem box27034_5_gram455_checked : box27034_5_gram455.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram454_left = true :=
  Tree.checkToFrom_close_eq box27034_5_gram455_run (by decide +kernel)

private def box27034_5_gram456_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram454_right.bind (run row27034Orientation.signs 7 0xb06464b0b460b410b16061406120))).map Grid.toRows)
private def box27034_5_gram456_run0 : Option (Grid 12) := box27034_5_gram456_run0Rows.map Grid.ofRows
private theorem box27034_5_gram456_run0_eq : (box27034_5_gram454_right.bind (run row27034Orientation.signs 7 0xb06464b0b460b410b16061406120)) = box27034_5_gram456_run0 := by decide +kernel

private theorem box27034_5_gram456_run : box27034_5_gram454_right.bind (run row27034Orientation.signs 7 0xb06464b0b460b410b16061406120) = box27034_5_gram456_run0 :=
  box27034_5_gram456_run0_eq

def box27034_5_gram456 : Tree 12 := .close 7 0xb06464b0b460b410b16061406120
private theorem box27034_5_gram456_checked : box27034_5_gram456.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram454_right = true :=
  Tree.checkToFrom_close_eq box27034_5_gram456_run (by decide +kernel)

def box27034_5_gram454 : Tree 12 := .split 1 0xb430 0 6 (182626880537307) box27034_5_gram455 box27034_5_gram456
private theorem box27034_5_gram454_checked : box27034_5_gram454.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram450_right = true :=
  Tree.checkToFrom_split_eq box27034_5_gram454_run box27034_5_gram454_left_eq box27034_5_gram454_right_eq box27034_5_gram455_checked box27034_5_gram456_checked

def box27034_5_gram450 : Tree 12 := .split 2 0x93646340 0 11 (134902802775913) box27034_5_gram451 box27034_5_gram454
private theorem box27034_5_gram450_checked : box27034_5_gram450.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram449_left = true :=
  Tree.checkToFrom_split_eq box27034_5_gram450_run box27034_5_gram450_left_eq box27034_5_gram450_right_eq box27034_5_gram451_checked box27034_5_gram454_checked

private def box27034_5_gram457_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram449_right.bind (run row27034Orientation.signs 8 0x2041423121b04260b140642042b6b460))).map Grid.toRows)
private def box27034_5_gram457_run0 : Option (Grid 12) := box27034_5_gram457_run0Rows.map Grid.ofRows
private theorem box27034_5_gram457_run0_eq : (box27034_5_gram449_right.bind (run row27034Orientation.signs 8 0x2041423121b04260b140642042b6b460)) = box27034_5_gram457_run0 := by decide +kernel

private theorem box27034_5_gram457_run : box27034_5_gram449_right.bind (run row27034Orientation.signs 8 0x2041423121b04260b140642042b6b460) = box27034_5_gram457_run0 :=
  box27034_5_gram457_run0_eq

def box27034_5_gram457 : Tree 12 := .close 8 0x2041423121b04260b140642042b6b460
private theorem box27034_5_gram457_checked : box27034_5_gram457.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram449_right = true :=
  Tree.checkToFrom_close_eq box27034_5_gram457_run (by decide +kernel)

def box27034_5_gram449 : Tree 12 := .split 5 0xb120421021b0b2606120 4 6 (-65738790323292) box27034_5_gram450 box27034_5_gram457
private theorem box27034_5_gram449_checked : box27034_5_gram449.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram443_right = true :=
  Tree.checkToFrom_split_eq box27034_5_gram449_run box27034_5_gram449_left_eq box27034_5_gram449_right_eq box27034_5_gram450_checked box27034_5_gram457_checked

def box27034_5_gram443 : Tree 12 := .split 1 0xb430 0 6 (159249262494504) box27034_5_gram444 box27034_5_gram449
private theorem box27034_5_gram443_checked : box27034_5_gram443.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram442_left = true :=
  Tree.checkToFrom_split_eq box27034_5_gram443_run box27034_5_gram443_left_eq box27034_5_gram443_right_eq box27034_5_gram444_checked box27034_5_gram449_checked

private def box27034_5_gram458_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram442_right.bind (run row27034Orientation.signs 5 0xb210b143b310b430b120))).map Grid.toRows)
private def box27034_5_gram458_run0 : Option (Grid 12) := box27034_5_gram458_run0Rows.map Grid.ofRows
private theorem box27034_5_gram458_run0_eq : (box27034_5_gram442_right.bind (run row27034Orientation.signs 5 0xb210b143b310b430b120)) = box27034_5_gram458_run0 := by decide +kernel

private theorem box27034_5_gram458_run : box27034_5_gram442_right.bind (run row27034Orientation.signs 5 0xb210b143b310b430b120) = box27034_5_gram458_run0 :=
  box27034_5_gram458_run0_eq

private def box27034_5_gram458_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram458_run0 0 0 0 6 (159249262494504) false).map Grid.toRows)
private def box27034_5_gram458_left : Option (Grid 12) := box27034_5_gram458_leftRows.map Grid.ofRows
private theorem box27034_5_gram458_left_eq : splitChild? row27034Orientation.signs box27034_5_gram458_run0 0 0 0 6 (159249262494504) false = box27034_5_gram458_left := by decide +kernel

private def box27034_5_gram458_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram458_run0 0 0 0 6 (159249262494504) true).map Grid.toRows)
private def box27034_5_gram458_right : Option (Grid 12) := box27034_5_gram458_rightRows.map Grid.ofRows
private theorem box27034_5_gram458_right_eq : splitChild? row27034Orientation.signs box27034_5_gram458_run0 0 0 0 6 (159249262494504) true = box27034_5_gram458_right := by decide +kernel

private def box27034_5_gram459_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram458_left.bind (run row27034Orientation.signs 3 0x843080b3b260))).map Grid.toRows)
private def box27034_5_gram459_run0 : Option (Grid 12) := box27034_5_gram459_run0Rows.map Grid.ofRows
private theorem box27034_5_gram459_run0_eq : (box27034_5_gram458_left.bind (run row27034Orientation.signs 3 0x843080b3b260)) = box27034_5_gram459_run0 := by decide +kernel

private theorem box27034_5_gram459_run : box27034_5_gram458_left.bind (run row27034Orientation.signs 3 0x843080b3b260) = box27034_5_gram459_run0 :=
  box27034_5_gram459_run0_eq

private def box27034_5_gram459_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram459_run0 0 0 4 6 (-65738790323292) false).map Grid.toRows)
private def box27034_5_gram459_left : Option (Grid 12) := box27034_5_gram459_leftRows.map Grid.ofRows
private theorem box27034_5_gram459_left_eq : splitChild? row27034Orientation.signs box27034_5_gram459_run0 0 0 4 6 (-65738790323292) false = box27034_5_gram459_left := by decide +kernel

private def box27034_5_gram459_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram459_run0 0 0 4 6 (-65738790323292) true).map Grid.toRows)
private def box27034_5_gram459_right : Option (Grid 12) := box27034_5_gram459_rightRows.map Grid.ofRows
private theorem box27034_5_gram459_right_eq : splitChild? row27034Orientation.signs box27034_5_gram459_run0 0 0 4 6 (-65738790323292) true = box27034_5_gram459_right := by decide +kernel

private def box27034_5_gram460_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram459_left.bind (run row27034Orientation.signs 8 0x324142312140426042b6b210b143b460))).map Grid.toRows)
private def box27034_5_gram460_run0 : Option (Grid 12) := box27034_5_gram460_run0Rows.map Grid.ofRows
private theorem box27034_5_gram460_run0_eq : (box27034_5_gram459_left.bind (run row27034Orientation.signs 8 0x324142312140426042b6b210b143b460)) = box27034_5_gram460_run0 := by decide +kernel

private theorem box27034_5_gram460_run : box27034_5_gram459_left.bind (run row27034Orientation.signs 8 0x324142312140426042b6b210b143b460) = box27034_5_gram460_run0 :=
  box27034_5_gram460_run0_eq

def box27034_5_gram460 : Tree 12 := .close 8 0x324142312140426042b6b210b143b460
private theorem box27034_5_gram460_checked : box27034_5_gram460.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram459_left = true :=
  Tree.checkToFrom_close_eq box27034_5_gram460_run (by decide +kernel)

private def box27034_5_gram461_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram459_right.bind (run row27034Orientation.signs 4 0xb463634063b88640))).map Grid.toRows)
private def box27034_5_gram461_run0 : Option (Grid 12) := box27034_5_gram461_run0Rows.map Grid.ofRows
private theorem box27034_5_gram461_run0_eq : (box27034_5_gram459_right.bind (run row27034Orientation.signs 4 0xb463634063b88640)) = box27034_5_gram461_run0 := by decide +kernel

private theorem box27034_5_gram461_run : box27034_5_gram459_right.bind (run row27034Orientation.signs 4 0xb463634063b88640) = box27034_5_gram461_run0 :=
  box27034_5_gram461_run0_eq

def box27034_5_gram461 : Tree 12 := .close 4 0xb463634063b88640
private theorem box27034_5_gram461_checked : box27034_5_gram461.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram459_right = true :=
  Tree.checkToFrom_close_eq box27034_5_gram461_run (by decide +kernel)

def box27034_5_gram459 : Tree 12 := .split 3 0x843080b3b260 4 6 (-65738790323292) box27034_5_gram460 box27034_5_gram461
private theorem box27034_5_gram459_checked : box27034_5_gram459.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram458_left = true :=
  Tree.checkToFrom_split_eq box27034_5_gram459_run box27034_5_gram459_left_eq box27034_5_gram459_right_eq box27034_5_gram460_checked box27034_5_gram461_checked

private def box27034_5_gram462_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram458_right.bind (run row27034Orientation.signs 19 0x31423241423121b04230b120b210321042b621b6b143b43161b021b0b120b310b260b1606120))).map Grid.toRows)
private def box27034_5_gram462_run0 : Option (Grid 12) := box27034_5_gram462_run0Rows.map Grid.ofRows
private theorem box27034_5_gram462_run0_eq : (box27034_5_gram458_right.bind (run row27034Orientation.signs 19 0x31423241423121b04230b120b210321042b621b6b143b43161b021b0b120b310b260b1606120)) = box27034_5_gram462_run0 := by decide +kernel

private theorem box27034_5_gram462_run : box27034_5_gram458_right.bind (run row27034Orientation.signs 19 0x31423241423121b04230b120b210321042b621b6b143b43161b021b0b120b310b260b1606120) = box27034_5_gram462_run0 :=
  box27034_5_gram462_run0_eq

def box27034_5_gram462 : Tree 12 := .close 19 0x31423241423121b04230b120b210321042b621b6b143b43161b021b0b120b310b260b1606120
private theorem box27034_5_gram462_checked : box27034_5_gram462.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram458_right = true :=
  Tree.checkToFrom_close_eq box27034_5_gram462_run (by decide +kernel)

def box27034_5_gram458 : Tree 12 := .split 5 0xb210b143b310b430b120 0 6 (159249262494504) box27034_5_gram459 box27034_5_gram462
private theorem box27034_5_gram458_checked : box27034_5_gram458.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram442_right = true :=
  Tree.checkToFrom_split_eq box27034_5_gram458_run box27034_5_gram458_left_eq box27034_5_gram458_right_eq box27034_5_gram459_checked box27034_5_gram462_checked

def box27034_5_gram442 : Tree 12 := .split 0 0x0 0 11 (158603368043979) box27034_5_gram443 box27034_5_gram458
private theorem box27034_5_gram442_checked : box27034_5_gram442.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram404_right = true :=
  Tree.checkToFrom_split_eq box27034_5_gram442_run box27034_5_gram442_left_eq box27034_5_gram442_right_eq box27034_5_gram443_checked box27034_5_gram458_checked

def box27034_5_gram404 : Tree 12 := .split 1 0x6120 4 6 (-112494026408898) box27034_5_gram405 box27034_5_gram442
theorem box27034_5_gram404_checked : box27034_5_gram404.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram330_right = true :=
  Tree.checkToFrom_split_eq box27034_5_gram404_run box27034_5_gram404_left_eq box27034_5_gram404_right_eq box27034_5_gram405_checked box27034_5_gram442_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
