module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box03.Bounds

/-! # Gram checks for row 27031 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27031_3_gram405_run : box27031_3_gram347_right.bind (run row27031Orientation.signs 0 0x0) = box27031_3_gram347_right :=
  run_from_zero row27031Orientation.signs 0 box27031_3_gram347_right

private def box27031_3_gram405_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram347_right 0 0 0 7 (85181993922612) false).map Grid.toRows)
private def box27031_3_gram405_left : Option (Grid 12) := box27031_3_gram405_leftRows.map Grid.ofRows
private theorem box27031_3_gram405_left_eq : splitChild? row27031Orientation.signs box27031_3_gram347_right 0 0 0 7 (85181993922612) false = box27031_3_gram405_left := by decide +kernel

private def box27031_3_gram405_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram347_right 0 0 0 7 (85181993922612) true).map Grid.toRows)
private def box27031_3_gram405_right : Option (Grid 12) := box27031_3_gram405_rightRows.map Grid.ofRows
private theorem box27031_3_gram405_right_eq : splitChild? row27031Orientation.signs box27031_3_gram347_right 0 0 0 7 (85181993922612) true = box27031_3_gram405_right := by decide +kernel

private def box27031_3_gram406_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram405_left.bind (run row27031Orientation.signs 2 0x73407120))).map Grid.toRows)
private def box27031_3_gram406_run0 : Option (Grid 12) := box27031_3_gram406_run0Rows.map Grid.ofRows
private theorem box27031_3_gram406_run0_eq : (box27031_3_gram405_left.bind (run row27031Orientation.signs 2 0x73407120)) = box27031_3_gram406_run0 := by decide +kernel

private theorem box27031_3_gram406_run : box27031_3_gram405_left.bind (run row27031Orientation.signs 2 0x73407120) = box27031_3_gram406_run0 :=
  box27031_3_gram406_run0_eq

private def box27031_3_gram406_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram406_run0 0 0 0 10 (32721792207815) false).map Grid.toRows)
private def box27031_3_gram406_left : Option (Grid 12) := box27031_3_gram406_leftRows.map Grid.ofRows
private theorem box27031_3_gram406_left_eq : splitChild? row27031Orientation.signs box27031_3_gram406_run0 0 0 0 10 (32721792207815) false = box27031_3_gram406_left := by decide +kernel

private def box27031_3_gram406_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram406_run0 0 0 0 10 (32721792207815) true).map Grid.toRows)
private def box27031_3_gram406_right : Option (Grid 12) := box27031_3_gram406_rightRows.map Grid.ofRows
private theorem box27031_3_gram406_right_eq : splitChild? row27031Orientation.signs box27031_3_gram406_run0 0 0 0 10 (32721792207815) true = box27031_3_gram406_right := by decide +kernel

private def box27031_3_gram407_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram406_left.bind (run row27031Orientation.signs 3 0x87a080a3a430))).map Grid.toRows)
private def box27031_3_gram407_run0 : Option (Grid 12) := box27031_3_gram407_run0Rows.map Grid.ofRows
private theorem box27031_3_gram407_run0_eq : (box27031_3_gram406_left.bind (run row27031Orientation.signs 3 0x87a080a3a430)) = box27031_3_gram407_run0 := by decide +kernel

private theorem box27031_3_gram407_run : box27031_3_gram406_left.bind (run row27031Orientation.signs 3 0x87a080a3a430) = box27031_3_gram407_run0 :=
  box27031_3_gram407_run0_eq

private def box27031_3_gram407_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram407_run0 0 0 4 7 (-63937605559043) false).map Grid.toRows)
private def box27031_3_gram407_left : Option (Grid 12) := box27031_3_gram407_leftRows.map Grid.ofRows
private theorem box27031_3_gram407_left_eq : splitChild? row27031Orientation.signs box27031_3_gram407_run0 0 0 4 7 (-63937605559043) false = box27031_3_gram407_left := by decide +kernel

private def box27031_3_gram407_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram407_run0 0 0 4 7 (-63937605559043) true).map Grid.toRows)
private def box27031_3_gram407_right : Option (Grid 12) := box27031_3_gram407_rightRows.map Grid.ofRows
private theorem box27031_3_gram407_right_eq : splitChild? row27031Orientation.signs box27031_3_gram407_run0 0 0 4 7 (-63937605559043) true = box27031_3_gram407_right := by decide +kernel

private def box27031_3_gram408_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram407_left.bind (run row27031Orientation.signs 32 0x742042a970a892a74297a974a274423174a042a0a4802180a2708270874032108273804387a084a0a480213042103210804384a084707340213080a3734132a0a3407130a4977341a47073407140))).map Grid.toRows)
private def box27031_3_gram408_run0 : Option (Grid 12) := box27031_3_gram408_run0Rows.map Grid.ofRows
private theorem box27031_3_gram408_run0_eq : (box27031_3_gram407_left.bind (run row27031Orientation.signs 32 0x742042a970a892a74297a974a274423174a042a0a4802180a2708270874032108273804387a084a0a480213042103210804384a084707340213080a3734132a0a3407130a4977341a47073407140)) = box27031_3_gram408_run0 := by decide +kernel

private def box27031_3_gram408_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram408_run0.bind (run row27031Orientation.signs 7 0x742042a970a892a74297a974a274))).map Grid.toRows)
private def box27031_3_gram408_run32 : Option (Grid 12) := box27031_3_gram408_run32Rows.map Grid.ofRows
private theorem box27031_3_gram408_run32_eq : (box27031_3_gram408_run0.bind (run row27031Orientation.signs 7 0x742042a970a892a74297a974a274)) = box27031_3_gram408_run32 := by decide +kernel

private theorem box27031_3_gram408_run : box27031_3_gram407_left.bind (run row27031Orientation.signs 39 0x742042a970a892a74297a974a274423174a042a0a4802180a2708270874032108273804387a084a0a480213042103210804384a084707340213080a3734132a0a3407130a4977341a47073407140) = box27031_3_gram408_run32 :=
  run_from_eq row27031Orientation.signs 32 7 0x742042a970a892a74297a974a274423174a042a0a4802180a2708270874032108273804387a084a0a480213042103210804384a084707340213080a3734132a0a3407130a4977341a47073407140 box27031_3_gram408_run0_eq (box27031_3_gram408_run32_eq)

def box27031_3_gram408 : Tree 12 := .close 39 0x742042a970a892a74297a974a274423174a042a0a4802180a2708270874032108273804387a084a0a480213042103210804384a084707340213080a3734132a0a3407130a4977341a47073407140
private theorem box27031_3_gram408_checked : box27031_3_gram408.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram407_left = true :=
  Tree.checkToFrom_close_eq box27031_3_gram408_run (by decide +kernel)

private def box27031_3_gram409_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram407_right.bind (run row27031Orientation.signs 13 0x8074804387a187a08470a1407140713080437341a47084707140))).map Grid.toRows)
private def box27031_3_gram409_run0 : Option (Grid 12) := box27031_3_gram409_run0Rows.map Grid.ofRows
private theorem box27031_3_gram409_run0_eq : (box27031_3_gram407_right.bind (run row27031Orientation.signs 13 0x8074804387a187a08470a1407140713080437341a47084707140)) = box27031_3_gram409_run0 := by decide +kernel

private theorem box27031_3_gram409_run : box27031_3_gram407_right.bind (run row27031Orientation.signs 13 0x8074804387a187a08470a1407140713080437341a47084707140) = box27031_3_gram409_run0 :=
  box27031_3_gram409_run0_eq

def box27031_3_gram409 : Tree 12 := .close 13 0x8074804387a187a08470a1407140713080437341a47084707140
private theorem box27031_3_gram409_checked : box27031_3_gram409.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram407_right = true :=
  Tree.checkToFrom_close_eq box27031_3_gram409_run (by decide +kernel)

def box27031_3_gram407 : Tree 12 := .split 3 0x87a080a3a430 4 7 (-63937605559043) box27031_3_gram408 box27031_3_gram409
private theorem box27031_3_gram407_checked : box27031_3_gram407.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram406_left = true :=
  Tree.checkToFrom_split_eq box27031_3_gram407_run box27031_3_gram407_left_eq box27031_3_gram407_right_eq box27031_3_gram408_checked box27031_3_gram409_checked

private def box27031_3_gram410_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram406_right.bind (run row27031Orientation.signs 3 0x713073a0a430))).map Grid.toRows)
private def box27031_3_gram410_run0 : Option (Grid 12) := box27031_3_gram410_run0Rows.map Grid.ofRows
private theorem box27031_3_gram410_run0_eq : (box27031_3_gram406_right.bind (run row27031Orientation.signs 3 0x713073a0a430)) = box27031_3_gram410_run0 := by decide +kernel

private theorem box27031_3_gram410_run : box27031_3_gram406_right.bind (run row27031Orientation.signs 3 0x713073a0a430) = box27031_3_gram410_run0 :=
  box27031_3_gram410_run0_eq

private def box27031_3_gram410_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram410_run0 0 0 4 7 (-63937605559043) false).map Grid.toRows)
private def box27031_3_gram410_left : Option (Grid 12) := box27031_3_gram410_leftRows.map Grid.ofRows
private theorem box27031_3_gram410_left_eq : splitChild? row27031Orientation.signs box27031_3_gram410_run0 0 0 4 7 (-63937605559043) false = box27031_3_gram410_left := by decide +kernel

private def box27031_3_gram410_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram410_run0 0 0 4 7 (-63937605559043) true).map Grid.toRows)
private def box27031_3_gram410_right : Option (Grid 12) := box27031_3_gram410_rightRows.map Grid.ofRows
private theorem box27031_3_gram410_right_eq : splitChild? row27031Orientation.signs box27031_3_gram410_run0 0 0 4 7 (-63937605559043) true = box27031_3_gram410_right := by decide +kernel

private def box27031_3_gram411_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram410_left.bind (run row27031Orientation.signs 3 0x429773417140))).map Grid.toRows)
private def box27031_3_gram411_run0 : Option (Grid 12) := box27031_3_gram411_run0Rows.map Grid.ofRows
private theorem box27031_3_gram411_run0_eq : (box27031_3_gram410_left.bind (run row27031Orientation.signs 3 0x429773417140)) = box27031_3_gram411_run0 := by decide +kernel

private theorem box27031_3_gram411_run : box27031_3_gram410_left.bind (run row27031Orientation.signs 3 0x429773417140) = box27031_3_gram411_run0 :=
  box27031_3_gram411_run0_eq

private def box27031_3_gram411_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram411_run0 0 0 0 7 (51005129539627) false).map Grid.toRows)
private def box27031_3_gram411_left : Option (Grid 12) := box27031_3_gram411_leftRows.map Grid.ofRows
private theorem box27031_3_gram411_left_eq : splitChild? row27031Orientation.signs box27031_3_gram411_run0 0 0 0 7 (51005129539627) false = box27031_3_gram411_left := by decide +kernel

private def box27031_3_gram411_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram411_run0 0 0 0 7 (51005129539627) true).map Grid.toRows)
private def box27031_3_gram411_right : Option (Grid 12) := box27031_3_gram411_rightRows.map Grid.ofRows
private theorem box27031_3_gram411_right_eq : splitChild? row27031Orientation.signs box27031_3_gram411_run0 0 0 0 7 (51005129539627) true = box27031_3_gram411_right := by decide +kernel

private def box27031_3_gram412_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram411_left.bind (run row27031Orientation.signs 12 0x429792744231743021307320321021303210213032707340))).map Grid.toRows)
private def box27031_3_gram412_run0 : Option (Grid 12) := box27031_3_gram412_run0Rows.map Grid.ofRows
private theorem box27031_3_gram412_run0_eq : (box27031_3_gram411_left.bind (run row27031Orientation.signs 12 0x429792744231743021307320321021303210213032707340)) = box27031_3_gram412_run0 := by decide +kernel

private theorem box27031_3_gram412_run : box27031_3_gram411_left.bind (run row27031Orientation.signs 12 0x429792744231743021307320321021303210213032707340) = box27031_3_gram412_run0 :=
  box27031_3_gram412_run0_eq

def box27031_3_gram412 : Tree 12 := .close 12 0x429792744231743021307320321021303210213032707340
private theorem box27031_3_gram412_checked : box27031_3_gram412.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram411_left = true :=
  Tree.checkToFrom_close_eq box27031_3_gram412_run (by decide +kernel)

private def box27031_3_gram413_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram411_right.bind (run row27031Orientation.signs 12 0x423150212130a32032102130321021309174327073407140))).map Grid.toRows)
private def box27031_3_gram413_run0 : Option (Grid 12) := box27031_3_gram413_run0Rows.map Grid.ofRows
private theorem box27031_3_gram413_run0_eq : (box27031_3_gram411_right.bind (run row27031Orientation.signs 12 0x423150212130a32032102130321021309174327073407140)) = box27031_3_gram413_run0 := by decide +kernel

private theorem box27031_3_gram413_run : box27031_3_gram411_right.bind (run row27031Orientation.signs 12 0x423150212130a32032102130321021309174327073407140) = box27031_3_gram413_run0 :=
  box27031_3_gram413_run0_eq

private def box27031_3_gram413_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram413_run0 0 0 0 10 (56520534105221) false).map Grid.toRows)
private def box27031_3_gram413_left : Option (Grid 12) := box27031_3_gram413_leftRows.map Grid.ofRows
private theorem box27031_3_gram413_left_eq : splitChild? row27031Orientation.signs box27031_3_gram413_run0 0 0 0 10 (56520534105221) false = box27031_3_gram413_left := by decide +kernel

private def box27031_3_gram413_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram413_run0 0 0 0 10 (56520534105221) true).map Grid.toRows)
private def box27031_3_gram413_right : Option (Grid 12) := box27031_3_gram413_rightRows.map Grid.ofRows
private theorem box27031_3_gram413_right_eq : splitChild? row27031Orientation.signs box27031_3_gram413_run0 0 0 0 10 (56520534105221) true = box27031_3_gram413_right := by decide +kernel

private def box27031_3_gram414_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram413_left.bind (run row27031Orientation.signs 22 0x32403210429792a121404297a97492a1a480a180a974a483804384a08470807387a080a3a340a140a470a270))).map Grid.toRows)
private def box27031_3_gram414_run0 : Option (Grid 12) := box27031_3_gram414_run0Rows.map Grid.ofRows
private theorem box27031_3_gram414_run0_eq : (box27031_3_gram413_left.bind (run row27031Orientation.signs 22 0x32403210429792a121404297a97492a1a480a180a974a483804384a08470807387a080a3a340a140a470a270)) = box27031_3_gram414_run0 := by decide +kernel

private theorem box27031_3_gram414_run : box27031_3_gram413_left.bind (run row27031Orientation.signs 22 0x32403210429792a121404297a97492a1a480a180a974a483804384a08470807387a080a3a340a140a470a270) = box27031_3_gram414_run0 :=
  box27031_3_gram414_run0_eq

def box27031_3_gram414 : Tree 12 := .close 22 0x32403210429792a121404297a97492a1a480a180a974a483804384a08470807387a080a3a340a140a470a270
private theorem box27031_3_gram414_checked : box27031_3_gram414.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram413_left = true :=
  Tree.checkToFrom_close_eq box27031_3_gram414_run (by decide +kernel)

private def box27031_3_gram415_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram413_right.bind (run row27031Orientation.signs 13 0x7420429792a4a974a45154a0a14092a7a974a451a470a270a120))).map Grid.toRows)
private def box27031_3_gram415_run0 : Option (Grid 12) := box27031_3_gram415_run0Rows.map Grid.ofRows
private theorem box27031_3_gram415_run0_eq : (box27031_3_gram413_right.bind (run row27031Orientation.signs 13 0x7420429792a4a974a45154a0a14092a7a974a451a470a270a120)) = box27031_3_gram415_run0 := by decide +kernel

private theorem box27031_3_gram415_run : box27031_3_gram413_right.bind (run row27031Orientation.signs 13 0x7420429792a4a974a45154a0a14092a7a974a451a470a270a120) = box27031_3_gram415_run0 :=
  box27031_3_gram415_run0_eq

def box27031_3_gram415 : Tree 12 := .close 13 0x7420429792a4a974a45154a0a14092a7a974a451a470a270a120
private theorem box27031_3_gram415_checked : box27031_3_gram415.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram413_right = true :=
  Tree.checkToFrom_close_eq box27031_3_gram415_run (by decide +kernel)

def box27031_3_gram413 : Tree 12 := .split 12 0x423150212130a32032102130321021309174327073407140 0 10 (56520534105221) box27031_3_gram414 box27031_3_gram415
private theorem box27031_3_gram413_checked : box27031_3_gram413.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram411_right = true :=
  Tree.checkToFrom_split_eq box27031_3_gram413_run box27031_3_gram413_left_eq box27031_3_gram413_right_eq box27031_3_gram414_checked box27031_3_gram415_checked

def box27031_3_gram411 : Tree 12 := .split 3 0x429773417140 0 7 (51005129539627) box27031_3_gram412 box27031_3_gram413
private theorem box27031_3_gram411_checked : box27031_3_gram411.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram410_left = true :=
  Tree.checkToFrom_split_eq box27031_3_gram411_run box27031_3_gram411_left_eq box27031_3_gram411_right_eq box27031_3_gram412_checked box27031_3_gram413_checked

private def box27031_3_gram416_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram410_right.bind (run row27031Orientation.signs 22 0x9143934191439341213032109143934191439341903121309143904393419143934132707340917473417140))).map Grid.toRows)
private def box27031_3_gram416_run0 : Option (Grid 12) := box27031_3_gram416_run0Rows.map Grid.ofRows
private theorem box27031_3_gram416_run0_eq : (box27031_3_gram410_right.bind (run row27031Orientation.signs 22 0x9143934191439341213032109143934191439341903121309143904393419143934132707340917473417140)) = box27031_3_gram416_run0 := by decide +kernel

private theorem box27031_3_gram416_run : box27031_3_gram410_right.bind (run row27031Orientation.signs 22 0x9143934191439341213032109143934191439341903121309143904393419143934132707340917473417140) = box27031_3_gram416_run0 :=
  box27031_3_gram416_run0_eq

private def box27031_3_gram416_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram416_run0 0 0 0 7 (51005129539627) false).map Grid.toRows)
private def box27031_3_gram416_left : Option (Grid 12) := box27031_3_gram416_leftRows.map Grid.ofRows
private theorem box27031_3_gram416_left_eq : splitChild? row27031Orientation.signs box27031_3_gram416_run0 0 0 0 7 (51005129539627) false = box27031_3_gram416_left := by decide +kernel

private def box27031_3_gram416_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram416_run0 0 0 0 7 (51005129539627) true).map Grid.toRows)
private def box27031_3_gram416_right : Option (Grid 12) := box27031_3_gram416_rightRows.map Grid.ofRows
private theorem box27031_3_gram416_right_eq : splitChild? row27031Orientation.signs box27031_3_gram416_run0 0 0 0 7 (51005129539627) true = box27031_3_gram416_right := by decide +kernel

private def box27031_3_gram417_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram416_left.bind (run row27031Orientation.signs 6 0x704370323270734073203210))).map Grid.toRows)
private def box27031_3_gram417_run0 : Option (Grid 12) := box27031_3_gram417_run0Rows.map Grid.ofRows
private theorem box27031_3_gram417_run0_eq : (box27031_3_gram416_left.bind (run row27031Orientation.signs 6 0x704370323270734073203210)) = box27031_3_gram417_run0 := by decide +kernel

private theorem box27031_3_gram417_run : box27031_3_gram416_left.bind (run row27031Orientation.signs 6 0x704370323270734073203210) = box27031_3_gram417_run0 :=
  box27031_3_gram417_run0_eq

def box27031_3_gram417 : Tree 12 := .close 6 0x704370323270734073203210
private theorem box27031_3_gram417_checked : box27031_3_gram417.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram416_left = true :=
  Tree.checkToFrom_close_eq box27031_3_gram417_run (by decide +kernel)

private def box27031_3_gram418_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram416_right.bind (run row27031Orientation.signs 3 0x907290419231))).map Grid.toRows)
private def box27031_3_gram418_run0 : Option (Grid 12) := box27031_3_gram418_run0Rows.map Grid.ofRows
private theorem box27031_3_gram418_run0_eq : (box27031_3_gram416_right.bind (run row27031Orientation.signs 3 0x907290419231)) = box27031_3_gram418_run0 := by decide +kernel

private theorem box27031_3_gram418_run : box27031_3_gram416_right.bind (run row27031Orientation.signs 3 0x907290419231) = box27031_3_gram418_run0 :=
  box27031_3_gram418_run0_eq

def box27031_3_gram418 : Tree 12 := .close 3 0x907290419231
private theorem box27031_3_gram418_checked : box27031_3_gram418.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram416_right = true :=
  Tree.checkToFrom_close_eq box27031_3_gram418_run (by decide +kernel)

def box27031_3_gram416 : Tree 12 := .split 22 0x9143934191439341213032109143934191439341903121309143904393419143934132707340917473417140 0 7 (51005129539627) box27031_3_gram417 box27031_3_gram418
private theorem box27031_3_gram416_checked : box27031_3_gram416.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram410_right = true :=
  Tree.checkToFrom_split_eq box27031_3_gram416_run box27031_3_gram416_left_eq box27031_3_gram416_right_eq box27031_3_gram417_checked box27031_3_gram418_checked

def box27031_3_gram410 : Tree 12 := .split 3 0x713073a0a430 4 7 (-63937605559043) box27031_3_gram411 box27031_3_gram416
private theorem box27031_3_gram410_checked : box27031_3_gram410.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram406_right = true :=
  Tree.checkToFrom_split_eq box27031_3_gram410_run box27031_3_gram410_left_eq box27031_3_gram410_right_eq box27031_3_gram411_checked box27031_3_gram416_checked

def box27031_3_gram406 : Tree 12 := .split 2 0x73407120 0 10 (32721792207815) box27031_3_gram407 box27031_3_gram410
private theorem box27031_3_gram406_checked : box27031_3_gram406.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram405_left = true :=
  Tree.checkToFrom_split_eq box27031_3_gram406_run box27031_3_gram406_left_eq box27031_3_gram406_right_eq box27031_3_gram407_checked box27031_3_gram410_checked

private theorem box27031_3_gram419_run : box27031_3_gram405_right.bind (run row27031Orientation.signs 0 0x0) = box27031_3_gram405_right :=
  run_from_zero row27031Orientation.signs 0 box27031_3_gram405_right

private def box27031_3_gram419_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram405_right 0 0 0 10 (32721792207815) false).map Grid.toRows)
private def box27031_3_gram419_left : Option (Grid 12) := box27031_3_gram419_leftRows.map Grid.ofRows
private theorem box27031_3_gram419_left_eq : splitChild? row27031Orientation.signs box27031_3_gram405_right 0 0 0 10 (32721792207815) false = box27031_3_gram419_left := by decide +kernel

private def box27031_3_gram419_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram405_right 0 0 0 10 (32721792207815) true).map Grid.toRows)
private def box27031_3_gram419_right : Option (Grid 12) := box27031_3_gram419_rightRows.map Grid.ofRows
private theorem box27031_3_gram419_right_eq : splitChild? row27031Orientation.signs box27031_3_gram405_right 0 0 0 10 (32721792207815) true = box27031_3_gram419_right := by decide +kernel

private def box27031_3_gram420_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram419_left.bind (run row27031Orientation.signs 5 0x80a370a273a0a430a310))).map Grid.toRows)
private def box27031_3_gram420_run0 : Option (Grid 12) := box27031_3_gram420_run0Rows.map Grid.ofRows
private theorem box27031_3_gram420_run0_eq : (box27031_3_gram419_left.bind (run row27031Orientation.signs 5 0x80a370a273a0a430a310)) = box27031_3_gram420_run0 := by decide +kernel

private theorem box27031_3_gram420_run : box27031_3_gram419_left.bind (run row27031Orientation.signs 5 0x80a370a273a0a430a310) = box27031_3_gram420_run0 :=
  box27031_3_gram420_run0_eq

private def box27031_3_gram420_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram420_run0 0 0 4 7 (-63937605559043) false).map Grid.toRows)
private def box27031_3_gram420_left : Option (Grid 12) := box27031_3_gram420_leftRows.map Grid.ofRows
private theorem box27031_3_gram420_left_eq : splitChild? row27031Orientation.signs box27031_3_gram420_run0 0 0 4 7 (-63937605559043) false = box27031_3_gram420_left := by decide +kernel

private def box27031_3_gram420_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram420_run0 0 0 4 7 (-63937605559043) true).map Grid.toRows)
private def box27031_3_gram420_right : Option (Grid 12) := box27031_3_gram420_rightRows.map Grid.ofRows
private theorem box27031_3_gram420_right_eq : splitChild? row27031Orientation.signs box27031_3_gram420_run0 0 0 4 7 (-63937605559043) true = box27031_3_gram420_right := by decide +kernel

private def box27031_3_gram421_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram420_left.bind (run row27031Orientation.signs 2 0x42977340))).map Grid.toRows)
private def box27031_3_gram421_run0 : Option (Grid 12) := box27031_3_gram421_run0Rows.map Grid.ofRows
private theorem box27031_3_gram421_run0_eq : (box27031_3_gram420_left.bind (run row27031Orientation.signs 2 0x42977340)) = box27031_3_gram421_run0 := by decide +kernel

private theorem box27031_3_gram421_run : box27031_3_gram420_left.bind (run row27031Orientation.signs 2 0x42977340) = box27031_3_gram421_run0 :=
  box27031_3_gram421_run0_eq

private def box27031_3_gram421_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram421_run0 0 0 0 7 (118647205940265) false).map Grid.toRows)
private def box27031_3_gram421_left : Option (Grid 12) := box27031_3_gram421_leftRows.map Grid.ofRows
private theorem box27031_3_gram421_left_eq : splitChild? row27031Orientation.signs box27031_3_gram421_run0 0 0 0 7 (118647205940265) false = box27031_3_gram421_left := by decide +kernel

private def box27031_3_gram421_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram421_run0 0 0 0 7 (118647205940265) true).map Grid.toRows)
private def box27031_3_gram421_right : Option (Grid 12) := box27031_3_gram421_rightRows.map Grid.ofRows
private theorem box27031_3_gram421_right_eq : splitChild? row27031Orientation.signs box27031_3_gram421_run0 0 0 0 7 (118647205940265) true = box27031_3_gram421_right := by decide +kernel

private def box27031_3_gram422_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram421_left.bind (run row27031Orientation.signs 6 0x917442a0a470a27071407130))).map Grid.toRows)
private def box27031_3_gram422_run0 : Option (Grid 12) := box27031_3_gram422_run0Rows.map Grid.ofRows
private theorem box27031_3_gram422_run0_eq : (box27031_3_gram421_left.bind (run row27031Orientation.signs 6 0x917442a0a470a27071407130)) = box27031_3_gram422_run0 := by decide +kernel

private theorem box27031_3_gram422_run : box27031_3_gram421_left.bind (run row27031Orientation.signs 6 0x917442a0a470a27071407130) = box27031_3_gram422_run0 :=
  box27031_3_gram422_run0_eq

private def box27031_3_gram422_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram422_run0 0 0 0 10 (8923050310409) false).map Grid.toRows)
private def box27031_3_gram422_left : Option (Grid 12) := box27031_3_gram422_leftRows.map Grid.ofRows
private theorem box27031_3_gram422_left_eq : splitChild? row27031Orientation.signs box27031_3_gram422_run0 0 0 0 10 (8923050310409) false = box27031_3_gram422_left := by decide +kernel

private def box27031_3_gram422_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram422_run0 0 0 0 10 (8923050310409) true).map Grid.toRows)
private def box27031_3_gram422_right : Option (Grid 12) := box27031_3_gram422_rightRows.map Grid.ofRows
private theorem box27031_3_gram422_right_eq : splitChild? row27031Orientation.signs box27031_3_gram422_run0 0 0 0 10 (8923050310409) true = box27031_3_gram422_right := by decide +kernel

private def box27031_3_gram423_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram422_left.bind (run row27031Orientation.signs 6 0x7420429792a1a97121a0a140))).map Grid.toRows)
private def box27031_3_gram423_run0 : Option (Grid 12) := box27031_3_gram423_run0Rows.map Grid.ofRows
private theorem box27031_3_gram423_run0_eq : (box27031_3_gram422_left.bind (run row27031Orientation.signs 6 0x7420429792a1a97121a0a140)) = box27031_3_gram423_run0 := by decide +kernel

private theorem box27031_3_gram423_run : box27031_3_gram422_left.bind (run row27031Orientation.signs 6 0x7420429792a1a97121a0a140) = box27031_3_gram423_run0 :=
  box27031_3_gram423_run0_eq

def box27031_3_gram423 : Tree 12 := .close 6 0x7420429792a1a97121a0a140
private theorem box27031_3_gram423_checked : box27031_3_gram423.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram422_left = true :=
  Tree.checkToFrom_close_eq box27031_3_gram423_run (by decide +kernel)

private def box27031_3_gram424_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram422_right.bind (run row27031Orientation.signs 7 0x7420429792a1a97121a0a270a140))).map Grid.toRows)
private def box27031_3_gram424_run0 : Option (Grid 12) := box27031_3_gram424_run0Rows.map Grid.ofRows
private theorem box27031_3_gram424_run0_eq : (box27031_3_gram422_right.bind (run row27031Orientation.signs 7 0x7420429792a1a97121a0a270a140)) = box27031_3_gram424_run0 := by decide +kernel

private theorem box27031_3_gram424_run : box27031_3_gram422_right.bind (run row27031Orientation.signs 7 0x7420429792a1a97121a0a270a140) = box27031_3_gram424_run0 :=
  box27031_3_gram424_run0_eq

def box27031_3_gram424 : Tree 12 := .close 7 0x7420429792a1a97121a0a270a140
private theorem box27031_3_gram424_checked : box27031_3_gram424.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram422_right = true :=
  Tree.checkToFrom_close_eq box27031_3_gram424_run (by decide +kernel)

def box27031_3_gram422 : Tree 12 := .split 6 0x917442a0a470a27071407130 0 10 (8923050310409) box27031_3_gram423 box27031_3_gram424
private theorem box27031_3_gram422_checked : box27031_3_gram422.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram421_left = true :=
  Tree.checkToFrom_split_eq box27031_3_gram422_run box27031_3_gram422_left_eq box27031_3_gram422_right_eq box27031_3_gram423_checked box27031_3_gram424_checked

private def box27031_3_gram425_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram421_right.bind (run row27031Orientation.signs 17 0x74204297927442979274427042314230213070a2a2703270734073417140713073a0))).map Grid.toRows)
private def box27031_3_gram425_run0 : Option (Grid 12) := box27031_3_gram425_run0Rows.map Grid.ofRows
private theorem box27031_3_gram425_run0_eq : (box27031_3_gram421_right.bind (run row27031Orientation.signs 17 0x74204297927442979274427042314230213070a2a2703270734073417140713073a0)) = box27031_3_gram425_run0 := by decide +kernel

private theorem box27031_3_gram425_run : box27031_3_gram421_right.bind (run row27031Orientation.signs 17 0x74204297927442979274427042314230213070a2a2703270734073417140713073a0) = box27031_3_gram425_run0 :=
  box27031_3_gram425_run0_eq

def box27031_3_gram425 : Tree 12 := .close 17 0x74204297927442979274427042314230213070a2a2703270734073417140713073a0
private theorem box27031_3_gram425_checked : box27031_3_gram425.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram421_right = true :=
  Tree.checkToFrom_close_eq box27031_3_gram425_run (by decide +kernel)

def box27031_3_gram421 : Tree 12 := .split 2 0x42977340 0 7 (118647205940265) box27031_3_gram422 box27031_3_gram425
private theorem box27031_3_gram421_checked : box27031_3_gram421.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram420_left = true :=
  Tree.checkToFrom_split_eq box27031_3_gram421_run box27031_3_gram421_left_eq box27031_3_gram421_right_eq box27031_3_gram422_checked box27031_3_gram425_checked

private theorem box27031_3_gram426_run : box27031_3_gram420_right.bind (run row27031Orientation.signs 0 0x0) = box27031_3_gram420_right :=
  run_from_zero row27031Orientation.signs 0 box27031_3_gram420_right

private def box27031_3_gram426_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram420_right 0 0 0 7 (118647205940265) false).map Grid.toRows)
private def box27031_3_gram426_left : Option (Grid 12) := box27031_3_gram426_leftRows.map Grid.ofRows
private theorem box27031_3_gram426_left_eq : splitChild? row27031Orientation.signs box27031_3_gram420_right 0 0 0 7 (118647205940265) false = box27031_3_gram426_left := by decide +kernel

private def box27031_3_gram426_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram420_right 0 0 0 7 (118647205940265) true).map Grid.toRows)
private def box27031_3_gram426_right : Option (Grid 12) := box27031_3_gram426_rightRows.map Grid.ofRows
private theorem box27031_3_gram426_right_eq : splitChild? row27031Orientation.signs box27031_3_gram420_right 0 0 0 7 (118647205940265) true = box27031_3_gram426_right := by decide +kernel

private def box27031_3_gram427_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram426_left.bind (run row27031Orientation.signs 32 0x9084907498438043907292a184a074a021a0a480a180a140a974a48391438043934184a0a470a430a483807391438471934187a0a37073409174804384717341a27071407130))).map Grid.toRows)
private def box27031_3_gram427_run0 : Option (Grid 12) := box27031_3_gram427_run0Rows.map Grid.ofRows
private theorem box27031_3_gram427_run0_eq : (box27031_3_gram426_left.bind (run row27031Orientation.signs 32 0x9084907498438043907292a184a074a021a0a480a180a140a974a48391438043934184a0a470a430a483807391438471934187a0a37073409174804384717341a27071407130)) = box27031_3_gram427_run0 := by decide +kernel

private def box27031_3_gram427_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram427_run0.bind (run row27031Orientation.signs 3 0x908490749843))).map Grid.toRows)
private def box27031_3_gram427_run32 : Option (Grid 12) := box27031_3_gram427_run32Rows.map Grid.ofRows
private theorem box27031_3_gram427_run32_eq : (box27031_3_gram427_run0.bind (run row27031Orientation.signs 3 0x908490749843)) = box27031_3_gram427_run32 := by decide +kernel

private theorem box27031_3_gram427_run : box27031_3_gram426_left.bind (run row27031Orientation.signs 35 0x9084907498438043907292a184a074a021a0a480a180a140a974a48391438043934184a0a470a430a483807391438471934187a0a37073409174804384717341a27071407130) = box27031_3_gram427_run32 :=
  run_from_eq row27031Orientation.signs 32 3 0x9084907498438043907292a184a074a021a0a480a180a140a974a48391438043934184a0a470a430a483807391438471934187a0a37073409174804384717341a27071407130 box27031_3_gram427_run0_eq (box27031_3_gram427_run32_eq)

def box27031_3_gram427 : Tree 12 := .close 35 0x9084907498438043907292a184a074a021a0a480a180a140a974a48391438043934184a0a470a430a483807391438471934187a0a37073409174804384717341a27071407130
private theorem box27031_3_gram427_checked : box27031_3_gram427.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram426_left = true :=
  Tree.checkToFrom_close_eq box27031_3_gram427_run (by decide +kernel)

private def box27031_3_gram428_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram426_right.bind (run row27031Orientation.signs 9 0x423032707340804384717341714071307320))).map Grid.toRows)
private def box27031_3_gram428_run0 : Option (Grid 12) := box27031_3_gram428_run0Rows.map Grid.ofRows
private theorem box27031_3_gram428_run0_eq : (box27031_3_gram426_right.bind (run row27031Orientation.signs 9 0x423032707340804384717341714071307320)) = box27031_3_gram428_run0 := by decide +kernel

private theorem box27031_3_gram428_run : box27031_3_gram426_right.bind (run row27031Orientation.signs 9 0x423032707340804384717341714071307320) = box27031_3_gram428_run0 :=
  box27031_3_gram428_run0_eq

private def box27031_3_gram428_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram428_run0 0 0 0 10 (8923050310409) false).map Grid.toRows)
private def box27031_3_gram428_left : Option (Grid 12) := box27031_3_gram428_leftRows.map Grid.ofRows
private theorem box27031_3_gram428_left_eq : splitChild? row27031Orientation.signs box27031_3_gram428_run0 0 0 0 10 (8923050310409) false = box27031_3_gram428_left := by decide +kernel

private def box27031_3_gram428_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram428_run0 0 0 0 10 (8923050310409) true).map Grid.toRows)
private def box27031_3_gram428_right : Option (Grid 12) := box27031_3_gram428_rightRows.map Grid.ofRows
private theorem box27031_3_gram428_right_eq : splitChild? row27031Orientation.signs box27031_3_gram428_run0 0 0 0 10 (8923050310409) true = box27031_3_gram428_right := by decide +kernel

private def box27031_3_gram429_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram428_left.bind (run row27031Orientation.signs 20 0xa094a9749074907274a0a4809274804384a0a4704270a430804370a2847187a042a0a370a270a410))).map Grid.toRows)
private def box27031_3_gram429_run0 : Option (Grid 12) := box27031_3_gram429_run0Rows.map Grid.ofRows
private theorem box27031_3_gram429_run0_eq : (box27031_3_gram428_left.bind (run row27031Orientation.signs 20 0xa094a9749074907274a0a4809274804384a0a4704270a430804370a2847187a042a0a370a270a410)) = box27031_3_gram429_run0 := by decide +kernel

private theorem box27031_3_gram429_run : box27031_3_gram428_left.bind (run row27031Orientation.signs 20 0xa094a9749074907274a0a4809274804384a0a4704270a430804370a2847187a042a0a370a270a410) = box27031_3_gram429_run0 :=
  box27031_3_gram429_run0_eq

def box27031_3_gram429 : Tree 12 := .close 20 0xa094a9749074907274a0a4809274804384a0a4704270a430804370a2847187a042a0a370a270a410
private theorem box27031_3_gram429_checked : box27031_3_gram429.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram428_left = true :=
  Tree.checkToFrom_close_eq box27031_3_gram429_run (by decide +kernel)

private def box27031_3_gram430_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram428_right.bind (run row27031Orientation.signs 17 0x31949172927421a0a1804270a1407140807370a242a0a470a270734070a2a270a430))).map Grid.toRows)
private def box27031_3_gram430_run0 : Option (Grid 12) := box27031_3_gram430_run0Rows.map Grid.ofRows
private theorem box27031_3_gram430_run0_eq : (box27031_3_gram428_right.bind (run row27031Orientation.signs 17 0x31949172927421a0a1804270a1407140807370a242a0a470a270734070a2a270a430)) = box27031_3_gram430_run0 := by decide +kernel

private theorem box27031_3_gram430_run : box27031_3_gram428_right.bind (run row27031Orientation.signs 17 0x31949172927421a0a1804270a1407140807370a242a0a470a270734070a2a270a430) = box27031_3_gram430_run0 :=
  box27031_3_gram430_run0_eq

def box27031_3_gram430 : Tree 12 := .close 17 0x31949172927421a0a1804270a1407140807370a242a0a470a270734070a2a270a430
private theorem box27031_3_gram430_checked : box27031_3_gram430.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram428_right = true :=
  Tree.checkToFrom_close_eq box27031_3_gram430_run (by decide +kernel)

def box27031_3_gram428 : Tree 12 := .split 9 0x423032707340804384717341714071307320 0 10 (8923050310409) box27031_3_gram429 box27031_3_gram430
private theorem box27031_3_gram428_checked : box27031_3_gram428.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram426_right = true :=
  Tree.checkToFrom_split_eq box27031_3_gram428_run box27031_3_gram428_left_eq box27031_3_gram428_right_eq box27031_3_gram429_checked box27031_3_gram430_checked

def box27031_3_gram426 : Tree 12 := .split 0 0x0 0 7 (118647205940265) box27031_3_gram427 box27031_3_gram428
private theorem box27031_3_gram426_checked : box27031_3_gram426.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram420_right = true :=
  Tree.checkToFrom_split_eq box27031_3_gram426_run box27031_3_gram426_left_eq box27031_3_gram426_right_eq box27031_3_gram427_checked box27031_3_gram428_checked

def box27031_3_gram420 : Tree 12 := .split 5 0x80a370a273a0a430a310 4 7 (-63937605559043) box27031_3_gram421 box27031_3_gram426
private theorem box27031_3_gram420_checked : box27031_3_gram420.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram419_left = true :=
  Tree.checkToFrom_split_eq box27031_3_gram420_run box27031_3_gram420_left_eq box27031_3_gram420_right_eq box27031_3_gram421_checked box27031_3_gram426_checked

private def box27031_3_gram431_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram419_right.bind (run row27031Orientation.signs 9 0x4210321070a2a2707130213070a273a032a0))).map Grid.toRows)
private def box27031_3_gram431_run0 : Option (Grid 12) := box27031_3_gram431_run0Rows.map Grid.ofRows
private theorem box27031_3_gram431_run0_eq : (box27031_3_gram419_right.bind (run row27031Orientation.signs 9 0x4210321070a2a2707130213070a273a032a0)) = box27031_3_gram431_run0 := by decide +kernel

private theorem box27031_3_gram431_run : box27031_3_gram419_right.bind (run row27031Orientation.signs 9 0x4210321070a2a2707130213070a273a032a0) = box27031_3_gram431_run0 :=
  box27031_3_gram431_run0_eq

private def box27031_3_gram431_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram431_run0 0 0 4 7 (-63937605559043) false).map Grid.toRows)
private def box27031_3_gram431_left : Option (Grid 12) := box27031_3_gram431_leftRows.map Grid.ofRows
private theorem box27031_3_gram431_left_eq : splitChild? row27031Orientation.signs box27031_3_gram431_run0 0 0 4 7 (-63937605559043) false = box27031_3_gram431_left := by decide +kernel

private def box27031_3_gram431_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram431_run0 0 0 4 7 (-63937605559043) true).map Grid.toRows)
private def box27031_3_gram431_right : Option (Grid 12) := box27031_3_gram431_rightRows.map Grid.ofRows
private theorem box27031_3_gram431_right_eq : splitChild? row27031Orientation.signs box27031_3_gram431_run0 0 0 4 7 (-63937605559043) true = box27031_3_gram431_right := by decide +kernel

private def box27031_3_gram432_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram431_left.bind (run row27031Orientation.signs 1 0x4297))).map Grid.toRows)
private def box27031_3_gram432_run0 : Option (Grid 12) := box27031_3_gram432_run0Rows.map Grid.ofRows
private theorem box27031_3_gram432_run0_eq : (box27031_3_gram431_left.bind (run row27031Orientation.signs 1 0x4297)) = box27031_3_gram432_run0 := by decide +kernel

private theorem box27031_3_gram432_run : box27031_3_gram431_left.bind (run row27031Orientation.signs 1 0x4297) = box27031_3_gram432_run0 :=
  box27031_3_gram432_run0_eq

private def box27031_3_gram432_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram432_run0 0 0 0 10 (56520534105221) false).map Grid.toRows)
private def box27031_3_gram432_left : Option (Grid 12) := box27031_3_gram432_leftRows.map Grid.ofRows
private theorem box27031_3_gram432_left_eq : splitChild? row27031Orientation.signs box27031_3_gram432_run0 0 0 0 10 (56520534105221) false = box27031_3_gram432_left := by decide +kernel

private def box27031_3_gram432_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram432_run0 0 0 0 10 (56520534105221) true).map Grid.toRows)
private def box27031_3_gram432_right : Option (Grid 12) := box27031_3_gram432_rightRows.map Grid.ofRows
private theorem box27031_3_gram432_right_eq : splitChild? row27031Orientation.signs box27031_3_gram432_run0 0 0 0 10 (56520534105221) true = box27031_3_gram432_right := by decide +kernel

private def box27031_3_gram433_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram432_left.bind (run row27031Orientation.signs 6 0x42a0a470a27070a2a270a430))).map Grid.toRows)
private def box27031_3_gram433_run0 : Option (Grid 12) := box27031_3_gram433_run0Rows.map Grid.ofRows
private theorem box27031_3_gram433_run0_eq : (box27031_3_gram432_left.bind (run row27031Orientation.signs 6 0x42a0a470a27070a2a270a430)) = box27031_3_gram433_run0 := by decide +kernel

private theorem box27031_3_gram433_run : box27031_3_gram432_left.bind (run row27031Orientation.signs 6 0x42a0a470a27070a2a270a430) = box27031_3_gram433_run0 :=
  box27031_3_gram433_run0_eq

private def box27031_3_gram433_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram433_run0 0 0 4 7 (-87492275760244) false).map Grid.toRows)
private def box27031_3_gram433_left : Option (Grid 12) := box27031_3_gram433_leftRows.map Grid.ofRows
private theorem box27031_3_gram433_left_eq : splitChild? row27031Orientation.signs box27031_3_gram433_run0 0 0 4 7 (-87492275760244) false = box27031_3_gram433_left := by decide +kernel

private def box27031_3_gram433_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram433_run0 0 0 4 7 (-87492275760244) true).map Grid.toRows)
private def box27031_3_gram433_right : Option (Grid 12) := box27031_3_gram433_rightRows.map Grid.ofRows
private theorem box27031_3_gram433_right_eq : splitChild? row27031Orientation.signs box27031_3_gram433_run0 0 0 4 7 (-87492275760244) true = box27031_3_gram433_right := by decide +kernel

private def box27031_3_gram434_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram433_left.bind (run row27031Orientation.signs 4 0x7420429792744270))).map Grid.toRows)
private def box27031_3_gram434_run0 : Option (Grid 12) := box27031_3_gram434_run0Rows.map Grid.ofRows
private theorem box27031_3_gram434_run0_eq : (box27031_3_gram433_left.bind (run row27031Orientation.signs 4 0x7420429792744270)) = box27031_3_gram434_run0 := by decide +kernel

private theorem box27031_3_gram434_run : box27031_3_gram433_left.bind (run row27031Orientation.signs 4 0x7420429792744270) = box27031_3_gram434_run0 :=
  box27031_3_gram434_run0_eq

def box27031_3_gram434 : Tree 12 := .close 4 0x7420429792744270
private theorem box27031_3_gram434_checked : box27031_3_gram434.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram433_left = true :=
  Tree.checkToFrom_close_eq box27031_3_gram434_run (by decide +kernel)

private def box27031_3_gram435_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram433_right.bind (run row27031Orientation.signs 4 0x7420429792744270))).map Grid.toRows)
private def box27031_3_gram435_run0 : Option (Grid 12) := box27031_3_gram435_run0Rows.map Grid.ofRows
private theorem box27031_3_gram435_run0_eq : (box27031_3_gram433_right.bind (run row27031Orientation.signs 4 0x7420429792744270)) = box27031_3_gram435_run0 := by decide +kernel

private theorem box27031_3_gram435_run : box27031_3_gram433_right.bind (run row27031Orientation.signs 4 0x7420429792744270) = box27031_3_gram435_run0 :=
  box27031_3_gram435_run0_eq

def box27031_3_gram435 : Tree 12 := .close 4 0x7420429792744270
private theorem box27031_3_gram435_checked : box27031_3_gram435.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram433_right = true :=
  Tree.checkToFrom_close_eq box27031_3_gram435_run (by decide +kernel)

def box27031_3_gram433 : Tree 12 := .split 6 0x42a0a470a27070a2a270a430 4 7 (-87492275760244) box27031_3_gram434 box27031_3_gram435
private theorem box27031_3_gram433_checked : box27031_3_gram433.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram432_left = true :=
  Tree.checkToFrom_split_eq box27031_3_gram433_run box27031_3_gram433_left_eq box27031_3_gram433_right_eq box27031_3_gram434_checked box27031_3_gram435_checked

private def box27031_3_gram436_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram432_right.bind (run row27031Orientation.signs 32 0xa0515041502154a0a47021402130742032104297927454a1a4514270a1404297927470a2a451a2704270a14070a2a4514231a270a140213070a232a0a470a270a430))).map Grid.toRows)
private def box27031_3_gram436_run0 : Option (Grid 12) := box27031_3_gram436_run0Rows.map Grid.ofRows
private theorem box27031_3_gram436_run0_eq : (box27031_3_gram432_right.bind (run row27031Orientation.signs 32 0xa0515041502154a0a47021402130742032104297927454a1a4514270a1404297927470a2a451a2704270a14070a2a4514231a270a140213070a232a0a470a270a430)) = box27031_3_gram436_run0 := by decide +kernel

private def box27031_3_gram436_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram436_run0.bind (run row27031Orientation.signs 1 0xa051))).map Grid.toRows)
private def box27031_3_gram436_run32 : Option (Grid 12) := box27031_3_gram436_run32Rows.map Grid.ofRows
private theorem box27031_3_gram436_run32_eq : (box27031_3_gram436_run0.bind (run row27031Orientation.signs 1 0xa051)) = box27031_3_gram436_run32 := by decide +kernel

private theorem box27031_3_gram436_run : box27031_3_gram432_right.bind (run row27031Orientation.signs 33 0xa0515041502154a0a47021402130742032104297927454a1a4514270a1404297927470a2a451a2704270a14070a2a4514231a270a140213070a232a0a470a270a430) = box27031_3_gram436_run32 :=
  run_from_eq row27031Orientation.signs 32 1 0xa0515041502154a0a47021402130742032104297927454a1a4514270a1404297927470a2a451a2704270a14070a2a4514231a270a140213070a232a0a470a270a430 box27031_3_gram436_run0_eq (box27031_3_gram436_run32_eq)

def box27031_3_gram436 : Tree 12 := .close 33 0xa0515041502154a0a47021402130742032104297927454a1a4514270a1404297927470a2a451a2704270a14070a2a4514231a270a140213070a232a0a470a270a430
private theorem box27031_3_gram436_checked : box27031_3_gram436.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram432_right = true :=
  Tree.checkToFrom_close_eq box27031_3_gram436_run (by decide +kernel)

def box27031_3_gram432 : Tree 12 := .split 1 0x4297 0 10 (56520534105221) box27031_3_gram433 box27031_3_gram436
private theorem box27031_3_gram432_checked : box27031_3_gram432.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram431_left = true :=
  Tree.checkToFrom_split_eq box27031_3_gram432_run box27031_3_gram432_left_eq box27031_3_gram432_right_eq box27031_3_gram433_checked box27031_3_gram436_checked

private def box27031_3_gram437_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram431_right.bind (run row27031Orientation.signs 1 0x4297))).map Grid.toRows)
private def box27031_3_gram437_run0 : Option (Grid 12) := box27031_3_gram437_run0Rows.map Grid.ofRows
private theorem box27031_3_gram437_run0_eq : (box27031_3_gram431_right.bind (run row27031Orientation.signs 1 0x4297)) = box27031_3_gram437_run0 := by decide +kernel

private theorem box27031_3_gram437_run : box27031_3_gram431_right.bind (run row27031Orientation.signs 1 0x4297) = box27031_3_gram437_run0 :=
  box27031_3_gram437_run0_eq

private def box27031_3_gram437_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram437_run0 0 0 0 10 (56520534105221) false).map Grid.toRows)
private def box27031_3_gram437_left : Option (Grid 12) := box27031_3_gram437_leftRows.map Grid.ofRows
private theorem box27031_3_gram437_left_eq : splitChild? row27031Orientation.signs box27031_3_gram437_run0 0 0 0 10 (56520534105221) false = box27031_3_gram437_left := by decide +kernel

private def box27031_3_gram437_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram437_run0 0 0 0 10 (56520534105221) true).map Grid.toRows)
private def box27031_3_gram437_right : Option (Grid 12) := box27031_3_gram437_rightRows.map Grid.ofRows
private theorem box27031_3_gram437_right_eq : splitChild? row27031Orientation.signs box27031_3_gram437_run0 0 0 0 10 (56520534105221) true = box27031_3_gram437_right := by decide +kernel

private def box27031_3_gram438_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram437_left.bind (run row27031Orientation.signs 10 0x21a0a140a12070a242a0a470a27070a2a270a430))).map Grid.toRows)
private def box27031_3_gram438_run0 : Option (Grid 12) := box27031_3_gram438_run0Rows.map Grid.ofRows
private theorem box27031_3_gram438_run0_eq : (box27031_3_gram437_left.bind (run row27031Orientation.signs 10 0x21a0a140a12070a242a0a470a27070a2a270a430)) = box27031_3_gram438_run0 := by decide +kernel

private theorem box27031_3_gram438_run : box27031_3_gram437_left.bind (run row27031Orientation.signs 10 0x21a0a140a12070a242a0a470a27070a2a270a430) = box27031_3_gram438_run0 :=
  box27031_3_gram438_run0_eq

private def box27031_3_gram438_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram438_run0 0 0 4 7 (-40382935357843) false).map Grid.toRows)
private def box27031_3_gram438_left : Option (Grid 12) := box27031_3_gram438_leftRows.map Grid.ofRows
private theorem box27031_3_gram438_left_eq : splitChild? row27031Orientation.signs box27031_3_gram438_run0 0 0 4 7 (-40382935357843) false = box27031_3_gram438_left := by decide +kernel

private def box27031_3_gram438_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram438_run0 0 0 4 7 (-40382935357843) true).map Grid.toRows)
private def box27031_3_gram438_right : Option (Grid 12) := box27031_3_gram438_rightRows.map Grid.ofRows
private theorem box27031_3_gram438_right_eq : splitChild? row27031Orientation.signs box27031_3_gram438_run0 0 0 4 7 (-40382935357843) true = box27031_3_gram438_right := by decide +kernel

private def box27031_3_gram439_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram438_left.bind (run row27031Orientation.signs 3 0x429792744270))).map Grid.toRows)
private def box27031_3_gram439_run0 : Option (Grid 12) := box27031_3_gram439_run0Rows.map Grid.ofRows
private theorem box27031_3_gram439_run0_eq : (box27031_3_gram438_left.bind (run row27031Orientation.signs 3 0x429792744270)) = box27031_3_gram439_run0 := by decide +kernel

private theorem box27031_3_gram439_run : box27031_3_gram438_left.bind (run row27031Orientation.signs 3 0x429792744270) = box27031_3_gram439_run0 :=
  box27031_3_gram439_run0_eq

def box27031_3_gram439 : Tree 12 := .close 3 0x429792744270
private theorem box27031_3_gram439_checked : box27031_3_gram439.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram438_left = true :=
  Tree.checkToFrom_close_eq box27031_3_gram439_run (by decide +kernel)

private def box27031_3_gram440_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram438_right.bind (run row27031Orientation.signs 7 0x3194917221404297927442707140))).map Grid.toRows)
private def box27031_3_gram440_run0 : Option (Grid 12) := box27031_3_gram440_run0Rows.map Grid.ofRows
private theorem box27031_3_gram440_run0_eq : (box27031_3_gram438_right.bind (run row27031Orientation.signs 7 0x3194917221404297927442707140)) = box27031_3_gram440_run0 := by decide +kernel

private theorem box27031_3_gram440_run : box27031_3_gram438_right.bind (run row27031Orientation.signs 7 0x3194917221404297927442707140) = box27031_3_gram440_run0 :=
  box27031_3_gram440_run0_eq

def box27031_3_gram440 : Tree 12 := .close 7 0x3194917221404297927442707140
private theorem box27031_3_gram440_checked : box27031_3_gram440.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram438_right = true :=
  Tree.checkToFrom_close_eq box27031_3_gram440_run (by decide +kernel)

def box27031_3_gram438 : Tree 12 := .split 10 0x21a0a140a12070a242a0a470a27070a2a270a430 4 7 (-40382935357843) box27031_3_gram439 box27031_3_gram440
private theorem box27031_3_gram438_checked : box27031_3_gram438.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram437_left = true :=
  Tree.checkToFrom_split_eq box27031_3_gram438_run box27031_3_gram438_left_eq box27031_3_gram438_right_eq box27031_3_gram439_checked box27031_3_gram440_checked

private def box27031_3_gram441_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram437_right.bind (run row27031Orientation.signs 29 0x504154a050a454a1a45154a0a470a140a4515021a140214021303210a4514270327073402130a120321070a24231a270213070a232a0a430a230))).map Grid.toRows)
private def box27031_3_gram441_run0 : Option (Grid 12) := box27031_3_gram441_run0Rows.map Grid.ofRows
private theorem box27031_3_gram441_run0_eq : (box27031_3_gram437_right.bind (run row27031Orientation.signs 29 0x504154a050a454a1a45154a0a470a140a4515021a140214021303210a4514270327073402130a120321070a24231a270213070a232a0a430a230)) = box27031_3_gram441_run0 := by decide +kernel

private theorem box27031_3_gram441_run : box27031_3_gram437_right.bind (run row27031Orientation.signs 29 0x504154a050a454a1a45154a0a470a140a4515021a140214021303210a4514270327073402130a120321070a24231a270213070a232a0a430a230) = box27031_3_gram441_run0 :=
  box27031_3_gram441_run0_eq

def box27031_3_gram441 : Tree 12 := .close 29 0x504154a050a454a1a45154a0a470a140a4515021a140214021303210a4514270327073402130a120321070a24231a270213070a232a0a430a230
private theorem box27031_3_gram441_checked : box27031_3_gram441.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram437_right = true :=
  Tree.checkToFrom_close_eq box27031_3_gram441_run (by decide +kernel)

def box27031_3_gram437 : Tree 12 := .split 1 0x4297 0 10 (56520534105221) box27031_3_gram438 box27031_3_gram441
private theorem box27031_3_gram437_checked : box27031_3_gram437.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram431_right = true :=
  Tree.checkToFrom_split_eq box27031_3_gram437_run box27031_3_gram437_left_eq box27031_3_gram437_right_eq box27031_3_gram438_checked box27031_3_gram441_checked

def box27031_3_gram431 : Tree 12 := .split 9 0x4210321070a2a2707130213070a273a032a0 4 7 (-63937605559043) box27031_3_gram432 box27031_3_gram437
private theorem box27031_3_gram431_checked : box27031_3_gram431.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram419_right = true :=
  Tree.checkToFrom_split_eq box27031_3_gram431_run box27031_3_gram431_left_eq box27031_3_gram431_right_eq box27031_3_gram432_checked box27031_3_gram437_checked

def box27031_3_gram419 : Tree 12 := .split 0 0x0 0 10 (32721792207815) box27031_3_gram420 box27031_3_gram431
private theorem box27031_3_gram419_checked : box27031_3_gram419.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram405_right = true :=
  Tree.checkToFrom_split_eq box27031_3_gram419_run box27031_3_gram419_left_eq box27031_3_gram419_right_eq box27031_3_gram420_checked box27031_3_gram431_checked

def box27031_3_gram405 : Tree 12 := .split 0 0x0 0 7 (85181993922612) box27031_3_gram406 box27031_3_gram419
theorem box27031_3_gram405_checked : box27031_3_gram405.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram347_right = true :=
  Tree.checkToFrom_split_eq box27031_3_gram405_run box27031_3_gram405_left_eq box27031_3_gram405_right_eq box27031_3_gram406_checked box27031_3_gram419_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
