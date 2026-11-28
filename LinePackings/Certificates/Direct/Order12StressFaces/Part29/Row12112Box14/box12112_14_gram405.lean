module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box14.Bounds

/-! # Gram checks for row 12112 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_14_gram405_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram404_left.bind (run row12112Orientation.signs 1 0x8652))).map Grid.toRows)
private def box12112_14_gram405_run0 : Option (Grid 12) := box12112_14_gram405_run0Rows.map Grid.ofRows
private theorem box12112_14_gram405_run0_eq : (box12112_14_gram404_left.bind (run row12112Orientation.signs 1 0x8652)) = box12112_14_gram405_run0 := by decide +kernel

private theorem box12112_14_gram405_run : box12112_14_gram404_left.bind (run row12112Orientation.signs 1 0x8652) = box12112_14_gram405_run0 :=
  box12112_14_gram405_run0_eq

private def box12112_14_gram405_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram405_run0 0 0 2 3 (47725595521405) false).map Grid.toRows)
private def box12112_14_gram405_left : Option (Grid 12) := box12112_14_gram405_leftRows.map Grid.ofRows
private theorem box12112_14_gram405_left_eq : splitChild? row12112Orientation.signs box12112_14_gram405_run0 0 0 2 3 (47725595521405) false = box12112_14_gram405_left := by decide +kernel

private def box12112_14_gram405_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram405_run0 0 0 2 3 (47725595521405) true).map Grid.toRows)
private def box12112_14_gram405_right : Option (Grid 12) := box12112_14_gram405_rightRows.map Grid.ofRows
private theorem box12112_14_gram405_right_eq : splitChild? row12112Orientation.signs box12112_14_gram405_run0 0 0 2 3 (47725595521405) true = box12112_14_gram405_right := by decide +kernel

private def box12112_14_gram406_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram405_left.bind (run row12112Orientation.signs 2 0x72832130))).map Grid.toRows)
private def box12112_14_gram406_run0 : Option (Grid 12) := box12112_14_gram406_run0Rows.map Grid.ofRows
private theorem box12112_14_gram406_run0_eq : (box12112_14_gram405_left.bind (run row12112Orientation.signs 2 0x72832130)) = box12112_14_gram406_run0 := by decide +kernel

private theorem box12112_14_gram406_run : box12112_14_gram405_left.bind (run row12112Orientation.signs 2 0x72832130) = box12112_14_gram406_run0 :=
  box12112_14_gram406_run0_eq

private def box12112_14_gram406_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram406_run0 0 0 3 6 (39037442363796) false).map Grid.toRows)
private def box12112_14_gram406_left : Option (Grid 12) := box12112_14_gram406_leftRows.map Grid.ofRows
private theorem box12112_14_gram406_left_eq : splitChild? row12112Orientation.signs box12112_14_gram406_run0 0 0 3 6 (39037442363796) false = box12112_14_gram406_left := by decide +kernel

private def box12112_14_gram406_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram406_run0 0 0 3 6 (39037442363796) true).map Grid.toRows)
private def box12112_14_gram406_right : Option (Grid 12) := box12112_14_gram406_rightRows.map Grid.ofRows
private theorem box12112_14_gram406_right_eq : splitChild? row12112Orientation.signs box12112_14_gram406_run0 0 0 3 6 (39037442363796) true = box12112_14_gram406_right := by decide +kernel

private def box12112_14_gram407_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram406_left.bind (run row12112Orientation.signs 7 0x75637683b2635162863265326132))).map Grid.toRows)
private def box12112_14_gram407_run0 : Option (Grid 12) := box12112_14_gram407_run0Rows.map Grid.ofRows
private theorem box12112_14_gram407_run0_eq : (box12112_14_gram406_left.bind (run row12112Orientation.signs 7 0x75637683b2635162863265326132)) = box12112_14_gram407_run0 := by decide +kernel

private theorem box12112_14_gram407_run : box12112_14_gram406_left.bind (run row12112Orientation.signs 7 0x75637683b2635162863265326132) = box12112_14_gram407_run0 :=
  box12112_14_gram407_run0_eq

private def box12112_14_gram407_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram407_run0 0 0 2 8 (-183382146069543) false).map Grid.toRows)
private def box12112_14_gram407_left : Option (Grid 12) := box12112_14_gram407_leftRows.map Grid.ofRows
private theorem box12112_14_gram407_left_eq : splitChild? row12112Orientation.signs box12112_14_gram407_run0 0 0 2 8 (-183382146069543) false = box12112_14_gram407_left := by decide +kernel

private def box12112_14_gram407_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram407_run0 0 0 2 8 (-183382146069543) true).map Grid.toRows)
private def box12112_14_gram407_right : Option (Grid 12) := box12112_14_gram407_rightRows.map Grid.ofRows
private theorem box12112_14_gram407_right_eq : splitChild? row12112Orientation.signs box12112_14_gram407_run0 0 0 2 8 (-183382146069543) true = box12112_14_gram407_right := by decide +kernel

private def box12112_14_gram408_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram407_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_14_gram408_run0 : Option (Grid 12) := box12112_14_gram408_run0Rows.map Grid.ofRows
private theorem box12112_14_gram408_run0_eq : (box12112_14_gram407_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_14_gram408_run0 := by decide +kernel

private theorem box12112_14_gram408_run : box12112_14_gram407_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_14_gram408_run0 :=
  box12112_14_gram408_run0_eq

def box12112_14_gram408 : Tree 12 := .close 1 0x8120
private theorem box12112_14_gram408_checked : box12112_14_gram408.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram407_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram408_run (by decide +kernel)

private def box12112_14_gram409_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram407_right.bind (run row12112Orientation.signs 1 0x7285))).map Grid.toRows)
private def box12112_14_gram409_run0 : Option (Grid 12) := box12112_14_gram409_run0Rows.map Grid.ofRows
private theorem box12112_14_gram409_run0_eq : (box12112_14_gram407_right.bind (run row12112Orientation.signs 1 0x7285)) = box12112_14_gram409_run0 := by decide +kernel

private theorem box12112_14_gram409_run : box12112_14_gram407_right.bind (run row12112Orientation.signs 1 0x7285) = box12112_14_gram409_run0 :=
  box12112_14_gram409_run0_eq

private def box12112_14_gram409_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram409_run0 0 0 2 3 (34436098497092) false).map Grid.toRows)
private def box12112_14_gram409_left : Option (Grid 12) := box12112_14_gram409_leftRows.map Grid.ofRows
private theorem box12112_14_gram409_left_eq : splitChild? row12112Orientation.signs box12112_14_gram409_run0 0 0 2 3 (34436098497092) false = box12112_14_gram409_left := by decide +kernel

private def box12112_14_gram409_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram409_run0 0 0 2 3 (34436098497092) true).map Grid.toRows)
private def box12112_14_gram409_right : Option (Grid 12) := box12112_14_gram409_rightRows.map Grid.ofRows
private theorem box12112_14_gram409_right_eq : splitChild? row12112Orientation.signs box12112_14_gram409_run0 0 0 2 3 (34436098497092) true = box12112_14_gram409_right := by decide +kernel

private def box12112_14_gram410_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram409_left.bind (run row12112Orientation.signs 12 0x728575327285753242107285b1657283b563516375322130))).map Grid.toRows)
private def box12112_14_gram410_run0 : Option (Grid 12) := box12112_14_gram410_run0Rows.map Grid.ofRows
private theorem box12112_14_gram410_run0_eq : (box12112_14_gram409_left.bind (run row12112Orientation.signs 12 0x728575327285753242107285b1657283b563516375322130)) = box12112_14_gram410_run0 := by decide +kernel

private theorem box12112_14_gram410_run : box12112_14_gram409_left.bind (run row12112Orientation.signs 12 0x728575327285753242107285b1657283b563516375322130) = box12112_14_gram410_run0 :=
  box12112_14_gram410_run0_eq

private def box12112_14_gram410_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram410_run0 0 0 3 6 (27071641644031) false).map Grid.toRows)
private def box12112_14_gram410_left : Option (Grid 12) := box12112_14_gram410_leftRows.map Grid.ofRows
private theorem box12112_14_gram410_left_eq : splitChild? row12112Orientation.signs box12112_14_gram410_run0 0 0 3 6 (27071641644031) false = box12112_14_gram410_left := by decide +kernel

private def box12112_14_gram410_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram410_run0 0 0 3 6 (27071641644031) true).map Grid.toRows)
private def box12112_14_gram410_right : Option (Grid 12) := box12112_14_gram410_rightRows.map Grid.ofRows
private theorem box12112_14_gram410_right_eq : splitChild? row12112Orientation.signs box12112_14_gram410_run0 0 0 3 6 (27071641644031) true = box12112_14_gram410_right := by decide +kernel

private def box12112_14_gram411_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram410_left.bind (run row12112Orientation.signs 12 0x54bab563b372b263b372b263b372b2635163b37265326132))).map Grid.toRows)
private def box12112_14_gram411_run0 : Option (Grid 12) := box12112_14_gram411_run0Rows.map Grid.ofRows
private theorem box12112_14_gram411_run0_eq : (box12112_14_gram410_left.bind (run row12112Orientation.signs 12 0x54bab563b372b263b372b263b372b2635163b37265326132)) = box12112_14_gram411_run0 := by decide +kernel

private theorem box12112_14_gram411_run : box12112_14_gram410_left.bind (run row12112Orientation.signs 12 0x54bab563b372b263b372b263b372b2635163b37265326132) = box12112_14_gram411_run0 :=
  box12112_14_gram411_run0_eq

private def box12112_14_gram411_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram411_run0 0 0 2 8 (-171793892884060) false).map Grid.toRows)
private def box12112_14_gram411_left : Option (Grid 12) := box12112_14_gram411_leftRows.map Grid.ofRows
private theorem box12112_14_gram411_left_eq : splitChild? row12112Orientation.signs box12112_14_gram411_run0 0 0 2 8 (-171793892884060) false = box12112_14_gram411_left := by decide +kernel

private def box12112_14_gram411_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram411_run0 0 0 2 8 (-171793892884060) true).map Grid.toRows)
private def box12112_14_gram411_right : Option (Grid 12) := box12112_14_gram411_rightRows.map Grid.ofRows
private theorem box12112_14_gram411_right_eq : splitChild? row12112Orientation.signs box12112_14_gram411_run0 0 0 2 8 (-171793892884060) true = box12112_14_gram411_right := by decide +kernel

private def box12112_14_gram412_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram411_left.bind (run row12112Orientation.signs 32 0x51bab1a4a1949183b563b372a1729362b432b13281324310a7b5a285728593659265b5637563b263b3727132425140519586a8b57285768375837283b5635163865353825082b8328632))).map Grid.toRows)
private def box12112_14_gram412_run0 : Option (Grid 12) := box12112_14_gram412_run0Rows.map Grid.ofRows
private theorem box12112_14_gram412_run0_eq : (box12112_14_gram411_left.bind (run row12112Orientation.signs 32 0x51bab1a4a1949183b563b372a1729362b432b13281324310a7b5a285728593659265b5637563b263b3727132425140519586a8b57285768375837283b5635163865353825082b8328632)) = box12112_14_gram412_run0 := by decide +kernel

private def box12112_14_gram412_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram412_run0.bind (run row12112Orientation.signs 5 0x51bab1a4a1949183b563))).map Grid.toRows)
private def box12112_14_gram412_run32 : Option (Grid 12) := box12112_14_gram412_run32Rows.map Grid.ofRows
private theorem box12112_14_gram412_run32_eq : (box12112_14_gram412_run0.bind (run row12112Orientation.signs 5 0x51bab1a4a1949183b563)) = box12112_14_gram412_run32 := by decide +kernel

private theorem box12112_14_gram412_run : box12112_14_gram411_left.bind (run row12112Orientation.signs 37 0x51bab1a4a1949183b563b372a1729362b432b13281324310a7b5a285728593659265b5637563b263b3727132425140519586a8b57285768375837283b5635163865353825082b8328632) = box12112_14_gram412_run32 :=
  run_from_eq row12112Orientation.signs 32 5 0x51bab1a4a1949183b563b372a1729362b432b13281324310a7b5a285728593659265b5637563b263b3727132425140519586a8b57285768375837283b5635163865353825082b8328632 box12112_14_gram412_run0_eq (box12112_14_gram412_run32_eq)

def box12112_14_gram412 : Tree 12 := .close 37 0x51bab1a4a1949183b563b372a1729362b432b13281324310a7b5a285728593659265b5637563b263b3727132425140519586a8b57285768375837283b5635163865353825082b8328632
private theorem box12112_14_gram412_checked : box12112_14_gram412.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram411_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram412_run (by decide +kernel)

private def box12112_14_gram413_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram411_right.bind (run row12112Orientation.signs 30 0xb1a4a154b432b1324231431054ba43b2b43242314031431043b2b3724251405154bab563b263b372b4324251431054bab563b263b372405172855082))).map Grid.toRows)
private def box12112_14_gram413_run0 : Option (Grid 12) := box12112_14_gram413_run0Rows.map Grid.ofRows
private theorem box12112_14_gram413_run0_eq : (box12112_14_gram411_right.bind (run row12112Orientation.signs 30 0xb1a4a154b432b1324231431054ba43b2b43242314031431043b2b3724251405154bab563b263b372b4324251431054bab563b263b372405172855082)) = box12112_14_gram413_run0 := by decide +kernel

private theorem box12112_14_gram413_run : box12112_14_gram411_right.bind (run row12112Orientation.signs 30 0xb1a4a154b432b1324231431054ba43b2b43242314031431043b2b3724251405154bab563b263b372b4324251431054bab563b263b372405172855082) = box12112_14_gram413_run0 :=
  box12112_14_gram413_run0_eq

def box12112_14_gram413 : Tree 12 := .close 30 0xb1a4a154b432b1324231431054ba43b2b43242314031431043b2b3724251405154bab563b263b372b4324251431054bab563b263b372405172855082
private theorem box12112_14_gram413_checked : box12112_14_gram413.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram411_right = true :=
  Tree.checkToFrom_close_eq box12112_14_gram413_run (by decide +kernel)

def box12112_14_gram411 : Tree 12 := .split 12 0x54bab563b372b263b372b263b372b2635163b37265326132 2 8 (-171793892884060) box12112_14_gram412 box12112_14_gram413
private theorem box12112_14_gram411_checked : box12112_14_gram411.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram410_left = true :=
  Tree.checkToFrom_split_eq box12112_14_gram411_run box12112_14_gram411_left_eq box12112_14_gram411_right_eq box12112_14_gram412_checked box12112_14_gram413_checked

private def box12112_14_gram414_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram410_right.bind (run row12112Orientation.signs 22 0x54bab563b263b372b263b372b263b372b263b372b263b372b263b372b263b372b26351635063653261326032))).map Grid.toRows)
private def box12112_14_gram414_run0 : Option (Grid 12) := box12112_14_gram414_run0Rows.map Grid.ofRows
private theorem box12112_14_gram414_run0_eq : (box12112_14_gram410_right.bind (run row12112Orientation.signs 22 0x54bab563b263b372b263b372b263b372b263b372b263b372b263b372b263b372b26351635063653261326032)) = box12112_14_gram414_run0 := by decide +kernel

private theorem box12112_14_gram414_run : box12112_14_gram410_right.bind (run row12112Orientation.signs 22 0x54bab563b263b372b263b372b263b372b263b372b263b372b263b372b263b372b26351635063653261326032) = box12112_14_gram414_run0 :=
  box12112_14_gram414_run0_eq

private def box12112_14_gram414_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram414_run0 0 0 2 8 (-171793892884060) false).map Grid.toRows)
private def box12112_14_gram414_left : Option (Grid 12) := box12112_14_gram414_leftRows.map Grid.ofRows
private theorem box12112_14_gram414_left_eq : splitChild? row12112Orientation.signs box12112_14_gram414_run0 0 0 2 8 (-171793892884060) false = box12112_14_gram414_left := by decide +kernel

private def box12112_14_gram414_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram414_run0 0 0 2 8 (-171793892884060) true).map Grid.toRows)
private def box12112_14_gram414_right : Option (Grid 12) := box12112_14_gram414_rightRows.map Grid.ofRows
private theorem box12112_14_gram414_right_eq : splitChild? row12112Orientation.signs box12112_14_gram414_run0 0 0 2 8 (-171793892884060) true = box12112_14_gram414_right := by decide +kernel

private def box12112_14_gram415_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram414_left.bind (run row12112Orientation.signs 28 0x51bab1a4b432b132a1324310a3b8a2b8a3b5a285b563b263b372a172713242514051a3b7a8b5a7b5a285728575837283b56353825082b832))).map Grid.toRows)
private def box12112_14_gram415_run0 : Option (Grid 12) := box12112_14_gram415_run0Rows.map Grid.ofRows
private theorem box12112_14_gram415_run0_eq : (box12112_14_gram414_left.bind (run row12112Orientation.signs 28 0x51bab1a4b432b132a1324310a3b8a2b8a3b5a285b563b263b372a172713242514051a3b7a8b5a7b5a285728575837283b56353825082b832)) = box12112_14_gram415_run0 := by decide +kernel

private theorem box12112_14_gram415_run : box12112_14_gram414_left.bind (run row12112Orientation.signs 28 0x51bab1a4b432b132a1324310a3b8a2b8a3b5a285b563b263b372a172713242514051a3b7a8b5a7b5a285728575837283b56353825082b832) = box12112_14_gram415_run0 :=
  box12112_14_gram415_run0_eq

def box12112_14_gram415 : Tree 12 := .close 28 0x51bab1a4b432b132a1324310a3b8a2b8a3b5a285b563b263b372a172713242514051a3b7a8b5a7b5a285728575837283b56353825082b832
private theorem box12112_14_gram415_checked : box12112_14_gram415.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram414_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram415_run (by decide +kernel)

private def box12112_14_gram416_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram414_right.bind (run row12112Orientation.signs 32 0xb1a4b432b132a132a34142314310a3b5b26343b2b372a172b432713242514051431054baa3b6a7b5a2857285b563b263a6b2b3727532b43242514051431054baa8b57285b863b563b263b3727532405172855082))).map Grid.toRows)
private def box12112_14_gram416_run0 : Option (Grid 12) := box12112_14_gram416_run0Rows.map Grid.ofRows
private theorem box12112_14_gram416_run0_eq : (box12112_14_gram414_right.bind (run row12112Orientation.signs 32 0xb1a4b432b132a132a34142314310a3b5b26343b2b372a172b432713242514051431054baa3b6a7b5a2857285b563b263a6b2b3727532b43242514051431054baa8b57285b863b563b263b3727532405172855082)) = box12112_14_gram416_run0 := by decide +kernel

private def box12112_14_gram416_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram416_run0.bind (run row12112Orientation.signs 10 0xb1a4b432b132a132a34142314310a3b5b26343b2))).map Grid.toRows)
private def box12112_14_gram416_run32 : Option (Grid 12) := box12112_14_gram416_run32Rows.map Grid.ofRows
private theorem box12112_14_gram416_run32_eq : (box12112_14_gram416_run0.bind (run row12112Orientation.signs 10 0xb1a4b432b132a132a34142314310a3b5b26343b2)) = box12112_14_gram416_run32 := by decide +kernel

private theorem box12112_14_gram416_run : box12112_14_gram414_right.bind (run row12112Orientation.signs 42 0xb1a4b432b132a132a34142314310a3b5b26343b2b372a172b432713242514051431054baa3b6a7b5a2857285b563b263a6b2b3727532b43242514051431054baa8b57285b863b563b263b3727532405172855082) = box12112_14_gram416_run32 :=
  run_from_eq row12112Orientation.signs 32 10 0xb1a4b432b132a132a34142314310a3b5b26343b2b372a172b432713242514051431054baa3b6a7b5a2857285b563b263a6b2b3727532b43242514051431054baa8b57285b863b563b263b3727532405172855082 box12112_14_gram416_run0_eq (box12112_14_gram416_run32_eq)

def box12112_14_gram416 : Tree 12 := .close 42 0xb1a4b432b132a132a34142314310a3b5b26343b2b372a172b432713242514051431054baa3b6a7b5a2857285b563b263a6b2b3727532b43242514051431054baa8b57285b863b563b263b3727532405172855082
private theorem box12112_14_gram416_checked : box12112_14_gram416.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram414_right = true :=
  Tree.checkToFrom_close_eq box12112_14_gram416_run (by decide +kernel)

def box12112_14_gram414 : Tree 12 := .split 22 0x54bab563b263b372b263b372b263b372b263b372b263b372b263b372b263b372b26351635063653261326032 2 8 (-171793892884060) box12112_14_gram415 box12112_14_gram416
private theorem box12112_14_gram414_checked : box12112_14_gram414.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram410_right = true :=
  Tree.checkToFrom_split_eq box12112_14_gram414_run box12112_14_gram414_left_eq box12112_14_gram414_right_eq box12112_14_gram415_checked box12112_14_gram416_checked

def box12112_14_gram410 : Tree 12 := .split 12 0x728575327285753242107285b1657283b563516375322130 3 6 (27071641644031) box12112_14_gram411 box12112_14_gram414
private theorem box12112_14_gram410_checked : box12112_14_gram410.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram409_left = true :=
  Tree.checkToFrom_split_eq box12112_14_gram410_run box12112_14_gram410_left_eq box12112_14_gram410_right_eq box12112_14_gram411_checked box12112_14_gram414_checked

private def box12112_14_gram417_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram409_right.bind (run row12112Orientation.signs 32 0x21baa1b6b1a5a194b263a653a253b372b172a941a321a3b7a387a194b563b263b372a172a251a941a7217285b263a172a251a7217521b3877285a1947283918371839362b1628152b8327532653281326132513292712130))).map Grid.toRows)
private def box12112_14_gram417_run0 : Option (Grid 12) := box12112_14_gram417_run0Rows.map Grid.ofRows
private theorem box12112_14_gram417_run0_eq : (box12112_14_gram409_right.bind (run row12112Orientation.signs 32 0x21baa1b6b1a5a194b263a653a253b372b172a941a321a3b7a387a194b563b263b372a172a251a941a7217285b263a172a251a7217521b3877285a1947283918371839362b1628152b8327532653281326132513292712130)) = box12112_14_gram417_run0 := by decide +kernel

private def box12112_14_gram417_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram417_run0.bind (run row12112Orientation.signs 12 0x21baa1b6b1a5a194b263a653a253b372b172a941a321a3b7))).map Grid.toRows)
private def box12112_14_gram417_run32 : Option (Grid 12) := box12112_14_gram417_run32Rows.map Grid.ofRows
private theorem box12112_14_gram417_run32_eq : (box12112_14_gram417_run0.bind (run row12112Orientation.signs 12 0x21baa1b6b1a5a194b263a653a253b372b172a941a321a3b7)) = box12112_14_gram417_run32 := by decide +kernel

private theorem box12112_14_gram417_run : box12112_14_gram409_right.bind (run row12112Orientation.signs 44 0x21baa1b6b1a5a194b263a653a253b372b172a941a321a3b7a387a194b563b263b372a172a251a941a7217285b263a172a251a7217521b3877285a1947283918371839362b1628152b8327532653281326132513292712130) = box12112_14_gram417_run32 :=
  run_from_eq row12112Orientation.signs 32 12 0x21baa1b6b1a5a194b263a653a253b372b172a941a321a3b7a387a194b563b263b372a172a251a941a7217285b263a172a251a7217521b3877285a1947283918371839362b1628152b8327532653281326132513292712130 box12112_14_gram417_run0_eq (box12112_14_gram417_run32_eq)

def box12112_14_gram417 : Tree 12 := .close 44 0x21baa1b6b1a5a194b263a653a253b372b172a941a321a3b7a387a194b563b263b372a172a251a941a7217285b263a172a251a7217521b3877285a1947283918371839362b1628152b8327532653281326132513292712130
private theorem box12112_14_gram417_checked : box12112_14_gram417.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram409_right = true :=
  Tree.checkToFrom_close_eq box12112_14_gram417_run (by decide +kernel)

def box12112_14_gram409 : Tree 12 := .split 1 0x7285 2 3 (34436098497092) box12112_14_gram410 box12112_14_gram417
private theorem box12112_14_gram409_checked : box12112_14_gram409.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram407_right = true :=
  Tree.checkToFrom_split_eq box12112_14_gram409_run box12112_14_gram409_left_eq box12112_14_gram409_right_eq box12112_14_gram410_checked box12112_14_gram417_checked

def box12112_14_gram407 : Tree 12 := .split 7 0x75637683b2635162863265326132 2 8 (-183382146069543) box12112_14_gram408 box12112_14_gram409
private theorem box12112_14_gram407_checked : box12112_14_gram407.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram406_left = true :=
  Tree.checkToFrom_split_eq box12112_14_gram407_run box12112_14_gram407_left_eq box12112_14_gram407_right_eq box12112_14_gram408_checked box12112_14_gram409_checked

private def box12112_14_gram418_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram406_right.bind (run row12112Orientation.signs 6 0x756376835163516265326132))).map Grid.toRows)
private def box12112_14_gram418_run0 : Option (Grid 12) := box12112_14_gram418_run0Rows.map Grid.ofRows
private theorem box12112_14_gram418_run0_eq : (box12112_14_gram406_right.bind (run row12112Orientation.signs 6 0x756376835163516265326132)) = box12112_14_gram418_run0 := by decide +kernel

private theorem box12112_14_gram418_run : box12112_14_gram406_right.bind (run row12112Orientation.signs 6 0x756376835163516265326132) = box12112_14_gram418_run0 :=
  box12112_14_gram418_run0_eq

private def box12112_14_gram418_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram418_run0 0 0 2 8 (-183382146069543) false).map Grid.toRows)
private def box12112_14_gram418_left : Option (Grid 12) := box12112_14_gram418_leftRows.map Grid.ofRows
private theorem box12112_14_gram418_left_eq : splitChild? row12112Orientation.signs box12112_14_gram418_run0 0 0 2 8 (-183382146069543) false = box12112_14_gram418_left := by decide +kernel

private def box12112_14_gram418_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram418_run0 0 0 2 8 (-183382146069543) true).map Grid.toRows)
private def box12112_14_gram418_right : Option (Grid 12) := box12112_14_gram418_rightRows.map Grid.ofRows
private theorem box12112_14_gram418_right_eq : splitChild? row12112Orientation.signs box12112_14_gram418_run0 0 0 2 8 (-183382146069543) true = box12112_14_gram418_right := by decide +kernel

private def box12112_14_gram419_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram418_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_14_gram419_run0 : Option (Grid 12) := box12112_14_gram419_run0Rows.map Grid.ofRows
private theorem box12112_14_gram419_run0_eq : (box12112_14_gram418_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_14_gram419_run0 := by decide +kernel

private theorem box12112_14_gram419_run : box12112_14_gram418_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_14_gram419_run0 :=
  box12112_14_gram419_run0_eq

def box12112_14_gram419 : Tree 12 := .close 1 0x8120
private theorem box12112_14_gram419_checked : box12112_14_gram419.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram418_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram419_run (by decide +kernel)

private def box12112_14_gram420_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram418_right.bind (run row12112Orientation.signs 16 0xb263b3727285b263b37275327285b173b263b37275327285b263753272855082))).map Grid.toRows)
private def box12112_14_gram420_run0 : Option (Grid 12) := box12112_14_gram420_run0Rows.map Grid.ofRows
private theorem box12112_14_gram420_run0_eq : (box12112_14_gram418_right.bind (run row12112Orientation.signs 16 0xb263b3727285b263b37275327285b173b263b37275327285b263753272855082)) = box12112_14_gram420_run0 := by decide +kernel

private theorem box12112_14_gram420_run : box12112_14_gram418_right.bind (run row12112Orientation.signs 16 0xb263b3727285b263b37275327285b173b263b37275327285b263753272855082) = box12112_14_gram420_run0 :=
  box12112_14_gram420_run0_eq

private def box12112_14_gram420_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram420_run0 0 0 2 3 (34436098497092) false).map Grid.toRows)
private def box12112_14_gram420_left : Option (Grid 12) := box12112_14_gram420_leftRows.map Grid.ofRows
private theorem box12112_14_gram420_left_eq : splitChild? row12112Orientation.signs box12112_14_gram420_run0 0 0 2 3 (34436098497092) false = box12112_14_gram420_left := by decide +kernel

private def box12112_14_gram420_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram420_run0 0 0 2 3 (34436098497092) true).map Grid.toRows)
private def box12112_14_gram420_right : Option (Grid 12) := box12112_14_gram420_rightRows.map Grid.ofRows
private theorem box12112_14_gram420_right_eq : splitChild? row12112Orientation.signs box12112_14_gram420_run0 0 0 2 3 (34436098497092) true = box12112_14_gram420_right := by decide +kernel

private def box12112_14_gram421_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram420_left.bind (run row12112Orientation.signs 11 0xb263b3727285b263b372753242107283b26351322130))).map Grid.toRows)
private def box12112_14_gram421_run0 : Option (Grid 12) := box12112_14_gram421_run0Rows.map Grid.ofRows
private theorem box12112_14_gram421_run0_eq : (box12112_14_gram420_left.bind (run row12112Orientation.signs 11 0xb263b3727285b263b372753242107283b26351322130)) = box12112_14_gram421_run0 := by decide +kernel

private theorem box12112_14_gram421_run : box12112_14_gram420_left.bind (run row12112Orientation.signs 11 0xb263b3727285b263b372753242107283b26351322130) = box12112_14_gram421_run0 :=
  box12112_14_gram421_run0_eq

private def box12112_14_gram421_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram421_run0 0 0 3 6 (51003243083561) false).map Grid.toRows)
private def box12112_14_gram421_left : Option (Grid 12) := box12112_14_gram421_leftRows.map Grid.ofRows
private theorem box12112_14_gram421_left_eq : splitChild? row12112Orientation.signs box12112_14_gram421_run0 0 0 3 6 (51003243083561) false = box12112_14_gram421_left := by decide +kernel

private def box12112_14_gram421_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram421_run0 0 0 3 6 (51003243083561) true).map Grid.toRows)
private def box12112_14_gram421_right : Option (Grid 12) := box12112_14_gram421_rightRows.map Grid.ofRows
private theorem box12112_14_gram421_right_eq : splitChild? row12112Orientation.signs box12112_14_gram421_run0 0 0 3 6 (51003243083561) true = box12112_14_gram421_right := by decide +kernel

private def box12112_14_gram422_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram421_left.bind (run row12112Orientation.signs 15 0xb37254baa8b57285b5637563b26376b2b372b832b2635163506365326132))).map Grid.toRows)
private def box12112_14_gram422_run0 : Option (Grid 12) := box12112_14_gram422_run0Rows.map Grid.ofRows
private theorem box12112_14_gram422_run0_eq : (box12112_14_gram421_left.bind (run row12112Orientation.signs 15 0xb37254baa8b57285b5637563b26376b2b372b832b2635163506365326132)) = box12112_14_gram422_run0 := by decide +kernel

private theorem box12112_14_gram422_run : box12112_14_gram421_left.bind (run row12112Orientation.signs 15 0xb37254baa8b57285b5637563b26376b2b372b832b2635163506365326132) = box12112_14_gram422_run0 :=
  box12112_14_gram422_run0_eq

private def box12112_14_gram422_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram422_run0 0 0 2 8 (-171793892884060) false).map Grid.toRows)
private def box12112_14_gram422_left : Option (Grid 12) := box12112_14_gram422_leftRows.map Grid.ofRows
private theorem box12112_14_gram422_left_eq : splitChild? row12112Orientation.signs box12112_14_gram422_run0 0 0 2 8 (-171793892884060) false = box12112_14_gram422_left := by decide +kernel

private def box12112_14_gram422_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram422_run0 0 0 2 8 (-171793892884060) true).map Grid.toRows)
private def box12112_14_gram422_right : Option (Grid 12) := box12112_14_gram422_rightRows.map Grid.ofRows
private theorem box12112_14_gram422_right_eq : splitChild? row12112Orientation.signs box12112_14_gram422_run0 0 0 2 8 (-171793892884060) true = box12112_14_gram422_right := by decide +kernel

private def box12112_14_gram423_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram422_left.bind (run row12112Orientation.signs 26 0x51bab1a4b563b432b132a13242514310a3b2b372a352a152405154baa2b8a3b7a8b5a7b5a2857285a3657583b56353825082b832))).map Grid.toRows)
private def box12112_14_gram423_run0 : Option (Grid 12) := box12112_14_gram423_run0Rows.map Grid.ofRows
private theorem box12112_14_gram423_run0_eq : (box12112_14_gram422_left.bind (run row12112Orientation.signs 26 0x51bab1a4b563b432b132a13242514310a3b2b372a352a152405154baa2b8a3b7a8b5a7b5a2857285a3657583b56353825082b832)) = box12112_14_gram423_run0 := by decide +kernel

private theorem box12112_14_gram423_run : box12112_14_gram422_left.bind (run row12112Orientation.signs 26 0x51bab1a4b563b432b132a13242514310a3b2b372a352a152405154baa2b8a3b7a8b5a7b5a2857285a3657583b56353825082b832) = box12112_14_gram423_run0 :=
  box12112_14_gram423_run0_eq

def box12112_14_gram423 : Tree 12 := .close 26 0x51bab1a4b563b432b132a13242514310a3b2b372a352a152405154baa2b8a3b7a8b5a7b5a2857285a3657583b56353825082b832
private theorem box12112_14_gram423_checked : box12112_14_gram423.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram422_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram423_run (by decide +kernel)

private def box12112_14_gram424_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram422_right.bind (run row12112Orientation.signs 28 0xb1a4b432b132a132a3414231431043b2a17271324251405154baa7b5a3b5b563b372b43242514310a3b6a285b263b37240517285a6b25082))).map Grid.toRows)
private def box12112_14_gram424_run0 : Option (Grid 12) := box12112_14_gram424_run0Rows.map Grid.ofRows
private theorem box12112_14_gram424_run0_eq : (box12112_14_gram422_right.bind (run row12112Orientation.signs 28 0xb1a4b432b132a132a3414231431043b2a17271324251405154baa7b5a3b5b563b372b43242514310a3b6a285b263b37240517285a6b25082)) = box12112_14_gram424_run0 := by decide +kernel

private theorem box12112_14_gram424_run : box12112_14_gram422_right.bind (run row12112Orientation.signs 28 0xb1a4b432b132a132a3414231431043b2a17271324251405154baa7b5a3b5b563b372b43242514310a3b6a285b263b37240517285a6b25082) = box12112_14_gram424_run0 :=
  box12112_14_gram424_run0_eq

def box12112_14_gram424 : Tree 12 := .close 28 0xb1a4b432b132a132a3414231431043b2a17271324251405154baa7b5a3b5b563b372b43242514310a3b6a285b263b37240517285a6b25082
private theorem box12112_14_gram424_checked : box12112_14_gram424.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram422_right = true :=
  Tree.checkToFrom_close_eq box12112_14_gram424_run (by decide +kernel)

def box12112_14_gram422 : Tree 12 := .split 15 0xb37254baa8b57285b5637563b26376b2b372b832b2635163506365326132 2 8 (-171793892884060) box12112_14_gram423 box12112_14_gram424
private theorem box12112_14_gram422_checked : box12112_14_gram422.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram421_left = true :=
  Tree.checkToFrom_split_eq box12112_14_gram422_run box12112_14_gram422_left_eq box12112_14_gram422_right_eq box12112_14_gram423_checked box12112_14_gram424_checked

private def box12112_14_gram425_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram421_right.bind (run row12112Orientation.signs 32 0x325151bab1a5b563a132a3b8a2b8b873a3b2b372b362a352b132a2b8a3b6a8b5a2857285b873b5637563b263a6b276b2b372b362a152a2b8a8b5b873b563b2635163b36265326132))).map Grid.toRows)
private def box12112_14_gram425_run0 : Option (Grid 12) := box12112_14_gram425_run0Rows.map Grid.ofRows
private theorem box12112_14_gram425_run0_eq : (box12112_14_gram421_right.bind (run row12112Orientation.signs 32 0x325151bab1a5b563a132a3b8a2b8b873a3b2b372b362a352b132a2b8a3b6a8b5a2857285b873b5637563b263a6b276b2b372b362a152a2b8a8b5b873b563b2635163b36265326132)) = box12112_14_gram425_run0 := by decide +kernel

private def box12112_14_gram425_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram425_run0.bind (run row12112Orientation.signs 4 0x325151bab1a5b563))).map Grid.toRows)
private def box12112_14_gram425_run32 : Option (Grid 12) := box12112_14_gram425_run32Rows.map Grid.ofRows
private theorem box12112_14_gram425_run32_eq : (box12112_14_gram425_run0.bind (run row12112Orientation.signs 4 0x325151bab1a5b563)) = box12112_14_gram425_run32 := by decide +kernel

private theorem box12112_14_gram425_run : box12112_14_gram421_right.bind (run row12112Orientation.signs 36 0x325151bab1a5b563a132a3b8a2b8b873a3b2b372b362a352b132a2b8a3b6a8b5a2857285b873b5637563b263a6b276b2b372b362a152a2b8a8b5b873b563b2635163b36265326132) = box12112_14_gram425_run32 :=
  run_from_eq row12112Orientation.signs 32 4 0x325151bab1a5b563a132a3b8a2b8b873a3b2b372b362a352b132a2b8a3b6a8b5a2857285b873b5637563b263a6b276b2b372b362a152a2b8a8b5b873b563b2635163b36265326132 box12112_14_gram425_run0_eq (box12112_14_gram425_run32_eq)

def box12112_14_gram425 : Tree 12 := .close 36 0x325151bab1a5b563a132a3b8a2b8b873a3b2b372b362a352b132a2b8a3b6a8b5a2857285b873b5637563b263a6b276b2b372b362a152a2b8a8b5b873b563b2635163b36265326132
private theorem box12112_14_gram425_checked : box12112_14_gram425.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram421_right = true :=
  Tree.checkToFrom_close_eq box12112_14_gram425_run (by decide +kernel)

def box12112_14_gram421 : Tree 12 := .split 11 0xb263b3727285b263b372753242107283b26351322130 3 6 (51003243083561) box12112_14_gram422 box12112_14_gram425
private theorem box12112_14_gram421_checked : box12112_14_gram421.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram420_left = true :=
  Tree.checkToFrom_split_eq box12112_14_gram421_run box12112_14_gram421_left_eq box12112_14_gram421_right_eq box12112_14_gram422_checked box12112_14_gram425_checked

private def box12112_14_gram426_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram420_right.bind (run row12112Orientation.signs 32 0x51bab1a5b563b372a152b132a2b1b321b1a57285a1949183b563b263b372a17293627532b1329271a721a2857285a1949183b263b3729362753292715120728572837183b263b3729172815275326532813251322130))).map Grid.toRows)
private def box12112_14_gram426_run0 : Option (Grid 12) := box12112_14_gram426_run0Rows.map Grid.ofRows
private theorem box12112_14_gram426_run0_eq : (box12112_14_gram420_right.bind (run row12112Orientation.signs 32 0x51bab1a5b563b372a152b132a2b1b321b1a57285a1949183b563b263b372a17293627532b1329271a721a2857285a1949183b263b3729362753292715120728572837183b263b3729172815275326532813251322130)) = box12112_14_gram426_run0 := by decide +kernel

private def box12112_14_gram426_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram426_run0.bind (run row12112Orientation.signs 11 0x51bab1a5b563b372a152b132a2b1b321b1a57285a194))).map Grid.toRows)
private def box12112_14_gram426_run32 : Option (Grid 12) := box12112_14_gram426_run32Rows.map Grid.ofRows
private theorem box12112_14_gram426_run32_eq : (box12112_14_gram426_run0.bind (run row12112Orientation.signs 11 0x51bab1a5b563b372a152b132a2b1b321b1a57285a194)) = box12112_14_gram426_run32 := by decide +kernel

private theorem box12112_14_gram426_run : box12112_14_gram420_right.bind (run row12112Orientation.signs 43 0x51bab1a5b563b372a152b132a2b1b321b1a57285a1949183b563b263b372a17293627532b1329271a721a2857285a1949183b263b3729362753292715120728572837183b263b3729172815275326532813251322130) = box12112_14_gram426_run32 :=
  run_from_eq row12112Orientation.signs 32 11 0x51bab1a5b563b372a152b132a2b1b321b1a57285a1949183b563b263b372a17293627532b1329271a721a2857285a1949183b263b3729362753292715120728572837183b263b3729172815275326532813251322130 box12112_14_gram426_run0_eq (box12112_14_gram426_run32_eq)

def box12112_14_gram426 : Tree 12 := .close 43 0x51bab1a5b563b372a152b132a2b1b321b1a57285a1949183b563b263b372a17293627532b1329271a721a2857285a1949183b263b3729362753292715120728572837183b263b3729172815275326532813251322130
private theorem box12112_14_gram426_checked : box12112_14_gram426.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram420_right = true :=
  Tree.checkToFrom_close_eq box12112_14_gram426_run (by decide +kernel)

def box12112_14_gram420 : Tree 12 := .split 16 0xb263b3727285b263b37275327285b173b263b37275327285b263753272855082 2 3 (34436098497092) box12112_14_gram421 box12112_14_gram426
private theorem box12112_14_gram420_checked : box12112_14_gram420.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram418_right = true :=
  Tree.checkToFrom_split_eq box12112_14_gram420_run box12112_14_gram420_left_eq box12112_14_gram420_right_eq box12112_14_gram421_checked box12112_14_gram426_checked

def box12112_14_gram418 : Tree 12 := .split 6 0x756376835163516265326132 2 8 (-183382146069543) box12112_14_gram419 box12112_14_gram420
private theorem box12112_14_gram418_checked : box12112_14_gram418.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram406_right = true :=
  Tree.checkToFrom_split_eq box12112_14_gram418_run box12112_14_gram418_left_eq box12112_14_gram418_right_eq box12112_14_gram419_checked box12112_14_gram420_checked

def box12112_14_gram406 : Tree 12 := .split 2 0x72832130 3 6 (39037442363796) box12112_14_gram407 box12112_14_gram418
private theorem box12112_14_gram406_checked : box12112_14_gram406.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram405_left = true :=
  Tree.checkToFrom_split_eq box12112_14_gram406_run box12112_14_gram406_left_eq box12112_14_gram406_right_eq box12112_14_gram407_checked box12112_14_gram418_checked

private def box12112_14_gram427_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram405_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_14_gram427_run0 : Option (Grid 12) := box12112_14_gram427_run0Rows.map Grid.ofRows
private theorem box12112_14_gram427_run0_eq : (box12112_14_gram405_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_14_gram427_run0 := by decide +kernel

private theorem box12112_14_gram427_run : box12112_14_gram405_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_14_gram427_run0 :=
  box12112_14_gram427_run0_eq

def box12112_14_gram427 : Tree 12 := .close 1 0x8032
private theorem box12112_14_gram427_checked : box12112_14_gram427.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram405_right = true :=
  Tree.checkToFrom_close_eq box12112_14_gram427_run (by decide +kernel)

def box12112_14_gram405 : Tree 12 := .split 1 0x8652 2 3 (47725595521405) box12112_14_gram406 box12112_14_gram427
theorem box12112_14_gram405_checked : box12112_14_gram405.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram404_left = true :=
  Tree.checkToFrom_split_eq box12112_14_gram405_run box12112_14_gram405_left_eq box12112_14_gram405_right_eq box12112_14_gram406_checked box12112_14_gram427_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
