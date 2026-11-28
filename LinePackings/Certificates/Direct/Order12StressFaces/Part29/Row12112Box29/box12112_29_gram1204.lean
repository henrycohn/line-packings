module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box29.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box29.Bounds

/-! # Gram checks for row 12112 on coherence interval 29

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12112_29_gram1204_run : box12112_29_gram1180_right.bind (run row12112Orientation.signs 0 0x0) = box12112_29_gram1180_right :=
  run_from_zero row12112Orientation.signs 0 box12112_29_gram1180_right

private def box12112_29_gram1204_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1180_right 0 0 2 3 (92604431961133) false).map Grid.toRows)
private def box12112_29_gram1204_left : Option (Grid 12) := box12112_29_gram1204_leftRows.map Grid.ofRows
private theorem box12112_29_gram1204_left_eq : splitChild? row12112Orientation.signs box12112_29_gram1180_right 0 0 2 3 (92604431961133) false = box12112_29_gram1204_left := by decide +kernel

private def box12112_29_gram1204_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1180_right 0 0 2 3 (92604431961133) true).map Grid.toRows)
private def box12112_29_gram1204_right : Option (Grid 12) := box12112_29_gram1204_rightRows.map Grid.ofRows
private theorem box12112_29_gram1204_right_eq : splitChild? row12112Orientation.signs box12112_29_gram1180_right 0 0 2 3 (92604431961133) true = box12112_29_gram1204_right := by decide +kernel

private def box12112_29_gram1205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1204_left.bind (run row12112Orientation.signs 1 0x6032))).map Grid.toRows)
private def box12112_29_gram1205_run0 : Option (Grid 12) := box12112_29_gram1205_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1205_run0_eq : (box12112_29_gram1204_left.bind (run row12112Orientation.signs 1 0x6032)) = box12112_29_gram1205_run0 := by decide +kernel

private theorem box12112_29_gram1205_run : box12112_29_gram1204_left.bind (run row12112Orientation.signs 1 0x6032) = box12112_29_gram1205_run0 :=
  box12112_29_gram1205_run0_eq

private def box12112_29_gram1205_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1205_run0 0 0 3 6 (162342458317132) false).map Grid.toRows)
private def box12112_29_gram1205_left : Option (Grid 12) := box12112_29_gram1205_leftRows.map Grid.ofRows
private theorem box12112_29_gram1205_left_eq : splitChild? row12112Orientation.signs box12112_29_gram1205_run0 0 0 3 6 (162342458317132) false = box12112_29_gram1205_left := by decide +kernel

private def box12112_29_gram1205_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1205_run0 0 0 3 6 (162342458317132) true).map Grid.toRows)
private def box12112_29_gram1205_right : Option (Grid 12) := box12112_29_gram1205_rightRows.map Grid.ofRows
private theorem box12112_29_gram1205_right_eq : splitChild? row12112Orientation.signs box12112_29_gram1205_run0 0 0 3 6 (162342458317132) true = box12112_29_gram1205_right := by decide +kernel

private def box12112_29_gram1206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1205_left.bind (run row12112Orientation.signs 4 0x7063768386736130))).map Grid.toRows)
private def box12112_29_gram1206_run0 : Option (Grid 12) := box12112_29_gram1206_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1206_run0_eq : (box12112_29_gram1205_left.bind (run row12112Orientation.signs 4 0x7063768386736130)) = box12112_29_gram1206_run0 := by decide +kernel

private theorem box12112_29_gram1206_run : box12112_29_gram1205_left.bind (run row12112Orientation.signs 4 0x7063768386736130) = box12112_29_gram1206_run0 :=
  box12112_29_gram1206_run0_eq

private def box12112_29_gram1206_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1206_run0 0 0 2 8 (-74327698933507) false).map Grid.toRows)
private def box12112_29_gram1206_left : Option (Grid 12) := box12112_29_gram1206_leftRows.map Grid.ofRows
private theorem box12112_29_gram1206_left_eq : splitChild? row12112Orientation.signs box12112_29_gram1206_run0 0 0 2 8 (-74327698933507) false = box12112_29_gram1206_left := by decide +kernel

private def box12112_29_gram1206_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1206_run0 0 0 2 8 (-74327698933507) true).map Grid.toRows)
private def box12112_29_gram1206_right : Option (Grid 12) := box12112_29_gram1206_rightRows.map Grid.ofRows
private theorem box12112_29_gram1206_right_eq : splitChild? row12112Orientation.signs box12112_29_gram1206_run0 0 0 2 8 (-74327698933507) true = box12112_29_gram1206_right := by decide +kernel

private def box12112_29_gram1207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1206_left.bind (run row12112Orientation.signs 6 0xb387b873b263b387b8736582))).map Grid.toRows)
private def box12112_29_gram1207_run0 : Option (Grid 12) := box12112_29_gram1207_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1207_run0_eq : (box12112_29_gram1206_left.bind (run row12112Orientation.signs 6 0xb387b873b263b387b8736582)) = box12112_29_gram1207_run0 := by decide +kernel

private theorem box12112_29_gram1207_run : box12112_29_gram1206_left.bind (run row12112Orientation.signs 6 0xb387b873b263b387b8736582) = box12112_29_gram1207_run0 :=
  box12112_29_gram1207_run0_eq

private def box12112_29_gram1207_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1207_run0 0 0 2 3 (60965778312486) false).map Grid.toRows)
private def box12112_29_gram1207_left : Option (Grid 12) := box12112_29_gram1207_leftRows.map Grid.ofRows
private theorem box12112_29_gram1207_left_eq : splitChild? row12112Orientation.signs box12112_29_gram1207_run0 0 0 2 3 (60965778312486) false = box12112_29_gram1207_left := by decide +kernel

private def box12112_29_gram1207_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1207_run0 0 0 2 3 (60965778312486) true).map Grid.toRows)
private def box12112_29_gram1207_right : Option (Grid 12) := box12112_29_gram1207_rightRows.map Grid.ofRows
private theorem box12112_29_gram1207_right_eq : splitChild? row12112Orientation.signs box12112_29_gram1207_run0 0 0 2 3 (60965778312486) true = box12112_29_gram1207_right := by decide +kernel

private def box12112_29_gram1208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1207_left.bind (run row12112Orientation.signs 12 0x32b6b283b873b362b387b873b263b362b387b873b263b362))).map Grid.toRows)
private def box12112_29_gram1208_run0 : Option (Grid 12) := box12112_29_gram1208_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1208_run0_eq : (box12112_29_gram1207_left.bind (run row12112Orientation.signs 12 0x32b6b283b873b362b387b873b263b362b387b873b263b362)) = box12112_29_gram1208_run0 := by decide +kernel

private theorem box12112_29_gram1208_run : box12112_29_gram1207_left.bind (run row12112Orientation.signs 12 0x32b6b283b873b362b387b873b263b362b387b873b263b362) = box12112_29_gram1208_run0 :=
  box12112_29_gram1208_run0_eq

def box12112_29_gram1208 : Tree 12 := .close 12 0x32b6b283b873b362b387b873b263b362b387b873b263b362
private theorem box12112_29_gram1208_checked : box12112_29_gram1208.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1207_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram1208_run (by decide +kernel)

private def box12112_29_gram1209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1207_right.bind (run row12112Orientation.signs 19 0x9271b387b873b263b362b387b873b263b362b387b873b263b362b26372638162613272302130))).map Grid.toRows)
private def box12112_29_gram1209_run0 : Option (Grid 12) := box12112_29_gram1209_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1209_run0_eq : (box12112_29_gram1207_right.bind (run row12112Orientation.signs 19 0x9271b387b873b263b362b387b873b263b362b387b873b263b362b26372638162613272302130)) = box12112_29_gram1209_run0 := by decide +kernel

private theorem box12112_29_gram1209_run : box12112_29_gram1207_right.bind (run row12112Orientation.signs 19 0x9271b387b873b263b362b387b873b263b362b387b873b263b362b26372638162613272302130) = box12112_29_gram1209_run0 :=
  box12112_29_gram1209_run0_eq

private def box12112_29_gram1209_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1209_run0 0 0 3 6 (138848976604445) false).map Grid.toRows)
private def box12112_29_gram1209_left : Option (Grid 12) := box12112_29_gram1209_leftRows.map Grid.ofRows
private theorem box12112_29_gram1209_left_eq : splitChild? row12112Orientation.signs box12112_29_gram1209_run0 0 0 3 6 (138848976604445) false = box12112_29_gram1209_left := by decide +kernel

private def box12112_29_gram1209_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1209_run0 0 0 3 6 (138848976604445) true).map Grid.toRows)
private def box12112_29_gram1209_right : Option (Grid 12) := box12112_29_gram1209_rightRows.map Grid.ofRows
private theorem box12112_29_gram1209_right_eq : splitChild? row12112Orientation.signs box12112_29_gram1209_run0 0 0 3 6 (138848976604445) true = box12112_29_gram1209_right := by decide +kernel

private def box12112_29_gram1210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1209_left.bind (run row12112Orientation.signs 11 0x86737263763272857683b17375635162653261326032))).map Grid.toRows)
private def box12112_29_gram1210_run0 : Option (Grid 12) := box12112_29_gram1210_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1210_run0_eq : (box12112_29_gram1209_left.bind (run row12112Orientation.signs 11 0x86737263763272857683b17375635162653261326032)) = box12112_29_gram1210_run0 := by decide +kernel

private theorem box12112_29_gram1210_run : box12112_29_gram1209_left.bind (run row12112Orientation.signs 11 0x86737263763272857683b17375635162653261326032) = box12112_29_gram1210_run0 :=
  box12112_29_gram1210_run0_eq

private def box12112_29_gram1210_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1210_run0 0 0 2 8 (-96827986068340) false).map Grid.toRows)
private def box12112_29_gram1210_left : Option (Grid 12) := box12112_29_gram1210_leftRows.map Grid.ofRows
private theorem box12112_29_gram1210_left_eq : splitChild? row12112Orientation.signs box12112_29_gram1210_run0 0 0 2 8 (-96827986068340) false = box12112_29_gram1210_left := by decide +kernel

private def box12112_29_gram1210_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1210_run0 0 0 2 8 (-96827986068340) true).map Grid.toRows)
private def box12112_29_gram1210_right : Option (Grid 12) := box12112_29_gram1210_rightRows.map Grid.ofRows
private theorem box12112_29_gram1210_right_eq : splitChild? row12112Orientation.signs box12112_29_gram1210_run0 0 0 2 8 (-96827986068340) true = box12112_29_gram1210_right := by decide +kernel

private def box12112_29_gram1211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1210_left.bind (run row12112Orientation.signs 20 0xb263b387b873b362b387b873b263b362b387b873b263b362b3875186b873b2639172b3627285b263))).map Grid.toRows)
private def box12112_29_gram1211_run0 : Option (Grid 12) := box12112_29_gram1211_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1211_run0_eq : (box12112_29_gram1210_left.bind (run row12112Orientation.signs 20 0xb263b387b873b362b387b873b263b362b387b873b263b362b3875186b873b2639172b3627285b263)) = box12112_29_gram1211_run0 := by decide +kernel

private theorem box12112_29_gram1211_run : box12112_29_gram1210_left.bind (run row12112Orientation.signs 20 0xb263b387b873b362b387b873b263b362b387b873b263b362b3875186b873b2639172b3627285b263) = box12112_29_gram1211_run0 :=
  box12112_29_gram1211_run0_eq

private def box12112_29_gram1211_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1211_run0 0 0 2 3 (76785105136809) false).map Grid.toRows)
private def box12112_29_gram1211_left : Option (Grid 12) := box12112_29_gram1211_leftRows.map Grid.ofRows
private theorem box12112_29_gram1211_left_eq : splitChild? row12112Orientation.signs box12112_29_gram1211_run0 0 0 2 3 (76785105136809) false = box12112_29_gram1211_left := by decide +kernel

private def box12112_29_gram1211_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1211_run0 0 0 2 3 (76785105136809) true).map Grid.toRows)
private def box12112_29_gram1211_right : Option (Grid 12) := box12112_29_gram1211_rightRows.map Grid.ofRows
private theorem box12112_29_gram1211_right_eq : splitChild? row12112Orientation.signs box12112_29_gram1211_run0 0 0 2 3 (76785105136809) true = box12112_29_gram1211_right := by decide +kernel

private def box12112_29_gram1212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1211_left.bind (run row12112Orientation.signs 24 0x87327231213032b6728582b3b2837183b873b263b372b36281327132813072857563b2637263b3628062653260322130))).map Grid.toRows)
private def box12112_29_gram1212_run0 : Option (Grid 12) := box12112_29_gram1212_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1212_run0_eq : (box12112_29_gram1211_left.bind (run row12112Orientation.signs 24 0x87327231213032b6728582b3b2837183b873b263b372b36281327132813072857563b2637263b3628062653260322130)) = box12112_29_gram1212_run0 := by decide +kernel

private theorem box12112_29_gram1212_run : box12112_29_gram1211_left.bind (run row12112Orientation.signs 24 0x87327231213032b6728582b3b2837183b873b263b372b36281327132813072857563b2637263b3628062653260322130) = box12112_29_gram1212_run0 :=
  box12112_29_gram1212_run0_eq

def box12112_29_gram1212 : Tree 12 := .close 24 0x87327231213032b6728582b3b2837183b873b263b372b36281327132813072857563b2637263b3628062653260322130
private theorem box12112_29_gram1212_checked : box12112_29_gram1212.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1211_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram1212_run (by decide +kernel)

private def box12112_29_gram1213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1211_right.bind (run row12112Orientation.signs 32 0x403143214230b263b372b362403143214230b263b372b362403143214210b263b372b36240314321b263b37243916521421072857563b263726342535182b362936291628162b062653261325132603292712130))).map Grid.toRows)
private def box12112_29_gram1213_run0 : Option (Grid 12) := box12112_29_gram1213_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1213_run0_eq : (box12112_29_gram1211_right.bind (run row12112Orientation.signs 32 0x403143214230b263b372b362403143214230b263b372b362403143214210b263b372b36240314321b263b37243916521421072857563b263726342535182b362936291628162b062653261325132603292712130)) = box12112_29_gram1213_run0 := by decide +kernel

private def box12112_29_gram1213_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1213_run0.bind (run row12112Orientation.signs 10 0x403143214230b263b372b362403143214230b263))).map Grid.toRows)
private def box12112_29_gram1213_run32 : Option (Grid 12) := box12112_29_gram1213_run32Rows.map Grid.ofRows
private theorem box12112_29_gram1213_run32_eq : (box12112_29_gram1213_run0.bind (run row12112Orientation.signs 10 0x403143214230b263b372b362403143214230b263)) = box12112_29_gram1213_run32 := by decide +kernel

private theorem box12112_29_gram1213_run : box12112_29_gram1211_right.bind (run row12112Orientation.signs 42 0x403143214230b263b372b362403143214230b263b372b362403143214210b263b372b36240314321b263b37243916521421072857563b263726342535182b362936291628162b062653261325132603292712130) = box12112_29_gram1213_run32 :=
  run_from_eq row12112Orientation.signs 32 10 0x403143214230b263b372b362403143214230b263b372b362403143214210b263b372b36240314321b263b37243916521421072857563b263726342535182b362936291628162b062653261325132603292712130 box12112_29_gram1213_run0_eq (box12112_29_gram1213_run32_eq)

private def box12112_29_gram1213_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1213_run32 0 0 3 6 (127102235748101) false).map Grid.toRows)
private def box12112_29_gram1213_left : Option (Grid 12) := box12112_29_gram1213_leftRows.map Grid.ofRows
private theorem box12112_29_gram1213_left_eq : splitChild? row12112Orientation.signs box12112_29_gram1213_run32 0 0 3 6 (127102235748101) false = box12112_29_gram1213_left := by decide +kernel

private def box12112_29_gram1213_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1213_run32 0 0 3 6 (127102235748101) true).map Grid.toRows)
private def box12112_29_gram1213_right : Option (Grid 12) := box12112_29_gram1213_rightRows.map Grid.ofRows
private theorem box12112_29_gram1213_right_eq : splitChild? row12112Orientation.signs box12112_29_gram1213_run32 0 0 3 6 (127102235748101) true = box12112_29_gram1213_right := by decide +kernel

private def box12112_29_gram1214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1213_left.bind (run row12112Orientation.signs 32 0x21b7b1a4b263b372b362a142a2b142b1b42142304296b194b263b372b172b362645140316521b4214321b980423054ba4296b873b563b263b063b372b172b362b432b13251329071645154ba5386a1948673b563b2637063b372b362916290627632b43261326032403143214230))).map Grid.toRows)
private def box12112_29_gram1214_run0 : Option (Grid 12) := box12112_29_gram1214_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1214_run0_eq : (box12112_29_gram1213_left.bind (run row12112Orientation.signs 32 0x21b7b1a4b263b372b362a142a2b142b1b42142304296b194b263b372b172b362645140316521b4214321b980423054ba4296b873b563b263b063b372b172b362b432b13251329071645154ba5386a1948673b563b2637063b372b362916290627632b43261326032403143214230)) = box12112_29_gram1214_run0 := by decide +kernel

private def box12112_29_gram1214_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1214_run0.bind (run row12112Orientation.signs 23 0x21b7b1a4b263b372b362a142a2b142b1b42142304296b194b263b372b172b362645140316521b4214321b9804230))).map Grid.toRows)
private def box12112_29_gram1214_run32 : Option (Grid 12) := box12112_29_gram1214_run32Rows.map Grid.ofRows
private theorem box12112_29_gram1214_run32_eq : (box12112_29_gram1214_run0.bind (run row12112Orientation.signs 23 0x21b7b1a4b263b372b362a142a2b142b1b42142304296b194b263b372b172b362645140316521b4214321b9804230)) = box12112_29_gram1214_run32 := by decide +kernel

private theorem box12112_29_gram1214_run : box12112_29_gram1213_left.bind (run row12112Orientation.signs 55 0x21b7b1a4b263b372b362a142a2b142b1b42142304296b194b263b372b172b362645140316521b4214321b980423054ba4296b873b563b263b063b372b172b362b432b13251329071645154ba5386a1948673b563b2637063b372b362916290627632b43261326032403143214230) = box12112_29_gram1214_run32 :=
  run_from_eq row12112Orientation.signs 32 23 0x21b7b1a4b263b372b362a142a2b142b1b42142304296b194b263b372b172b362645140316521b4214321b980423054ba4296b873b563b263b063b372b172b362b432b13251329071645154ba5386a1948673b563b2637063b372b362916290627632b43261326032403143214230 box12112_29_gram1214_run0_eq (box12112_29_gram1214_run32_eq)

def box12112_29_gram1214 : Tree 12 := .close 55 0x21b7b1a4b263b372b362a142a2b142b1b42142304296b194b263b372b172b362645140316521b4214321b980423054ba4296b873b563b263b063b372b172b362b432b13251329071645154ba5386a1948673b563b2637063b372b362916290627632b43261326032403143214230
private theorem box12112_29_gram1214_checked : box12112_29_gram1214.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1213_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram1214_run (by decide +kernel)

private def box12112_29_gram1215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1213_right.bind (run row12112Orientation.signs 32 0xb194917474b2b17242b14251b4217421b98074baa7b8b986b8738673b2637263b063b372b172b362b13276837483b26384535182b3629162816290627632b4326132))).map Grid.toRows)
private def box12112_29_gram1215_run0 : Option (Grid 12) := box12112_29_gram1215_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1215_run0_eq : (box12112_29_gram1213_right.bind (run row12112Orientation.signs 32 0xb194917474b2b17242b14251b4217421b98074baa7b8b986b8738673b2637263b063b372b172b362b13276837483b26384535182b3629162816290627632b4326132)) = box12112_29_gram1215_run0 := by decide +kernel

private def box12112_29_gram1215_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1215_run0.bind (run row12112Orientation.signs 1 0xb194))).map Grid.toRows)
private def box12112_29_gram1215_run32 : Option (Grid 12) := box12112_29_gram1215_run32Rows.map Grid.ofRows
private theorem box12112_29_gram1215_run32_eq : (box12112_29_gram1215_run0.bind (run row12112Orientation.signs 1 0xb194)) = box12112_29_gram1215_run32 := by decide +kernel

private theorem box12112_29_gram1215_run : box12112_29_gram1213_right.bind (run row12112Orientation.signs 33 0xb194917474b2b17242b14251b4217421b98074baa7b8b986b8738673b2637263b063b372b172b362b13276837483b26384535182b3629162816290627632b4326132) = box12112_29_gram1215_run32 :=
  run_from_eq row12112Orientation.signs 32 1 0xb194917474b2b17242b14251b4217421b98074baa7b8b986b8738673b2637263b063b372b172b362b13276837483b26384535182b3629162816290627632b4326132 box12112_29_gram1215_run0_eq (box12112_29_gram1215_run32_eq)

def box12112_29_gram1215 : Tree 12 := .close 33 0xb194917474b2b17242b14251b4217421b98074baa7b8b986b8738673b2637263b063b372b172b362b13276837483b26384535182b3629162816290627632b4326132
private theorem box12112_29_gram1215_checked : box12112_29_gram1215.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1213_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram1215_run (by decide +kernel)

def box12112_29_gram1213 : Tree 12 := .split 42 0x403143214230b263b372b362403143214230b263b372b362403143214210b263b372b36240314321b263b37243916521421072857563b263726342535182b362936291628162b062653261325132603292712130 3 6 (127102235748101) box12112_29_gram1214 box12112_29_gram1215
private theorem box12112_29_gram1213_checked : box12112_29_gram1213.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1211_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram1213_run box12112_29_gram1213_left_eq box12112_29_gram1213_right_eq box12112_29_gram1214_checked box12112_29_gram1215_checked

def box12112_29_gram1211 : Tree 12 := .split 20 0xb263b387b873b362b387b873b263b362b387b873b263b362b3875186b873b2639172b3627285b263 2 3 (76785105136809) box12112_29_gram1212 box12112_29_gram1213
private theorem box12112_29_gram1211_checked : box12112_29_gram1211.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1210_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram1211_run box12112_29_gram1211_left_eq box12112_29_gram1211_right_eq box12112_29_gram1212_checked box12112_29_gram1213_checked

private def box12112_29_gram1216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1210_right.bind (run row12112Orientation.signs 5 0x80323280326060828062))).map Grid.toRows)
private def box12112_29_gram1216_run0 : Option (Grid 12) := box12112_29_gram1216_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1216_run0_eq : (box12112_29_gram1210_right.bind (run row12112Orientation.signs 5 0x80323280326060828062)) = box12112_29_gram1216_run0 := by decide +kernel

private theorem box12112_29_gram1216_run : box12112_29_gram1210_right.bind (run row12112Orientation.signs 5 0x80323280326060828062) = box12112_29_gram1216_run0 :=
  box12112_29_gram1216_run0_eq

def box12112_29_gram1216 : Tree 12 := .close 5 0x80323280326060828062
private theorem box12112_29_gram1216_checked : box12112_29_gram1216.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1210_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram1216_run (by decide +kernel)

def box12112_29_gram1210 : Tree 12 := .split 11 0x86737263763272857683b17375635162653261326032 2 8 (-96827986068340) box12112_29_gram1211 box12112_29_gram1216
private theorem box12112_29_gram1210_checked : box12112_29_gram1210.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1209_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram1210_run box12112_29_gram1210_left_eq box12112_29_gram1210_right_eq box12112_29_gram1211_checked box12112_29_gram1216_checked

private def box12112_29_gram1217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1209_right.bind (run row12112Orientation.signs 32 0xb1a4a154b1725162a152b432b132a261425143214210a6b8a8b5a6857285a15482b35493b58395836583b8738673b563b2634253b3625362516263526152653261325132439176212130b38793b632b65386b28651867285b8738673756391725162653272617621b38732b6b38672857593768395836583b8738673b362936281626132))).map Grid.toRows)
private def box12112_29_gram1217_run0 : Option (Grid 12) := box12112_29_gram1217_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1217_run0_eq : (box12112_29_gram1209_right.bind (run row12112Orientation.signs 32 0xb1a4a154b1725162a152b432b132a261425143214210a6b8a8b5a6857285a15482b35493b58395836583b8738673b563b2634253b3625362516263526152653261325132439176212130b38793b632b65386b28651867285b8738673756391725162653272617621b38732b6b38672857593768395836583b8738673b362936281626132)) = box12112_29_gram1217_run0 := by decide +kernel

private def box12112_29_gram1217_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1217_run0.bind (run row12112Orientation.signs 32 0xb1a4a154b1725162a152b432b132a261425143214210a6b8a8b5a6857285a15482b35493b58395836583b8738673b563b2634253b3625362516263526152653261325132))).map Grid.toRows)
private def box12112_29_gram1217_run32 : Option (Grid 12) := box12112_29_gram1217_run32Rows.map Grid.ofRows
private theorem box12112_29_gram1217_run32_eq : (box12112_29_gram1217_run0.bind (run row12112Orientation.signs 32 0xb1a4a154b1725162a152b432b132a261425143214210a6b8a8b5a6857285a15482b35493b58395836583b8738673b563b2634253b3625362516263526152653261325132)) = box12112_29_gram1217_run32 := by decide +kernel

private def box12112_29_gram1217_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1217_run32.bind (run row12112Orientation.signs 2 0xb1a4a154))).map Grid.toRows)
private def box12112_29_gram1217_run64 : Option (Grid 12) := box12112_29_gram1217_run64Rows.map Grid.ofRows
private theorem box12112_29_gram1217_run64_eq : (box12112_29_gram1217_run32.bind (run row12112Orientation.signs 2 0xb1a4a154)) = box12112_29_gram1217_run64 := by decide +kernel

private theorem box12112_29_gram1217_run : box12112_29_gram1209_right.bind (run row12112Orientation.signs 66 0xb1a4a154b1725162a152b432b132a261425143214210a6b8a8b5a6857285a15482b35493b58395836583b8738673b563b2634253b3625362516263526152653261325132439176212130b38793b632b65386b28651867285b8738673756391725162653272617621b38732b6b38672857593768395836583b8738673b362936281626132) = box12112_29_gram1217_run64 :=
  run_from_eq row12112Orientation.signs 32 34 0xb1a4a154b1725162a152b432b132a261425143214210a6b8a8b5a6857285a15482b35493b58395836583b8738673b563b2634253b3625362516263526152653261325132439176212130b38793b632b65386b28651867285b8738673756391725162653272617621b38732b6b38672857593768395836583b8738673b362936281626132 box12112_29_gram1217_run0_eq (run_from_eq row12112Orientation.signs 32 2 0xb1a4a154b1725162a152b432b132a261425143214210a6b8a8b5a6857285a15482b35493b58395836583b8738673b563b2634253b3625362516263526152653261325132 box12112_29_gram1217_run32_eq (box12112_29_gram1217_run64_eq))

def box12112_29_gram1217 : Tree 12 := .close 66 0xb1a4a154b1725162a152b432b132a261425143214210a6b8a8b5a6857285a15482b35493b58395836583b8738673b563b2634253b3625362516263526152653261325132439176212130b38793b632b65386b28651867285b8738673756391725162653272617621b38732b6b38672857593768395836583b8738673b362936281626132
private theorem box12112_29_gram1217_checked : box12112_29_gram1217.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1209_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram1217_run (by decide +kernel)

def box12112_29_gram1209 : Tree 12 := .split 19 0x9271b387b873b263b362b387b873b263b362b387b873b263b362b26372638162613272302130 3 6 (138848976604445) box12112_29_gram1210 box12112_29_gram1217
private theorem box12112_29_gram1209_checked : box12112_29_gram1209.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1207_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram1209_run box12112_29_gram1209_left_eq box12112_29_gram1209_right_eq box12112_29_gram1210_checked box12112_29_gram1217_checked

def box12112_29_gram1207 : Tree 12 := .split 6 0xb387b873b263b387b8736582 2 3 (60965778312486) box12112_29_gram1208 box12112_29_gram1209
private theorem box12112_29_gram1207_checked : box12112_29_gram1207.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1206_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram1207_run box12112_29_gram1207_left_eq box12112_29_gram1207_right_eq box12112_29_gram1208_checked box12112_29_gram1209_checked

private def box12112_29_gram1218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1206_right.bind (run row12112Orientation.signs 7 0x80b7b0867083b863608280628620))).map Grid.toRows)
private def box12112_29_gram1218_run0 : Option (Grid 12) := box12112_29_gram1218_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1218_run0_eq : (box12112_29_gram1206_right.bind (run row12112Orientation.signs 7 0x80b7b0867083b863608280628620)) = box12112_29_gram1218_run0 := by decide +kernel

private theorem box12112_29_gram1218_run : box12112_29_gram1206_right.bind (run row12112Orientation.signs 7 0x80b7b0867083b863608280628620) = box12112_29_gram1218_run0 :=
  box12112_29_gram1218_run0_eq

def box12112_29_gram1218 : Tree 12 := .close 7 0x80b7b0867083b863608280628620
private theorem box12112_29_gram1218_checked : box12112_29_gram1218.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1206_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram1218_run (by decide +kernel)

def box12112_29_gram1206 : Tree 12 := .split 4 0x7063768386736130 2 8 (-74327698933507) box12112_29_gram1207 box12112_29_gram1218
private theorem box12112_29_gram1206_checked : box12112_29_gram1206.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1205_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram1206_run box12112_29_gram1206_left_eq box12112_29_gram1206_right_eq box12112_29_gram1207_checked box12112_29_gram1218_checked

private def box12112_29_gram1219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1205_right.bind (run row12112Orientation.signs 3 0xb387b386b863))).map Grid.toRows)
private def box12112_29_gram1219_run0 : Option (Grid 12) := box12112_29_gram1219_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1219_run0_eq : (box12112_29_gram1205_right.bind (run row12112Orientation.signs 3 0xb387b386b863)) = box12112_29_gram1219_run0 := by decide +kernel

private theorem box12112_29_gram1219_run : box12112_29_gram1205_right.bind (run row12112Orientation.signs 3 0xb387b386b863) = box12112_29_gram1219_run0 :=
  box12112_29_gram1219_run0_eq

def box12112_29_gram1219 : Tree 12 := .close 3 0xb387b386b863
private theorem box12112_29_gram1219_checked : box12112_29_gram1219.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1205_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram1219_run (by decide +kernel)

def box12112_29_gram1205 : Tree 12 := .split 1 0x6032 3 6 (162342458317132) box12112_29_gram1206 box12112_29_gram1219
private theorem box12112_29_gram1205_checked : box12112_29_gram1205.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1204_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram1205_run box12112_29_gram1205_left_eq box12112_29_gram1205_right_eq box12112_29_gram1206_checked box12112_29_gram1219_checked

private def box12112_29_gram1220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1204_right.bind (run row12112Orientation.signs 15 0x213042103210213032107632213061203210728321303210425372302130))).map Grid.toRows)
private def box12112_29_gram1220_run0 : Option (Grid 12) := box12112_29_gram1220_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1220_run0_eq : (box12112_29_gram1204_right.bind (run row12112Orientation.signs 15 0x213042103210213032107632213061203210728321303210425372302130)) = box12112_29_gram1220_run0 := by decide +kernel

private theorem box12112_29_gram1220_run : box12112_29_gram1204_right.bind (run row12112Orientation.signs 15 0x213042103210213032107632213061203210728321303210425372302130) = box12112_29_gram1220_run0 :=
  box12112_29_gram1220_run0_eq

private def box12112_29_gram1220_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1220_run0 0 0 3 6 (162342458317132) false).map Grid.toRows)
private def box12112_29_gram1220_left : Option (Grid 12) := box12112_29_gram1220_leftRows.map Grid.ofRows
private theorem box12112_29_gram1220_left_eq : splitChild? row12112Orientation.signs box12112_29_gram1220_run0 0 0 3 6 (162342458317132) false = box12112_29_gram1220_left := by decide +kernel

private def box12112_29_gram1220_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1220_run0 0 0 3 6 (162342458317132) true).map Grid.toRows)
private def box12112_29_gram1220_right : Option (Grid 12) := box12112_29_gram1220_rightRows.map Grid.ofRows
private theorem box12112_29_gram1220_right_eq : splitChild? row12112Orientation.signs box12112_29_gram1220_run0 0 0 3 6 (162342458317132) true = box12112_29_gram1220_right := by decide +kernel

private def box12112_29_gram1221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1220_left.bind (run row12112Orientation.signs 32 0xb432b1324251513243214230b387b873b263b3625142403143214230b387b873b263b3624031432142304210b387b873b263b36240314321b387b873b263439172639362916292717261b120b387b3867683b87386737263b06361326032))).map Grid.toRows)
private def box12112_29_gram1221_run0 : Option (Grid 12) := box12112_29_gram1221_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1221_run0_eq : (box12112_29_gram1220_left.bind (run row12112Orientation.signs 32 0xb432b1324251513243214230b387b873b263b3625142403143214230b387b873b263b3624031432142304210b387b873b263b36240314321b387b873b263439172639362916292717261b120b387b3867683b87386737263b06361326032)) = box12112_29_gram1221_run0 := by decide +kernel

private def box12112_29_gram1221_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1221_run0.bind (run row12112Orientation.signs 15 0xb432b1324251513243214230b387b873b263b3625142403143214230b387))).map Grid.toRows)
private def box12112_29_gram1221_run32 : Option (Grid 12) := box12112_29_gram1221_run32Rows.map Grid.ofRows
private theorem box12112_29_gram1221_run32_eq : (box12112_29_gram1221_run0.bind (run row12112Orientation.signs 15 0xb432b1324251513243214230b387b873b263b3625142403143214230b387)) = box12112_29_gram1221_run32 := by decide +kernel

private theorem box12112_29_gram1221_run : box12112_29_gram1220_left.bind (run row12112Orientation.signs 47 0xb432b1324251513243214230b387b873b263b3625142403143214230b387b873b263b3624031432142304210b387b873b263b36240314321b387b873b263439172639362916292717261b120b387b3867683b87386737263b06361326032) = box12112_29_gram1221_run32 :=
  run_from_eq row12112Orientation.signs 32 15 0xb432b1324251513243214230b387b873b263b3625142403143214230b387b873b263b3624031432142304210b387b873b263b36240314321b387b873b263439172639362916292717261b120b387b3867683b87386737263b06361326032 box12112_29_gram1221_run0_eq (box12112_29_gram1221_run32_eq)

private def box12112_29_gram1221_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1221_run32 0 0 2 8 (-85974793528786) false).map Grid.toRows)
private def box12112_29_gram1221_left : Option (Grid 12) := box12112_29_gram1221_leftRows.map Grid.ofRows
private theorem box12112_29_gram1221_left_eq : splitChild? row12112Orientation.signs box12112_29_gram1221_run32 0 0 2 8 (-85974793528786) false = box12112_29_gram1221_left := by decide +kernel

private def box12112_29_gram1221_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1221_run32 0 0 2 8 (-85974793528786) true).map Grid.toRows)
private def box12112_29_gram1221_right : Option (Grid 12) := box12112_29_gram1221_rightRows.map Grid.ofRows
private theorem box12112_29_gram1221_right_eq : splitChild? row12112Orientation.signs box12112_29_gram1221_run32 0 0 2 8 (-85974793528786) true = box12112_29_gram1221_right := by decide +kernel

private def box12112_29_gram1222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1221_left.bind (run row12112Orientation.signs 32 0xb387b1a4b261b421b1a4b873b172b362b261b421b387b1a4b421b261b873b172b362b261b172b2614230b1a4a154b172a1425432b261403143214230b1a4a154a142543240314321))).map Grid.toRows)
private def box12112_29_gram1222_run0 : Option (Grid 12) := box12112_29_gram1222_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1222_run0_eq : (box12112_29_gram1221_left.bind (run row12112Orientation.signs 32 0xb387b1a4b261b421b1a4b873b172b362b261b421b387b1a4b421b261b873b172b362b261b172b2614230b1a4a154b172a1425432b261403143214230b1a4a154a142543240314321)) = box12112_29_gram1222_run0 := by decide +kernel

private def box12112_29_gram1222_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1222_run0.bind (run row12112Orientation.signs 4 0xb387b1a4b261b421))).map Grid.toRows)
private def box12112_29_gram1222_run32 : Option (Grid 12) := box12112_29_gram1222_run32Rows.map Grid.ofRows
private theorem box12112_29_gram1222_run32_eq : (box12112_29_gram1222_run0.bind (run row12112Orientation.signs 4 0xb387b1a4b261b421)) = box12112_29_gram1222_run32 := by decide +kernel

private theorem box12112_29_gram1222_run : box12112_29_gram1221_left.bind (run row12112Orientation.signs 36 0xb387b1a4b261b421b1a4b873b172b362b261b421b387b1a4b421b261b873b172b362b261b172b2614230b1a4a154b172a1425432b261403143214230b1a4a154a142543240314321) = box12112_29_gram1222_run32 :=
  run_from_eq row12112Orientation.signs 32 4 0xb387b1a4b261b421b1a4b873b172b362b261b421b387b1a4b421b261b873b172b362b261b172b2614230b1a4a154b172a1425432b261403143214230b1a4a154a142543240314321 box12112_29_gram1222_run0_eq (box12112_29_gram1222_run32_eq)

private def box12112_29_gram1222_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1222_run32 0 0 3 6 (138848976604445) false).map Grid.toRows)
private def box12112_29_gram1222_left : Option (Grid 12) := box12112_29_gram1222_leftRows.map Grid.ofRows
private theorem box12112_29_gram1222_left_eq : splitChild? row12112Orientation.signs box12112_29_gram1222_run32 0 0 3 6 (138848976604445) false = box12112_29_gram1222_left := by decide +kernel

private def box12112_29_gram1222_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1222_run32 0 0 3 6 (138848976604445) true).map Grid.toRows)
private def box12112_29_gram1222_right : Option (Grid 12) := box12112_29_gram1222_rightRows.map Grid.ofRows
private theorem box12112_29_gram1222_right_eq : splitChild? row12112Orientation.signs box12112_29_gram1222_run32 0 0 3 6 (138848976604445) true = box12112_29_gram1222_right := by decide +kernel

private def box12112_29_gram1223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1222_left.bind (run row12112Orientation.signs 32 0xb1a4a154548351838473817374b281b271b2b172b142a1427432a2b172b142b1b261b421432142304296b172b142a142b2614031b4216421432142304296b1a47263b172b26172614031b421642143214296b1a4a1947683b263b172b362916264326132b261b421))).map Grid.toRows)
private def box12112_29_gram1223_run0 : Option (Grid 12) := box12112_29_gram1223_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1223_run0_eq : (box12112_29_gram1222_left.bind (run row12112Orientation.signs 32 0xb1a4a154548351838473817374b281b271b2b172b142a1427432a2b172b142b1b261b421432142304296b172b142a142b2614031b4216421432142304296b1a47263b172b26172614031b421642143214296b1a4a1947683b263b172b362916264326132b261b421)) = box12112_29_gram1223_run0 := by decide +kernel

private def box12112_29_gram1223_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1223_run0.bind (run row12112Orientation.signs 20 0xb1a4a154548351838473817374b281b271b2b172b142a1427432a2b172b142b1b261b42143214230))).map Grid.toRows)
private def box12112_29_gram1223_run32 : Option (Grid 12) := box12112_29_gram1223_run32Rows.map Grid.ofRows
private theorem box12112_29_gram1223_run32_eq : (box12112_29_gram1223_run0.bind (run row12112Orientation.signs 20 0xb1a4a154548351838473817374b281b271b2b172b142a1427432a2b172b142b1b261b42143214230)) = box12112_29_gram1223_run32 := by decide +kernel

private theorem box12112_29_gram1223_run : box12112_29_gram1222_left.bind (run row12112Orientation.signs 52 0xb1a4a154548351838473817374b281b271b2b172b142a1427432a2b172b142b1b261b421432142304296b172b142a142b2614031b4216421432142304296b1a47263b172b26172614031b421642143214296b1a4a1947683b263b172b362916264326132b261b421) = box12112_29_gram1223_run32 :=
  run_from_eq row12112Orientation.signs 32 20 0xb1a4a154548351838473817374b281b271b2b172b142a1427432a2b172b142b1b261b421432142304296b172b142a142b2614031b4216421432142304296b1a47263b172b26172614031b421642143214296b1a4a1947683b263b172b362916264326132b261b421 box12112_29_gram1223_run0_eq (box12112_29_gram1223_run32_eq)

def box12112_29_gram1223 : Tree 12 := .close 52 0xb1a4a154548351838473817374b281b271b2b172b142a1427432a2b172b142b1b261b421432142304296b172b142a142b2614031b4216421432142304296b1a47263b172b26172614031b421642143214296b1a4a1947683b263b172b362916264326132b261b421
private theorem box12112_29_gram1223_checked : box12112_29_gram1223.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1222_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram1223_run (by decide +kernel)

private def box12112_29_gram1224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1222_right.bind (run row12112Orientation.signs 32 0x5174758351838173754374b281b271b2b14242b14251b421742154bab5865386b286b1a4a1547483b87386738453b172b3625162b432726176216521b38776836583b873b2637263b3626132b2616130))).map Grid.toRows)
private def box12112_29_gram1224_run0 : Option (Grid 12) := box12112_29_gram1224_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1224_run0_eq : (box12112_29_gram1222_right.bind (run row12112Orientation.signs 32 0x5174758351838173754374b281b271b2b14242b14251b421742154bab5865386b286b1a4a1547483b87386738453b172b3625162b432726176216521b38776836583b873b2637263b3626132b2616130)) = box12112_29_gram1224_run0 := by decide +kernel

private def box12112_29_gram1224_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1224_run0.bind (run row12112Orientation.signs 8 0x5174758351838173754374b281b271b2))).map Grid.toRows)
private def box12112_29_gram1224_run32 : Option (Grid 12) := box12112_29_gram1224_run32Rows.map Grid.ofRows
private theorem box12112_29_gram1224_run32_eq : (box12112_29_gram1224_run0.bind (run row12112Orientation.signs 8 0x5174758351838173754374b281b271b2)) = box12112_29_gram1224_run32 := by decide +kernel

private theorem box12112_29_gram1224_run : box12112_29_gram1222_right.bind (run row12112Orientation.signs 40 0x5174758351838173754374b281b271b2b14242b14251b421742154bab5865386b286b1a4a1547483b87386738453b172b3625162b432726176216521b38776836583b873b2637263b3626132b2616130) = box12112_29_gram1224_run32 :=
  run_from_eq row12112Orientation.signs 32 8 0x5174758351838173754374b281b271b2b14242b14251b421742154bab5865386b286b1a4a1547483b87386738453b172b3625162b432726176216521b38776836583b873b2637263b3626132b2616130 box12112_29_gram1224_run0_eq (box12112_29_gram1224_run32_eq)

def box12112_29_gram1224 : Tree 12 := .close 40 0x5174758351838173754374b281b271b2b14242b14251b421742154bab5865386b286b1a4a1547483b87386738453b172b3625162b432726176216521b38776836583b873b2637263b3626132b2616130
private theorem box12112_29_gram1224_checked : box12112_29_gram1224.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1222_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram1224_run (by decide +kernel)

def box12112_29_gram1222 : Tree 12 := .split 36 0xb387b1a4b261b421b1a4b873b172b362b261b421b387b1a4b421b261b873b172b362b261b172b2614230b1a4a154b172a1425432b261403143214230b1a4a154a142543240314321 3 6 (138848976604445) box12112_29_gram1223 box12112_29_gram1224
private theorem box12112_29_gram1222_checked : box12112_29_gram1222.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1221_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram1222_run box12112_29_gram1222_left_eq box12112_29_gram1222_right_eq box12112_29_gram1223_checked box12112_29_gram1224_checked

private def box12112_29_gram1225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1221_right.bind (run row12112Orientation.signs 2 0x21838162))).map Grid.toRows)
private def box12112_29_gram1225_run0 : Option (Grid 12) := box12112_29_gram1225_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1225_run0_eq : (box12112_29_gram1221_right.bind (run row12112Orientation.signs 2 0x21838162)) = box12112_29_gram1225_run0 := by decide +kernel

private theorem box12112_29_gram1225_run : box12112_29_gram1221_right.bind (run row12112Orientation.signs 2 0x21838162) = box12112_29_gram1225_run0 :=
  box12112_29_gram1225_run0_eq

def box12112_29_gram1225 : Tree 12 := .close 2 0x21838162
private theorem box12112_29_gram1225_checked : box12112_29_gram1225.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1221_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram1225_run (by decide +kernel)

def box12112_29_gram1221 : Tree 12 := .split 47 0xb432b1324251513243214230b387b873b263b3625142403143214230b387b873b263b3624031432142304210b387b873b263b36240314321b387b873b263439172639362916292717261b120b387b3867683b87386737263b06361326032 2 8 (-85974793528786) box12112_29_gram1222 box12112_29_gram1225
private theorem box12112_29_gram1221_checked : box12112_29_gram1221.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1220_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram1221_run box12112_29_gram1221_left_eq box12112_29_gram1221_right_eq box12112_29_gram1222_checked box12112_29_gram1225_checked

private def box12112_29_gram1226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1220_right.bind (run row12112Orientation.signs 6 0x217676836183867372636132))).map Grid.toRows)
private def box12112_29_gram1226_run0 : Option (Grid 12) := box12112_29_gram1226_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1226_run0_eq : (box12112_29_gram1220_right.bind (run row12112Orientation.signs 6 0x217676836183867372636132)) = box12112_29_gram1226_run0 := by decide +kernel

private theorem box12112_29_gram1226_run : box12112_29_gram1220_right.bind (run row12112Orientation.signs 6 0x217676836183867372636132) = box12112_29_gram1226_run0 :=
  box12112_29_gram1226_run0_eq

def box12112_29_gram1226 : Tree 12 := .close 6 0x217676836183867372636132
private theorem box12112_29_gram1226_checked : box12112_29_gram1226.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1220_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram1226_run (by decide +kernel)

def box12112_29_gram1220 : Tree 12 := .split 15 0x213042103210213032107632213061203210728321303210425372302130 3 6 (162342458317132) box12112_29_gram1221 box12112_29_gram1226
private theorem box12112_29_gram1220_checked : box12112_29_gram1220.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1204_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram1220_run box12112_29_gram1220_left_eq box12112_29_gram1220_right_eq box12112_29_gram1221_checked box12112_29_gram1226_checked

def box12112_29_gram1204 : Tree 12 := .split 0 0x0 2 3 (92604431961133) box12112_29_gram1205 box12112_29_gram1220
theorem box12112_29_gram1204_checked : box12112_29_gram1204.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1180_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram1204_run box12112_29_gram1204_left_eq box12112_29_gram1204_right_eq box12112_29_gram1205_checked box12112_29_gram1220_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
