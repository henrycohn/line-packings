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
private def box12112_29_gram1101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1073_right.bind (run row12112Orientation.signs 5 0x75637683653261326032))).map Grid.toRows)
private def box12112_29_gram1101_run0 : Option (Grid 12) := box12112_29_gram1101_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1101_run0_eq : (box12112_29_gram1073_right.bind (run row12112Orientation.signs 5 0x75637683653261326032)) = box12112_29_gram1101_run0 := by decide +kernel

private theorem box12112_29_gram1101_run : box12112_29_gram1073_right.bind (run row12112Orientation.signs 5 0x75637683653261326032) = box12112_29_gram1101_run0 :=
  box12112_29_gram1101_run0_eq

private def box12112_29_gram1101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1101_run0 0 0 2 8 (-96827986068340) false).map Grid.toRows)
private def box12112_29_gram1101_left : Option (Grid 12) := box12112_29_gram1101_leftRows.map Grid.ofRows
private theorem box12112_29_gram1101_left_eq : splitChild? row12112Orientation.signs box12112_29_gram1101_run0 0 0 2 8 (-96827986068340) false = box12112_29_gram1101_left := by decide +kernel

private def box12112_29_gram1101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1101_run0 0 0 2 8 (-96827986068340) true).map Grid.toRows)
private def box12112_29_gram1101_right : Option (Grid 12) := box12112_29_gram1101_rightRows.map Grid.ofRows
private theorem box12112_29_gram1101_right_eq : splitChild? row12112Orientation.signs box12112_29_gram1101_run0 0 0 2 8 (-96827986068340) true = box12112_29_gram1101_right := by decide +kernel

private theorem box12112_29_gram1102_run : box12112_29_gram1101_left.bind (run row12112Orientation.signs 0 0x0) = box12112_29_gram1101_left :=
  run_from_zero row12112Orientation.signs 0 box12112_29_gram1101_left

private def box12112_29_gram1102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1101_left 0 0 2 3 (76785105136809) false).map Grid.toRows)
private def box12112_29_gram1102_left : Option (Grid 12) := box12112_29_gram1102_leftRows.map Grid.ofRows
private theorem box12112_29_gram1102_left_eq : splitChild? row12112Orientation.signs box12112_29_gram1101_left 0 0 2 3 (76785105136809) false = box12112_29_gram1102_left := by decide +kernel

private def box12112_29_gram1102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1101_left 0 0 2 3 (76785105136809) true).map Grid.toRows)
private def box12112_29_gram1102_right : Option (Grid 12) := box12112_29_gram1102_rightRows.map Grid.ofRows
private theorem box12112_29_gram1102_right_eq : splitChild? row12112Orientation.signs box12112_29_gram1101_left 0 0 2 3 (76785105136809) true = box12112_29_gram1102_right := by decide +kernel

private def box12112_29_gram1103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1102_left.bind (run row12112Orientation.signs 29 0xb263b372b362b263b372b362b263b372b362b263b3727285b36275217183b263b372b3628152513272857563b263726381625162653261322130))).map Grid.toRows)
private def box12112_29_gram1103_run0 : Option (Grid 12) := box12112_29_gram1103_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1103_run0_eq : (box12112_29_gram1102_left.bind (run row12112Orientation.signs 29 0xb263b372b362b263b372b362b263b372b362b263b3727285b36275217183b263b372b3628152513272857563b263726381625162653261322130)) = box12112_29_gram1103_run0 := by decide +kernel

private theorem box12112_29_gram1103_run : box12112_29_gram1102_left.bind (run row12112Orientation.signs 29 0xb263b372b362b263b372b362b263b372b362b263b3727285b36275217183b263b372b3628152513272857563b263726381625162653261322130) = box12112_29_gram1103_run0 :=
  box12112_29_gram1103_run0_eq

private def box12112_29_gram1103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1103_run0 0 0 3 6 (103608754035414) false).map Grid.toRows)
private def box12112_29_gram1103_left : Option (Grid 12) := box12112_29_gram1103_leftRows.map Grid.ofRows
private theorem box12112_29_gram1103_left_eq : splitChild? row12112Orientation.signs box12112_29_gram1103_run0 0 0 3 6 (103608754035414) false = box12112_29_gram1103_left := by decide +kernel

private def box12112_29_gram1103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1103_run0 0 0 3 6 (103608754035414) true).map Grid.toRows)
private def box12112_29_gram1103_right : Option (Grid 12) := box12112_29_gram1103_rightRows.map Grid.ofRows
private theorem box12112_29_gram1103_right_eq : splitChild? row12112Orientation.signs box12112_29_gram1103_run0 0 0 3 6 (103608754035414) true = box12112_29_gram1103_right := by decide +kernel

private def box12112_29_gram1104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1103_left.bind (run row12112Orientation.signs 21 0xb273b263b3727283728582b3b873b263b372b362b263b372b362b2637263b372728576837563b2637263))).map Grid.toRows)
private def box12112_29_gram1104_run0 : Option (Grid 12) := box12112_29_gram1104_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1104_run0_eq : (box12112_29_gram1103_left.bind (run row12112Orientation.signs 21 0xb273b263b3727283728582b3b873b263b372b362b263b372b362b2637263b372728576837563b2637263)) = box12112_29_gram1104_run0 := by decide +kernel

private theorem box12112_29_gram1104_run : box12112_29_gram1103_left.bind (run row12112Orientation.signs 21 0xb273b263b3727283728582b3b873b263b372b362b263b372b362b2637263b372728576837563b2637263) = box12112_29_gram1104_run0 :=
  box12112_29_gram1104_run0_eq

def box12112_29_gram1104 : Tree 12 := .close 21 0xb273b263b3727283728582b3b873b263b372b362b263b372b362b2637263b372728576837563b2637263
private theorem box12112_29_gram1104_checked : box12112_29_gram1104.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1103_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram1104_run (by decide +kernel)

private def box12112_29_gram1105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1103_right.bind (run row12112Orientation.signs 15 0x873232b8728582b372b3b283b873b372b362728572b37563b263b372b362))).map Grid.toRows)
private def box12112_29_gram1105_run0 : Option (Grid 12) := box12112_29_gram1105_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1105_run0_eq : (box12112_29_gram1103_right.bind (run row12112Orientation.signs 15 0x873232b8728582b372b3b283b873b372b362728572b37563b263b372b362)) = box12112_29_gram1105_run0 := by decide +kernel

private theorem box12112_29_gram1105_run : box12112_29_gram1103_right.bind (run row12112Orientation.signs 15 0x873232b8728582b372b3b283b873b372b362728572b37563b263b372b362) = box12112_29_gram1105_run0 :=
  box12112_29_gram1105_run0_eq

def box12112_29_gram1105 : Tree 12 := .close 15 0x873232b8728582b372b3b283b873b372b362728572b37563b263b372b362
private theorem box12112_29_gram1105_checked : box12112_29_gram1105.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1103_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram1105_run (by decide +kernel)

def box12112_29_gram1103 : Tree 12 := .split 29 0xb263b372b362b263b372b362b263b372b362b263b3727285b36275217183b263b372b3628152513272857563b263726381625162653261322130 3 6 (103608754035414) box12112_29_gram1104 box12112_29_gram1105
private theorem box12112_29_gram1103_checked : box12112_29_gram1103.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1102_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram1103_run box12112_29_gram1103_left_eq box12112_29_gram1103_right_eq box12112_29_gram1104_checked box12112_29_gram1105_checked

private def box12112_29_gram1106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1102_right.bind (run row12112Orientation.signs 11 0x51329271b120512072857263b0635063425360322130))).map Grid.toRows)
private def box12112_29_gram1106_run0 : Option (Grid 12) := box12112_29_gram1106_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1106_run0_eq : (box12112_29_gram1102_right.bind (run row12112Orientation.signs 11 0x51329271b120512072857263b0635063425360322130)) = box12112_29_gram1106_run0 := by decide +kernel

private theorem box12112_29_gram1106_run : box12112_29_gram1102_right.bind (run row12112Orientation.signs 11 0x51329271b120512072857263b0635063425360322130) = box12112_29_gram1106_run0 :=
  box12112_29_gram1106_run0_eq

private def box12112_29_gram1106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1106_run0 0 0 3 6 (103608754035414) false).map Grid.toRows)
private def box12112_29_gram1106_left : Option (Grid 12) := box12112_29_gram1106_leftRows.map Grid.ofRows
private theorem box12112_29_gram1106_left_eq : splitChild? row12112Orientation.signs box12112_29_gram1106_run0 0 0 3 6 (103608754035414) false = box12112_29_gram1106_left := by decide +kernel

private def box12112_29_gram1106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1106_run0 0 0 3 6 (103608754035414) true).map Grid.toRows)
private def box12112_29_gram1106_right : Option (Grid 12) := box12112_29_gram1106_rightRows.map Grid.ofRows
private theorem box12112_29_gram1106_right_eq : splitChild? row12112Orientation.signs box12112_29_gram1106_run0 0 0 3 6 (103608754035414) true = box12112_29_gram1106_right := by decide +kernel

private def box12112_29_gram1107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1106_left.bind (run row12112Orientation.signs 16 0xb263b372b263b3724210403172857563b2637263439176839362916261326032))).map Grid.toRows)
private def box12112_29_gram1107_run0 : Option (Grid 12) := box12112_29_gram1107_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1107_run0_eq : (box12112_29_gram1106_left.bind (run row12112Orientation.signs 16 0xb263b372b263b3724210403172857563b2637263439176839362916261326032)) = box12112_29_gram1107_run0 := by decide +kernel

private theorem box12112_29_gram1107_run : box12112_29_gram1106_left.bind (run row12112Orientation.signs 16 0xb263b372b263b3724210403172857563b2637263439176839362916261326032) = box12112_29_gram1107_run0 :=
  box12112_29_gram1107_run0_eq

private def box12112_29_gram1107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1107_run0 0 0 2 8 (-108078129635757) false).map Grid.toRows)
private def box12112_29_gram1107_left : Option (Grid 12) := box12112_29_gram1107_leftRows.map Grid.ofRows
private theorem box12112_29_gram1107_left_eq : splitChild? row12112Orientation.signs box12112_29_gram1107_run0 0 0 2 8 (-108078129635757) false = box12112_29_gram1107_left := by decide +kernel

private def box12112_29_gram1107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1107_run0 0 0 2 8 (-108078129635757) true).map Grid.toRows)
private def box12112_29_gram1107_right : Option (Grid 12) := box12112_29_gram1107_rightRows.map Grid.ofRows
private theorem box12112_29_gram1107_right_eq : splitChild? row12112Orientation.signs box12112_29_gram1107_run0 0 0 2 8 (-108078129635757) true = box12112_29_gram1107_right := by decide +kernel

private def box12112_29_gram1108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1107_left.bind (run row12112Orientation.signs 24 0xb263b372b362b263b372b263b372b3624210b263b3724031b263b372b3624391b263b372b362936292717285b263b372))).map Grid.toRows)
private def box12112_29_gram1108_run0 : Option (Grid 12) := box12112_29_gram1108_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1108_run0_eq : (box12112_29_gram1107_left.bind (run row12112Orientation.signs 24 0xb263b372b362b263b372b263b372b3624210b263b3724031b263b372b3624391b263b372b362936292717285b263b372)) = box12112_29_gram1108_run0 := by decide +kernel

private theorem box12112_29_gram1108_run : box12112_29_gram1107_left.bind (run row12112Orientation.signs 24 0xb263b372b362b263b372b263b372b3624210b263b3724031b263b372b3624391b263b372b362936292717285b263b372) = box12112_29_gram1108_run0 :=
  box12112_29_gram1108_run0_eq

private def box12112_29_gram1108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1108_run0 0 0 2 3 (84694768548971) false).map Grid.toRows)
private def box12112_29_gram1108_left : Option (Grid 12) := box12112_29_gram1108_leftRows.map Grid.ofRows
private theorem box12112_29_gram1108_left_eq : splitChild? row12112Orientation.signs box12112_29_gram1108_run0 0 0 2 3 (84694768548971) false = box12112_29_gram1108_left := by decide +kernel

private def box12112_29_gram1108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1108_run0 0 0 2 3 (84694768548971) true).map Grid.toRows)
private def box12112_29_gram1108_right : Option (Grid 12) := box12112_29_gram1108_rightRows.map Grid.ofRows
private theorem box12112_29_gram1108_right_eq : splitChild? row12112Orientation.signs box12112_29_gram1108_run0 0 0 2 3 (84694768548971) true = box12112_29_gram1108_right := by decide +kernel

private def box12112_29_gram1109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1108_left.bind (run row12112Orientation.signs 24 0xb172b14242b14251b241b42154ba4296b172b432b1326451425154bab563b263b372b3626532b4326132513243212130))).map Grid.toRows)
private def box12112_29_gram1109_run0 : Option (Grid 12) := box12112_29_gram1109_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1109_run0_eq : (box12112_29_gram1108_left.bind (run row12112Orientation.signs 24 0xb172b14242b14251b241b42154ba4296b172b432b1326451425154bab563b263b372b3626532b4326132513243212130)) = box12112_29_gram1109_run0 := by decide +kernel

private theorem box12112_29_gram1109_run : box12112_29_gram1108_left.bind (run row12112Orientation.signs 24 0xb172b14242b14251b241b42154ba4296b172b432b1326451425154bab563b263b372b3626532b4326132513243212130) = box12112_29_gram1109_run0 :=
  box12112_29_gram1109_run0_eq

def box12112_29_gram1109 : Tree 12 := .close 24 0xb172b14242b14251b241b42154ba4296b172b432b1326451425154bab563b263b372b3626532b4326132513243212130
private theorem box12112_29_gram1109_checked : box12112_29_gram1109.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1108_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram1109_run (by decide +kernel)

private def box12112_29_gram1110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1108_right.bind (run row12112Orientation.signs 32 0x21b7b1a5a1b4b194a1949174b54374b243b2b372b172b342b432b241b521b42174214321b980b960423054ba42967483b563b063b372b172b362b43290714251403143216430423042107183b2637263706384534253b372b3629162b062906265328132613251326032403143212130))).map Grid.toRows)
private def box12112_29_gram1110_run0 : Option (Grid 12) := box12112_29_gram1110_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1110_run0_eq : (box12112_29_gram1108_right.bind (run row12112Orientation.signs 32 0x21b7b1a5a1b4b194a1949174b54374b243b2b372b172b342b432b241b521b42174214321b980b960423054ba42967483b563b063b372b172b362b43290714251403143216430423042107183b2637263706384534253b372b3629162b062906265328132613251326032403143212130)) = box12112_29_gram1110_run0 := by decide +kernel

private def box12112_29_gram1110_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1110_run0.bind (run row12112Orientation.signs 24 0x21b7b1a5a1b4b194a1949174b54374b243b2b372b172b342b432b241b521b42174214321b980b960423054ba42967483))).map Grid.toRows)
private def box12112_29_gram1110_run32 : Option (Grid 12) := box12112_29_gram1110_run32Rows.map Grid.ofRows
private theorem box12112_29_gram1110_run32_eq : (box12112_29_gram1110_run0.bind (run row12112Orientation.signs 24 0x21b7b1a5a1b4b194a1949174b54374b243b2b372b172b342b432b241b521b42174214321b980b960423054ba42967483)) = box12112_29_gram1110_run32 := by decide +kernel

private theorem box12112_29_gram1110_run : box12112_29_gram1108_right.bind (run row12112Orientation.signs 56 0x21b7b1a5a1b4b194a1949174b54374b243b2b372b172b342b432b241b521b42174214321b980b960423054ba42967483b563b063b372b172b362b43290714251403143216430423042107183b2637263706384534253b372b3629162b062906265328132613251326032403143212130) = box12112_29_gram1110_run32 :=
  run_from_eq row12112Orientation.signs 32 24 0x21b7b1a5a1b4b194a1949174b54374b243b2b372b172b342b432b241b521b42174214321b980b960423054ba42967483b563b063b372b172b362b43290714251403143216430423042107183b2637263706384534253b372b3629162b062906265328132613251326032403143212130 box12112_29_gram1110_run0_eq (box12112_29_gram1110_run32_eq)

def box12112_29_gram1110 : Tree 12 := .close 56 0x21b7b1a5a1b4b194a1949174b54374b243b2b372b172b342b432b241b521b42174214321b980b960423054ba42967483b563b063b372b172b362b43290714251403143216430423042107183b2637263706384534253b372b3629162b062906265328132613251326032403143212130
private theorem box12112_29_gram1110_checked : box12112_29_gram1110.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1108_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram1110_run (by decide +kernel)

def box12112_29_gram1108 : Tree 12 := .split 24 0xb263b372b362b263b372b263b372b3624210b263b3724031b263b372b3624391b263b372b362936292717285b263b372 2 3 (84694768548971) box12112_29_gram1109 box12112_29_gram1110
private theorem box12112_29_gram1108_checked : box12112_29_gram1108.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1107_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram1108_run box12112_29_gram1108_left_eq box12112_29_gram1108_right_eq box12112_29_gram1109_checked box12112_29_gram1110_checked

private def box12112_29_gram1111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1107_right.bind (run row12112Orientation.signs 32 0xb172b1424271b241429674b2b172b241b421643042304296b172403143216430423042967483b263b372b43240314321643042304210b263b372b3624031432172854285b263b372))).map Grid.toRows)
private def box12112_29_gram1111_run0 : Option (Grid 12) := box12112_29_gram1111_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1111_run0_eq : (box12112_29_gram1107_right.bind (run row12112Orientation.signs 32 0xb172b1424271b241429674b2b172b241b421643042304296b172403143216430423042967483b263b372b43240314321643042304210b263b372b3624031432172854285b263b372)) = box12112_29_gram1111_run0 := by decide +kernel

private def box12112_29_gram1111_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1111_run0.bind (run row12112Orientation.signs 4 0xb172b1424271b241))).map Grid.toRows)
private def box12112_29_gram1111_run32 : Option (Grid 12) := box12112_29_gram1111_run32Rows.map Grid.ofRows
private theorem box12112_29_gram1111_run32_eq : (box12112_29_gram1111_run0.bind (run row12112Orientation.signs 4 0xb172b1424271b241)) = box12112_29_gram1111_run32 := by decide +kernel

private theorem box12112_29_gram1111_run : box12112_29_gram1107_right.bind (run row12112Orientation.signs 36 0xb172b1424271b241429674b2b172b241b421643042304296b172403143216430423042967483b263b372b43240314321643042304210b263b372b3624031432172854285b263b372) = box12112_29_gram1111_run32 :=
  run_from_eq row12112Orientation.signs 32 4 0xb172b1424271b241429674b2b172b241b421643042304296b172403143216430423042967483b263b372b43240314321643042304210b263b372b3624031432172854285b263b372 box12112_29_gram1111_run0_eq (box12112_29_gram1111_run32_eq)

def box12112_29_gram1111 : Tree 12 := .close 36 0xb172b1424271b241429674b2b172b241b421643042304296b172403143216430423042967483b263b372b43240314321643042304210b263b372b3624031432172854285b263b372
private theorem box12112_29_gram1111_checked : box12112_29_gram1111.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1107_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram1111_run (by decide +kernel)

def box12112_29_gram1107 : Tree 12 := .split 16 0xb263b372b263b3724210403172857563b2637263439176839362916261326032 2 8 (-108078129635757) box12112_29_gram1108 box12112_29_gram1111
private theorem box12112_29_gram1107_checked : box12112_29_gram1107.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1106_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram1107_run box12112_29_gram1107_left_eq box12112_29_gram1107_right_eq box12112_29_gram1108_checked box12112_29_gram1111_checked

private def box12112_29_gram1112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1106_right.bind (run row12112Orientation.signs 30 0xb263b372b362b263b372b362b263b372b263b372b362b263b372421040318673b2637263b372b3624391728576837563b26381639362916265326132))).map Grid.toRows)
private def box12112_29_gram1112_run0 : Option (Grid 12) := box12112_29_gram1112_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1112_run0_eq : (box12112_29_gram1106_right.bind (run row12112Orientation.signs 30 0xb263b372b362b263b372b362b263b372b263b372b362b263b372421040318673b2637263b372b3624391728576837563b26381639362916265326132)) = box12112_29_gram1112_run0 := by decide +kernel

private theorem box12112_29_gram1112_run : box12112_29_gram1106_right.bind (run row12112Orientation.signs 30 0xb263b372b362b263b372b362b263b372b263b372b362b263b372421040318673b2637263b372b3624391728576837563b26381639362916265326132) = box12112_29_gram1112_run0 :=
  box12112_29_gram1112_run0_eq

private def box12112_29_gram1112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1112_run0 0 0 2 8 (-108078129635757) false).map Grid.toRows)
private def box12112_29_gram1112_left : Option (Grid 12) := box12112_29_gram1112_leftRows.map Grid.ofRows
private theorem box12112_29_gram1112_left_eq : splitChild? row12112Orientation.signs box12112_29_gram1112_run0 0 0 2 8 (-108078129635757) false = box12112_29_gram1112_left := by decide +kernel

private def box12112_29_gram1112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1112_run0 0 0 2 8 (-108078129635757) true).map Grid.toRows)
private def box12112_29_gram1112_right : Option (Grid 12) := box12112_29_gram1112_rightRows.map Grid.ofRows
private theorem box12112_29_gram1112_right_eq : splitChild? row12112Orientation.signs box12112_29_gram1112_run0 0 0 2 8 (-108078129635757) true = box12112_29_gram1112_right := by decide +kernel

private def box12112_29_gram1113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1112_left.bind (run row12112Orientation.signs 32 0xb1a5a1b4a1545183817371b2b172b14242b14251b241b42154ba4296b453b582b372b172b13264514321423054bab873b263b582b372b362b4324031432142304210b873b263b372b362403143214210b263b372b3624391403193b6b263b372b362439193b6b263b982b372b362b873b263b372b36292717285b2635182b372b362))).map Grid.toRows)
private def box12112_29_gram1113_run0 : Option (Grid 12) := box12112_29_gram1113_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1113_run0_eq : (box12112_29_gram1112_left.bind (run row12112Orientation.signs 32 0xb1a5a1b4a1545183817371b2b172b14242b14251b241b42154ba4296b453b582b372b172b13264514321423054bab873b263b582b372b362b4324031432142304210b873b263b372b362403143214210b263b372b3624391403193b6b263b372b362439193b6b263b982b372b362b873b263b372b36292717285b2635182b372b362)) = box12112_29_gram1113_run0 := by decide +kernel

private def box12112_29_gram1113_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1113_run0.bind (run row12112Orientation.signs 32 0xb1a5a1b4a1545183817371b2b172b14242b14251b241b42154ba4296b453b582b372b172b13264514321423054bab873b263b582b372b362b4324031432142304210))).map Grid.toRows)
private def box12112_29_gram1113_run32 : Option (Grid 12) := box12112_29_gram1113_run32Rows.map Grid.ofRows
private theorem box12112_29_gram1113_run32_eq : (box12112_29_gram1113_run0.bind (run row12112Orientation.signs 32 0xb1a5a1b4a1545183817371b2b172b14242b14251b241b42154ba4296b453b582b372b172b13264514321423054bab873b263b582b372b362b4324031432142304210)) = box12112_29_gram1113_run32 := by decide +kernel

private def box12112_29_gram1113_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1113_run32.bind (run row12112Orientation.signs 1 0xb1a5))).map Grid.toRows)
private def box12112_29_gram1113_run64 : Option (Grid 12) := box12112_29_gram1113_run64Rows.map Grid.ofRows
private theorem box12112_29_gram1113_run64_eq : (box12112_29_gram1113_run32.bind (run row12112Orientation.signs 1 0xb1a5)) = box12112_29_gram1113_run64 := by decide +kernel

private theorem box12112_29_gram1113_run : box12112_29_gram1112_left.bind (run row12112Orientation.signs 65 0xb1a5a1b4a1545183817371b2b172b14242b14251b241b42154ba4296b453b582b372b172b13264514321423054bab873b263b582b372b362b4324031432142304210b873b263b372b362403143214210b263b372b3624391403193b6b263b372b362439193b6b263b982b372b362b873b263b372b36292717285b2635182b372b362) = box12112_29_gram1113_run64 :=
  run_from_eq row12112Orientation.signs 32 33 0xb1a5a1b4a1545183817371b2b172b14242b14251b241b42154ba4296b453b582b372b172b13264514321423054bab873b263b582b372b362b4324031432142304210b873b263b372b362403143214210b263b372b3624391403193b6b263b372b362439193b6b263b982b372b362b873b263b372b36292717285b2635182b372b362 box12112_29_gram1113_run0_eq (run_from_eq row12112Orientation.signs 32 1 0xb1a5a1b4a1545183817371b2b172b14242b14251b241b42154ba4296b453b582b372b172b13264514321423054bab873b263b582b372b362b4324031432142304210 box12112_29_gram1113_run32_eq (box12112_29_gram1113_run64_eq))

def box12112_29_gram1113 : Tree 12 := .close 65 0xb1a5a1b4a1545183817371b2b172b14242b14251b241b42154ba4296b453b582b372b172b13264514321423054bab873b263b582b372b362b4324031432142304210b873b263b372b362403143214210b263b372b3624391403193b6b263b372b362439193b6b263b982b372b362b873b263b372b36292717285b2635182b372b362
private theorem box12112_29_gram1113_checked : box12112_29_gram1113.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1112_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram1113_run (by decide +kernel)

private def box12112_29_gram1114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1112_right.bind (run row12112Orientation.signs 29 0xb172b14242b1b241b42142966451425154bab42142304210b563b263b372b172b362b432b13242514031432172854285b26365825182b3728162))).map Grid.toRows)
private def box12112_29_gram1114_run0 : Option (Grid 12) := box12112_29_gram1114_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1114_run0_eq : (box12112_29_gram1112_right.bind (run row12112Orientation.signs 29 0xb172b14242b1b241b42142966451425154bab42142304210b563b263b372b172b362b432b13242514031432172854285b26365825182b3728162)) = box12112_29_gram1114_run0 := by decide +kernel

private theorem box12112_29_gram1114_run : box12112_29_gram1112_right.bind (run row12112Orientation.signs 29 0xb172b14242b1b241b42142966451425154bab42142304210b563b263b372b172b362b432b13242514031432172854285b26365825182b3728162) = box12112_29_gram1114_run0 :=
  box12112_29_gram1114_run0_eq

def box12112_29_gram1114 : Tree 12 := .close 29 0xb172b14242b1b241b42142966451425154bab42142304210b563b263b372b172b362b432b13242514031432172854285b26365825182b3728162
private theorem box12112_29_gram1114_checked : box12112_29_gram1114.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1112_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram1114_run (by decide +kernel)

def box12112_29_gram1112 : Tree 12 := .split 30 0xb263b372b362b263b372b362b263b372b263b372b362b263b372421040318673b2637263b372b3624391728576837563b26381639362916265326132 2 8 (-108078129635757) box12112_29_gram1113 box12112_29_gram1114
private theorem box12112_29_gram1112_checked : box12112_29_gram1112.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1106_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram1112_run box12112_29_gram1112_left_eq box12112_29_gram1112_right_eq box12112_29_gram1113_checked box12112_29_gram1114_checked

def box12112_29_gram1106 : Tree 12 := .split 11 0x51329271b120512072857263b0635063425360322130 3 6 (103608754035414) box12112_29_gram1107 box12112_29_gram1112
private theorem box12112_29_gram1106_checked : box12112_29_gram1106.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1102_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram1106_run box12112_29_gram1106_left_eq box12112_29_gram1106_right_eq box12112_29_gram1107_checked box12112_29_gram1112_checked

def box12112_29_gram1102 : Tree 12 := .split 0 0x0 2 3 (76785105136809) box12112_29_gram1103 box12112_29_gram1106
private theorem box12112_29_gram1102_checked : box12112_29_gram1102.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1101_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram1102_run box12112_29_gram1102_left_eq box12112_29_gram1102_right_eq box12112_29_gram1103_checked box12112_29_gram1106_checked

private def box12112_29_gram1115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1101_right.bind (run row12112Orientation.signs 13 0x7120728371832183813272808130728570837063816280628652))).map Grid.toRows)
private def box12112_29_gram1115_run0 : Option (Grid 12) := box12112_29_gram1115_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1115_run0_eq : (box12112_29_gram1101_right.bind (run row12112Orientation.signs 13 0x7120728371832183813272808130728570837063816280628652)) = box12112_29_gram1115_run0 := by decide +kernel

private theorem box12112_29_gram1115_run : box12112_29_gram1101_right.bind (run row12112Orientation.signs 13 0x7120728371832183813272808130728570837063816280628652) = box12112_29_gram1115_run0 :=
  box12112_29_gram1115_run0_eq

def box12112_29_gram1115 : Tree 12 := .close 13 0x7120728371832183813272808130728570837063816280628652
private theorem box12112_29_gram1115_checked : box12112_29_gram1115.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1101_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram1115_run (by decide +kernel)

def box12112_29_gram1101 : Tree 12 := .split 5 0x75637683653261326032 2 8 (-96827986068340) box12112_29_gram1102 box12112_29_gram1115
theorem box12112_29_gram1101_checked : box12112_29_gram1101.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1073_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram1101_run box12112_29_gram1101_left_eq box12112_29_gram1101_right_eq box12112_29_gram1102_checked box12112_29_gram1115_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
