module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box30.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box30.Bounds

/-! # Gram checks for row 12112 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_30_gram1109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1075_right.bind (run row12112Orientation.signs 6 0x756372637683653261326032))).map Grid.toRows)
private def box12112_30_gram1109_run0 : Option (Grid 12) := box12112_30_gram1109_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1109_run0_eq : (box12112_30_gram1075_right.bind (run row12112Orientation.signs 6 0x756372637683653261326032)) = box12112_30_gram1109_run0 := by decide +kernel

private theorem box12112_30_gram1109_run : box12112_30_gram1075_right.bind (run row12112Orientation.signs 6 0x756372637683653261326032) = box12112_30_gram1109_run0 :=
  box12112_30_gram1109_run0_eq

private def box12112_30_gram1109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1109_run0 0 0 2 8 (-97240534856991) false).map Grid.toRows)
private def box12112_30_gram1109_left : Option (Grid 12) := box12112_30_gram1109_leftRows.map Grid.ofRows
private theorem box12112_30_gram1109_left_eq : splitChild? row12112Orientation.signs box12112_30_gram1109_run0 0 0 2 8 (-97240534856991) false = box12112_30_gram1109_left := by decide +kernel

private def box12112_30_gram1109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1109_run0 0 0 2 8 (-97240534856991) true).map Grid.toRows)
private def box12112_30_gram1109_right : Option (Grid 12) := box12112_30_gram1109_rightRows.map Grid.ofRows
private theorem box12112_30_gram1109_right_eq : splitChild? row12112Orientation.signs box12112_30_gram1109_run0 0 0 2 8 (-97240534856991) true = box12112_30_gram1109_right := by decide +kernel

private theorem box12112_30_gram1110_run : box12112_30_gram1109_left.bind (run row12112Orientation.signs 0 0x0) = box12112_30_gram1109_left :=
  run_from_zero row12112Orientation.signs 0 box12112_30_gram1109_left

private def box12112_30_gram1110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1109_left 0 0 2 3 (77231597979824) false).map Grid.toRows)
private def box12112_30_gram1110_left : Option (Grid 12) := box12112_30_gram1110_leftRows.map Grid.ofRows
private theorem box12112_30_gram1110_left_eq : splitChild? row12112Orientation.signs box12112_30_gram1109_left 0 0 2 3 (77231597979824) false = box12112_30_gram1110_left := by decide +kernel

private def box12112_30_gram1110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1109_left 0 0 2 3 (77231597979824) true).map Grid.toRows)
private def box12112_30_gram1110_right : Option (Grid 12) := box12112_30_gram1110_rightRows.map Grid.ofRows
private theorem box12112_30_gram1110_right_eq : splitChild? row12112Orientation.signs box12112_30_gram1109_left 0 0 2 3 (77231597979824) true = box12112_30_gram1110_right := by decide +kernel

private def box12112_30_gram1111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1110_left.bind (run row12112Orientation.signs 15 0xb263b372b362b263b372b263b372b362b263b37272857563b26372636532))).map Grid.toRows)
private def box12112_30_gram1111_run0 : Option (Grid 12) := box12112_30_gram1111_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1111_run0_eq : (box12112_30_gram1110_left.bind (run row12112Orientation.signs 15 0xb263b372b362b263b372b263b372b362b263b37272857563b26372636532)) = box12112_30_gram1111_run0 := by decide +kernel

private theorem box12112_30_gram1111_run : box12112_30_gram1110_left.bind (run row12112Orientation.signs 15 0xb263b372b362b263b372b263b372b362b263b37272857563b26372636532) = box12112_30_gram1111_run0 :=
  box12112_30_gram1111_run0_eq

private def box12112_30_gram1111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1111_run0 0 0 3 6 (103929748701853) false).map Grid.toRows)
private def box12112_30_gram1111_left : Option (Grid 12) := box12112_30_gram1111_leftRows.map Grid.ofRows
private theorem box12112_30_gram1111_left_eq : splitChild? row12112Orientation.signs box12112_30_gram1111_run0 0 0 3 6 (103929748701853) false = box12112_30_gram1111_left := by decide +kernel

private def box12112_30_gram1111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1111_run0 0 0 3 6 (103929748701853) true).map Grid.toRows)
private def box12112_30_gram1111_right : Option (Grid 12) := box12112_30_gram1111_rightRows.map Grid.ofRows
private theorem box12112_30_gram1111_right_eq : splitChild? row12112Orientation.signs box12112_30_gram1111_run0 0 0 3 6 (103929748701853) true = box12112_30_gram1111_right := by decide +kernel

private def box12112_30_gram1112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1111_left.bind (run row12112Orientation.signs 16 0xb873b263b372b362b263b372b362b263b372b362b263b3727263728576837563))).map Grid.toRows)
private def box12112_30_gram1112_run0 : Option (Grid 12) := box12112_30_gram1112_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1112_run0_eq : (box12112_30_gram1111_left.bind (run row12112Orientation.signs 16 0xb873b263b372b362b263b372b362b263b372b362b263b3727263728576837563)) = box12112_30_gram1112_run0 := by decide +kernel

private theorem box12112_30_gram1112_run : box12112_30_gram1111_left.bind (run row12112Orientation.signs 16 0xb873b263b372b362b263b372b362b263b372b362b263b3727263728576837563) = box12112_30_gram1112_run0 :=
  box12112_30_gram1112_run0_eq

private def box12112_30_gram1112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1112_run0 0 0 2 8 (-108467895340889) false).map Grid.toRows)
private def box12112_30_gram1112_left : Option (Grid 12) := box12112_30_gram1112_leftRows.map Grid.ofRows
private theorem box12112_30_gram1112_left_eq : splitChild? row12112Orientation.signs box12112_30_gram1112_run0 0 0 2 8 (-108467895340889) false = box12112_30_gram1112_left := by decide +kernel

private def box12112_30_gram1112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1112_run0 0 0 2 8 (-108467895340889) true).map Grid.toRows)
private def box12112_30_gram1112_right : Option (Grid 12) := box12112_30_gram1112_rightRows.map Grid.ofRows
private theorem box12112_30_gram1112_right_eq : splitChild? row12112Orientation.signs box12112_30_gram1112_run0 0 0 2 8 (-108467895340889) true = box12112_30_gram1112_right := by decide +kernel

private def box12112_30_gram1113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1112_left.bind (run row12112Orientation.signs 6 0xb283b873b263b37272837285))).map Grid.toRows)
private def box12112_30_gram1113_run0 : Option (Grid 12) := box12112_30_gram1113_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1113_run0_eq : (box12112_30_gram1112_left.bind (run row12112Orientation.signs 6 0xb283b873b263b37272837285)) = box12112_30_gram1113_run0 := by decide +kernel

private theorem box12112_30_gram1113_run : box12112_30_gram1112_left.bind (run row12112Orientation.signs 6 0xb283b873b263b37272837285) = box12112_30_gram1113_run0 :=
  box12112_30_gram1113_run0_eq

def box12112_30_gram1113 : Tree 12 := .close 6 0xb283b873b263b37272837285
private theorem box12112_30_gram1113_checked : box12112_30_gram1113.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1112_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram1113_run (by decide +kernel)

private def box12112_30_gram1114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1112_right.bind (run row12112Orientation.signs 1 0xb832))).map Grid.toRows)
private def box12112_30_gram1114_run0 : Option (Grid 12) := box12112_30_gram1114_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1114_run0_eq : (box12112_30_gram1112_right.bind (run row12112Orientation.signs 1 0xb832)) = box12112_30_gram1114_run0 := by decide +kernel

private theorem box12112_30_gram1114_run : box12112_30_gram1112_right.bind (run row12112Orientation.signs 1 0xb832) = box12112_30_gram1114_run0 :=
  box12112_30_gram1114_run0_eq

def box12112_30_gram1114 : Tree 12 := .close 1 0xb832
private theorem box12112_30_gram1114_checked : box12112_30_gram1114.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1112_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram1114_run (by decide +kernel)

def box12112_30_gram1112 : Tree 12 := .split 16 0xb873b263b372b362b263b372b362b263b372b362b263b3727263728576837563 2 8 (-108467895340889) box12112_30_gram1113 box12112_30_gram1114
private theorem box12112_30_gram1112_checked : box12112_30_gram1112.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1111_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram1112_run box12112_30_gram1112_left_eq box12112_30_gram1112_right_eq box12112_30_gram1113_checked box12112_30_gram1114_checked

private def box12112_30_gram1115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1111_right.bind (run row12112Orientation.signs 19 0x32b7728582b3b283b873b382b372728582b3b873b263b372b36272857563b2637263b372b362))).map Grid.toRows)
private def box12112_30_gram1115_run0 : Option (Grid 12) := box12112_30_gram1115_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1115_run0_eq : (box12112_30_gram1111_right.bind (run row12112Orientation.signs 19 0x32b7728582b3b283b873b382b372728582b3b873b263b372b36272857563b2637263b372b362)) = box12112_30_gram1115_run0 := by decide +kernel

private theorem box12112_30_gram1115_run : box12112_30_gram1111_right.bind (run row12112Orientation.signs 19 0x32b7728582b3b283b873b382b372728582b3b873b263b372b36272857563b2637263b372b362) = box12112_30_gram1115_run0 :=
  box12112_30_gram1115_run0_eq

def box12112_30_gram1115 : Tree 12 := .close 19 0x32b7728582b3b283b873b382b372728582b3b873b263b372b36272857563b2637263b372b362
private theorem box12112_30_gram1115_checked : box12112_30_gram1115.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1111_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram1115_run (by decide +kernel)

def box12112_30_gram1111 : Tree 12 := .split 15 0xb263b372b362b263b372b263b372b362b263b37272857563b26372636532 3 6 (103929748701853) box12112_30_gram1112 box12112_30_gram1115
private theorem box12112_30_gram1111_checked : box12112_30_gram1111.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1110_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram1111_run box12112_30_gram1111_left_eq box12112_30_gram1111_right_eq box12112_30_gram1112_checked box12112_30_gram1115_checked

private def box12112_30_gram1116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1110_right.bind (run row12112Orientation.signs 10 0x51329271b12051207285b0635063425360322130))).map Grid.toRows)
private def box12112_30_gram1116_run0 : Option (Grid 12) := box12112_30_gram1116_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1116_run0_eq : (box12112_30_gram1110_right.bind (run row12112Orientation.signs 10 0x51329271b12051207285b0635063425360322130)) = box12112_30_gram1116_run0 := by decide +kernel

private theorem box12112_30_gram1116_run : box12112_30_gram1110_right.bind (run row12112Orientation.signs 10 0x51329271b12051207285b0635063425360322130) = box12112_30_gram1116_run0 :=
  box12112_30_gram1116_run0_eq

private def box12112_30_gram1116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1116_run0 0 0 3 6 (103929748701853) false).map Grid.toRows)
private def box12112_30_gram1116_left : Option (Grid 12) := box12112_30_gram1116_leftRows.map Grid.ofRows
private theorem box12112_30_gram1116_left_eq : splitChild? row12112Orientation.signs box12112_30_gram1116_run0 0 0 3 6 (103929748701853) false = box12112_30_gram1116_left := by decide +kernel

private def box12112_30_gram1116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1116_run0 0 0 3 6 (103929748701853) true).map Grid.toRows)
private def box12112_30_gram1116_right : Option (Grid 12) := box12112_30_gram1116_rightRows.map Grid.ofRows
private theorem box12112_30_gram1116_right_eq : splitChild? row12112Orientation.signs box12112_30_gram1116_run0 0 0 3 6 (103929748701853) true = box12112_30_gram1116_right := by decide +kernel

private def box12112_30_gram1117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1116_left.bind (run row12112Orientation.signs 28 0xb263b372b362b263b372b263b372b362b263b372b263b3724210b263b3724031728586737563b26372634391768393629162653261326032))).map Grid.toRows)
private def box12112_30_gram1117_run0 : Option (Grid 12) := box12112_30_gram1117_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1117_run0_eq : (box12112_30_gram1116_left.bind (run row12112Orientation.signs 28 0xb263b372b362b263b372b263b372b362b263b372b263b3724210b263b3724031728586737563b26372634391768393629162653261326032)) = box12112_30_gram1117_run0 := by decide +kernel

private theorem box12112_30_gram1117_run : box12112_30_gram1116_left.bind (run row12112Orientation.signs 28 0xb263b372b362b263b372b263b372b362b263b372b263b3724210b263b3724031728586737563b26372634391768393629162653261326032) = box12112_30_gram1117_run0 :=
  box12112_30_gram1117_run0_eq

private def box12112_30_gram1117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1117_run0 0 0 2 8 (-108467895340889) false).map Grid.toRows)
private def box12112_30_gram1117_left : Option (Grid 12) := box12112_30_gram1117_leftRows.map Grid.ofRows
private theorem box12112_30_gram1117_left_eq : splitChild? row12112Orientation.signs box12112_30_gram1117_run0 0 0 2 8 (-108467895340889) false = box12112_30_gram1117_left := by decide +kernel

private def box12112_30_gram1117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1117_run0 0 0 2 8 (-108467895340889) true).map Grid.toRows)
private def box12112_30_gram1117_right : Option (Grid 12) := box12112_30_gram1117_rightRows.map Grid.ofRows
private theorem box12112_30_gram1117_right_eq : splitChild? row12112Orientation.signs box12112_30_gram1117_run0 0 0 2 8 (-108467895340889) true = box12112_30_gram1117_right := by decide +kernel

private def box12112_30_gram1118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1117_left.bind (run row12112Orientation.signs 18 0xb263b372b362b263b372b263b372b3624210b263b37240314391b263b372936292717285))).map Grid.toRows)
private def box12112_30_gram1118_run0 : Option (Grid 12) := box12112_30_gram1118_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1118_run0_eq : (box12112_30_gram1117_left.bind (run row12112Orientation.signs 18 0xb263b372b362b263b372b263b372b3624210b263b37240314391b263b372936292717285)) = box12112_30_gram1118_run0 := by decide +kernel

private theorem box12112_30_gram1118_run : box12112_30_gram1117_left.bind (run row12112Orientation.signs 18 0xb263b372b362b263b372b263b372b3624210b263b37240314391b263b372936292717285) = box12112_30_gram1118_run0 :=
  box12112_30_gram1118_run0_eq

private def box12112_30_gram1118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1118_run0 0 0 2 3 (85124135650861) false).map Grid.toRows)
private def box12112_30_gram1118_left : Option (Grid 12) := box12112_30_gram1118_leftRows.map Grid.ofRows
private theorem box12112_30_gram1118_left_eq : splitChild? row12112Orientation.signs box12112_30_gram1118_run0 0 0 2 3 (85124135650861) false = box12112_30_gram1118_left := by decide +kernel

private def box12112_30_gram1118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1118_run0 0 0 2 3 (85124135650861) true).map Grid.toRows)
private def box12112_30_gram1118_right : Option (Grid 12) := box12112_30_gram1118_rightRows.map Grid.ofRows
private theorem box12112_30_gram1118_right_eq : splitChild? row12112Orientation.signs box12112_30_gram1118_run0 0 0 2 3 (85124135650861) true = box12112_30_gram1118_right := by decide +kernel

private def box12112_30_gram1119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1118_left.bind (run row12112Orientation.signs 32 0x21b3b372b342b14242b14251b241b4214321423054ba4296b172b432b132645140314321421054ba7183b563b26372638163b372b36281526532b43261325132403143212130))).map Grid.toRows)
private def box12112_30_gram1119_run0 : Option (Grid 12) := box12112_30_gram1119_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1119_run0_eq : (box12112_30_gram1118_left.bind (run row12112Orientation.signs 32 0x21b3b372b342b14242b14251b241b4214321423054ba4296b172b432b132645140314321421054ba7183b563b26372638163b372b36281526532b43261325132403143212130)) = box12112_30_gram1119_run0 := by decide +kernel

private def box12112_30_gram1119_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1119_run0.bind (run row12112Orientation.signs 3 0x21b3b372b342))).map Grid.toRows)
private def box12112_30_gram1119_run32 : Option (Grid 12) := box12112_30_gram1119_run32Rows.map Grid.ofRows
private theorem box12112_30_gram1119_run32_eq : (box12112_30_gram1119_run0.bind (run row12112Orientation.signs 3 0x21b3b372b342)) = box12112_30_gram1119_run32 := by decide +kernel

private theorem box12112_30_gram1119_run : box12112_30_gram1118_left.bind (run row12112Orientation.signs 35 0x21b3b372b342b14242b14251b241b4214321423054ba4296b172b432b132645140314321421054ba7183b563b26372638163b372b36281526532b43261325132403143212130) = box12112_30_gram1119_run32 :=
  run_from_eq row12112Orientation.signs 32 3 0x21b3b372b342b14242b14251b241b4214321423054ba4296b172b432b132645140314321421054ba7183b563b26372638163b372b36281526532b43261325132403143212130 box12112_30_gram1119_run0_eq (box12112_30_gram1119_run32_eq)

def box12112_30_gram1119 : Tree 12 := .close 35 0x21b3b372b342b14242b14251b241b4214321423054ba4296b172b432b132645140314321421054ba7183b563b26372638163b372b36281526532b43261325132403143212130
private theorem box12112_30_gram1119_checked : box12112_30_gram1119.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1118_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram1119_run (by decide +kernel)

private def box12112_30_gram1120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1118_right.bind (run row12112Orientation.signs 22 0xb2414296b172b241b421643042304296b172b43240314321643042304210b263726342536032403143212130))).map Grid.toRows)
private def box12112_30_gram1120_run0 : Option (Grid 12) := box12112_30_gram1120_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1120_run0_eq : (box12112_30_gram1118_right.bind (run row12112Orientation.signs 22 0xb2414296b172b241b421643042304296b172b43240314321643042304210b263726342536032403143212130)) = box12112_30_gram1120_run0 := by decide +kernel

private theorem box12112_30_gram1120_run : box12112_30_gram1118_right.bind (run row12112Orientation.signs 22 0xb2414296b172b241b421643042304296b172b43240314321643042304210b263726342536032403143212130) = box12112_30_gram1120_run0 :=
  box12112_30_gram1120_run0_eq

def box12112_30_gram1120 : Tree 12 := .close 22 0xb2414296b172b241b421643042304296b172b43240314321643042304210b263726342536032403143212130
private theorem box12112_30_gram1120_checked : box12112_30_gram1120.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1118_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram1120_run (by decide +kernel)

def box12112_30_gram1118 : Tree 12 := .split 18 0xb263b372b362b263b372b263b372b3624210b263b37240314391b263b372936292717285 2 3 (85124135650861) box12112_30_gram1119 box12112_30_gram1120
private theorem box12112_30_gram1118_checked : box12112_30_gram1118.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1117_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram1118_run box12112_30_gram1118_left_eq box12112_30_gram1118_right_eq box12112_30_gram1119_checked box12112_30_gram1120_checked

private def box12112_30_gram1121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1117_right.bind (run row12112Orientation.signs 32 0x108551748173754374b243b271b2b372b142b4324271b24174214321423054ba429674b2b372b172b342b541b2414031b42143216430423054ba42967483b563b263b372b172b3624031b4214321643042304296b263b372b172b362b43240314321643042304210b263b372b3624031432172854285b26365825182b372b3628162))).map Grid.toRows)
private def box12112_30_gram1121_run0 : Option (Grid 12) := box12112_30_gram1121_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1121_run0_eq : (box12112_30_gram1117_right.bind (run row12112Orientation.signs 32 0x108551748173754374b243b271b2b372b142b4324271b24174214321423054ba429674b2b372b172b342b541b2414031b42143216430423054ba42967483b563b263b372b172b3624031b4214321643042304296b263b372b172b362b43240314321643042304210b263b372b3624031432172854285b26365825182b372b3628162)) = box12112_30_gram1121_run0 := by decide +kernel

private def box12112_30_gram1121_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1121_run0.bind (run row12112Orientation.signs 32 0x108551748173754374b243b271b2b372b142b4324271b24174214321423054ba429674b2b372b172b342b541b2414031b42143216430423054ba42967483b563b263))).map Grid.toRows)
private def box12112_30_gram1121_run32 : Option (Grid 12) := box12112_30_gram1121_run32Rows.map Grid.ofRows
private theorem box12112_30_gram1121_run32_eq : (box12112_30_gram1121_run0.bind (run row12112Orientation.signs 32 0x108551748173754374b243b271b2b372b142b4324271b24174214321423054ba429674b2b372b172b342b541b2414031b42143216430423054ba42967483b563b263)) = box12112_30_gram1121_run32 := by decide +kernel

private def box12112_30_gram1121_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1121_run32.bind (run row12112Orientation.signs 1 0x1085))).map Grid.toRows)
private def box12112_30_gram1121_run64 : Option (Grid 12) := box12112_30_gram1121_run64Rows.map Grid.ofRows
private theorem box12112_30_gram1121_run64_eq : (box12112_30_gram1121_run32.bind (run row12112Orientation.signs 1 0x1085)) = box12112_30_gram1121_run64 := by decide +kernel

private theorem box12112_30_gram1121_run : box12112_30_gram1117_right.bind (run row12112Orientation.signs 65 0x108551748173754374b243b271b2b372b142b4324271b24174214321423054ba429674b2b372b172b342b541b2414031b42143216430423054ba42967483b563b263b372b172b3624031b4214321643042304296b263b372b172b362b43240314321643042304210b263b372b3624031432172854285b26365825182b372b3628162) = box12112_30_gram1121_run64 :=
  run_from_eq row12112Orientation.signs 32 33 0x108551748173754374b243b271b2b372b142b4324271b24174214321423054ba429674b2b372b172b342b541b2414031b42143216430423054ba42967483b563b263b372b172b3624031b4214321643042304296b263b372b172b362b43240314321643042304210b263b372b3624031432172854285b26365825182b372b3628162 box12112_30_gram1121_run0_eq (run_from_eq row12112Orientation.signs 32 1 0x108551748173754374b243b271b2b372b142b4324271b24174214321423054ba429674b2b372b172b342b541b2414031b42143216430423054ba42967483b563b263 box12112_30_gram1121_run32_eq (box12112_30_gram1121_run64_eq))

def box12112_30_gram1121 : Tree 12 := .close 65 0x108551748173754374b243b271b2b372b142b4324271b24174214321423054ba429674b2b372b172b342b541b2414031b42143216430423054ba42967483b563b263b372b172b3624031b4214321643042304296b263b372b172b362b43240314321643042304210b263b372b3624031432172854285b26365825182b372b3628162
private theorem box12112_30_gram1121_checked : box12112_30_gram1121.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1117_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram1121_run (by decide +kernel)

def box12112_30_gram1117 : Tree 12 := .split 28 0xb263b372b362b263b372b263b372b362b263b372b263b3724210b263b3724031728586737563b26372634391768393629162653261326032 2 8 (-108467895340889) box12112_30_gram1118 box12112_30_gram1121
private theorem box12112_30_gram1117_checked : box12112_30_gram1117.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1116_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram1117_run box12112_30_gram1117_left_eq box12112_30_gram1117_right_eq box12112_30_gram1118_checked box12112_30_gram1121_checked

private def box12112_30_gram1122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1116_right.bind (run row12112Orientation.signs 32 0xb873b263b372b263b372b362b263b372b3624210b263b3724031b26372637063b372b36243917285768386737563b263726393629162b0629062653261326032))).map Grid.toRows)
private def box12112_30_gram1122_run0 : Option (Grid 12) := box12112_30_gram1122_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1122_run0_eq : (box12112_30_gram1116_right.bind (run row12112Orientation.signs 32 0xb873b263b372b263b372b362b263b372b3624210b263b3724031b26372637063b372b36243917285768386737563b263726393629162b0629062653261326032)) = box12112_30_gram1122_run0 := by decide +kernel

private theorem box12112_30_gram1122_run : box12112_30_gram1116_right.bind (run row12112Orientation.signs 32 0xb873b263b372b263b372b362b263b372b3624210b263b3724031b26372637063b372b36243917285768386737563b263726393629162b0629062653261326032) = box12112_30_gram1122_run0 :=
  box12112_30_gram1122_run0_eq

private def box12112_30_gram1122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1122_run0 0 0 2 8 (-108467895340889) false).map Grid.toRows)
private def box12112_30_gram1122_left : Option (Grid 12) := box12112_30_gram1122_leftRows.map Grid.ofRows
private theorem box12112_30_gram1122_left_eq : splitChild? row12112Orientation.signs box12112_30_gram1122_run0 0 0 2 8 (-108467895340889) false = box12112_30_gram1122_left := by decide +kernel

private def box12112_30_gram1122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1122_run0 0 0 2 8 (-108467895340889) true).map Grid.toRows)
private def box12112_30_gram1122_right : Option (Grid 12) := box12112_30_gram1122_rightRows.map Grid.ofRows
private theorem box12112_30_gram1122_right_eq : splitChild? row12112Orientation.signs box12112_30_gram1122_run0 0 0 2 8 (-108467895340889) true = box12112_30_gram1122_right := by decide +kernel

private def box12112_30_gram1123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1122_left.bind (run row12112Orientation.signs 9 0xb873b263b372b263b372b362b263b3727285))).map Grid.toRows)
private def box12112_30_gram1123_run0 : Option (Grid 12) := box12112_30_gram1123_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1123_run0_eq : (box12112_30_gram1122_left.bind (run row12112Orientation.signs 9 0xb873b263b372b263b372b362b263b3727285)) = box12112_30_gram1123_run0 := by decide +kernel

private theorem box12112_30_gram1123_run : box12112_30_gram1122_left.bind (run row12112Orientation.signs 9 0xb873b263b372b263b372b362b263b3727285) = box12112_30_gram1123_run0 :=
  box12112_30_gram1123_run0_eq

private def box12112_30_gram1123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1123_run0 0 0 2 3 (85124135650861) false).map Grid.toRows)
private def box12112_30_gram1123_left : Option (Grid 12) := box12112_30_gram1123_leftRows.map Grid.ofRows
private theorem box12112_30_gram1123_left_eq : splitChild? row12112Orientation.signs box12112_30_gram1123_run0 0 0 2 3 (85124135650861) false = box12112_30_gram1123_left := by decide +kernel

private def box12112_30_gram1123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1123_run0 0 0 2 3 (85124135650861) true).map Grid.toRows)
private def box12112_30_gram1123_right : Option (Grid 12) := box12112_30_gram1123_rightRows.map Grid.ofRows
private theorem box12112_30_gram1123_right_eq : splitChild? row12112Orientation.signs box12112_30_gram1123_run0 0 0 2 3 (85124135650861) true = box12112_30_gram1123_right := by decide +kernel

private def box12112_30_gram1124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1123_left.bind (run row12112Orientation.signs 21 0xb241b4214296b13292716451652154bab563b2635182b372b36281626532b43271326132513243212130))).map Grid.toRows)
private def box12112_30_gram1124_run0 : Option (Grid 12) := box12112_30_gram1124_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1124_run0_eq : (box12112_30_gram1123_left.bind (run row12112Orientation.signs 21 0xb241b4214296b13292716451652154bab563b2635182b372b36281626532b43271326132513243212130)) = box12112_30_gram1124_run0 := by decide +kernel

private theorem box12112_30_gram1124_run : box12112_30_gram1123_left.bind (run row12112Orientation.signs 21 0xb241b4214296b13292716451652154bab563b2635182b372b36281626532b43271326132513243212130) = box12112_30_gram1124_run0 :=
  box12112_30_gram1124_run0_eq

def box12112_30_gram1124 : Tree 12 := .close 21 0xb241b4214296b13292716451652154bab563b2635182b372b36281626532b43271326132513243212130
private theorem box12112_30_gram1124_checked : box12112_30_gram1124.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1123_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram1124_run (by decide +kernel)

private def box12112_30_gram1125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1123_right.bind (run row12112Orientation.signs 32 0xb1a4a1545183817381b271b2b172b142a142a2b142b1b241b421423054ba4296b194b172645140316521b4214321b980b9704230421054baa194b263b06370634253b582b372b172b3629162b0629062b432b1326132513260329271403143212130))).map Grid.toRows)
private def box12112_30_gram1125_run0 : Option (Grid 12) := box12112_30_gram1125_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1125_run0_eq : (box12112_30_gram1123_right.bind (run row12112Orientation.signs 32 0xb1a4a1545183817381b271b2b172b142a142a2b142b1b241b421423054ba4296b194b172645140316521b4214321b980b9704230421054baa194b263b06370634253b582b372b172b3629162b0629062b432b1326132513260329271403143212130)) = box12112_30_gram1125_run0 := by decide +kernel

private def box12112_30_gram1125_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1125_run0.bind (run row12112Orientation.signs 17 0xb1a4a1545183817381b271b2b172b142a142a2b142b1b241b421423054ba4296b194))).map Grid.toRows)
private def box12112_30_gram1125_run32 : Option (Grid 12) := box12112_30_gram1125_run32Rows.map Grid.ofRows
private theorem box12112_30_gram1125_run32_eq : (box12112_30_gram1125_run0.bind (run row12112Orientation.signs 17 0xb1a4a1545183817381b271b2b172b142a142a2b142b1b241b421423054ba4296b194)) = box12112_30_gram1125_run32 := by decide +kernel

private theorem box12112_30_gram1125_run : box12112_30_gram1123_right.bind (run row12112Orientation.signs 49 0xb1a4a1545183817381b271b2b172b142a142a2b142b1b241b421423054ba4296b194b172645140316521b4214321b980b9704230421054baa194b263b06370634253b582b372b172b3629162b0629062b432b1326132513260329271403143212130) = box12112_30_gram1125_run32 :=
  run_from_eq row12112Orientation.signs 32 17 0xb1a4a1545183817381b271b2b172b142a142a2b142b1b241b421423054ba4296b194b172645140316521b4214321b980b9704230421054baa194b263b06370634253b582b372b172b3629162b0629062b432b1326132513260329271403143212130 box12112_30_gram1125_run0_eq (box12112_30_gram1125_run32_eq)

def box12112_30_gram1125 : Tree 12 := .close 49 0xb1a4a1545183817381b271b2b172b142a142a2b142b1b241b421423054ba4296b194b172645140316521b4214321b980b9704230421054baa194b263b06370634253b582b372b172b3629162b0629062b432b1326132513260329271403143212130
private theorem box12112_30_gram1125_checked : box12112_30_gram1125.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1123_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram1125_run (by decide +kernel)

def box12112_30_gram1123 : Tree 12 := .split 9 0xb873b263b372b263b372b362b263b3727285 2 3 (85124135650861) box12112_30_gram1124 box12112_30_gram1125
private theorem box12112_30_gram1123_checked : box12112_30_gram1123.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1122_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram1123_run box12112_30_gram1123_left_eq box12112_30_gram1123_right_eq box12112_30_gram1124_checked box12112_30_gram1125_checked

private def box12112_30_gram1126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1122_right.bind (run row12112Orientation.signs 32 0x51b451745183817374b271b2b582b872b172b142b43242b1b241b42174214321423054ba4296b1947483b982b872b372b17264514031b4214321b980423054bab263b0638453b582b872b372b172b362b4324031432142304210b263b372b36292719071425140314321728542857183b26375825182b372b36281628062))).map Grid.toRows)
private def box12112_30_gram1126_run0 : Option (Grid 12) := box12112_30_gram1126_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1126_run0_eq : (box12112_30_gram1122_right.bind (run row12112Orientation.signs 32 0x51b451745183817374b271b2b582b872b172b142b43242b1b241b42174214321423054ba4296b1947483b982b872b372b17264514031b4214321b980423054bab263b0638453b582b872b372b172b362b4324031432142304210b263b372b36292719071425140314321728542857183b26375825182b372b36281628062)) = box12112_30_gram1126_run0 := by decide +kernel

private def box12112_30_gram1126_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1126_run0.bind (run row12112Orientation.signs 31 0x51b451745183817374b271b2b582b872b172b142b43242b1b241b42174214321423054ba4296b1947483b982b872b372b17264514031b4214321b9804230))).map Grid.toRows)
private def box12112_30_gram1126_run32 : Option (Grid 12) := box12112_30_gram1126_run32Rows.map Grid.ofRows
private theorem box12112_30_gram1126_run32_eq : (box12112_30_gram1126_run0.bind (run row12112Orientation.signs 31 0x51b451745183817374b271b2b582b872b172b142b43242b1b241b42174214321423054ba4296b1947483b982b872b372b17264514031b4214321b9804230)) = box12112_30_gram1126_run32 := by decide +kernel

private theorem box12112_30_gram1126_run : box12112_30_gram1122_right.bind (run row12112Orientation.signs 63 0x51b451745183817374b271b2b582b872b172b142b43242b1b241b42174214321423054ba4296b1947483b982b872b372b17264514031b4214321b980423054bab263b0638453b582b872b372b172b362b4324031432142304210b263b372b36292719071425140314321728542857183b26375825182b372b36281628062) = box12112_30_gram1126_run32 :=
  run_from_eq row12112Orientation.signs 32 31 0x51b451745183817374b271b2b582b872b172b142b43242b1b241b42174214321423054ba4296b1947483b982b872b372b17264514031b4214321b980423054bab263b0638453b582b872b372b172b362b4324031432142304210b263b372b36292719071425140314321728542857183b26375825182b372b36281628062 box12112_30_gram1126_run0_eq (box12112_30_gram1126_run32_eq)

def box12112_30_gram1126 : Tree 12 := .close 63 0x51b451745183817374b271b2b582b872b172b142b43242b1b241b42174214321423054ba4296b1947483b982b872b372b17264514031b4214321b980423054bab263b0638453b582b872b372b172b362b4324031432142304210b263b372b36292719071425140314321728542857183b26375825182b372b36281628062
private theorem box12112_30_gram1126_checked : box12112_30_gram1126.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1122_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram1126_run (by decide +kernel)

def box12112_30_gram1122 : Tree 12 := .split 32 0xb873b263b372b263b372b362b263b372b3624210b263b3724031b26372637063b372b36243917285768386737563b263726393629162b0629062653261326032 2 8 (-108467895340889) box12112_30_gram1123 box12112_30_gram1126
private theorem box12112_30_gram1122_checked : box12112_30_gram1122.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1116_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram1122_run box12112_30_gram1122_left_eq box12112_30_gram1122_right_eq box12112_30_gram1123_checked box12112_30_gram1126_checked

def box12112_30_gram1116 : Tree 12 := .split 10 0x51329271b12051207285b0635063425360322130 3 6 (103929748701853) box12112_30_gram1117 box12112_30_gram1122
private theorem box12112_30_gram1116_checked : box12112_30_gram1116.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1110_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram1116_run box12112_30_gram1116_left_eq box12112_30_gram1116_right_eq box12112_30_gram1117_checked box12112_30_gram1122_checked

def box12112_30_gram1110 : Tree 12 := .split 0 0x0 2 3 (77231597979824) box12112_30_gram1111 box12112_30_gram1116
private theorem box12112_30_gram1110_checked : box12112_30_gram1110.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1109_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram1110_run box12112_30_gram1110_left_eq box12112_30_gram1110_right_eq box12112_30_gram1111_checked box12112_30_gram1116_checked

private def box12112_30_gram1127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1109_right.bind (run row12112Orientation.signs 13 0x3210218381737132728372808130728570837063816280628652))).map Grid.toRows)
private def box12112_30_gram1127_run0 : Option (Grid 12) := box12112_30_gram1127_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1127_run0_eq : (box12112_30_gram1109_right.bind (run row12112Orientation.signs 13 0x3210218381737132728372808130728570837063816280628652)) = box12112_30_gram1127_run0 := by decide +kernel

private theorem box12112_30_gram1127_run : box12112_30_gram1109_right.bind (run row12112Orientation.signs 13 0x3210218381737132728372808130728570837063816280628652) = box12112_30_gram1127_run0 :=
  box12112_30_gram1127_run0_eq

def box12112_30_gram1127 : Tree 12 := .close 13 0x3210218381737132728372808130728570837063816280628652
private theorem box12112_30_gram1127_checked : box12112_30_gram1127.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1109_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram1127_run (by decide +kernel)

def box12112_30_gram1109 : Tree 12 := .split 6 0x756372637683653261326032 2 8 (-97240534856991) box12112_30_gram1110 box12112_30_gram1127
theorem box12112_30_gram1109_checked : box12112_30_gram1109.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1075_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram1109_run box12112_30_gram1109_left_eq box12112_30_gram1109_right_eq box12112_30_gram1110_checked box12112_30_gram1127_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
