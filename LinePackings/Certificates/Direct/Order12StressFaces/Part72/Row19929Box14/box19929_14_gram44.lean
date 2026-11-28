module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19929Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19929Box14.Bounds

/-! # Gram checks for row 19929 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19929_14_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_14_gram0_right.bind (run row19929Orientation.signs 32 0xa051a153a5b3a387a8b3a2b3a873a387a8b3a87364a8a387a8b3a8735021a387a8b3a873b253213042103210a387a8b3a873215365b263b221303210a387a8b3a87321532130a387a8b3))).map Grid.toRows)
private def box19929_14_gram44_run0 : Option (Grid 12) := box19929_14_gram44_run0Rows.map Grid.ofRows
private theorem box19929_14_gram44_run0_eq : (box19929_14_gram0_right.bind (run row19929Orientation.signs 32 0xa051a153a5b3a387a8b3a2b3a873a387a8b3a87364a8a387a8b3a8735021a387a8b3a873b253213042103210a387a8b3a873215365b263b221303210a387a8b3a87321532130a387a8b3)) = box19929_14_gram44_run0 := by decide +kernel

private def box19929_14_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_14_gram44_run0.bind (run row19929Orientation.signs 5 0xa051a153a5b3a387a8b3))).map Grid.toRows)
private def box19929_14_gram44_run32 : Option (Grid 12) := box19929_14_gram44_run32Rows.map Grid.ofRows
private theorem box19929_14_gram44_run32_eq : (box19929_14_gram44_run0.bind (run row19929Orientation.signs 5 0xa051a153a5b3a387a8b3)) = box19929_14_gram44_run32 := by decide +kernel

private theorem box19929_14_gram44_run : box19929_14_gram0_right.bind (run row19929Orientation.signs 37 0xa051a153a5b3a387a8b3a2b3a873a387a8b3a87364a8a387a8b3a8735021a387a8b3a873b253213042103210a387a8b3a873215365b263b221303210a387a8b3a87321532130a387a8b3) = box19929_14_gram44_run32 :=
  run_from_eq row19929Orientation.signs 32 5 0xa051a153a5b3a387a8b3a2b3a873a387a8b3a87364a8a387a8b3a8735021a387a8b3a873b253213042103210a387a8b3a873215365b263b221303210a387a8b3a87321532130a387a8b3 box19929_14_gram44_run0_eq (box19929_14_gram44_run32_eq)

private def box19929_14_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_14_gram44_run32 0 0 0 10 (17104666987353) false).map Grid.toRows)
private def box19929_14_gram44_left : Option (Grid 12) := box19929_14_gram44_leftRows.map Grid.ofRows
private theorem box19929_14_gram44_left_eq : splitChild? row19929Orientation.signs box19929_14_gram44_run32 0 0 0 10 (17104666987353) false = box19929_14_gram44_left := by decide +kernel

private def box19929_14_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_14_gram44_run32 0 0 0 10 (17104666987353) true).map Grid.toRows)
private def box19929_14_gram44_right : Option (Grid 12) := box19929_14_gram44_rightRows.map Grid.ofRows
private theorem box19929_14_gram44_right_eq : splitChild? row19929Orientation.signs box19929_14_gram44_run32 0 0 0 10 (17104666987353) true = box19929_14_gram44_right := by decide +kernel

private def box19929_14_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_14_gram44_left.bind (run row19929Orientation.signs 4 0xa387a2b370a3a873))).map Grid.toRows)
private def box19929_14_gram45_run0 : Option (Grid 12) := box19929_14_gram45_run0Rows.map Grid.ofRows
private theorem box19929_14_gram45_run0_eq : (box19929_14_gram44_left.bind (run row19929Orientation.signs 4 0xa387a2b370a3a873)) = box19929_14_gram45_run0 := by decide +kernel

private theorem box19929_14_gram45_run : box19929_14_gram44_left.bind (run row19929Orientation.signs 4 0xa387a2b370a3a873) = box19929_14_gram45_run0 :=
  box19929_14_gram45_run0_eq

private def box19929_14_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_14_gram45_run0 0 0 0 7 (108637857717158) false).map Grid.toRows)
private def box19929_14_gram45_left : Option (Grid 12) := box19929_14_gram45_leftRows.map Grid.ofRows
private theorem box19929_14_gram45_left_eq : splitChild? row19929Orientation.signs box19929_14_gram45_run0 0 0 0 7 (108637857717158) false = box19929_14_gram45_left := by decide +kernel

private def box19929_14_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_14_gram45_run0 0 0 0 7 (108637857717158) true).map Grid.toRows)
private def box19929_14_gram45_right : Option (Grid 12) := box19929_14_gram45_rightRows.map Grid.ofRows
private theorem box19929_14_gram45_right_eq : splitChild? row19929Orientation.signs box19929_14_gram45_run0 0 0 0 7 (108637857717158) true = box19929_14_gram45_right := by decide +kernel

private def box19929_14_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_14_gram45_left.bind (run row19929Orientation.signs 32 0xa5415431432121b053a043a032a0a1303210a387b187b087a08742a6a8b3a5b3a2b380a37183a263b2532153b0517051503163a053a032a0a87075b8b7a864a8b3a8a387b187a087b1a581a560a4a8b3a5b3a2b385a380a3a870a1308510b7a864a8a387a087a87084708170))).map Grid.toRows)
private def box19929_14_gram46_run0 : Option (Grid 12) := box19929_14_gram46_run0Rows.map Grid.ofRows
private theorem box19929_14_gram46_run0_eq : (box19929_14_gram45_left.bind (run row19929Orientation.signs 32 0xa5415431432121b053a043a032a0a1303210a387b187b087a08742a6a8b3a5b3a2b380a37183a263b2532153b0517051503163a053a032a0a87075b8b7a864a8b3a8a387b187a087b1a581a560a4a8b3a5b3a2b385a380a3a870a1308510b7a864a8a387a087a87084708170)) = box19929_14_gram46_run0 := by decide +kernel

private def box19929_14_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_14_gram46_run0.bind (run row19929Orientation.signs 22 0xa5415431432121b053a043a032a0a1303210a387b187b087a08742a6a8b3a5b3a2b380a37183a263b2532153))).map Grid.toRows)
private def box19929_14_gram46_run32 : Option (Grid 12) := box19929_14_gram46_run32Rows.map Grid.ofRows
private theorem box19929_14_gram46_run32_eq : (box19929_14_gram46_run0.bind (run row19929Orientation.signs 22 0xa5415431432121b053a043a032a0a1303210a387b187b087a08742a6a8b3a5b3a2b380a37183a263b2532153)) = box19929_14_gram46_run32 := by decide +kernel

private theorem box19929_14_gram46_run : box19929_14_gram45_left.bind (run row19929Orientation.signs 54 0xa5415431432121b053a043a032a0a1303210a387b187b087a08742a6a8b3a5b3a2b380a37183a263b2532153b0517051503163a053a032a0a87075b8b7a864a8b3a8a387b187a087b1a581a560a4a8b3a5b3a2b385a380a3a870a1308510b7a864a8a387a087a87084708170) = box19929_14_gram46_run32 :=
  run_from_eq row19929Orientation.signs 32 22 0xa5415431432121b053a043a032a0a1303210a387b187b087a08742a6a8b3a5b3a2b380a37183a263b2532153b0517051503163a053a032a0a87075b8b7a864a8b3a8a387b187a087b1a581a560a4a8b3a5b3a2b385a380a3a870a1308510b7a864a8a387a087a87084708170 box19929_14_gram46_run0_eq (box19929_14_gram46_run32_eq)

def box19929_14_gram46 : Tree 12 := .close 54 0xa5415431432121b053a043a032a0a1303210a387b187b087a08742a6a8b3a5b3a2b380a37183a263b2532153b0517051503163a053a032a0a87075b8b7a864a8b3a8a387b187a087b1a581a560a4a8b3a5b3a2b385a380a3a870a1308510b7a864a8a387a087a87084708170
private theorem box19929_14_gram46_checked : box19929_14_gram46.checkToFrom row19929Orientation.signs (fun _ => false) box19929_14_gram45_left = true :=
  Tree.checkToFrom_close_eq box19929_14_gram46_run (by decide +kernel)

private def box19929_14_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_14_gram45_right.bind (run row19929Orientation.signs 1 0x8073))).map Grid.toRows)
private def box19929_14_gram47_run0 : Option (Grid 12) := box19929_14_gram47_run0Rows.map Grid.ofRows
private theorem box19929_14_gram47_run0_eq : (box19929_14_gram45_right.bind (run row19929Orientation.signs 1 0x8073)) = box19929_14_gram47_run0 := by decide +kernel

private theorem box19929_14_gram47_run : box19929_14_gram45_right.bind (run row19929Orientation.signs 1 0x8073) = box19929_14_gram47_run0 :=
  box19929_14_gram47_run0_eq

private def box19929_14_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_14_gram47_run0 0 0 0 10 (-20635605304141) false).map Grid.toRows)
private def box19929_14_gram47_left : Option (Grid 12) := box19929_14_gram47_leftRows.map Grid.ofRows
private theorem box19929_14_gram47_left_eq : splitChild? row19929Orientation.signs box19929_14_gram47_run0 0 0 0 10 (-20635605304141) false = box19929_14_gram47_left := by decide +kernel

private def box19929_14_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_14_gram47_run0 0 0 0 10 (-20635605304141) true).map Grid.toRows)
private def box19929_14_gram47_right : Option (Grid 12) := box19929_14_gram47_rightRows.map Grid.ofRows
private theorem box19929_14_gram47_right_eq : splitChild? row19929Orientation.signs box19929_14_gram47_run0 0 0 0 10 (-20635605304141) true = box19929_14_gram47_right := by decide +kernel

private theorem box19929_14_gram48_run : box19929_14_gram47_left.bind (run row19929Orientation.signs 0 0x0) = box19929_14_gram47_left :=
  run_from_zero row19929Orientation.signs 0 box19929_14_gram47_left

private def box19929_14_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_14_gram47_left 0 0 0 7 (146079844787291) false).map Grid.toRows)
private def box19929_14_gram48_left : Option (Grid 12) := box19929_14_gram48_leftRows.map Grid.ofRows
private theorem box19929_14_gram48_left_eq : splitChild? row19929Orientation.signs box19929_14_gram47_left 0 0 0 7 (146079844787291) false = box19929_14_gram48_left := by decide +kernel

private def box19929_14_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_14_gram47_left 0 0 0 7 (146079844787291) true).map Grid.toRows)
private def box19929_14_gram48_right : Option (Grid 12) := box19929_14_gram48_rightRows.map Grid.ofRows
private theorem box19929_14_gram48_right_eq : splitChild? row19929Orientation.signs box19929_14_gram47_left 0 0 0 7 (146079844787291) true = box19929_14_gram48_right := by decide +kernel

private def box19929_14_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_14_gram48_left.bind (run row19929Orientation.signs 32 0x60a4648060a4a25384906480906260528490b7a8a38760a4a8b3a5b350a3906260526480a38760a4a8b3a5b350a3605284906480a38750a39062605260a4a8b3a5b350a36480a387605284a0a8b3a5b350a3a387a8b3a5b3a387a8b392719071a8707210a38790879174b0838073a87072307130))).map Grid.toRows)
private def box19929_14_gram49_run0 : Option (Grid 12) := box19929_14_gram49_run0Rows.map Grid.ofRows
private theorem box19929_14_gram49_run0_eq : (box19929_14_gram48_left.bind (run row19929Orientation.signs 32 0x60a4648060a4a25384906480906260528490b7a8a38760a4a8b3a5b350a3906260526480a38760a4a8b3a5b350a3605284906480a38750a39062605260a4a8b3a5b350a36480a387605284a0a8b3a5b350a3a387a8b3a5b3a387a8b392719071a8707210a38790879174b0838073a87072307130)) = box19929_14_gram49_run0 := by decide +kernel

private def box19929_14_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_14_gram49_run0.bind (run row19929Orientation.signs 26 0x60a4648060a4a25384906480906260528490b7a8a38760a4a8b3a5b350a3906260526480a38760a4a8b3a5b350a3605284906480))).map Grid.toRows)
private def box19929_14_gram49_run32 : Option (Grid 12) := box19929_14_gram49_run32Rows.map Grid.ofRows
private theorem box19929_14_gram49_run32_eq : (box19929_14_gram49_run0.bind (run row19929Orientation.signs 26 0x60a4648060a4a25384906480906260528490b7a8a38760a4a8b3a5b350a3906260526480a38760a4a8b3a5b350a3605284906480)) = box19929_14_gram49_run32 := by decide +kernel

private theorem box19929_14_gram49_run : box19929_14_gram48_left.bind (run row19929Orientation.signs 58 0x60a4648060a4a25384906480906260528490b7a8a38760a4a8b3a5b350a3906260526480a38760a4a8b3a5b350a3605284906480a38750a39062605260a4a8b3a5b350a36480a387605284a0a8b3a5b350a3a387a8b3a5b3a387a8b392719071a8707210a38790879174b0838073a87072307130) = box19929_14_gram49_run32 :=
  run_from_eq row19929Orientation.signs 32 26 0x60a4648060a4a25384906480906260528490b7a8a38760a4a8b3a5b350a3906260526480a38760a4a8b3a5b350a3605284906480a38750a39062605260a4a8b3a5b350a36480a387605284a0a8b3a5b350a3a387a8b3a5b3a387a8b392719071a8707210a38790879174b0838073a87072307130 box19929_14_gram49_run0_eq (box19929_14_gram49_run32_eq)

private def box19929_14_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_14_gram49_run32 0 0 0 10 (-39505741449888) false).map Grid.toRows)
private def box19929_14_gram49_left : Option (Grid 12) := box19929_14_gram49_leftRows.map Grid.ofRows
private theorem box19929_14_gram49_left_eq : splitChild? row19929Orientation.signs box19929_14_gram49_run32 0 0 0 10 (-39505741449888) false = box19929_14_gram49_left := by decide +kernel

private def box19929_14_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_14_gram49_run32 0 0 0 10 (-39505741449888) true).map Grid.toRows)
private def box19929_14_gram49_right : Option (Grid 12) := box19929_14_gram49_rightRows.map Grid.ofRows
private theorem box19929_14_gram49_right_eq : splitChild? row19929Orientation.signs box19929_14_gram49_run32 0 0 0 10 (-39505741449888) true = box19929_14_gram49_right := by decide +kernel

private def box19929_14_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_14_gram49_left.bind (run row19929Orientation.signs 11 0x74307410431040a660a443a0648060b2b062b0a760a4))).map Grid.toRows)
private def box19929_14_gram50_run0 : Option (Grid 12) := box19929_14_gram50_run0Rows.map Grid.ofRows
private theorem box19929_14_gram50_run0_eq : (box19929_14_gram49_left.bind (run row19929Orientation.signs 11 0x74307410431040a660a443a0648060b2b062b0a760a4)) = box19929_14_gram50_run0 := by decide +kernel

private theorem box19929_14_gram50_run : box19929_14_gram49_left.bind (run row19929Orientation.signs 11 0x74307410431040a660a443a0648060b2b062b0a760a4) = box19929_14_gram50_run0 :=
  box19929_14_gram50_run0_eq

def box19929_14_gram50 : Tree 12 := .close 11 0x74307410431040a660a443a0648060b2b062b0a760a4
private theorem box19929_14_gram50_checked : box19929_14_gram50.checkToFrom row19929Orientation.signs (fun _ => false) box19929_14_gram49_left = true :=
  Tree.checkToFrom_close_eq box19929_14_gram50_run (by decide +kernel)

private def box19929_14_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_14_gram49_right.bind (run row19929Orientation.signs 29 0x65a4a5b36532a3515341a531543164a054a063a053a043a0a13053103210a38760a4a5b350a3215360b260a2b06254a1503153a0a870a230a130))).map Grid.toRows)
private def box19929_14_gram51_run0 : Option (Grid 12) := box19929_14_gram51_run0Rows.map Grid.ofRows
private theorem box19929_14_gram51_run0_eq : (box19929_14_gram49_right.bind (run row19929Orientation.signs 29 0x65a4a5b36532a3515341a531543164a054a063a053a043a0a13053103210a38760a4a5b350a3215360b260a2b06254a1503153a0a870a230a130)) = box19929_14_gram51_run0 := by decide +kernel

private theorem box19929_14_gram51_run : box19929_14_gram49_right.bind (run row19929Orientation.signs 29 0x65a4a5b36532a3515341a531543164a054a063a053a043a0a13053103210a38760a4a5b350a3215360b260a2b06254a1503153a0a870a230a130) = box19929_14_gram51_run0 :=
  box19929_14_gram51_run0_eq

def box19929_14_gram51 : Tree 12 := .close 29 0x65a4a5b36532a3515341a531543164a054a063a053a043a0a13053103210a38760a4a5b350a3215360b260a2b06254a1503153a0a870a230a130
private theorem box19929_14_gram51_checked : box19929_14_gram51.checkToFrom row19929Orientation.signs (fun _ => false) box19929_14_gram49_right = true :=
  Tree.checkToFrom_close_eq box19929_14_gram51_run (by decide +kernel)

def box19929_14_gram49 : Tree 12 := .split 58 0x60a4648060a4a25384906480906260528490b7a8a38760a4a8b3a5b350a3906260526480a38760a4a8b3a5b350a3605284906480a38750a39062605260a4a8b3a5b350a36480a387605284a0a8b3a5b350a3a387a8b3a5b3a387a8b392719071a8707210a38790879174b0838073a87072307130 0 10 (-39505741449888) box19929_14_gram50 box19929_14_gram51
private theorem box19929_14_gram49_checked : box19929_14_gram49.checkToFrom row19929Orientation.signs (fun _ => false) box19929_14_gram48_left = true :=
  Tree.checkToFrom_split_eq box19929_14_gram49_run box19929_14_gram49_left_eq box19929_14_gram49_right_eq box19929_14_gram50_checked box19929_14_gram51_checked

private def box19929_14_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_14_gram48_right.bind (run row19929Orientation.signs 2 0x90878073))).map Grid.toRows)
private def box19929_14_gram52_run0 : Option (Grid 12) := box19929_14_gram52_run0Rows.map Grid.ofRows
private theorem box19929_14_gram52_run0_eq : (box19929_14_gram48_right.bind (run row19929Orientation.signs 2 0x90878073)) = box19929_14_gram52_run0 := by decide +kernel

private theorem box19929_14_gram52_run : box19929_14_gram48_right.bind (run row19929Orientation.signs 2 0x90878073) = box19929_14_gram52_run0 :=
  box19929_14_gram52_run0_eq

private def box19929_14_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_14_gram52_run0 0 0 0 10 (-39505741449888) false).map Grid.toRows)
private def box19929_14_gram52_left : Option (Grid 12) := box19929_14_gram52_leftRows.map Grid.ofRows
private theorem box19929_14_gram52_left_eq : splitChild? row19929Orientation.signs box19929_14_gram52_run0 0 0 0 10 (-39505741449888) false = box19929_14_gram52_left := by decide +kernel

private def box19929_14_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_14_gram52_run0 0 0 0 10 (-39505741449888) true).map Grid.toRows)
private def box19929_14_gram52_right : Option (Grid 12) := box19929_14_gram52_rightRows.map Grid.ofRows
private theorem box19929_14_gram52_right_eq : splitChild? row19929Orientation.signs box19929_14_gram52_run0 0 0 0 10 (-39505741449888) true = box19929_14_gram52_right := by decide +kernel

private def box19929_14_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_14_gram52_left.bind (run row19929Orientation.signs 32 0x61a4a5b361a350a3a13064a8a387a5b3a873a8b0a387b0a3a873a8b0a387b0a370a3a873a8b0a387b0a3a873a8b0a387b0a3a873a8b0a387b0a3a873a387a873a8b0b0a3a387a8b0b0a3))).map Grid.toRows)
private def box19929_14_gram53_run0 : Option (Grid 12) := box19929_14_gram53_run0Rows.map Grid.ofRows
private theorem box19929_14_gram53_run0_eq : (box19929_14_gram52_left.bind (run row19929Orientation.signs 32 0x61a4a5b361a350a3a13064a8a387a5b3a873a8b0a387b0a3a873a8b0a387b0a370a3a873a8b0a387b0a3a873a8b0a387b0a3a873a8b0a387b0a3a873a387a873a8b0b0a3a387a8b0b0a3)) = box19929_14_gram53_run0 := by decide +kernel

private def box19929_14_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_14_gram53_run0.bind (run row19929Orientation.signs 5 0x61a4a5b361a350a3a130))).map Grid.toRows)
private def box19929_14_gram53_run32 : Option (Grid 12) := box19929_14_gram53_run32Rows.map Grid.ofRows
private theorem box19929_14_gram53_run32_eq : (box19929_14_gram53_run0.bind (run row19929Orientation.signs 5 0x61a4a5b361a350a3a130)) = box19929_14_gram53_run32 := by decide +kernel

private theorem box19929_14_gram53_run : box19929_14_gram52_left.bind (run row19929Orientation.signs 37 0x61a4a5b361a350a3a13064a8a387a5b3a873a8b0a387b0a3a873a8b0a387b0a370a3a873a8b0a387b0a3a873a8b0a387b0a3a873a8b0a387b0a3a873a387a873a8b0b0a3a387a8b0b0a3) = box19929_14_gram53_run32 :=
  run_from_eq row19929Orientation.signs 32 5 0x61a4a5b361a350a3a13064a8a387a5b3a873a8b0a387b0a3a873a8b0a387b0a370a3a873a8b0a387b0a3a873a8b0a387b0a3a873a8b0a387b0a3a873a387a873a8b0b0a3a387a8b0b0a3 box19929_14_gram53_run0_eq (box19929_14_gram53_run32_eq)

private def box19929_14_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_14_gram53_run32 0 0 0 7 (164701965963755) false).map Grid.toRows)
private def box19929_14_gram53_left : Option (Grid 12) := box19929_14_gram53_leftRows.map Grid.ofRows
private theorem box19929_14_gram53_left_eq : splitChild? row19929Orientation.signs box19929_14_gram53_run32 0 0 0 7 (164701965963755) false = box19929_14_gram53_left := by decide +kernel

private def box19929_14_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_14_gram53_run32 0 0 0 7 (164701965963755) true).map Grid.toRows)
private def box19929_14_gram53_right : Option (Grid 12) := box19929_14_gram53_rightRows.map Grid.ofRows
private theorem box19929_14_gram53_right_eq : splitChild? row19929Orientation.signs box19929_14_gram53_run32 0 0 0 7 (164701965963755) true = box19929_14_gram53_right := by decide +kernel

private def box19929_14_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_14_gram53_left.bind (run row19929Orientation.signs 32 0x9084906460a2a06290626081403164a092a08690a2608410431040a661a460a460b2b062906260816471435176a0618061a460a4a253605254a16481908160814081847192719071a53184a06180a870a130813072109174a5b3b0a350a3a983807372536052437140717531a37081707130))).map Grid.toRows)
private def box19929_14_gram54_run0 : Option (Grid 12) := box19929_14_gram54_run0Rows.map Grid.ofRows
private theorem box19929_14_gram54_run0_eq : (box19929_14_gram53_left.bind (run row19929Orientation.signs 32 0x9084906460a2a06290626081403164a092a08690a2608410431040a661a460a460b2b062906260816471435176a0618061a460a4a253605254a16481908160814081847192719071a53184a06180a870a130813072109174a5b3b0a350a3a983807372536052437140717531a37081707130)) = box19929_14_gram54_run0 := by decide +kernel

private def box19929_14_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_14_gram54_run0.bind (run row19929Orientation.signs 25 0x9084906460a2a06290626081403164a092a08690a2608410431040a661a460a460b2b062906260816471435176a0618061a4))).map Grid.toRows)
private def box19929_14_gram54_run32 : Option (Grid 12) := box19929_14_gram54_run32Rows.map Grid.ofRows
private theorem box19929_14_gram54_run32_eq : (box19929_14_gram54_run0.bind (run row19929Orientation.signs 25 0x9084906460a2a06290626081403164a092a08690a2608410431040a661a460a460b2b062906260816471435176a0618061a4)) = box19929_14_gram54_run32 := by decide +kernel

private theorem box19929_14_gram54_run : box19929_14_gram53_left.bind (run row19929Orientation.signs 57 0x9084906460a2a06290626081403164a092a08690a2608410431040a661a460a460b2b062906260816471435176a0618061a460a4a253605254a16481908160814081847192719071a53184a06180a870a130813072109174a5b3b0a350a3a983807372536052437140717531a37081707130) = box19929_14_gram54_run32 :=
  run_from_eq row19929Orientation.signs 32 25 0x9084906460a2a06290626081403164a092a08690a2608410431040a661a460a460b2b062906260816471435176a0618061a460a4a253605254a16481908160814081847192719071a53184a06180a870a130813072109174a5b3b0a350a3a983807372536052437140717531a37081707130 box19929_14_gram54_run0_eq (box19929_14_gram54_run32_eq)

def box19929_14_gram54 : Tree 12 := .close 57 0x9084906460a2a06290626081403164a092a08690a2608410431040a661a460a460b2b062906260816471435176a0618061a460a4a253605254a16481908160814081847192719071a53184a06180a870a130813072109174a5b3b0a350a3a983807372536052437140717531a37081707130
private theorem box19929_14_gram54_checked : box19929_14_gram54.checkToFrom row19929Orientation.signs (fun _ => false) box19929_14_gram53_left = true :=
  Tree.checkToFrom_close_eq box19929_14_gram54_run (by decide +kernel)

private def box19929_14_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_14_gram53_right.bind (run row19929Orientation.signs 32 0x609490849064807360a2a062906260818471403186a064a092a0a9806180a260713086108410431040a661a460a470a38073a25360b2b06264819081608140818471437186a043a06180a830a1308130a38761a460a49174a5b3b0a370a3a873807360524081847186a0a370a830a1308130713064a8907470a350a3807360526081a870a37081707130))).map Grid.toRows)
private def box19929_14_gram55_run0 : Option (Grid 12) := box19929_14_gram55_run0Rows.map Grid.ofRows
private theorem box19929_14_gram55_run0_eq : (box19929_14_gram53_right.bind (run row19929Orientation.signs 32 0x609490849064807360a2a062906260818471403186a064a092a0a9806180a260713086108410431040a661a460a470a38073a25360b2b06264819081608140818471437186a043a06180a830a1308130a38761a460a49174a5b3b0a370a3a873807360524081847186a0a370a830a1308130713064a8907470a350a3807360526081a870a37081707130)) = box19929_14_gram55_run0 := by decide +kernel

private def box19929_14_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_14_gram55_run0.bind (run row19929Orientation.signs 32 0x609490849064807360a2a062906260818471403186a064a092a0a9806180a260713086108410431040a661a460a470a38073a25360b2b06264819081608140818471437186a043a06180))).map Grid.toRows)
private def box19929_14_gram55_run32 : Option (Grid 12) := box19929_14_gram55_run32Rows.map Grid.ofRows
private theorem box19929_14_gram55_run32_eq : (box19929_14_gram55_run0.bind (run row19929Orientation.signs 32 0x609490849064807360a2a062906260818471403186a064a092a0a9806180a260713086108410431040a661a460a470a38073a25360b2b06264819081608140818471437186a043a06180)) = box19929_14_gram55_run32 := by decide +kernel

private def box19929_14_gram55_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_14_gram55_run32.bind (run row19929Orientation.signs 5 0x609490849064807360a2))).map Grid.toRows)
private def box19929_14_gram55_run64 : Option (Grid 12) := box19929_14_gram55_run64Rows.map Grid.ofRows
private theorem box19929_14_gram55_run64_eq : (box19929_14_gram55_run32.bind (run row19929Orientation.signs 5 0x609490849064807360a2)) = box19929_14_gram55_run64 := by decide +kernel

private theorem box19929_14_gram55_run : box19929_14_gram53_right.bind (run row19929Orientation.signs 69 0x609490849064807360a2a062906260818471403186a064a092a0a9806180a260713086108410431040a661a460a470a38073a25360b2b06264819081608140818471437186a043a06180a830a1308130a38761a460a49174a5b3b0a370a3a873807360524081847186a0a370a830a1308130713064a8907470a350a3807360526081a870a37081707130) = box19929_14_gram55_run64 :=
  run_from_eq row19929Orientation.signs 32 37 0x609490849064807360a2a062906260818471403186a064a092a0a9806180a260713086108410431040a661a460a470a38073a25360b2b06264819081608140818471437186a043a06180a830a1308130a38761a460a49174a5b3b0a370a3a873807360524081847186a0a370a830a1308130713064a8907470a350a3807360526081a870a37081707130 box19929_14_gram55_run0_eq (run_from_eq row19929Orientation.signs 32 5 0x609490849064807360a2a062906260818471403186a064a092a0a9806180a260713086108410431040a661a460a470a38073a25360b2b06264819081608140818471437186a043a06180 box19929_14_gram55_run32_eq (box19929_14_gram55_run64_eq))

def box19929_14_gram55 : Tree 12 := .close 69 0x609490849064807360a2a062906260818471403186a064a092a0a9806180a260713086108410431040a661a460a470a38073a25360b2b06264819081608140818471437186a043a06180a830a1308130a38761a460a49174a5b3b0a370a3a873807360524081847186a0a370a830a1308130713064a8907470a350a3807360526081a870a37081707130
private theorem box19929_14_gram55_checked : box19929_14_gram55.checkToFrom row19929Orientation.signs (fun _ => false) box19929_14_gram53_right = true :=
  Tree.checkToFrom_close_eq box19929_14_gram55_run (by decide +kernel)

def box19929_14_gram53 : Tree 12 := .split 37 0x61a4a5b361a350a3a13064a8a387a5b3a873a8b0a387b0a3a873a8b0a387b0a370a3a873a8b0a387b0a3a873a8b0a387b0a3a873a8b0a387b0a3a873a387a873a8b0b0a3a387a8b0b0a3 0 7 (164701965963755) box19929_14_gram54 box19929_14_gram55
private theorem box19929_14_gram53_checked : box19929_14_gram53.checkToFrom row19929Orientation.signs (fun _ => false) box19929_14_gram52_left = true :=
  Tree.checkToFrom_split_eq box19929_14_gram53_run box19929_14_gram53_left_eq box19929_14_gram53_right_eq box19929_14_gram54_checked box19929_14_gram55_checked

private def box19929_14_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_14_gram52_right.bind (run row19929Orientation.signs 13 0xa53153a0a130a5b3a351503153a0a130a5b3503153a0a37070a3))).map Grid.toRows)
private def box19929_14_gram56_run0 : Option (Grid 12) := box19929_14_gram56_run0Rows.map Grid.ofRows
private theorem box19929_14_gram56_run0_eq : (box19929_14_gram52_right.bind (run row19929Orientation.signs 13 0xa53153a0a130a5b3a351503153a0a130a5b3503153a0a37070a3)) = box19929_14_gram56_run0 := by decide +kernel

private theorem box19929_14_gram56_run : box19929_14_gram52_right.bind (run row19929Orientation.signs 13 0xa53153a0a130a5b3a351503153a0a130a5b3503153a0a37070a3) = box19929_14_gram56_run0 :=
  box19929_14_gram56_run0_eq

def box19929_14_gram56 : Tree 12 := .close 13 0xa53153a0a130a5b3a351503153a0a130a5b3503153a0a37070a3
private theorem box19929_14_gram56_checked : box19929_14_gram56.checkToFrom row19929Orientation.signs (fun _ => false) box19929_14_gram52_right = true :=
  Tree.checkToFrom_close_eq box19929_14_gram56_run (by decide +kernel)

def box19929_14_gram52 : Tree 12 := .split 2 0x90878073 0 10 (-39505741449888) box19929_14_gram53 box19929_14_gram56
private theorem box19929_14_gram52_checked : box19929_14_gram52.checkToFrom row19929Orientation.signs (fun _ => false) box19929_14_gram48_right = true :=
  Tree.checkToFrom_split_eq box19929_14_gram52_run box19929_14_gram52_left_eq box19929_14_gram52_right_eq box19929_14_gram53_checked box19929_14_gram56_checked

def box19929_14_gram48 : Tree 12 := .split 0 0x0 0 7 (146079844787291) box19929_14_gram49 box19929_14_gram52
private theorem box19929_14_gram48_checked : box19929_14_gram48.checkToFrom row19929Orientation.signs (fun _ => false) box19929_14_gram47_left = true :=
  Tree.checkToFrom_split_eq box19929_14_gram48_run box19929_14_gram48_left_eq box19929_14_gram48_right_eq box19929_14_gram49_checked box19929_14_gram52_checked

private def box19929_14_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_14_gram47_right.bind (run row19929Orientation.signs 32 0xb065b0a460a4b65360b2b062a0626532b432643253214321502163a032a02130321042a660a4a2b3b253215363b24271532132a06480a230213072104210321060a4a2b38073b253215360a232a06480a230723021303210a2b3b0a370a3b253215360a284a043a032a0a230))).map Grid.toRows)
private def box19929_14_gram57_run0 : Option (Grid 12) := box19929_14_gram57_run0Rows.map Grid.ofRows
private theorem box19929_14_gram57_run0_eq : (box19929_14_gram47_right.bind (run row19929Orientation.signs 32 0xb065b0a460a4b65360b2b062a0626532b432643253214321502163a032a02130321042a660a4a2b3b253215363b24271532132a06480a230213072104210321060a4a2b38073b253215360a232a06480a230723021303210a2b3b0a370a3b253215360a284a043a032a0a230)) = box19929_14_gram57_run0 := by decide +kernel

private def box19929_14_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_14_gram57_run0.bind (run row19929Orientation.signs 22 0xb065b0a460a4b65360b2b062a0626532b432643253214321502163a032a02130321042a660a4a2b3b2532153))).map Grid.toRows)
private def box19929_14_gram57_run32 : Option (Grid 12) := box19929_14_gram57_run32Rows.map Grid.ofRows
private theorem box19929_14_gram57_run32_eq : (box19929_14_gram57_run0.bind (run row19929Orientation.signs 22 0xb065b0a460a4b65360b2b062a0626532b432643253214321502163a032a02130321042a660a4a2b3b2532153)) = box19929_14_gram57_run32 := by decide +kernel

private theorem box19929_14_gram57_run : box19929_14_gram47_right.bind (run row19929Orientation.signs 54 0xb065b0a460a4b65360b2b062a0626532b432643253214321502163a032a02130321042a660a4a2b3b253215363b24271532132a06480a230213072104210321060a4a2b38073b253215360a232a06480a230723021303210a2b3b0a370a3b253215360a284a043a032a0a230) = box19929_14_gram57_run32 :=
  run_from_eq row19929Orientation.signs 32 22 0xb065b0a460a4b65360b2b062a0626532b432643253214321502163a032a02130321042a660a4a2b3b253215363b24271532132a06480a230213072104210321060a4a2b38073b253215360a232a06480a230723021303210a2b3b0a370a3b253215360a284a043a032a0a230 box19929_14_gram57_run0_eq (box19929_14_gram57_run32_eq)

def box19929_14_gram57 : Tree 12 := .close 54 0xb065b0a460a4b65360b2b062a0626532b432643253214321502163a032a02130321042a660a4a2b3b253215363b24271532132a06480a230213072104210321060a4a2b38073b253215360a232a06480a230723021303210a2b3b0a370a3b253215360a284a043a032a0a230
private theorem box19929_14_gram57_checked : box19929_14_gram57.checkToFrom row19929Orientation.signs (fun _ => false) box19929_14_gram47_right = true :=
  Tree.checkToFrom_close_eq box19929_14_gram57_run (by decide +kernel)

def box19929_14_gram47 : Tree 12 := .split 1 0x8073 0 10 (-20635605304141) box19929_14_gram48 box19929_14_gram57
private theorem box19929_14_gram47_checked : box19929_14_gram47.checkToFrom row19929Orientation.signs (fun _ => false) box19929_14_gram45_right = true :=
  Tree.checkToFrom_split_eq box19929_14_gram47_run box19929_14_gram47_left_eq box19929_14_gram47_right_eq box19929_14_gram48_checked box19929_14_gram57_checked

def box19929_14_gram45 : Tree 12 := .split 4 0xa387a2b370a3a873 0 7 (108637857717158) box19929_14_gram46 box19929_14_gram47
private theorem box19929_14_gram45_checked : box19929_14_gram45.checkToFrom row19929Orientation.signs (fun _ => false) box19929_14_gram44_left = true :=
  Tree.checkToFrom_split_eq box19929_14_gram45_run box19929_14_gram45_left_eq box19929_14_gram45_right_eq box19929_14_gram46_checked box19929_14_gram47_checked

private def box19929_14_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_14_gram44_right.bind (run row19929Orientation.signs 16 0xb0a4b052b432a0323251432143a02130321042a6a2b3b2a3b253215332a0a230))).map Grid.toRows)
private def box19929_14_gram58_run0 : Option (Grid 12) := box19929_14_gram58_run0Rows.map Grid.ofRows
private theorem box19929_14_gram58_run0_eq : (box19929_14_gram44_right.bind (run row19929Orientation.signs 16 0xb0a4b052b432a0323251432143a02130321042a6a2b3b2a3b253215332a0a230)) = box19929_14_gram58_run0 := by decide +kernel

private theorem box19929_14_gram58_run : box19929_14_gram44_right.bind (run row19929Orientation.signs 16 0xb0a4b052b432a0323251432143a02130321042a6a2b3b2a3b253215332a0a230) = box19929_14_gram58_run0 :=
  box19929_14_gram58_run0_eq

def box19929_14_gram58 : Tree 12 := .close 16 0xb0a4b052b432a0323251432143a02130321042a6a2b3b2a3b253215332a0a230
private theorem box19929_14_gram58_checked : box19929_14_gram58.checkToFrom row19929Orientation.signs (fun _ => false) box19929_14_gram44_right = true :=
  Tree.checkToFrom_close_eq box19929_14_gram58_run (by decide +kernel)

def box19929_14_gram44 : Tree 12 := .split 37 0xa051a153a5b3a387a8b3a2b3a873a387a8b3a87364a8a387a8b3a8735021a387a8b3a873b253213042103210a387a8b3a873215365b263b221303210a387a8b3a87321532130a387a8b3 0 10 (17104666987353) box19929_14_gram45 box19929_14_gram58
theorem box19929_14_gram44_checked : box19929_14_gram44.checkToFrom row19929Orientation.signs (fun _ => false) box19929_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box19929_14_gram44_run box19929_14_gram44_left_eq box19929_14_gram44_right_eq box19929_14_gram45_checked box19929_14_gram58_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
