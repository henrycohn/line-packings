module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19929Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19929Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 19929 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box19929_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row19929Pattern row19929Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box19929_5_start : Option (Grid 12) := box19929_5_startRows.map Grid.ofRows
private theorem box19929_5_start_eq : (some (angleStart row19929Pattern row19929Cuts (206004498580110, 206373934487043))) = box19929_5_start := by decide +kernel

private def box19929_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_5_start.bind (run row19929Orientation.signs 32 0xa387a8b3a5b3a873b253a153215360b2b132b051a05150213210a387a8b3a5b3a873b253a1532153b13221303210a387a8b3a5b3a873b253215321303210a387a8b3a873215321303210a387a8b3a873215321303210a387a8b3a873215321303210a387a8b3a873215321303210a387a8b3603221303210a387a8b3a873215363b221303210a387a8b3a873b253215390412130321086b963b8a387b2659174a8b3b08321533251753121303210))).map Grid.toRows)
private def box19929_5_gram0_run0 : Option (Grid 12) := box19929_5_gram0_run0Rows.map Grid.ofRows
private theorem box19929_5_gram0_run0_eq : (box19929_5_start.bind (run row19929Orientation.signs 32 0xa387a8b3a5b3a873b253a153215360b2b132b051a05150213210a387a8b3a5b3a873b253a1532153b13221303210a387a8b3a5b3a873b253215321303210a387a8b3a873215321303210a387a8b3a873215321303210a387a8b3a873215321303210a387a8b3a873215321303210a387a8b3603221303210a387a8b3a873215363b221303210a387a8b3a873b253215390412130321086b963b8a387b2659174a8b3b08321533251753121303210)) = box19929_5_gram0_run0 := by decide +kernel

private def box19929_5_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_5_gram0_run0.bind (run row19929Orientation.signs 32 0xa387a8b3a5b3a873b253a153215360b2b132b051a05150213210a387a8b3a5b3a873b253a1532153b13221303210a387a8b3a5b3a873b253215321303210a387a8b3a873215321303210a387a8b3a873215321303210a387a8b3a873215321303210a387a8b3a873215321303210))).map Grid.toRows)
private def box19929_5_gram0_run32 : Option (Grid 12) := box19929_5_gram0_run32Rows.map Grid.ofRows
private theorem box19929_5_gram0_run32_eq : (box19929_5_gram0_run0.bind (run row19929Orientation.signs 32 0xa387a8b3a5b3a873b253a153215360b2b132b051a05150213210a387a8b3a5b3a873b253a1532153b13221303210a387a8b3a5b3a873b253215321303210a387a8b3a873215321303210a387a8b3a873215321303210a387a8b3a873215321303210a387a8b3a873215321303210)) = box19929_5_gram0_run32 := by decide +kernel

private def box19929_5_gram0_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_5_gram0_run32.bind (run row19929Orientation.signs 23 0xa387a8b3a5b3a873b253a153215360b2b132b051a05150213210a387a8b3a5b3a873b253a1532153b13221303210))).map Grid.toRows)
private def box19929_5_gram0_run64 : Option (Grid 12) := box19929_5_gram0_run64Rows.map Grid.ofRows
private theorem box19929_5_gram0_run64_eq : (box19929_5_gram0_run32.bind (run row19929Orientation.signs 23 0xa387a8b3a5b3a873b253a153215360b2b132b051a05150213210a387a8b3a5b3a873b253a1532153b13221303210)) = box19929_5_gram0_run64 := by decide +kernel

private theorem box19929_5_gram0_run : box19929_5_start.bind (run row19929Orientation.signs 87 0xa387a8b3a5b3a873b253a153215360b2b132b051a05150213210a387a8b3a5b3a873b253a1532153b13221303210a387a8b3a5b3a873b253215321303210a387a8b3a873215321303210a387a8b3a873215321303210a387a8b3a873215321303210a387a8b3a873215321303210a387a8b3603221303210a387a8b3a873215363b221303210a387a8b3a873b253215390412130321086b963b8a387b2659174a8b3b08321533251753121303210) = box19929_5_gram0_run64 :=
  run_from_eq row19929Orientation.signs 32 55 0xa387a8b3a5b3a873b253a153215360b2b132b051a05150213210a387a8b3a5b3a873b253a1532153b13221303210a387a8b3a5b3a873b253215321303210a387a8b3a873215321303210a387a8b3a873215321303210a387a8b3a873215321303210a387a8b3a873215321303210a387a8b3603221303210a387a8b3a873215363b221303210a387a8b3a873b253215390412130321086b963b8a387b2659174a8b3b08321533251753121303210 box19929_5_gram0_run0_eq (run_from_eq row19929Orientation.signs 32 23 0xa387a8b3a5b3a873b253a153215360b2b132b051a05150213210a387a8b3a5b3a873b253a1532153b13221303210a387a8b3a5b3a873b253215321303210a387a8b3a873215321303210a387a8b3a873215321303210a387a8b3a873215321303210a387a8b3a873215321303210 box19929_5_gram0_run32_eq (box19929_5_gram0_run64_eq))

private def box19929_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_5_gram0_run64 0 0 0 10 (-76412694136285) false).map Grid.toRows)
private def box19929_5_gram0_left : Option (Grid 12) := box19929_5_gram0_leftRows.map Grid.ofRows
private theorem box19929_5_gram0_left_eq : splitChild? row19929Orientation.signs box19929_5_gram0_run64 0 0 0 10 (-76412694136285) false = box19929_5_gram0_left := by decide +kernel

private def box19929_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_5_gram0_run64 0 0 0 10 (-76412694136285) true).map Grid.toRows)
private def box19929_5_gram0_right : Option (Grid 12) := box19929_5_gram0_rightRows.map Grid.ofRows
private theorem box19929_5_gram0_right_eq : splitChild? row19929Orientation.signs box19929_5_gram0_run64 0 0 0 10 (-76412694136285) true = box19929_5_gram0_right := by decide +kernel

private def box19929_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_5_gram0_left.bind (run row19929Orientation.signs 3 0x72a6a2b370a3))).map Grid.toRows)
private def box19929_5_gram1_run0 : Option (Grid 12) := box19929_5_gram1_run0Rows.map Grid.ofRows
private theorem box19929_5_gram1_run0_eq : (box19929_5_gram0_left.bind (run row19929Orientation.signs 3 0x72a6a2b370a3)) = box19929_5_gram1_run0 := by decide +kernel

private theorem box19929_5_gram1_run : box19929_5_gram0_left.bind (run row19929Orientation.signs 3 0x72a6a2b370a3) = box19929_5_gram1_run0 :=
  box19929_5_gram1_run0_eq

private def box19929_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_5_gram1_run0 0 0 0 7 (137146421463685) false).map Grid.toRows)
private def box19929_5_gram1_left : Option (Grid 12) := box19929_5_gram1_leftRows.map Grid.ofRows
private theorem box19929_5_gram1_left_eq : splitChild? row19929Orientation.signs box19929_5_gram1_run0 0 0 0 7 (137146421463685) false = box19929_5_gram1_left := by decide +kernel

private def box19929_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_5_gram1_run0 0 0 0 7 (137146421463685) true).map Grid.toRows)
private def box19929_5_gram1_right : Option (Grid 12) := box19929_5_gram1_rightRows.map Grid.ofRows
private theorem box19929_5_gram1_right_eq : splitChild? row19929Orientation.signs box19929_5_gram1_run0 0 0 0 7 (137146421463685) true = box19929_5_gram1_right := by decide +kernel

private def box19929_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_5_gram1_left.bind (run row19929Orientation.signs 10 0x30a7a387a087a8b0a870b087a0738073b7327230))).map Grid.toRows)
private def box19929_5_gram2_run0 : Option (Grid 12) := box19929_5_gram2_run0Rows.map Grid.ofRows
private theorem box19929_5_gram2_run0_eq : (box19929_5_gram1_left.bind (run row19929Orientation.signs 10 0x30a7a387a087a8b0a870b087a0738073b7327230)) = box19929_5_gram2_run0 := by decide +kernel

private theorem box19929_5_gram2_run : box19929_5_gram1_left.bind (run row19929Orientation.signs 10 0x30a7a387a087a8b0a870b087a0738073b7327230) = box19929_5_gram2_run0 :=
  box19929_5_gram2_run0_eq

def box19929_5_gram2 : Tree 12 := .close 10 0x30a7a387a087a8b0a870b087a0738073b7327230
private theorem box19929_5_gram2_checked : box19929_5_gram2.checkToFrom row19929Orientation.signs (fun _ => false) box19929_5_gram1_left = true :=
  Tree.checkToFrom_close_eq box19929_5_gram2_run (by decide +kernel)

private def box19929_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_5_gram1_right.bind (run row19929Orientation.signs 2 0x64806120))).map Grid.toRows)
private def box19929_5_gram3_run0 : Option (Grid 12) := box19929_5_gram3_run0Rows.map Grid.ofRows
private theorem box19929_5_gram3_run0_eq : (box19929_5_gram1_right.bind (run row19929Orientation.signs 2 0x64806120)) = box19929_5_gram3_run0 := by decide +kernel

private theorem box19929_5_gram3_run : box19929_5_gram1_right.bind (run row19929Orientation.signs 2 0x64806120) = box19929_5_gram3_run0 :=
  box19929_5_gram3_run0_eq

private def box19929_5_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_5_gram3_run0 0 0 0 10 (-141393314311664) false).map Grid.toRows)
private def box19929_5_gram3_left : Option (Grid 12) := box19929_5_gram3_leftRows.map Grid.ofRows
private theorem box19929_5_gram3_left_eq : splitChild? row19929Orientation.signs box19929_5_gram3_run0 0 0 0 10 (-141393314311664) false = box19929_5_gram3_left := by decide +kernel

private def box19929_5_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_5_gram3_run0 0 0 0 10 (-141393314311664) true).map Grid.toRows)
private def box19929_5_gram3_right : Option (Grid 12) := box19929_5_gram3_rightRows.map Grid.ofRows
private theorem box19929_5_gram3_right_eq : splitChild? row19929Orientation.signs box19929_5_gram3_run0 0 0 0 10 (-141393314311664) true = box19929_5_gram3_right := by decide +kernel

private def box19929_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_5_gram3_left.bind (run row19929Orientation.signs 16 0x91729132713272917231932121303210219792a672a6725375a1a971a180a230))).map Grid.toRows)
private def box19929_5_gram4_run0 : Option (Grid 12) := box19929_5_gram4_run0Rows.map Grid.ofRows
private theorem box19929_5_gram4_run0_eq : (box19929_5_gram3_left.bind (run row19929Orientation.signs 16 0x91729132713272917231932121303210219792a672a6725375a1a971a180a230)) = box19929_5_gram4_run0 := by decide +kernel

private theorem box19929_5_gram4_run : box19929_5_gram3_left.bind (run row19929Orientation.signs 16 0x91729132713272917231932121303210219792a672a6725375a1a971a180a230) = box19929_5_gram4_run0 :=
  box19929_5_gram4_run0_eq

def box19929_5_gram4 : Tree 12 := .close 16 0x91729132713272917231932121303210219792a672a6725375a1a971a180a230
private theorem box19929_5_gram4_checked : box19929_5_gram4.checkToFrom row19929Orientation.signs (fun _ => false) box19929_5_gram3_left = true :=
  Tree.checkToFrom_close_eq box19929_5_gram4_run (by decide +kernel)

private theorem box19929_5_gram5_run : box19929_5_gram3_right.bind (run row19929Orientation.signs 0 0x0) = box19929_5_gram3_right :=
  run_from_zero row19929Orientation.signs 0 box19929_5_gram3_right

private def box19929_5_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_5_gram3_right 0 0 0 7 (171760177975364) false).map Grid.toRows)
private def box19929_5_gram5_left : Option (Grid 12) := box19929_5_gram5_leftRows.map Grid.ofRows
private theorem box19929_5_gram5_left_eq : splitChild? row19929Orientation.signs box19929_5_gram3_right 0 0 0 7 (171760177975364) false = box19929_5_gram5_left := by decide +kernel

private def box19929_5_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_5_gram3_right 0 0 0 7 (171760177975364) true).map Grid.toRows)
private def box19929_5_gram5_right : Option (Grid 12) := box19929_5_gram5_rightRows.map Grid.ofRows
private theorem box19929_5_gram5_right_eq : splitChild? row19929Orientation.signs box19929_5_gram3_right 0 0 0 7 (171760177975364) true = box19929_5_gram5_right := by decide +kernel

private def box19929_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_5_gram5_left.bind (run row19929Orientation.signs 26 0x7410719640966094617460b2b0629062647176a0618060a7a08760b276919271a8b061808170619491749074b083807372307130))).map Grid.toRows)
private def box19929_5_gram6_run0 : Option (Grid 12) := box19929_5_gram6_run0Rows.map Grid.ofRows
private theorem box19929_5_gram6_run0_eq : (box19929_5_gram5_left.bind (run row19929Orientation.signs 26 0x7410719640966094617460b2b0629062647176a0618060a7a08760b276919271a8b061808170619491749074b083807372307130)) = box19929_5_gram6_run0 := by decide +kernel

private theorem box19929_5_gram6_run : box19929_5_gram5_left.bind (run row19929Orientation.signs 26 0x7410719640966094617460b2b0629062647176a0618060a7a08760b276919271a8b061808170619491749074b083807372307130) = box19929_5_gram6_run0 :=
  box19929_5_gram6_run0_eq

def box19929_5_gram6 : Tree 12 := .close 26 0x7410719640966094617460b2b0629062647176a0618060a7a08760b276919271a8b061808170619491749074b083807372307130
private theorem box19929_5_gram6_checked : box19929_5_gram6.checkToFrom row19929Orientation.signs (fun _ => false) box19929_5_gram5_left = true :=
  Tree.checkToFrom_close_eq box19929_5_gram6_run (by decide +kernel)

private def box19929_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_5_gram5_right.bind (run row19929Orientation.signs 32 0x214021304210321042a621a6409661a4a1946094a964a164916490624281849064906180a260609460b2b062906292816081423164806180821082b642a661a486916481438190818471a18061808130a1879087619491748173807381707130))).map Grid.toRows)
private def box19929_5_gram7_run0 : Option (Grid 12) := box19929_5_gram7_run0Rows.map Grid.ofRows
private theorem box19929_5_gram7_run0_eq : (box19929_5_gram5_right.bind (run row19929Orientation.signs 32 0x214021304210321042a621a6409661a4a1946094a964a164916490624281849064906180a260609460b2b062906292816081423164806180821082b642a661a486916481438190818471a18061808130a1879087619491748173807381707130)) = box19929_5_gram7_run0 := by decide +kernel

private def box19929_5_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_5_gram7_run0.bind (run row19929Orientation.signs 16 0x214021304210321042a621a6409661a4a1946094a964a1649164906242818490))).map Grid.toRows)
private def box19929_5_gram7_run32 : Option (Grid 12) := box19929_5_gram7_run32Rows.map Grid.ofRows
private theorem box19929_5_gram7_run32_eq : (box19929_5_gram7_run0.bind (run row19929Orientation.signs 16 0x214021304210321042a621a6409661a4a1946094a964a1649164906242818490)) = box19929_5_gram7_run32 := by decide +kernel

private theorem box19929_5_gram7_run : box19929_5_gram5_right.bind (run row19929Orientation.signs 48 0x214021304210321042a621a6409661a4a1946094a964a164916490624281849064906180a260609460b2b062906292816081423164806180821082b642a661a486916481438190818471a18061808130a1879087619491748173807381707130) = box19929_5_gram7_run32 :=
  run_from_eq row19929Orientation.signs 32 16 0x214021304210321042a621a6409661a4a1946094a964a164916490624281849064906180a260609460b2b062906292816081423164806180821082b642a661a486916481438190818471a18061808130a1879087619491748173807381707130 box19929_5_gram7_run0_eq (box19929_5_gram7_run32_eq)

def box19929_5_gram7 : Tree 12 := .close 48 0x214021304210321042a621a6409661a4a1946094a964a164916490624281849064906180a260609460b2b062906292816081423164806180821082b642a661a486916481438190818471a18061808130a1879087619491748173807381707130
private theorem box19929_5_gram7_checked : box19929_5_gram7.checkToFrom row19929Orientation.signs (fun _ => false) box19929_5_gram5_right = true :=
  Tree.checkToFrom_close_eq box19929_5_gram7_run (by decide +kernel)

def box19929_5_gram5 : Tree 12 := .split 0 0x0 0 7 (171760177975364) box19929_5_gram6 box19929_5_gram7
private theorem box19929_5_gram5_checked : box19929_5_gram5.checkToFrom row19929Orientation.signs (fun _ => false) box19929_5_gram3_right = true :=
  Tree.checkToFrom_split_eq box19929_5_gram5_run box19929_5_gram5_left_eq box19929_5_gram5_right_eq box19929_5_gram6_checked box19929_5_gram7_checked

def box19929_5_gram3 : Tree 12 := .split 2 0x64806120 0 10 (-141393314311664) box19929_5_gram4 box19929_5_gram5
private theorem box19929_5_gram3_checked : box19929_5_gram3.checkToFrom row19929Orientation.signs (fun _ => false) box19929_5_gram1_right = true :=
  Tree.checkToFrom_split_eq box19929_5_gram3_run box19929_5_gram3_left_eq box19929_5_gram3_right_eq box19929_5_gram4_checked box19929_5_gram5_checked

def box19929_5_gram1 : Tree 12 := .split 3 0x72a6a2b370a3 0 7 (137146421463685) box19929_5_gram2 box19929_5_gram3
private theorem box19929_5_gram1_checked : box19929_5_gram1.checkToFrom row19929Orientation.signs (fun _ => false) box19929_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box19929_5_gram1_run box19929_5_gram1_left_eq box19929_5_gram1_right_eq box19929_5_gram2_checked box19929_5_gram3_checked

private def box19929_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_5_gram0_right.bind (run row19929Orientation.signs 32 0x40a660a460b2b062a062648060a4a2b3b0a3b25360b2a062b05184a064803210a38760a4a8b3a2b3a873b253215360b2b132b051a05184a06480a13021303210))).map Grid.toRows)
private def box19929_5_gram8_run0 : Option (Grid 12) := box19929_5_gram8_run0Rows.map Grid.ofRows
private theorem box19929_5_gram8_run0_eq : (box19929_5_gram0_right.bind (run row19929Orientation.signs 32 0x40a660a460b2b062a062648060a4a2b3b0a3b25360b2a062b05184a064803210a38760a4a8b3a2b3a873b253215360b2b132b051a05184a06480a13021303210)) = box19929_5_gram8_run0 := by decide +kernel

private theorem box19929_5_gram8_run : box19929_5_gram0_right.bind (run row19929Orientation.signs 32 0x40a660a460b2b062a062648060a4a2b3b0a3b25360b2a062b05184a064803210a38760a4a8b3a2b3a873b253215360b2b132b051a05184a06480a13021303210) = box19929_5_gram8_run0 :=
  box19929_5_gram8_run0_eq

def box19929_5_gram8 : Tree 12 := .close 32 0x40a660a460b2b062a062648060a4a2b3b0a3b25360b2a062b05184a064803210a38760a4a8b3a2b3a873b253215360b2b132b051a05184a06480a13021303210
private theorem box19929_5_gram8_checked : box19929_5_gram8.checkToFrom row19929Orientation.signs (fun _ => false) box19929_5_gram0_right = true :=
  Tree.checkToFrom_close_eq box19929_5_gram8_run (by decide +kernel)

def box19929_5_gram0 : Tree 12 := .split 87 0xa387a8b3a5b3a873b253a153215360b2b132b051a05150213210a387a8b3a5b3a873b253a1532153b13221303210a387a8b3a5b3a873b253215321303210a387a8b3a873215321303210a387a8b3a873215321303210a387a8b3a873215321303210a387a8b3a873215321303210a387a8b3603221303210a387a8b3a873215363b221303210a387a8b3a873b253215390412130321086b963b8a387b2659174a8b3b08321533251753121303210 0 10 (-76412694136285) box19929_5_gram1 box19929_5_gram8
private theorem box19929_5_gram0_checked : box19929_5_gram0.checkToFrom row19929Orientation.signs (fun _ => false) box19929_5_start = true :=
  Tree.checkToFrom_split_eq box19929_5_gram0_run box19929_5_gram0_left_eq box19929_5_gram0_right_eq box19929_5_gram1_checked box19929_5_gram8_checked

def box19929_5 : CoherenceTree 12 := .box box19929_5_gram0

theorem box19929_5_checked : box19929_5.withAngles row19929Pattern row19929Orientation.signs row19929Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row19929Pattern) (s := row19929Orientation.signs) (cuts := row19929Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box19929_5_gram0)
    box19929_5_start_eq box19929_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
