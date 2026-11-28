module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19929Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19929Box11.Bounds

/-! # Gram checks for row 19929 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19929_11_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_11_gram0_right.bind (run row19929Orientation.signs 32 0xa387a8b3a873a387a8b3a873a38770a3a873a387a8b3a8736032a387a8b3a87363b2213042103210a387a8b3a873b253215321303210a387a8b3a8732153b132502121303210a387a8b3a873215321303210a387a8b3a873215321303210a387a8b321532130))).map Grid.toRows)
private def box19929_11_gram24_run0 : Option (Grid 12) := box19929_11_gram24_run0Rows.map Grid.ofRows
private theorem box19929_11_gram24_run0_eq : (box19929_11_gram0_right.bind (run row19929Orientation.signs 32 0xa387a8b3a873a387a8b3a873a38770a3a873a387a8b3a8736032a387a8b3a87363b2213042103210a387a8b3a873b253215321303210a387a8b3a8732153b132502121303210a387a8b3a873215321303210a387a8b3a873215321303210a387a8b321532130)) = box19929_11_gram24_run0 := by decide +kernel

private def box19929_11_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_11_gram24_run0.bind (run row19929Orientation.signs 19 0xa387a8b3a873a387a8b3a873a38770a3a873a387a8b3a8736032a387a8b3a87363b221304210))).map Grid.toRows)
private def box19929_11_gram24_run32 : Option (Grid 12) := box19929_11_gram24_run32Rows.map Grid.ofRows
private theorem box19929_11_gram24_run32_eq : (box19929_11_gram24_run0.bind (run row19929Orientation.signs 19 0xa387a8b3a873a387a8b3a873a38770a3a873a387a8b3a8736032a387a8b3a87363b221304210)) = box19929_11_gram24_run32 := by decide +kernel

private theorem box19929_11_gram24_run : box19929_11_gram0_right.bind (run row19929Orientation.signs 51 0xa387a8b3a873a387a8b3a873a38770a3a873a387a8b3a8736032a387a8b3a87363b2213042103210a387a8b3a873b253215321303210a387a8b3a8732153b132502121303210a387a8b3a873215321303210a387a8b3a873215321303210a387a8b321532130) = box19929_11_gram24_run32 :=
  run_from_eq row19929Orientation.signs 32 19 0xa387a8b3a873a387a8b3a873a38770a3a873a387a8b3a8736032a387a8b3a87363b2213042103210a387a8b3a873b253215321303210a387a8b3a8732153b132502121303210a387a8b3a873215321303210a387a8b3a873215321303210a387a8b321532130 box19929_11_gram24_run0_eq (box19929_11_gram24_run32_eq)

private def box19929_11_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_11_gram24_run32 0 0 0 7 (109654168587758) false).map Grid.toRows)
private def box19929_11_gram24_left : Option (Grid 12) := box19929_11_gram24_leftRows.map Grid.ofRows
private theorem box19929_11_gram24_left_eq : splitChild? row19929Orientation.signs box19929_11_gram24_run32 0 0 0 7 (109654168587758) false = box19929_11_gram24_left := by decide +kernel

private def box19929_11_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_11_gram24_run32 0 0 0 7 (109654168587758) true).map Grid.toRows)
private def box19929_11_gram24_right : Option (Grid 12) := box19929_11_gram24_rightRows.map Grid.ofRows
private theorem box19929_11_gram24_right_eq : splitChild? row19929Orientation.signs box19929_11_gram24_run32 0 0 0 7 (109654168587758) true = box19929_11_gram24_right := by decide +kernel

private def box19929_11_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_11_gram24_left.bind (run row19929Orientation.signs 25 0xb08760b2b051b740b187b087b051b740b187b051b740b187b051a051a153b732b487b187a08772a6a5b3a2b3847081707230))).map Grid.toRows)
private def box19929_11_gram25_run0 : Option (Grid 12) := box19929_11_gram25_run0Rows.map Grid.ofRows
private theorem box19929_11_gram25_run0_eq : (box19929_11_gram24_left.bind (run row19929Orientation.signs 25 0xb08760b2b051b740b187b087b051b740b187b051b740b187b051a051a153b732b487b187a08772a6a5b3a2b3847081707230)) = box19929_11_gram25_run0 := by decide +kernel

private theorem box19929_11_gram25_run : box19929_11_gram24_left.bind (run row19929Orientation.signs 25 0xb08760b2b051b740b187b087b051b740b187b051b740b187b051a051a153b732b487b187a08772a6a5b3a2b3847081707230) = box19929_11_gram25_run0 :=
  box19929_11_gram25_run0_eq

private def box19929_11_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_11_gram25_run0 0 0 0 10 (19359301809159) false).map Grid.toRows)
private def box19929_11_gram25_left : Option (Grid 12) := box19929_11_gram25_leftRows.map Grid.ofRows
private theorem box19929_11_gram25_left_eq : splitChild? row19929Orientation.signs box19929_11_gram25_run0 0 0 0 10 (19359301809159) false = box19929_11_gram25_left := by decide +kernel

private def box19929_11_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_11_gram25_run0 0 0 0 10 (19359301809159) true).map Grid.toRows)
private def box19929_11_gram25_right : Option (Grid 12) := box19929_11_gram25_rightRows.map Grid.ofRows
private theorem box19929_11_gram25_right_eq : splitChild? row19929Orientation.signs box19929_11_gram25_run0 0 0 0 10 (19359301809159) true = box19929_11_gram25_right := by decide +kernel

private def box19929_11_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_11_gram25_left.bind (run row19929Orientation.signs 8 0x60a460b2b062a06260a4b0a364b0b4a0))).map Grid.toRows)
private def box19929_11_gram26_run0 : Option (Grid 12) := box19929_11_gram26_run0Rows.map Grid.ofRows
private theorem box19929_11_gram26_run0_eq : (box19929_11_gram25_left.bind (run row19929Orientation.signs 8 0x60a460b2b062a06260a4b0a364b0b4a0)) = box19929_11_gram26_run0 := by decide +kernel

private theorem box19929_11_gram26_run : box19929_11_gram25_left.bind (run row19929Orientation.signs 8 0x60a460b2b062a06260a4b0a364b0b4a0) = box19929_11_gram26_run0 :=
  box19929_11_gram26_run0_eq

def box19929_11_gram26 : Tree 12 := .close 8 0x60a460b2b062a06260a4b0a364b0b4a0
private theorem box19929_11_gram26_checked : box19929_11_gram26.checkToFrom row19929Orientation.signs (fun _ => false) box19929_11_gram25_left = true :=
  Tree.checkToFrom_close_eq box19929_11_gram26_run (by decide +kernel)

private def box19929_11_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_11_gram25_right.bind (run row19929Orientation.signs 11 0x42a664b3a2b342b3b253b4a063a043a032a0a230a320))).map Grid.toRows)
private def box19929_11_gram27_run0 : Option (Grid 12) := box19929_11_gram27_run0Rows.map Grid.ofRows
private theorem box19929_11_gram27_run0_eq : (box19929_11_gram25_right.bind (run row19929Orientation.signs 11 0x42a664b3a2b342b3b253b4a063a043a032a0a230a320)) = box19929_11_gram27_run0 := by decide +kernel

private theorem box19929_11_gram27_run : box19929_11_gram25_right.bind (run row19929Orientation.signs 11 0x42a664b3a2b342b3b253b4a063a043a032a0a230a320) = box19929_11_gram27_run0 :=
  box19929_11_gram27_run0_eq

def box19929_11_gram27 : Tree 12 := .close 11 0x42a664b3a2b342b3b253b4a063a043a032a0a230a320
private theorem box19929_11_gram27_checked : box19929_11_gram27.checkToFrom row19929Orientation.signs (fun _ => false) box19929_11_gram25_right = true :=
  Tree.checkToFrom_close_eq box19929_11_gram27_run (by decide +kernel)

def box19929_11_gram25 : Tree 12 := .split 25 0xb08760b2b051b740b187b087b051b740b187b051b740b187b051a051a153b732b487b187a08772a6a5b3a2b3847081707230 0 10 (19359301809159) box19929_11_gram26 box19929_11_gram27
private theorem box19929_11_gram25_checked : box19929_11_gram25.checkToFrom row19929Orientation.signs (fun _ => false) box19929_11_gram24_left = true :=
  Tree.checkToFrom_split_eq box19929_11_gram25_run box19929_11_gram25_left_eq box19929_11_gram25_right_eq box19929_11_gram26_checked box19929_11_gram27_checked

private def box19929_11_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_11_gram24_right.bind (run row19929Orientation.signs 12 0x6480a387a5b3a2b370a3a87384a0a387a8b3a873a0738073))).map Grid.toRows)
private def box19929_11_gram28_run0 : Option (Grid 12) := box19929_11_gram28_run0Rows.map Grid.ofRows
private theorem box19929_11_gram28_run0_eq : (box19929_11_gram24_right.bind (run row19929Orientation.signs 12 0x6480a387a5b3a2b370a3a87384a0a387a8b3a873a0738073)) = box19929_11_gram28_run0 := by decide +kernel

private theorem box19929_11_gram28_run : box19929_11_gram24_right.bind (run row19929Orientation.signs 12 0x6480a387a5b3a2b370a3a87384a0a387a8b3a873a0738073) = box19929_11_gram28_run0 :=
  box19929_11_gram28_run0_eq

private def box19929_11_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_11_gram28_run0 0 0 0 10 (-8919949925619) false).map Grid.toRows)
private def box19929_11_gram28_left : Option (Grid 12) := box19929_11_gram28_leftRows.map Grid.ofRows
private theorem box19929_11_gram28_left_eq : splitChild? row19929Orientation.signs box19929_11_gram28_run0 0 0 0 10 (-8919949925619) false = box19929_11_gram28_left := by decide +kernel

private def box19929_11_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_11_gram28_run0 0 0 0 10 (-8919949925619) true).map Grid.toRows)
private def box19929_11_gram28_right : Option (Grid 12) := box19929_11_gram28_rightRows.map Grid.ofRows
private theorem box19929_11_gram28_right_eq : splitChild? row19929Orientation.signs box19929_11_gram28_run0 0 0 0 10 (-8919949925619) true = box19929_11_gram28_right := by decide +kernel

private theorem box19929_11_gram29_run : box19929_11_gram28_left.bind (run row19929Orientation.signs 0 0x0) = box19929_11_gram28_left :=
  run_from_zero row19929Orientation.signs 0 box19929_11_gram28_left

private def box19929_11_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_11_gram28_left 0 0 0 7 (149154942905871) false).map Grid.toRows)
private def box19929_11_gram29_left : Option (Grid 12) := box19929_11_gram29_leftRows.map Grid.ofRows
private theorem box19929_11_gram29_left_eq : splitChild? row19929Orientation.signs box19929_11_gram28_left 0 0 0 7 (149154942905871) false = box19929_11_gram29_left := by decide +kernel

private def box19929_11_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_11_gram28_left 0 0 0 7 (149154942905871) true).map Grid.toRows)
private def box19929_11_gram29_right : Option (Grid 12) := box19929_11_gram29_rightRows.map Grid.ofRows
private theorem box19929_11_gram29_right_eq : splitChild? row19929Orientation.signs box19929_11_gram28_left 0 0 0 7 (149154942905871) true = box19929_11_gram29_right := by decide +kernel

private def box19929_11_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_11_gram29_left.bind (run row19929Orientation.signs 25 0x741040a660a460b2b062648060a460b2b0516480b187b087b1a5a5b3b73284a0a13081307210a387807372a0a87072307130))).map Grid.toRows)
private def box19929_11_gram30_run0 : Option (Grid 12) := box19929_11_gram30_run0Rows.map Grid.ofRows
private theorem box19929_11_gram30_run0_eq : (box19929_11_gram29_left.bind (run row19929Orientation.signs 25 0x741040a660a460b2b062648060a460b2b0516480b187b087b1a5a5b3b73284a0a13081307210a387807372a0a87072307130)) = box19929_11_gram30_run0 := by decide +kernel

private theorem box19929_11_gram30_run : box19929_11_gram29_left.bind (run row19929Orientation.signs 25 0x741040a660a460b2b062648060a460b2b0516480b187b087b1a5a5b3b73284a0a13081307210a387807372a0a87072307130) = box19929_11_gram30_run0 :=
  box19929_11_gram30_run0_eq

def box19929_11_gram30 : Tree 12 := .close 25 0x741040a660a460b2b062648060a460b2b0516480b187b087b1a5a5b3b73284a0a13081307210a387807372a0a87072307130
private theorem box19929_11_gram30_checked : box19929_11_gram30.checkToFrom row19929Orientation.signs (fun _ => false) box19929_11_gram29_left = true :=
  Tree.checkToFrom_close_eq box19929_11_gram30_run (by decide +kernel)

private def box19929_11_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_11_gram29_right.bind (run row19929Orientation.signs 4 0x648084a0a0738073))).map Grid.toRows)
private def box19929_11_gram31_run0 : Option (Grid 12) := box19929_11_gram31_run0Rows.map Grid.ofRows
private theorem box19929_11_gram31_run0_eq : (box19929_11_gram29_right.bind (run row19929Orientation.signs 4 0x648084a0a0738073)) = box19929_11_gram31_run0 := by decide +kernel

private theorem box19929_11_gram31_run : box19929_11_gram29_right.bind (run row19929Orientation.signs 4 0x648084a0a0738073) = box19929_11_gram31_run0 :=
  box19929_11_gram31_run0_eq

private def box19929_11_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_11_gram31_run0 0 0 0 10 (-38324121355128) false).map Grid.toRows)
private def box19929_11_gram31_left : Option (Grid 12) := box19929_11_gram31_leftRows.map Grid.ofRows
private theorem box19929_11_gram31_left_eq : splitChild? row19929Orientation.signs box19929_11_gram31_run0 0 0 0 10 (-38324121355128) false = box19929_11_gram31_left := by decide +kernel

private def box19929_11_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_11_gram31_run0 0 0 0 10 (-38324121355128) true).map Grid.toRows)
private def box19929_11_gram31_right : Option (Grid 12) := box19929_11_gram31_rightRows.map Grid.ofRows
private theorem box19929_11_gram31_right_eq : splitChild? row19929Orientation.signs box19929_11_gram31_run0 0 0 0 10 (-38324121355128) true = box19929_11_gram31_right := by decide +kernel

private def box19929_11_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_11_gram31_left.bind (run row19929Orientation.signs 4 0x61a461a3b0a3a130))).map Grid.toRows)
private def box19929_11_gram32_run0 : Option (Grid 12) := box19929_11_gram32_run0Rows.map Grid.ofRows
private theorem box19929_11_gram32_run0_eq : (box19929_11_gram31_left.bind (run row19929Orientation.signs 4 0x61a461a3b0a3a130)) = box19929_11_gram32_run0 := by decide +kernel

private theorem box19929_11_gram32_run : box19929_11_gram31_left.bind (run row19929Orientation.signs 4 0x61a461a3b0a3a130) = box19929_11_gram32_run0 :=
  box19929_11_gram32_run0_eq

private def box19929_11_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_11_gram32_run0 0 0 0 7 (168905330064927) false).map Grid.toRows)
private def box19929_11_gram32_left : Option (Grid 12) := box19929_11_gram32_leftRows.map Grid.ofRows
private theorem box19929_11_gram32_left_eq : splitChild? row19929Orientation.signs box19929_11_gram32_run0 0 0 0 7 (168905330064927) false = box19929_11_gram32_left := by decide +kernel

private def box19929_11_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_11_gram32_run0 0 0 0 7 (168905330064927) true).map Grid.toRows)
private def box19929_11_gram32_right : Option (Grid 12) := box19929_11_gram32_rightRows.map Grid.ofRows
private theorem box19929_11_gram32_right_eq : splitChild? row19929Orientation.signs box19929_11_gram32_run0 0 0 0 7 (168905330064927) true = box19929_11_gram32_right := by decide +kernel

private def box19929_11_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_11_gram32_left.bind (run row19929Orientation.signs 15 0x431040a660a460b2b0626081647176a06180813080734371437081707130))).map Grid.toRows)
private def box19929_11_gram33_run0 : Option (Grid 12) := box19929_11_gram33_run0Rows.map Grid.ofRows
private theorem box19929_11_gram33_run0_eq : (box19929_11_gram32_left.bind (run row19929Orientation.signs 15 0x431040a660a460b2b0626081647176a06180813080734371437081707130)) = box19929_11_gram33_run0 := by decide +kernel

private theorem box19929_11_gram33_run : box19929_11_gram32_left.bind (run row19929Orientation.signs 15 0x431040a660a460b2b0626081647176a06180813080734371437081707130) = box19929_11_gram33_run0 :=
  box19929_11_gram33_run0_eq

def box19929_11_gram33 : Tree 12 := .close 15 0x431040a660a460b2b0626081647176a06180813080734371437081707130
private theorem box19929_11_gram33_checked : box19929_11_gram33.checkToFrom row19929Orientation.signs (fun _ => false) box19929_11_gram32_left = true :=
  Tree.checkToFrom_close_eq box19929_11_gram33_run (by decide +kernel)

private def box19929_11_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_11_gram32_right.bind (run row19929Orientation.signs 32 0x421042a621a640a661a460a4a2b3b25360b2b0624081847132a06480a1806180a370a2608130713060a4b0a370a3a873807360b2b0626081423143a0648061808470a37081707130))).map Grid.toRows)
private def box19929_11_gram34_run0 : Option (Grid 12) := box19929_11_gram34_run0Rows.map Grid.ofRows
private theorem box19929_11_gram34_run0_eq : (box19929_11_gram32_right.bind (run row19929Orientation.signs 32 0x421042a621a640a661a460a4a2b3b25360b2b0624081847132a06480a1806180a370a2608130713060a4b0a370a3a873807360b2b0626081423143a0648061808470a37081707130)) = box19929_11_gram34_run0 := by decide +kernel

private def box19929_11_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_11_gram34_run0.bind (run row19929Orientation.signs 4 0x421042a621a640a6))).map Grid.toRows)
private def box19929_11_gram34_run32 : Option (Grid 12) := box19929_11_gram34_run32Rows.map Grid.ofRows
private theorem box19929_11_gram34_run32_eq : (box19929_11_gram34_run0.bind (run row19929Orientation.signs 4 0x421042a621a640a6)) = box19929_11_gram34_run32 := by decide +kernel

private theorem box19929_11_gram34_run : box19929_11_gram32_right.bind (run row19929Orientation.signs 36 0x421042a621a640a661a460a4a2b3b25360b2b0624081847132a06480a1806180a370a2608130713060a4b0a370a3a873807360b2b0626081423143a0648061808470a37081707130) = box19929_11_gram34_run32 :=
  run_from_eq row19929Orientation.signs 32 4 0x421042a621a640a661a460a4a2b3b25360b2b0624081847132a06480a1806180a370a2608130713060a4b0a370a3a873807360b2b0626081423143a0648061808470a37081707130 box19929_11_gram34_run0_eq (box19929_11_gram34_run32_eq)

def box19929_11_gram34 : Tree 12 := .close 36 0x421042a621a640a661a460a4a2b3b25360b2b0624081847132a06480a1806180a370a2608130713060a4b0a370a3a873807360b2b0626081423143a0648061808470a37081707130
private theorem box19929_11_gram34_checked : box19929_11_gram34.checkToFrom row19929Orientation.signs (fun _ => false) box19929_11_gram32_right = true :=
  Tree.checkToFrom_close_eq box19929_11_gram34_run (by decide +kernel)

def box19929_11_gram32 : Tree 12 := .split 4 0x61a461a3b0a3a130 0 7 (168905330064927) box19929_11_gram33 box19929_11_gram34
private theorem box19929_11_gram32_checked : box19929_11_gram32.checkToFrom row19929Orientation.signs (fun _ => false) box19929_11_gram31_left = true :=
  Tree.checkToFrom_split_eq box19929_11_gram32_run box19929_11_gram32_left_eq box19929_11_gram32_right_eq box19929_11_gram33_checked box19929_11_gram34_checked

private def box19929_11_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_11_gram31_right.bind (run row19929Orientation.signs 32 0xa06560a4a5b365b350a3645363b260b2b062a062653254a143714351503163a053a0a370a5407130321060a4a5b3a2b3b0a370a350a3b253215354a1503153a0a130))).map Grid.toRows)
private def box19929_11_gram35_run0 : Option (Grid 12) := box19929_11_gram35_run0Rows.map Grid.ofRows
private theorem box19929_11_gram35_run0_eq : (box19929_11_gram31_right.bind (run row19929Orientation.signs 32 0xa06560a4a5b365b350a3645363b260b2b062a062653254a143714351503163a053a0a370a5407130321060a4a5b3a2b3b0a370a350a3b253215354a1503153a0a130)) = box19929_11_gram35_run0 := by decide +kernel

private def box19929_11_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_11_gram35_run0.bind (run row19929Orientation.signs 1 0xa065))).map Grid.toRows)
private def box19929_11_gram35_run32 : Option (Grid 12) := box19929_11_gram35_run32Rows.map Grid.ofRows
private theorem box19929_11_gram35_run32_eq : (box19929_11_gram35_run0.bind (run row19929Orientation.signs 1 0xa065)) = box19929_11_gram35_run32 := by decide +kernel

private theorem box19929_11_gram35_run : box19929_11_gram31_right.bind (run row19929Orientation.signs 33 0xa06560a4a5b365b350a3645363b260b2b062a062653254a143714351503163a053a0a370a5407130321060a4a5b3a2b3b0a370a350a3b253215354a1503153a0a130) = box19929_11_gram35_run32 :=
  run_from_eq row19929Orientation.signs 32 1 0xa06560a4a5b365b350a3645363b260b2b062a062653254a143714351503163a053a0a370a5407130321060a4a5b3a2b3b0a370a350a3b253215354a1503153a0a130 box19929_11_gram35_run0_eq (box19929_11_gram35_run32_eq)

def box19929_11_gram35 : Tree 12 := .close 33 0xa06560a4a5b365b350a3645363b260b2b062a062653254a143714351503163a053a0a370a5407130321060a4a5b3a2b3b0a370a350a3b253215354a1503153a0a130
private theorem box19929_11_gram35_checked : box19929_11_gram35.checkToFrom row19929Orientation.signs (fun _ => false) box19929_11_gram31_right = true :=
  Tree.checkToFrom_close_eq box19929_11_gram35_run (by decide +kernel)

def box19929_11_gram31 : Tree 12 := .split 4 0x648084a0a0738073 0 10 (-38324121355128) box19929_11_gram32 box19929_11_gram35
private theorem box19929_11_gram31_checked : box19929_11_gram31.checkToFrom row19929Orientation.signs (fun _ => false) box19929_11_gram29_right = true :=
  Tree.checkToFrom_split_eq box19929_11_gram31_run box19929_11_gram31_left_eq box19929_11_gram31_right_eq box19929_11_gram32_checked box19929_11_gram35_checked

def box19929_11_gram29 : Tree 12 := .split 0 0x0 0 7 (149154942905871) box19929_11_gram30 box19929_11_gram31
private theorem box19929_11_gram29_checked : box19929_11_gram29.checkToFrom row19929Orientation.signs (fun _ => false) box19929_11_gram28_left = true :=
  Tree.checkToFrom_split_eq box19929_11_gram29_run box19929_11_gram29_left_eq box19929_11_gram29_right_eq box19929_11_gram30_checked box19929_11_gram31_checked

private def box19929_11_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_11_gram28_right.bind (run row19929Orientation.signs 20 0xa073a3424271725132517541432154a072a0a23071302130321042a670a32153543143a032a0a230))).map Grid.toRows)
private def box19929_11_gram36_run0 : Option (Grid 12) := box19929_11_gram36_run0Rows.map Grid.ofRows
private theorem box19929_11_gram36_run0_eq : (box19929_11_gram28_right.bind (run row19929Orientation.signs 20 0xa073a3424271725132517541432154a072a0a23071302130321042a670a32153543143a032a0a230)) = box19929_11_gram36_run0 := by decide +kernel

private theorem box19929_11_gram36_run : box19929_11_gram28_right.bind (run row19929Orientation.signs 20 0xa073a3424271725132517541432154a072a0a23071302130321042a670a32153543143a032a0a230) = box19929_11_gram36_run0 :=
  box19929_11_gram36_run0_eq

def box19929_11_gram36 : Tree 12 := .close 20 0xa073a3424271725132517541432154a072a0a23071302130321042a670a32153543143a032a0a230
private theorem box19929_11_gram36_checked : box19929_11_gram36.checkToFrom row19929Orientation.signs (fun _ => false) box19929_11_gram28_right = true :=
  Tree.checkToFrom_close_eq box19929_11_gram36_run (by decide +kernel)

def box19929_11_gram28 : Tree 12 := .split 12 0x6480a387a5b3a2b370a3a87384a0a387a8b3a873a0738073 0 10 (-8919949925619) box19929_11_gram29 box19929_11_gram36
private theorem box19929_11_gram28_checked : box19929_11_gram28.checkToFrom row19929Orientation.signs (fun _ => false) box19929_11_gram24_right = true :=
  Tree.checkToFrom_split_eq box19929_11_gram28_run box19929_11_gram28_left_eq box19929_11_gram28_right_eq box19929_11_gram29_checked box19929_11_gram36_checked

def box19929_11_gram24 : Tree 12 := .split 51 0xa387a8b3a873a387a8b3a873a38770a3a873a387a8b3a8736032a387a8b3a87363b2213042103210a387a8b3a873b253215321303210a387a8b3a8732153b132502121303210a387a8b3a873215321303210a387a8b3a873215321303210a387a8b321532130 0 7 (109654168587758) box19929_11_gram25 box19929_11_gram28
theorem box19929_11_gram24_checked : box19929_11_gram24.checkToFrom row19929Orientation.signs (fun _ => false) box19929_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box19929_11_gram24_run box19929_11_gram24_left_eq box19929_11_gram24_right_eq box19929_11_gram25_checked box19929_11_gram28_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
