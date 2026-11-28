module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12107Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12107Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12107 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12107_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12107Pattern row12107Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box12107_13_start : Option (Grid 12) := box12107_13_startRows.map Grid.ofRows
private theorem box12107_13_start_eq : (some (angleStart row12107Pattern row12107Cuts (208590549928640, 208959985835573))) = box12107_13_start := by decide +kernel

private def box12107_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_13_start.bind (run row12107Orientation.signs 26 0xb3a7a3b7b3a792b6b29621303210a3b7b3a792b6b29621303210a3b7b3a792b6b29621303210a3b7b3a792b6b29682b5b0834371))).map Grid.toRows)
private def box12107_13_gram0_run0 : Option (Grid 12) := box12107_13_gram0_run0Rows.map Grid.ofRows
private theorem box12107_13_gram0_run0_eq : (box12107_13_start.bind (run row12107Orientation.signs 26 0xb3a7a3b7b3a792b6b29621303210a3b7b3a792b6b29621303210a3b7b3a792b6b29621303210a3b7b3a792b6b29682b5b0834371)) = box12107_13_gram0_run0 := by decide +kernel

private theorem box12107_13_gram0_run : box12107_13_start.bind (run row12107Orientation.signs 26 0xb3a7a3b7b3a792b6b29621303210a3b7b3a792b6b29621303210a3b7b3a792b6b29621303210a3b7b3a792b6b29682b5b0834371) = box12107_13_gram0_run0 :=
  box12107_13_gram0_run0_eq

private def box12107_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_13_gram0_run0 0 0 4 8 (120321873988820) false).map Grid.toRows)
private def box12107_13_gram0_left : Option (Grid 12) := box12107_13_gram0_leftRows.map Grid.ofRows
private theorem box12107_13_gram0_left_eq : splitChild? row12107Orientation.signs box12107_13_gram0_run0 0 0 4 8 (120321873988820) false = box12107_13_gram0_left := by decide +kernel

private def box12107_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_13_gram0_run0 0 0 4 8 (120321873988820) true).map Grid.toRows)
private def box12107_13_gram0_right : Option (Grid 12) := box12107_13_gram0_rightRows.map Grid.ofRows
private theorem box12107_13_gram0_right_eq : splitChild? row12107Orientation.signs box12107_13_gram0_run0 0 0 4 8 (120321873988820) true = box12107_13_gram0_right := by decide +kernel

private theorem box12107_13_gram1_run : box12107_13_gram0_left.bind (run row12107Orientation.signs 0 0x0) = box12107_13_gram0_left :=
  run_from_zero row12107Orientation.signs 0 box12107_13_gram0_left

private def box12107_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_13_gram0_left 0 0 4 11 (-130567491806291) false).map Grid.toRows)
private def box12107_13_gram1_left : Option (Grid 12) := box12107_13_gram1_leftRows.map Grid.ofRows
private theorem box12107_13_gram1_left_eq : splitChild? row12107Orientation.signs box12107_13_gram0_left 0 0 4 11 (-130567491806291) false = box12107_13_gram1_left := by decide +kernel

private def box12107_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_13_gram0_left 0 0 4 11 (-130567491806291) true).map Grid.toRows)
private def box12107_13_gram1_right : Option (Grid 12) := box12107_13_gram1_rightRows.map Grid.ofRows
private theorem box12107_13_gram1_right_eq : splitChild? row12107Orientation.signs box12107_13_gram0_left 0 0 4 11 (-130567491806291) true = box12107_13_gram1_right := by decide +kernel

private theorem box12107_13_gram2_run : box12107_13_gram1_left.bind (run row12107Orientation.signs 0 0x0) = box12107_13_gram1_left :=
  run_from_zero row12107Orientation.signs 0 box12107_13_gram1_left

private def box12107_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_13_gram1_left 0 0 4 8 (76002818065444) false).map Grid.toRows)
private def box12107_13_gram2_left : Option (Grid 12) := box12107_13_gram2_leftRows.map Grid.ofRows
private theorem box12107_13_gram2_left_eq : splitChild? row12107Orientation.signs box12107_13_gram1_left 0 0 4 8 (76002818065444) false = box12107_13_gram2_left := by decide +kernel

private def box12107_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_13_gram1_left 0 0 4 8 (76002818065444) true).map Grid.toRows)
private def box12107_13_gram2_right : Option (Grid 12) := box12107_13_gram2_rightRows.map Grid.ofRows
private theorem box12107_13_gram2_right_eq : splitChild? row12107Orientation.signs box12107_13_gram1_left 0 0 4 8 (76002818065444) true = box12107_13_gram2_right := by decide +kernel

private def box12107_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_13_gram2_left.bind (run row12107Orientation.signs 1 0x9184))).map Grid.toRows)
private def box12107_13_gram3_run0 : Option (Grid 12) := box12107_13_gram3_run0Rows.map Grid.ofRows
private theorem box12107_13_gram3_run0_eq : (box12107_13_gram2_left.bind (run row12107Orientation.signs 1 0x9184)) = box12107_13_gram3_run0 := by decide +kernel

private theorem box12107_13_gram3_run : box12107_13_gram2_left.bind (run row12107Orientation.signs 1 0x9184) = box12107_13_gram3_run0 :=
  box12107_13_gram3_run0_eq

private def box12107_13_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_13_gram3_run0 0 0 4 11 (-169763738820932) false).map Grid.toRows)
private def box12107_13_gram3_left : Option (Grid 12) := box12107_13_gram3_leftRows.map Grid.ofRows
private theorem box12107_13_gram3_left_eq : splitChild? row12107Orientation.signs box12107_13_gram3_run0 0 0 4 11 (-169763738820932) false = box12107_13_gram3_left := by decide +kernel

private def box12107_13_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_13_gram3_run0 0 0 4 11 (-169763738820932) true).map Grid.toRows)
private def box12107_13_gram3_right : Option (Grid 12) := box12107_13_gram3_rightRows.map Grid.ofRows
private theorem box12107_13_gram3_right_eq : splitChild? row12107Orientation.signs box12107_13_gram3_run0 0 0 4 11 (-169763738820932) true = box12107_13_gram3_right := by decide +kernel

private def box12107_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_13_gram3_left.bind (run row12107Orientation.signs 32 0x603232b13291b381b261934163402130632061204310321061b921b86398869461946094b18490846084907482b18491938143814081804190318210b19481949174403174ba64b9))).map Grid.toRows)
private def box12107_13_gram4_run0 : Option (Grid 12) := box12107_13_gram4_run0Rows.map Grid.ofRows
private theorem box12107_13_gram4_run0_eq : (box12107_13_gram3_left.bind (run row12107Orientation.signs 32 0x603232b13291b381b261934163402130632061204310321061b921b86398869461946094b18490846084907482b18491938143814081804190318210b19481949174403174ba64b9)) = box12107_13_gram4_run0 := by decide +kernel

private def box12107_13_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_13_gram4_run0.bind (run row12107Orientation.signs 4 0x603232b13291b381))).map Grid.toRows)
private def box12107_13_gram4_run32 : Option (Grid 12) := box12107_13_gram4_run32Rows.map Grid.ofRows
private theorem box12107_13_gram4_run32_eq : (box12107_13_gram4_run0.bind (run row12107Orientation.signs 4 0x603232b13291b381)) = box12107_13_gram4_run32 := by decide +kernel

private theorem box12107_13_gram4_run : box12107_13_gram3_left.bind (run row12107Orientation.signs 36 0x603232b13291b381b261934163402130632061204310321061b921b86398869461946094b18490846084907482b18491938143814081804190318210b19481949174403174ba64b9) = box12107_13_gram4_run32 :=
  run_from_eq row12107Orientation.signs 32 4 0x603232b13291b381b261934163402130632061204310321061b921b86398869461946094b18490846084907482b18491938143814081804190318210b19481949174403174ba64b9 box12107_13_gram4_run0_eq (box12107_13_gram4_run32_eq)

def box12107_13_gram4 : Tree 12 := .close 36 0x603232b13291b381b261934163402130632061204310321061b921b86398869461946094b18490846084907482b18491938143814081804190318210b19481949174403174ba64b9
private theorem box12107_13_gram4_checked : box12107_13_gram4.checkToFrom row12107Orientation.signs (fun _ => false) box12107_13_gram3_left = true :=
  Tree.checkToFrom_close_eq box12107_13_gram4_run (by decide +kernel)

private def box12107_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_13_gram3_right.bind (run row12107Orientation.signs 3 0x8194917474ba))).map Grid.toRows)
private def box12107_13_gram5_run0 : Option (Grid 12) := box12107_13_gram5_run0Rows.map Grid.ofRows
private theorem box12107_13_gram5_run0_eq : (box12107_13_gram3_right.bind (run row12107Orientation.signs 3 0x8194917474ba)) = box12107_13_gram5_run0 := by decide +kernel

private theorem box12107_13_gram5_run : box12107_13_gram3_right.bind (run row12107Orientation.signs 3 0x8194917474ba) = box12107_13_gram5_run0 :=
  box12107_13_gram5_run0_eq

def box12107_13_gram5 : Tree 12 := .close 3 0x8194917474ba
private theorem box12107_13_gram5_checked : box12107_13_gram5.checkToFrom row12107Orientation.signs (fun _ => false) box12107_13_gram3_right = true :=
  Tree.checkToFrom_close_eq box12107_13_gram5_run (by decide +kernel)

def box12107_13_gram3 : Tree 12 := .split 1 0x9184 4 11 (-169763738820932) box12107_13_gram4 box12107_13_gram5
private theorem box12107_13_gram3_checked : box12107_13_gram3.checkToFrom row12107Orientation.signs (fun _ => false) box12107_13_gram2_left = true :=
  Tree.checkToFrom_split_eq box12107_13_gram3_run box12107_13_gram3_left_eq box12107_13_gram3_right_eq box12107_13_gram4_checked box12107_13_gram5_checked

private theorem box12107_13_gram6_run : box12107_13_gram2_right.bind (run row12107Orientation.signs 0 0x0) = box12107_13_gram2_right :=
  run_from_zero row12107Orientation.signs 0 box12107_13_gram2_right

private def box12107_13_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_13_gram2_right 0 0 4 11 (-169763738820932) false).map Grid.toRows)
private def box12107_13_gram6_left : Option (Grid 12) := box12107_13_gram6_leftRows.map Grid.ofRows
private theorem box12107_13_gram6_left_eq : splitChild? row12107Orientation.signs box12107_13_gram2_right 0 0 4 11 (-169763738820932) false = box12107_13_gram6_left := by decide +kernel

private def box12107_13_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_13_gram2_right 0 0 4 11 (-169763738820932) true).map Grid.toRows)
private def box12107_13_gram6_right : Option (Grid 12) := box12107_13_gram6_rightRows.map Grid.ofRows
private theorem box12107_13_gram6_right_eq : splitChild? row12107Orientation.signs box12107_13_gram2_right 0 0 4 11 (-169763738820932) true = box12107_13_gram6_right := by decide +kernel

private def box12107_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_13_gram6_left.bind (run row12107Orientation.signs 7 0x40814031819461945194917474ba))).map Grid.toRows)
private def box12107_13_gram7_run0 : Option (Grid 12) := box12107_13_gram7_run0Rows.map Grid.ofRows
private theorem box12107_13_gram7_run0_eq : (box12107_13_gram6_left.bind (run row12107Orientation.signs 7 0x40814031819461945194917474ba)) = box12107_13_gram7_run0 := by decide +kernel

private theorem box12107_13_gram7_run : box12107_13_gram6_left.bind (run row12107Orientation.signs 7 0x40814031819461945194917474ba) = box12107_13_gram7_run0 :=
  box12107_13_gram7_run0_eq

private def box12107_13_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_13_gram7_run0 0 0 4 8 (98162346027132) false).map Grid.toRows)
private def box12107_13_gram7_left : Option (Grid 12) := box12107_13_gram7_leftRows.map Grid.ofRows
private theorem box12107_13_gram7_left_eq : splitChild? row12107Orientation.signs box12107_13_gram7_run0 0 0 4 8 (98162346027132) false = box12107_13_gram7_left := by decide +kernel

private def box12107_13_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_13_gram7_run0 0 0 4 8 (98162346027132) true).map Grid.toRows)
private def box12107_13_gram7_right : Option (Grid 12) := box12107_13_gram7_rightRows.map Grid.ofRows
private theorem box12107_13_gram7_right_eq : splitChild? row12107Orientation.signs box12107_13_gram7_run0 0 0 4 8 (98162346027132) true = box12107_13_gram7_right := by decide +kernel

private def box12107_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_13_gram7_left.bind (run row12107Orientation.signs 11 0x63846084904172309084708440818041879486948194))).map Grid.toRows)
private def box12107_13_gram8_run0 : Option (Grid 12) := box12107_13_gram8_run0Rows.map Grid.ofRows
private theorem box12107_13_gram8_run0_eq : (box12107_13_gram7_left.bind (run row12107Orientation.signs 11 0x63846084904172309084708440818041879486948194)) = box12107_13_gram8_run0 := by decide +kernel

private theorem box12107_13_gram8_run : box12107_13_gram7_left.bind (run row12107Orientation.signs 11 0x63846084904172309084708440818041879486948194) = box12107_13_gram8_run0 :=
  box12107_13_gram8_run0_eq

private def box12107_13_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_13_gram8_run0 0 0 4 11 (-189361862328253) false).map Grid.toRows)
private def box12107_13_gram8_left : Option (Grid 12) := box12107_13_gram8_leftRows.map Grid.ofRows
private theorem box12107_13_gram8_left_eq : splitChild? row12107Orientation.signs box12107_13_gram8_run0 0 0 4 11 (-189361862328253) false = box12107_13_gram8_left := by decide +kernel

private def box12107_13_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_13_gram8_run0 0 0 4 11 (-189361862328253) true).map Grid.toRows)
private def box12107_13_gram8_right : Option (Grid 12) := box12107_13_gram8_rightRows.map Grid.ofRows
private theorem box12107_13_gram8_right_eq : splitChild? row12107Orientation.signs box12107_13_gram8_run0 0 0 4 11 (-189361862328253) true = box12107_13_gram8_right := by decide +kernel

private def box12107_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_13_gram8_left.bind (run row12107Orientation.signs 26 0x60323261603121a03260216061306320631060a9a09790a661a4a174a964a064a04174ba64b9a0b8a1b7a9b4a8b4b894b184b084))).map Grid.toRows)
private def box12107_13_gram9_run0 : Option (Grid 12) := box12107_13_gram9_run0Rows.map Grid.ofRows
private theorem box12107_13_gram9_run0_eq : (box12107_13_gram8_left.bind (run row12107Orientation.signs 26 0x60323261603121a03260216061306320631060a9a09790a661a4a174a964a064a04174ba64b9a0b8a1b7a9b4a8b4b894b184b084)) = box12107_13_gram9_run0 := by decide +kernel

private theorem box12107_13_gram9_run : box12107_13_gram8_left.bind (run row12107Orientation.signs 26 0x60323261603121a03260216061306320631060a9a09790a661a4a174a964a064a04174ba64b9a0b8a1b7a9b4a8b4b894b184b084) = box12107_13_gram9_run0 :=
  box12107_13_gram9_run0_eq

def box12107_13_gram9 : Tree 12 := .close 26 0x60323261603121a03260216061306320631060a9a09790a661a4a174a964a064a04174ba64b9a0b8a1b7a9b4a8b4b894b184b084
private theorem box12107_13_gram9_checked : box12107_13_gram9.checkToFrom row12107Orientation.signs (fun _ => false) box12107_13_gram8_left = true :=
  Tree.checkToFrom_close_eq box12107_13_gram9_run (by decide +kernel)

private def box12107_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_13_gram8_right.bind (run row12107Orientation.signs 22 0x9210219792b690a6728597b487949174a06475b182b18741a041b23074ba51b8a0b8a1b7a9b4a8b4b184b084))).map Grid.toRows)
private def box12107_13_gram10_run0 : Option (Grid 12) := box12107_13_gram10_run0Rows.map Grid.ofRows
private theorem box12107_13_gram10_run0_eq : (box12107_13_gram8_right.bind (run row12107Orientation.signs 22 0x9210219792b690a6728597b487949174a06475b182b18741a041b23074ba51b8a0b8a1b7a9b4a8b4b184b084)) = box12107_13_gram10_run0 := by decide +kernel

private theorem box12107_13_gram10_run : box12107_13_gram8_right.bind (run row12107Orientation.signs 22 0x9210219792b690a6728597b487949174a06475b182b18741a041b23074ba51b8a0b8a1b7a9b4a8b4b184b084) = box12107_13_gram10_run0 :=
  box12107_13_gram10_run0_eq

def box12107_13_gram10 : Tree 12 := .close 22 0x9210219792b690a6728597b487949174a06475b182b18741a041b23074ba51b8a0b8a1b7a9b4a8b4b184b084
private theorem box12107_13_gram10_checked : box12107_13_gram10.checkToFrom row12107Orientation.signs (fun _ => false) box12107_13_gram8_right = true :=
  Tree.checkToFrom_close_eq box12107_13_gram10_run (by decide +kernel)

def box12107_13_gram8 : Tree 12 := .split 11 0x63846084904172309084708440818041879486948194 4 11 (-189361862328253) box12107_13_gram9 box12107_13_gram10
private theorem box12107_13_gram8_checked : box12107_13_gram8.checkToFrom row12107Orientation.signs (fun _ => false) box12107_13_gram7_left = true :=
  Tree.checkToFrom_split_eq box12107_13_gram8_run box12107_13_gram8_left_eq box12107_13_gram8_right_eq box12107_13_gram9_checked box12107_13_gram10_checked

private theorem box12107_13_gram11_run : box12107_13_gram7_right.bind (run row12107Orientation.signs 0 0x0) = box12107_13_gram7_right :=
  run_from_zero row12107Orientation.signs 0 box12107_13_gram7_right

private def box12107_13_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_13_gram7_right 0 0 4 11 (-189361862328253) false).map Grid.toRows)
private def box12107_13_gram11_left : Option (Grid 12) := box12107_13_gram11_leftRows.map Grid.ofRows
private theorem box12107_13_gram11_left_eq : splitChild? row12107Orientation.signs box12107_13_gram7_right 0 0 4 11 (-189361862328253) false = box12107_13_gram11_left := by decide +kernel

private def box12107_13_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_13_gram7_right 0 0 4 11 (-189361862328253) true).map Grid.toRows)
private def box12107_13_gram11_right : Option (Grid 12) := box12107_13_gram11_rightRows.map Grid.ofRows
private theorem box12107_13_gram11_right_eq : splitChild? row12107Orientation.signs box12107_13_gram7_right 0 0 4 11 (-189361862328253) true = box12107_13_gram11_right := by decide +kernel

private def box12107_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_13_gram11_left.bind (run row12107Orientation.signs 32 0x21b992b6b29692b192712160723061306310b1a47064a1637163603270814081a36176316031326061306320631061a47694819463846084a174a19786949174a96474ba64b9a9b4))).map Grid.toRows)
private def box12107_13_gram12_run0 : Option (Grid 12) := box12107_13_gram12_run0Rows.map Grid.ofRows
private theorem box12107_13_gram12_run0_eq : (box12107_13_gram11_left.bind (run row12107Orientation.signs 32 0x21b992b6b29692b192712160723061306310b1a47064a1637163603270814081a36176316031326061306320631061a47694819463846084a174a19786949174a96474ba64b9a9b4)) = box12107_13_gram12_run0 := by decide +kernel

private def box12107_13_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_13_gram12_run0.bind (run row12107Orientation.signs 4 0x21b992b6b29692b1))).map Grid.toRows)
private def box12107_13_gram12_run32 : Option (Grid 12) := box12107_13_gram12_run32Rows.map Grid.ofRows
private theorem box12107_13_gram12_run32_eq : (box12107_13_gram12_run0.bind (run row12107Orientation.signs 4 0x21b992b6b29692b1)) = box12107_13_gram12_run32 := by decide +kernel

private theorem box12107_13_gram12_run : box12107_13_gram11_left.bind (run row12107Orientation.signs 36 0x21b992b6b29692b192712160723061306310b1a47064a1637163603270814081a36176316031326061306320631061a47694819463846084a174a19786949174a96474ba64b9a9b4) = box12107_13_gram12_run32 :=
  run_from_eq row12107Orientation.signs 32 4 0x21b992b6b29692b192712160723061306310b1a47064a1637163603270814081a36176316031326061306320631061a47694819463846084a174a19786949174a96474ba64b9a9b4 box12107_13_gram12_run0_eq (box12107_13_gram12_run32_eq)

def box12107_13_gram12 : Tree 12 := .close 36 0x21b992b6b29692b192712160723061306310b1a47064a1637163603270814081a36176316031326061306320631061a47694819463846084a174a19786949174a96474ba64b9a9b4
private theorem box12107_13_gram12_checked : box12107_13_gram12.checkToFrom row12107Orientation.signs (fun _ => false) box12107_13_gram11_left = true :=
  Tree.checkToFrom_close_eq box12107_13_gram12_run (by decide +kernel)

private def box12107_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_13_gram11_right.bind (run row12107Orientation.signs 31 0x705275b172919271216072306130631051b861a46384b1846084917470644081804197baa6b976b486947694a19481946084a1749174a96474ba64b9a9b4))).map Grid.toRows)
private def box12107_13_gram13_run0 : Option (Grid 12) := box12107_13_gram13_run0Rows.map Grid.ofRows
private theorem box12107_13_gram13_run0_eq : (box12107_13_gram11_right.bind (run row12107Orientation.signs 31 0x705275b172919271216072306130631051b861a46384b1846084917470644081804197baa6b976b486947694a19481946084a1749174a96474ba64b9a9b4)) = box12107_13_gram13_run0 := by decide +kernel

private theorem box12107_13_gram13_run : box12107_13_gram11_right.bind (run row12107Orientation.signs 31 0x705275b172919271216072306130631051b861a46384b1846084917470644081804197baa6b976b486947694a19481946084a1749174a96474ba64b9a9b4) = box12107_13_gram13_run0 :=
  box12107_13_gram13_run0_eq

def box12107_13_gram13 : Tree 12 := .close 31 0x705275b172919271216072306130631051b861a46384b1846084917470644081804197baa6b976b486947694a19481946084a1749174a96474ba64b9a9b4
private theorem box12107_13_gram13_checked : box12107_13_gram13.checkToFrom row12107Orientation.signs (fun _ => false) box12107_13_gram11_right = true :=
  Tree.checkToFrom_close_eq box12107_13_gram13_run (by decide +kernel)

def box12107_13_gram11 : Tree 12 := .split 0 0x0 4 11 (-189361862328253) box12107_13_gram12 box12107_13_gram13
private theorem box12107_13_gram11_checked : box12107_13_gram11.checkToFrom row12107Orientation.signs (fun _ => false) box12107_13_gram7_right = true :=
  Tree.checkToFrom_split_eq box12107_13_gram11_run box12107_13_gram11_left_eq box12107_13_gram11_right_eq box12107_13_gram12_checked box12107_13_gram13_checked

def box12107_13_gram7 : Tree 12 := .split 7 0x40814031819461945194917474ba 4 8 (98162346027132) box12107_13_gram8 box12107_13_gram11
private theorem box12107_13_gram7_checked : box12107_13_gram7.checkToFrom row12107Orientation.signs (fun _ => false) box12107_13_gram6_left = true :=
  Tree.checkToFrom_split_eq box12107_13_gram7_run box12107_13_gram7_left_eq box12107_13_gram7_right_eq box12107_13_gram8_checked box12107_13_gram11_checked

private def box12107_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_13_gram6_right.bind (run row12107Orientation.signs 32 0x92717261972172b021a021607640b23072306130631060b9a1b7b3a790b6b0966074a0647064a391a041904190314031b18061204310a1b76384b184b084b1746174a074607480734391938170814081874176b4879486947694819461949174a96474ba64b9a9b4))).map Grid.toRows)
private def box12107_13_gram14_run0 : Option (Grid 12) := box12107_13_gram14_run0Rows.map Grid.ofRows
private theorem box12107_13_gram14_run0_eq : (box12107_13_gram6_right.bind (run row12107Orientation.signs 32 0x92717261972172b021a021607640b23072306130631060b9a1b7b3a790b6b0966074a0647064a391a041904190314031b18061204310a1b76384b184b084b1746174a074607480734391938170814081874176b4879486947694819461949174a96474ba64b9a9b4)) = box12107_13_gram14_run0 := by decide +kernel

private def box12107_13_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_13_gram14_run0.bind (run row12107Orientation.signs 20 0x92717261972172b021a021607640b23072306130631060b9a1b7b3a790b6b0966074a0647064a391))).map Grid.toRows)
private def box12107_13_gram14_run32 : Option (Grid 12) := box12107_13_gram14_run32Rows.map Grid.ofRows
private theorem box12107_13_gram14_run32_eq : (box12107_13_gram14_run0.bind (run row12107Orientation.signs 20 0x92717261972172b021a021607640b23072306130631060b9a1b7b3a790b6b0966074a0647064a391)) = box12107_13_gram14_run32 := by decide +kernel

private theorem box12107_13_gram14_run : box12107_13_gram6_right.bind (run row12107Orientation.signs 52 0x92717261972172b021a021607640b23072306130631060b9a1b7b3a790b6b0966074a0647064a391a041904190314031b18061204310a1b76384b184b084b1746174a074607480734391938170814081874176b4879486947694819461949174a96474ba64b9a9b4) = box12107_13_gram14_run32 :=
  run_from_eq row12107Orientation.signs 32 20 0x92717261972172b021a021607640b23072306130631060b9a1b7b3a790b6b0966074a0647064a391a041904190314031b18061204310a1b76384b184b084b1746174a074607480734391938170814081874176b4879486947694819461949174a96474ba64b9a9b4 box12107_13_gram14_run0_eq (box12107_13_gram14_run32_eq)

def box12107_13_gram14 : Tree 12 := .close 52 0x92717261972172b021a021607640b23072306130631060b9a1b7b3a790b6b0966074a0647064a391a041904190314031b18061204310a1b76384b184b084b1746174a074607480734391938170814081874176b4879486947694819461949174a96474ba64b9a9b4
private theorem box12107_13_gram14_checked : box12107_13_gram14.checkToFrom row12107Orientation.signs (fun _ => false) box12107_13_gram6_right = true :=
  Tree.checkToFrom_close_eq box12107_13_gram14_run (by decide +kernel)

def box12107_13_gram6 : Tree 12 := .split 0 0x0 4 11 (-169763738820932) box12107_13_gram7 box12107_13_gram14
private theorem box12107_13_gram6_checked : box12107_13_gram6.checkToFrom row12107Orientation.signs (fun _ => false) box12107_13_gram2_right = true :=
  Tree.checkToFrom_split_eq box12107_13_gram6_run box12107_13_gram6_left_eq box12107_13_gram6_right_eq box12107_13_gram7_checked box12107_13_gram14_checked

def box12107_13_gram2 : Tree 12 := .split 0 0x0 4 8 (76002818065444) box12107_13_gram3 box12107_13_gram6
private theorem box12107_13_gram2_checked : box12107_13_gram2.checkToFrom row12107Orientation.signs (fun _ => false) box12107_13_gram1_left = true :=
  Tree.checkToFrom_split_eq box12107_13_gram2_run box12107_13_gram2_left_eq box12107_13_gram2_right_eq box12107_13_gram3_checked box12107_13_gram6_checked

private def box12107_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_13_gram1_right.bind (run row12107Orientation.signs 23 0x91323291923121303210219792b69341b23072304310b0847081408172a575b48194917474bab49554ba84b954b9))).map Grid.toRows)
private def box12107_13_gram15_run0 : Option (Grid 12) := box12107_13_gram15_run0Rows.map Grid.ofRows
private theorem box12107_13_gram15_run0_eq : (box12107_13_gram1_right.bind (run row12107Orientation.signs 23 0x91323291923121303210219792b69341b23072304310b0847081408172a575b48194917474bab49554ba84b954b9)) = box12107_13_gram15_run0 := by decide +kernel

private theorem box12107_13_gram15_run : box12107_13_gram1_right.bind (run row12107Orientation.signs 23 0x91323291923121303210219792b69341b23072304310b0847081408172a575b48194917474bab49554ba84b954b9) = box12107_13_gram15_run0 :=
  box12107_13_gram15_run0_eq

def box12107_13_gram15 : Tree 12 := .close 23 0x91323291923121303210219792b69341b23072304310b0847081408172a575b48194917474bab49554ba84b954b9
private theorem box12107_13_gram15_checked : box12107_13_gram15.checkToFrom row12107Orientation.signs (fun _ => false) box12107_13_gram1_right = true :=
  Tree.checkToFrom_close_eq box12107_13_gram15_run (by decide +kernel)

def box12107_13_gram1 : Tree 12 := .split 0 0x0 4 11 (-130567491806291) box12107_13_gram2 box12107_13_gram15
private theorem box12107_13_gram1_checked : box12107_13_gram1.checkToFrom row12107Orientation.signs (fun _ => false) box12107_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box12107_13_gram1_run box12107_13_gram1_left_eq box12107_13_gram1_right_eq box12107_13_gram2_checked box12107_13_gram15_checked

private def box12107_13_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_13_gram0_right.bind (run row12107Orientation.signs 1 0xb4a8))).map Grid.toRows)
private def box12107_13_gram16_run0 : Option (Grid 12) := box12107_13_gram16_run0Rows.map Grid.ofRows
private theorem box12107_13_gram16_run0_eq : (box12107_13_gram0_right.bind (run row12107Orientation.signs 1 0xb4a8)) = box12107_13_gram16_run0 := by decide +kernel

private theorem box12107_13_gram16_run : box12107_13_gram0_right.bind (run row12107Orientation.signs 1 0xb4a8) = box12107_13_gram16_run0 :=
  box12107_13_gram16_run0_eq

private def box12107_13_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_13_gram16_run0 0 0 4 11 (-153297461933064) false).map Grid.toRows)
private def box12107_13_gram16_left : Option (Grid 12) := box12107_13_gram16_leftRows.map Grid.ofRows
private theorem box12107_13_gram16_left_eq : splitChild? row12107Orientation.signs box12107_13_gram16_run0 0 0 4 11 (-153297461933064) false = box12107_13_gram16_left := by decide +kernel

private def box12107_13_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_13_gram16_run0 0 0 4 11 (-153297461933064) true).map Grid.toRows)
private def box12107_13_gram16_right : Option (Grid 12) := box12107_13_gram16_rightRows.map Grid.ofRows
private theorem box12107_13_gram16_right_eq : splitChild? row12107Orientation.signs box12107_13_gram16_run0 0 0 4 11 (-153297461933064) true = box12107_13_gram16_right := by decide +kernel

private def box12107_13_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_13_gram16_left.bind (run row12107Orientation.signs 4 0x43916194917474ba))).map Grid.toRows)
private def box12107_13_gram17_run0 : Option (Grid 12) := box12107_13_gram17_run0Rows.map Grid.ofRows
private theorem box12107_13_gram17_run0_eq : (box12107_13_gram16_left.bind (run row12107Orientation.signs 4 0x43916194917474ba)) = box12107_13_gram17_run0 := by decide +kernel

private theorem box12107_13_gram17_run : box12107_13_gram16_left.bind (run row12107Orientation.signs 4 0x43916194917474ba) = box12107_13_gram17_run0 :=
  box12107_13_gram17_run0_eq

private def box12107_13_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_13_gram17_run0 0 0 4 8 (164640929912196) false).map Grid.toRows)
private def box12107_13_gram17_left : Option (Grid 12) := box12107_13_gram17_leftRows.map Grid.ofRows
private theorem box12107_13_gram17_left_eq : splitChild? row12107Orientation.signs box12107_13_gram17_run0 0 0 4 8 (164640929912196) false = box12107_13_gram17_left := by decide +kernel

private def box12107_13_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_13_gram17_run0 0 0 4 8 (164640929912196) true).map Grid.toRows)
private def box12107_13_gram17_right : Option (Grid 12) := box12107_13_gram17_rightRows.map Grid.ofRows
private theorem box12107_13_gram17_right_eq : splitChild? row12107Orientation.signs box12107_13_gram17_run0 0 0 4 8 (164640929912196) true = box12107_13_gram17_right := by decide +kernel

private def box12107_13_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_13_gram17_left.bind (run row12107Orientation.signs 2 0x43104031))).map Grid.toRows)
private def box12107_13_gram18_run0 : Option (Grid 12) := box12107_13_gram18_run0Rows.map Grid.ofRows
private theorem box12107_13_gram18_run0_eq : (box12107_13_gram17_left.bind (run row12107Orientation.signs 2 0x43104031)) = box12107_13_gram18_run0 := by decide +kernel

private theorem box12107_13_gram18_run : box12107_13_gram17_left.bind (run row12107Orientation.signs 2 0x43104031) = box12107_13_gram18_run0 :=
  box12107_13_gram18_run0_eq

private def box12107_13_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_13_gram18_run0 0 0 4 11 (-181128723884319) false).map Grid.toRows)
private def box12107_13_gram18_left : Option (Grid 12) := box12107_13_gram18_leftRows.map Grid.ofRows
private theorem box12107_13_gram18_left_eq : splitChild? row12107Orientation.signs box12107_13_gram18_run0 0 0 4 11 (-181128723884319) false = box12107_13_gram18_left := by decide +kernel

private def box12107_13_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_13_gram18_run0 0 0 4 11 (-181128723884319) true).map Grid.toRows)
private def box12107_13_gram18_right : Option (Grid 12) := box12107_13_gram18_rightRows.map Grid.ofRows
private theorem box12107_13_gram18_right_eq : splitChild? row12107Orientation.signs box12107_13_gram18_run0 0 0 4 11 (-181128723884319) true = box12107_13_gram18_right := by decide +kernel

private def box12107_13_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_13_gram18_left.bind (run row12107Orientation.signs 6 0x637143917694917474ba64b9))).map Grid.toRows)
private def box12107_13_gram19_run0 : Option (Grid 12) := box12107_13_gram19_run0Rows.map Grid.ofRows
private theorem box12107_13_gram19_run0_eq : (box12107_13_gram18_left.bind (run row12107Orientation.signs 6 0x637143917694917474ba64b9)) = box12107_13_gram19_run0 := by decide +kernel

private theorem box12107_13_gram19_run : box12107_13_gram18_left.bind (run row12107Orientation.signs 6 0x637143917694917474ba64b9) = box12107_13_gram19_run0 :=
  box12107_13_gram19_run0_eq

private def box12107_13_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_13_gram19_run0 0 0 4 8 (142481401950508) false).map Grid.toRows)
private def box12107_13_gram19_left : Option (Grid 12) := box12107_13_gram19_leftRows.map Grid.ofRows
private theorem box12107_13_gram19_left_eq : splitChild? row12107Orientation.signs box12107_13_gram19_run0 0 0 4 8 (142481401950508) false = box12107_13_gram19_left := by decide +kernel

private def box12107_13_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_13_gram19_run0 0 0 4 8 (142481401950508) true).map Grid.toRows)
private def box12107_13_gram19_right : Option (Grid 12) := box12107_13_gram19_rightRows.map Grid.ofRows
private theorem box12107_13_gram19_right_eq : splitChild? row12107Orientation.signs box12107_13_gram19_run0 0 0 4 8 (142481401950508) true = box12107_13_gram19_right := by decide +kernel

private def box12107_13_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_13_gram19_left.bind (run row12107Orientation.signs 4 0x4031431086944031))).map Grid.toRows)
private def box12107_13_gram20_run0 : Option (Grid 12) := box12107_13_gram20_run0Rows.map Grid.ofRows
private theorem box12107_13_gram20_run0_eq : (box12107_13_gram19_left.bind (run row12107Orientation.signs 4 0x4031431086944031)) = box12107_13_gram20_run0 := by decide +kernel

private theorem box12107_13_gram20_run : box12107_13_gram19_left.bind (run row12107Orientation.signs 4 0x4031431086944031) = box12107_13_gram20_run0 :=
  box12107_13_gram20_run0_eq

private def box12107_13_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_13_gram20_run0 0 0 4 11 (-195044354859946) false).map Grid.toRows)
private def box12107_13_gram20_left : Option (Grid 12) := box12107_13_gram20_leftRows.map Grid.ofRows
private theorem box12107_13_gram20_left_eq : splitChild? row12107Orientation.signs box12107_13_gram20_run0 0 0 4 11 (-195044354859946) false = box12107_13_gram20_left := by decide +kernel

private def box12107_13_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_13_gram20_run0 0 0 4 11 (-195044354859946) true).map Grid.toRows)
private def box12107_13_gram20_right : Option (Grid 12) := box12107_13_gram20_rightRows.map Grid.ofRows
private theorem box12107_13_gram20_right_eq : splitChild? row12107Orientation.signs box12107_13_gram20_run0 0 0 4 11 (-195044354859946) true = box12107_13_gram20_right := by decide +kernel

private def box12107_13_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_13_gram20_left.bind (run row12107Orientation.signs 19 0x1063603232616031326021606130631061a463846084a6b98694a174a96474ba64b9a197a9b4))).map Grid.toRows)
private def box12107_13_gram21_run0 : Option (Grid 12) := box12107_13_gram21_run0Rows.map Grid.ofRows
private theorem box12107_13_gram21_run0_eq : (box12107_13_gram20_left.bind (run row12107Orientation.signs 19 0x1063603232616031326021606130631061a463846084a6b98694a174a96474ba64b9a197a9b4)) = box12107_13_gram21_run0 := by decide +kernel

private theorem box12107_13_gram21_run : box12107_13_gram20_left.bind (run row12107Orientation.signs 19 0x1063603232616031326021606130631061a463846084a6b98694a174a96474ba64b9a197a9b4) = box12107_13_gram21_run0 :=
  box12107_13_gram21_run0_eq

def box12107_13_gram21 : Tree 12 := .close 19 0x1063603232616031326021606130631061a463846084a6b98694a174a96474ba64b9a197a9b4
private theorem box12107_13_gram21_checked : box12107_13_gram21.checkToFrom row12107Orientation.signs (fun _ => false) box12107_13_gram20_left = true :=
  Tree.checkToFrom_close_eq box12107_13_gram21_run (by decide +kernel)

private def box12107_13_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_13_gram20_right.bind (run row12107Orientation.signs 21 0x21b992b6b29692b1927121606130631072b697b4b1a461a4769463846084a174917474ba64b9a197a9b4))).map Grid.toRows)
private def box12107_13_gram22_run0 : Option (Grid 12) := box12107_13_gram22_run0Rows.map Grid.ofRows
private theorem box12107_13_gram22_run0_eq : (box12107_13_gram20_right.bind (run row12107Orientation.signs 21 0x21b992b6b29692b1927121606130631072b697b4b1a461a4769463846084a174917474ba64b9a197a9b4)) = box12107_13_gram22_run0 := by decide +kernel

private theorem box12107_13_gram22_run : box12107_13_gram20_right.bind (run row12107Orientation.signs 21 0x21b992b6b29692b1927121606130631072b697b4b1a461a4769463846084a174917474ba64b9a197a9b4) = box12107_13_gram22_run0 :=
  box12107_13_gram22_run0_eq

def box12107_13_gram22 : Tree 12 := .close 21 0x21b992b6b29692b1927121606130631072b697b4b1a461a4769463846084a174917474ba64b9a197a9b4
private theorem box12107_13_gram22_checked : box12107_13_gram22.checkToFrom row12107Orientation.signs (fun _ => false) box12107_13_gram20_right = true :=
  Tree.checkToFrom_close_eq box12107_13_gram22_run (by decide +kernel)

def box12107_13_gram20 : Tree 12 := .split 4 0x4031431086944031 4 11 (-195044354859946) box12107_13_gram21 box12107_13_gram22
private theorem box12107_13_gram20_checked : box12107_13_gram20.checkToFrom row12107Orientation.signs (fun _ => false) box12107_13_gram19_left = true :=
  Tree.checkToFrom_split_eq box12107_13_gram20_run box12107_13_gram20_left_eq box12107_13_gram20_right_eq box12107_13_gram21_checked box12107_13_gram22_checked

private def box12107_13_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_13_gram19_right.bind (run row12107Orientation.signs 2 0xa8644031))).map Grid.toRows)
private def box12107_13_gram23_run0 : Option (Grid 12) := box12107_13_gram23_run0Rows.map Grid.ofRows
private theorem box12107_13_gram23_run0_eq : (box12107_13_gram19_right.bind (run row12107Orientation.signs 2 0xa8644031)) = box12107_13_gram23_run0 := by decide +kernel

private theorem box12107_13_gram23_run : box12107_13_gram19_right.bind (run row12107Orientation.signs 2 0xa8644031) = box12107_13_gram23_run0 :=
  box12107_13_gram23_run0_eq

private def box12107_13_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_13_gram23_run0 0 0 4 11 (-195044354859946) false).map Grid.toRows)
private def box12107_13_gram23_left : Option (Grid 12) := box12107_13_gram23_leftRows.map Grid.ofRows
private theorem box12107_13_gram23_left_eq : splitChild? row12107Orientation.signs box12107_13_gram23_run0 0 0 4 11 (-195044354859946) false = box12107_13_gram23_left := by decide +kernel

private def box12107_13_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_13_gram23_run0 0 0 4 11 (-195044354859946) true).map Grid.toRows)
private def box12107_13_gram23_right : Option (Grid 12) := box12107_13_gram23_rightRows.map Grid.ofRows
private theorem box12107_13_gram23_right_eq : splitChild? row12107Orientation.signs box12107_13_gram23_run0 0 0 4 11 (-195044354859946) true = box12107_13_gram23_right := by decide +kernel

private def box12107_13_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_13_gram23_left.bind (run row12107Orientation.signs 12 0x312021b992b6b2969286b1a48694a17474ba64b9a197a9b4))).map Grid.toRows)
private def box12107_13_gram24_run0 : Option (Grid 12) := box12107_13_gram24_run0Rows.map Grid.ofRows
private theorem box12107_13_gram24_run0_eq : (box12107_13_gram23_left.bind (run row12107Orientation.signs 12 0x312021b992b6b2969286b1a48694a17474ba64b9a197a9b4)) = box12107_13_gram24_run0 := by decide +kernel

private theorem box12107_13_gram24_run : box12107_13_gram23_left.bind (run row12107Orientation.signs 12 0x312021b992b6b2969286b1a48694a17474ba64b9a197a9b4) = box12107_13_gram24_run0 :=
  box12107_13_gram24_run0_eq

def box12107_13_gram24 : Tree 12 := .close 12 0x312021b992b6b2969286b1a48694a17474ba64b9a197a9b4
private theorem box12107_13_gram24_checked : box12107_13_gram24.checkToFrom row12107Orientation.signs (fun _ => false) box12107_13_gram23_left = true :=
  Tree.checkToFrom_close_eq box12107_13_gram24_run (by decide +kernel)

private def box12107_13_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_13_gram23_right.bind (run row12107Orientation.signs 32 0x1072726170617641603121306120321063a963a82197a38772b672a597b4a6b476b475a461a48794869476946084a1749174a964a864637174ba64b986a976a954b8a197a9b497b4a6b486b4b894))).map Grid.toRows)
private def box12107_13_gram25_run0 : Option (Grid 12) := box12107_13_gram25_run0Rows.map Grid.ofRows
private theorem box12107_13_gram25_run0_eq : (box12107_13_gram23_right.bind (run row12107Orientation.signs 32 0x1072726170617641603121306120321063a963a82197a38772b672a597b4a6b476b475a461a48794869476946084a1749174a964a864637174ba64b986a976a954b8a197a9b497b4a6b486b4b894)) = box12107_13_gram25_run0 := by decide +kernel

private def box12107_13_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_13_gram25_run0.bind (run row12107Orientation.signs 7 0x1072726170617641603121306120))).map Grid.toRows)
private def box12107_13_gram25_run32 : Option (Grid 12) := box12107_13_gram25_run32Rows.map Grid.ofRows
private theorem box12107_13_gram25_run32_eq : (box12107_13_gram25_run0.bind (run row12107Orientation.signs 7 0x1072726170617641603121306120)) = box12107_13_gram25_run32 := by decide +kernel

private theorem box12107_13_gram25_run : box12107_13_gram23_right.bind (run row12107Orientation.signs 39 0x1072726170617641603121306120321063a963a82197a38772b672a597b4a6b476b475a461a48794869476946084a1749174a964a864637174ba64b986a976a954b8a197a9b497b4a6b486b4b894) = box12107_13_gram25_run32 :=
  run_from_eq row12107Orientation.signs 32 7 0x1072726170617641603121306120321063a963a82197a38772b672a597b4a6b476b475a461a48794869476946084a1749174a964a864637174ba64b986a976a954b8a197a9b497b4a6b486b4b894 box12107_13_gram25_run0_eq (box12107_13_gram25_run32_eq)

def box12107_13_gram25 : Tree 12 := .close 39 0x1072726170617641603121306120321063a963a82197a38772b672a597b4a6b476b475a461a48794869476946084a1749174a964a864637174ba64b986a976a954b8a197a9b497b4a6b486b4b894
private theorem box12107_13_gram25_checked : box12107_13_gram25.checkToFrom row12107Orientation.signs (fun _ => false) box12107_13_gram23_right = true :=
  Tree.checkToFrom_close_eq box12107_13_gram25_run (by decide +kernel)

def box12107_13_gram23 : Tree 12 := .split 2 0xa8644031 4 11 (-195044354859946) box12107_13_gram24 box12107_13_gram25
private theorem box12107_13_gram23_checked : box12107_13_gram23.checkToFrom row12107Orientation.signs (fun _ => false) box12107_13_gram19_right = true :=
  Tree.checkToFrom_split_eq box12107_13_gram23_run box12107_13_gram23_left_eq box12107_13_gram23_right_eq box12107_13_gram24_checked box12107_13_gram25_checked

def box12107_13_gram19 : Tree 12 := .split 6 0x637143917694917474ba64b9 4 8 (142481401950508) box12107_13_gram20 box12107_13_gram23
private theorem box12107_13_gram19_checked : box12107_13_gram19.checkToFrom row12107Orientation.signs (fun _ => false) box12107_13_gram18_left = true :=
  Tree.checkToFrom_split_eq box12107_13_gram19_run box12107_13_gram19_left_eq box12107_13_gram19_right_eq box12107_13_gram20_checked box12107_13_gram23_checked

private def box12107_13_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_13_gram18_right.bind (run row12107Orientation.signs 24 0x612021a0a064403143106174a074607470644391a04140317694a1949174439197baa6b976b49174a96474ba64b9a9b4))).map Grid.toRows)
private def box12107_13_gram26_run0 : Option (Grid 12) := box12107_13_gram26_run0Rows.map Grid.ofRows
private theorem box12107_13_gram26_run0_eq : (box12107_13_gram18_right.bind (run row12107Orientation.signs 24 0x612021a0a064403143106174a074607470644391a04140317694a1949174439197baa6b976b49174a96474ba64b9a9b4)) = box12107_13_gram26_run0 := by decide +kernel

private theorem box12107_13_gram26_run : box12107_13_gram18_right.bind (run row12107Orientation.signs 24 0x612021a0a064403143106174a074607470644391a04140317694a1949174439197baa6b976b49174a96474ba64b9a9b4) = box12107_13_gram26_run0 :=
  box12107_13_gram26_run0_eq

def box12107_13_gram26 : Tree 12 := .close 24 0x612021a0a064403143106174a074607470644391a04140317694a1949174439197baa6b976b49174a96474ba64b9a9b4
private theorem box12107_13_gram26_checked : box12107_13_gram26.checkToFrom row12107Orientation.signs (fun _ => false) box12107_13_gram18_right = true :=
  Tree.checkToFrom_close_eq box12107_13_gram26_run (by decide +kernel)

def box12107_13_gram18 : Tree 12 := .split 2 0x43104031 4 11 (-181128723884319) box12107_13_gram19 box12107_13_gram26
private theorem box12107_13_gram18_checked : box12107_13_gram18.checkToFrom row12107Orientation.signs (fun _ => false) box12107_13_gram17_left = true :=
  Tree.checkToFrom_split_eq box12107_13_gram18_run box12107_13_gram18_left_eq box12107_13_gram18_right_eq box12107_13_gram19_checked box12107_13_gram26_checked

private def box12107_13_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_13_gram17_right.bind (run row12107Orientation.signs 1 0x8054))).map Grid.toRows)
private def box12107_13_gram27_run0 : Option (Grid 12) := box12107_13_gram27_run0Rows.map Grid.ofRows
private theorem box12107_13_gram27_run0_eq : (box12107_13_gram17_right.bind (run row12107Orientation.signs 1 0x8054)) = box12107_13_gram27_run0 := by decide +kernel

private theorem box12107_13_gram27_run : box12107_13_gram17_right.bind (run row12107Orientation.signs 1 0x8054) = box12107_13_gram27_run0 :=
  box12107_13_gram27_run0_eq

def box12107_13_gram27 : Tree 12 := .close 1 0x8054
private theorem box12107_13_gram27_checked : box12107_13_gram27.checkToFrom row12107Orientation.signs (fun _ => false) box12107_13_gram17_right = true :=
  Tree.checkToFrom_close_eq box12107_13_gram27_run (by decide +kernel)

def box12107_13_gram17 : Tree 12 := .split 4 0x43916194917474ba 4 8 (164640929912196) box12107_13_gram18 box12107_13_gram27
private theorem box12107_13_gram17_checked : box12107_13_gram17.checkToFrom row12107Orientation.signs (fun _ => false) box12107_13_gram16_left = true :=
  Tree.checkToFrom_split_eq box12107_13_gram17_run box12107_13_gram17_left_eq box12107_13_gram17_right_eq box12107_13_gram18_checked box12107_13_gram27_checked

private def box12107_13_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_13_gram16_right.bind (run row12107Orientation.signs 32 0x923121402130321042b9b4a8219792b672549341403142a05480a850b2304310421050a8a08575a4b084a864a064403154804310a0b850b8b08440314310403172304391708187948194917484ba74ba54ba64b9))).map Grid.toRows)
private def box12107_13_gram28_run0 : Option (Grid 12) := box12107_13_gram28_run0Rows.map Grid.ofRows
private theorem box12107_13_gram28_run0_eq : (box12107_13_gram16_right.bind (run row12107Orientation.signs 32 0x923121402130321042b9b4a8219792b672549341403142a05480a850b2304310421050a8a08575a4b084a864a064403154804310a0b850b8b08440314310403172304391708187948194917484ba74ba54ba64b9)) = box12107_13_gram28_run0 := by decide +kernel

private def box12107_13_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_13_gram28_run0.bind (run row12107Orientation.signs 10 0x923121402130321042b9b4a8219792b672549341))).map Grid.toRows)
private def box12107_13_gram28_run32 : Option (Grid 12) := box12107_13_gram28_run32Rows.map Grid.ofRows
private theorem box12107_13_gram28_run32_eq : (box12107_13_gram28_run0.bind (run row12107Orientation.signs 10 0x923121402130321042b9b4a8219792b672549341)) = box12107_13_gram28_run32 := by decide +kernel

private theorem box12107_13_gram28_run : box12107_13_gram16_right.bind (run row12107Orientation.signs 42 0x923121402130321042b9b4a8219792b672549341403142a05480a850b2304310421050a8a08575a4b084a864a064403154804310a0b850b8b08440314310403172304391708187948194917484ba74ba54ba64b9) = box12107_13_gram28_run32 :=
  run_from_eq row12107Orientation.signs 32 10 0x923121402130321042b9b4a8219792b672549341403142a05480a850b2304310421050a8a08575a4b084a864a064403154804310a0b850b8b08440314310403172304391708187948194917484ba74ba54ba64b9 box12107_13_gram28_run0_eq (box12107_13_gram28_run32_eq)

def box12107_13_gram28 : Tree 12 := .close 42 0x923121402130321042b9b4a8219792b672549341403142a05480a850b2304310421050a8a08575a4b084a864a064403154804310a0b850b8b08440314310403172304391708187948194917484ba74ba54ba64b9
private theorem box12107_13_gram28_checked : box12107_13_gram28.checkToFrom row12107Orientation.signs (fun _ => false) box12107_13_gram16_right = true :=
  Tree.checkToFrom_close_eq box12107_13_gram28_run (by decide +kernel)

def box12107_13_gram16 : Tree 12 := .split 1 0xb4a8 4 11 (-153297461933064) box12107_13_gram17 box12107_13_gram28
private theorem box12107_13_gram16_checked : box12107_13_gram16.checkToFrom row12107Orientation.signs (fun _ => false) box12107_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box12107_13_gram16_run box12107_13_gram16_left_eq box12107_13_gram16_right_eq box12107_13_gram17_checked box12107_13_gram28_checked

def box12107_13_gram0 : Tree 12 := .split 26 0xb3a7a3b7b3a792b6b29621303210a3b7b3a792b6b29621303210a3b7b3a792b6b29621303210a3b7b3a792b6b29682b5b0834371 4 8 (120321873988820) box12107_13_gram1 box12107_13_gram16
private theorem box12107_13_gram0_checked : box12107_13_gram0.checkToFrom row12107Orientation.signs (fun _ => false) box12107_13_start = true :=
  Tree.checkToFrom_split_eq box12107_13_gram0_run box12107_13_gram0_left_eq box12107_13_gram0_right_eq box12107_13_gram1_checked box12107_13_gram16_checked

def box12107_13 : CoherenceTree 12 := .box box12107_13_gram0

theorem box12107_13_checked : box12107_13.withAngles row12107Pattern row12107Orientation.signs row12107Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12107Pattern) (s := row12107Orientation.signs) (cuts := row12107Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box12107_13_gram0)
    box12107_13_start_eq box12107_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
