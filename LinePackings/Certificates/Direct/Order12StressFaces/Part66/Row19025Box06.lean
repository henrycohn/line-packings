module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part66.Row19025Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part66.Row19025Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 19025 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box19025_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row19025Pattern row19025Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box19025_6_start : Option (Grid 12) := box19025_6_startRows.map Grid.ofRows
private theorem box19025_6_start_eq : (some (angleStart row19025Pattern row19025Cuts (206004498580110, 206373934487043))) = box19025_6_start := by decide +kernel

private def box19025_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_6_start.bind (run row19025Orientation.signs 19 0x215321303210215321303210215321303210215321303210215321303210a853215321303210))).map Grid.toRows)
private def box19025_6_gram0_run0 : Option (Grid 12) := box19025_6_gram0_run0Rows.map Grid.ofRows
private theorem box19025_6_gram0_run0_eq : (box19025_6_start.bind (run row19025Orientation.signs 19 0x215321303210215321303210215321303210215321303210215321303210a853215321303210)) = box19025_6_gram0_run0 := by decide +kernel

private theorem box19025_6_gram0_run : box19025_6_start.bind (run row19025Orientation.signs 19 0x215321303210215321303210215321303210215321303210215321303210a853215321303210) = box19025_6_gram0_run0 :=
  box19025_6_gram0_run0_eq

private def box19025_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_6_gram0_run0 0 0 3 10 (-106375816831033) false).map Grid.toRows)
private def box19025_6_gram0_left : Option (Grid 12) := box19025_6_gram0_leftRows.map Grid.ofRows
private theorem box19025_6_gram0_left_eq : splitChild? row19025Orientation.signs box19025_6_gram0_run0 0 0 3 10 (-106375816831033) false = box19025_6_gram0_left := by decide +kernel

private def box19025_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_6_gram0_run0 0 0 3 10 (-106375816831033) true).map Grid.toRows)
private def box19025_6_gram0_right : Option (Grid 12) := box19025_6_gram0_rightRows.map Grid.ofRows
private theorem box19025_6_gram0_right_eq : splitChild? row19025Orientation.signs box19025_6_gram0_run0 0 0 3 10 (-106375816831033) true = box19025_6_gram0_right := by decide +kernel

private def box19025_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_6_gram0_left.bind (run row19025Orientation.signs 14 0xba73b352a352ba32b231ba21b32121303210b3a721a5ba53a352a132))).map Grid.toRows)
private def box19025_6_gram1_run0 : Option (Grid 12) := box19025_6_gram1_run0Rows.map Grid.ofRows
private theorem box19025_6_gram1_run0_eq : (box19025_6_gram0_left.bind (run row19025Orientation.signs 14 0xba73b352a352ba32b231ba21b32121303210b3a721a5ba53a352a132)) = box19025_6_gram1_run0 := by decide +kernel

private theorem box19025_6_gram1_run : box19025_6_gram0_left.bind (run row19025Orientation.signs 14 0xba73b352a352ba32b231ba21b32121303210b3a721a5ba53a352a132) = box19025_6_gram1_run0 :=
  box19025_6_gram1_run0_eq

def box19025_6_gram1 : Tree 12 := .close 14 0xba73b352a352ba32b231ba21b32121303210b3a721a5ba53a352a132
private theorem box19025_6_gram1_checked : box19025_6_gram1.checkToFrom row19025Orientation.signs (fun _ => false) box19025_6_gram0_left = true :=
  Tree.checkToFrom_close_eq box19025_6_gram1_run (by decide +kernel)

private def box19025_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_6_gram0_right.bind (run row19025Orientation.signs 17 0x605232102153a1525021823021303210215321303210215321303210215321303210))).map Grid.toRows)
private def box19025_6_gram2_run0 : Option (Grid 12) := box19025_6_gram2_run0Rows.map Grid.ofRows
private theorem box19025_6_gram2_run0_eq : (box19025_6_gram0_right.bind (run row19025Orientation.signs 17 0x605232102153a1525021823021303210215321303210215321303210215321303210)) = box19025_6_gram2_run0 := by decide +kernel

private theorem box19025_6_gram2_run : box19025_6_gram0_right.bind (run row19025Orientation.signs 17 0x605232102153a1525021823021303210215321303210215321303210215321303210) = box19025_6_gram2_run0 :=
  box19025_6_gram2_run0_eq

private def box19025_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_6_gram2_run0 0 0 1 10 (127717358484430) false).map Grid.toRows)
private def box19025_6_gram2_left : Option (Grid 12) := box19025_6_gram2_leftRows.map Grid.ofRows
private theorem box19025_6_gram2_left_eq : splitChild? row19025Orientation.signs box19025_6_gram2_run0 0 0 1 10 (127717358484430) false = box19025_6_gram2_left := by decide +kernel

private def box19025_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_6_gram2_run0 0 0 1 10 (127717358484430) true).map Grid.toRows)
private def box19025_6_gram2_right : Option (Grid 12) := box19025_6_gram2_rightRows.map Grid.ofRows
private theorem box19025_6_gram2_right_eq : splitChild? row19025Orientation.signs box19025_6_gram2_run0 0 0 1 10 (127717358484430) true = box19025_6_gram2_right := by decide +kernel

private def box19025_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_6_gram2_left.bind (run row19025Orientation.signs 29 0x32b8b3a782b686b582b3b2a3ba738253b352ba326532b231a321213063203210a3b763b7b3a7b352a132b2a1ba21a32182302130321021a5b2a1))).map Grid.toRows)
private def box19025_6_gram3_run0 : Option (Grid 12) := box19025_6_gram3_run0Rows.map Grid.ofRows
private theorem box19025_6_gram3_run0_eq : (box19025_6_gram2_left.bind (run row19025Orientation.signs 29 0x32b8b3a782b686b582b3b2a3ba738253b352ba326532b231a321213063203210a3b763b7b3a7b352a132b2a1ba21a32182302130321021a5b2a1)) = box19025_6_gram3_run0 := by decide +kernel

private theorem box19025_6_gram3_run : box19025_6_gram2_left.bind (run row19025Orientation.signs 29 0x32b8b3a782b686b582b3b2a3ba738253b352ba326532b231a321213063203210a3b763b7b3a7b352a132b2a1ba21a32182302130321021a5b2a1) = box19025_6_gram3_run0 :=
  box19025_6_gram3_run0_eq

def box19025_6_gram3 : Tree 12 := .close 29 0x32b8b3a782b686b582b3b2a3ba738253b352ba326532b231a321213063203210a3b763b7b3a7b352a132b2a1ba21a32182302130321021a5b2a1
private theorem box19025_6_gram3_checked : box19025_6_gram3.checkToFrom row19025Orientation.signs (fun _ => false) box19025_6_gram2_left = true :=
  Tree.checkToFrom_close_eq box19025_6_gram3_run (by decide +kernel)

private def box19025_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_6_gram2_right.bind (run row19025Orientation.signs 2 0xba71a051))).map Grid.toRows)
private def box19025_6_gram4_run0 : Option (Grid 12) := box19025_6_gram4_run0Rows.map Grid.ofRows
private theorem box19025_6_gram4_run0_eq : (box19025_6_gram2_right.bind (run row19025Orientation.signs 2 0xba71a051)) = box19025_6_gram4_run0 := by decide +kernel

private theorem box19025_6_gram4_run : box19025_6_gram2_right.bind (run row19025Orientation.signs 2 0xba71a051) = box19025_6_gram4_run0 :=
  box19025_6_gram4_run0_eq

private def box19025_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_6_gram4_run0 0 0 3 10 (-63219962458506) false).map Grid.toRows)
private def box19025_6_gram4_left : Option (Grid 12) := box19025_6_gram4_leftRows.map Grid.ofRows
private theorem box19025_6_gram4_left_eq : splitChild? row19025Orientation.signs box19025_6_gram4_run0 0 0 3 10 (-63219962458506) false = box19025_6_gram4_left := by decide +kernel

private def box19025_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_6_gram4_run0 0 0 3 10 (-63219962458506) true).map Grid.toRows)
private def box19025_6_gram4_right : Option (Grid 12) := box19025_6_gram4_rightRows.map Grid.ofRows
private theorem box19025_6_gram4_right_eq : splitChild? row19025Orientation.signs box19025_6_gram4_run0 0 0 3 10 (-63219962458506) true = box19025_6_gram4_right := by decide +kernel

private def box19025_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_6_gram4_left.bind (run row19025Orientation.signs 32 0xa073a0b2b052ba3270b1a051b03150212130b3a7a2b532b5b1a5ba73b253b052ba32a132b310b3a7a2b5b1a5b2a3ba73b352b052ba32b031b2a3b073b352b231b3a7b1a570a3a073a132))).map Grid.toRows)
private def box19025_6_gram5_run0 : Option (Grid 12) := box19025_6_gram5_run0Rows.map Grid.ofRows
private theorem box19025_6_gram5_run0_eq : (box19025_6_gram4_left.bind (run row19025Orientation.signs 32 0xa073a0b2b052ba3270b1a051b03150212130b3a7a2b532b5b1a5ba73b253b052ba32a132b310b3a7a2b5b1a5b2a3ba73b352b052ba32b031b2a3b073b352b231b3a7b1a570a3a073a132)) = box19025_6_gram5_run0 := by decide +kernel

private def box19025_6_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_6_gram5_run0.bind (run row19025Orientation.signs 5 0xa073a0b2b052ba3270b1))).map Grid.toRows)
private def box19025_6_gram5_run32 : Option (Grid 12) := box19025_6_gram5_run32Rows.map Grid.ofRows
private theorem box19025_6_gram5_run32_eq : (box19025_6_gram5_run0.bind (run row19025Orientation.signs 5 0xa073a0b2b052ba3270b1)) = box19025_6_gram5_run32 := by decide +kernel

private theorem box19025_6_gram5_run : box19025_6_gram4_left.bind (run row19025Orientation.signs 37 0xa073a0b2b052ba3270b1a051b03150212130b3a7a2b532b5b1a5ba73b253b052ba32a132b310b3a7a2b5b1a5b2a3ba73b352b052ba32b031b2a3b073b352b231b3a7b1a570a3a073a132) = box19025_6_gram5_run32 :=
  run_from_eq row19025Orientation.signs 32 5 0xa073a0b2b052ba3270b1a051b03150212130b3a7a2b532b5b1a5ba73b253b052ba32a132b310b3a7a2b5b1a5b2a3ba73b352b052ba32b031b2a3b073b352b231b3a7b1a570a3a073a132 box19025_6_gram5_run0_eq (box19025_6_gram5_run32_eq)

def box19025_6_gram5 : Tree 12 := .close 37 0xa073a0b2b052ba3270b1a051b03150212130b3a7a2b532b5b1a5ba73b253b052ba32a132b310b3a7a2b5b1a5b2a3ba73b352b052ba32b031b2a3b073b352b231b3a7b1a570a3a073a132
private theorem box19025_6_gram5_checked : box19025_6_gram5.checkToFrom row19025Orientation.signs (fun _ => false) box19025_6_gram4_left = true :=
  Tree.checkToFrom_close_eq box19025_6_gram5_run (by decide +kernel)

private theorem box19025_6_gram6_run : box19025_6_gram4_right.bind (run row19025Orientation.signs 0 0x0) = box19025_6_gram4_right :=
  run_from_zero row19025Orientation.signs 0 box19025_6_gram4_right

private def box19025_6_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_6_gram4_right 0 0 1 10 (167045646485736) false).map Grid.toRows)
private def box19025_6_gram6_left : Option (Grid 12) := box19025_6_gram6_leftRows.map Grid.ofRows
private theorem box19025_6_gram6_left_eq : splitChild? row19025Orientation.signs box19025_6_gram4_right 0 0 1 10 (167045646485736) false = box19025_6_gram6_left := by decide +kernel

private def box19025_6_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_6_gram4_right 0 0 1 10 (167045646485736) true).map Grid.toRows)
private def box19025_6_gram6_right : Option (Grid 12) := box19025_6_gram6_rightRows.map Grid.ofRows
private theorem box19025_6_gram6_right_eq : splitChild? row19025Orientation.signs box19025_6_gram4_right 0 0 1 10 (167045646485736) true = box19025_6_gram6_right := by decide +kernel

private def box19025_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_6_gram6_left.bind (run row19025Orientation.signs 2 0xa051ba21))).map Grid.toRows)
private def box19025_6_gram7_run0 : Option (Grid 12) := box19025_6_gram7_run0Rows.map Grid.ofRows
private theorem box19025_6_gram7_run0_eq : (box19025_6_gram6_left.bind (run row19025Orientation.signs 2 0xa051ba21)) = box19025_6_gram7_run0 := by decide +kernel

private theorem box19025_6_gram7_run : box19025_6_gram6_left.bind (run row19025Orientation.signs 2 0xa051ba21) = box19025_6_gram7_run0 :=
  box19025_6_gram7_run0_eq

private def box19025_6_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_6_gram7_run0 0 0 3 10 (-41642035272242) false).map Grid.toRows)
private def box19025_6_gram7_left : Option (Grid 12) := box19025_6_gram7_leftRows.map Grid.ofRows
private theorem box19025_6_gram7_left_eq : splitChild? row19025Orientation.signs box19025_6_gram7_run0 0 0 3 10 (-41642035272242) false = box19025_6_gram7_left := by decide +kernel

private def box19025_6_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_6_gram7_run0 0 0 3 10 (-41642035272242) true).map Grid.toRows)
private def box19025_6_gram7_right : Option (Grid 12) := box19025_6_gram7_rightRows.map Grid.ofRows
private theorem box19025_6_gram7_right_eq : splitChild? row19025Orientation.signs box19025_6_gram7_run0 0 0 3 10 (-41642035272242) true = box19025_6_gram7_right := by decide +kernel

private def box19025_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_6_gram7_left.bind (run row19025Orientation.signs 5 0xa87387b3b352b2a3b3a7))).map Grid.toRows)
private def box19025_6_gram8_run0 : Option (Grid 12) := box19025_6_gram8_run0Rows.map Grid.ofRows
private theorem box19025_6_gram8_run0_eq : (box19025_6_gram7_left.bind (run row19025Orientation.signs 5 0xa87387b3b352b2a3b3a7)) = box19025_6_gram8_run0 := by decide +kernel

private theorem box19025_6_gram8_run : box19025_6_gram7_left.bind (run row19025Orientation.signs 5 0xa87387b3b352b2a3b3a7) = box19025_6_gram8_run0 :=
  box19025_6_gram8_run0_eq

private def box19025_6_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_6_gram8_run0 0 0 1 10 (147381502485083) false).map Grid.toRows)
private def box19025_6_gram8_left : Option (Grid 12) := box19025_6_gram8_leftRows.map Grid.ofRows
private theorem box19025_6_gram8_left_eq : splitChild? row19025Orientation.signs box19025_6_gram8_run0 0 0 1 10 (147381502485083) false = box19025_6_gram8_left := by decide +kernel

private def box19025_6_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_6_gram8_run0 0 0 1 10 (147381502485083) true).map Grid.toRows)
private def box19025_6_gram8_right : Option (Grid 12) := box19025_6_gram8_rightRows.map Grid.ofRows
private theorem box19025_6_gram8_right_eq : splitChild? row19025Orientation.signs box19025_6_gram8_run0 0 0 1 10 (147381502485083) true = box19025_6_gram8_right := by decide +kernel

private def box19025_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_6_gram8_left.bind (run row19025Orientation.signs 32 0x312032b8b3a782b621a58673a273b2638253637272b1ba2172a02130321063b8b1a587b3b2a382a372a370a3ba73b35286a021303210a6b7b3a721a5b2a1a051ba21))).map Grid.toRows)
private def box19025_6_gram9_run0 : Option (Grid 12) := box19025_6_gram9_run0Rows.map Grid.ofRows
private theorem box19025_6_gram9_run0_eq : (box19025_6_gram8_left.bind (run row19025Orientation.signs 32 0x312032b8b3a782b621a58673a273b2638253637272b1ba2172a02130321063b8b1a587b3b2a382a372a370a3ba73b35286a021303210a6b7b3a721a5b2a1a051ba21)) = box19025_6_gram9_run0 := by decide +kernel

private def box19025_6_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_6_gram9_run0.bind (run row19025Orientation.signs 1 0x3120))).map Grid.toRows)
private def box19025_6_gram9_run32 : Option (Grid 12) := box19025_6_gram9_run32Rows.map Grid.ofRows
private theorem box19025_6_gram9_run32_eq : (box19025_6_gram9_run0.bind (run row19025Orientation.signs 1 0x3120)) = box19025_6_gram9_run32 := by decide +kernel

private theorem box19025_6_gram9_run : box19025_6_gram8_left.bind (run row19025Orientation.signs 33 0x312032b8b3a782b621a58673a273b2638253637272b1ba2172a02130321063b8b1a587b3b2a382a372a370a3ba73b35286a021303210a6b7b3a721a5b2a1a051ba21) = box19025_6_gram9_run32 :=
  run_from_eq row19025Orientation.signs 32 1 0x312032b8b3a782b621a58673a273b2638253637272b1ba2172a02130321063b8b1a587b3b2a382a372a370a3ba73b35286a021303210a6b7b3a721a5b2a1a051ba21 box19025_6_gram9_run0_eq (box19025_6_gram9_run32_eq)

def box19025_6_gram9 : Tree 12 := .close 33 0x312032b8b3a782b621a58673a273b2638253637272b1ba2172a02130321063b8b1a587b3b2a382a372a370a3ba73b35286a021303210a6b7b3a721a5b2a1a051ba21
private theorem box19025_6_gram9_checked : box19025_6_gram9.checkToFrom row19025Orientation.signs (fun _ => false) box19025_6_gram8_left = true :=
  Tree.checkToFrom_close_eq box19025_6_gram9_run (by decide +kernel)

private def box19025_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_6_gram8_right.bind (run row19025Orientation.signs 25 0x82b68673637272b182a072a032a0213063b8a2b5b1a587b3b2a372a3ba73b35232a08670a840b3a7b2a370a3ba71a051a031))).map Grid.toRows)
private def box19025_6_gram10_run0 : Option (Grid 12) := box19025_6_gram10_run0Rows.map Grid.ofRows
private theorem box19025_6_gram10_run0_eq : (box19025_6_gram8_right.bind (run row19025Orientation.signs 25 0x82b68673637272b182a072a032a0213063b8a2b5b1a587b3b2a372a3ba73b35232a08670a840b3a7b2a370a3ba71a051a031)) = box19025_6_gram10_run0 := by decide +kernel

private theorem box19025_6_gram10_run : box19025_6_gram8_right.bind (run row19025Orientation.signs 25 0x82b68673637272b182a072a032a0213063b8a2b5b1a587b3b2a372a3ba73b35232a08670a840b3a7b2a370a3ba71a051a031) = box19025_6_gram10_run0 :=
  box19025_6_gram10_run0_eq

def box19025_6_gram10 : Tree 12 := .close 25 0x82b68673637272b182a072a032a0213063b8a2b5b1a587b3b2a372a3ba73b35232a08670a840b3a7b2a370a3ba71a051a031
private theorem box19025_6_gram10_checked : box19025_6_gram10.checkToFrom row19025Orientation.signs (fun _ => false) box19025_6_gram8_right = true :=
  Tree.checkToFrom_close_eq box19025_6_gram10_run (by decide +kernel)

def box19025_6_gram8 : Tree 12 := .split 5 0xa87387b3b352b2a3b3a7 1 10 (147381502485083) box19025_6_gram9 box19025_6_gram10
private theorem box19025_6_gram8_checked : box19025_6_gram8.checkToFrom row19025Orientation.signs (fun _ => false) box19025_6_gram7_left = true :=
  Tree.checkToFrom_split_eq box19025_6_gram8_run box19025_6_gram8_left_eq box19025_6_gram8_right_eq box19025_6_gram9_checked box19025_6_gram10_checked

private def box19025_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_6_gram7_right.bind (run row19025Orientation.signs 4 0xa85372a3a873a253))).map Grid.toRows)
private def box19025_6_gram11_run0 : Option (Grid 12) := box19025_6_gram11_run0Rows.map Grid.ofRows
private theorem box19025_6_gram11_run0_eq : (box19025_6_gram7_right.bind (run row19025Orientation.signs 4 0xa85372a3a873a253)) = box19025_6_gram11_run0 := by decide +kernel

private theorem box19025_6_gram11_run : box19025_6_gram7_right.bind (run row19025Orientation.signs 4 0xa85372a3a873a253) = box19025_6_gram11_run0 :=
  box19025_6_gram11_run0_eq

private def box19025_6_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_6_gram11_run0 0 0 1 10 (147381502485083) false).map Grid.toRows)
private def box19025_6_gram11_left : Option (Grid 12) := box19025_6_gram11_leftRows.map Grid.ofRows
private theorem box19025_6_gram11_left_eq : splitChild? row19025Orientation.signs box19025_6_gram11_run0 0 0 1 10 (147381502485083) false = box19025_6_gram11_left := by decide +kernel

private def box19025_6_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_6_gram11_run0 0 0 1 10 (147381502485083) true).map Grid.toRows)
private def box19025_6_gram11_right : Option (Grid 12) := box19025_6_gram11_rightRows.map Grid.ofRows
private theorem box19025_6_gram11_right_eq : splitChild? row19025Orientation.signs box19025_6_gram11_run0 0 0 1 10 (147381502485083) true = box19025_6_gram11_right := by decide +kernel

private def box19025_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_6_gram11_left.bind (run row19025Orientation.signs 17 0x82b682a3a85353a1b2a132a1a231a321532186a021303210a6b721a332a1a031ba21))).map Grid.toRows)
private def box19025_6_gram12_run0 : Option (Grid 12) := box19025_6_gram12_run0Rows.map Grid.ofRows
private theorem box19025_6_gram12_run0_eq : (box19025_6_gram11_left.bind (run row19025Orientation.signs 17 0x82b682a3a85353a1b2a132a1a231a321532186a021303210a6b721a332a1a031ba21)) = box19025_6_gram12_run0 := by decide +kernel

private theorem box19025_6_gram12_run : box19025_6_gram11_left.bind (run row19025Orientation.signs 17 0x82b682a3a85353a1b2a132a1a231a321532186a021303210a6b721a332a1a031ba21) = box19025_6_gram12_run0 :=
  box19025_6_gram12_run0_eq

def box19025_6_gram12 : Tree 12 := .close 17 0x82b682a3a85353a1b2a132a1a231a321532186a021303210a6b721a332a1a031ba21
private theorem box19025_6_gram12_checked : box19025_6_gram12.checkToFrom row19025Orientation.signs (fun _ => false) box19025_6_gram11_left = true :=
  Tree.checkToFrom_close_eq box19025_6_gram12_run (by decide +kernel)

private def box19025_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_6_gram11_right.bind (run row19025Orientation.signs 27 0x8053538250828052853282b686a032a0a8406052a832a051502132a0213082b6b28565a382a3a253637286a032a0a840a6b7ba71a051))).map Grid.toRows)
private def box19025_6_gram13_run0 : Option (Grid 12) := box19025_6_gram13_run0Rows.map Grid.ofRows
private theorem box19025_6_gram13_run0_eq : (box19025_6_gram11_right.bind (run row19025Orientation.signs 27 0x8053538250828052853282b686a032a0a8406052a832a051502132a0213082b6b28565a382a3a253637286a032a0a840a6b7ba71a051)) = box19025_6_gram13_run0 := by decide +kernel

private theorem box19025_6_gram13_run : box19025_6_gram11_right.bind (run row19025Orientation.signs 27 0x8053538250828052853282b686a032a0a8406052a832a051502132a0213082b6b28565a382a3a253637286a032a0a840a6b7ba71a051) = box19025_6_gram13_run0 :=
  box19025_6_gram13_run0_eq

def box19025_6_gram13 : Tree 12 := .close 27 0x8053538250828052853282b686a032a0a8406052a832a051502132a0213082b6b28565a382a3a253637286a032a0a840a6b7ba71a051
private theorem box19025_6_gram13_checked : box19025_6_gram13.checkToFrom row19025Orientation.signs (fun _ => false) box19025_6_gram11_right = true :=
  Tree.checkToFrom_close_eq box19025_6_gram13_run (by decide +kernel)

def box19025_6_gram11 : Tree 12 := .split 4 0xa85372a3a873a253 1 10 (147381502485083) box19025_6_gram12 box19025_6_gram13
private theorem box19025_6_gram11_checked : box19025_6_gram11.checkToFrom row19025Orientation.signs (fun _ => false) box19025_6_gram7_right = true :=
  Tree.checkToFrom_split_eq box19025_6_gram11_run box19025_6_gram11_left_eq box19025_6_gram11_right_eq box19025_6_gram12_checked box19025_6_gram13_checked

def box19025_6_gram7 : Tree 12 := .split 2 0xa051ba21 3 10 (-41642035272242) box19025_6_gram8 box19025_6_gram11
private theorem box19025_6_gram7_checked : box19025_6_gram7.checkToFrom row19025Orientation.signs (fun _ => false) box19025_6_gram6_left = true :=
  Tree.checkToFrom_split_eq box19025_6_gram7_run box19025_6_gram7_left_eq box19025_6_gram7_right_eq box19025_6_gram8_checked box19025_6_gram11_checked

private def box19025_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_6_gram6_right.bind (run row19025Orientation.signs 3 0xa6b7ba71a051))).map Grid.toRows)
private def box19025_6_gram14_run0 : Option (Grid 12) := box19025_6_gram14_run0Rows.map Grid.ofRows
private theorem box19025_6_gram14_run0_eq : (box19025_6_gram6_right.bind (run row19025Orientation.signs 3 0xa6b7ba71a051)) = box19025_6_gram14_run0 := by decide +kernel

private theorem box19025_6_gram14_run : box19025_6_gram6_right.bind (run row19025Orientation.signs 3 0xa6b7ba71a051) = box19025_6_gram14_run0 :=
  box19025_6_gram14_run0_eq

private def box19025_6_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_6_gram14_run0 0 0 3 10 (-41623513829449) false).map Grid.toRows)
private def box19025_6_gram14_left : Option (Grid 12) := box19025_6_gram14_leftRows.map Grid.ofRows
private theorem box19025_6_gram14_left_eq : splitChild? row19025Orientation.signs box19025_6_gram14_run0 0 0 3 10 (-41623513829449) false = box19025_6_gram14_left := by decide +kernel

private def box19025_6_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_6_gram14_run0 0 0 3 10 (-41623513829449) true).map Grid.toRows)
private def box19025_6_gram14_right : Option (Grid 12) := box19025_6_gram14_rightRows.map Grid.ofRows
private theorem box19025_6_gram14_right_eq : splitChild? row19025Orientation.signs box19025_6_gram14_run0 0 0 3 10 (-41623513829449) true = box19025_6_gram14_right := by decide +kernel

private def box19025_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_6_gram14_left.bind (run row19025Orientation.signs 1 0xa031))).map Grid.toRows)
private def box19025_6_gram15_run0 : Option (Grid 12) := box19025_6_gram15_run0Rows.map Grid.ofRows
private theorem box19025_6_gram15_run0_eq : (box19025_6_gram14_left.bind (run row19025Orientation.signs 1 0xa031)) = box19025_6_gram15_run0 := by decide +kernel

private theorem box19025_6_gram15_run : box19025_6_gram14_left.bind (run row19025Orientation.signs 1 0xa031) = box19025_6_gram15_run0 :=
  box19025_6_gram15_run0_eq

def box19025_6_gram15 : Tree 12 := .close 1 0xa031
private theorem box19025_6_gram15_checked : box19025_6_gram15.checkToFrom row19025Orientation.signs (fun _ => false) box19025_6_gram14_left = true :=
  Tree.checkToFrom_close_eq box19025_6_gram15_run (by decide +kernel)

private def box19025_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_6_gram14_right.bind (run row19025Orientation.signs 12 0x312032a882b6b28586a082a0a85360a2a840a873a253a031))).map Grid.toRows)
private def box19025_6_gram16_run0 : Option (Grid 12) := box19025_6_gram16_run0Rows.map Grid.ofRows
private theorem box19025_6_gram16_run0_eq : (box19025_6_gram14_right.bind (run row19025Orientation.signs 12 0x312032a882b6b28586a082a0a85360a2a840a873a253a031)) = box19025_6_gram16_run0 := by decide +kernel

private theorem box19025_6_gram16_run : box19025_6_gram14_right.bind (run row19025Orientation.signs 12 0x312032a882b6b28586a082a0a85360a2a840a873a253a031) = box19025_6_gram16_run0 :=
  box19025_6_gram16_run0_eq

def box19025_6_gram16 : Tree 12 := .close 12 0x312032a882b6b28586a082a0a85360a2a840a873a253a031
private theorem box19025_6_gram16_checked : box19025_6_gram16.checkToFrom row19025Orientation.signs (fun _ => false) box19025_6_gram14_right = true :=
  Tree.checkToFrom_close_eq box19025_6_gram16_run (by decide +kernel)

def box19025_6_gram14 : Tree 12 := .split 3 0xa6b7ba71a051 3 10 (-41623513829449) box19025_6_gram15 box19025_6_gram16
private theorem box19025_6_gram14_checked : box19025_6_gram14.checkToFrom row19025Orientation.signs (fun _ => false) box19025_6_gram6_right = true :=
  Tree.checkToFrom_split_eq box19025_6_gram14_run box19025_6_gram14_left_eq box19025_6_gram14_right_eq box19025_6_gram15_checked box19025_6_gram16_checked

def box19025_6_gram6 : Tree 12 := .split 0 0x0 1 10 (167045646485736) box19025_6_gram7 box19025_6_gram14
private theorem box19025_6_gram6_checked : box19025_6_gram6.checkToFrom row19025Orientation.signs (fun _ => false) box19025_6_gram4_right = true :=
  Tree.checkToFrom_split_eq box19025_6_gram6_run box19025_6_gram6_left_eq box19025_6_gram6_right_eq box19025_6_gram7_checked box19025_6_gram14_checked

def box19025_6_gram4 : Tree 12 := .split 2 0xba71a051 3 10 (-63219962458506) box19025_6_gram5 box19025_6_gram6
private theorem box19025_6_gram4_checked : box19025_6_gram4.checkToFrom row19025Orientation.signs (fun _ => false) box19025_6_gram2_right = true :=
  Tree.checkToFrom_split_eq box19025_6_gram4_run box19025_6_gram4_left_eq box19025_6_gram4_right_eq box19025_6_gram5_checked box19025_6_gram6_checked

def box19025_6_gram2 : Tree 12 := .split 17 0x605232102153a1525021823021303210215321303210215321303210215321303210 1 10 (127717358484430) box19025_6_gram3 box19025_6_gram4
private theorem box19025_6_gram2_checked : box19025_6_gram2.checkToFrom row19025Orientation.signs (fun _ => false) box19025_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box19025_6_gram2_run box19025_6_gram2_left_eq box19025_6_gram2_right_eq box19025_6_gram3_checked box19025_6_gram4_checked

def box19025_6_gram0 : Tree 12 := .split 19 0x215321303210215321303210215321303210215321303210215321303210a853215321303210 3 10 (-106375816831033) box19025_6_gram1 box19025_6_gram2
private theorem box19025_6_gram0_checked : box19025_6_gram0.checkToFrom row19025Orientation.signs (fun _ => false) box19025_6_start = true :=
  Tree.checkToFrom_split_eq box19025_6_gram0_run box19025_6_gram0_left_eq box19025_6_gram0_right_eq box19025_6_gram1_checked box19025_6_gram2_checked

def box19025_6 : CoherenceTree 12 := .box box19025_6_gram0

theorem box19025_6_checked : box19025_6.withAngles row19025Pattern row19025Orientation.signs row19025Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row19025Pattern) (s := row19025Orientation.signs) (cuts := row19025Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box19025_6_gram0)
    box19025_6_start_eq box19025_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
