module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part66.Row19025Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part66.Row19025Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 19025 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box19025_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row19025Pattern row19025Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box19025_5_start : Option (Grid 12) := box19025_5_startRows.map Grid.ofRows
private theorem box19025_5_start_eq : (some (angleStart row19025Pattern row19025Cuts (205635062673177, 206004498580110))) = box19025_5_start := by decide +kernel

private def box19025_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_5_start.bind (run row19025Orientation.signs 16 0x215321303210215321303210215321303210215321303210215321303210a853))).map Grid.toRows)
private def box19025_5_gram0_run0 : Option (Grid 12) := box19025_5_gram0_run0Rows.map Grid.ofRows
private theorem box19025_5_gram0_run0_eq : (box19025_5_start.bind (run row19025Orientation.signs 16 0x215321303210215321303210215321303210215321303210215321303210a853)) = box19025_5_gram0_run0 := by decide +kernel

private theorem box19025_5_gram0_run : box19025_5_start.bind (run row19025Orientation.signs 16 0x215321303210215321303210215321303210215321303210215321303210a853) = box19025_5_gram0_run0 :=
  box19025_5_gram0_run0_eq

private def box19025_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_5_gram0_run0 0 0 3 10 (-106011607995030) false).map Grid.toRows)
private def box19025_5_gram0_left : Option (Grid 12) := box19025_5_gram0_leftRows.map Grid.ofRows
private theorem box19025_5_gram0_left_eq : splitChild? row19025Orientation.signs box19025_5_gram0_run0 0 0 3 10 (-106011607995030) false = box19025_5_gram0_left := by decide +kernel

private def box19025_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_5_gram0_run0 0 0 3 10 (-106011607995030) true).map Grid.toRows)
private def box19025_5_gram0_right : Option (Grid 12) := box19025_5_gram0_rightRows.map Grid.ofRows
private theorem box19025_5_gram0_right_eq : splitChild? row19025Orientation.signs box19025_5_gram0_run0 0 0 3 10 (-106011607995030) true = box19025_5_gram0_right := by decide +kernel

private def box19025_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_5_gram0_left.bind (run row19025Orientation.signs 11 0xb253b352b2313210b3a721a5ba53a352a13221303210))).map Grid.toRows)
private def box19025_5_gram1_run0 : Option (Grid 12) := box19025_5_gram1_run0Rows.map Grid.ofRows
private theorem box19025_5_gram1_run0_eq : (box19025_5_gram0_left.bind (run row19025Orientation.signs 11 0xb253b352b2313210b3a721a5ba53a352a13221303210)) = box19025_5_gram1_run0 := by decide +kernel

private theorem box19025_5_gram1_run : box19025_5_gram0_left.bind (run row19025Orientation.signs 11 0xb253b352b2313210b3a721a5ba53a352a13221303210) = box19025_5_gram1_run0 :=
  box19025_5_gram1_run0_eq

def box19025_5_gram1 : Tree 12 := .close 11 0xb253b352b2313210b3a721a5ba53a352a13221303210
private theorem box19025_5_gram1_checked : box19025_5_gram1.checkToFrom row19025Orientation.signs (fun _ => false) box19025_5_gram0_left = true :=
  Tree.checkToFrom_close_eq box19025_5_gram1_run (by decide +kernel)

private def box19025_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_5_gram0_right.bind (run row19025Orientation.signs 14 0x3210a15282302130321021536052502121303210a873215321303210))).map Grid.toRows)
private def box19025_5_gram2_run0 : Option (Grid 12) := box19025_5_gram2_run0Rows.map Grid.ofRows
private theorem box19025_5_gram2_run0_eq : (box19025_5_gram0_right.bind (run row19025Orientation.signs 14 0x3210a15282302130321021536052502121303210a873215321303210)) = box19025_5_gram2_run0 := by decide +kernel

private theorem box19025_5_gram2_run : box19025_5_gram0_right.bind (run row19025Orientation.signs 14 0x3210a15282302130321021536052502121303210a873215321303210) = box19025_5_gram2_run0 :=
  box19025_5_gram2_run0_eq

private def box19025_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_5_gram2_run0 0 0 1 10 (127412102854981) false).map Grid.toRows)
private def box19025_5_gram2_left : Option (Grid 12) := box19025_5_gram2_leftRows.map Grid.ofRows
private theorem box19025_5_gram2_left_eq : splitChild? row19025Orientation.signs box19025_5_gram2_run0 0 0 1 10 (127412102854981) false = box19025_5_gram2_left := by decide +kernel

private def box19025_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_5_gram2_run0 0 0 1 10 (127412102854981) true).map Grid.toRows)
private def box19025_5_gram2_right : Option (Grid 12) := box19025_5_gram2_rightRows.map Grid.ofRows
private theorem box19025_5_gram2_right_eq : splitChild? row19025Orientation.signs box19025_5_gram2_run0 0 0 1 10 (127412102854981) true = box19025_5_gram2_right := by decide +kernel

private def box19025_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_5_gram2_left.bind (run row19025Orientation.signs 26 0xb3a2ba62ba32a63232a1a231213063203210a3b763b7b3a7ba73b352b2a1ba21a32121303210a3b7b3a721a5b352b2a1ba21a321))).map Grid.toRows)
private def box19025_5_gram3_run0 : Option (Grid 12) := box19025_5_gram3_run0Rows.map Grid.ofRows
private theorem box19025_5_gram3_run0_eq : (box19025_5_gram2_left.bind (run row19025Orientation.signs 26 0xb3a2ba62ba32a63232a1a231213063203210a3b763b7b3a7ba73b352b2a1ba21a32121303210a3b7b3a721a5b352b2a1ba21a321)) = box19025_5_gram3_run0 := by decide +kernel

private theorem box19025_5_gram3_run : box19025_5_gram2_left.bind (run row19025Orientation.signs 26 0xb3a2ba62ba32a63232a1a231213063203210a3b763b7b3a7ba73b352b2a1ba21a32121303210a3b7b3a721a5b352b2a1ba21a321) = box19025_5_gram3_run0 :=
  box19025_5_gram3_run0_eq

def box19025_5_gram3 : Tree 12 := .close 26 0xb3a2ba62ba32a63232a1a231213063203210a3b763b7b3a7ba73b352b2a1ba21a32121303210a3b7b3a721a5b352b2a1ba21a321
private theorem box19025_5_gram3_checked : box19025_5_gram3.checkToFrom row19025Orientation.signs (fun _ => false) box19025_5_gram2_left = true :=
  Tree.checkToFrom_close_eq box19025_5_gram3_run (by decide +kernel)

private def box19025_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_5_gram2_right.bind (run row19025Orientation.signs 6 0xb352b285825382a0ba71a051))).map Grid.toRows)
private def box19025_5_gram4_run0 : Option (Grid 12) := box19025_5_gram4_run0Rows.map Grid.ofRows
private theorem box19025_5_gram4_run0_eq : (box19025_5_gram2_right.bind (run row19025Orientation.signs 6 0xb352b285825382a0ba71a051)) = box19025_5_gram4_run0 := by decide +kernel

private theorem box19025_5_gram4_run : box19025_5_gram2_right.bind (run row19025Orientation.signs 6 0xb352b285825382a0ba71a051) = box19025_5_gram4_run0 :=
  box19025_5_gram4_run0_eq

private def box19025_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_5_gram4_run0 0 0 3 10 (-62497581116358) false).map Grid.toRows)
private def box19025_5_gram4_left : Option (Grid 12) := box19025_5_gram4_leftRows.map Grid.ofRows
private theorem box19025_5_gram4_left_eq : splitChild? row19025Orientation.signs box19025_5_gram4_run0 0 0 3 10 (-62497581116358) false = box19025_5_gram4_left := by decide +kernel

private def box19025_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_5_gram4_run0 0 0 3 10 (-62497581116358) true).map Grid.toRows)
private def box19025_5_gram4_right : Option (Grid 12) := box19025_5_gram4_rightRows.map Grid.ofRows
private theorem box19025_5_gram4_right_eq : splitChild? row19025Orientation.signs box19025_5_gram4_run0 0 0 3 10 (-62497581116358) true = box19025_5_gram4_right := by decide +kernel

private def box19025_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_5_gram4_left.bind (run row19025Orientation.signs 18 0xa27372b13251213072b532b5b1a5b2a37583ba73b352ba32b3a787b3b2a3ba32b3a7a132))).map Grid.toRows)
private def box19025_5_gram5_run0 : Option (Grid 12) := box19025_5_gram5_run0Rows.map Grid.ofRows
private theorem box19025_5_gram5_run0_eq : (box19025_5_gram4_left.bind (run row19025Orientation.signs 18 0xa27372b13251213072b532b5b1a5b2a37583ba73b352ba32b3a787b3b2a3ba32b3a7a132)) = box19025_5_gram5_run0 := by decide +kernel

private theorem box19025_5_gram5_run : box19025_5_gram4_left.bind (run row19025Orientation.signs 18 0xa27372b13251213072b532b5b1a5b2a37583ba73b352ba32b3a787b3b2a3ba32b3a7a132) = box19025_5_gram5_run0 :=
  box19025_5_gram5_run0_eq

def box19025_5_gram5 : Tree 12 := .close 18 0xa27372b13251213072b532b5b1a5b2a37583ba73b352ba32b3a787b3b2a3ba32b3a7a132
private theorem box19025_5_gram5_checked : box19025_5_gram5.checkToFrom row19025Orientation.signs (fun _ => false) box19025_5_gram4_left = true :=
  Tree.checkToFrom_close_eq box19025_5_gram5_run (by decide +kernel)

private def box19025_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_5_gram4_right.bind (run row19025Orientation.signs 1 0xa873))).map Grid.toRows)
private def box19025_5_gram6_run0 : Option (Grid 12) := box19025_5_gram6_run0Rows.map Grid.ofRows
private theorem box19025_5_gram6_run0_eq : (box19025_5_gram4_right.bind (run row19025Orientation.signs 1 0xa873)) = box19025_5_gram6_run0 := by decide +kernel

private theorem box19025_5_gram6_run : box19025_5_gram4_right.bind (run row19025Orientation.signs 1 0xa873) = box19025_5_gram6_run0 :=
  box19025_5_gram6_run0_eq

private def box19025_5_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_5_gram6_run0 0 0 1 10 (166708300717545) false).map Grid.toRows)
private def box19025_5_gram6_left : Option (Grid 12) := box19025_5_gram6_leftRows.map Grid.ofRows
private theorem box19025_5_gram6_left_eq : splitChild? row19025Orientation.signs box19025_5_gram6_run0 0 0 1 10 (166708300717545) false = box19025_5_gram6_left := by decide +kernel

private def box19025_5_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_5_gram6_run0 0 0 1 10 (166708300717545) true).map Grid.toRows)
private def box19025_5_gram6_right : Option (Grid 12) := box19025_5_gram6_rightRows.map Grid.ofRows
private theorem box19025_5_gram6_right_eq : splitChild? row19025Orientation.signs box19025_5_gram6_run0 0 0 1 10 (166708300717545) true = box19025_5_gram6_right := by decide +kernel

private def box19025_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_5_gram6_left.bind (run row19025Orientation.signs 1 0xba21))).map Grid.toRows)
private def box19025_5_gram7_run0 : Option (Grid 12) := box19025_5_gram7_run0Rows.map Grid.ofRows
private theorem box19025_5_gram7_run0_eq : (box19025_5_gram6_left.bind (run row19025Orientation.signs 1 0xba21)) = box19025_5_gram7_run0 := by decide +kernel

private theorem box19025_5_gram7_run : box19025_5_gram6_left.bind (run row19025Orientation.signs 1 0xba21) = box19025_5_gram7_run0 :=
  box19025_5_gram7_run0_eq

private def box19025_5_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_5_gram7_run0 0 0 3 10 (-40740567677022) false).map Grid.toRows)
private def box19025_5_gram7_left : Option (Grid 12) := box19025_5_gram7_leftRows.map Grid.ofRows
private theorem box19025_5_gram7_left_eq : splitChild? row19025Orientation.signs box19025_5_gram7_run0 0 0 3 10 (-40740567677022) false = box19025_5_gram7_left := by decide +kernel

private def box19025_5_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_5_gram7_run0 0 0 3 10 (-40740567677022) true).map Grid.toRows)
private def box19025_5_gram7_right : Option (Grid 12) := box19025_5_gram7_rightRows.map Grid.ofRows
private theorem box19025_5_gram7_right_eq : splitChild? row19025Orientation.signs box19025_5_gram7_run0 0 0 3 10 (-40740567677022) true = box19025_5_gram7_right := by decide +kernel

private def box19025_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_5_gram7_left.bind (run row19025Orientation.signs 26 0xba73b352b2a3ba73b352b2a3ba73b352b2a3ba73b352b2a3ba73b352b2a3ba73b352b2a3ba73b352b2a3ba73b352b2a3b3a7a853))).map Grid.toRows)
private def box19025_5_gram8_run0 : Option (Grid 12) := box19025_5_gram8_run0Rows.map Grid.ofRows
private theorem box19025_5_gram8_run0_eq : (box19025_5_gram7_left.bind (run row19025Orientation.signs 26 0xba73b352b2a3ba73b352b2a3ba73b352b2a3ba73b352b2a3ba73b352b2a3ba73b352b2a3ba73b352b2a3ba73b352b2a3b3a7a853)) = box19025_5_gram8_run0 := by decide +kernel

private theorem box19025_5_gram8_run : box19025_5_gram7_left.bind (run row19025Orientation.signs 26 0xba73b352b2a3ba73b352b2a3ba73b352b2a3ba73b352b2a3ba73b352b2a3ba73b352b2a3ba73b352b2a3ba73b352b2a3b3a7a853) = box19025_5_gram8_run0 :=
  box19025_5_gram8_run0_eq

private def box19025_5_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_5_gram8_run0 0 0 1 10 (147060201786263) false).map Grid.toRows)
private def box19025_5_gram8_left : Option (Grid 12) := box19025_5_gram8_leftRows.map Grid.ofRows
private theorem box19025_5_gram8_left_eq : splitChild? row19025Orientation.signs box19025_5_gram8_run0 0 0 1 10 (147060201786263) false = box19025_5_gram8_left := by decide +kernel

private def box19025_5_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_5_gram8_run0 0 0 1 10 (147060201786263) true).map Grid.toRows)
private def box19025_5_gram8_right : Option (Grid 12) := box19025_5_gram8_rightRows.map Grid.ofRows
private theorem box19025_5_gram8_right_eq : splitChild? row19025Orientation.signs box19025_5_gram8_run0 0 0 1 10 (147060201786263) true = box19025_5_gram8_right := by decide +kernel

private def box19025_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_5_gram8_left.bind (run row19025Orientation.signs 32 0x32b8b3a782b6b2658673825363727632653263b172b1ba2161b072a06170723021306120b310321063b8b3a7a2b5b1a521a587b3b2a370a3ba73b352b052605270b1a051b231b031ba21502186a021303210a6b7b3a7a2b5b1a521a5ba73b352b052b2a1a051ba21))).map Grid.toRows)
private def box19025_5_gram9_run0 : Option (Grid 12) := box19025_5_gram9_run0Rows.map Grid.ofRows
private theorem box19025_5_gram9_run0_eq : (box19025_5_gram8_left.bind (run row19025Orientation.signs 32 0x32b8b3a782b6b2658673825363727632653263b172b1ba2161b072a06170723021306120b310321063b8b3a7a2b5b1a521a587b3b2a370a3ba73b352b052605270b1a051b231b031ba21502186a021303210a6b7b3a7a2b5b1a521a5ba73b352b052b2a1a051ba21)) = box19025_5_gram9_run0 := by decide +kernel

private def box19025_5_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_5_gram9_run0.bind (run row19025Orientation.signs 20 0x32b8b3a782b6b2658673825363727632653263b172b1ba2161b072a06170723021306120b3103210))).map Grid.toRows)
private def box19025_5_gram9_run32 : Option (Grid 12) := box19025_5_gram9_run32Rows.map Grid.ofRows
private theorem box19025_5_gram9_run32_eq : (box19025_5_gram9_run0.bind (run row19025Orientation.signs 20 0x32b8b3a782b6b2658673825363727632653263b172b1ba2161b072a06170723021306120b3103210)) = box19025_5_gram9_run32 := by decide +kernel

private theorem box19025_5_gram9_run : box19025_5_gram8_left.bind (run row19025Orientation.signs 52 0x32b8b3a782b6b2658673825363727632653263b172b1ba2161b072a06170723021306120b310321063b8b3a7a2b5b1a521a587b3b2a370a3ba73b352b052605270b1a051b231b031ba21502186a021303210a6b7b3a7a2b5b1a521a5ba73b352b052b2a1a051ba21) = box19025_5_gram9_run32 :=
  run_from_eq row19025Orientation.signs 32 20 0x32b8b3a782b6b2658673825363727632653263b172b1ba2161b072a06170723021306120b310321063b8b3a7a2b5b1a521a587b3b2a370a3ba73b352b052605270b1a051b231b031ba21502186a021303210a6b7b3a7a2b5b1a521a5ba73b352b052b2a1a051ba21 box19025_5_gram9_run0_eq (box19025_5_gram9_run32_eq)

def box19025_5_gram9 : Tree 12 := .close 52 0x32b8b3a782b6b2658673825363727632653263b172b1ba2161b072a06170723021306120b310321063b8b3a7a2b5b1a521a587b3b2a370a3ba73b352b052605270b1a051b231b031ba21502186a021303210a6b7b3a7a2b5b1a521a5ba73b352b052b2a1a051ba21
private theorem box19025_5_gram9_checked : box19025_5_gram9.checkToFrom row19025Orientation.signs (fun _ => false) box19025_5_gram8_left = true :=
  Tree.checkToFrom_close_eq box19025_5_gram9_run (by decide +kernel)

private def box19025_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_5_gram8_right.bind (run row19025Orientation.signs 22 0x82b68673637272b182a063b8a2b5b1a587b3b2a372a3ba73b35272a032a08670a840b3a770a3ba71a051a031))).map Grid.toRows)
private def box19025_5_gram10_run0 : Option (Grid 12) := box19025_5_gram10_run0Rows.map Grid.ofRows
private theorem box19025_5_gram10_run0_eq : (box19025_5_gram8_right.bind (run row19025Orientation.signs 22 0x82b68673637272b182a063b8a2b5b1a587b3b2a372a3ba73b35272a032a08670a840b3a770a3ba71a051a031)) = box19025_5_gram10_run0 := by decide +kernel

private theorem box19025_5_gram10_run : box19025_5_gram8_right.bind (run row19025Orientation.signs 22 0x82b68673637272b182a063b8a2b5b1a587b3b2a372a3ba73b35272a032a08670a840b3a770a3ba71a051a031) = box19025_5_gram10_run0 :=
  box19025_5_gram10_run0_eq

def box19025_5_gram10 : Tree 12 := .close 22 0x82b68673637272b182a063b8a2b5b1a587b3b2a372a3ba73b35272a032a08670a840b3a770a3ba71a051a031
private theorem box19025_5_gram10_checked : box19025_5_gram10.checkToFrom row19025Orientation.signs (fun _ => false) box19025_5_gram8_right = true :=
  Tree.checkToFrom_close_eq box19025_5_gram10_run (by decide +kernel)

def box19025_5_gram8 : Tree 12 := .split 26 0xba73b352b2a3ba73b352b2a3ba73b352b2a3ba73b352b2a3ba73b352b2a3ba73b352b2a3ba73b352b2a3ba73b352b2a3b3a7a853 1 10 (147060201786263) box19025_5_gram9 box19025_5_gram10
private theorem box19025_5_gram8_checked : box19025_5_gram8.checkToFrom row19025Orientation.signs (fun _ => false) box19025_5_gram7_left = true :=
  Tree.checkToFrom_split_eq box19025_5_gram8_run box19025_5_gram8_left_eq box19025_5_gram8_right_eq box19025_5_gram9_checked box19025_5_gram10_checked

private def box19025_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_5_gram7_right.bind (run row19025Orientation.signs 2 0xa853a873))).map Grid.toRows)
private def box19025_5_gram11_run0 : Option (Grid 12) := box19025_5_gram11_run0Rows.map Grid.ofRows
private theorem box19025_5_gram11_run0_eq : (box19025_5_gram7_right.bind (run row19025Orientation.signs 2 0xa853a873)) = box19025_5_gram11_run0 := by decide +kernel

private theorem box19025_5_gram11_run : box19025_5_gram7_right.bind (run row19025Orientation.signs 2 0xa853a873) = box19025_5_gram11_run0 :=
  box19025_5_gram11_run0_eq

private def box19025_5_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_5_gram11_run0 0 0 1 10 (147060201786263) false).map Grid.toRows)
private def box19025_5_gram11_left : Option (Grid 12) := box19025_5_gram11_leftRows.map Grid.ofRows
private theorem box19025_5_gram11_left_eq : splitChild? row19025Orientation.signs box19025_5_gram11_run0 0 0 1 10 (147060201786263) false = box19025_5_gram11_left := by decide +kernel

private def box19025_5_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_5_gram11_run0 0 0 1 10 (147060201786263) true).map Grid.toRows)
private def box19025_5_gram11_right : Option (Grid 12) := box19025_5_gram11_rightRows.map Grid.ofRows
private theorem box19025_5_gram11_right_eq : splitChild? row19025Orientation.signs box19025_5_gram11_run0 0 0 1 10 (147060201786263) true = box19025_5_gram11_right := by decide +kernel

private def box19025_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_5_gram11_left.bind (run row19025Orientation.signs 5 0xa152a2312130321021a3))).map Grid.toRows)
private def box19025_5_gram12_run0 : Option (Grid 12) := box19025_5_gram12_run0Rows.map Grid.ofRows
private theorem box19025_5_gram12_run0_eq : (box19025_5_gram11_left.bind (run row19025Orientation.signs 5 0xa152a2312130321021a3)) = box19025_5_gram12_run0 := by decide +kernel

private theorem box19025_5_gram12_run : box19025_5_gram11_left.bind (run row19025Orientation.signs 5 0xa152a2312130321021a3) = box19025_5_gram12_run0 :=
  box19025_5_gram12_run0_eq

def box19025_5_gram12 : Tree 12 := .close 5 0xa152a2312130321021a3
private theorem box19025_5_gram12_checked : box19025_5_gram12.checkToFrom row19025Orientation.signs (fun _ => false) box19025_5_gram11_left = true :=
  Tree.checkToFrom_close_eq box19025_5_gram12_run (by decide +kernel)

private def box19025_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_5_gram11_right.bind (run row19025Orientation.signs 32 0x312032a882b686a36372a83286a032a0a84063b8a672b3526052a83272b1b251a051502132a0213082b6b28582a372a3a253215365a286a032a0a840a6b7b3a7b1a5a253ba71a051))).map Grid.toRows)
private def box19025_5_gram13_run0 : Option (Grid 12) := box19025_5_gram13_run0Rows.map Grid.ofRows
private theorem box19025_5_gram13_run0_eq : (box19025_5_gram11_right.bind (run row19025Orientation.signs 32 0x312032a882b686a36372a83286a032a0a84063b8a672b3526052a83272b1b251a051502132a0213082b6b28582a372a3a253215365a286a032a0a840a6b7b3a7b1a5a253ba71a051)) = box19025_5_gram13_run0 := by decide +kernel

private def box19025_5_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_5_gram13_run0.bind (run row19025Orientation.signs 4 0x312032a882b686a3))).map Grid.toRows)
private def box19025_5_gram13_run32 : Option (Grid 12) := box19025_5_gram13_run32Rows.map Grid.ofRows
private theorem box19025_5_gram13_run32_eq : (box19025_5_gram13_run0.bind (run row19025Orientation.signs 4 0x312032a882b686a3)) = box19025_5_gram13_run32 := by decide +kernel

private theorem box19025_5_gram13_run : box19025_5_gram11_right.bind (run row19025Orientation.signs 36 0x312032a882b686a36372a83286a032a0a84063b8a672b3526052a83272b1b251a051502132a0213082b6b28582a372a3a253215365a286a032a0a840a6b7b3a7b1a5a253ba71a051) = box19025_5_gram13_run32 :=
  run_from_eq row19025Orientation.signs 32 4 0x312032a882b686a36372a83286a032a0a84063b8a672b3526052a83272b1b251a051502132a0213082b6b28582a372a3a253215365a286a032a0a840a6b7b3a7b1a5a253ba71a051 box19025_5_gram13_run0_eq (box19025_5_gram13_run32_eq)

def box19025_5_gram13 : Tree 12 := .close 36 0x312032a882b686a36372a83286a032a0a84063b8a672b3526052a83272b1b251a051502132a0213082b6b28582a372a3a253215365a286a032a0a840a6b7b3a7b1a5a253ba71a051
private theorem box19025_5_gram13_checked : box19025_5_gram13.checkToFrom row19025Orientation.signs (fun _ => false) box19025_5_gram11_right = true :=
  Tree.checkToFrom_close_eq box19025_5_gram13_run (by decide +kernel)

def box19025_5_gram11 : Tree 12 := .split 2 0xa853a873 1 10 (147060201786263) box19025_5_gram12 box19025_5_gram13
private theorem box19025_5_gram11_checked : box19025_5_gram11.checkToFrom row19025Orientation.signs (fun _ => false) box19025_5_gram7_right = true :=
  Tree.checkToFrom_split_eq box19025_5_gram11_run box19025_5_gram11_left_eq box19025_5_gram11_right_eq box19025_5_gram12_checked box19025_5_gram13_checked

def box19025_5_gram7 : Tree 12 := .split 1 0xba21 3 10 (-40740567677022) box19025_5_gram8 box19025_5_gram11
private theorem box19025_5_gram7_checked : box19025_5_gram7.checkToFrom row19025Orientation.signs (fun _ => false) box19025_5_gram6_left = true :=
  Tree.checkToFrom_split_eq box19025_5_gram7_run box19025_5_gram7_left_eq box19025_5_gram7_right_eq box19025_5_gram8_checked box19025_5_gram11_checked

private def box19025_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_5_gram6_right.bind (run row19025Orientation.signs 3 0xa6b7ba71a051))).map Grid.toRows)
private def box19025_5_gram14_run0 : Option (Grid 12) := box19025_5_gram14_run0Rows.map Grid.ofRows
private theorem box19025_5_gram14_run0_eq : (box19025_5_gram6_right.bind (run row19025Orientation.signs 3 0xa6b7ba71a051)) = box19025_5_gram14_run0 := by decide +kernel

private theorem box19025_5_gram14_run : box19025_5_gram6_right.bind (run row19025Orientation.signs 3 0xa6b7ba71a051) = box19025_5_gram14_run0 :=
  box19025_5_gram14_run0_eq

private def box19025_5_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_5_gram14_run0 0 0 3 10 (-40740567677022) false).map Grid.toRows)
private def box19025_5_gram14_left : Option (Grid 12) := box19025_5_gram14_leftRows.map Grid.ofRows
private theorem box19025_5_gram14_left_eq : splitChild? row19025Orientation.signs box19025_5_gram14_run0 0 0 3 10 (-40740567677022) false = box19025_5_gram14_left := by decide +kernel

private def box19025_5_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_5_gram14_run0 0 0 3 10 (-40740567677022) true).map Grid.toRows)
private def box19025_5_gram14_right : Option (Grid 12) := box19025_5_gram14_rightRows.map Grid.ofRows
private theorem box19025_5_gram14_right_eq : splitChild? row19025Orientation.signs box19025_5_gram14_run0 0 0 3 10 (-40740567677022) true = box19025_5_gram14_right := by decide +kernel

private def box19025_5_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_5_gram14_left.bind (run row19025Orientation.signs 1 0xa031))).map Grid.toRows)
private def box19025_5_gram15_run0 : Option (Grid 12) := box19025_5_gram15_run0Rows.map Grid.ofRows
private theorem box19025_5_gram15_run0_eq : (box19025_5_gram14_left.bind (run row19025Orientation.signs 1 0xa031)) = box19025_5_gram15_run0 := by decide +kernel

private theorem box19025_5_gram15_run : box19025_5_gram14_left.bind (run row19025Orientation.signs 1 0xa031) = box19025_5_gram15_run0 :=
  box19025_5_gram15_run0_eq

def box19025_5_gram15 : Tree 12 := .close 1 0xa031
private theorem box19025_5_gram15_checked : box19025_5_gram15.checkToFrom row19025Orientation.signs (fun _ => false) box19025_5_gram14_left = true :=
  Tree.checkToFrom_close_eq box19025_5_gram15_run (by decide +kernel)

private def box19025_5_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_5_gram14_right.bind (run row19025Orientation.signs 12 0x312032a882b6b28586a082a0a85360a2a840a873a253a031))).map Grid.toRows)
private def box19025_5_gram16_run0 : Option (Grid 12) := box19025_5_gram16_run0Rows.map Grid.ofRows
private theorem box19025_5_gram16_run0_eq : (box19025_5_gram14_right.bind (run row19025Orientation.signs 12 0x312032a882b6b28586a082a0a85360a2a840a873a253a031)) = box19025_5_gram16_run0 := by decide +kernel

private theorem box19025_5_gram16_run : box19025_5_gram14_right.bind (run row19025Orientation.signs 12 0x312032a882b6b28586a082a0a85360a2a840a873a253a031) = box19025_5_gram16_run0 :=
  box19025_5_gram16_run0_eq

def box19025_5_gram16 : Tree 12 := .close 12 0x312032a882b6b28586a082a0a85360a2a840a873a253a031
private theorem box19025_5_gram16_checked : box19025_5_gram16.checkToFrom row19025Orientation.signs (fun _ => false) box19025_5_gram14_right = true :=
  Tree.checkToFrom_close_eq box19025_5_gram16_run (by decide +kernel)

def box19025_5_gram14 : Tree 12 := .split 3 0xa6b7ba71a051 3 10 (-40740567677022) box19025_5_gram15 box19025_5_gram16
private theorem box19025_5_gram14_checked : box19025_5_gram14.checkToFrom row19025Orientation.signs (fun _ => false) box19025_5_gram6_right = true :=
  Tree.checkToFrom_split_eq box19025_5_gram14_run box19025_5_gram14_left_eq box19025_5_gram14_right_eq box19025_5_gram15_checked box19025_5_gram16_checked

def box19025_5_gram6 : Tree 12 := .split 1 0xa873 1 10 (166708300717545) box19025_5_gram7 box19025_5_gram14
private theorem box19025_5_gram6_checked : box19025_5_gram6.checkToFrom row19025Orientation.signs (fun _ => false) box19025_5_gram4_right = true :=
  Tree.checkToFrom_split_eq box19025_5_gram6_run box19025_5_gram6_left_eq box19025_5_gram6_right_eq box19025_5_gram7_checked box19025_5_gram14_checked

def box19025_5_gram4 : Tree 12 := .split 6 0xb352b285825382a0ba71a051 3 10 (-62497581116358) box19025_5_gram5 box19025_5_gram6
private theorem box19025_5_gram4_checked : box19025_5_gram4.checkToFrom row19025Orientation.signs (fun _ => false) box19025_5_gram2_right = true :=
  Tree.checkToFrom_split_eq box19025_5_gram4_run box19025_5_gram4_left_eq box19025_5_gram4_right_eq box19025_5_gram5_checked box19025_5_gram6_checked

def box19025_5_gram2 : Tree 12 := .split 14 0x3210a15282302130321021536052502121303210a873215321303210 1 10 (127412102854981) box19025_5_gram3 box19025_5_gram4
private theorem box19025_5_gram2_checked : box19025_5_gram2.checkToFrom row19025Orientation.signs (fun _ => false) box19025_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box19025_5_gram2_run box19025_5_gram2_left_eq box19025_5_gram2_right_eq box19025_5_gram3_checked box19025_5_gram4_checked

def box19025_5_gram0 : Tree 12 := .split 16 0x215321303210215321303210215321303210215321303210215321303210a853 3 10 (-106011607995030) box19025_5_gram1 box19025_5_gram2
private theorem box19025_5_gram0_checked : box19025_5_gram0.checkToFrom row19025Orientation.signs (fun _ => false) box19025_5_start = true :=
  Tree.checkToFrom_split_eq box19025_5_gram0_run box19025_5_gram0_left_eq box19025_5_gram0_right_eq box19025_5_gram1_checked box19025_5_gram2_checked

def box19025_5 : CoherenceTree 12 := .box box19025_5_gram0

theorem box19025_5_checked : box19025_5.withAngles row19025Pattern row19025Orientation.signs row19025Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row19025Pattern) (s := row19025Orientation.signs) (cuts := row19025Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box19025_5_gram0)
    box19025_5_start_eq box19025_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
