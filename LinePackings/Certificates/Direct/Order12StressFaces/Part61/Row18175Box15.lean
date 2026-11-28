module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part61.Row18175Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part61.Row18175Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 18175 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box18175_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row18175Pattern row18175Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box18175_15_start : Option (Grid 12) := box18175_15_startRows.map Grid.ofRows
private theorem box18175_15_start_eq : (some (angleStart row18175Pattern row18175Cuts (209329421742506, 209698857649439))) = box18175_15_start := by decide +kernel

private theorem box18175_15_gram0_run : box18175_15_start.bind (run row18175Orientation.signs 0 0x0) = box18175_15_start :=
  run_from_zero row18175Orientation.signs 0 box18175_15_start

private def box18175_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_15_start 0 0 1 10 (130442604357949) false).map Grid.toRows)
private def box18175_15_gram0_left : Option (Grid 12) := box18175_15_gram0_leftRows.map Grid.ofRows
private theorem box18175_15_gram0_left_eq : splitChild? row18175Orientation.signs box18175_15_start 0 0 1 10 (130442604357949) false = box18175_15_gram0_left := by decide +kernel

private def box18175_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_15_start 0 0 1 10 (130442604357949) true).map Grid.toRows)
private def box18175_15_gram0_right : Option (Grid 12) := box18175_15_gram0_rightRows.map Grid.ofRows
private theorem box18175_15_gram0_right_eq : splitChild? row18175Orientation.signs box18175_15_start 0 0 1 10 (130442604357949) true = box18175_15_gram0_right := by decide +kernel

private def box18175_15_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_15_gram0_left.bind (run row18175Orientation.signs 14 0xa3b7ba21b352b2a121303210a15221303210213032102130321021a5))).map Grid.toRows)
private def box18175_15_gram1_run0 : Option (Grid 12) := box18175_15_gram1_run0Rows.map Grid.ofRows
private theorem box18175_15_gram1_run0_eq : (box18175_15_gram0_left.bind (run row18175Orientation.signs 14 0xa3b7ba21b352b2a121303210a15221303210213032102130321021a5)) = box18175_15_gram1_run0 := by decide +kernel

private theorem box18175_15_gram1_run : box18175_15_gram0_left.bind (run row18175Orientation.signs 14 0xa3b7ba21b352b2a121303210a15221303210213032102130321021a5) = box18175_15_gram1_run0 :=
  box18175_15_gram1_run0_eq

private def box18175_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_15_gram1_run0 0 0 1 10 (99632793038962) false).map Grid.toRows)
private def box18175_15_gram1_left : Option (Grid 12) := box18175_15_gram1_leftRows.map Grid.ofRows
private theorem box18175_15_gram1_left_eq : splitChild? row18175Orientation.signs box18175_15_gram1_run0 0 0 1 10 (99632793038962) false = box18175_15_gram1_left := by decide +kernel

private def box18175_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_15_gram1_run0 0 0 1 10 (99632793038962) true).map Grid.toRows)
private def box18175_15_gram1_right : Option (Grid 12) := box18175_15_gram1_rightRows.map Grid.ofRows
private theorem box18175_15_gram1_right_eq : splitChild? row18175Orientation.signs box18175_15_gram1_run0 0 0 1 10 (99632793038962) true = box18175_15_gram1_right := by decide +kernel

private def box18175_15_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_15_gram1_left.bind (run row18175Orientation.signs 4 0xa152a251a231a321))).map Grid.toRows)
private def box18175_15_gram2_run0 : Option (Grid 12) := box18175_15_gram2_run0Rows.map Grid.ofRows
private theorem box18175_15_gram2_run0_eq : (box18175_15_gram1_left.bind (run row18175Orientation.signs 4 0xa152a251a231a321)) = box18175_15_gram2_run0 := by decide +kernel

private theorem box18175_15_gram2_run : box18175_15_gram1_left.bind (run row18175Orientation.signs 4 0xa152a251a231a321) = box18175_15_gram2_run0 :=
  box18175_15_gram2_run0_eq

def box18175_15_gram2 : Tree 12 := .close 4 0xa152a251a231a321
private theorem box18175_15_gram2_checked : box18175_15_gram2.checkToFrom row18175Orientation.signs (fun _ => false) box18175_15_gram1_left = true :=
  Tree.checkToFrom_close_eq box18175_15_gram2_run (by decide +kernel)

private def box18175_15_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_15_gram1_right.bind (run row18175Orientation.signs 4 0xa3b7b3a7ba21a321))).map Grid.toRows)
private def box18175_15_gram3_run0 : Option (Grid 12) := box18175_15_gram3_run0Rows.map Grid.ofRows
private theorem box18175_15_gram3_run0_eq : (box18175_15_gram1_right.bind (run row18175Orientation.signs 4 0xa3b7b3a7ba21a321)) = box18175_15_gram3_run0 := by decide +kernel

private theorem box18175_15_gram3_run : box18175_15_gram1_right.bind (run row18175Orientation.signs 4 0xa3b7b3a7ba21a321) = box18175_15_gram3_run0 :=
  box18175_15_gram3_run0_eq

private def box18175_15_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_15_gram3_run0 0 0 3 10 (-63344940209505) false).map Grid.toRows)
private def box18175_15_gram3_left : Option (Grid 12) := box18175_15_gram3_leftRows.map Grid.ofRows
private theorem box18175_15_gram3_left_eq : splitChild? row18175Orientation.signs box18175_15_gram3_run0 0 0 3 10 (-63344940209505) false = box18175_15_gram3_left := by decide +kernel

private def box18175_15_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_15_gram3_run0 0 0 3 10 (-63344940209505) true).map Grid.toRows)
private def box18175_15_gram3_right : Option (Grid 12) := box18175_15_gram3_rightRows.map Grid.ofRows
private theorem box18175_15_gram3_right_eq : splitChild? row18175Orientation.signs box18175_15_gram3_run0 0 0 3 10 (-63344940209505) true = box18175_15_gram3_right := by decide +kernel

private def box18175_15_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_15_gram3_left.bind (run row18175Orientation.signs 9 0xba73b352ba32b231a3b7b3a7a2b5b1a5ba73))).map Grid.toRows)
private def box18175_15_gram4_run0 : Option (Grid 12) := box18175_15_gram4_run0Rows.map Grid.ofRows
private theorem box18175_15_gram4_run0_eq : (box18175_15_gram3_left.bind (run row18175Orientation.signs 9 0xba73b352ba32b231a3b7b3a7a2b5b1a5ba73)) = box18175_15_gram4_run0 := by decide +kernel

private theorem box18175_15_gram4_run : box18175_15_gram3_left.bind (run row18175Orientation.signs 9 0xba73b352ba32b231a3b7b3a7a2b5b1a5ba73) = box18175_15_gram4_run0 :=
  box18175_15_gram4_run0_eq

def box18175_15_gram4 : Tree 12 := .close 9 0xba73b352ba32b231a3b7b3a7a2b5b1a5ba73
private theorem box18175_15_gram4_checked : box18175_15_gram4.checkToFrom row18175Orientation.signs (fun _ => false) box18175_15_gram3_left = true :=
  Tree.checkToFrom_close_eq box18175_15_gram4_run (by decide +kernel)

private def box18175_15_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_15_gram3_right.bind (run row18175Orientation.signs 19 0x32b1b2313210b3a7b1a521a5ba73b352a132b2a1a251a231ba21a3212130321021a5a132a231))).map Grid.toRows)
private def box18175_15_gram5_run0 : Option (Grid 12) := box18175_15_gram5_run0Rows.map Grid.ofRows
private theorem box18175_15_gram5_run0_eq : (box18175_15_gram3_right.bind (run row18175Orientation.signs 19 0x32b1b2313210b3a7b1a521a5ba73b352a132b2a1a251a231ba21a3212130321021a5a132a231)) = box18175_15_gram5_run0 := by decide +kernel

private theorem box18175_15_gram5_run : box18175_15_gram3_right.bind (run row18175Orientation.signs 19 0x32b1b2313210b3a7b1a521a5ba73b352a132b2a1a251a231ba21a3212130321021a5a132a231) = box18175_15_gram5_run0 :=
  box18175_15_gram5_run0_eq

def box18175_15_gram5 : Tree 12 := .close 19 0x32b1b2313210b3a7b1a521a5ba73b352a132b2a1a251a231ba21a3212130321021a5a132a231
private theorem box18175_15_gram5_checked : box18175_15_gram5.checkToFrom row18175Orientation.signs (fun _ => false) box18175_15_gram3_right = true :=
  Tree.checkToFrom_close_eq box18175_15_gram5_run (by decide +kernel)

def box18175_15_gram3 : Tree 12 := .split 4 0xa3b7b3a7ba21a321 3 10 (-63344940209505) box18175_15_gram4 box18175_15_gram5
private theorem box18175_15_gram3_checked : box18175_15_gram3.checkToFrom row18175Orientation.signs (fun _ => false) box18175_15_gram1_right = true :=
  Tree.checkToFrom_split_eq box18175_15_gram3_run box18175_15_gram3_left_eq box18175_15_gram3_right_eq box18175_15_gram4_checked box18175_15_gram5_checked

def box18175_15_gram1 : Tree 12 := .split 14 0xa3b7ba21b352b2a121303210a15221303210213032102130321021a5 1 10 (99632793038962) box18175_15_gram2 box18175_15_gram3
private theorem box18175_15_gram1_checked : box18175_15_gram1.checkToFrom row18175Orientation.signs (fun _ => false) box18175_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box18175_15_gram1_run box18175_15_gram1_left_eq box18175_15_gram1_right_eq box18175_15_gram2_checked box18175_15_gram3_checked

private def box18175_15_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_15_gram0_right.bind (run row18175Orientation.signs 9 0x50212130321021533210ba71a34121303210))).map Grid.toRows)
private def box18175_15_gram6_run0 : Option (Grid 12) := box18175_15_gram6_run0Rows.map Grid.ofRows
private theorem box18175_15_gram6_run0_eq : (box18175_15_gram0_right.bind (run row18175Orientation.signs 9 0x50212130321021533210ba71a34121303210)) = box18175_15_gram6_run0 := by decide +kernel

private theorem box18175_15_gram6_run : box18175_15_gram0_right.bind (run row18175Orientation.signs 9 0x50212130321021533210ba71a34121303210) = box18175_15_gram6_run0 :=
  box18175_15_gram6_run0_eq

private def box18175_15_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_15_gram6_run0 0 0 3 10 (-69595834642060) false).map Grid.toRows)
private def box18175_15_gram6_left : Option (Grid 12) := box18175_15_gram6_leftRows.map Grid.ofRows
private theorem box18175_15_gram6_left_eq : splitChild? row18175Orientation.signs box18175_15_gram6_run0 0 0 3 10 (-69595834642060) false = box18175_15_gram6_left := by decide +kernel

private def box18175_15_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_15_gram6_run0 0 0 3 10 (-69595834642060) true).map Grid.toRows)
private def box18175_15_gram6_right : Option (Grid 12) := box18175_15_gram6_rightRows.map Grid.ofRows
private theorem box18175_15_gram6_right_eq : splitChild? row18175Orientation.signs box18175_15_gram6_run0 0 0 3 10 (-69595834642060) true = box18175_15_gram6_right := by decide +kernel

private def box18175_15_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_15_gram6_left.bind (run row18175Orientation.signs 32 0x52b3b2a3ba73a273a253a372b352ba3272b153a1a341a43172a032a02130b310b21072b521a571a370a37543a143b05275b154a1a341a041a431b231b03132a021a0a3407430a130b3a7b0a7b1a570a3a143a043a431a031))).map Grid.toRows)
private def box18175_15_gram7_run0 : Option (Grid 12) := box18175_15_gram7_run0Rows.map Grid.ofRows
private theorem box18175_15_gram7_run0_eq : (box18175_15_gram6_left.bind (run row18175Orientation.signs 32 0x52b3b2a3ba73a273a253a372b352ba3272b153a1a341a43172a032a02130b310b21072b521a571a370a37543a143b05275b154a1a341a041a431b231b03132a021a0a3407430a130b3a7b0a7b1a570a3a143a043a431a031)) = box18175_15_gram7_run0 := by decide +kernel

private def box18175_15_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_15_gram7_run0.bind (run row18175Orientation.signs 12 0x52b3b2a3ba73a273a253a372b352ba3272b153a1a341a431))).map Grid.toRows)
private def box18175_15_gram7_run32 : Option (Grid 12) := box18175_15_gram7_run32Rows.map Grid.ofRows
private theorem box18175_15_gram7_run32_eq : (box18175_15_gram7_run0.bind (run row18175Orientation.signs 12 0x52b3b2a3ba73a273a253a372b352ba3272b153a1a341a431)) = box18175_15_gram7_run32 := by decide +kernel

private theorem box18175_15_gram7_run : box18175_15_gram6_left.bind (run row18175Orientation.signs 44 0x52b3b2a3ba73a273a253a372b352ba3272b153a1a341a43172a032a02130b310b21072b521a571a370a37543a143b05275b154a1a341a041a431b231b03132a021a0a3407430a130b3a7b0a7b1a570a3a143a043a431a031) = box18175_15_gram7_run32 :=
  run_from_eq row18175Orientation.signs 32 12 0x52b3b2a3ba73a273a253a372b352ba3272b153a1a341a43172a032a02130b310b21072b521a571a370a37543a143b05275b154a1a341a041a431b231b03132a021a0a3407430a130b3a7b0a7b1a570a3a143a043a431a031 box18175_15_gram7_run0_eq (box18175_15_gram7_run32_eq)

def box18175_15_gram7 : Tree 12 := .close 44 0x52b3b2a3ba73a273a253a372b352ba3272b153a1a341a43172a032a02130b310b21072b521a571a370a37543a143b05275b154a1a341a041a431b231b03132a021a0a3407430a130b3a7b0a7b1a570a3a143a043a431a031
private theorem box18175_15_gram7_checked : box18175_15_gram7.checkToFrom row18175Orientation.signs (fun _ => false) box18175_15_gram6_left = true :=
  Tree.checkToFrom_close_eq box18175_15_gram7_run (by decide +kernel)

private theorem box18175_15_gram8_run : box18175_15_gram6_right.bind (run row18175Orientation.signs 0 0x0) = box18175_15_gram6_right :=
  run_from_zero row18175Orientation.signs 0 box18175_15_gram6_right

private def box18175_15_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_15_gram6_right 0 0 1 10 (170070731003694) false).map Grid.toRows)
private def box18175_15_gram8_left : Option (Grid 12) := box18175_15_gram8_leftRows.map Grid.ofRows
private theorem box18175_15_gram8_left_eq : splitChild? row18175Orientation.signs box18175_15_gram6_right 0 0 1 10 (170070731003694) false = box18175_15_gram8_left := by decide +kernel

private def box18175_15_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_15_gram6_right 0 0 1 10 (170070731003694) true).map Grid.toRows)
private def box18175_15_gram8_right : Option (Grid 12) := box18175_15_gram8_rightRows.map Grid.ofRows
private theorem box18175_15_gram8_right_eq : splitChild? row18175Orientation.signs box18175_15_gram6_right 0 0 1 10 (170070731003694) true = box18175_15_gram8_right := by decide +kernel

private theorem box18175_15_gram9_run : box18175_15_gram8_left.bind (run row18175Orientation.signs 0 0x0) = box18175_15_gram8_left :=
  run_from_zero row18175Orientation.signs 0 box18175_15_gram8_left

private def box18175_15_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_15_gram8_left 0 0 3 10 (-49736103297831) false).map Grid.toRows)
private def box18175_15_gram9_left : Option (Grid 12) := box18175_15_gram9_leftRows.map Grid.ofRows
private theorem box18175_15_gram9_left_eq : splitChild? row18175Orientation.signs box18175_15_gram8_left 0 0 3 10 (-49736103297831) false = box18175_15_gram9_left := by decide +kernel

private def box18175_15_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_15_gram8_left 0 0 3 10 (-49736103297831) true).map Grid.toRows)
private def box18175_15_gram9_right : Option (Grid 12) := box18175_15_gram9_rightRows.map Grid.ofRows
private theorem box18175_15_gram9_right_eq : splitChild? row18175Orientation.signs box18175_15_gram8_left 0 0 3 10 (-49736103297831) true = box18175_15_gram9_right := by decide +kernel

private def box18175_15_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_15_gram9_left.bind (run row18175Orientation.signs 1 0xb3a7))).map Grid.toRows)
private def box18175_15_gram10_run0 : Option (Grid 12) := box18175_15_gram10_run0Rows.map Grid.ofRows
private theorem box18175_15_gram10_run0_eq : (box18175_15_gram9_left.bind (run row18175Orientation.signs 1 0xb3a7)) = box18175_15_gram10_run0 := by decide +kernel

private theorem box18175_15_gram10_run : box18175_15_gram9_left.bind (run row18175Orientation.signs 1 0xb3a7) = box18175_15_gram10_run0 :=
  box18175_15_gram10_run0_eq

private def box18175_15_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_15_gram10_run0 0 0 1 10 (150256667680821) false).map Grid.toRows)
private def box18175_15_gram10_left : Option (Grid 12) := box18175_15_gram10_leftRows.map Grid.ofRows
private theorem box18175_15_gram10_left_eq : splitChild? row18175Orientation.signs box18175_15_gram10_run0 0 0 1 10 (150256667680821) false = box18175_15_gram10_left := by decide +kernel

private def box18175_15_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_15_gram10_run0 0 0 1 10 (150256667680821) true).map Grid.toRows)
private def box18175_15_gram10_right : Option (Grid 12) := box18175_15_gram10_rightRows.map Grid.ofRows
private theorem box18175_15_gram10_right_eq : splitChild? row18175Orientation.signs box18175_15_gram10_run0 0 0 1 10 (150256667680821) true = box18175_15_gram10_right := by decide +kernel

private def box18175_15_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_15_gram10_left.bind (run row18175Orientation.signs 13 0x3210213032102130321072a02130321021a570a3a051a041a431))).map Grid.toRows)
private def box18175_15_gram11_run0 : Option (Grid 12) := box18175_15_gram11_run0Rows.map Grid.ofRows
private theorem box18175_15_gram11_run0_eq : (box18175_15_gram10_left.bind (run row18175Orientation.signs 13 0x3210213032102130321072a02130321021a570a3a051a041a431)) = box18175_15_gram11_run0 := by decide +kernel

private theorem box18175_15_gram11_run : box18175_15_gram10_left.bind (run row18175Orientation.signs 13 0x3210213032102130321072a02130321021a570a3a051a041a431) = box18175_15_gram11_run0 :=
  box18175_15_gram11_run0_eq

private def box18175_15_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_15_gram11_run0 0 0 3 10 (-59665968969946) false).map Grid.toRows)
private def box18175_15_gram11_left : Option (Grid 12) := box18175_15_gram11_leftRows.map Grid.ofRows
private theorem box18175_15_gram11_left_eq : splitChild? row18175Orientation.signs box18175_15_gram11_run0 0 0 3 10 (-59665968969946) false = box18175_15_gram11_left := by decide +kernel

private def box18175_15_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_15_gram11_run0 0 0 3 10 (-59665968969946) true).map Grid.toRows)
private def box18175_15_gram11_right : Option (Grid 12) := box18175_15_gram11_rightRows.map Grid.ofRows
private theorem box18175_15_gram11_right_eq : splitChild? row18175Orientation.signs box18175_15_gram11_run0 0 0 3 10 (-59665968969946) true = box18175_15_gram11_right := by decide +kernel

private def box18175_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_15_gram11_left.bind (run row18175Orientation.signs 32 0x829692a3a273987287b182b172b1321021b8b2a7a2b5b1a5ba73b35272b18271b3a7b2a772b5b1a5b2a372a3754387b17430721097a375a374a392a371a370a3a04354a1a431a031))).map Grid.toRows)
private def box18175_15_gram12_run0 : Option (Grid 12) := box18175_15_gram12_run0Rows.map Grid.ofRows
private theorem box18175_15_gram12_run0_eq : (box18175_15_gram11_left.bind (run row18175Orientation.signs 32 0x829692a3a273987287b182b172b1321021b8b2a7a2b5b1a5ba73b35272b18271b3a7b2a772b5b1a5b2a372a3754387b17430721097a375a374a392a371a370a3a04354a1a431a031)) = box18175_15_gram12_run0 := by decide +kernel

private def box18175_15_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_15_gram12_run0.bind (run row18175Orientation.signs 4 0x829692a3a2739872))).map Grid.toRows)
private def box18175_15_gram12_run32 : Option (Grid 12) := box18175_15_gram12_run32Rows.map Grid.ofRows
private theorem box18175_15_gram12_run32_eq : (box18175_15_gram12_run0.bind (run row18175Orientation.signs 4 0x829692a3a2739872)) = box18175_15_gram12_run32 := by decide +kernel

private theorem box18175_15_gram12_run : box18175_15_gram11_left.bind (run row18175Orientation.signs 36 0x829692a3a273987287b182b172b1321021b8b2a7a2b5b1a5ba73b35272b18271b3a7b2a772b5b1a5b2a372a3754387b17430721097a375a374a392a371a370a3a04354a1a431a031) = box18175_15_gram12_run32 :=
  run_from_eq row18175Orientation.signs 32 4 0x829692a3a273987287b182b172b1321021b8b2a7a2b5b1a5ba73b35272b18271b3a7b2a772b5b1a5b2a372a3754387b17430721097a375a374a392a371a370a3a04354a1a431a031 box18175_15_gram12_run0_eq (box18175_15_gram12_run32_eq)

def box18175_15_gram12 : Tree 12 := .close 36 0x829692a3a273987287b182b172b1321021b8b2a7a2b5b1a5ba73b35272b18271b3a7b2a772b5b1a5b2a372a3754387b17430721097a375a374a392a371a370a3a04354a1a431a031
private theorem box18175_15_gram12_checked : box18175_15_gram12.checkToFrom row18175Orientation.signs (fun _ => false) box18175_15_gram11_left = true :=
  Tree.checkToFrom_close_eq box18175_15_gram12_run (by decide +kernel)

private def box18175_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_15_gram11_right.bind (run row18175Orientation.signs 2 0x97a372a3))).map Grid.toRows)
private def box18175_15_gram13_run0 : Option (Grid 12) := box18175_15_gram13_run0Rows.map Grid.ofRows
private theorem box18175_15_gram13_run0_eq : (box18175_15_gram11_right.bind (run row18175Orientation.signs 2 0x97a372a3)) = box18175_15_gram13_run0 := by decide +kernel

private theorem box18175_15_gram13_run : box18175_15_gram11_right.bind (run row18175Orientation.signs 2 0x97a372a3) = box18175_15_gram13_run0 :=
  box18175_15_gram13_run0_eq

private def box18175_15_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_15_gram13_run0 0 0 1 10 (140349636019385) false).map Grid.toRows)
private def box18175_15_gram13_left : Option (Grid 12) := box18175_15_gram13_leftRows.map Grid.ofRows
private theorem box18175_15_gram13_left_eq : splitChild? row18175Orientation.signs box18175_15_gram13_run0 0 0 1 10 (140349636019385) false = box18175_15_gram13_left := by decide +kernel

private def box18175_15_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_15_gram13_run0 0 0 1 10 (140349636019385) true).map Grid.toRows)
private def box18175_15_gram13_right : Option (Grid 12) := box18175_15_gram13_rightRows.map Grid.ofRows
private theorem box18175_15_gram13_right_eq : splitChild? row18175Orientation.signs box18175_15_gram13_run0 0 0 1 10 (140349636019385) true = box18175_15_gram13_right := by decide +kernel

private def box18175_15_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_15_gram13_left.bind (run row18175Orientation.signs 32 0x421042b821b8b2a78296a2b5b4a5b1a592a372a3ba739872b35287b182b172b1b431ba21214021304210321042b8b3a7b2a7a2b5b4a5b1a592a372a3ba73b352b2a18271b43142a02130721042103210b3a7b1a570a3b35287b172b1b2a1a051ba21502121303210b1a521a554a1))).map Grid.toRows)
private def box18175_15_gram14_run0 : Option (Grid 12) := box18175_15_gram14_run0Rows.map Grid.ofRows
private theorem box18175_15_gram14_run0_eq : (box18175_15_gram13_left.bind (run row18175Orientation.signs 32 0x421042b821b8b2a78296a2b5b4a5b1a592a372a3ba739872b35287b182b172b1b431ba21214021304210321042b8b3a7b2a7a2b5b4a5b1a592a372a3ba73b352b2a18271b43142a02130721042103210b3a7b1a570a3b35287b172b1b2a1a051ba21502121303210b1a521a554a1)) = box18175_15_gram14_run0 := by decide +kernel

private def box18175_15_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_15_gram14_run0.bind (run row18175Orientation.signs 23 0x421042b821b8b2a78296a2b5b4a5b1a592a372a3ba739872b35287b182b172b1b431ba21214021304210321042b8))).map Grid.toRows)
private def box18175_15_gram14_run32 : Option (Grid 12) := box18175_15_gram14_run32Rows.map Grid.ofRows
private theorem box18175_15_gram14_run32_eq : (box18175_15_gram14_run0.bind (run row18175Orientation.signs 23 0x421042b821b8b2a78296a2b5b4a5b1a592a372a3ba739872b35287b182b172b1b431ba21214021304210321042b8)) = box18175_15_gram14_run32 := by decide +kernel

private theorem box18175_15_gram14_run : box18175_15_gram13_left.bind (run row18175Orientation.signs 55 0x421042b821b8b2a78296a2b5b4a5b1a592a372a3ba739872b35287b182b172b1b431ba21214021304210321042b8b3a7b2a7a2b5b4a5b1a592a372a3ba73b352b2a18271b43142a02130721042103210b3a7b1a570a3b35287b172b1b2a1a051ba21502121303210b1a521a554a1) = box18175_15_gram14_run32 :=
  run_from_eq row18175Orientation.signs 32 23 0x421042b821b8b2a78296a2b5b4a5b1a592a372a3ba739872b35287b182b172b1b431ba21214021304210321042b8b3a7b2a7a2b5b4a5b1a592a372a3ba73b352b2a18271b43142a02130721042103210b3a7b1a570a3b35287b172b1b2a1a051ba21502121303210b1a521a554a1 box18175_15_gram14_run0_eq (box18175_15_gram14_run32_eq)

def box18175_15_gram14 : Tree 12 := .close 55 0x421042b821b8b2a78296a2b5b4a5b1a592a372a3ba739872b35287b182b172b1b431ba21214021304210321042b8b3a7b2a7a2b5b4a5b1a592a372a3ba73b352b2a18271b43142a02130721042103210b3a7b1a570a3b35287b172b1b2a1a051ba21502121303210b1a521a554a1
private theorem box18175_15_gram14_checked : box18175_15_gram14.checkToFrom row18175Orientation.signs (fun _ => false) box18175_15_gram13_left = true :=
  Tree.checkToFrom_close_eq box18175_15_gram14_run (by decide +kernel)

private def box18175_15_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_15_gram13_right.bind (run row18175Orientation.signs 25 0x829692a3a273987272b1b271827121303210218792a372a387b172b1827132a07210b1a5b2a371a370a3ba71a051a041a431))).map Grid.toRows)
private def box18175_15_gram15_run0 : Option (Grid 12) := box18175_15_gram15_run0Rows.map Grid.ofRows
private theorem box18175_15_gram15_run0_eq : (box18175_15_gram13_right.bind (run row18175Orientation.signs 25 0x829692a3a273987272b1b271827121303210218792a372a387b172b1827132a07210b1a5b2a371a370a3ba71a051a041a431)) = box18175_15_gram15_run0 := by decide +kernel

private theorem box18175_15_gram15_run : box18175_15_gram13_right.bind (run row18175Orientation.signs 25 0x829692a3a273987272b1b271827121303210218792a372a387b172b1827132a07210b1a5b2a371a370a3ba71a051a041a431) = box18175_15_gram15_run0 :=
  box18175_15_gram15_run0_eq

def box18175_15_gram15 : Tree 12 := .close 25 0x829692a3a273987272b1b271827121303210218792a372a387b172b1827132a07210b1a5b2a371a370a3ba71a051a041a431
private theorem box18175_15_gram15_checked : box18175_15_gram15.checkToFrom row18175Orientation.signs (fun _ => false) box18175_15_gram13_right = true :=
  Tree.checkToFrom_close_eq box18175_15_gram15_run (by decide +kernel)

def box18175_15_gram13 : Tree 12 := .split 2 0x97a372a3 1 10 (140349636019385) box18175_15_gram14 box18175_15_gram15
private theorem box18175_15_gram13_checked : box18175_15_gram13.checkToFrom row18175Orientation.signs (fun _ => false) box18175_15_gram11_right = true :=
  Tree.checkToFrom_split_eq box18175_15_gram13_run box18175_15_gram13_left_eq box18175_15_gram13_right_eq box18175_15_gram14_checked box18175_15_gram15_checked

def box18175_15_gram11 : Tree 12 := .split 13 0x3210213032102130321072a02130321021a570a3a051a041a431 3 10 (-59665968969946) box18175_15_gram12 box18175_15_gram13
private theorem box18175_15_gram11_checked : box18175_15_gram11.checkToFrom row18175Orientation.signs (fun _ => false) box18175_15_gram10_left = true :=
  Tree.checkToFrom_split_eq box18175_15_gram11_run box18175_15_gram11_left_eq box18175_15_gram11_right_eq box18175_15_gram12_checked box18175_15_gram13_checked

private def box18175_15_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_15_gram10_right.bind (run row18175Orientation.signs 1 0xa031))).map Grid.toRows)
private def box18175_15_gram16_run0 : Option (Grid 12) := box18175_15_gram16_run0Rows.map Grid.ofRows
private theorem box18175_15_gram16_run0_eq : (box18175_15_gram10_right.bind (run row18175Orientation.signs 1 0xa031)) = box18175_15_gram16_run0 := by decide +kernel

private theorem box18175_15_gram16_run : box18175_15_gram10_right.bind (run row18175Orientation.signs 1 0xa031) = box18175_15_gram16_run0 :=
  box18175_15_gram16_run0_eq

def box18175_15_gram16 : Tree 12 := .close 1 0xa031
private theorem box18175_15_gram16_checked : box18175_15_gram16.checkToFrom row18175Orientation.signs (fun _ => false) box18175_15_gram10_right = true :=
  Tree.checkToFrom_close_eq box18175_15_gram16_run (by decide +kernel)

def box18175_15_gram10 : Tree 12 := .split 1 0xb3a7 1 10 (150256667680821) box18175_15_gram11 box18175_15_gram16
private theorem box18175_15_gram10_checked : box18175_15_gram10.checkToFrom row18175Orientation.signs (fun _ => false) box18175_15_gram9_left = true :=
  Tree.checkToFrom_split_eq box18175_15_gram10_run box18175_15_gram10_left_eq box18175_15_gram10_right_eq box18175_15_gram11_checked box18175_15_gram16_checked

private theorem box18175_15_gram17_run : box18175_15_gram9_right.bind (run row18175Orientation.signs 0 0x0) = box18175_15_gram9_right :=
  run_from_zero row18175Orientation.signs 0 box18175_15_gram9_right

private def box18175_15_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_15_gram9_right 0 0 1 10 (150256667680821) false).map Grid.toRows)
private def box18175_15_gram17_left : Option (Grid 12) := box18175_15_gram17_leftRows.map Grid.ofRows
private theorem box18175_15_gram17_left_eq : splitChild? row18175Orientation.signs box18175_15_gram9_right 0 0 1 10 (150256667680821) false = box18175_15_gram17_left := by decide +kernel

private def box18175_15_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_15_gram9_right 0 0 1 10 (150256667680821) true).map Grid.toRows)
private def box18175_15_gram17_right : Option (Grid 12) := box18175_15_gram17_rightRows.map Grid.ofRows
private theorem box18175_15_gram17_right_eq : splitChild? row18175Orientation.signs box18175_15_gram9_right 0 0 1 10 (150256667680821) true = box18175_15_gram17_right := by decide +kernel

private def box18175_15_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_15_gram17_left.bind (run row18175Orientation.signs 10 0x92a621a592a3a25321303210a0512130321021a5))).map Grid.toRows)
private def box18175_15_gram18_run0 : Option (Grid 12) := box18175_15_gram18_run0Rows.map Grid.ofRows
private theorem box18175_15_gram18_run0_eq : (box18175_15_gram17_left.bind (run row18175Orientation.signs 10 0x92a621a592a3a25321303210a0512130321021a5)) = box18175_15_gram18_run0 := by decide +kernel

private theorem box18175_15_gram18_run : box18175_15_gram17_left.bind (run row18175Orientation.signs 10 0x92a621a592a3a25321303210a0512130321021a5) = box18175_15_gram18_run0 :=
  box18175_15_gram18_run0_eq

private def box18175_15_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_15_gram18_run0 0 0 3 10 (-39806237625717) false).map Grid.toRows)
private def box18175_15_gram18_left : Option (Grid 12) := box18175_15_gram18_leftRows.map Grid.ofRows
private theorem box18175_15_gram18_left_eq : splitChild? row18175Orientation.signs box18175_15_gram18_run0 0 0 3 10 (-39806237625717) false = box18175_15_gram18_left := by decide +kernel

private def box18175_15_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_15_gram18_run0 0 0 3 10 (-39806237625717) true).map Grid.toRows)
private def box18175_15_gram18_right : Option (Grid 12) := box18175_15_gram18_rightRows.map Grid.ofRows
private theorem box18175_15_gram18_right_eq : splitChild? row18175Orientation.signs box18175_15_gram18_run0 0 0 3 10 (-39806237625717) true = box18175_15_gram18_right := by decide +kernel

private def box18175_15_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_15_gram18_left.bind (run row18175Orientation.signs 8 0x87b1b1a521a597a395a372a391a3a253))).map Grid.toRows)
private def box18175_15_gram19_run0 : Option (Grid 12) := box18175_15_gram19_run0Rows.map Grid.ofRows
private theorem box18175_15_gram19_run0_eq : (box18175_15_gram18_left.bind (run row18175Orientation.signs 8 0x87b1b1a521a597a395a372a391a3a253)) = box18175_15_gram19_run0 := by decide +kernel

private theorem box18175_15_gram19_run : box18175_15_gram18_left.bind (run row18175Orientation.signs 8 0x87b1b1a521a597a395a372a391a3a253) = box18175_15_gram19_run0 :=
  box18175_15_gram19_run0_eq

private def box18175_15_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_15_gram19_run0 0 0 1 10 (140349636019385) false).map Grid.toRows)
private def box18175_15_gram19_left : Option (Grid 12) := box18175_15_gram19_leftRows.map Grid.ofRows
private theorem box18175_15_gram19_left_eq : splitChild? row18175Orientation.signs box18175_15_gram19_run0 0 0 1 10 (140349636019385) false = box18175_15_gram19_left := by decide +kernel

private def box18175_15_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_15_gram19_run0 0 0 1 10 (140349636019385) true).map Grid.toRows)
private def box18175_15_gram19_right : Option (Grid 12) := box18175_15_gram19_rightRows.map Grid.ofRows
private theorem box18175_15_gram19_right_eq : splitChild? row18175Orientation.signs box18175_15_gram19_run0 0 0 1 10 (140349636019385) true = box18175_15_gram19_right := by decide +kernel

private def box18175_15_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_15_gram19_left.bind (run row18175Orientation.signs 25 0x928692a3986292a132a198718271a251a23172a0a2302130321091a4935495a321a370a3a25372b154a153a1b2a1a431a031))).map Grid.toRows)
private def box18175_15_gram20_run0 : Option (Grid 12) := box18175_15_gram20_run0Rows.map Grid.ofRows
private theorem box18175_15_gram20_run0_eq : (box18175_15_gram19_left.bind (run row18175Orientation.signs 25 0x928692a3986292a132a198718271a251a23172a0a2302130321091a4935495a321a370a3a25372b154a153a1b2a1a431a031)) = box18175_15_gram20_run0 := by decide +kernel

private theorem box18175_15_gram20_run : box18175_15_gram19_left.bind (run row18175Orientation.signs 25 0x928692a3986292a132a198718271a251a23172a0a2302130321091a4935495a321a370a3a25372b154a153a1b2a1a431a031) = box18175_15_gram20_run0 :=
  box18175_15_gram20_run0_eq

def box18175_15_gram20 : Tree 12 := .close 25 0x928692a3986292a132a198718271a251a23172a0a2302130321091a4935495a321a370a3a25372b154a153a1b2a1a431a031
private theorem box18175_15_gram20_checked : box18175_15_gram20.checkToFrom row18175Orientation.signs (fun _ => false) box18175_15_gram19_left = true :=
  Tree.checkToFrom_close_eq box18175_15_gram20_run (by decide +kernel)

private def box18175_15_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_15_gram19_right.bind (run row18175Orientation.signs 26 0x9286986292869862605272b198a182a15021213092a3a253a8b132a0a8b7659487b1b1a591a371a354a1b2a1ba71a051a041a431))).map Grid.toRows)
private def box18175_15_gram21_run0 : Option (Grid 12) := box18175_15_gram21_run0Rows.map Grid.ofRows
private theorem box18175_15_gram21_run0_eq : (box18175_15_gram19_right.bind (run row18175Orientation.signs 26 0x9286986292869862605272b198a182a15021213092a3a253a8b132a0a8b7659487b1b1a591a371a354a1b2a1ba71a051a041a431)) = box18175_15_gram21_run0 := by decide +kernel

private theorem box18175_15_gram21_run : box18175_15_gram19_right.bind (run row18175Orientation.signs 26 0x9286986292869862605272b198a182a15021213092a3a253a8b132a0a8b7659487b1b1a591a371a354a1b2a1ba71a051a041a431) = box18175_15_gram21_run0 :=
  box18175_15_gram21_run0_eq

private def box18175_15_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_15_gram21_run0 0 0 3 10 (-44771170461774) false).map Grid.toRows)
private def box18175_15_gram21_left : Option (Grid 12) := box18175_15_gram21_leftRows.map Grid.ofRows
private theorem box18175_15_gram21_left_eq : splitChild? row18175Orientation.signs box18175_15_gram21_run0 0 0 3 10 (-44771170461774) false = box18175_15_gram21_left := by decide +kernel

private def box18175_15_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_15_gram21_run0 0 0 3 10 (-44771170461774) true).map Grid.toRows)
private def box18175_15_gram21_right : Option (Grid 12) := box18175_15_gram21_rightRows.map Grid.ofRows
private theorem box18175_15_gram21_right_eq : splitChild? row18175Orientation.signs box18175_15_gram21_run0 0 0 3 10 (-44771170461774) true = box18175_15_gram21_right := by decide +kernel

private def box18175_15_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_15_gram21_left.bind (run row18175Orientation.signs 32 0x928698a392a3a893a873a84387928392987298628271872132a02130721083b78296928621a5a89492a3a453a2539872986287b172b1b271827132a0213072103210b3a7928621a597a392a371a370a3a2539862a431a031))).map Grid.toRows)
private def box18175_15_gram22_run0 : Option (Grid 12) := box18175_15_gram22_run0Rows.map Grid.ofRows
private theorem box18175_15_gram22_run0_eq : (box18175_15_gram21_left.bind (run row18175Orientation.signs 32 0x928698a392a3a893a873a84387928392987298628271872132a02130721083b78296928621a5a89492a3a453a2539872986287b172b1b271827132a0213072103210b3a7928621a597a392a371a370a3a2539862a431a031)) = box18175_15_gram22_run0 := by decide +kernel

private def box18175_15_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_15_gram22_run0.bind (run row18175Orientation.signs 12 0x928698a392a3a893a873a843879283929872986282718721))).map Grid.toRows)
private def box18175_15_gram22_run32 : Option (Grid 12) := box18175_15_gram22_run32Rows.map Grid.ofRows
private theorem box18175_15_gram22_run32_eq : (box18175_15_gram22_run0.bind (run row18175Orientation.signs 12 0x928698a392a3a893a873a843879283929872986282718721)) = box18175_15_gram22_run32 := by decide +kernel

private theorem box18175_15_gram22_run : box18175_15_gram21_left.bind (run row18175Orientation.signs 44 0x928698a392a3a893a873a84387928392987298628271872132a02130721083b78296928621a5a89492a3a453a2539872986287b172b1b271827132a0213072103210b3a7928621a597a392a371a370a3a2539862a431a031) = box18175_15_gram22_run32 :=
  run_from_eq row18175Orientation.signs 32 12 0x928698a392a3a893a873a84387928392987298628271872132a02130721083b78296928621a5a89492a3a453a2539872986287b172b1b271827132a0213072103210b3a7928621a597a392a371a370a3a2539862a431a031 box18175_15_gram22_run0_eq (box18175_15_gram22_run32_eq)

def box18175_15_gram22 : Tree 12 := .close 44 0x928698a392a3a893a873a84387928392987298628271872132a02130721083b78296928621a5a89492a3a453a2539872986287b172b1b271827132a0213072103210b3a7928621a597a392a371a370a3a2539862a431a031
private theorem box18175_15_gram22_checked : box18175_15_gram22.checkToFrom row18175Orientation.signs (fun _ => false) box18175_15_gram21_left = true :=
  Tree.checkToFrom_close_eq box18175_15_gram22_run (by decide +kernel)

private def box18175_15_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_15_gram21_right.bind (run row18175Orientation.signs 32 0x872172402140213032107298218782964296928692a3a253986287b172b142a19871827164a072a032a0743021304210321091a521a597a395a392a371a370a3a253a69253a1a431a03132a0))).map Grid.toRows)
private def box18175_15_gram23_run0 : Option (Grid 12) := box18175_15_gram23_run0Rows.map Grid.ofRows
private theorem box18175_15_gram23_run0_eq : (box18175_15_gram21_right.bind (run row18175Orientation.signs 32 0x872172402140213032107298218782964296928692a3a253986287b172b142a19871827164a072a032a0743021304210321091a521a597a395a392a371a370a3a253a69253a1a431a03132a0)) = box18175_15_gram23_run0 := by decide +kernel

private def box18175_15_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_15_gram23_run0.bind (run row18175Orientation.signs 6 0x872172402140213032107298))).map Grid.toRows)
private def box18175_15_gram23_run32 : Option (Grid 12) := box18175_15_gram23_run32Rows.map Grid.ofRows
private theorem box18175_15_gram23_run32_eq : (box18175_15_gram23_run0.bind (run row18175Orientation.signs 6 0x872172402140213032107298)) = box18175_15_gram23_run32 := by decide +kernel

private theorem box18175_15_gram23_run : box18175_15_gram21_right.bind (run row18175Orientation.signs 38 0x872172402140213032107298218782964296928692a3a253986287b172b142a19871827164a072a032a0743021304210321091a521a597a395a392a371a370a3a253a69253a1a431a03132a0) = box18175_15_gram23_run32 :=
  run_from_eq row18175Orientation.signs 32 6 0x872172402140213032107298218782964296928692a3a253986287b172b142a19871827164a072a032a0743021304210321091a521a597a395a392a371a370a3a253a69253a1a431a03132a0 box18175_15_gram23_run0_eq (box18175_15_gram23_run32_eq)

def box18175_15_gram23 : Tree 12 := .close 38 0x872172402140213032107298218782964296928692a3a253986287b172b142a19871827164a072a032a0743021304210321091a521a597a395a392a371a370a3a253a69253a1a431a03132a0
private theorem box18175_15_gram23_checked : box18175_15_gram23.checkToFrom row18175Orientation.signs (fun _ => false) box18175_15_gram21_right = true :=
  Tree.checkToFrom_close_eq box18175_15_gram23_run (by decide +kernel)

def box18175_15_gram21 : Tree 12 := .split 26 0x9286986292869862605272b198a182a15021213092a3a253a8b132a0a8b7659487b1b1a591a371a354a1b2a1ba71a051a041a431 3 10 (-44771170461774) box18175_15_gram22 box18175_15_gram23
private theorem box18175_15_gram21_checked : box18175_15_gram21.checkToFrom row18175Orientation.signs (fun _ => false) box18175_15_gram19_right = true :=
  Tree.checkToFrom_split_eq box18175_15_gram21_run box18175_15_gram21_left_eq box18175_15_gram21_right_eq box18175_15_gram22_checked box18175_15_gram23_checked

def box18175_15_gram19 : Tree 12 := .split 8 0x87b1b1a521a597a395a372a391a3a253 1 10 (140349636019385) box18175_15_gram20 box18175_15_gram21
private theorem box18175_15_gram19_checked : box18175_15_gram19.checkToFrom row18175Orientation.signs (fun _ => false) box18175_15_gram18_left = true :=
  Tree.checkToFrom_split_eq box18175_15_gram19_run box18175_15_gram19_left_eq box18175_15_gram19_right_eq box18175_15_gram20_checked box18175_15_gram21_checked

private def box18175_15_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_15_gram18_right.bind (run row18175Orientation.signs 30 0x214021303210429692a3a23164a02130321092a621a3a6926052a432a051a2314231502121304210321092a692a321a3a25365a2a692a431a0313210))).map Grid.toRows)
private def box18175_15_gram24_run0 : Option (Grid 12) := box18175_15_gram24_run0Rows.map Grid.ofRows
private theorem box18175_15_gram24_run0_eq : (box18175_15_gram18_right.bind (run row18175Orientation.signs 30 0x214021303210429692a3a23164a02130321092a621a3a6926052a432a051a2314231502121304210321092a692a321a3a25365a2a692a431a0313210)) = box18175_15_gram24_run0 := by decide +kernel

private theorem box18175_15_gram24_run : box18175_15_gram18_right.bind (run row18175Orientation.signs 30 0x214021303210429692a3a23164a02130321092a621a3a6926052a432a051a2314231502121304210321092a692a321a3a25365a2a692a431a0313210) = box18175_15_gram24_run0 :=
  box18175_15_gram24_run0_eq

def box18175_15_gram24 : Tree 12 := .close 30 0x214021303210429692a3a23164a02130321092a621a3a6926052a432a051a2314231502121304210321092a692a321a3a25365a2a692a431a0313210
private theorem box18175_15_gram24_checked : box18175_15_gram24.checkToFrom row18175Orientation.signs (fun _ => false) box18175_15_gram18_right = true :=
  Tree.checkToFrom_close_eq box18175_15_gram24_run (by decide +kernel)

def box18175_15_gram18 : Tree 12 := .split 10 0x92a621a592a3a25321303210a0512130321021a5 3 10 (-39806237625717) box18175_15_gram19 box18175_15_gram24
private theorem box18175_15_gram18_checked : box18175_15_gram18.checkToFrom row18175Orientation.signs (fun _ => false) box18175_15_gram17_left = true :=
  Tree.checkToFrom_split_eq box18175_15_gram18_run box18175_15_gram18_left_eq box18175_15_gram18_right_eq box18175_15_gram19_checked box18175_15_gram24_checked

private def box18175_15_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_15_gram17_right.bind (run row18175Orientation.signs 12 0x2153b251213087b132a0b1a571a3ba71a451a051a041a431))).map Grid.toRows)
private def box18175_15_gram25_run0 : Option (Grid 12) := box18175_15_gram25_run0Rows.map Grid.ofRows
private theorem box18175_15_gram25_run0_eq : (box18175_15_gram17_right.bind (run row18175Orientation.signs 12 0x2153b251213087b132a0b1a571a3ba71a451a051a041a431)) = box18175_15_gram25_run0 := by decide +kernel

private theorem box18175_15_gram25_run : box18175_15_gram17_right.bind (run row18175Orientation.signs 12 0x2153b251213087b132a0b1a571a3ba71a451a051a041a431) = box18175_15_gram25_run0 :=
  box18175_15_gram25_run0_eq

private def box18175_15_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_15_gram25_run0 0 0 3 10 (-39806237625717) false).map Grid.toRows)
private def box18175_15_gram25_left : Option (Grid 12) := box18175_15_gram25_leftRows.map Grid.ofRows
private theorem box18175_15_gram25_left_eq : splitChild? row18175Orientation.signs box18175_15_gram25_run0 0 0 3 10 (-39806237625717) false = box18175_15_gram25_left := by decide +kernel

private def box18175_15_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_15_gram25_run0 0 0 3 10 (-39806237625717) true).map Grid.toRows)
private def box18175_15_gram25_right : Option (Grid 12) := box18175_15_gram25_rightRows.map Grid.ofRows
private theorem box18175_15_gram25_right_eq : splitChild? row18175Orientation.signs box18175_15_gram25_run0 0 0 3 10 (-39806237625717) true = box18175_15_gram25_right := by decide +kernel

private def box18175_15_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_15_gram25_left.bind (run row18175Orientation.signs 32 0x987298627281827172902170729890878296928690a280a29872986272b18271729082969286a894b2a392a3a253986272b198718271807132a021307210a8b7928692a3a253215387b172b198718271904132a07210b3a797a372a391a371a390a370a3a253a431a031))).map Grid.toRows)
private def box18175_15_gram26_run0 : Option (Grid 12) := box18175_15_gram26_run0Rows.map Grid.ofRows
private theorem box18175_15_gram26_run0_eq : (box18175_15_gram25_left.bind (run row18175Orientation.signs 32 0x987298627281827172902170729890878296928690a280a29872986272b18271729082969286a894b2a392a3a253986272b198718271807132a021307210a8b7928692a3a253215387b172b198718271904132a07210b3a797a372a391a371a390a370a3a253a431a031)) = box18175_15_gram26_run0 := by decide +kernel

private def box18175_15_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_15_gram26_run0.bind (run row18175Orientation.signs 21 0x987298627281827172902170729890878296928690a280a29872986272b18271729082969286a894b2a3))).map Grid.toRows)
private def box18175_15_gram26_run32 : Option (Grid 12) := box18175_15_gram26_run32Rows.map Grid.ofRows
private theorem box18175_15_gram26_run32_eq : (box18175_15_gram26_run0.bind (run row18175Orientation.signs 21 0x987298627281827172902170729890878296928690a280a29872986272b18271729082969286a894b2a3)) = box18175_15_gram26_run32 := by decide +kernel

private theorem box18175_15_gram26_run : box18175_15_gram25_left.bind (run row18175Orientation.signs 53 0x987298627281827172902170729890878296928690a280a29872986272b18271729082969286a894b2a392a3a253986272b198718271807132a021307210a8b7928692a3a253215387b172b198718271904132a07210b3a797a372a391a371a390a370a3a253a431a031) = box18175_15_gram26_run32 :=
  run_from_eq row18175Orientation.signs 32 21 0x987298627281827172902170729890878296928690a280a29872986272b18271729082969286a894b2a392a3a253986272b198718271807132a021307210a8b7928692a3a253215387b172b198718271904132a07210b3a797a372a391a371a390a370a3a253a431a031 box18175_15_gram26_run0_eq (box18175_15_gram26_run32_eq)

def box18175_15_gram26 : Tree 12 := .close 53 0x987298627281827172902170729890878296928690a280a29872986272b18271729082969286a894b2a392a3a253986272b198718271807132a021307210a8b7928692a3a253215387b172b198718271904132a07210b3a797a372a391a371a390a370a3a253a431a031
private theorem box18175_15_gram26_checked : box18175_15_gram26.checkToFrom row18175Orientation.signs (fun _ => false) box18175_15_gram25_left = true :=
  Tree.checkToFrom_close_eq box18175_15_gram26_run (by decide +kernel)

private def box18175_15_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_15_gram25_right.bind (run row18175Orientation.signs 13 0xa8b792a6a69287b18271807195a392a372a371a370a3a25332a0))).map Grid.toRows)
private def box18175_15_gram27_run0 : Option (Grid 12) := box18175_15_gram27_run0Rows.map Grid.ofRows
private theorem box18175_15_gram27_run0_eq : (box18175_15_gram25_right.bind (run row18175Orientation.signs 13 0xa8b792a6a69287b18271807195a392a372a371a370a3a25332a0)) = box18175_15_gram27_run0 := by decide +kernel

private theorem box18175_15_gram27_run : box18175_15_gram25_right.bind (run row18175Orientation.signs 13 0xa8b792a6a69287b18271807195a392a372a371a370a3a25332a0) = box18175_15_gram27_run0 :=
  box18175_15_gram27_run0_eq

private def box18175_15_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_15_gram27_run0 0 0 1 10 (160163699342257) false).map Grid.toRows)
private def box18175_15_gram27_left : Option (Grid 12) := box18175_15_gram27_leftRows.map Grid.ofRows
private theorem box18175_15_gram27_left_eq : splitChild? row18175Orientation.signs box18175_15_gram27_run0 0 0 1 10 (160163699342257) false = box18175_15_gram27_left := by decide +kernel

private def box18175_15_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_15_gram27_run0 0 0 1 10 (160163699342257) true).map Grid.toRows)
private def box18175_15_gram27_right : Option (Grid 12) := box18175_15_gram27_rightRows.map Grid.ofRows
private theorem box18175_15_gram27_right_eq : splitChild? row18175Orientation.signs box18175_15_gram27_run0 0 0 1 10 (160163699342257) true = box18175_15_gram27_right := by decide +kernel

private def box18175_15_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_15_gram27_left.bind (run row18175Orientation.signs 32 0x214021304296928692a3a2538271423132a098404210649880949354905495a3986272b182718071b2515021213021a5935495a392a372a3a25387b172b154a1b25132a0b1a521a5935490a370a3a45380a254a1a051a041a431))).map Grid.toRows)
private def box18175_15_gram28_run0 : Option (Grid 12) := box18175_15_gram28_run0Rows.map Grid.ofRows
private theorem box18175_15_gram28_run0_eq : (box18175_15_gram27_left.bind (run row18175Orientation.signs 32 0x214021304296928692a3a2538271423132a098404210649880949354905495a3986272b182718071b2515021213021a5935495a392a372a3a25387b172b154a1b25132a0b1a521a5935490a370a3a45380a254a1a051a041a431)) = box18175_15_gram28_run0 := by decide +kernel

private def box18175_15_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_15_gram28_run0.bind (run row18175Orientation.signs 13 0x214021304296928692a3a2538271423132a09840421064988094))).map Grid.toRows)
private def box18175_15_gram28_run32 : Option (Grid 12) := box18175_15_gram28_run32Rows.map Grid.ofRows
private theorem box18175_15_gram28_run32_eq : (box18175_15_gram28_run0.bind (run row18175Orientation.signs 13 0x214021304296928692a3a2538271423132a09840421064988094)) = box18175_15_gram28_run32 := by decide +kernel

private theorem box18175_15_gram28_run : box18175_15_gram27_left.bind (run row18175Orientation.signs 45 0x214021304296928692a3a2538271423132a098404210649880949354905495a3986272b182718071b2515021213021a5935495a392a372a3a25387b172b154a1b25132a0b1a521a5935490a370a3a45380a254a1a051a041a431) = box18175_15_gram28_run32 :=
  run_from_eq row18175Orientation.signs 32 13 0x214021304296928692a3a2538271423132a098404210649880949354905495a3986272b182718071b2515021213021a5935495a392a372a3a25387b172b154a1b25132a0b1a521a5935490a370a3a45380a254a1a051a041a431 box18175_15_gram28_run0_eq (box18175_15_gram28_run32_eq)

def box18175_15_gram28 : Tree 12 := .close 45 0x214021304296928692a3a2538271423132a098404210649880949354905495a3986272b182718071b2515021213021a5935495a392a372a3a25387b172b154a1b25132a0b1a521a5935490a370a3a45380a254a1a051a041a431
private theorem box18175_15_gram28_checked : box18175_15_gram28.checkToFrom row18175Orientation.signs (fun _ => false) box18175_15_gram27_left = true :=
  Tree.checkToFrom_close_eq box18175_15_gram28_run (by decide +kernel)

private def box18175_15_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_15_gram27_right.bind (run row18175Orientation.signs 18 0x708480a287b17480a84087407430807474a371a370a380a2a8b1ba71a871a451a041a431))).map Grid.toRows)
private def box18175_15_gram29_run0 : Option (Grid 12) := box18175_15_gram29_run0Rows.map Grid.ofRows
private theorem box18175_15_gram29_run0_eq : (box18175_15_gram27_right.bind (run row18175Orientation.signs 18 0x708480a287b17480a84087407430807474a371a370a380a2a8b1ba71a871a451a041a431)) = box18175_15_gram29_run0 := by decide +kernel

private theorem box18175_15_gram29_run : box18175_15_gram27_right.bind (run row18175Orientation.signs 18 0x708480a287b17480a84087407430807474a371a370a380a2a8b1ba71a871a451a041a431) = box18175_15_gram29_run0 :=
  box18175_15_gram29_run0_eq

def box18175_15_gram29 : Tree 12 := .close 18 0x708480a287b17480a84087407430807474a371a370a380a2a8b1ba71a871a451a041a431
private theorem box18175_15_gram29_checked : box18175_15_gram29.checkToFrom row18175Orientation.signs (fun _ => false) box18175_15_gram27_right = true :=
  Tree.checkToFrom_close_eq box18175_15_gram29_run (by decide +kernel)

def box18175_15_gram27 : Tree 12 := .split 13 0xa8b792a6a69287b18271807195a392a372a371a370a3a25332a0 1 10 (160163699342257) box18175_15_gram28 box18175_15_gram29
private theorem box18175_15_gram27_checked : box18175_15_gram27.checkToFrom row18175Orientation.signs (fun _ => false) box18175_15_gram25_right = true :=
  Tree.checkToFrom_split_eq box18175_15_gram27_run box18175_15_gram27_left_eq box18175_15_gram27_right_eq box18175_15_gram28_checked box18175_15_gram29_checked

def box18175_15_gram25 : Tree 12 := .split 12 0x2153b251213087b132a0b1a571a3ba71a451a051a041a431 3 10 (-39806237625717) box18175_15_gram26 box18175_15_gram27
private theorem box18175_15_gram25_checked : box18175_15_gram25.checkToFrom row18175Orientation.signs (fun _ => false) box18175_15_gram17_right = true :=
  Tree.checkToFrom_split_eq box18175_15_gram25_run box18175_15_gram25_left_eq box18175_15_gram25_right_eq box18175_15_gram26_checked box18175_15_gram27_checked

def box18175_15_gram17 : Tree 12 := .split 0 0x0 1 10 (150256667680821) box18175_15_gram18 box18175_15_gram25
private theorem box18175_15_gram17_checked : box18175_15_gram17.checkToFrom row18175Orientation.signs (fun _ => false) box18175_15_gram9_right = true :=
  Tree.checkToFrom_split_eq box18175_15_gram17_run box18175_15_gram17_left_eq box18175_15_gram17_right_eq box18175_15_gram18_checked box18175_15_gram25_checked

def box18175_15_gram9 : Tree 12 := .split 0 0x0 3 10 (-49736103297831) box18175_15_gram10 box18175_15_gram17
private theorem box18175_15_gram9_checked : box18175_15_gram9.checkToFrom row18175Orientation.signs (fun _ => false) box18175_15_gram8_left = true :=
  Tree.checkToFrom_split_eq box18175_15_gram9_run box18175_15_gram9_left_eq box18175_15_gram9_right_eq box18175_15_gram10_checked box18175_15_gram17_checked

private def box18175_15_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_15_gram8_right.bind (run row18175Orientation.signs 1 0xa031))).map Grid.toRows)
private def box18175_15_gram30_run0 : Option (Grid 12) := box18175_15_gram30_run0Rows.map Grid.ofRows
private theorem box18175_15_gram30_run0_eq : (box18175_15_gram8_right.bind (run row18175Orientation.signs 1 0xa031)) = box18175_15_gram30_run0 := by decide +kernel

private theorem box18175_15_gram30_run : box18175_15_gram8_right.bind (run row18175Orientation.signs 1 0xa031) = box18175_15_gram30_run0 :=
  box18175_15_gram30_run0_eq

def box18175_15_gram30 : Tree 12 := .close 1 0xa031
private theorem box18175_15_gram30_checked : box18175_15_gram30.checkToFrom row18175Orientation.signs (fun _ => false) box18175_15_gram8_right = true :=
  Tree.checkToFrom_close_eq box18175_15_gram30_run (by decide +kernel)

def box18175_15_gram8 : Tree 12 := .split 0 0x0 1 10 (170070731003694) box18175_15_gram9 box18175_15_gram30
private theorem box18175_15_gram8_checked : box18175_15_gram8.checkToFrom row18175Orientation.signs (fun _ => false) box18175_15_gram6_right = true :=
  Tree.checkToFrom_split_eq box18175_15_gram8_run box18175_15_gram8_left_eq box18175_15_gram8_right_eq box18175_15_gram9_checked box18175_15_gram30_checked

def box18175_15_gram6 : Tree 12 := .split 9 0x50212130321021533210ba71a34121303210 3 10 (-69595834642060) box18175_15_gram7 box18175_15_gram8
private theorem box18175_15_gram6_checked : box18175_15_gram6.checkToFrom row18175Orientation.signs (fun _ => false) box18175_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box18175_15_gram6_run box18175_15_gram6_left_eq box18175_15_gram6_right_eq box18175_15_gram7_checked box18175_15_gram8_checked

def box18175_15_gram0 : Tree 12 := .split 0 0x0 1 10 (130442604357949) box18175_15_gram1 box18175_15_gram6
private theorem box18175_15_gram0_checked : box18175_15_gram0.checkToFrom row18175Orientation.signs (fun _ => false) box18175_15_start = true :=
  Tree.checkToFrom_split_eq box18175_15_gram0_run box18175_15_gram0_left_eq box18175_15_gram0_right_eq box18175_15_gram1_checked box18175_15_gram6_checked

def box18175_15 : CoherenceTree 12 := .box box18175_15_gram0

theorem box18175_15_checked : box18175_15.withAngles row18175Pattern row18175Orientation.signs row18175Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row18175Pattern) (s := row18175Orientation.signs) (cuts := row18175Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box18175_15_gram0)
    box18175_15_start_eq box18175_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
