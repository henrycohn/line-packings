module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part61.Row18175Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part61.Row18175Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 18175 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box18175_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row18175Pattern row18175Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box18175_14_start : Option (Grid 12) := box18175_14_startRows.map Grid.ofRows
private theorem box18175_14_start_eq : (some (angleStart row18175Pattern row18175Cuts (208959985835573, 209329421742506))) = box18175_14_start := by decide +kernel

private def box18175_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_14_start.bind (run row18175Orientation.signs 1 0x8041))).map Grid.toRows)
private def box18175_14_gram0_run0 : Option (Grid 12) := box18175_14_gram0_run0Rows.map Grid.ofRows
private theorem box18175_14_gram0_run0_eq : (box18175_14_start.bind (run row18175Orientation.signs 1 0x8041)) = box18175_14_gram0_run0 := by decide +kernel

private theorem box18175_14_gram0_run : box18175_14_start.bind (run row18175Orientation.signs 1 0x8041) = box18175_14_gram0_run0 :=
  box18175_14_gram0_run0_eq

private def box18175_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_14_gram0_run0 0 0 1 10 (130142444013945) false).map Grid.toRows)
private def box18175_14_gram0_left : Option (Grid 12) := box18175_14_gram0_leftRows.map Grid.ofRows
private theorem box18175_14_gram0_left_eq : splitChild? row18175Orientation.signs box18175_14_gram0_run0 0 0 1 10 (130142444013945) false = box18175_14_gram0_left := by decide +kernel

private def box18175_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_14_gram0_run0 0 0 1 10 (130142444013945) true).map Grid.toRows)
private def box18175_14_gram0_right : Option (Grid 12) := box18175_14_gram0_rightRows.map Grid.ofRows
private theorem box18175_14_gram0_right_eq : splitChild? row18175Orientation.signs box18175_14_gram0_run0 0 0 1 10 (130142444013945) true = box18175_14_gram0_right := by decide +kernel

private def box18175_14_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_14_gram0_left.bind (run row18175Orientation.signs 25 0xa3b7b352b2a1ba21a132a3b7b352b2a1ba2121303210a13221303210a3b7b352b2a1ba2121303210213032102130321021a5))).map Grid.toRows)
private def box18175_14_gram1_run0 : Option (Grid 12) := box18175_14_gram1_run0Rows.map Grid.ofRows
private theorem box18175_14_gram1_run0_eq : (box18175_14_gram0_left.bind (run row18175Orientation.signs 25 0xa3b7b352b2a1ba21a132a3b7b352b2a1ba2121303210a13221303210a3b7b352b2a1ba2121303210213032102130321021a5)) = box18175_14_gram1_run0 := by decide +kernel

private theorem box18175_14_gram1_run : box18175_14_gram0_left.bind (run row18175Orientation.signs 25 0xa3b7b352b2a1ba21a132a3b7b352b2a1ba2121303210a13221303210a3b7b352b2a1ba2121303210213032102130321021a5) = box18175_14_gram1_run0 :=
  box18175_14_gram1_run0_eq

private def box18175_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_14_gram1_run0 0 0 1 10 (102099975628434) false).map Grid.toRows)
private def box18175_14_gram1_left : Option (Grid 12) := box18175_14_gram1_leftRows.map Grid.ofRows
private theorem box18175_14_gram1_left_eq : splitChild? row18175Orientation.signs box18175_14_gram1_run0 0 0 1 10 (102099975628434) false = box18175_14_gram1_left := by decide +kernel

private def box18175_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_14_gram1_run0 0 0 1 10 (102099975628434) true).map Grid.toRows)
private def box18175_14_gram1_right : Option (Grid 12) := box18175_14_gram1_rightRows.map Grid.ofRows
private theorem box18175_14_gram1_right_eq : splitChild? row18175Orientation.signs box18175_14_gram1_run0 0 0 1 10 (102099975628434) true = box18175_14_gram1_right := by decide +kernel

private def box18175_14_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_14_gram1_left.bind (run row18175Orientation.signs 2 0xa251a231))).map Grid.toRows)
private def box18175_14_gram2_run0 : Option (Grid 12) := box18175_14_gram2_run0Rows.map Grid.ofRows
private theorem box18175_14_gram2_run0_eq : (box18175_14_gram1_left.bind (run row18175Orientation.signs 2 0xa251a231)) = box18175_14_gram2_run0 := by decide +kernel

private theorem box18175_14_gram2_run : box18175_14_gram1_left.bind (run row18175Orientation.signs 2 0xa251a231) = box18175_14_gram2_run0 :=
  box18175_14_gram2_run0_eq

def box18175_14_gram2 : Tree 12 := .close 2 0xa251a231
private theorem box18175_14_gram2_checked : box18175_14_gram2.checkToFrom row18175Orientation.signs (fun _ => false) box18175_14_gram1_left = true :=
  Tree.checkToFrom_close_eq box18175_14_gram2_run (by decide +kernel)

private def box18175_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_14_gram1_right.bind (run row18175Orientation.signs 6 0xa3b7b3a7b352b2a1ba21a321))).map Grid.toRows)
private def box18175_14_gram3_run0 : Option (Grid 12) := box18175_14_gram3_run0Rows.map Grid.ofRows
private theorem box18175_14_gram3_run0_eq : (box18175_14_gram1_right.bind (run row18175Orientation.signs 6 0xa3b7b3a7b352b2a1ba21a321)) = box18175_14_gram3_run0 := by decide +kernel

private theorem box18175_14_gram3_run : box18175_14_gram1_right.bind (run row18175Orientation.signs 6 0xa3b7b3a7b352b2a1ba21a321) = box18175_14_gram3_run0 :=
  box18175_14_gram3_run0_eq

private def box18175_14_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_14_gram3_run0 0 0 3 10 (-61734218614077) false).map Grid.toRows)
private def box18175_14_gram3_left : Option (Grid 12) := box18175_14_gram3_leftRows.map Grid.ofRows
private theorem box18175_14_gram3_left_eq : splitChild? row18175Orientation.signs box18175_14_gram3_run0 0 0 3 10 (-61734218614077) false = box18175_14_gram3_left := by decide +kernel

private def box18175_14_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_14_gram3_run0 0 0 3 10 (-61734218614077) true).map Grid.toRows)
private def box18175_14_gram3_right : Option (Grid 12) := box18175_14_gram3_rightRows.map Grid.ofRows
private theorem box18175_14_gram3_right_eq : splitChild? row18175Orientation.signs box18175_14_gram3_run0 0 0 3 10 (-61734218614077) true = box18175_14_gram3_right := by decide +kernel

private def box18175_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_14_gram3_left.bind (run row18175Orientation.signs 6 0xb35232b1b231b3a7b1a5ba73))).map Grid.toRows)
private def box18175_14_gram4_run0 : Option (Grid 12) := box18175_14_gram4_run0Rows.map Grid.ofRows
private theorem box18175_14_gram4_run0_eq : (box18175_14_gram3_left.bind (run row18175Orientation.signs 6 0xb35232b1b231b3a7b1a5ba73)) = box18175_14_gram4_run0 := by decide +kernel

private theorem box18175_14_gram4_run : box18175_14_gram3_left.bind (run row18175Orientation.signs 6 0xb35232b1b231b3a7b1a5ba73) = box18175_14_gram4_run0 :=
  box18175_14_gram4_run0_eq

def box18175_14_gram4 : Tree 12 := .close 6 0xb35232b1b231b3a7b1a5ba73
private theorem box18175_14_gram4_checked : box18175_14_gram4.checkToFrom row18175Orientation.signs (fun _ => false) box18175_14_gram3_left = true :=
  Tree.checkToFrom_close_eq box18175_14_gram4_run (by decide +kernel)

private def box18175_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_14_gram3_right.bind (run row18175Orientation.signs 3 0x312021a5a231))).map Grid.toRows)
private def box18175_14_gram5_run0 : Option (Grid 12) := box18175_14_gram5_run0Rows.map Grid.ofRows
private theorem box18175_14_gram5_run0_eq : (box18175_14_gram3_right.bind (run row18175Orientation.signs 3 0x312021a5a231)) = box18175_14_gram5_run0 := by decide +kernel

private theorem box18175_14_gram5_run : box18175_14_gram3_right.bind (run row18175Orientation.signs 3 0x312021a5a231) = box18175_14_gram5_run0 :=
  box18175_14_gram5_run0_eq

def box18175_14_gram5 : Tree 12 := .close 3 0x312021a5a231
private theorem box18175_14_gram5_checked : box18175_14_gram5.checkToFrom row18175Orientation.signs (fun _ => false) box18175_14_gram3_right = true :=
  Tree.checkToFrom_close_eq box18175_14_gram5_run (by decide +kernel)

def box18175_14_gram3 : Tree 12 := .split 6 0xa3b7b3a7b352b2a1ba21a321 3 10 (-61734218614077) box18175_14_gram4 box18175_14_gram5
private theorem box18175_14_gram3_checked : box18175_14_gram3.checkToFrom row18175Orientation.signs (fun _ => false) box18175_14_gram1_right = true :=
  Tree.checkToFrom_split_eq box18175_14_gram3_run box18175_14_gram3_left_eq box18175_14_gram3_right_eq box18175_14_gram4_checked box18175_14_gram5_checked

def box18175_14_gram1 : Tree 12 := .split 25 0xa3b7b352b2a1ba21a132a3b7b352b2a1ba2121303210a13221303210a3b7b352b2a1ba2121303210213032102130321021a5 1 10 (102099975628434) box18175_14_gram2 box18175_14_gram3
private theorem box18175_14_gram1_checked : box18175_14_gram1.checkToFrom row18175Orientation.signs (fun _ => false) box18175_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box18175_14_gram1_run box18175_14_gram1_left_eq box18175_14_gram1_right_eq box18175_14_gram2_checked box18175_14_gram3_checked

private def box18175_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_14_gram0_right.bind (run row18175Orientation.signs 9 0x502121303210215321303210ba71a3412130))).map Grid.toRows)
private def box18175_14_gram6_run0 : Option (Grid 12) := box18175_14_gram6_run0Rows.map Grid.ofRows
private theorem box18175_14_gram6_run0_eq : (box18175_14_gram0_right.bind (run row18175Orientation.signs 9 0x502121303210215321303210ba71a3412130)) = box18175_14_gram6_run0 := by decide +kernel

private theorem box18175_14_gram6_run : box18175_14_gram0_right.bind (run row18175Orientation.signs 9 0x502121303210215321303210ba71a3412130) = box18175_14_gram6_run0 :=
  box18175_14_gram6_run0_eq

private def box18175_14_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_14_gram6_run0 0 0 3 10 (-69560041082218) false).map Grid.toRows)
private def box18175_14_gram6_left : Option (Grid 12) := box18175_14_gram6_leftRows.map Grid.ofRows
private theorem box18175_14_gram6_left_eq : splitChild? row18175Orientation.signs box18175_14_gram6_run0 0 0 3 10 (-69560041082218) false = box18175_14_gram6_left := by decide +kernel

private def box18175_14_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_14_gram6_run0 0 0 3 10 (-69560041082218) true).map Grid.toRows)
private def box18175_14_gram6_right : Option (Grid 12) := box18175_14_gram6_rightRows.map Grid.ofRows
private theorem box18175_14_gram6_right_eq : splitChild? row18175Orientation.signs box18175_14_gram6_run0 0 0 3 10 (-69560041082218) true = box18175_14_gram6_right := by decide +kernel

private def box18175_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_14_gram6_left.bind (run row18175Orientation.signs 32 0xa42042b8a2b5b4a5ba73b253b35282b154a1a041a431823132a0a1302130b21083b7b05287b1a341a041a431b231b03132a021a0a130b3a7b0a7b1a570a3a143a043a431a031))).map Grid.toRows)
private def box18175_14_gram7_run0 : Option (Grid 12) := box18175_14_gram7_run0Rows.map Grid.ofRows
private theorem box18175_14_gram7_run0_eq : (box18175_14_gram6_left.bind (run row18175Orientation.signs 32 0xa42042b8a2b5b4a5ba73b253b35282b154a1a041a431823132a0a1302130b21083b7b05287b1a341a041a431b231b03132a021a0a130b3a7b0a7b1a570a3a143a043a431a031)) = box18175_14_gram7_run0 := by decide +kernel

private def box18175_14_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_14_gram7_run0.bind (run row18175Orientation.signs 3 0xa42042b8a2b5))).map Grid.toRows)
private def box18175_14_gram7_run32 : Option (Grid 12) := box18175_14_gram7_run32Rows.map Grid.ofRows
private theorem box18175_14_gram7_run32_eq : (box18175_14_gram7_run0.bind (run row18175Orientation.signs 3 0xa42042b8a2b5)) = box18175_14_gram7_run32 := by decide +kernel

private theorem box18175_14_gram7_run : box18175_14_gram6_left.bind (run row18175Orientation.signs 35 0xa42042b8a2b5b4a5ba73b253b35282b154a1a041a431823132a0a1302130b21083b7b05287b1a341a041a431b231b03132a021a0a130b3a7b0a7b1a570a3a143a043a431a031) = box18175_14_gram7_run32 :=
  run_from_eq row18175Orientation.signs 32 3 0xa42042b8a2b5b4a5ba73b253b35282b154a1a041a431823132a0a1302130b21083b7b05287b1a341a041a431b231b03132a021a0a130b3a7b0a7b1a570a3a143a043a431a031 box18175_14_gram7_run0_eq (box18175_14_gram7_run32_eq)

def box18175_14_gram7 : Tree 12 := .close 35 0xa42042b8a2b5b4a5ba73b253b35282b154a1a041a431823132a0a1302130b21083b7b05287b1a341a041a431b231b03132a021a0a130b3a7b0a7b1a570a3a143a043a431a031
private theorem box18175_14_gram7_checked : box18175_14_gram7.checkToFrom row18175Orientation.signs (fun _ => false) box18175_14_gram6_left = true :=
  Tree.checkToFrom_close_eq box18175_14_gram7_run (by decide +kernel)

private theorem box18175_14_gram8_run : box18175_14_gram6_right.bind (run row18175Orientation.signs 0 0x0) = box18175_14_gram6_right :=
  run_from_zero row18175Orientation.signs 0 box18175_14_gram6_right

private def box18175_14_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_14_gram6_right 0 0 1 10 (169735932878225) false).map Grid.toRows)
private def box18175_14_gram8_left : Option (Grid 12) := box18175_14_gram8_leftRows.map Grid.ofRows
private theorem box18175_14_gram8_left_eq : splitChild? row18175Orientation.signs box18175_14_gram6_right 0 0 1 10 (169735932878225) false = box18175_14_gram8_left := by decide +kernel

private def box18175_14_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_14_gram6_right 0 0 1 10 (169735932878225) true).map Grid.toRows)
private def box18175_14_gram8_right : Option (Grid 12) := box18175_14_gram8_rightRows.map Grid.ofRows
private theorem box18175_14_gram8_right_eq : splitChild? row18175Orientation.signs box18175_14_gram6_right 0 0 1 10 (169735932878225) true = box18175_14_gram8_right := by decide +kernel

private theorem box18175_14_gram9_run : box18175_14_gram8_left.bind (run row18175Orientation.signs 0 0x0) = box18175_14_gram8_left :=
  run_from_zero row18175Orientation.signs 0 box18175_14_gram8_left

private def box18175_14_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_14_gram8_left 0 0 3 10 (-49169201670464) false).map Grid.toRows)
private def box18175_14_gram9_left : Option (Grid 12) := box18175_14_gram9_leftRows.map Grid.ofRows
private theorem box18175_14_gram9_left_eq : splitChild? row18175Orientation.signs box18175_14_gram8_left 0 0 3 10 (-49169201670464) false = box18175_14_gram9_left := by decide +kernel

private def box18175_14_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_14_gram8_left 0 0 3 10 (-49169201670464) true).map Grid.toRows)
private def box18175_14_gram9_right : Option (Grid 12) := box18175_14_gram9_rightRows.map Grid.ofRows
private theorem box18175_14_gram9_right_eq : splitChild? row18175Orientation.signs box18175_14_gram8_left 0 0 3 10 (-49169201670464) true = box18175_14_gram9_right := by decide +kernel

private theorem box18175_14_gram10_run : box18175_14_gram9_left.bind (run row18175Orientation.signs 0 0x0) = box18175_14_gram9_left :=
  run_from_zero row18175Orientation.signs 0 box18175_14_gram9_left

private def box18175_14_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_14_gram9_left 0 0 1 10 (149939188446085) false).map Grid.toRows)
private def box18175_14_gram10_left : Option (Grid 12) := box18175_14_gram10_leftRows.map Grid.ofRows
private theorem box18175_14_gram10_left_eq : splitChild? row18175Orientation.signs box18175_14_gram9_left 0 0 1 10 (149939188446085) false = box18175_14_gram10_left := by decide +kernel

private def box18175_14_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_14_gram9_left 0 0 1 10 (149939188446085) true).map Grid.toRows)
private def box18175_14_gram10_right : Option (Grid 12) := box18175_14_gram10_rightRows.map Grid.ofRows
private theorem box18175_14_gram10_right_eq : splitChild? row18175Orientation.signs box18175_14_gram9_left 0 0 1 10 (149939188446085) true = box18175_14_gram10_right := by decide +kernel

private def box18175_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_14_gram10_left.bind (run row18175Orientation.signs 17 0x213042103210b3a787b1ba2121303210b2a172a02130321021a570a3a051a041a431))).map Grid.toRows)
private def box18175_14_gram11_run0 : Option (Grid 12) := box18175_14_gram11_run0Rows.map Grid.ofRows
private theorem box18175_14_gram11_run0_eq : (box18175_14_gram10_left.bind (run row18175Orientation.signs 17 0x213042103210b3a787b1ba2121303210b2a172a02130321021a570a3a051a041a431)) = box18175_14_gram11_run0 := by decide +kernel

private theorem box18175_14_gram11_run : box18175_14_gram10_left.bind (run row18175Orientation.signs 17 0x213042103210b3a787b1ba2121303210b2a172a02130321021a570a3a051a041a431) = box18175_14_gram11_run0 :=
  box18175_14_gram11_run0_eq

private def box18175_14_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_14_gram11_run0 0 0 3 10 (-59364621376341) false).map Grid.toRows)
private def box18175_14_gram11_left : Option (Grid 12) := box18175_14_gram11_leftRows.map Grid.ofRows
private theorem box18175_14_gram11_left_eq : splitChild? row18175Orientation.signs box18175_14_gram11_run0 0 0 3 10 (-59364621376341) false = box18175_14_gram11_left := by decide +kernel

private def box18175_14_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_14_gram11_run0 0 0 3 10 (-59364621376341) true).map Grid.toRows)
private def box18175_14_gram11_right : Option (Grid 12) := box18175_14_gram11_rightRows.map Grid.ofRows
private theorem box18175_14_gram11_right_eq : splitChild? row18175Orientation.signs box18175_14_gram11_run0 0 0 3 10 (-59364621376341) true = box18175_14_gram11_right := by decide +kernel

private def box18175_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_14_gram11_left.bind (run row18175Orientation.signs 32 0x312021b8b2a732a7a2b5b1a572a3ba73b35272b18271ba21b2a7a2b572b5b1a572a3ba737543b35274307210b3a775a374a3b2a371a370a3a04354a1a431a031))).map Grid.toRows)
private def box18175_14_gram12_run0 : Option (Grid 12) := box18175_14_gram12_run0Rows.map Grid.ofRows
private theorem box18175_14_gram12_run0_eq : (box18175_14_gram11_left.bind (run row18175Orientation.signs 32 0x312021b8b2a732a7a2b5b1a572a3ba73b35272b18271ba21b2a7a2b572b5b1a572a3ba737543b35274307210b3a775a374a3b2a371a370a3a04354a1a431a031)) = box18175_14_gram12_run0 := by decide +kernel

private theorem box18175_14_gram12_run : box18175_14_gram11_left.bind (run row18175Orientation.signs 32 0x312021b8b2a732a7a2b5b1a572a3ba73b35272b18271ba21b2a7a2b572b5b1a572a3ba737543b35274307210b3a775a374a3b2a371a370a3a04354a1a431a031) = box18175_14_gram12_run0 :=
  box18175_14_gram12_run0_eq

def box18175_14_gram12 : Tree 12 := .close 32 0x312021b8b2a732a7a2b5b1a572a3ba73b35272b18271ba21b2a7a2b572b5b1a572a3ba737543b35274307210b3a775a374a3b2a371a370a3a04354a1a431a031
private theorem box18175_14_gram12_checked : box18175_14_gram12.checkToFrom row18175Orientation.signs (fun _ => false) box18175_14_gram11_left = true :=
  Tree.checkToFrom_close_eq box18175_14_gram12_run (by decide +kernel)

private def box18175_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_14_gram11_right.bind (run row18175Orientation.signs 9 0x92a6a69292a6a692b35297a3b2a392a372a3))).map Grid.toRows)
private def box18175_14_gram13_run0 : Option (Grid 12) := box18175_14_gram13_run0Rows.map Grid.ofRows
private theorem box18175_14_gram13_run0_eq : (box18175_14_gram11_right.bind (run row18175Orientation.signs 9 0x92a6a69292a6a692b35297a3b2a392a372a3)) = box18175_14_gram13_run0 := by decide +kernel

private theorem box18175_14_gram13_run : box18175_14_gram11_right.bind (run row18175Orientation.signs 9 0x92a6a69292a6a692b35297a3b2a392a372a3) = box18175_14_gram13_run0 :=
  box18175_14_gram13_run0_eq

private def box18175_14_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_14_gram13_run0 0 0 1 10 (140040816230015) false).map Grid.toRows)
private def box18175_14_gram13_left : Option (Grid 12) := box18175_14_gram13_leftRows.map Grid.ofRows
private theorem box18175_14_gram13_left_eq : splitChild? row18175Orientation.signs box18175_14_gram13_run0 0 0 1 10 (140040816230015) false = box18175_14_gram13_left := by decide +kernel

private def box18175_14_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_14_gram13_run0 0 0 1 10 (140040816230015) true).map Grid.toRows)
private def box18175_14_gram13_right : Option (Grid 12) := box18175_14_gram13_rightRows.map Grid.ofRows
private theorem box18175_14_gram13_right_eq : splitChild? row18175Orientation.signs box18175_14_gram13_run0 0 0 1 10 (140040816230015) true = box18175_14_gram13_right := by decide +kernel

private def box18175_14_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_14_gram13_left.bind (run row18175Orientation.signs 32 0x8742743287b182b172b142313240214021304210321042b821b8b2a7a2b5b4a5b1a572a3ba73b35272b1b2a18271b431ba2142a0213072103210b3a7a2b5b1a570a3ba73b35287b172b1b2a1a051ba21502121303210b1a521a554a1a431))).map Grid.toRows)
private def box18175_14_gram14_run0 : Option (Grid 12) := box18175_14_gram14_run0Rows.map Grid.ofRows
private theorem box18175_14_gram14_run0_eq : (box18175_14_gram13_left.bind (run row18175Orientation.signs 32 0x8742743287b182b172b142313240214021304210321042b821b8b2a7a2b5b4a5b1a572a3ba73b35272b1b2a18271b431ba2142a0213072103210b3a7a2b5b1a570a3ba73b35287b172b1b2a1a051ba21502121303210b1a521a554a1a431)) = box18175_14_gram14_run0 := by decide +kernel

private def box18175_14_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_14_gram14_run0.bind (run row18175Orientation.signs 15 0x8742743287b182b172b142313240214021304210321042b821b8b2a7a2b5))).map Grid.toRows)
private def box18175_14_gram14_run32 : Option (Grid 12) := box18175_14_gram14_run32Rows.map Grid.ofRows
private theorem box18175_14_gram14_run32_eq : (box18175_14_gram14_run0.bind (run row18175Orientation.signs 15 0x8742743287b182b172b142313240214021304210321042b821b8b2a7a2b5)) = box18175_14_gram14_run32 := by decide +kernel

private theorem box18175_14_gram14_run : box18175_14_gram13_left.bind (run row18175Orientation.signs 47 0x8742743287b182b172b142313240214021304210321042b821b8b2a7a2b5b4a5b1a572a3ba73b35272b1b2a18271b431ba2142a0213072103210b3a7a2b5b1a570a3ba73b35287b172b1b2a1a051ba21502121303210b1a521a554a1a431) = box18175_14_gram14_run32 :=
  run_from_eq row18175Orientation.signs 32 15 0x8742743287b182b172b142313240214021304210321042b821b8b2a7a2b5b4a5b1a572a3ba73b35272b1b2a18271b431ba2142a0213072103210b3a7a2b5b1a570a3ba73b35287b172b1b2a1a051ba21502121303210b1a521a554a1a431 box18175_14_gram14_run0_eq (box18175_14_gram14_run32_eq)

def box18175_14_gram14 : Tree 12 := .close 47 0x8742743287b182b172b142313240214021304210321042b821b8b2a7a2b5b4a5b1a572a3ba73b35272b1b2a18271b431ba2142a0213072103210b3a7a2b5b1a570a3ba73b35287b172b1b2a1a051ba21502121303210b1a521a554a1a431
private theorem box18175_14_gram14_checked : box18175_14_gram14.checkToFrom row18175Orientation.signs (fun _ => false) box18175_14_gram13_left = true :=
  Tree.checkToFrom_close_eq box18175_14_gram14_run (by decide +kernel)

private def box18175_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_14_gram13_right.bind (run row18175Orientation.signs 32 0x928692a3a2739872986272b1827121402130321042b8b2a72187928692a372a3987287b172b18271b43142a032a07210b3a7b4a5b1a5b2a371a370a354a1ba71a051a041a431))).map Grid.toRows)
private def box18175_14_gram15_run0 : Option (Grid 12) := box18175_14_gram15_run0Rows.map Grid.ofRows
private theorem box18175_14_gram15_run0_eq : (box18175_14_gram13_right.bind (run row18175Orientation.signs 32 0x928692a3a2739872986272b1827121402130321042b8b2a72187928692a372a3987287b172b18271b43142a032a07210b3a7b4a5b1a5b2a371a370a354a1ba71a051a041a431)) = box18175_14_gram15_run0 := by decide +kernel

private def box18175_14_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_14_gram15_run0.bind (run row18175Orientation.signs 3 0x928692a3a273))).map Grid.toRows)
private def box18175_14_gram15_run32 : Option (Grid 12) := box18175_14_gram15_run32Rows.map Grid.ofRows
private theorem box18175_14_gram15_run32_eq : (box18175_14_gram15_run0.bind (run row18175Orientation.signs 3 0x928692a3a273)) = box18175_14_gram15_run32 := by decide +kernel

private theorem box18175_14_gram15_run : box18175_14_gram13_right.bind (run row18175Orientation.signs 35 0x928692a3a2739872986272b1827121402130321042b8b2a72187928692a372a3987287b172b18271b43142a032a07210b3a7b4a5b1a5b2a371a370a354a1ba71a051a041a431) = box18175_14_gram15_run32 :=
  run_from_eq row18175Orientation.signs 32 3 0x928692a3a2739872986272b1827121402130321042b8b2a72187928692a372a3987287b172b18271b43142a032a07210b3a7b4a5b1a5b2a371a370a354a1ba71a051a041a431 box18175_14_gram15_run0_eq (box18175_14_gram15_run32_eq)

def box18175_14_gram15 : Tree 12 := .close 35 0x928692a3a2739872986272b1827121402130321042b8b2a72187928692a372a3987287b172b18271b43142a032a07210b3a7b4a5b1a5b2a371a370a354a1ba71a051a041a431
private theorem box18175_14_gram15_checked : box18175_14_gram15.checkToFrom row18175Orientation.signs (fun _ => false) box18175_14_gram13_right = true :=
  Tree.checkToFrom_close_eq box18175_14_gram15_run (by decide +kernel)

def box18175_14_gram13 : Tree 12 := .split 9 0x92a6a69292a6a692b35297a3b2a392a372a3 1 10 (140040816230015) box18175_14_gram14 box18175_14_gram15
private theorem box18175_14_gram13_checked : box18175_14_gram13.checkToFrom row18175Orientation.signs (fun _ => false) box18175_14_gram11_right = true :=
  Tree.checkToFrom_split_eq box18175_14_gram13_run box18175_14_gram13_left_eq box18175_14_gram13_right_eq box18175_14_gram14_checked box18175_14_gram15_checked

def box18175_14_gram11 : Tree 12 := .split 17 0x213042103210b3a787b1ba2121303210b2a172a02130321021a570a3a051a041a431 3 10 (-59364621376341) box18175_14_gram12 box18175_14_gram13
private theorem box18175_14_gram11_checked : box18175_14_gram11.checkToFrom row18175Orientation.signs (fun _ => false) box18175_14_gram10_left = true :=
  Tree.checkToFrom_split_eq box18175_14_gram11_run box18175_14_gram11_left_eq box18175_14_gram11_right_eq box18175_14_gram12_checked box18175_14_gram13_checked

private def box18175_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_14_gram10_right.bind (run row18175Orientation.signs 1 0xa031))).map Grid.toRows)
private def box18175_14_gram16_run0 : Option (Grid 12) := box18175_14_gram16_run0Rows.map Grid.ofRows
private theorem box18175_14_gram16_run0_eq : (box18175_14_gram10_right.bind (run row18175Orientation.signs 1 0xa031)) = box18175_14_gram16_run0 := by decide +kernel

private theorem box18175_14_gram16_run : box18175_14_gram10_right.bind (run row18175Orientation.signs 1 0xa031) = box18175_14_gram16_run0 :=
  box18175_14_gram16_run0_eq

def box18175_14_gram16 : Tree 12 := .close 1 0xa031
private theorem box18175_14_gram16_checked : box18175_14_gram16.checkToFrom row18175Orientation.signs (fun _ => false) box18175_14_gram10_right = true :=
  Tree.checkToFrom_close_eq box18175_14_gram16_run (by decide +kernel)

def box18175_14_gram10 : Tree 12 := .split 0 0x0 1 10 (149939188446085) box18175_14_gram11 box18175_14_gram16
private theorem box18175_14_gram10_checked : box18175_14_gram10.checkToFrom row18175Orientation.signs (fun _ => false) box18175_14_gram9_left = true :=
  Tree.checkToFrom_split_eq box18175_14_gram10_run box18175_14_gram10_left_eq box18175_14_gram10_right_eq box18175_14_gram11_checked box18175_14_gram16_checked

private theorem box18175_14_gram17_run : box18175_14_gram9_right.bind (run row18175Orientation.signs 0 0x0) = box18175_14_gram9_right :=
  run_from_zero row18175Orientation.signs 0 box18175_14_gram9_right

private def box18175_14_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_14_gram9_right 0 0 1 10 (149939188446085) false).map Grid.toRows)
private def box18175_14_gram17_left : Option (Grid 12) := box18175_14_gram17_leftRows.map Grid.ofRows
private theorem box18175_14_gram17_left_eq : splitChild? row18175Orientation.signs box18175_14_gram9_right 0 0 1 10 (149939188446085) false = box18175_14_gram17_left := by decide +kernel

private def box18175_14_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_14_gram9_right 0 0 1 10 (149939188446085) true).map Grid.toRows)
private def box18175_14_gram17_right : Option (Grid 12) := box18175_14_gram17_rightRows.map Grid.ofRows
private theorem box18175_14_gram17_right_eq : splitChild? row18175Orientation.signs box18175_14_gram9_right 0 0 1 10 (149939188446085) true = box18175_14_gram17_right := by decide +kernel

private def box18175_14_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_14_gram17_left.bind (run row18175Orientation.signs 17 0xb1a521a5a253a051ba2121303210b1a521a5a2532130321021a5a2532130321021a5))).map Grid.toRows)
private def box18175_14_gram18_run0 : Option (Grid 12) := box18175_14_gram18_run0Rows.map Grid.ofRows
private theorem box18175_14_gram18_run0_eq : (box18175_14_gram17_left.bind (run row18175Orientation.signs 17 0xb1a521a5a253a051ba2121303210b1a521a5a2532130321021a5a2532130321021a5)) = box18175_14_gram18_run0 := by decide +kernel

private theorem box18175_14_gram18_run : box18175_14_gram17_left.bind (run row18175Orientation.signs 17 0xb1a521a5a253a051ba2121303210b1a521a5a2532130321021a5a2532130321021a5) = box18175_14_gram18_run0 :=
  box18175_14_gram18_run0_eq

private def box18175_14_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_14_gram18_run0 0 0 3 10 (-38973781964587) false).map Grid.toRows)
private def box18175_14_gram18_left : Option (Grid 12) := box18175_14_gram18_leftRows.map Grid.ofRows
private theorem box18175_14_gram18_left_eq : splitChild? row18175Orientation.signs box18175_14_gram18_run0 0 0 3 10 (-38973781964587) false = box18175_14_gram18_left := by decide +kernel

private def box18175_14_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_14_gram18_run0 0 0 3 10 (-38973781964587) true).map Grid.toRows)
private def box18175_14_gram18_right : Option (Grid 12) := box18175_14_gram18_rightRows.map Grid.ofRows
private theorem box18175_14_gram18_right_eq : splitChild? row18175Orientation.signs box18175_14_gram18_run0 0 0 3 10 (-38973781964587) true = box18175_14_gram18_right := by decide +kernel

private def box18175_14_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_14_gram18_left.bind (run row18175Orientation.signs 19 0x321092a621a5a253a6922130321092a621a592a3a253a6922130321092a621a592a372a3a253))).map Grid.toRows)
private def box18175_14_gram19_run0 : Option (Grid 12) := box18175_14_gram19_run0Rows.map Grid.ofRows
private theorem box18175_14_gram19_run0_eq : (box18175_14_gram18_left.bind (run row18175Orientation.signs 19 0x321092a621a5a253a6922130321092a621a592a3a253a6922130321092a621a592a372a3a253)) = box18175_14_gram19_run0 := by decide +kernel

private theorem box18175_14_gram19_run : box18175_14_gram18_left.bind (run row18175Orientation.signs 19 0x321092a621a5a253a6922130321092a621a592a3a253a6922130321092a621a592a372a3a253) = box18175_14_gram19_run0 :=
  box18175_14_gram19_run0_eq

private def box18175_14_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_14_gram19_run0 0 0 1 10 (140040816230015) false).map Grid.toRows)
private def box18175_14_gram19_left : Option (Grid 12) := box18175_14_gram19_leftRows.map Grid.ofRows
private theorem box18175_14_gram19_left_eq : splitChild? row18175Orientation.signs box18175_14_gram19_run0 0 0 1 10 (140040816230015) false = box18175_14_gram19_left := by decide +kernel

private def box18175_14_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_14_gram19_run0 0 0 1 10 (140040816230015) true).map Grid.toRows)
private def box18175_14_gram19_right : Option (Grid 12) := box18175_14_gram19_rightRows.map Grid.ofRows
private theorem box18175_14_gram19_right_eq : splitChild? row18175Orientation.signs box18175_14_gram19_run0 0 0 1 10 (140040816230015) true = box18175_14_gram19_right := by decide +kernel

private def box18175_14_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_14_gram19_left.bind (run row18175Orientation.signs 8 0xa152a251a2312130321021a332a1a231))).map Grid.toRows)
private def box18175_14_gram20_run0 : Option (Grid 12) := box18175_14_gram20_run0Rows.map Grid.ofRows
private theorem box18175_14_gram20_run0_eq : (box18175_14_gram19_left.bind (run row18175Orientation.signs 8 0xa152a251a2312130321021a332a1a231)) = box18175_14_gram20_run0 := by decide +kernel

private theorem box18175_14_gram20_run : box18175_14_gram19_left.bind (run row18175Orientation.signs 8 0xa152a251a2312130321021a332a1a231) = box18175_14_gram20_run0 :=
  box18175_14_gram20_run0_eq

def box18175_14_gram20 : Tree 12 := .close 8 0xa152a251a2312130321021a332a1a231
private theorem box18175_14_gram20_checked : box18175_14_gram20.checkToFrom row18175Orientation.signs (fun _ => false) box18175_14_gram19_left = true :=
  Tree.checkToFrom_close_eq box18175_14_gram20_run (by decide +kernel)

private def box18175_14_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_14_gram19_right.bind (run row18175Orientation.signs 7 0x87b172b1b1a571a3b2a1ba71a051))).map Grid.toRows)
private def box18175_14_gram21_run0 : Option (Grid 12) := box18175_14_gram21_run0Rows.map Grid.ofRows
private theorem box18175_14_gram21_run0_eq : (box18175_14_gram19_right.bind (run row18175Orientation.signs 7 0x87b172b1b1a571a3b2a1ba71a051)) = box18175_14_gram21_run0 := by decide +kernel

private theorem box18175_14_gram21_run : box18175_14_gram19_right.bind (run row18175Orientation.signs 7 0x87b172b1b1a571a3b2a1ba71a051) = box18175_14_gram21_run0 :=
  box18175_14_gram21_run0_eq

private def box18175_14_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_14_gram21_run0 0 0 3 10 (-44071491817526) false).map Grid.toRows)
private def box18175_14_gram21_left : Option (Grid 12) := box18175_14_gram21_leftRows.map Grid.ofRows
private theorem box18175_14_gram21_left_eq : splitChild? row18175Orientation.signs box18175_14_gram21_run0 0 0 3 10 (-44071491817526) false = box18175_14_gram21_left := by decide +kernel

private def box18175_14_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_14_gram21_run0 0 0 3 10 (-44071491817526) true).map Grid.toRows)
private def box18175_14_gram21_right : Option (Grid 12) := box18175_14_gram21_rightRows.map Grid.ofRows
private theorem box18175_14_gram21_right_eq : splitChild? row18175Orientation.signs box18175_14_gram21_run0 0 0 3 10 (-44071491817526) true = box18175_14_gram21_right := by decide +kernel

private def box18175_14_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_14_gram21_left.bind (run row18175Orientation.signs 25 0x312032a9928721878296928692a3a2539872986287b172b1b271827132a021307210321021a597a392a371a370a3a253a031))).map Grid.toRows)
private def box18175_14_gram22_run0 : Option (Grid 12) := box18175_14_gram22_run0Rows.map Grid.ofRows
private theorem box18175_14_gram22_run0_eq : (box18175_14_gram21_left.bind (run row18175Orientation.signs 25 0x312032a9928721878296928692a3a2539872986287b172b1b271827132a021307210321021a597a392a371a370a3a253a031)) = box18175_14_gram22_run0 := by decide +kernel

private theorem box18175_14_gram22_run : box18175_14_gram21_left.bind (run row18175Orientation.signs 25 0x312032a9928721878296928692a3a2539872986287b172b1b271827132a021307210321021a597a392a371a370a3a253a031) = box18175_14_gram22_run0 :=
  box18175_14_gram22_run0_eq

def box18175_14_gram22 : Tree 12 := .close 25 0x312032a9928721878296928692a3a2539872986287b172b1b271827132a021307210321021a597a392a371a370a3a253a031
private theorem box18175_14_gram22_checked : box18175_14_gram22.checkToFrom row18175Orientation.signs (fun _ => false) box18175_14_gram21_left = true :=
  Tree.checkToFrom_close_eq box18175_14_gram22_run (by decide +kernel)

private def box18175_14_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_14_gram21_right.bind (run row18175Orientation.signs 19 0x928692a3a25398629871827172a032a091a4935497a395a392a371a370a354a153a1a431a031))).map Grid.toRows)
private def box18175_14_gram23_run0 : Option (Grid 12) := box18175_14_gram23_run0Rows.map Grid.ofRows
private theorem box18175_14_gram23_run0_eq : (box18175_14_gram21_right.bind (run row18175Orientation.signs 19 0x928692a3a25398629871827172a032a091a4935497a395a392a371a370a354a153a1a431a031)) = box18175_14_gram23_run0 := by decide +kernel

private theorem box18175_14_gram23_run : box18175_14_gram21_right.bind (run row18175Orientation.signs 19 0x928692a3a25398629871827172a032a091a4935497a395a392a371a370a354a153a1a431a031) = box18175_14_gram23_run0 :=
  box18175_14_gram23_run0_eq

def box18175_14_gram23 : Tree 12 := .close 19 0x928692a3a25398629871827172a032a091a4935497a395a392a371a370a354a153a1a431a031
private theorem box18175_14_gram23_checked : box18175_14_gram23.checkToFrom row18175Orientation.signs (fun _ => false) box18175_14_gram21_right = true :=
  Tree.checkToFrom_close_eq box18175_14_gram23_run (by decide +kernel)

def box18175_14_gram21 : Tree 12 := .split 7 0x87b172b1b1a571a3b2a1ba71a051 3 10 (-44071491817526) box18175_14_gram22 box18175_14_gram23
private theorem box18175_14_gram21_checked : box18175_14_gram21.checkToFrom row18175Orientation.signs (fun _ => false) box18175_14_gram19_right = true :=
  Tree.checkToFrom_split_eq box18175_14_gram21_run box18175_14_gram21_left_eq box18175_14_gram21_right_eq box18175_14_gram22_checked box18175_14_gram23_checked

def box18175_14_gram19 : Tree 12 := .split 19 0x321092a621a5a253a6922130321092a621a592a3a253a6922130321092a621a592a372a3a253 1 10 (140040816230015) box18175_14_gram20 box18175_14_gram21
private theorem box18175_14_gram19_checked : box18175_14_gram19.checkToFrom row18175Orientation.signs (fun _ => false) box18175_14_gram18_left = true :=
  Tree.checkToFrom_split_eq box18175_14_gram19_run box18175_14_gram19_left_eq box18175_14_gram19_right_eq box18175_14_gram20_checked box18175_14_gram21_checked

private def box18175_14_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_14_gram18_right.bind (run row18175Orientation.signs 32 0x72b1b28172818271b2518721213032108296b1a592a372a321a3a132a231ba21984021303210807474a321a390a370a3a25387b153a1a051a431a031502121303210))).map Grid.toRows)
private def box18175_14_gram24_run0 : Option (Grid 12) := box18175_14_gram24_run0Rows.map Grid.ofRows
private theorem box18175_14_gram24_run0_eq : (box18175_14_gram18_right.bind (run row18175Orientation.signs 32 0x72b1b28172818271b2518721213032108296b1a592a372a321a3a132a231ba21984021303210807474a321a390a370a3a25387b153a1a051a431a031502121303210)) = box18175_14_gram24_run0 := by decide +kernel

private def box18175_14_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_14_gram24_run0.bind (run row18175Orientation.signs 1 0x72b1))).map Grid.toRows)
private def box18175_14_gram24_run32 : Option (Grid 12) := box18175_14_gram24_run32Rows.map Grid.ofRows
private theorem box18175_14_gram24_run32_eq : (box18175_14_gram24_run0.bind (run row18175Orientation.signs 1 0x72b1)) = box18175_14_gram24_run32 := by decide +kernel

private theorem box18175_14_gram24_run : box18175_14_gram18_right.bind (run row18175Orientation.signs 33 0x72b1b28172818271b2518721213032108296b1a592a372a321a3a132a231ba21984021303210807474a321a390a370a3a25387b153a1a051a431a031502121303210) = box18175_14_gram24_run32 :=
  run_from_eq row18175Orientation.signs 32 1 0x72b1b28172818271b2518721213032108296b1a592a372a321a3a132a231ba21984021303210807474a321a390a370a3a25387b153a1a051a431a031502121303210 box18175_14_gram24_run0_eq (box18175_14_gram24_run32_eq)

def box18175_14_gram24 : Tree 12 := .close 33 0x72b1b28172818271b2518721213032108296b1a592a372a321a3a132a231ba21984021303210807474a321a390a370a3a25387b153a1a051a431a031502121303210
private theorem box18175_14_gram24_checked : box18175_14_gram24.checkToFrom row18175Orientation.signs (fun _ => false) box18175_14_gram18_right = true :=
  Tree.checkToFrom_close_eq box18175_14_gram24_run (by decide +kernel)

def box18175_14_gram18 : Tree 12 := .split 17 0xb1a521a5a253a051ba2121303210b1a521a5a2532130321021a5a2532130321021a5 3 10 (-38973781964587) box18175_14_gram19 box18175_14_gram24
private theorem box18175_14_gram18_checked : box18175_14_gram18.checkToFrom row18175Orientation.signs (fun _ => false) box18175_14_gram17_left = true :=
  Tree.checkToFrom_split_eq box18175_14_gram18_run box18175_14_gram18_left_eq box18175_14_gram18_right_eq box18175_14_gram19_checked box18175_14_gram24_checked

private def box18175_14_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_14_gram17_right.bind (run row18175Orientation.signs 15 0xb2512130421092a6215387b132a0b3a5b1a571a3ba71a451a051a041a431))).map Grid.toRows)
private def box18175_14_gram25_run0 : Option (Grid 12) := box18175_14_gram25_run0Rows.map Grid.ofRows
private theorem box18175_14_gram25_run0_eq : (box18175_14_gram17_right.bind (run row18175Orientation.signs 15 0xb2512130421092a6215387b132a0b3a5b1a571a3ba71a451a051a041a431)) = box18175_14_gram25_run0 := by decide +kernel

private theorem box18175_14_gram25_run : box18175_14_gram17_right.bind (run row18175Orientation.signs 15 0xb2512130421092a6215387b132a0b3a5b1a571a3ba71a451a051a041a431) = box18175_14_gram25_run0 :=
  box18175_14_gram25_run0_eq

private def box18175_14_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_14_gram25_run0 0 0 3 10 (-38973781964587) false).map Grid.toRows)
private def box18175_14_gram25_left : Option (Grid 12) := box18175_14_gram25_leftRows.map Grid.ofRows
private theorem box18175_14_gram25_left_eq : splitChild? row18175Orientation.signs box18175_14_gram25_run0 0 0 3 10 (-38973781964587) false = box18175_14_gram25_left := by decide +kernel

private def box18175_14_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_14_gram25_run0 0 0 3 10 (-38973781964587) true).map Grid.toRows)
private def box18175_14_gram25_right : Option (Grid 12) := box18175_14_gram25_rightRows.map Grid.ofRows
private theorem box18175_14_gram25_right_eq : splitChild? row18175Orientation.signs box18175_14_gram25_run0 0 0 3 10 (-38973781964587) true = box18175_14_gram25_right := by decide +kernel

private def box18175_14_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_14_gram25_left.bind (run row18175Orientation.signs 32 0x704274327281423172902170324042b8729882969286b2a392a398629871827132a07430213072108296928692a3a25321537043986287b172b1987182719041b43172a042a032a0b3a7b4a597a374a392a372a391a371a390a370a3a25354a1a431a031))).map Grid.toRows)
private def box18175_14_gram26_run0 : Option (Grid 12) := box18175_14_gram26_run0Rows.map Grid.ofRows
private theorem box18175_14_gram26_run0_eq : (box18175_14_gram25_left.bind (run row18175Orientation.signs 32 0x704274327281423172902170324042b8729882969286b2a392a398629871827132a07430213072108296928692a3a25321537043986287b172b1987182719041b43172a042a032a0b3a7b4a597a374a392a372a391a371a390a370a3a25354a1a431a031)) = box18175_14_gram26_run0 := by decide +kernel

private def box18175_14_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_14_gram26_run0.bind (run row18175Orientation.signs 18 0x704274327281423172902170324042b8729882969286b2a392a398629871827132a07430))).map Grid.toRows)
private def box18175_14_gram26_run32 : Option (Grid 12) := box18175_14_gram26_run32Rows.map Grid.ofRows
private theorem box18175_14_gram26_run32_eq : (box18175_14_gram26_run0.bind (run row18175Orientation.signs 18 0x704274327281423172902170324042b8729882969286b2a392a398629871827132a07430)) = box18175_14_gram26_run32 := by decide +kernel

private theorem box18175_14_gram26_run : box18175_14_gram25_left.bind (run row18175Orientation.signs 50 0x704274327281423172902170324042b8729882969286b2a392a398629871827132a07430213072108296928692a3a25321537043986287b172b1987182719041b43172a042a032a0b3a7b4a597a374a392a372a391a371a390a370a3a25354a1a431a031) = box18175_14_gram26_run32 :=
  run_from_eq row18175Orientation.signs 32 18 0x704274327281423172902170324042b8729882969286b2a392a398629871827132a07430213072108296928692a3a25321537043986287b172b1987182719041b43172a042a032a0b3a7b4a597a374a392a372a391a371a390a370a3a25354a1a431a031 box18175_14_gram26_run0_eq (box18175_14_gram26_run32_eq)

def box18175_14_gram26 : Tree 12 := .close 50 0x704274327281423172902170324042b8729882969286b2a392a398629871827132a07430213072108296928692a3a25321537043986287b172b1987182719041b43172a042a032a0b3a7b4a597a374a392a372a391a371a390a370a3a25354a1a431a031
private theorem box18175_14_gram26_checked : box18175_14_gram26.checkToFrom row18175Orientation.signs (fun _ => false) box18175_14_gram25_left = true :=
  Tree.checkToFrom_close_eq box18175_14_gram26_run (by decide +kernel)

private def box18175_14_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_14_gram25_right.bind (run row18175Orientation.signs 29 0x214021303210429692a3214332406498429698624231649892a6a69298628271213092a692a372a3a253a69287b172b132a092a372a371a3a253))).map Grid.toRows)
private def box18175_14_gram27_run0 : Option (Grid 12) := box18175_14_gram27_run0Rows.map Grid.ofRows
private theorem box18175_14_gram27_run0_eq : (box18175_14_gram25_right.bind (run row18175Orientation.signs 29 0x214021303210429692a3214332406498429698624231649892a6a69298628271213092a692a372a3a253a69287b172b132a092a372a371a3a253)) = box18175_14_gram27_run0 := by decide +kernel

private theorem box18175_14_gram27_run : box18175_14_gram25_right.bind (run row18175Orientation.signs 29 0x214021303210429692a3214332406498429698624231649892a6a69298628271213092a692a372a3a253a69287b172b132a092a372a371a3a253) = box18175_14_gram27_run0 :=
  box18175_14_gram27_run0_eq

def box18175_14_gram27 : Tree 12 := .close 29 0x214021303210429692a3214332406498429698624231649892a6a69298628271213092a692a372a3a253a69287b172b132a092a372a371a3a253
private theorem box18175_14_gram27_checked : box18175_14_gram27.checkToFrom row18175Orientation.signs (fun _ => false) box18175_14_gram25_right = true :=
  Tree.checkToFrom_close_eq box18175_14_gram27_run (by decide +kernel)

def box18175_14_gram25 : Tree 12 := .split 15 0xb2512130421092a6215387b132a0b3a5b1a571a3ba71a451a051a041a431 3 10 (-38973781964587) box18175_14_gram26 box18175_14_gram27
private theorem box18175_14_gram25_checked : box18175_14_gram25.checkToFrom row18175Orientation.signs (fun _ => false) box18175_14_gram17_right = true :=
  Tree.checkToFrom_split_eq box18175_14_gram25_run box18175_14_gram25_left_eq box18175_14_gram25_right_eq box18175_14_gram26_checked box18175_14_gram27_checked

def box18175_14_gram17 : Tree 12 := .split 0 0x0 1 10 (149939188446085) box18175_14_gram18 box18175_14_gram25
private theorem box18175_14_gram17_checked : box18175_14_gram17.checkToFrom row18175Orientation.signs (fun _ => false) box18175_14_gram9_right = true :=
  Tree.checkToFrom_split_eq box18175_14_gram17_run box18175_14_gram17_left_eq box18175_14_gram17_right_eq box18175_14_gram18_checked box18175_14_gram25_checked

def box18175_14_gram9 : Tree 12 := .split 0 0x0 3 10 (-49169201670464) box18175_14_gram10 box18175_14_gram17
private theorem box18175_14_gram9_checked : box18175_14_gram9.checkToFrom row18175Orientation.signs (fun _ => false) box18175_14_gram8_left = true :=
  Tree.checkToFrom_split_eq box18175_14_gram9_run box18175_14_gram9_left_eq box18175_14_gram9_right_eq box18175_14_gram10_checked box18175_14_gram17_checked

private def box18175_14_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_14_gram8_right.bind (run row18175Orientation.signs 1 0xa031))).map Grid.toRows)
private def box18175_14_gram28_run0 : Option (Grid 12) := box18175_14_gram28_run0Rows.map Grid.ofRows
private theorem box18175_14_gram28_run0_eq : (box18175_14_gram8_right.bind (run row18175Orientation.signs 1 0xa031)) = box18175_14_gram28_run0 := by decide +kernel

private theorem box18175_14_gram28_run : box18175_14_gram8_right.bind (run row18175Orientation.signs 1 0xa031) = box18175_14_gram28_run0 :=
  box18175_14_gram28_run0_eq

def box18175_14_gram28 : Tree 12 := .close 1 0xa031
private theorem box18175_14_gram28_checked : box18175_14_gram28.checkToFrom row18175Orientation.signs (fun _ => false) box18175_14_gram8_right = true :=
  Tree.checkToFrom_close_eq box18175_14_gram28_run (by decide +kernel)

def box18175_14_gram8 : Tree 12 := .split 0 0x0 1 10 (169735932878225) box18175_14_gram9 box18175_14_gram28
private theorem box18175_14_gram8_checked : box18175_14_gram8.checkToFrom row18175Orientation.signs (fun _ => false) box18175_14_gram6_right = true :=
  Tree.checkToFrom_split_eq box18175_14_gram8_run box18175_14_gram8_left_eq box18175_14_gram8_right_eq box18175_14_gram9_checked box18175_14_gram28_checked

def box18175_14_gram6 : Tree 12 := .split 9 0x502121303210215321303210ba71a3412130 3 10 (-69560041082218) box18175_14_gram7 box18175_14_gram8
private theorem box18175_14_gram6_checked : box18175_14_gram6.checkToFrom row18175Orientation.signs (fun _ => false) box18175_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box18175_14_gram6_run box18175_14_gram6_left_eq box18175_14_gram6_right_eq box18175_14_gram7_checked box18175_14_gram8_checked

def box18175_14_gram0 : Tree 12 := .split 1 0x8041 1 10 (130142444013945) box18175_14_gram1 box18175_14_gram6
private theorem box18175_14_gram0_checked : box18175_14_gram0.checkToFrom row18175Orientation.signs (fun _ => false) box18175_14_start = true :=
  Tree.checkToFrom_split_eq box18175_14_gram0_run box18175_14_gram0_left_eq box18175_14_gram0_right_eq box18175_14_gram1_checked box18175_14_gram6_checked

def box18175_14 : CoherenceTree 12 := .box box18175_14_gram0

theorem box18175_14_checked : box18175_14.withAngles row18175Pattern row18175Orientation.signs row18175Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row18175Pattern) (s := row18175Orientation.signs) (cuts := row18175Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box18175_14_gram0)
    box18175_14_start_eq box18175_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
