module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part61.Row18175Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part61.Row18175Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 18175 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box18175_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row18175Pattern row18175Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box18175_13_start : Option (Grid 12) := box18175_13_startRows.map Grid.ofRows
private theorem box18175_13_start_eq : (some (angleStart row18175Pattern row18175Cuts (208590549928640, 208959985835573))) = box18175_13_start := by decide +kernel

private theorem box18175_13_gram0_run : box18175_13_start.bind (run row18175Orientation.signs 0 0x0) = box18175_13_start :=
  run_from_zero row18175Orientation.signs 0 box18175_13_start

private def box18175_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_13_start 0 0 1 10 (129841452084707) false).map Grid.toRows)
private def box18175_13_gram0_left : Option (Grid 12) := box18175_13_gram0_leftRows.map Grid.ofRows
private theorem box18175_13_gram0_left_eq : splitChild? row18175Orientation.signs box18175_13_start 0 0 1 10 (129841452084707) false = box18175_13_gram0_left := by decide +kernel

private def box18175_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_13_start 0 0 1 10 (129841452084707) true).map Grid.toRows)
private def box18175_13_gram0_right : Option (Grid 12) := box18175_13_gram0_rightRows.map Grid.ofRows
private theorem box18175_13_gram0_right_eq : splitChild? row18175Orientation.signs box18175_13_start 0 0 1 10 (129841452084707) true = box18175_13_gram0_right := by decide +kernel

private def box18175_13_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_13_gram0_left.bind (run row18175Orientation.signs 28 0xa3b7ba2121303210b352a132b2a121303210a3b7b352a132b2a1ba2121303210a3b7b352b2a1ba21213032102130321021a5b2a121303210))).map Grid.toRows)
private def box18175_13_gram1_run0 : Option (Grid 12) := box18175_13_gram1_run0Rows.map Grid.ofRows
private theorem box18175_13_gram1_run0_eq : (box18175_13_gram0_left.bind (run row18175Orientation.signs 28 0xa3b7ba2121303210b352a132b2a121303210a3b7b352a132b2a1ba2121303210a3b7b352b2a1ba21213032102130321021a5b2a121303210)) = box18175_13_gram1_run0 := by decide +kernel

private theorem box18175_13_gram1_run : box18175_13_gram0_left.bind (run row18175Orientation.signs 28 0xa3b7ba2121303210b352a132b2a121303210a3b7b352a132b2a1ba2121303210a3b7b352b2a1ba21213032102130321021a5b2a121303210) = box18175_13_gram1_run0 :=
  box18175_13_gram1_run0_eq

private def box18175_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_13_gram1_run0 0 0 1 10 (104394062055696) false).map Grid.toRows)
private def box18175_13_gram1_left : Option (Grid 12) := box18175_13_gram1_leftRows.map Grid.ofRows
private theorem box18175_13_gram1_left_eq : splitChild? row18175Orientation.signs box18175_13_gram1_run0 0 0 1 10 (104394062055696) false = box18175_13_gram1_left := by decide +kernel

private def box18175_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_13_gram1_run0 0 0 1 10 (104394062055696) true).map Grid.toRows)
private def box18175_13_gram1_right : Option (Grid 12) := box18175_13_gram1_rightRows.map Grid.ofRows
private theorem box18175_13_gram1_right_eq : splitChild? row18175Orientation.signs box18175_13_gram1_run0 0 0 1 10 (104394062055696) true = box18175_13_gram1_right := by decide +kernel

private def box18175_13_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_13_gram1_left.bind (run row18175Orientation.signs 2 0xa251a231))).map Grid.toRows)
private def box18175_13_gram2_run0 : Option (Grid 12) := box18175_13_gram2_run0Rows.map Grid.ofRows
private theorem box18175_13_gram2_run0_eq : (box18175_13_gram1_left.bind (run row18175Orientation.signs 2 0xa251a231)) = box18175_13_gram2_run0 := by decide +kernel

private theorem box18175_13_gram2_run : box18175_13_gram1_left.bind (run row18175Orientation.signs 2 0xa251a231) = box18175_13_gram2_run0 :=
  box18175_13_gram2_run0_eq

def box18175_13_gram2 : Tree 12 := .close 2 0xa251a231
private theorem box18175_13_gram2_checked : box18175_13_gram2.checkToFrom row18175Orientation.signs (fun _ => false) box18175_13_gram1_left = true :=
  Tree.checkToFrom_close_eq box18175_13_gram2_run (by decide +kernel)

private def box18175_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_13_gram1_right.bind (run row18175Orientation.signs 6 0xa3b7b3a7b352b2a1ba21a321))).map Grid.toRows)
private def box18175_13_gram3_run0 : Option (Grid 12) := box18175_13_gram3_run0Rows.map Grid.ofRows
private theorem box18175_13_gram3_run0_eq : (box18175_13_gram1_right.bind (run row18175Orientation.signs 6 0xa3b7b3a7b352b2a1ba21a321)) = box18175_13_gram3_run0 := by decide +kernel

private theorem box18175_13_gram3_run : box18175_13_gram1_right.bind (run row18175Orientation.signs 6 0xa3b7b3a7b352b2a1ba21a321) = box18175_13_gram3_run0 :=
  box18175_13_gram3_run0_eq

private def box18175_13_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_13_gram3_run0 0 0 3 10 (-60214801812419) false).map Grid.toRows)
private def box18175_13_gram3_left : Option (Grid 12) := box18175_13_gram3_leftRows.map Grid.ofRows
private theorem box18175_13_gram3_left_eq : splitChild? row18175Orientation.signs box18175_13_gram3_run0 0 0 3 10 (-60214801812419) false = box18175_13_gram3_left := by decide +kernel

private def box18175_13_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_13_gram3_run0 0 0 3 10 (-60214801812419) true).map Grid.toRows)
private def box18175_13_gram3_right : Option (Grid 12) := box18175_13_gram3_rightRows.map Grid.ofRows
private theorem box18175_13_gram3_right_eq : splitChild? row18175Orientation.signs box18175_13_gram3_run0 0 0 3 10 (-60214801812419) true = box18175_13_gram3_right := by decide +kernel

private def box18175_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_13_gram3_left.bind (run row18175Orientation.signs 5 0x312032bab3a7a2b5ba73))).map Grid.toRows)
private def box18175_13_gram4_run0 : Option (Grid 12) := box18175_13_gram4_run0Rows.map Grid.ofRows
private theorem box18175_13_gram4_run0_eq : (box18175_13_gram3_left.bind (run row18175Orientation.signs 5 0x312032bab3a7a2b5ba73)) = box18175_13_gram4_run0 := by decide +kernel

private theorem box18175_13_gram4_run : box18175_13_gram3_left.bind (run row18175Orientation.signs 5 0x312032bab3a7a2b5ba73) = box18175_13_gram4_run0 :=
  box18175_13_gram4_run0_eq

def box18175_13_gram4 : Tree 12 := .close 5 0x312032bab3a7a2b5ba73
private theorem box18175_13_gram4_checked : box18175_13_gram4.checkToFrom row18175Orientation.signs (fun _ => false) box18175_13_gram3_left = true :=
  Tree.checkToFrom_close_eq box18175_13_gram4_run (by decide +kernel)

private def box18175_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_13_gram3_right.bind (run row18175Orientation.signs 2 0x21a5a231))).map Grid.toRows)
private def box18175_13_gram5_run0 : Option (Grid 12) := box18175_13_gram5_run0Rows.map Grid.ofRows
private theorem box18175_13_gram5_run0_eq : (box18175_13_gram3_right.bind (run row18175Orientation.signs 2 0x21a5a231)) = box18175_13_gram5_run0 := by decide +kernel

private theorem box18175_13_gram5_run : box18175_13_gram3_right.bind (run row18175Orientation.signs 2 0x21a5a231) = box18175_13_gram5_run0 :=
  box18175_13_gram5_run0_eq

def box18175_13_gram5 : Tree 12 := .close 2 0x21a5a231
private theorem box18175_13_gram5_checked : box18175_13_gram5.checkToFrom row18175Orientation.signs (fun _ => false) box18175_13_gram3_right = true :=
  Tree.checkToFrom_close_eq box18175_13_gram5_run (by decide +kernel)

def box18175_13_gram3 : Tree 12 := .split 6 0xa3b7b3a7b352b2a1ba21a321 3 10 (-60214801812419) box18175_13_gram4 box18175_13_gram5
private theorem box18175_13_gram3_checked : box18175_13_gram3.checkToFrom row18175Orientation.signs (fun _ => false) box18175_13_gram1_right = true :=
  Tree.checkToFrom_split_eq box18175_13_gram3_run box18175_13_gram3_left_eq box18175_13_gram3_right_eq box18175_13_gram4_checked box18175_13_gram5_checked

def box18175_13_gram1 : Tree 12 := .split 28 0xa3b7ba2121303210b352a132b2a121303210a3b7b352a132b2a1ba2121303210a3b7b352b2a1ba21213032102130321021a5b2a121303210 1 10 (104394062055696) box18175_13_gram2 box18175_13_gram3
private theorem box18175_13_gram1_checked : box18175_13_gram1.checkToFrom row18175Orientation.signs (fun _ => false) box18175_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box18175_13_gram1_run box18175_13_gram1_left_eq box18175_13_gram1_right_eq box18175_13_gram2_checked box18175_13_gram3_checked

private def box18175_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_13_gram0_right.bind (run row18175Orientation.signs 20 0x5021213032102153213032102153213032102153213032102153213032102153ba71a34121303210))).map Grid.toRows)
private def box18175_13_gram6_run0 : Option (Grid 12) := box18175_13_gram6_run0Rows.map Grid.ofRows
private theorem box18175_13_gram6_run0_eq : (box18175_13_gram0_right.bind (run row18175Orientation.signs 20 0x5021213032102153213032102153213032102153213032102153213032102153ba71a34121303210)) = box18175_13_gram6_run0 := by decide +kernel

private theorem box18175_13_gram6_run : box18175_13_gram0_right.bind (run row18175Orientation.signs 20 0x5021213032102153213032102153213032102153213032102153213032102153ba71a34121303210) = box18175_13_gram6_run0 :=
  box18175_13_gram6_run0_eq

private def box18175_13_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_13_gram6_run0 0 0 3 10 (-69524309676290) false).map Grid.toRows)
private def box18175_13_gram6_left : Option (Grid 12) := box18175_13_gram6_leftRows.map Grid.ofRows
private theorem box18175_13_gram6_left_eq : splitChild? row18175Orientation.signs box18175_13_gram6_run0 0 0 3 10 (-69524309676290) false = box18175_13_gram6_left := by decide +kernel

private def box18175_13_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_13_gram6_run0 0 0 3 10 (-69524309676290) true).map Grid.toRows)
private def box18175_13_gram6_right : Option (Grid 12) := box18175_13_gram6_rightRows.map Grid.ofRows
private theorem box18175_13_gram6_right_eq : splitChild? row18175Orientation.signs box18175_13_gram6_run0 0 0 3 10 (-69524309676290) true = box18175_13_gram6_right := by decide +kernel

private def box18175_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_13_gram6_left.bind (run row18175Orientation.signs 32 0x421042b821b772b5b4a5b1a571a3ba73b253754375b182b154a172818271a341b431a431ba2142a032a021a074307230a1302130b310b2104210321032b5b2a372a371a370a3b05287b1a341a041a431b231b03174a072a021a0a130b3a7b0a7b1a570a3a043a132a031))).map Grid.toRows)
private def box18175_13_gram7_run0 : Option (Grid 12) := box18175_13_gram7_run0Rows.map Grid.ofRows
private theorem box18175_13_gram7_run0_eq : (box18175_13_gram6_left.bind (run row18175Orientation.signs 32 0x421042b821b772b5b4a5b1a571a3ba73b253754375b182b154a172818271a341b431a431ba2142a032a021a074307230a1302130b310b2104210321032b5b2a372a371a370a3b05287b1a341a041a431b231b03174a072a021a0a130b3a7b0a7b1a570a3a043a132a031)) = box18175_13_gram7_run0 := by decide +kernel

private def box18175_13_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_13_gram7_run0.bind (run row18175Orientation.signs 21 0x421042b821b772b5b4a5b1a571a3ba73b253754375b182b154a172818271a341b431a431ba2142a032a0))).map Grid.toRows)
private def box18175_13_gram7_run32 : Option (Grid 12) := box18175_13_gram7_run32Rows.map Grid.ofRows
private theorem box18175_13_gram7_run32_eq : (box18175_13_gram7_run0.bind (run row18175Orientation.signs 21 0x421042b821b772b5b4a5b1a571a3ba73b253754375b182b154a172818271a341b431a431ba2142a032a0)) = box18175_13_gram7_run32 := by decide +kernel

private theorem box18175_13_gram7_run : box18175_13_gram6_left.bind (run row18175Orientation.signs 53 0x421042b821b772b5b4a5b1a571a3ba73b253754375b182b154a172818271a341b431a431ba2142a032a021a074307230a1302130b310b2104210321032b5b2a372a371a370a3b05287b1a341a041a431b231b03174a072a021a0a130b3a7b0a7b1a570a3a043a132a031) = box18175_13_gram7_run32 :=
  run_from_eq row18175Orientation.signs 32 21 0x421042b821b772b5b4a5b1a571a3ba73b253754375b182b154a172818271a341b431a431ba2142a032a021a074307230a1302130b310b2104210321032b5b2a372a371a370a3b05287b1a341a041a431b231b03174a072a021a0a130b3a7b0a7b1a570a3a043a132a031 box18175_13_gram7_run0_eq (box18175_13_gram7_run32_eq)

def box18175_13_gram7 : Tree 12 := .close 53 0x421042b821b772b5b4a5b1a571a3ba73b253754375b182b154a172818271a341b431a431ba2142a032a021a074307230a1302130b310b2104210321032b5b2a372a371a370a3b05287b1a341a041a431b231b03174a072a021a0a130b3a7b0a7b1a570a3a043a132a031
private theorem box18175_13_gram7_checked : box18175_13_gram7.checkToFrom row18175Orientation.signs (fun _ => false) box18175_13_gram6_left = true :=
  Tree.checkToFrom_close_eq box18175_13_gram7_run (by decide +kernel)

private theorem box18175_13_gram8_run : box18175_13_gram6_right.bind (run row18175Orientation.signs 0 0x0) = box18175_13_gram6_right :=
  run_from_zero row18175Orientation.signs 0 box18175_13_gram6_right

private def box18175_13_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_13_gram6_right 0 0 1 10 (169400718960140) false).map Grid.toRows)
private def box18175_13_gram8_left : Option (Grid 12) := box18175_13_gram8_leftRows.map Grid.ofRows
private theorem box18175_13_gram8_left_eq : splitChild? row18175Orientation.signs box18175_13_gram6_right 0 0 1 10 (169400718960140) false = box18175_13_gram8_left := by decide +kernel

private def box18175_13_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_13_gram6_right 0 0 1 10 (169400718960140) true).map Grid.toRows)
private def box18175_13_gram8_right : Option (Grid 12) := box18175_13_gram8_rightRows.map Grid.ofRows
private theorem box18175_13_gram8_right_eq : splitChild? row18175Orientation.signs box18175_13_gram6_right 0 0 1 10 (169400718960140) true = box18175_13_gram8_right := by decide +kernel

private theorem box18175_13_gram9_run : box18175_13_gram8_left.bind (run row18175Orientation.signs 0 0x0) = box18175_13_gram8_left :=
  run_from_zero row18175Orientation.signs 0 box18175_13_gram8_left

private def box18175_13_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_13_gram8_left 0 0 3 10 (-48603300889309) false).map Grid.toRows)
private def box18175_13_gram9_left : Option (Grid 12) := box18175_13_gram9_leftRows.map Grid.ofRows
private theorem box18175_13_gram9_left_eq : splitChild? row18175Orientation.signs box18175_13_gram8_left 0 0 3 10 (-48603300889309) false = box18175_13_gram9_left := by decide +kernel

private def box18175_13_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_13_gram8_left 0 0 3 10 (-48603300889309) true).map Grid.toRows)
private def box18175_13_gram9_right : Option (Grid 12) := box18175_13_gram9_rightRows.map Grid.ofRows
private theorem box18175_13_gram9_right_eq : splitChild? row18175Orientation.signs box18175_13_gram8_left 0 0 3 10 (-48603300889309) true = box18175_13_gram9_right := by decide +kernel

private def box18175_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_13_gram9_left.bind (run row18175Orientation.signs 1 0xb3a7))).map Grid.toRows)
private def box18175_13_gram10_run0 : Option (Grid 12) := box18175_13_gram10_run0Rows.map Grid.ofRows
private theorem box18175_13_gram10_run0_eq : (box18175_13_gram9_left.bind (run row18175Orientation.signs 1 0xb3a7)) = box18175_13_gram10_run0 := by decide +kernel

private theorem box18175_13_gram10_run : box18175_13_gram9_left.bind (run row18175Orientation.signs 1 0xb3a7) = box18175_13_gram10_run0 :=
  box18175_13_gram10_run0_eq

private def box18175_13_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_13_gram10_run0 0 0 1 10 (149621085522423) false).map Grid.toRows)
private def box18175_13_gram10_left : Option (Grid 12) := box18175_13_gram10_leftRows.map Grid.ofRows
private theorem box18175_13_gram10_left_eq : splitChild? row18175Orientation.signs box18175_13_gram10_run0 0 0 1 10 (149621085522423) false = box18175_13_gram10_left := by decide +kernel

private def box18175_13_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_13_gram10_run0 0 0 1 10 (149621085522423) true).map Grid.toRows)
private def box18175_13_gram10_right : Option (Grid 12) := box18175_13_gram10_rightRows.map Grid.ofRows
private theorem box18175_13_gram10_right_eq : splitChild? row18175Orientation.signs box18175_13_gram10_run0 0 0 1 10 (149621085522423) true = box18175_13_gram10_right := by decide +kernel

private def box18175_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_13_gram10_left.bind (run row18175Orientation.signs 19 0xb35287b1b3a7b1a5b2a3ba2121303210b3a74231ba2172a021304210321021a570a3b2a1a051))).map Grid.toRows)
private def box18175_13_gram11_run0 : Option (Grid 12) := box18175_13_gram11_run0Rows.map Grid.ofRows
private theorem box18175_13_gram11_run0_eq : (box18175_13_gram10_left.bind (run row18175Orientation.signs 19 0xb35287b1b3a7b1a5b2a3ba2121303210b3a74231ba2172a021304210321021a570a3b2a1a051)) = box18175_13_gram11_run0 := by decide +kernel

private theorem box18175_13_gram11_run : box18175_13_gram10_left.bind (run row18175Orientation.signs 19 0xb35287b1b3a7b1a5b2a3ba2121303210b3a74231ba2172a021304210321021a570a3b2a1a051) = box18175_13_gram11_run0 :=
  box18175_13_gram11_run0_eq

private def box18175_13_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_13_gram11_run0 0 0 3 10 (-59063805282800) false).map Grid.toRows)
private def box18175_13_gram11_left : Option (Grid 12) := box18175_13_gram11_leftRows.map Grid.ofRows
private theorem box18175_13_gram11_left_eq : splitChild? row18175Orientation.signs box18175_13_gram11_run0 0 0 3 10 (-59063805282800) false = box18175_13_gram11_left := by decide +kernel

private def box18175_13_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_13_gram11_run0 0 0 3 10 (-59063805282800) true).map Grid.toRows)
private def box18175_13_gram11_right : Option (Grid 12) := box18175_13_gram11_rightRows.map Grid.ofRows
private theorem box18175_13_gram11_right_eq : splitChild? row18175Orientation.signs box18175_13_gram11_run0 0 0 3 10 (-59063805282800) true = box18175_13_gram11_right := by decide +kernel

private def box18175_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_13_gram11_left.bind (run row18175Orientation.signs 28 0x829692a3a273987287b182b172b13210b2a79286b1a521a592a372a3ba73b35282b182a198717210a8b7b3a7a2b597a3b2a391a370a3ba73))).map Grid.toRows)
private def box18175_13_gram12_run0 : Option (Grid 12) := box18175_13_gram12_run0Rows.map Grid.ofRows
private theorem box18175_13_gram12_run0_eq : (box18175_13_gram11_left.bind (run row18175Orientation.signs 28 0x829692a3a273987287b182b172b13210b2a79286b1a521a592a372a3ba73b35282b182a198717210a8b7b3a7a2b597a3b2a391a370a3ba73)) = box18175_13_gram12_run0 := by decide +kernel

private theorem box18175_13_gram12_run : box18175_13_gram11_left.bind (run row18175Orientation.signs 28 0x829692a3a273987287b182b172b13210b2a79286b1a521a592a372a3ba73b35282b182a198717210a8b7b3a7a2b597a3b2a391a370a3ba73) = box18175_13_gram12_run0 :=
  box18175_13_gram12_run0_eq

def box18175_13_gram12 : Tree 12 := .close 28 0x829692a3a273987287b182b172b13210b2a79286b1a521a592a372a3ba73b35282b182a198717210a8b7b3a7a2b597a3b2a391a370a3ba73
private theorem box18175_13_gram12_checked : box18175_13_gram12.checkToFrom row18175Orientation.signs (fun _ => false) box18175_13_gram11_left = true :=
  Tree.checkToFrom_close_eq box18175_13_gram12_run (by decide +kernel)

private def box18175_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_13_gram11_right.bind (run row18175Orientation.signs 11 0x92a6a69292a6a69292a6a69292a6a69297a392a372a3))).map Grid.toRows)
private def box18175_13_gram13_run0 : Option (Grid 12) := box18175_13_gram13_run0Rows.map Grid.ofRows
private theorem box18175_13_gram13_run0_eq : (box18175_13_gram11_right.bind (run row18175Orientation.signs 11 0x92a6a69292a6a69292a6a69292a6a69297a392a372a3)) = box18175_13_gram13_run0 := by decide +kernel

private theorem box18175_13_gram13_run : box18175_13_gram11_right.bind (run row18175Orientation.signs 11 0x92a6a69292a6a69292a6a69292a6a69297a392a372a3) = box18175_13_gram13_run0 :=
  box18175_13_gram13_run0_eq

private def box18175_13_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_13_gram13_run0 0 0 1 10 (139731268803565) false).map Grid.toRows)
private def box18175_13_gram13_left : Option (Grid 12) := box18175_13_gram13_leftRows.map Grid.ofRows
private theorem box18175_13_gram13_left_eq : splitChild? row18175Orientation.signs box18175_13_gram13_run0 0 0 1 10 (139731268803565) false = box18175_13_gram13_left := by decide +kernel

private def box18175_13_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_13_gram13_run0 0 0 1 10 (139731268803565) true).map Grid.toRows)
private def box18175_13_gram13_right : Option (Grid 12) := box18175_13_gram13_rightRows.map Grid.ofRows
private theorem box18175_13_gram13_right_eq : splitChild? row18175Orientation.signs box18175_13_gram13_run0 0 0 1 10 (139731268803565) true = box18175_13_gram13_right := by decide +kernel

private def box18175_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_13_gram13_left.bind (run row18175Orientation.signs 32 0x21b8b2a78296a2b5b1a592a372a3ba739872b35287b172b18271ba2172a021303210b3a7a2b5b1a5b2a392a370a3ba73b35272b1b2a1a051a031ba21502121303210b3a721a5a051ba21))).map Grid.toRows)
private def box18175_13_gram14_run0 : Option (Grid 12) := box18175_13_gram14_run0Rows.map Grid.ofRows
private theorem box18175_13_gram14_run0_eq : (box18175_13_gram13_left.bind (run row18175Orientation.signs 32 0x21b8b2a78296a2b5b1a592a372a3ba739872b35287b172b18271ba2172a021303210b3a7a2b5b1a5b2a392a370a3ba73b35272b1b2a1a051a031ba21502121303210b3a721a5a051ba21)) = box18175_13_gram14_run0 := by decide +kernel

private def box18175_13_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_13_gram14_run0.bind (run row18175Orientation.signs 5 0x21b8b2a78296a2b5b1a5))).map Grid.toRows)
private def box18175_13_gram14_run32 : Option (Grid 12) := box18175_13_gram14_run32Rows.map Grid.ofRows
private theorem box18175_13_gram14_run32_eq : (box18175_13_gram14_run0.bind (run row18175Orientation.signs 5 0x21b8b2a78296a2b5b1a5)) = box18175_13_gram14_run32 := by decide +kernel

private theorem box18175_13_gram14_run : box18175_13_gram13_left.bind (run row18175Orientation.signs 37 0x21b8b2a78296a2b5b1a592a372a3ba739872b35287b172b18271ba2172a021303210b3a7a2b5b1a5b2a392a370a3ba73b35272b1b2a1a051a031ba21502121303210b3a721a5a051ba21) = box18175_13_gram14_run32 :=
  run_from_eq row18175Orientation.signs 32 5 0x21b8b2a78296a2b5b1a592a372a3ba739872b35287b172b18271ba2172a021303210b3a7a2b5b1a5b2a392a370a3ba73b35272b1b2a1a051a031ba21502121303210b3a721a5a051ba21 box18175_13_gram14_run0_eq (box18175_13_gram14_run32_eq)

def box18175_13_gram14 : Tree 12 := .close 37 0x21b8b2a78296a2b5b1a592a372a3ba739872b35287b172b18271ba2172a021303210b3a7a2b5b1a5b2a392a370a3ba73b35272b1b2a1a051a031ba21502121303210b3a721a5a051ba21
private theorem box18175_13_gram14_checked : box18175_13_gram14.checkToFrom row18175Orientation.signs (fun _ => false) box18175_13_gram13_left = true :=
  Tree.checkToFrom_close_eq box18175_13_gram14_run (by decide +kernel)

private def box18175_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_13_gram13_right.bind (run row18175Orientation.signs 32 0x817287427432713272b172818271423121402130321042b8b2a721878296a2b5b1a592a372a3ba739872b35287b172b18271b43172a032a0b3a7b4a5b1a5b2a371a370a354a1ba71a051a041a431))).map Grid.toRows)
private def box18175_13_gram15_run0 : Option (Grid 12) := box18175_13_gram15_run0Rows.map Grid.ofRows
private theorem box18175_13_gram15_run0_eq : (box18175_13_gram13_right.bind (run row18175Orientation.signs 32 0x817287427432713272b172818271423121402130321042b8b2a721878296a2b5b1a592a372a3ba739872b35287b172b18271b43172a032a0b3a7b4a5b1a5b2a371a370a354a1ba71a051a041a431)) = box18175_13_gram15_run0 := by decide +kernel

private def box18175_13_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_13_gram15_run0.bind (run row18175Orientation.signs 7 0x817287427432713272b172818271))).map Grid.toRows)
private def box18175_13_gram15_run32 : Option (Grid 12) := box18175_13_gram15_run32Rows.map Grid.ofRows
private theorem box18175_13_gram15_run32_eq : (box18175_13_gram15_run0.bind (run row18175Orientation.signs 7 0x817287427432713272b172818271)) = box18175_13_gram15_run32 := by decide +kernel

private theorem box18175_13_gram15_run : box18175_13_gram13_right.bind (run row18175Orientation.signs 39 0x817287427432713272b172818271423121402130321042b8b2a721878296a2b5b1a592a372a3ba739872b35287b172b18271b43172a032a0b3a7b4a5b1a5b2a371a370a354a1ba71a051a041a431) = box18175_13_gram15_run32 :=
  run_from_eq row18175Orientation.signs 32 7 0x817287427432713272b172818271423121402130321042b8b2a721878296a2b5b1a592a372a3ba739872b35287b172b18271b43172a032a0b3a7b4a5b1a5b2a371a370a354a1ba71a051a041a431 box18175_13_gram15_run0_eq (box18175_13_gram15_run32_eq)

def box18175_13_gram15 : Tree 12 := .close 39 0x817287427432713272b172818271423121402130321042b8b2a721878296a2b5b1a592a372a3ba739872b35287b172b18271b43172a032a0b3a7b4a5b1a5b2a371a370a354a1ba71a051a041a431
private theorem box18175_13_gram15_checked : box18175_13_gram15.checkToFrom row18175Orientation.signs (fun _ => false) box18175_13_gram13_right = true :=
  Tree.checkToFrom_close_eq box18175_13_gram15_run (by decide +kernel)

def box18175_13_gram13 : Tree 12 := .split 11 0x92a6a69292a6a69292a6a69292a6a69297a392a372a3 1 10 (139731268803565) box18175_13_gram14 box18175_13_gram15
private theorem box18175_13_gram13_checked : box18175_13_gram13.checkToFrom row18175Orientation.signs (fun _ => false) box18175_13_gram11_right = true :=
  Tree.checkToFrom_split_eq box18175_13_gram13_run box18175_13_gram13_left_eq box18175_13_gram13_right_eq box18175_13_gram14_checked box18175_13_gram15_checked

def box18175_13_gram11 : Tree 12 := .split 19 0xb35287b1b3a7b1a5b2a3ba2121303210b3a74231ba2172a021304210321021a570a3b2a1a051 3 10 (-59063805282800) box18175_13_gram12 box18175_13_gram13
private theorem box18175_13_gram11_checked : box18175_13_gram11.checkToFrom row18175Orientation.signs (fun _ => false) box18175_13_gram10_left = true :=
  Tree.checkToFrom_split_eq box18175_13_gram11_run box18175_13_gram11_left_eq box18175_13_gram11_right_eq box18175_13_gram12_checked box18175_13_gram13_checked

private def box18175_13_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_13_gram10_right.bind (run row18175Orientation.signs 32 0x42b8b2a772b5b4a5728474a3ba537543b35287b175a153a18271a34172a042a032a07430213054103210b3a7b1a550a4b2a371a370a32153a04354a1ba71a451a041a431))).map Grid.toRows)
private def box18175_13_gram16_run0 : Option (Grid 12) := box18175_13_gram16_run0Rows.map Grid.ofRows
private theorem box18175_13_gram16_run0_eq : (box18175_13_gram10_right.bind (run row18175Orientation.signs 32 0x42b8b2a772b5b4a5728474a3ba537543b35287b175a153a18271a34172a042a032a07430213054103210b3a7b1a550a4b2a371a370a32153a04354a1ba71a451a041a431)) = box18175_13_gram16_run0 := by decide +kernel

private def box18175_13_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_13_gram16_run0.bind (run row18175Orientation.signs 2 0x42b8b2a7))).map Grid.toRows)
private def box18175_13_gram16_run32 : Option (Grid 12) := box18175_13_gram16_run32Rows.map Grid.ofRows
private theorem box18175_13_gram16_run32_eq : (box18175_13_gram16_run0.bind (run row18175Orientation.signs 2 0x42b8b2a7)) = box18175_13_gram16_run32 := by decide +kernel

private theorem box18175_13_gram16_run : box18175_13_gram10_right.bind (run row18175Orientation.signs 34 0x42b8b2a772b5b4a5728474a3ba537543b35287b175a153a18271a34172a042a032a07430213054103210b3a7b1a550a4b2a371a370a32153a04354a1ba71a451a041a431) = box18175_13_gram16_run32 :=
  run_from_eq row18175Orientation.signs 32 2 0x42b8b2a772b5b4a5728474a3ba537543b35287b175a153a18271a34172a042a032a07430213054103210b3a7b1a550a4b2a371a370a32153a04354a1ba71a451a041a431 box18175_13_gram16_run0_eq (box18175_13_gram16_run32_eq)

def box18175_13_gram16 : Tree 12 := .close 34 0x42b8b2a772b5b4a5728474a3ba537543b35287b175a153a18271a34172a042a032a07430213054103210b3a7b1a550a4b2a371a370a32153a04354a1ba71a451a041a431
private theorem box18175_13_gram16_checked : box18175_13_gram16.checkToFrom row18175Orientation.signs (fun _ => false) box18175_13_gram10_right = true :=
  Tree.checkToFrom_close_eq box18175_13_gram16_run (by decide +kernel)

def box18175_13_gram10 : Tree 12 := .split 1 0xb3a7 1 10 (149621085522423) box18175_13_gram11 box18175_13_gram16
private theorem box18175_13_gram10_checked : box18175_13_gram10.checkToFrom row18175Orientation.signs (fun _ => false) box18175_13_gram9_left = true :=
  Tree.checkToFrom_split_eq box18175_13_gram10_run box18175_13_gram10_left_eq box18175_13_gram10_right_eq box18175_13_gram11_checked box18175_13_gram16_checked

private def box18175_13_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_13_gram9_right.bind (run row18175Orientation.signs 1 0x95a3))).map Grid.toRows)
private def box18175_13_gram17_run0 : Option (Grid 12) := box18175_13_gram17_run0Rows.map Grid.ofRows
private theorem box18175_13_gram17_run0_eq : (box18175_13_gram9_right.bind (run row18175Orientation.signs 1 0x95a3)) = box18175_13_gram17_run0 := by decide +kernel

private theorem box18175_13_gram17_run : box18175_13_gram9_right.bind (run row18175Orientation.signs 1 0x95a3) = box18175_13_gram17_run0 :=
  box18175_13_gram17_run0_eq

private def box18175_13_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_13_gram17_run0 0 0 1 10 (149621085522423) false).map Grid.toRows)
private def box18175_13_gram17_left : Option (Grid 12) := box18175_13_gram17_leftRows.map Grid.ofRows
private theorem box18175_13_gram17_left_eq : splitChild? row18175Orientation.signs box18175_13_gram17_run0 0 0 1 10 (149621085522423) false = box18175_13_gram17_left := by decide +kernel

private def box18175_13_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_13_gram17_run0 0 0 1 10 (149621085522423) true).map Grid.toRows)
private def box18175_13_gram17_right : Option (Grid 12) := box18175_13_gram17_rightRows.map Grid.ofRows
private theorem box18175_13_gram17_right_eq : splitChild? row18175Orientation.signs box18175_13_gram17_run0 0 0 1 10 (149621085522423) true = box18175_13_gram17_right := by decide +kernel

private def box18175_13_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_13_gram17_left.bind (run row18175Orientation.signs 14 0x92a6a6922130321092a621a592a3a253423121304210321091a521a5))).map Grid.toRows)
private def box18175_13_gram18_run0 : Option (Grid 12) := box18175_13_gram18_run0Rows.map Grid.ofRows
private theorem box18175_13_gram18_run0_eq : (box18175_13_gram17_left.bind (run row18175Orientation.signs 14 0x92a6a6922130321092a621a592a3a253423121304210321091a521a5)) = box18175_13_gram18_run0 := by decide +kernel

private theorem box18175_13_gram18_run : box18175_13_gram17_left.bind (run row18175Orientation.signs 14 0x92a6a6922130321092a621a592a3a253423121304210321091a521a5) = box18175_13_gram18_run0 :=
  box18175_13_gram18_run0_eq

private def box18175_13_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_13_gram18_run0 0 0 3 10 (-38142796495819) false).map Grid.toRows)
private def box18175_13_gram18_left : Option (Grid 12) := box18175_13_gram18_leftRows.map Grid.ofRows
private theorem box18175_13_gram18_left_eq : splitChild? row18175Orientation.signs box18175_13_gram18_run0 0 0 3 10 (-38142796495819) false = box18175_13_gram18_left := by decide +kernel

private def box18175_13_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_13_gram18_run0 0 0 3 10 (-38142796495819) true).map Grid.toRows)
private def box18175_13_gram18_right : Option (Grid 12) := box18175_13_gram18_rightRows.map Grid.ofRows
private theorem box18175_13_gram18_right_eq : splitChild? row18175Orientation.signs box18175_13_gram18_run0 0 0 3 10 (-38142796495819) true = box18175_13_gram18_right := by decide +kernel

private def box18175_13_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_13_gram18_left.bind (run row18175Orientation.signs 24 0x92a6a692502121304210321092a621a592a3a253a6922130321021a592a3a253213032102130321021a597a372a3a253))).map Grid.toRows)
private def box18175_13_gram19_run0 : Option (Grid 12) := box18175_13_gram19_run0Rows.map Grid.ofRows
private theorem box18175_13_gram19_run0_eq : (box18175_13_gram18_left.bind (run row18175Orientation.signs 24 0x92a6a692502121304210321092a621a592a3a253a6922130321021a592a3a253213032102130321021a597a372a3a253)) = box18175_13_gram19_run0 := by decide +kernel

private theorem box18175_13_gram19_run : box18175_13_gram18_left.bind (run row18175Orientation.signs 24 0x92a6a692502121304210321092a621a592a3a253a6922130321021a592a3a253213032102130321021a597a372a3a253) = box18175_13_gram19_run0 :=
  box18175_13_gram19_run0_eq

private def box18175_13_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_13_gram19_run0 0 0 1 10 (139731268803565) false).map Grid.toRows)
private def box18175_13_gram19_left : Option (Grid 12) := box18175_13_gram19_leftRows.map Grid.ofRows
private theorem box18175_13_gram19_left_eq : splitChild? row18175Orientation.signs box18175_13_gram19_run0 0 0 1 10 (139731268803565) false = box18175_13_gram19_left := by decide +kernel

private def box18175_13_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_13_gram19_run0 0 0 1 10 (139731268803565) true).map Grid.toRows)
private def box18175_13_gram19_right : Option (Grid 12) := box18175_13_gram19_rightRows.map Grid.ofRows
private theorem box18175_13_gram19_right_eq : splitChild? row18175Orientation.signs box18175_13_gram19_run0 0 0 1 10 (139731268803565) true = box18175_13_gram19_right := by decide +kernel

private def box18175_13_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_13_gram19_left.bind (run row18175Orientation.signs 7 0xa251a2312130321021a332a1a231))).map Grid.toRows)
private def box18175_13_gram20_run0 : Option (Grid 12) := box18175_13_gram20_run0Rows.map Grid.ofRows
private theorem box18175_13_gram20_run0_eq : (box18175_13_gram19_left.bind (run row18175Orientation.signs 7 0xa251a2312130321021a332a1a231)) = box18175_13_gram20_run0 := by decide +kernel

private theorem box18175_13_gram20_run : box18175_13_gram19_left.bind (run row18175Orientation.signs 7 0xa251a2312130321021a332a1a231) = box18175_13_gram20_run0 :=
  box18175_13_gram20_run0_eq

def box18175_13_gram20 : Tree 12 := .close 7 0xa251a2312130321021a332a1a231
private theorem box18175_13_gram20_checked : box18175_13_gram20.checkToFrom row18175Orientation.signs (fun _ => false) box18175_13_gram19_left = true :=
  Tree.checkToFrom_close_eq box18175_13_gram20_run (by decide +kernel)

private def box18175_13_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_13_gram19_right.bind (run row18175Orientation.signs 28 0x2140213032104296928692a3a2538271324021406498429698626498928698629871827187b172b17210b1a591a371a370a3b2a1ba71a051))).map Grid.toRows)
private def box18175_13_gram21_run0 : Option (Grid 12) := box18175_13_gram21_run0Rows.map Grid.ofRows
private theorem box18175_13_gram21_run0_eq : (box18175_13_gram19_right.bind (run row18175Orientation.signs 28 0x2140213032104296928692a3a2538271324021406498429698626498928698629871827187b172b17210b1a591a371a370a3b2a1ba71a051)) = box18175_13_gram21_run0 := by decide +kernel

private theorem box18175_13_gram21_run : box18175_13_gram19_right.bind (run row18175Orientation.signs 28 0x2140213032104296928692a3a2538271324021406498429698626498928698629871827187b172b17210b1a591a371a370a3b2a1ba71a051) = box18175_13_gram21_run0 :=
  box18175_13_gram21_run0_eq

def box18175_13_gram21 : Tree 12 := .close 28 0x2140213032104296928692a3a2538271324021406498429698626498928698629871827187b172b17210b1a591a371a370a3b2a1ba71a051
private theorem box18175_13_gram21_checked : box18175_13_gram21.checkToFrom row18175Orientation.signs (fun _ => false) box18175_13_gram19_right = true :=
  Tree.checkToFrom_close_eq box18175_13_gram21_run (by decide +kernel)

def box18175_13_gram19 : Tree 12 := .split 24 0x92a6a692502121304210321092a621a592a3a253a6922130321021a592a3a253213032102130321021a597a372a3a253 1 10 (139731268803565) box18175_13_gram20 box18175_13_gram21
private theorem box18175_13_gram19_checked : box18175_13_gram19.checkToFrom row18175Orientation.signs (fun _ => false) box18175_13_gram18_left = true :=
  Tree.checkToFrom_split_eq box18175_13_gram19_run box18175_13_gram19_left_eq box18175_13_gram19_right_eq box18175_13_gram20_checked box18175_13_gram21_checked

private def box18175_13_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_13_gram18_right.bind (run row18175Orientation.signs 21 0x429692a3649363a2a692a231423121306320321063a992a692a321a3a692605232a1a231502121303210))).map Grid.toRows)
private def box18175_13_gram22_run0 : Option (Grid 12) := box18175_13_gram22_run0Rows.map Grid.ofRows
private theorem box18175_13_gram22_run0_eq : (box18175_13_gram18_right.bind (run row18175Orientation.signs 21 0x429692a3649363a2a692a231423121306320321063a992a692a321a3a692605232a1a231502121303210)) = box18175_13_gram22_run0 := by decide +kernel

private theorem box18175_13_gram22_run : box18175_13_gram18_right.bind (run row18175Orientation.signs 21 0x429692a3649363a2a692a231423121306320321063a992a692a321a3a692605232a1a231502121303210) = box18175_13_gram22_run0 :=
  box18175_13_gram22_run0_eq

def box18175_13_gram22 : Tree 12 := .close 21 0x429692a3649363a2a692a231423121306320321063a992a692a321a3a692605232a1a231502121303210
private theorem box18175_13_gram22_checked : box18175_13_gram22.checkToFrom row18175Orientation.signs (fun _ => false) box18175_13_gram18_right = true :=
  Tree.checkToFrom_close_eq box18175_13_gram22_run (by decide +kernel)

def box18175_13_gram18 : Tree 12 := .split 14 0x92a6a6922130321092a621a592a3a253423121304210321091a521a5 3 10 (-38142796495819) box18175_13_gram19 box18175_13_gram22
private theorem box18175_13_gram18_checked : box18175_13_gram18.checkToFrom row18175Orientation.signs (fun _ => false) box18175_13_gram17_left = true :=
  Tree.checkToFrom_split_eq box18175_13_gram18_run box18175_13_gram18_left_eq box18175_13_gram18_right_eq box18175_13_gram19_checked box18175_13_gram22_checked

private def box18175_13_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_13_gram17_right.bind (run row18175Orientation.signs 15 0x92a6a69292a6b25121304210a253925387b132a0b1a571a3a051a041a431))).map Grid.toRows)
private def box18175_13_gram23_run0 : Option (Grid 12) := box18175_13_gram23_run0Rows.map Grid.ofRows
private theorem box18175_13_gram23_run0_eq : (box18175_13_gram17_right.bind (run row18175Orientation.signs 15 0x92a6a69292a6b25121304210a253925387b132a0b1a571a3a051a041a431)) = box18175_13_gram23_run0 := by decide +kernel

private theorem box18175_13_gram23_run : box18175_13_gram17_right.bind (run row18175Orientation.signs 15 0x92a6a69292a6b25121304210a253925387b132a0b1a571a3a051a041a431) = box18175_13_gram23_run0 :=
  box18175_13_gram23_run0_eq

private def box18175_13_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_13_gram23_run0 0 0 3 10 (-38142796495819) false).map Grid.toRows)
private def box18175_13_gram23_left : Option (Grid 12) := box18175_13_gram23_leftRows.map Grid.ofRows
private theorem box18175_13_gram23_left_eq : splitChild? row18175Orientation.signs box18175_13_gram23_run0 0 0 3 10 (-38142796495819) false = box18175_13_gram23_left := by decide +kernel

private def box18175_13_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_13_gram23_run0 0 0 3 10 (-38142796495819) true).map Grid.toRows)
private def box18175_13_gram23_right : Option (Grid 12) := box18175_13_gram23_rightRows.map Grid.ofRows
private theorem box18175_13_gram23_right_eq : splitChild? row18175Orientation.signs box18175_13_gram23_run0 0 0 3 10 (-38142796495819) true = box18175_13_gram23_right := by decide +kernel

private def box18175_13_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_13_gram23_left.bind (run row18175Orientation.signs 18 0xa273728182712130829692a3a25387b172b1987172a032a097a372a391a371a370a3a031))).map Grid.toRows)
private def box18175_13_gram24_run0 : Option (Grid 12) := box18175_13_gram24_run0Rows.map Grid.ofRows
private theorem box18175_13_gram24_run0_eq : (box18175_13_gram23_left.bind (run row18175Orientation.signs 18 0xa273728182712130829692a3a25387b172b1987172a032a097a372a391a371a370a3a031)) = box18175_13_gram24_run0 := by decide +kernel

private theorem box18175_13_gram24_run : box18175_13_gram23_left.bind (run row18175Orientation.signs 18 0xa273728182712130829692a3a25387b172b1987172a032a097a372a391a371a370a3a031) = box18175_13_gram24_run0 :=
  box18175_13_gram24_run0_eq

def box18175_13_gram24 : Tree 12 := .close 18 0xa273728182712130829692a3a25387b172b1987172a032a097a372a391a371a370a3a031
private theorem box18175_13_gram24_checked : box18175_13_gram24.checkToFrom row18175Orientation.signs (fun _ => false) box18175_13_gram23_left = true :=
  Tree.checkToFrom_close_eq box18175_13_gram24_run (by decide +kernel)

private def box18175_13_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_13_gram23_right.bind (run row18175Orientation.signs 30 0x4210429692a3a25321433240649842969862827142312130649892a692a372a3a2532153a692986287b172b1827132a0213092a372a371a3a25332a0))).map Grid.toRows)
private def box18175_13_gram25_run0 : Option (Grid 12) := box18175_13_gram25_run0Rows.map Grid.ofRows
private theorem box18175_13_gram25_run0_eq : (box18175_13_gram23_right.bind (run row18175Orientation.signs 30 0x4210429692a3a25321433240649842969862827142312130649892a692a372a3a2532153a692986287b172b1827132a0213092a372a371a3a25332a0)) = box18175_13_gram25_run0 := by decide +kernel

private theorem box18175_13_gram25_run : box18175_13_gram23_right.bind (run row18175Orientation.signs 30 0x4210429692a3a25321433240649842969862827142312130649892a692a372a3a2532153a692986287b172b1827132a0213092a372a371a3a25332a0) = box18175_13_gram25_run0 :=
  box18175_13_gram25_run0_eq

def box18175_13_gram25 : Tree 12 := .close 30 0x4210429692a3a25321433240649842969862827142312130649892a692a372a3a2532153a692986287b172b1827132a0213092a372a371a3a25332a0
private theorem box18175_13_gram25_checked : box18175_13_gram25.checkToFrom row18175Orientation.signs (fun _ => false) box18175_13_gram23_right = true :=
  Tree.checkToFrom_close_eq box18175_13_gram25_run (by decide +kernel)

def box18175_13_gram23 : Tree 12 := .split 15 0x92a6a69292a6b25121304210a253925387b132a0b1a571a3a051a041a431 3 10 (-38142796495819) box18175_13_gram24 box18175_13_gram25
private theorem box18175_13_gram23_checked : box18175_13_gram23.checkToFrom row18175Orientation.signs (fun _ => false) box18175_13_gram17_right = true :=
  Tree.checkToFrom_split_eq box18175_13_gram23_run box18175_13_gram23_left_eq box18175_13_gram23_right_eq box18175_13_gram24_checked box18175_13_gram25_checked

def box18175_13_gram17 : Tree 12 := .split 1 0x95a3 1 10 (149621085522423) box18175_13_gram18 box18175_13_gram23
private theorem box18175_13_gram17_checked : box18175_13_gram17.checkToFrom row18175Orientation.signs (fun _ => false) box18175_13_gram9_right = true :=
  Tree.checkToFrom_split_eq box18175_13_gram17_run box18175_13_gram17_left_eq box18175_13_gram17_right_eq box18175_13_gram18_checked box18175_13_gram23_checked

def box18175_13_gram9 : Tree 12 := .split 0 0x0 3 10 (-48603300889309) box18175_13_gram10 box18175_13_gram17
private theorem box18175_13_gram9_checked : box18175_13_gram9.checkToFrom row18175Orientation.signs (fun _ => false) box18175_13_gram8_left = true :=
  Tree.checkToFrom_split_eq box18175_13_gram9_run box18175_13_gram9_left_eq box18175_13_gram9_right_eq box18175_13_gram10_checked box18175_13_gram17_checked

private def box18175_13_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_13_gram8_right.bind (run row18175Orientation.signs 1 0xa031))).map Grid.toRows)
private def box18175_13_gram26_run0 : Option (Grid 12) := box18175_13_gram26_run0Rows.map Grid.ofRows
private theorem box18175_13_gram26_run0_eq : (box18175_13_gram8_right.bind (run row18175Orientation.signs 1 0xa031)) = box18175_13_gram26_run0 := by decide +kernel

private theorem box18175_13_gram26_run : box18175_13_gram8_right.bind (run row18175Orientation.signs 1 0xa031) = box18175_13_gram26_run0 :=
  box18175_13_gram26_run0_eq

def box18175_13_gram26 : Tree 12 := .close 1 0xa031
private theorem box18175_13_gram26_checked : box18175_13_gram26.checkToFrom row18175Orientation.signs (fun _ => false) box18175_13_gram8_right = true :=
  Tree.checkToFrom_close_eq box18175_13_gram26_run (by decide +kernel)

def box18175_13_gram8 : Tree 12 := .split 0 0x0 1 10 (169400718960140) box18175_13_gram9 box18175_13_gram26
private theorem box18175_13_gram8_checked : box18175_13_gram8.checkToFrom row18175Orientation.signs (fun _ => false) box18175_13_gram6_right = true :=
  Tree.checkToFrom_split_eq box18175_13_gram8_run box18175_13_gram8_left_eq box18175_13_gram8_right_eq box18175_13_gram9_checked box18175_13_gram26_checked

def box18175_13_gram6 : Tree 12 := .split 20 0x5021213032102153213032102153213032102153213032102153213032102153ba71a34121303210 3 10 (-69524309676290) box18175_13_gram7 box18175_13_gram8
private theorem box18175_13_gram6_checked : box18175_13_gram6.checkToFrom row18175Orientation.signs (fun _ => false) box18175_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box18175_13_gram6_run box18175_13_gram6_left_eq box18175_13_gram6_right_eq box18175_13_gram7_checked box18175_13_gram8_checked

def box18175_13_gram0 : Tree 12 := .split 0 0x0 1 10 (129841452084707) box18175_13_gram1 box18175_13_gram6
private theorem box18175_13_gram0_checked : box18175_13_gram0.checkToFrom row18175Orientation.signs (fun _ => false) box18175_13_start = true :=
  Tree.checkToFrom_split_eq box18175_13_gram0_run box18175_13_gram0_left_eq box18175_13_gram0_right_eq box18175_13_gram1_checked box18175_13_gram6_checked

def box18175_13 : CoherenceTree 12 := .box box18175_13_gram0

theorem box18175_13_checked : box18175_13.withAngles row18175Pattern row18175Orientation.signs row18175Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row18175Pattern) (s := row18175Orientation.signs) (cuts := row18175Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box18175_13_gram0)
    box18175_13_start_eq box18175_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
