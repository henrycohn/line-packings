module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30312 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30312_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30312Pattern row30312Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
private def box30312_1_start : Option (Grid 12) := box30312_1_startRows.map Grid.ofRows
private theorem box30312_1_start_eq : (some (angleStart row30312Pattern row30312Cuts (204157319045446, 204526754952379))) = box30312_1_start := by decide +kernel

private def box30312_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_1_start.bind (run row30312Orientation.signs 4 0xa49898a4a4983270))).map Grid.toRows)
private def box30312_1_gram0_run0 : Option (Grid 12) := box30312_1_gram0_run0Rows.map Grid.ofRows
private theorem box30312_1_gram0_run0_eq : (box30312_1_start.bind (run row30312Orientation.signs 4 0xa49898a4a4983270)) = box30312_1_gram0_run0 := by decide +kernel

private theorem box30312_1_gram0_run : box30312_1_start.bind (run row30312Orientation.signs 4 0xa49898a4a4983270) = box30312_1_gram0_run0 :=
  box30312_1_gram0_run0_eq

private def box30312_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_1_gram0_run0 0 0 1 6 (37694173948151) false).map Grid.toRows)
private def box30312_1_gram0_left : Option (Grid 12) := box30312_1_gram0_leftRows.map Grid.ofRows
private theorem box30312_1_gram0_left_eq : splitChild? row30312Orientation.signs box30312_1_gram0_run0 0 0 1 6 (37694173948151) false = box30312_1_gram0_left := by decide +kernel

private def box30312_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_1_gram0_run0 0 0 1 6 (37694173948151) true).map Grid.toRows)
private def box30312_1_gram0_right : Option (Grid 12) := box30312_1_gram0_rightRows.map Grid.ofRows
private theorem box30312_1_gram0_right_eq : splitChild? row30312Orientation.signs box30312_1_gram0_run0 0 0 1 6 (37694173948151) true = box30312_1_gram0_right := by decide +kernel

private theorem box30312_1_gram1_run : box30312_1_gram0_left.bind (run row30312Orientation.signs 0 0x0) = box30312_1_gram0_left :=
  run_from_zero row30312Orientation.signs 0 box30312_1_gram0_left

private def box30312_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_1_gram0_left 0 0 5 11 (-109603744591010) false).map Grid.toRows)
private def box30312_1_gram1_left : Option (Grid 12) := box30312_1_gram1_leftRows.map Grid.ofRows
private theorem box30312_1_gram1_left_eq : splitChild? row30312Orientation.signs box30312_1_gram0_left 0 0 5 11 (-109603744591010) false = box30312_1_gram1_left := by decide +kernel

private def box30312_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_1_gram0_left 0 0 5 11 (-109603744591010) true).map Grid.toRows)
private def box30312_1_gram1_right : Option (Grid 12) := box30312_1_gram1_rightRows.map Grid.ofRows
private theorem box30312_1_gram1_right_eq : splitChild? row30312Orientation.signs box30312_1_gram0_left 0 0 5 11 (-109603744591010) true = box30312_1_gram1_right := by decide +kernel

private def box30312_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_1_gram1_left.bind (run row30312Orientation.signs 13 0xba51a1b9a975a7b1ba5197b5a1b5b195b5a1b1a9b1a5b195ba75))).map Grid.toRows)
private def box30312_1_gram2_run0 : Option (Grid 12) := box30312_1_gram2_run0Rows.map Grid.ofRows
private theorem box30312_1_gram2_run0_eq : (box30312_1_gram1_left.bind (run row30312Orientation.signs 13 0xba51a1b9a975a7b1ba5197b5a1b5b195b5a1b1a9b1a5b195ba75)) = box30312_1_gram2_run0 := by decide +kernel

private theorem box30312_1_gram2_run : box30312_1_gram1_left.bind (run row30312Orientation.signs 13 0xba51a1b9a975a7b1ba5197b5a1b5b195b5a1b1a9b1a5b195ba75) = box30312_1_gram2_run0 :=
  box30312_1_gram2_run0_eq

def box30312_1_gram2 : Tree 12 := .close 13 0xba51a1b9a975a7b1ba5197b5a1b5b195b5a1b1a9b1a5b195ba75
private theorem box30312_1_gram2_checked : box30312_1_gram2.checkToFrom row30312Orientation.signs (fun _ => false) box30312_1_gram1_left = true :=
  Tree.checkToFrom_close_eq box30312_1_gram2_run (by decide +kernel)

private theorem box30312_1_gram3_run : box30312_1_gram1_right.bind (run row30312Orientation.signs 0 0x0) = box30312_1_gram1_right :=
  run_from_zero row30312Orientation.signs 0 box30312_1_gram1_right

private def box30312_1_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_1_gram1_right 0 0 1 6 (-41769052069746) false).map Grid.toRows)
private def box30312_1_gram3_left : Option (Grid 12) := box30312_1_gram3_leftRows.map Grid.ofRows
private theorem box30312_1_gram3_left_eq : splitChild? row30312Orientation.signs box30312_1_gram1_right 0 0 1 6 (-41769052069746) false = box30312_1_gram3_left := by decide +kernel

private def box30312_1_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_1_gram1_right 0 0 1 6 (-41769052069746) true).map Grid.toRows)
private def box30312_1_gram3_right : Option (Grid 12) := box30312_1_gram3_rightRows.map Grid.ofRows
private theorem box30312_1_gram3_right_eq : splitChild? row30312Orientation.signs box30312_1_gram1_right 0 0 1 6 (-41769052069746) true = box30312_1_gram3_right := by decide +kernel

private def box30312_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_1_gram3_left.bind (run row30312Orientation.signs 5 0xa2656571b276617276a1))).map Grid.toRows)
private def box30312_1_gram4_run0 : Option (Grid 12) := box30312_1_gram4_run0Rows.map Grid.ofRows
private theorem box30312_1_gram4_run0_eq : (box30312_1_gram3_left.bind (run row30312Orientation.signs 5 0xa2656571b276617276a1)) = box30312_1_gram4_run0 := by decide +kernel

private theorem box30312_1_gram4_run : box30312_1_gram3_left.bind (run row30312Orientation.signs 5 0xa2656571b276617276a1) = box30312_1_gram4_run0 :=
  box30312_1_gram4_run0_eq

private def box30312_1_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_1_gram4_run0 0 0 5 11 (-62142239410325) false).map Grid.toRows)
private def box30312_1_gram4_left : Option (Grid 12) := box30312_1_gram4_leftRows.map Grid.ofRows
private theorem box30312_1_gram4_left_eq : splitChild? row30312Orientation.signs box30312_1_gram4_run0 0 0 5 11 (-62142239410325) false = box30312_1_gram4_left := by decide +kernel

private def box30312_1_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_1_gram4_run0 0 0 5 11 (-62142239410325) true).map Grid.toRows)
private def box30312_1_gram4_right : Option (Grid 12) := box30312_1_gram4_rightRows.map Grid.ofRows
private theorem box30312_1_gram4_right_eq : splitChild? row30312Orientation.signs box30312_1_gram4_run0 0 0 5 11 (-62142239410325) true = box30312_1_gram4_right := by decide +kernel

private theorem box30312_1_gram5_run : box30312_1_gram4_left.bind (run row30312Orientation.signs 0 0x0) = box30312_1_gram4_left :=
  run_from_zero row30312Orientation.signs 0 box30312_1_gram4_left

private def box30312_1_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_1_gram4_left 0 0 5 6 (53937979290837) false).map Grid.toRows)
private def box30312_1_gram5_left : Option (Grid 12) := box30312_1_gram5_leftRows.map Grid.ofRows
private theorem box30312_1_gram5_left_eq : splitChild? row30312Orientation.signs box30312_1_gram4_left 0 0 5 6 (53937979290837) false = box30312_1_gram5_left := by decide +kernel

private def box30312_1_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_1_gram4_left 0 0 5 6 (53937979290837) true).map Grid.toRows)
private def box30312_1_gram5_right : Option (Grid 12) := box30312_1_gram5_rightRows.map Grid.ofRows
private theorem box30312_1_gram5_right_eq : splitChild? row30312Orientation.signs box30312_1_gram4_left 0 0 5 6 (53937979290837) true = box30312_1_gram5_right := by decide +kernel

private def box30312_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_1_gram5_left.bind (run row30312Orientation.signs 1 0xa652))).map Grid.toRows)
private def box30312_1_gram6_run0 : Option (Grid 12) := box30312_1_gram6_run0Rows.map Grid.ofRows
private theorem box30312_1_gram6_run0_eq : (box30312_1_gram5_left.bind (run row30312Orientation.signs 1 0xa652)) = box30312_1_gram6_run0 := by decide +kernel

private theorem box30312_1_gram6_run : box30312_1_gram5_left.bind (run row30312Orientation.signs 1 0xa652) = box30312_1_gram6_run0 :=
  box30312_1_gram6_run0_eq

def box30312_1_gram6 : Tree 12 := .close 1 0xa652
private theorem box30312_1_gram6_checked : box30312_1_gram6.checkToFrom row30312Orientation.signs (fun _ => false) box30312_1_gram5_left = true :=
  Tree.checkToFrom_close_eq box30312_1_gram6_run (by decide +kernel)

private def box30312_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_1_gram5_right.bind (run row30312Orientation.signs 18 0xa9b696416491647164a996b774959175716596a1a4915491657197517651917561757165))).map Grid.toRows)
private def box30312_1_gram7_run0 : Option (Grid 12) := box30312_1_gram7_run0Rows.map Grid.ofRows
private theorem box30312_1_gram7_run0_eq : (box30312_1_gram5_right.bind (run row30312Orientation.signs 18 0xa9b696416491647164a996b774959175716596a1a4915491657197517651917561757165)) = box30312_1_gram7_run0 := by decide +kernel

private theorem box30312_1_gram7_run : box30312_1_gram5_right.bind (run row30312Orientation.signs 18 0xa9b696416491647164a996b774959175716596a1a4915491657197517651917561757165) = box30312_1_gram7_run0 :=
  box30312_1_gram7_run0_eq

def box30312_1_gram7 : Tree 12 := .close 18 0xa9b696416491647164a996b774959175716596a1a4915491657197517651917561757165
private theorem box30312_1_gram7_checked : box30312_1_gram7.checkToFrom row30312Orientation.signs (fun _ => false) box30312_1_gram5_right = true :=
  Tree.checkToFrom_close_eq box30312_1_gram7_run (by decide +kernel)

def box30312_1_gram5 : Tree 12 := .split 0 0x0 5 6 (53937979290837) box30312_1_gram6 box30312_1_gram7
private theorem box30312_1_gram5_checked : box30312_1_gram5.checkToFrom row30312Orientation.signs (fun _ => false) box30312_1_gram4_left = true :=
  Tree.checkToFrom_split_eq box30312_1_gram5_run box30312_1_gram5_left_eq box30312_1_gram5_right_eq box30312_1_gram6_checked box30312_1_gram7_checked

private def box30312_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_1_gram4_right.bind (run row30312Orientation.signs 13 0xa2b5b2a5a2b1ba21b597a1b2b1a2ba62b162b29721b697b5b175))).map Grid.toRows)
private def box30312_1_gram8_run0 : Option (Grid 12) := box30312_1_gram8_run0Rows.map Grid.ofRows
private theorem box30312_1_gram8_run0_eq : (box30312_1_gram4_right.bind (run row30312Orientation.signs 13 0xa2b5b2a5a2b1ba21b597a1b2b1a2ba62b162b29721b697b5b175)) = box30312_1_gram8_run0 := by decide +kernel

private theorem box30312_1_gram8_run : box30312_1_gram4_right.bind (run row30312Orientation.signs 13 0xa2b5b2a5a2b1ba21b597a1b2b1a2ba62b162b29721b697b5b175) = box30312_1_gram8_run0 :=
  box30312_1_gram8_run0_eq

def box30312_1_gram8 : Tree 12 := .close 13 0xa2b5b2a5a2b1ba21b597a1b2b1a2ba62b162b29721b697b5b175
private theorem box30312_1_gram8_checked : box30312_1_gram8.checkToFrom row30312Orientation.signs (fun _ => false) box30312_1_gram4_right = true :=
  Tree.checkToFrom_close_eq box30312_1_gram8_run (by decide +kernel)

def box30312_1_gram4 : Tree 12 := .split 5 0xa2656571b276617276a1 5 11 (-62142239410325) box30312_1_gram5 box30312_1_gram8
private theorem box30312_1_gram4_checked : box30312_1_gram4.checkToFrom row30312Orientation.signs (fun _ => false) box30312_1_gram3_left = true :=
  Tree.checkToFrom_split_eq box30312_1_gram4_run box30312_1_gram4_left_eq box30312_1_gram4_right_eq box30312_1_gram5_checked box30312_1_gram8_checked

private theorem box30312_1_gram9_run : box30312_1_gram3_right.bind (run row30312Orientation.signs 0 0x0) = box30312_1_gram3_right :=
  run_from_zero row30312Orientation.signs 0 box30312_1_gram3_right

private def box30312_1_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_1_gram3_right 0 0 5 6 (77446708661843) false).map Grid.toRows)
private def box30312_1_gram9_left : Option (Grid 12) := box30312_1_gram9_leftRows.map Grid.ofRows
private theorem box30312_1_gram9_left_eq : splitChild? row30312Orientation.signs box30312_1_gram3_right 0 0 5 6 (77446708661843) false = box30312_1_gram9_left := by decide +kernel

private def box30312_1_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_1_gram3_right 0 0 5 6 (77446708661843) true).map Grid.toRows)
private def box30312_1_gram9_right : Option (Grid 12) := box30312_1_gram9_rightRows.map Grid.ofRows
private theorem box30312_1_gram9_right_eq : splitChild? row30312Orientation.signs box30312_1_gram3_right 0 0 5 6 (77446708661843) true = box30312_1_gram9_right := by decide +kernel

private def box30312_1_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_1_gram9_left.bind (run row30312Orientation.signs 1 0xa265))).map Grid.toRows)
private def box30312_1_gram10_run0 : Option (Grid 12) := box30312_1_gram10_run0Rows.map Grid.ofRows
private theorem box30312_1_gram10_run0_eq : (box30312_1_gram9_left.bind (run row30312Orientation.signs 1 0xa265)) = box30312_1_gram10_run0 := by decide +kernel

private theorem box30312_1_gram10_run : box30312_1_gram9_left.bind (run row30312Orientation.signs 1 0xa265) = box30312_1_gram10_run0 :=
  box30312_1_gram10_run0_eq

private def box30312_1_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_1_gram10_run0 0 0 5 11 (-62142239410325) false).map Grid.toRows)
private def box30312_1_gram10_left : Option (Grid 12) := box30312_1_gram10_leftRows.map Grid.ofRows
private theorem box30312_1_gram10_left_eq : splitChild? row30312Orientation.signs box30312_1_gram10_run0 0 0 5 11 (-62142239410325) false = box30312_1_gram10_left := by decide +kernel

private def box30312_1_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_1_gram10_run0 0 0 5 11 (-62142239410325) true).map Grid.toRows)
private def box30312_1_gram10_right : Option (Grid 12) := box30312_1_gram10_rightRows.map Grid.ofRows
private theorem box30312_1_gram10_right_eq : splitChild? row30312Orientation.signs box30312_1_gram10_run0 0 0 5 11 (-62142239410325) true = box30312_1_gram10_right := by decide +kernel

private def box30312_1_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_1_gram10_left.bind (run row30312Orientation.signs 2 0xb1a5b195))).map Grid.toRows)
private def box30312_1_gram11_run0 : Option (Grid 12) := box30312_1_gram11_run0Rows.map Grid.ofRows
private theorem box30312_1_gram11_run0_eq : (box30312_1_gram10_left.bind (run row30312Orientation.signs 2 0xb1a5b195)) = box30312_1_gram11_run0 := by decide +kernel

private theorem box30312_1_gram11_run : box30312_1_gram10_left.bind (run row30312Orientation.signs 2 0xb1a5b195) = box30312_1_gram11_run0 :=
  box30312_1_gram11_run0_eq

private def box30312_1_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_1_gram11_run0 0 0 1 6 (-2037439060798) false).map Grid.toRows)
private def box30312_1_gram11_left : Option (Grid 12) := box30312_1_gram11_leftRows.map Grid.ofRows
private theorem box30312_1_gram11_left_eq : splitChild? row30312Orientation.signs box30312_1_gram11_run0 0 0 1 6 (-2037439060798) false = box30312_1_gram11_left := by decide +kernel

private def box30312_1_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_1_gram11_run0 0 0 1 6 (-2037439060798) true).map Grid.toRows)
private def box30312_1_gram11_right : Option (Grid 12) := box30312_1_gram11_rightRows.map Grid.ofRows
private theorem box30312_1_gram11_right_eq : splitChild? row30312Orientation.signs box30312_1_gram11_run0 0 0 1 6 (-2037439060798) true = box30312_1_gram11_right := by decide +kernel

private def box30312_1_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_1_gram11_left.bind (run row30312Orientation.signs 1 0x96a1))).map Grid.toRows)
private def box30312_1_gram12_run0 : Option (Grid 12) := box30312_1_gram12_run0Rows.map Grid.ofRows
private theorem box30312_1_gram12_run0_eq : (box30312_1_gram11_left.bind (run row30312Orientation.signs 1 0x96a1)) = box30312_1_gram12_run0 := by decide +kernel

private theorem box30312_1_gram12_run : box30312_1_gram11_left.bind (run row30312Orientation.signs 1 0x96a1) = box30312_1_gram12_run0 :=
  box30312_1_gram12_run0_eq

private def box30312_1_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_1_gram12_run0 0 0 5 6 (46557202341119) false).map Grid.toRows)
private def box30312_1_gram12_left : Option (Grid 12) := box30312_1_gram12_leftRows.map Grid.ofRows
private theorem box30312_1_gram12_left_eq : splitChild? row30312Orientation.signs box30312_1_gram12_run0 0 0 5 6 (46557202341119) false = box30312_1_gram12_left := by decide +kernel

private def box30312_1_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_1_gram12_run0 0 0 5 6 (46557202341119) true).map Grid.toRows)
private def box30312_1_gram12_right : Option (Grid 12) := box30312_1_gram12_rightRows.map Grid.ofRows
private theorem box30312_1_gram12_right_eq : splitChild? row30312Orientation.signs box30312_1_gram12_run0 0 0 5 6 (46557202341119) true = box30312_1_gram12_right := by decide +kernel

private def box30312_1_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_1_gram12_left.bind (run row30312Orientation.signs 1 0xa652))).map Grid.toRows)
private def box30312_1_gram13_run0 : Option (Grid 12) := box30312_1_gram13_run0Rows.map Grid.ofRows
private theorem box30312_1_gram13_run0_eq : (box30312_1_gram12_left.bind (run row30312Orientation.signs 1 0xa652)) = box30312_1_gram13_run0 := by decide +kernel

private theorem box30312_1_gram13_run : box30312_1_gram12_left.bind (run row30312Orientation.signs 1 0xa652) = box30312_1_gram13_run0 :=
  box30312_1_gram13_run0_eq

def box30312_1_gram13 : Tree 12 := .close 1 0xa652
private theorem box30312_1_gram13_checked : box30312_1_gram13.checkToFrom row30312Orientation.signs (fun _ => false) box30312_1_gram12_left = true :=
  Tree.checkToFrom_close_eq box30312_1_gram13_run (by decide +kernel)

private def box30312_1_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_1_gram12_right.bind (run row30312Orientation.signs 10 0xb372b2a9ba6190513120a265b1657165a0525061))).map Grid.toRows)
private def box30312_1_gram14_run0 : Option (Grid 12) := box30312_1_gram14_run0Rows.map Grid.ofRows
private theorem box30312_1_gram14_run0_eq : (box30312_1_gram12_right.bind (run row30312Orientation.signs 10 0xb372b2a9ba6190513120a265b1657165a0525061)) = box30312_1_gram14_run0 := by decide +kernel

private theorem box30312_1_gram14_run : box30312_1_gram12_right.bind (run row30312Orientation.signs 10 0xb372b2a9ba6190513120a265b1657165a0525061) = box30312_1_gram14_run0 :=
  box30312_1_gram14_run0_eq

private def box30312_1_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_1_gram14_run0 0 0 5 11 (-85872992000668) false).map Grid.toRows)
private def box30312_1_gram14_left : Option (Grid 12) := box30312_1_gram14_leftRows.map Grid.ofRows
private theorem box30312_1_gram14_left_eq : splitChild? row30312Orientation.signs box30312_1_gram14_run0 0 0 5 11 (-85872992000668) false = box30312_1_gram14_left := by decide +kernel

private def box30312_1_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_1_gram14_run0 0 0 5 11 (-85872992000668) true).map Grid.toRows)
private def box30312_1_gram14_right : Option (Grid 12) := box30312_1_gram14_rightRows.map Grid.ofRows
private theorem box30312_1_gram14_right_eq : splitChild? row30312Orientation.signs box30312_1_gram14_run0 0 0 5 11 (-85872992000668) true = box30312_1_gram14_right := by decide +kernel

private def box30312_1_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_1_gram14_left.bind (run row30312Orientation.signs 32 0x91434392938243829372984242713120321042ba74b9b4a982a974a843a8a49882a6317672a5a795a97598a4a39293726372a7b186b176b1a4b1b4a18761a751425131203210b8a9b4a9a49831b7b2a621a57195a97598a48194a7b176b1a4915491ba6193b797b5a1b591b5b195b165))).map Grid.toRows)
private def box30312_1_gram15_run0 : Option (Grid 12) := box30312_1_gram15_run0Rows.map Grid.ofRows
private theorem box30312_1_gram15_run0_eq : (box30312_1_gram14_left.bind (run row30312Orientation.signs 32 0x91434392938243829372984242713120321042ba74b9b4a982a974a843a8a49882a6317672a5a795a97598a4a39293726372a7b186b176b1a4b1b4a18761a751425131203210b8a9b4a9a49831b7b2a621a57195a97598a48194a7b176b1a4915491ba6193b797b5a1b591b5b195b165)) = box30312_1_gram15_run0 := by decide +kernel

private def box30312_1_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_1_gram15_run0.bind (run row30312Orientation.signs 24 0x91434392938243829372984242713120321042ba74b9b4a982a974a843a8a49882a6317672a5a795a97598a4a3929372))).map Grid.toRows)
private def box30312_1_gram15_run32 : Option (Grid 12) := box30312_1_gram15_run32Rows.map Grid.ofRows
private theorem box30312_1_gram15_run32_eq : (box30312_1_gram15_run0.bind (run row30312Orientation.signs 24 0x91434392938243829372984242713120321042ba74b9b4a982a974a843a8a49882a6317672a5a795a97598a4a3929372)) = box30312_1_gram15_run32 := by decide +kernel

private theorem box30312_1_gram15_run : box30312_1_gram14_left.bind (run row30312Orientation.signs 56 0x91434392938243829372984242713120321042ba74b9b4a982a974a843a8a49882a6317672a5a795a97598a4a39293726372a7b186b176b1a4b1b4a18761a751425131203210b8a9b4a9a49831b7b2a621a57195a97598a48194a7b176b1a4915491ba6193b797b5a1b591b5b195b165) = box30312_1_gram15_run32 :=
  run_from_eq row30312Orientation.signs 32 24 0x91434392938243829372984242713120321042ba74b9b4a982a974a843a8a49882a6317672a5a795a97598a4a39293726372a7b186b176b1a4b1b4a18761a751425131203210b8a9b4a9a49831b7b2a621a57195a97598a48194a7b176b1a4915491ba6193b797b5a1b591b5b195b165 box30312_1_gram15_run0_eq (box30312_1_gram15_run32_eq)

def box30312_1_gram15 : Tree 12 := .close 56 0x91434392938243829372984242713120321042ba74b9b4a982a974a843a8a49882a6317672a5a795a97598a4a39293726372a7b186b176b1a4b1b4a18761a751425131203210b8a9b4a9a49831b7b2a621a57195a97598a48194a7b176b1a4915491ba6193b797b5a1b591b5b195b165
private theorem box30312_1_gram15_checked : box30312_1_gram15.checkToFrom row30312Orientation.signs (fun _ => false) box30312_1_gram14_left = true :=
  Tree.checkToFrom_close_eq box30312_1_gram15_run (by decide +kernel)

private def box30312_1_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_1_gram14_right.bind (run row30312Orientation.signs 6 0x82a686a964a997b596b5b195))).map Grid.toRows)
private def box30312_1_gram16_run0 : Option (Grid 12) := box30312_1_gram16_run0Rows.map Grid.ofRows
private theorem box30312_1_gram16_run0_eq : (box30312_1_gram14_right.bind (run row30312Orientation.signs 6 0x82a686a964a997b596b5b195)) = box30312_1_gram16_run0 := by decide +kernel

private theorem box30312_1_gram16_run : box30312_1_gram14_right.bind (run row30312Orientation.signs 6 0x82a686a964a997b596b5b195) = box30312_1_gram16_run0 :=
  box30312_1_gram16_run0_eq

private def box30312_1_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_1_gram16_run0 0 0 1 6 (-21903245565272) false).map Grid.toRows)
private def box30312_1_gram16_left : Option (Grid 12) := box30312_1_gram16_leftRows.map Grid.ofRows
private theorem box30312_1_gram16_left_eq : splitChild? row30312Orientation.signs box30312_1_gram16_run0 0 0 1 6 (-21903245565272) false = box30312_1_gram16_left := by decide +kernel

private def box30312_1_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_1_gram16_run0 0 0 1 6 (-21903245565272) true).map Grid.toRows)
private def box30312_1_gram16_right : Option (Grid 12) := box30312_1_gram16_rightRows.map Grid.ofRows
private theorem box30312_1_gram16_right_eq : splitChild? row30312Orientation.signs box30312_1_gram16_run0 0 0 1 6 (-21903245565272) true = box30312_1_gram16_right := by decide +kernel

private def box30312_1_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_1_gram16_left.bind (run row30312Orientation.signs 32 0x82a9986482939372317264718631321074b9b4a6637231726471321074b9a498b4a68194986431726471321074b9a498b4a6986431726471321074b9a498b4a63176986463726471321074b9a498b4a63176986463726471321081ba74b9b8a9a498b4a63176986463726471327074b9b4a6706270a160a1647174b993b7b4a67492a09290a16471427121b6b2657492a09290a142717451425196ba74b921b6b2a6b2a572a5a975a09276b190a15491ba61a76191b5b16571652165))).map Grid.toRows)
private def box30312_1_gram17_run0 : Option (Grid 12) := box30312_1_gram17_run0Rows.map Grid.ofRows
private theorem box30312_1_gram17_run0_eq : (box30312_1_gram16_left.bind (run row30312Orientation.signs 32 0x82a9986482939372317264718631321074b9b4a6637231726471321074b9a498b4a68194986431726471321074b9a498b4a6986431726471321074b9a498b4a63176986463726471321074b9a498b4a63176986463726471321081ba74b9b8a9a498b4a63176986463726471327074b9b4a6706270a160a1647174b993b7b4a67492a09290a16471427121b6b2657492a09290a142717451425196ba74b921b6b2a6b2a572a5a975a09276b190a15491ba61a76191b5b16571652165)) = box30312_1_gram17_run0 := by decide +kernel

private def box30312_1_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_1_gram17_run0.bind (run row30312Orientation.signs 32 0x82a9986482939372317264718631321074b9b4a6637231726471321074b9a498b4a68194986431726471321074b9a498b4a6986431726471321074b9a498b4a63176986463726471321074b9a498b4a63176986463726471321081ba74b9b8a9a498b4a63176986463726471327074b9b4a6706270a160a1647174b9))).map Grid.toRows)
private def box30312_1_gram17_run32 : Option (Grid 12) := box30312_1_gram17_run32Rows.map Grid.ofRows
private theorem box30312_1_gram17_run32_eq : (box30312_1_gram17_run0.bind (run row30312Orientation.signs 32 0x82a9986482939372317264718631321074b9b4a6637231726471321074b9a498b4a68194986431726471321074b9a498b4a6986431726471321074b9a498b4a63176986463726471321074b9a498b4a63176986463726471321081ba74b9b8a9a498b4a63176986463726471327074b9b4a6706270a160a1647174b9)) = box30312_1_gram17_run32 := by decide +kernel

private def box30312_1_gram17_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_1_gram17_run32.bind (run row30312Orientation.signs 30 0x82a9986482939372317264718631321074b9b4a6637231726471321074b9a498b4a68194986431726471321074b9a498b4a6986431726471321074b9))).map Grid.toRows)
private def box30312_1_gram17_run64 : Option (Grid 12) := box30312_1_gram17_run64Rows.map Grid.ofRows
private theorem box30312_1_gram17_run64_eq : (box30312_1_gram17_run32.bind (run row30312Orientation.signs 30 0x82a9986482939372317264718631321074b9b4a6637231726471321074b9a498b4a68194986431726471321074b9a498b4a6986431726471321074b9)) = box30312_1_gram17_run64 := by decide +kernel

private theorem box30312_1_gram17_run : box30312_1_gram16_left.bind (run row30312Orientation.signs 94 0x82a9986482939372317264718631321074b9b4a6637231726471321074b9a498b4a68194986431726471321074b9a498b4a6986431726471321074b9a498b4a63176986463726471321074b9a498b4a63176986463726471321081ba74b9b8a9a498b4a63176986463726471327074b9b4a6706270a160a1647174b993b7b4a67492a09290a16471427121b6b2657492a09290a142717451425196ba74b921b6b2a6b2a572a5a975a09276b190a15491ba61a76191b5b16571652165) = box30312_1_gram17_run64 :=
  run_from_eq row30312Orientation.signs 32 62 0x82a9986482939372317264718631321074b9b4a6637231726471321074b9a498b4a68194986431726471321074b9a498b4a6986431726471321074b9a498b4a63176986463726471321074b9a498b4a63176986463726471321081ba74b9b8a9a498b4a63176986463726471327074b9b4a6706270a160a1647174b993b7b4a67492a09290a16471427121b6b2657492a09290a142717451425196ba74b921b6b2a6b2a572a5a975a09276b190a15491ba61a76191b5b16571652165 box30312_1_gram17_run0_eq (run_from_eq row30312Orientation.signs 32 30 0x82a9986482939372317264718631321074b9b4a6637231726471321074b9a498b4a68194986431726471321074b9a498b4a6986431726471321074b9a498b4a63176986463726471321074b9a498b4a63176986463726471321081ba74b9b8a9a498b4a63176986463726471327074b9b4a6706270a160a1647174b9 box30312_1_gram17_run32_eq (box30312_1_gram17_run64_eq))

private def box30312_1_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_1_gram17_run64 0 0 5 6 (62001955501481) false).map Grid.toRows)
private def box30312_1_gram17_left : Option (Grid 12) := box30312_1_gram17_leftRows.map Grid.ofRows
private theorem box30312_1_gram17_left_eq : splitChild? row30312Orientation.signs box30312_1_gram17_run64 0 0 5 6 (62001955501481) false = box30312_1_gram17_left := by decide +kernel

private def box30312_1_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_1_gram17_run64 0 0 5 6 (62001955501481) true).map Grid.toRows)
private def box30312_1_gram17_right : Option (Grid 12) := box30312_1_gram17_rightRows.map Grid.ofRows
private theorem box30312_1_gram17_right_eq : splitChild? row30312Orientation.signs box30312_1_gram17_run64 0 0 5 6 (62001955501481) true = box30312_1_gram17_right := by decide +kernel

private def box30312_1_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_1_gram17_left.bind (run row30312Orientation.signs 3 0xa2b6b265a265))).map Grid.toRows)
private def box30312_1_gram18_run0 : Option (Grid 12) := box30312_1_gram18_run0Rows.map Grid.ofRows
private theorem box30312_1_gram18_run0_eq : (box30312_1_gram17_left.bind (run row30312Orientation.signs 3 0xa2b6b265a265)) = box30312_1_gram18_run0 := by decide +kernel

private theorem box30312_1_gram18_run : box30312_1_gram17_left.bind (run row30312Orientation.signs 3 0xa2b6b265a265) = box30312_1_gram18_run0 :=
  box30312_1_gram18_run0_eq

def box30312_1_gram18 : Tree 12 := .close 3 0xa2b6b265a265
private theorem box30312_1_gram18_checked : box30312_1_gram18.checkToFrom row30312Orientation.signs (fun _ => false) box30312_1_gram17_left = true :=
  Tree.checkToFrom_close_eq box30312_1_gram18_run (by decide +kernel)

private def box30312_1_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_1_gram17_right.bind (run row30312Orientation.signs 16 0xba81b871ba61b86181bab8a9ba65b165a1658194b873b3729832873287613210))).map Grid.toRows)
private def box30312_1_gram19_run0 : Option (Grid 12) := box30312_1_gram19_run0Rows.map Grid.ofRows
private theorem box30312_1_gram19_run0_eq : (box30312_1_gram17_right.bind (run row30312Orientation.signs 16 0xba81b871ba61b86181bab8a9ba65b165a1658194b873b3729832873287613210)) = box30312_1_gram19_run0 := by decide +kernel

private theorem box30312_1_gram19_run : box30312_1_gram17_right.bind (run row30312Orientation.signs 16 0xba81b871ba61b86181bab8a9ba65b165a1658194b873b3729832873287613210) = box30312_1_gram19_run0 :=
  box30312_1_gram19_run0_eq

def box30312_1_gram19 : Tree 12 := .close 16 0xba81b871ba61b86181bab8a9ba65b165a1658194b873b3729832873287613210
private theorem box30312_1_gram19_checked : box30312_1_gram19.checkToFrom row30312Orientation.signs (fun _ => false) box30312_1_gram17_right = true :=
  Tree.checkToFrom_close_eq box30312_1_gram19_run (by decide +kernel)

def box30312_1_gram17 : Tree 12 := .split 94 0x82a9986482939372317264718631321074b9b4a6637231726471321074b9a498b4a68194986431726471321074b9a498b4a6986431726471321074b9a498b4a63176986463726471321074b9a498b4a63176986463726471321081ba74b9b8a9a498b4a63176986463726471327074b9b4a6706270a160a1647174b993b7b4a67492a09290a16471427121b6b2657492a09290a142717451425196ba74b921b6b2a6b2a572a5a975a09276b190a15491ba61a76191b5b16571652165 5 6 (62001955501481) box30312_1_gram18 box30312_1_gram19
private theorem box30312_1_gram17_checked : box30312_1_gram17.checkToFrom row30312Orientation.signs (fun _ => false) box30312_1_gram16_left = true :=
  Tree.checkToFrom_split_eq box30312_1_gram17_run box30312_1_gram17_left_eq box30312_1_gram17_right_eq box30312_1_gram18_checked box30312_1_gram19_checked

private def box30312_1_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_1_gram16_right.bind (run row30312Orientation.signs 32 0x71a881a6819491849832873287618631321082a681a6819482939372317298328631321082a68273937263723172863132106372317287613210317681946372321093b7917631766372312096ba81bab8a921a672a5a97576b1ba61a761))).map Grid.toRows)
private def box30312_1_gram20_run0 : Option (Grid 12) := box30312_1_gram20_run0Rows.map Grid.ofRows
private theorem box30312_1_gram20_run0_eq : (box30312_1_gram16_right.bind (run row30312Orientation.signs 32 0x71a881a6819491849832873287618631321082a681a6819482939372317298328631321082a68273937263723172863132106372317287613210317681946372321093b7917631766372312096ba81bab8a921a672a5a97576b1ba61a761)) = box30312_1_gram20_run0 := by decide +kernel

private def box30312_1_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_1_gram20_run0.bind (run row30312Orientation.signs 15 0x71a881a6819491849832873287618631321082a681a68194829393723172))).map Grid.toRows)
private def box30312_1_gram20_run32 : Option (Grid 12) := box30312_1_gram20_run32Rows.map Grid.ofRows
private theorem box30312_1_gram20_run32_eq : (box30312_1_gram20_run0.bind (run row30312Orientation.signs 15 0x71a881a6819491849832873287618631321082a681a68194829393723172)) = box30312_1_gram20_run32 := by decide +kernel

private theorem box30312_1_gram20_run : box30312_1_gram16_right.bind (run row30312Orientation.signs 47 0x71a881a6819491849832873287618631321082a681a6819482939372317298328631321082a68273937263723172863132106372317287613210317681946372321093b7917631766372312096ba81bab8a921a672a5a97576b1ba61a761) = box30312_1_gram20_run32 :=
  run_from_eq row30312Orientation.signs 32 15 0x71a881a6819491849832873287618631321082a681a6819482939372317298328631321082a68273937263723172863132106372317287613210317681946372321093b7917631766372312096ba81bab8a921a672a5a97576b1ba61a761 box30312_1_gram20_run0_eq (box30312_1_gram20_run32_eq)

def box30312_1_gram20 : Tree 12 := .close 47 0x71a881a6819491849832873287618631321082a681a6819482939372317298328631321082a68273937263723172863132106372317287613210317681946372321093b7917631766372312096ba81bab8a921a672a5a97576b1ba61a761
private theorem box30312_1_gram20_checked : box30312_1_gram20.checkToFrom row30312Orientation.signs (fun _ => false) box30312_1_gram16_right = true :=
  Tree.checkToFrom_close_eq box30312_1_gram20_run (by decide +kernel)

def box30312_1_gram16 : Tree 12 := .split 6 0x82a686a964a997b596b5b195 1 6 (-21903245565272) box30312_1_gram17 box30312_1_gram20
private theorem box30312_1_gram16_checked : box30312_1_gram16.checkToFrom row30312Orientation.signs (fun _ => false) box30312_1_gram14_right = true :=
  Tree.checkToFrom_split_eq box30312_1_gram16_run box30312_1_gram16_left_eq box30312_1_gram16_right_eq box30312_1_gram17_checked box30312_1_gram20_checked

def box30312_1_gram14 : Tree 12 := .split 10 0xb372b2a9ba6190513120a265b1657165a0525061 5 11 (-85872992000668) box30312_1_gram15 box30312_1_gram16
private theorem box30312_1_gram14_checked : box30312_1_gram14.checkToFrom row30312Orientation.signs (fun _ => false) box30312_1_gram12_right = true :=
  Tree.checkToFrom_split_eq box30312_1_gram14_run box30312_1_gram14_left_eq box30312_1_gram14_right_eq box30312_1_gram15_checked box30312_1_gram16_checked

def box30312_1_gram12 : Tree 12 := .split 1 0x96a1 5 6 (46557202341119) box30312_1_gram13 box30312_1_gram14
private theorem box30312_1_gram12_checked : box30312_1_gram12.checkToFrom row30312Orientation.signs (fun _ => false) box30312_1_gram11_left = true :=
  Tree.checkToFrom_split_eq box30312_1_gram12_run box30312_1_gram12_left_eq box30312_1_gram12_right_eq box30312_1_gram13_checked box30312_1_gram14_checked

private def box30312_1_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_1_gram11_right.bind (run row30312Orientation.signs 9 0x32703120703232708194702121a672a5a761))).map Grid.toRows)
private def box30312_1_gram21_run0 : Option (Grid 12) := box30312_1_gram21_run0Rows.map Grid.ofRows
private theorem box30312_1_gram21_run0_eq : (box30312_1_gram11_right.bind (run row30312Orientation.signs 9 0x32703120703232708194702121a672a5a761)) = box30312_1_gram21_run0 := by decide +kernel

private theorem box30312_1_gram21_run : box30312_1_gram11_right.bind (run row30312Orientation.signs 9 0x32703120703232708194702121a672a5a761) = box30312_1_gram21_run0 :=
  box30312_1_gram21_run0_eq

private def box30312_1_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_1_gram21_run0 0 0 5 11 (-85872992000668) false).map Grid.toRows)
private def box30312_1_gram21_left : Option (Grid 12) := box30312_1_gram21_leftRows.map Grid.ofRows
private theorem box30312_1_gram21_left_eq : splitChild? row30312Orientation.signs box30312_1_gram21_run0 0 0 5 11 (-85872992000668) false = box30312_1_gram21_left := by decide +kernel

private def box30312_1_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_1_gram21_run0 0 0 5 11 (-85872992000668) true).map Grid.toRows)
private def box30312_1_gram21_right : Option (Grid 12) := box30312_1_gram21_rightRows.map Grid.ofRows
private theorem box30312_1_gram21_right_eq : splitChild? row30312Orientation.signs box30312_1_gram21_run0 0 0 5 11 (-85872992000668) true = box30312_1_gram21_right := by decide +kernel

private def box30312_1_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_1_gram21_left.bind (run row30312Orientation.signs 26 0x43a8a384a39243929372a4b14251321054b9b4a931767195a975637276b1a4914271ba6174b993b721a697b5a1b591b5b1a5b195))).map Grid.toRows)
private def box30312_1_gram22_run0 : Option (Grid 12) := box30312_1_gram22_run0Rows.map Grid.ofRows
private theorem box30312_1_gram22_run0_eq : (box30312_1_gram21_left.bind (run row30312Orientation.signs 26 0x43a8a384a39243929372a4b14251321054b9b4a931767195a975637276b1a4914271ba6174b993b721a697b5a1b591b5b1a5b195)) = box30312_1_gram22_run0 := by decide +kernel

private theorem box30312_1_gram22_run : box30312_1_gram21_left.bind (run row30312Orientation.signs 26 0x43a8a384a39243929372a4b14251321054b9b4a931767195a975637276b1a4914271ba6174b993b721a697b5a1b591b5b1a5b195) = box30312_1_gram22_run0 :=
  box30312_1_gram22_run0_eq

def box30312_1_gram22 : Tree 12 := .close 26 0x43a8a384a39243929372a4b14251321054b9b4a931767195a975637276b1a4914271ba6174b993b721a697b5a1b591b5b1a5b195
private theorem box30312_1_gram22_checked : box30312_1_gram22.checkToFrom row30312Orientation.signs (fun _ => false) box30312_1_gram21_left = true :=
  Tree.checkToFrom_close_eq box30312_1_gram22_run (by decide +kernel)

private def box30312_1_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_1_gram21_right.bind (run row30312Orientation.signs 32 0x63723172312032103172312032103172321081bab8a931723210a2653172321065b982a93176b2a56372321096ba317696757492637276b14271ba6197b5b165))).map Grid.toRows)
private def box30312_1_gram23_run0 : Option (Grid 12) := box30312_1_gram23_run0Rows.map Grid.ofRows
private theorem box30312_1_gram23_run0_eq : (box30312_1_gram21_right.bind (run row30312Orientation.signs 32 0x63723172312032103172312032103172321081bab8a931723210a2653172321065b982a93176b2a56372321096ba317696757492637276b14271ba6197b5b165)) = box30312_1_gram23_run0 := by decide +kernel

private theorem box30312_1_gram23_run : box30312_1_gram21_right.bind (run row30312Orientation.signs 32 0x63723172312032103172312032103172321081bab8a931723210a2653172321065b982a93176b2a56372321096ba317696757492637276b14271ba6197b5b165) = box30312_1_gram23_run0 :=
  box30312_1_gram23_run0_eq

private def box30312_1_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_1_gram23_run0 0 0 1 6 (17828367443676) false).map Grid.toRows)
private def box30312_1_gram23_left : Option (Grid 12) := box30312_1_gram23_leftRows.map Grid.ofRows
private theorem box30312_1_gram23_left_eq : splitChild? row30312Orientation.signs box30312_1_gram23_run0 0 0 1 6 (17828367443676) false = box30312_1_gram23_left := by decide +kernel

private def box30312_1_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_1_gram23_run0 0 0 1 6 (17828367443676) true).map Grid.toRows)
private def box30312_1_gram23_right : Option (Grid 12) := box30312_1_gram23_rightRows.map Grid.ofRows
private theorem box30312_1_gram23_right_eq : splitChild? row30312Orientation.signs box30312_1_gram23_run0 0 0 1 6 (17828367443676) true = box30312_1_gram23_right := by decide +kernel

private def box30312_1_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_1_gram23_left.bind (run row30312Orientation.signs 26 0xa681867187313120321031a881a67195819491849832873286313120321082a681a621a691768293a3929372637276b186313210))).map Grid.toRows)
private def box30312_1_gram24_run0 : Option (Grid 12) := box30312_1_gram24_run0Rows.map Grid.ofRows
private theorem box30312_1_gram24_run0_eq : (box30312_1_gram23_left.bind (run row30312Orientation.signs 26 0xa681867187313120321031a881a67195819491849832873286313120321082a681a621a691768293a3929372637276b186313210)) = box30312_1_gram24_run0 := by decide +kernel

private theorem box30312_1_gram24_run : box30312_1_gram23_left.bind (run row30312Orientation.signs 26 0xa681867187313120321031a881a67195819491849832873286313120321082a681a621a691768293a3929372637276b186313210) = box30312_1_gram24_run0 :=
  box30312_1_gram24_run0_eq

def box30312_1_gram24 : Tree 12 := .close 26 0xa681867187313120321031a881a67195819491849832873286313120321082a681a621a691768293a3929372637276b186313210
private theorem box30312_1_gram24_checked : box30312_1_gram24.checkToFrom row30312Orientation.signs (fun _ => false) box30312_1_gram23_left = true :=
  Tree.checkToFrom_close_eq box30312_1_gram24_run (by decide +kernel)

private def box30312_1_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_1_gram23_right.bind (run row30312Orientation.signs 32 0x31844392937242313120321042bab4a992b6b2a681a621a696b5b2a572a5a975a265a165a483a392439293723172934265a14271ba61a761425186313120321096ba81ba74b9b8a9b4a943a892b6b2a621a696b572a5a975b265a265b165a165a39293726372317276b165a1ba61a76131203210))).map Grid.toRows)
private def box30312_1_gram25_run0 : Option (Grid 12) := box30312_1_gram25_run0Rows.map Grid.ofRows
private theorem box30312_1_gram25_run0_eq : (box30312_1_gram23_right.bind (run row30312Orientation.signs 32 0x31844392937242313120321042bab4a992b6b2a681a621a696b5b2a572a5a975a265a165a483a392439293723172934265a14271ba61a761425186313120321096ba81ba74b9b8a9b4a943a892b6b2a621a696b572a5a975b265a265b165a165a39293726372317276b165a1ba61a76131203210)) = box30312_1_gram25_run0 := by decide +kernel

private def box30312_1_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_1_gram25_run0.bind (run row30312Orientation.signs 26 0x31844392937242313120321042bab4a992b6b2a681a621a696b5b2a572a5a975a265a165a483a392439293723172934265a14271))).map Grid.toRows)
private def box30312_1_gram25_run32 : Option (Grid 12) := box30312_1_gram25_run32Rows.map Grid.ofRows
private theorem box30312_1_gram25_run32_eq : (box30312_1_gram25_run0.bind (run row30312Orientation.signs 26 0x31844392937242313120321042bab4a992b6b2a681a621a696b5b2a572a5a975a265a165a483a392439293723172934265a14271)) = box30312_1_gram25_run32 := by decide +kernel

private theorem box30312_1_gram25_run : box30312_1_gram23_right.bind (run row30312Orientation.signs 58 0x31844392937242313120321042bab4a992b6b2a681a621a696b5b2a572a5a975a265a165a483a392439293723172934265a14271ba61a761425186313120321096ba81ba74b9b8a9b4a943a892b6b2a621a696b572a5a975b265a265b165a165a39293726372317276b165a1ba61a76131203210) = box30312_1_gram25_run32 :=
  run_from_eq row30312Orientation.signs 32 26 0x31844392937242313120321042bab4a992b6b2a681a621a696b5b2a572a5a975a265a165a483a392439293723172934265a14271ba61a761425186313120321096ba81ba74b9b8a9b4a943a892b6b2a621a696b572a5a975b265a265b165a165a39293726372317276b165a1ba61a76131203210 box30312_1_gram25_run0_eq (box30312_1_gram25_run32_eq)

def box30312_1_gram25 : Tree 12 := .close 58 0x31844392937242313120321042bab4a992b6b2a681a621a696b5b2a572a5a975a265a165a483a392439293723172934265a14271ba61a761425186313120321096ba81ba74b9b8a9b4a943a892b6b2a621a696b572a5a975b265a265b165a165a39293726372317276b165a1ba61a76131203210
private theorem box30312_1_gram25_checked : box30312_1_gram25.checkToFrom row30312Orientation.signs (fun _ => false) box30312_1_gram23_right = true :=
  Tree.checkToFrom_close_eq box30312_1_gram25_run (by decide +kernel)

def box30312_1_gram23 : Tree 12 := .split 32 0x63723172312032103172312032103172321081bab8a931723210a2653172321065b982a93176b2a56372321096ba317696757492637276b14271ba6197b5b165 1 6 (17828367443676) box30312_1_gram24 box30312_1_gram25
private theorem box30312_1_gram23_checked : box30312_1_gram23.checkToFrom row30312Orientation.signs (fun _ => false) box30312_1_gram21_right = true :=
  Tree.checkToFrom_split_eq box30312_1_gram23_run box30312_1_gram23_left_eq box30312_1_gram23_right_eq box30312_1_gram24_checked box30312_1_gram25_checked

def box30312_1_gram21 : Tree 12 := .split 9 0x32703120703232708194702121a672a5a761 5 11 (-85872992000668) box30312_1_gram22 box30312_1_gram23
private theorem box30312_1_gram21_checked : box30312_1_gram21.checkToFrom row30312Orientation.signs (fun _ => false) box30312_1_gram11_right = true :=
  Tree.checkToFrom_split_eq box30312_1_gram21_run box30312_1_gram21_left_eq box30312_1_gram21_right_eq box30312_1_gram22_checked box30312_1_gram23_checked

def box30312_1_gram11 : Tree 12 := .split 2 0xb1a5b195 1 6 (-2037439060798) box30312_1_gram12 box30312_1_gram21
private theorem box30312_1_gram11_checked : box30312_1_gram11.checkToFrom row30312Orientation.signs (fun _ => false) box30312_1_gram10_left = true :=
  Tree.checkToFrom_split_eq box30312_1_gram11_run box30312_1_gram11_left_eq box30312_1_gram11_right_eq box30312_1_gram12_checked box30312_1_gram21_checked

private def box30312_1_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_1_gram10_right.bind (run row30312Orientation.signs 17 0xa2b5a26565b2ba62b297b27697b576b572a576b1b597a7b597b5b1a5b195b59797b5))).map Grid.toRows)
private def box30312_1_gram26_run0 : Option (Grid 12) := box30312_1_gram26_run0Rows.map Grid.ofRows
private theorem box30312_1_gram26_run0_eq : (box30312_1_gram10_right.bind (run row30312Orientation.signs 17 0xa2b5a26565b2ba62b297b27697b576b572a576b1b597a7b597b5b1a5b195b59797b5)) = box30312_1_gram26_run0 := by decide +kernel

private theorem box30312_1_gram26_run : box30312_1_gram10_right.bind (run row30312Orientation.signs 17 0xa2b5a26565b2ba62b297b27697b576b572a576b1b597a7b597b5b1a5b195b59797b5) = box30312_1_gram26_run0 :=
  box30312_1_gram26_run0_eq

def box30312_1_gram26 : Tree 12 := .close 17 0xa2b5a26565b2ba62b297b27697b576b572a576b1b597a7b597b5b1a5b195b59797b5
private theorem box30312_1_gram26_checked : box30312_1_gram26.checkToFrom row30312Orientation.signs (fun _ => false) box30312_1_gram10_right = true :=
  Tree.checkToFrom_close_eq box30312_1_gram26_run (by decide +kernel)

def box30312_1_gram10 : Tree 12 := .split 1 0xa265 5 11 (-62142239410325) box30312_1_gram11 box30312_1_gram26
private theorem box30312_1_gram10_checked : box30312_1_gram10.checkToFrom row30312Orientation.signs (fun _ => false) box30312_1_gram9_left = true :=
  Tree.checkToFrom_split_eq box30312_1_gram10_run box30312_1_gram10_left_eq box30312_1_gram10_right_eq box30312_1_gram11_checked box30312_1_gram26_checked

private def box30312_1_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_1_gram9_right.bind (run row30312Orientation.signs 3 0xb27661757651))).map Grid.toRows)
private def box30312_1_gram27_run0 : Option (Grid 12) := box30312_1_gram27_run0Rows.map Grid.ofRows
private theorem box30312_1_gram27_run0_eq : (box30312_1_gram9_right.bind (run row30312Orientation.signs 3 0xb27661757651)) = box30312_1_gram27_run0 := by decide +kernel

private theorem box30312_1_gram27_run : box30312_1_gram9_right.bind (run row30312Orientation.signs 3 0xb27661757651) = box30312_1_gram27_run0 :=
  box30312_1_gram27_run0_eq

private def box30312_1_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_1_gram27_run0 0 0 5 11 (-62142239410325) false).map Grid.toRows)
private def box30312_1_gram27_left : Option (Grid 12) := box30312_1_gram27_leftRows.map Grid.ofRows
private theorem box30312_1_gram27_left_eq : splitChild? row30312Orientation.signs box30312_1_gram27_run0 0 0 5 11 (-62142239410325) false = box30312_1_gram27_left := by decide +kernel

private def box30312_1_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_1_gram27_run0 0 0 5 11 (-62142239410325) true).map Grid.toRows)
private def box30312_1_gram27_right : Option (Grid 12) := box30312_1_gram27_rightRows.map Grid.ofRows
private theorem box30312_1_gram27_right_eq : splitChild? row30312Orientation.signs box30312_1_gram27_run0 0 0 5 11 (-62142239410325) true = box30312_1_gram27_right := by decide +kernel

private def box30312_1_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_1_gram27_left.bind (run row30312Orientation.signs 2 0x97b5b195))).map Grid.toRows)
private def box30312_1_gram28_run0 : Option (Grid 12) := box30312_1_gram28_run0Rows.map Grid.ofRows
private theorem box30312_1_gram28_run0_eq : (box30312_1_gram27_left.bind (run row30312Orientation.signs 2 0x97b5b195)) = box30312_1_gram28_run0 := by decide +kernel

private theorem box30312_1_gram28_run : box30312_1_gram27_left.bind (run row30312Orientation.signs 2 0x97b5b195) = box30312_1_gram28_run0 :=
  box30312_1_gram28_run0_eq

private def box30312_1_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_1_gram28_run0 0 0 1 6 (3149585894456) false).map Grid.toRows)
private def box30312_1_gram28_left : Option (Grid 12) := box30312_1_gram28_leftRows.map Grid.ofRows
private theorem box30312_1_gram28_left_eq : splitChild? row30312Orientation.signs box30312_1_gram28_run0 0 0 1 6 (3149585894456) false = box30312_1_gram28_left := by decide +kernel

private def box30312_1_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_1_gram28_run0 0 0 1 6 (3149585894456) true).map Grid.toRows)
private def box30312_1_gram28_right : Option (Grid 12) := box30312_1_gram28_rightRows.map Grid.ofRows
private theorem box30312_1_gram28_right_eq : splitChild? row30312Orientation.signs box30312_1_gram28_run0 0 0 1 6 (3149585894456) true = box30312_1_gram28_right := by decide +kernel

private def box30312_1_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_1_gram28_left.bind (run row30312Orientation.signs 32 0x8743879274924392978243829842873282a642764293827374929372934274324271876186316431321081bab8a943a8317681947492a392439293726372a491427193619751312032103176217672a54295a9759175a2659372637276b1975174513120321096ba64a9b1a993b731762176716598a4b372637276b174b196a1a49154916571ba61a761327072a59175a265b1657165706260526571a76150617651))).map Grid.toRows)
private def box30312_1_gram29_run0 : Option (Grid 12) := box30312_1_gram29_run0Rows.map Grid.ofRows
private theorem box30312_1_gram29_run0_eq : (box30312_1_gram28_left.bind (run row30312Orientation.signs 32 0x8743879274924392978243829842873282a642764293827374929372934274324271876186316431321081bab8a943a8317681947492a392439293726372a491427193619751312032103176217672a54295a9759175a2659372637276b1975174513120321096ba64a9b1a993b731762176716598a4b372637276b174b196a1a49154916571ba61a761327072a59175a265b1657165706260526571a76150617651)) = box30312_1_gram29_run0 := by decide +kernel

private def box30312_1_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_1_gram29_run0.bind (run row30312Orientation.signs 32 0x8743879274924392978243829842873282a642764293827374929372934274324271876186316431321081bab8a943a8317681947492a392439293726372a491427193619751312032103176217672a54295a9759175a2659372637276b197517451))).map Grid.toRows)
private def box30312_1_gram29_run32 : Option (Grid 12) := box30312_1_gram29_run32Rows.map Grid.ofRows
private theorem box30312_1_gram29_run32_eq : (box30312_1_gram29_run0.bind (run row30312Orientation.signs 32 0x8743879274924392978243829842873282a642764293827374929372934274324271876186316431321081bab8a943a8317681947492a392439293726372a491427193619751312032103176217672a54295a9759175a2659372637276b197517451)) = box30312_1_gram29_run32 := by decide +kernel

private def box30312_1_gram29_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_1_gram29_run32.bind (run row30312Orientation.signs 17 0x8743879274924392978243829842873282a642764293827374929372934274324271))).map Grid.toRows)
private def box30312_1_gram29_run64 : Option (Grid 12) := box30312_1_gram29_run64Rows.map Grid.ofRows
private theorem box30312_1_gram29_run64_eq : (box30312_1_gram29_run32.bind (run row30312Orientation.signs 17 0x8743879274924392978243829842873282a642764293827374929372934274324271)) = box30312_1_gram29_run64 := by decide +kernel

private theorem box30312_1_gram29_run : box30312_1_gram28_left.bind (run row30312Orientation.signs 81 0x8743879274924392978243829842873282a642764293827374929372934274324271876186316431321081bab8a943a8317681947492a392439293726372a491427193619751312032103176217672a54295a9759175a2659372637276b1975174513120321096ba64a9b1a993b731762176716598a4b372637276b174b196a1a49154916571ba61a761327072a59175a265b1657165706260526571a76150617651) = box30312_1_gram29_run64 :=
  run_from_eq row30312Orientation.signs 32 49 0x8743879274924392978243829842873282a642764293827374929372934274324271876186316431321081bab8a943a8317681947492a392439293726372a491427193619751312032103176217672a54295a9759175a2659372637276b1975174513120321096ba64a9b1a993b731762176716598a4b372637276b174b196a1a49154916571ba61a761327072a59175a265b1657165706260526571a76150617651 box30312_1_gram29_run0_eq (run_from_eq row30312Orientation.signs 32 17 0x8743879274924392978243829842873282a642764293827374929372934274324271876186316431321081bab8a943a8317681947492a392439293726372a491427193619751312032103176217672a54295a9759175a2659372637276b197517451 box30312_1_gram29_run32_eq (box30312_1_gram29_run64_eq))

def box30312_1_gram29 : Tree 12 := .close 81 0x8743879274924392978243829842873282a642764293827374929372934274324271876186316431321081bab8a943a8317681947492a392439293726372a491427193619751312032103176217672a54295a9759175a2659372637276b1975174513120321096ba64a9b1a993b731762176716598a4b372637276b174b196a1a49154916571ba61a761327072a59175a265b1657165706260526571a76150617651
private theorem box30312_1_gram29_checked : box30312_1_gram29.checkToFrom row30312Orientation.signs (fun _ => false) box30312_1_gram28_left = true :=
  Tree.checkToFrom_close_eq box30312_1_gram29_run (by decide +kernel)

private def box30312_1_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_1_gram28_right.bind (run row30312Orientation.signs 9 0x3270ba617021312021a672a5a9756571a761))).map Grid.toRows)
private def box30312_1_gram30_run0 : Option (Grid 12) := box30312_1_gram30_run0Rows.map Grid.ofRows
private theorem box30312_1_gram30_run0_eq : (box30312_1_gram28_right.bind (run row30312Orientation.signs 9 0x3270ba617021312021a672a5a9756571a761)) = box30312_1_gram30_run0 := by decide +kernel

private theorem box30312_1_gram30_run : box30312_1_gram28_right.bind (run row30312Orientation.signs 9 0x3270ba617021312021a672a5a9756571a761) = box30312_1_gram30_run0 :=
  box30312_1_gram30_run0_eq

private def box30312_1_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_1_gram30_run0 0 0 5 6 (105996495841718) false).map Grid.toRows)
private def box30312_1_gram30_left : Option (Grid 12) := box30312_1_gram30_leftRows.map Grid.ofRows
private theorem box30312_1_gram30_left_eq : splitChild? row30312Orientation.signs box30312_1_gram30_run0 0 0 5 6 (105996495841718) false = box30312_1_gram30_left := by decide +kernel

private def box30312_1_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_1_gram30_run0 0 0 5 6 (105996495841718) true).map Grid.toRows)
private def box30312_1_gram30_right : Option (Grid 12) := box30312_1_gram30_rightRows.map Grid.ofRows
private theorem box30312_1_gram30_right_eq : splitChild? row30312Orientation.signs box30312_1_gram30_run0 0 0 5 6 (105996495841718) true = box30312_1_gram30_right := by decide +kernel

private def box30312_1_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_1_gram30_left.bind (run row30312Orientation.signs 32 0x81a6819491849832936186313120321082a681a69372317263718631312032106372317276b13120321096ba81bab8a9b1a993b731768194b372637276b1ba6172a59175a265b165716521656152))).map Grid.toRows)
private def box30312_1_gram31_run0 : Option (Grid 12) := box30312_1_gram31_run0Rows.map Grid.ofRows
private theorem box30312_1_gram31_run0_eq : (box30312_1_gram30_left.bind (run row30312Orientation.signs 32 0x81a6819491849832936186313120321082a681a69372317263718631312032106372317276b13120321096ba81bab8a9b1a993b731768194b372637276b1ba6172a59175a265b165716521656152)) = box30312_1_gram31_run0 := by decide +kernel

private def box30312_1_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_1_gram31_run0.bind (run row30312Orientation.signs 7 0x81a6819491849832936186313120))).map Grid.toRows)
private def box30312_1_gram31_run32 : Option (Grid 12) := box30312_1_gram31_run32Rows.map Grid.ofRows
private theorem box30312_1_gram31_run32_eq : (box30312_1_gram31_run0.bind (run row30312Orientation.signs 7 0x81a6819491849832936186313120)) = box30312_1_gram31_run32 := by decide +kernel

private theorem box30312_1_gram31_run : box30312_1_gram30_left.bind (run row30312Orientation.signs 39 0x81a6819491849832936186313120321082a681a69372317263718631312032106372317276b13120321096ba81bab8a9b1a993b731768194b372637276b1ba6172a59175a265b165716521656152) = box30312_1_gram31_run32 :=
  run_from_eq row30312Orientation.signs 32 7 0x81a6819491849832936186313120321082a681a69372317263718631312032106372317276b13120321096ba81bab8a9b1a993b731768194b372637276b1ba6172a59175a265b165716521656152 box30312_1_gram31_run0_eq (box30312_1_gram31_run32_eq)

def box30312_1_gram31 : Tree 12 := .close 39 0x81a6819491849832936186313120321082a681a69372317263718631312032106372317276b13120321096ba81bab8a9b1a993b731768194b372637276b1ba6172a59175a265b165716521656152
private theorem box30312_1_gram31_checked : box30312_1_gram31.checkToFrom row30312Orientation.signs (fun _ => false) box30312_1_gram30_left = true :=
  Tree.checkToFrom_close_eq box30312_1_gram31_run (by decide +kernel)

private def box30312_1_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_1_gram30_right.bind (run row30312Orientation.signs 32 0x91757165918498a381a3a9b2a39293723172a15261526571a2713271ba61a761975131203210b2a9b2763176217692a572a591756175a265b1657165637261527651))).map Grid.toRows)
private def box30312_1_gram32_run0 : Option (Grid 12) := box30312_1_gram32_run0Rows.map Grid.ofRows
private theorem box30312_1_gram32_run0_eq : (box30312_1_gram30_right.bind (run row30312Orientation.signs 32 0x91757165918498a381a3a9b2a39293723172a15261526571a2713271ba61a761975131203210b2a9b2763176217692a572a591756175a265b1657165637261527651)) = box30312_1_gram32_run0 := by decide +kernel

private def box30312_1_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_1_gram32_run0.bind (run row30312Orientation.signs 1 0x9175))).map Grid.toRows)
private def box30312_1_gram32_run32 : Option (Grid 12) := box30312_1_gram32_run32Rows.map Grid.ofRows
private theorem box30312_1_gram32_run32_eq : (box30312_1_gram32_run0.bind (run row30312Orientation.signs 1 0x9175)) = box30312_1_gram32_run32 := by decide +kernel

private theorem box30312_1_gram32_run : box30312_1_gram30_right.bind (run row30312Orientation.signs 33 0x91757165918498a381a3a9b2a39293723172a15261526571a2713271ba61a761975131203210b2a9b2763176217692a572a591756175a265b1657165637261527651) = box30312_1_gram32_run32 :=
  run_from_eq row30312Orientation.signs 32 1 0x91757165918498a381a3a9b2a39293723172a15261526571a2713271ba61a761975131203210b2a9b2763176217692a572a591756175a265b1657165637261527651 box30312_1_gram32_run0_eq (box30312_1_gram32_run32_eq)

def box30312_1_gram32 : Tree 12 := .close 33 0x91757165918498a381a3a9b2a39293723172a15261526571a2713271ba61a761975131203210b2a9b2763176217692a572a591756175a265b1657165637261527651
private theorem box30312_1_gram32_checked : box30312_1_gram32.checkToFrom row30312Orientation.signs (fun _ => false) box30312_1_gram30_right = true :=
  Tree.checkToFrom_close_eq box30312_1_gram32_run (by decide +kernel)

def box30312_1_gram30 : Tree 12 := .split 9 0x3270ba617021312021a672a5a9756571a761 5 6 (105996495841718) box30312_1_gram31 box30312_1_gram32
private theorem box30312_1_gram30_checked : box30312_1_gram30.checkToFrom row30312Orientation.signs (fun _ => false) box30312_1_gram28_right = true :=
  Tree.checkToFrom_split_eq box30312_1_gram30_run box30312_1_gram30_left_eq box30312_1_gram30_right_eq box30312_1_gram31_checked box30312_1_gram32_checked

def box30312_1_gram28 : Tree 12 := .split 2 0x97b5b195 1 6 (3149585894456) box30312_1_gram29 box30312_1_gram30
private theorem box30312_1_gram28_checked : box30312_1_gram28.checkToFrom row30312Orientation.signs (fun _ => false) box30312_1_gram27_left = true :=
  Tree.checkToFrom_split_eq box30312_1_gram28_run box30312_1_gram28_left_eq box30312_1_gram28_right_eq box30312_1_gram29_checked box30312_1_gram30_checked

private def box30312_1_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_1_gram27_right.bind (run row30312Orientation.signs 19 0x92b592b7b597b297b27672b576b2b29797b572b5b597b29797b572a5b597a7b597b5b59797b5))).map Grid.toRows)
private def box30312_1_gram33_run0 : Option (Grid 12) := box30312_1_gram33_run0Rows.map Grid.ofRows
private theorem box30312_1_gram33_run0_eq : (box30312_1_gram27_right.bind (run row30312Orientation.signs 19 0x92b592b7b597b297b27672b576b2b29797b572b5b597b29797b572a5b597a7b597b5b59797b5)) = box30312_1_gram33_run0 := by decide +kernel

private theorem box30312_1_gram33_run : box30312_1_gram27_right.bind (run row30312Orientation.signs 19 0x92b592b7b597b297b27672b576b2b29797b572b5b597b29797b572a5b597a7b597b5b59797b5) = box30312_1_gram33_run0 :=
  box30312_1_gram33_run0_eq

def box30312_1_gram33 : Tree 12 := .close 19 0x92b592b7b597b297b27672b576b2b29797b572b5b597b29797b572a5b597a7b597b5b59797b5
private theorem box30312_1_gram33_checked : box30312_1_gram33.checkToFrom row30312Orientation.signs (fun _ => false) box30312_1_gram27_right = true :=
  Tree.checkToFrom_close_eq box30312_1_gram33_run (by decide +kernel)

def box30312_1_gram27 : Tree 12 := .split 3 0xb27661757651 5 11 (-62142239410325) box30312_1_gram28 box30312_1_gram33
private theorem box30312_1_gram27_checked : box30312_1_gram27.checkToFrom row30312Orientation.signs (fun _ => false) box30312_1_gram9_right = true :=
  Tree.checkToFrom_split_eq box30312_1_gram27_run box30312_1_gram27_left_eq box30312_1_gram27_right_eq box30312_1_gram28_checked box30312_1_gram33_checked

def box30312_1_gram9 : Tree 12 := .split 0 0x0 5 6 (77446708661843) box30312_1_gram10 box30312_1_gram27
private theorem box30312_1_gram9_checked : box30312_1_gram9.checkToFrom row30312Orientation.signs (fun _ => false) box30312_1_gram3_right = true :=
  Tree.checkToFrom_split_eq box30312_1_gram9_run box30312_1_gram9_left_eq box30312_1_gram9_right_eq box30312_1_gram10_checked box30312_1_gram27_checked

def box30312_1_gram3 : Tree 12 := .split 0 0x0 1 6 (-41769052069746) box30312_1_gram4 box30312_1_gram9
private theorem box30312_1_gram3_checked : box30312_1_gram3.checkToFrom row30312Orientation.signs (fun _ => false) box30312_1_gram1_right = true :=
  Tree.checkToFrom_split_eq box30312_1_gram3_run box30312_1_gram3_left_eq box30312_1_gram3_right_eq box30312_1_gram4_checked box30312_1_gram9_checked

def box30312_1_gram1 : Tree 12 := .split 0 0x0 5 11 (-109603744591010) box30312_1_gram2 box30312_1_gram3
private theorem box30312_1_gram1_checked : box30312_1_gram1.checkToFrom row30312Orientation.signs (fun _ => false) box30312_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box30312_1_gram1_run box30312_1_gram1_left_eq box30312_1_gram1_right_eq box30312_1_gram2_checked box30312_1_gram3_checked

private def box30312_1_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_1_gram0_right.bind (run row30312Orientation.signs 32 0x21a672a5615265a16571a761762121a672a561526571a761762121a672a5615265a16571a761762121a672a5615265a16571a761762121a672a5615265a16571a761762121a672a5615265a16571a761615265a16571615265a16571615265a1657121a6615265a16571615265a1657121a66172615276a165a1))).map Grid.toRows)
private def box30312_1_gram34_run0 : Option (Grid 12) := box30312_1_gram34_run0Rows.map Grid.ofRows
private theorem box30312_1_gram34_run0_eq : (box30312_1_gram0_right.bind (run row30312Orientation.signs 32 0x21a672a5615265a16571a761762121a672a561526571a761762121a672a5615265a16571a761762121a672a5615265a16571a761762121a672a5615265a16571a761762121a672a5615265a16571a761615265a16571615265a16571615265a1657121a6615265a16571615265a1657121a66172615276a165a1)) = box30312_1_gram34_run0 := by decide +kernel

private def box30312_1_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_1_gram34_run0.bind (run row30312Orientation.signs 29 0x21a672a5615265a16571a761762121a672a561526571a761762121a672a5615265a16571a761762121a672a5615265a16571a761762121a672a5))).map Grid.toRows)
private def box30312_1_gram34_run32 : Option (Grid 12) := box30312_1_gram34_run32Rows.map Grid.ofRows
private theorem box30312_1_gram34_run32_eq : (box30312_1_gram34_run0.bind (run row30312Orientation.signs 29 0x21a672a5615265a16571a761762121a672a561526571a761762121a672a5615265a16571a761762121a672a5615265a16571a761762121a672a5)) = box30312_1_gram34_run32 := by decide +kernel

private theorem box30312_1_gram34_run : box30312_1_gram0_right.bind (run row30312Orientation.signs 61 0x21a672a5615265a16571a761762121a672a561526571a761762121a672a5615265a16571a761762121a672a5615265a16571a761762121a672a5615265a16571a761762121a672a5615265a16571a761615265a16571615265a16571615265a1657121a6615265a16571615265a1657121a66172615276a165a1) = box30312_1_gram34_run32 :=
  run_from_eq row30312Orientation.signs 32 29 0x21a672a5615265a16571a761762121a672a561526571a761762121a672a5615265a16571a761762121a672a5615265a16571a761762121a672a5615265a16571a761762121a672a5615265a16571a761615265a16571615265a16571615265a1657121a6615265a16571615265a1657121a66172615276a165a1 box30312_1_gram34_run0_eq (box30312_1_gram34_run32_eq)

private def box30312_1_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_1_gram34_run32 0 0 5 11 (-109603744591010) false).map Grid.toRows)
private def box30312_1_gram34_left : Option (Grid 12) := box30312_1_gram34_leftRows.map Grid.ofRows
private theorem box30312_1_gram34_left_eq : splitChild? row30312Orientation.signs box30312_1_gram34_run32 0 0 5 11 (-109603744591010) false = box30312_1_gram34_left := by decide +kernel

private def box30312_1_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_1_gram34_run32 0 0 5 11 (-109603744591010) true).map Grid.toRows)
private def box30312_1_gram34_right : Option (Grid 12) := box30312_1_gram34_rightRows.map Grid.ofRows
private theorem box30312_1_gram34_right_eq : splitChild? row30312Orientation.signs box30312_1_gram34_run32 0 0 5 11 (-109603744591010) true = box30312_1_gram34_right := by decide +kernel

private def box30312_1_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_1_gram34_left.bind (run row30312Orientation.signs 8 0x5162615265b1b1a9b1a5b195ba75a975))).map Grid.toRows)
private def box30312_1_gram35_run0 : Option (Grid 12) := box30312_1_gram35_run0Rows.map Grid.ofRows
private theorem box30312_1_gram35_run0_eq : (box30312_1_gram34_left.bind (run row30312Orientation.signs 8 0x5162615265b1b1a9b1a5b195ba75a975)) = box30312_1_gram35_run0 := by decide +kernel

private theorem box30312_1_gram35_run : box30312_1_gram34_left.bind (run row30312Orientation.signs 8 0x5162615265b1b1a9b1a5b195ba75a975) = box30312_1_gram35_run0 :=
  box30312_1_gram35_run0_eq

def box30312_1_gram35 : Tree 12 := .close 8 0x5162615265b1b1a9b1a5b195ba75a975
private theorem box30312_1_gram35_checked : box30312_1_gram35.checkToFrom row30312Orientation.signs (fun _ => false) box30312_1_gram34_left = true :=
  Tree.checkToFrom_close_eq box30312_1_gram35_run (by decide +kernel)

private def box30312_1_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_1_gram34_right.bind (run row30312Orientation.signs 27 0x652121a6615265a1a16221a6a295a975615265a16571a761762121a672a5615265a16571a761762121a672a5615265a16571a7617621))).map Grid.toRows)
private def box30312_1_gram36_run0 : Option (Grid 12) := box30312_1_gram36_run0Rows.map Grid.ofRows
private theorem box30312_1_gram36_run0_eq : (box30312_1_gram34_right.bind (run row30312Orientation.signs 27 0x652121a6615265a1a16221a6a295a975615265a16571a761762121a672a5615265a16571a761762121a672a5615265a16571a7617621)) = box30312_1_gram36_run0 := by decide +kernel

private theorem box30312_1_gram36_run : box30312_1_gram34_right.bind (run row30312Orientation.signs 27 0x652121a6615265a1a16221a6a295a975615265a16571a761762121a672a5615265a16571a761762121a672a5615265a16571a7617621) = box30312_1_gram36_run0 :=
  box30312_1_gram36_run0_eq

def box30312_1_gram36 : Tree 12 := .close 27 0x652121a6615265a1a16221a6a295a975615265a16571a761762121a672a5615265a16571a761762121a672a5615265a16571a7617621
private theorem box30312_1_gram36_checked : box30312_1_gram36.checkToFrom row30312Orientation.signs (fun _ => false) box30312_1_gram34_right = true :=
  Tree.checkToFrom_close_eq box30312_1_gram36_run (by decide +kernel)

def box30312_1_gram34 : Tree 12 := .split 61 0x21a672a5615265a16571a761762121a672a561526571a761762121a672a5615265a16571a761762121a672a5615265a16571a761762121a672a5615265a16571a761762121a672a5615265a16571a761615265a16571615265a16571615265a1657121a6615265a16571615265a1657121a66172615276a165a1 5 11 (-109603744591010) box30312_1_gram35 box30312_1_gram36
private theorem box30312_1_gram34_checked : box30312_1_gram34.checkToFrom row30312Orientation.signs (fun _ => false) box30312_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box30312_1_gram34_run box30312_1_gram34_left_eq box30312_1_gram34_right_eq box30312_1_gram35_checked box30312_1_gram36_checked

def box30312_1_gram0 : Tree 12 := .split 4 0xa49898a4a4983270 1 6 (37694173948151) box30312_1_gram1 box30312_1_gram34
private theorem box30312_1_gram0_checked : box30312_1_gram0.checkToFrom row30312Orientation.signs (fun _ => false) box30312_1_start = true :=
  Tree.checkToFrom_split_eq box30312_1_gram0_run box30312_1_gram0_left_eq box30312_1_gram0_right_eq box30312_1_gram1_checked box30312_1_gram34_checked

def box30312_1 : CoherenceTree 12 := .box box30312_1_gram0

theorem box30312_1_checked : box30312_1.withAngles row30312Pattern row30312Orientation.signs row30312Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30312Pattern) (s := row30312Orientation.signs) (cuts := row30312Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box30312_1_gram0)
    box30312_1_start_eq box30312_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
