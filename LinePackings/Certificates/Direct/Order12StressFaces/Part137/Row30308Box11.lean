module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30308Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30308Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30308 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30308_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30308Pattern row30308Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box30308_11_start : Option (Grid 12) := box30308_11_startRows.map Grid.ofRows
private theorem box30308_11_start_eq : (some (angleStart row30308Pattern row30308Cuts (207851678114774, 208221114021707))) = box30308_11_start := by decide +kernel

private def box30308_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_11_start.bind (run row30308Orientation.signs 5 0xba76a27691a487536572))).map Grid.toRows)
private def box30308_11_gram0_run0 : Option (Grid 12) := box30308_11_gram0_run0Rows.map Grid.ofRows
private theorem box30308_11_gram0_run0_eq : (box30308_11_start.bind (run row30308Orientation.signs 5 0xba76a27691a487536572)) = box30308_11_gram0_run0 := by decide +kernel

private theorem box30308_11_gram0_run : box30308_11_start.bind (run row30308Orientation.signs 5 0xba76a27691a487536572) = box30308_11_gram0_run0 :=
  box30308_11_gram0_run0_eq

private def box30308_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_11_gram0_run0 0 0 7 11 (113624103092562) false).map Grid.toRows)
private def box30308_11_gram0_left : Option (Grid 12) := box30308_11_gram0_leftRows.map Grid.ofRows
private theorem box30308_11_gram0_left_eq : splitChild? row30308Orientation.signs box30308_11_gram0_run0 0 0 7 11 (113624103092562) false = box30308_11_gram0_left := by decide +kernel

private def box30308_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_11_gram0_run0 0 0 7 11 (113624103092562) true).map Grid.toRows)
private def box30308_11_gram0_right : Option (Grid 12) := box30308_11_gram0_rightRows.map Grid.ofRows
private theorem box30308_11_gram0_right_eq : splitChild? row30308Orientation.signs box30308_11_gram0_run0 0 0 7 11 (113624103092562) true = box30308_11_gram0_right := by decide +kernel

private theorem box30308_11_gram1_run : box30308_11_gram0_left.bind (run row30308Orientation.signs 0 0x0) = box30308_11_gram0_left :=
  run_from_zero row30308Orientation.signs 0 box30308_11_gram0_left

private def box30308_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_11_gram0_left 0 0 10 11 (117116582792476) false).map Grid.toRows)
private def box30308_11_gram1_left : Option (Grid 12) := box30308_11_gram1_leftRows.map Grid.ofRows
private theorem box30308_11_gram1_left_eq : splitChild? row30308Orientation.signs box30308_11_gram0_left 0 0 10 11 (117116582792476) false = box30308_11_gram1_left := by decide +kernel

private def box30308_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_11_gram0_left 0 0 10 11 (117116582792476) true).map Grid.toRows)
private def box30308_11_gram1_right : Option (Grid 12) := box30308_11_gram1_rightRows.map Grid.ofRows
private theorem box30308_11_gram1_right_eq : splitChild? row30308Orientation.signs box30308_11_gram0_left 0 0 10 11 (117116582792476) true = box30308_11_gram1_right := by decide +kernel

private def box30308_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_11_gram1_left.bind (run row30308Orientation.signs 3 0xb194b4a8b1a8))).map Grid.toRows)
private def box30308_11_gram2_run0 : Option (Grid 12) := box30308_11_gram2_run0Rows.map Grid.ofRows
private theorem box30308_11_gram2_run0_eq : (box30308_11_gram1_left.bind (run row30308Orientation.signs 3 0xb194b4a8b1a8)) = box30308_11_gram2_run0 := by decide +kernel

private theorem box30308_11_gram2_run : box30308_11_gram1_left.bind (run row30308Orientation.signs 3 0xb194b4a8b1a8) = box30308_11_gram2_run0 :=
  box30308_11_gram2_run0_eq

private def box30308_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_11_gram2_run0 0 0 7 11 (69560036748830) false).map Grid.toRows)
private def box30308_11_gram2_left : Option (Grid 12) := box30308_11_gram2_leftRows.map Grid.ofRows
private theorem box30308_11_gram2_left_eq : splitChild? row30308Orientation.signs box30308_11_gram2_run0 0 0 7 11 (69560036748830) false = box30308_11_gram2_left := by decide +kernel

private def box30308_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_11_gram2_run0 0 0 7 11 (69560036748830) true).map Grid.toRows)
private def box30308_11_gram2_right : Option (Grid 12) := box30308_11_gram2_rightRows.map Grid.ofRows
private theorem box30308_11_gram2_right_eq : splitChild? row30308Orientation.signs box30308_11_gram2_run0 0 0 7 11 (69560036748830) true = box30308_11_gram2_right := by decide +kernel

private def box30308_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_11_gram2_left.bind (run row30308Orientation.signs 1 0xb276))).map Grid.toRows)
private def box30308_11_gram3_run0 : Option (Grid 12) := box30308_11_gram3_run0Rows.map Grid.ofRows
private theorem box30308_11_gram3_run0_eq : (box30308_11_gram2_left.bind (run row30308Orientation.signs 1 0xb276)) = box30308_11_gram3_run0 := by decide +kernel

private theorem box30308_11_gram3_run : box30308_11_gram2_left.bind (run row30308Orientation.signs 1 0xb276) = box30308_11_gram3_run0 :=
  box30308_11_gram3_run0_eq

private def box30308_11_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_11_gram3_run0 0 0 10 11 (73370335857619) false).map Grid.toRows)
private def box30308_11_gram3_left : Option (Grid 12) := box30308_11_gram3_leftRows.map Grid.ofRows
private theorem box30308_11_gram3_left_eq : splitChild? row30308Orientation.signs box30308_11_gram3_run0 0 0 10 11 (73370335857619) false = box30308_11_gram3_left := by decide +kernel

private def box30308_11_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_11_gram3_run0 0 0 10 11 (73370335857619) true).map Grid.toRows)
private def box30308_11_gram3_right : Option (Grid 12) := box30308_11_gram3_rightRows.map Grid.ofRows
private theorem box30308_11_gram3_right_eq : splitChild? row30308Orientation.signs box30308_11_gram3_run0 0 0 10 11 (73370335857619) true = box30308_11_gram3_right := by decide +kernel

private def box30308_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_11_gram3_left.bind (run row30308Orientation.signs 4 0x43ba43b9b4a9a3b7))).map Grid.toRows)
private def box30308_11_gram4_run0 : Option (Grid 12) := box30308_11_gram4_run0Rows.map Grid.ofRows
private theorem box30308_11_gram4_run0_eq : (box30308_11_gram3_left.bind (run row30308Orientation.signs 4 0x43ba43b9b4a9a3b7)) = box30308_11_gram4_run0 := by decide +kernel

private theorem box30308_11_gram4_run : box30308_11_gram3_left.bind (run row30308Orientation.signs 4 0x43ba43b9b4a9a3b7) = box30308_11_gram4_run0 :=
  box30308_11_gram4_run0_eq

def box30308_11_gram4 : Tree 12 := .close 4 0x43ba43b9b4a9a3b7
private theorem box30308_11_gram4_checked : box30308_11_gram4.checkToFrom row30308Orientation.signs (fun _ => false) box30308_11_gram3_left = true :=
  Tree.checkToFrom_close_eq box30308_11_gram4_run (by decide +kernel)

private theorem box30308_11_gram5_run : box30308_11_gram3_right.bind (run row30308Orientation.signs 0 0x0) = box30308_11_gram3_right :=
  run_from_zero row30308Orientation.signs 0 box30308_11_gram3_right

private def box30308_11_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_11_gram3_right 0 0 7 11 (47528003576964) false).map Grid.toRows)
private def box30308_11_gram5_left : Option (Grid 12) := box30308_11_gram5_leftRows.map Grid.ofRows
private theorem box30308_11_gram5_left_eq : splitChild? row30308Orientation.signs box30308_11_gram3_right 0 0 7 11 (47528003576964) false = box30308_11_gram5_left := by decide +kernel

private def box30308_11_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_11_gram3_right 0 0 7 11 (47528003576964) true).map Grid.toRows)
private def box30308_11_gram5_right : Option (Grid 12) := box30308_11_gram5_rightRows.map Grid.ofRows
private theorem box30308_11_gram5_right_eq : splitChild? row30308Orientation.signs box30308_11_gram3_right 0 0 7 11 (47528003576964) true = box30308_11_gram5_right := by decide +kernel

private def box30308_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_11_gram5_left.bind (run row30308Orientation.signs 10 0xb13221303120321031ba21baa3b7a2b732b7b276))).map Grid.toRows)
private def box30308_11_gram6_run0 : Option (Grid 12) := box30308_11_gram6_run0Rows.map Grid.ofRows
private theorem box30308_11_gram6_run0_eq : (box30308_11_gram5_left.bind (run row30308Orientation.signs 10 0xb13221303120321031ba21baa3b7a2b732b7b276)) = box30308_11_gram6_run0 := by decide +kernel

private theorem box30308_11_gram6_run : box30308_11_gram5_left.bind (run row30308Orientation.signs 10 0xb13221303120321031ba21baa3b7a2b732b7b276) = box30308_11_gram6_run0 :=
  box30308_11_gram6_run0_eq

def box30308_11_gram6 : Tree 12 := .close 10 0xb13221303120321031ba21baa3b7a2b732b7b276
private theorem box30308_11_gram6_checked : box30308_11_gram6.checkToFrom row30308Orientation.signs (fun _ => false) box30308_11_gram5_left = true :=
  Tree.checkToFrom_close_eq box30308_11_gram6_run (by decide +kernel)

private def box30308_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_11_gram5_right.bind (run row30308Orientation.signs 9 0x32b5b597b573957353a7a397a3b793b7a2b7))).map Grid.toRows)
private def box30308_11_gram7_run0 : Option (Grid 12) := box30308_11_gram7_run0Rows.map Grid.ofRows
private theorem box30308_11_gram7_run0_eq : (box30308_11_gram5_right.bind (run row30308Orientation.signs 9 0x32b5b597b573957353a7a397a3b793b7a2b7)) = box30308_11_gram7_run0 := by decide +kernel

private theorem box30308_11_gram7_run : box30308_11_gram5_right.bind (run row30308Orientation.signs 9 0x32b5b597b573957353a7a397a3b793b7a2b7) = box30308_11_gram7_run0 :=
  box30308_11_gram7_run0_eq

private def box30308_11_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_11_gram7_run0 0 0 10 11 (95243459325047) false).map Grid.toRows)
private def box30308_11_gram7_left : Option (Grid 12) := box30308_11_gram7_leftRows.map Grid.ofRows
private theorem box30308_11_gram7_left_eq : splitChild? row30308Orientation.signs box30308_11_gram7_run0 0 0 10 11 (95243459325047) false = box30308_11_gram7_left := by decide +kernel

private def box30308_11_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_11_gram7_run0 0 0 10 11 (95243459325047) true).map Grid.toRows)
private def box30308_11_gram7_right : Option (Grid 12) := box30308_11_gram7_rightRows.map Grid.ofRows
private theorem box30308_11_gram7_right_eq : splitChild? row30308Orientation.signs box30308_11_gram7_run0 0 0 10 11 (95243459325047) true = box30308_11_gram7_right := by decide +kernel

private def box30308_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_11_gram7_left.bind (run row30308Orientation.signs 1 0xb5a7))).map Grid.toRows)
private def box30308_11_gram8_run0 : Option (Grid 12) := box30308_11_gram8_run0Rows.map Grid.ofRows
private theorem box30308_11_gram8_run0_eq : (box30308_11_gram7_left.bind (run row30308Orientation.signs 1 0xb5a7)) = box30308_11_gram8_run0 := by decide +kernel

private theorem box30308_11_gram8_run : box30308_11_gram7_left.bind (run row30308Orientation.signs 1 0xb5a7) = box30308_11_gram8_run0 :=
  box30308_11_gram8_run0_eq

def box30308_11_gram8 : Tree 12 := .close 1 0xb5a7
private theorem box30308_11_gram8_checked : box30308_11_gram8.checkToFrom row30308Orientation.signs (fun _ => false) box30308_11_gram7_left = true :=
  Tree.checkToFrom_close_eq box30308_11_gram8_run (by decide +kernel)

private def box30308_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_11_gram7_right.bind (run row30308Orientation.signs 18 0x3120321021b7b1a731a7b197b276a3b572b532b571b5b1a5312076ba21bab3a8b5a7b2a6))).map Grid.toRows)
private def box30308_11_gram9_run0 : Option (Grid 12) := box30308_11_gram9_run0Rows.map Grid.ofRows
private theorem box30308_11_gram9_run0_eq : (box30308_11_gram7_right.bind (run row30308Orientation.signs 18 0x3120321021b7b1a731a7b197b276a3b572b532b571b5b1a5312076ba21bab3a8b5a7b2a6)) = box30308_11_gram9_run0 := by decide +kernel

private theorem box30308_11_gram9_run : box30308_11_gram7_right.bind (run row30308Orientation.signs 18 0x3120321021b7b1a731a7b197b276a3b572b532b571b5b1a5312076ba21bab3a8b5a7b2a6) = box30308_11_gram9_run0 :=
  box30308_11_gram9_run0_eq

def box30308_11_gram9 : Tree 12 := .close 18 0x3120321021b7b1a731a7b197b276a3b572b532b571b5b1a5312076ba21bab3a8b5a7b2a6
private theorem box30308_11_gram9_checked : box30308_11_gram9.checkToFrom row30308Orientation.signs (fun _ => false) box30308_11_gram7_right = true :=
  Tree.checkToFrom_close_eq box30308_11_gram9_run (by decide +kernel)

def box30308_11_gram7 : Tree 12 := .split 9 0x32b5b597b573957353a7a397a3b793b7a2b7 10 11 (95243459325047) box30308_11_gram8 box30308_11_gram9
private theorem box30308_11_gram7_checked : box30308_11_gram7.checkToFrom row30308Orientation.signs (fun _ => false) box30308_11_gram5_right = true :=
  Tree.checkToFrom_split_eq box30308_11_gram7_run box30308_11_gram7_left_eq box30308_11_gram7_right_eq box30308_11_gram8_checked box30308_11_gram9_checked

def box30308_11_gram5 : Tree 12 := .split 0 0x0 7 11 (47528003576964) box30308_11_gram6 box30308_11_gram7
private theorem box30308_11_gram5_checked : box30308_11_gram5.checkToFrom row30308Orientation.signs (fun _ => false) box30308_11_gram3_right = true :=
  Tree.checkToFrom_split_eq box30308_11_gram5_run box30308_11_gram5_left_eq box30308_11_gram5_right_eq box30308_11_gram6_checked box30308_11_gram7_checked

def box30308_11_gram3 : Tree 12 := .split 1 0xb276 10 11 (73370335857619) box30308_11_gram4 box30308_11_gram5
private theorem box30308_11_gram3_checked : box30308_11_gram3.checkToFrom row30308Orientation.signs (fun _ => false) box30308_11_gram2_left = true :=
  Tree.checkToFrom_split_eq box30308_11_gram3_run box30308_11_gram3_left_eq box30308_11_gram3_right_eq box30308_11_gram4_checked box30308_11_gram5_checked

private def box30308_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_11_gram2_right.bind (run row30308Orientation.signs 4 0xa397957393b7b573))).map Grid.toRows)
private def box30308_11_gram10_run0 : Option (Grid 12) := box30308_11_gram10_run0Rows.map Grid.ofRows
private theorem box30308_11_gram10_run0_eq : (box30308_11_gram2_right.bind (run row30308Orientation.signs 4 0xa397957393b7b573)) = box30308_11_gram10_run0 := by decide +kernel

private theorem box30308_11_gram10_run : box30308_11_gram2_right.bind (run row30308Orientation.signs 4 0xa397957393b7b573) = box30308_11_gram10_run0 :=
  box30308_11_gram10_run0_eq

private def box30308_11_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_11_gram10_run0 0 0 10 11 (73370335857619) false).map Grid.toRows)
private def box30308_11_gram10_left : Option (Grid 12) := box30308_11_gram10_leftRows.map Grid.ofRows
private theorem box30308_11_gram10_left_eq : splitChild? row30308Orientation.signs box30308_11_gram10_run0 0 0 10 11 (73370335857619) false = box30308_11_gram10_left := by decide +kernel

private def box30308_11_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_11_gram10_run0 0 0 10 11 (73370335857619) true).map Grid.toRows)
private def box30308_11_gram10_right : Option (Grid 12) := box30308_11_gram10_rightRows.map Grid.ofRows
private theorem box30308_11_gram10_right_eq : splitChild? row30308Orientation.signs box30308_11_gram10_run0 0 0 10 11 (73370335857619) true = box30308_11_gram10_right := by decide +kernel

private def box30308_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_11_gram10_left.bind (run row30308Orientation.signs 6 0xba4343baa4b943b9b4a9b4a8))).map Grid.toRows)
private def box30308_11_gram11_run0 : Option (Grid 12) := box30308_11_gram11_run0Rows.map Grid.ofRows
private theorem box30308_11_gram11_run0_eq : (box30308_11_gram10_left.bind (run row30308Orientation.signs 6 0xba4343baa4b943b9b4a9b4a8)) = box30308_11_gram11_run0 := by decide +kernel

private theorem box30308_11_gram11_run : box30308_11_gram10_left.bind (run row30308Orientation.signs 6 0xba4343baa4b943b9b4a9b4a8) = box30308_11_gram11_run0 :=
  box30308_11_gram11_run0_eq

def box30308_11_gram11 : Tree 12 := .close 6 0xba4343baa4b943b9b4a9b4a8
private theorem box30308_11_gram11_checked : box30308_11_gram11.checkToFrom row30308Orientation.signs (fun _ => false) box30308_11_gram10_left = true :=
  Tree.checkToFrom_close_eq box30308_11_gram11_run (by decide +kernel)

private def box30308_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_11_gram10_right.bind (run row30308Orientation.signs 2 0x63a886ba))).map Grid.toRows)
private def box30308_11_gram12_run0 : Option (Grid 12) := box30308_11_gram12_run0Rows.map Grid.ofRows
private theorem box30308_11_gram12_run0_eq : (box30308_11_gram10_right.bind (run row30308Orientation.signs 2 0x63a886ba)) = box30308_11_gram12_run0 := by decide +kernel

private theorem box30308_11_gram12_run : box30308_11_gram10_right.bind (run row30308Orientation.signs 2 0x63a886ba) = box30308_11_gram12_run0 :=
  box30308_11_gram12_run0_eq

private def box30308_11_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_11_gram12_run0 0 0 7 11 (91592069920696) false).map Grid.toRows)
private def box30308_11_gram12_left : Option (Grid 12) := box30308_11_gram12_leftRows.map Grid.ofRows
private theorem box30308_11_gram12_left_eq : splitChild? row30308Orientation.signs box30308_11_gram12_run0 0 0 7 11 (91592069920696) false = box30308_11_gram12_left := by decide +kernel

private def box30308_11_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_11_gram12_run0 0 0 7 11 (91592069920696) true).map Grid.toRows)
private def box30308_11_gram12_right : Option (Grid 12) := box30308_11_gram12_rightRows.map Grid.ofRows
private theorem box30308_11_gram12_right_eq : splitChild? row30308Orientation.signs box30308_11_gram12_run0 0 0 7 11 (91592069920696) true = box30308_11_gram12_right := by decide +kernel

private def box30308_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_11_gram12_left.bind (run row30308Orientation.signs 9 0x74b9b59742979276957396b793b763b7b276))).map Grid.toRows)
private def box30308_11_gram13_run0 : Option (Grid 12) := box30308_11_gram13_run0Rows.map Grid.ofRows
private theorem box30308_11_gram13_run0_eq : (box30308_11_gram12_left.bind (run row30308Orientation.signs 9 0x74b9b59742979276957396b793b763b7b276)) = box30308_11_gram13_run0 := by decide +kernel

private theorem box30308_11_gram13_run : box30308_11_gram12_left.bind (run row30308Orientation.signs 9 0x74b9b59742979276957396b793b763b7b276) = box30308_11_gram13_run0 :=
  box30308_11_gram13_run0_eq

private def box30308_11_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_11_gram13_run0 0 0 10 11 (95243459325047) false).map Grid.toRows)
private def box30308_11_gram13_left : Option (Grid 12) := box30308_11_gram13_leftRows.map Grid.ofRows
private theorem box30308_11_gram13_left_eq : splitChild? row30308Orientation.signs box30308_11_gram13_run0 0 0 10 11 (95243459325047) false = box30308_11_gram13_left := by decide +kernel

private def box30308_11_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_11_gram13_run0 0 0 10 11 (95243459325047) true).map Grid.toRows)
private def box30308_11_gram13_right : Option (Grid 12) := box30308_11_gram13_rightRows.map Grid.ofRows
private theorem box30308_11_gram13_right_eq : splitChild? row30308Orientation.signs box30308_11_gram13_run0 0 0 10 11 (95243459325047) true = box30308_11_gram13_right := by decide +kernel

private def box30308_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_11_gram13_left.bind (run row30308Orientation.signs 3 0x75b995b7b5a7))).map Grid.toRows)
private def box30308_11_gram14_run0 : Option (Grid 12) := box30308_11_gram14_run0Rows.map Grid.ofRows
private theorem box30308_11_gram14_run0_eq : (box30308_11_gram13_left.bind (run row30308Orientation.signs 3 0x75b995b7b5a7)) = box30308_11_gram14_run0 := by decide +kernel

private theorem box30308_11_gram14_run : box30308_11_gram13_left.bind (run row30308Orientation.signs 3 0x75b995b7b5a7) = box30308_11_gram14_run0 :=
  box30308_11_gram14_run0_eq

def box30308_11_gram14 : Tree 12 := .close 3 0x75b995b7b5a7
private theorem box30308_11_gram14_checked : box30308_11_gram14.checkToFrom row30308Orientation.signs (fun _ => false) box30308_11_gram13_left = true :=
  Tree.checkToFrom_close_eq box30308_11_gram14_run (by decide +kernel)

private def box30308_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_11_gram13_right.bind (run row30308Orientation.signs 12 0x6197719595b79573615265ba93b7b5a665b321bab3a8a3b7))).map Grid.toRows)
private def box30308_11_gram15_run0 : Option (Grid 12) := box30308_11_gram15_run0Rows.map Grid.ofRows
private theorem box30308_11_gram15_run0_eq : (box30308_11_gram13_right.bind (run row30308Orientation.signs 12 0x6197719595b79573615265ba93b7b5a665b321bab3a8a3b7)) = box30308_11_gram15_run0 := by decide +kernel

private theorem box30308_11_gram15_run : box30308_11_gram13_right.bind (run row30308Orientation.signs 12 0x6197719595b79573615265ba93b7b5a665b321bab3a8a3b7) = box30308_11_gram15_run0 :=
  box30308_11_gram15_run0_eq

private def box30308_11_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_11_gram15_run0 0 0 7 11 (80576053334763) false).map Grid.toRows)
private def box30308_11_gram15_left : Option (Grid 12) := box30308_11_gram15_leftRows.map Grid.ofRows
private theorem box30308_11_gram15_left_eq : splitChild? row30308Orientation.signs box30308_11_gram15_run0 0 0 7 11 (80576053334763) false = box30308_11_gram15_left := by decide +kernel

private def box30308_11_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_11_gram15_run0 0 0 7 11 (80576053334763) true).map Grid.toRows)
private def box30308_11_gram15_right : Option (Grid 12) := box30308_11_gram15_rightRows.map Grid.ofRows
private theorem box30308_11_gram15_right_eq : splitChild? row30308Orientation.signs box30308_11_gram15_run0 0 0 7 11 (80576053334763) true = box30308_11_gram15_right := by decide +kernel

private def box30308_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_11_gram15_left.bind (run row30308Orientation.signs 16 0x217672b571b561b521b5b1a5b1a4b194b472425165ba21ba54b7b5a7b597b276))).map Grid.toRows)
private def box30308_11_gram16_run0 : Option (Grid 12) := box30308_11_gram16_run0Rows.map Grid.ofRows
private theorem box30308_11_gram16_run0_eq : (box30308_11_gram15_left.bind (run row30308Orientation.signs 16 0x217672b571b561b521b5b1a5b1a4b194b472425165ba21ba54b7b5a7b597b276)) = box30308_11_gram16_run0 := by decide +kernel

private theorem box30308_11_gram16_run : box30308_11_gram15_left.bind (run row30308Orientation.signs 16 0x217672b571b561b521b5b1a5b1a4b194b472425165ba21ba54b7b5a7b597b276) = box30308_11_gram16_run0 :=
  box30308_11_gram16_run0_eq

def box30308_11_gram16 : Tree 12 := .close 16 0x217672b571b561b521b5b1a5b1a4b194b472425165ba21ba54b7b5a7b597b276
private theorem box30308_11_gram16_checked : box30308_11_gram16.checkToFrom row30308Orientation.signs (fun _ => false) box30308_11_gram15_left = true :=
  Tree.checkToFrom_close_eq box30308_11_gram16_run (by decide +kernel)

private def box30308_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_11_gram15_right.bind (run row30308Orientation.signs 24 0xb32121303120321031ba21bab3a831b7b1979176a2b532b5b1a57195a3759175b573b3a896b795b7a3b753b7b597b573))).map Grid.toRows)
private def box30308_11_gram17_run0 : Option (Grid 12) := box30308_11_gram17_run0Rows.map Grid.ofRows
private theorem box30308_11_gram17_run0_eq : (box30308_11_gram15_right.bind (run row30308Orientation.signs 24 0xb32121303120321031ba21bab3a831b7b1979176a2b532b5b1a57195a3759175b573b3a896b795b7a3b753b7b597b573)) = box30308_11_gram17_run0 := by decide +kernel

private theorem box30308_11_gram17_run : box30308_11_gram15_right.bind (run row30308Orientation.signs 24 0xb32121303120321031ba21bab3a831b7b1979176a2b532b5b1a57195a3759175b573b3a896b795b7a3b753b7b597b573) = box30308_11_gram17_run0 :=
  box30308_11_gram17_run0_eq

def box30308_11_gram17 : Tree 12 := .close 24 0xb32121303120321031ba21bab3a831b7b1979176a2b532b5b1a57195a3759175b573b3a896b795b7a3b753b7b597b573
private theorem box30308_11_gram17_checked : box30308_11_gram17.checkToFrom row30308Orientation.signs (fun _ => false) box30308_11_gram15_right = true :=
  Tree.checkToFrom_close_eq box30308_11_gram17_run (by decide +kernel)

def box30308_11_gram15 : Tree 12 := .split 12 0x6197719595b79573615265ba93b7b5a665b321bab3a8a3b7 7 11 (80576053334763) box30308_11_gram16 box30308_11_gram17
private theorem box30308_11_gram15_checked : box30308_11_gram15.checkToFrom row30308Orientation.signs (fun _ => false) box30308_11_gram13_right = true :=
  Tree.checkToFrom_split_eq box30308_11_gram15_run box30308_11_gram15_left_eq box30308_11_gram15_right_eq box30308_11_gram16_checked box30308_11_gram17_checked

def box30308_11_gram13 : Tree 12 := .split 9 0x74b9b59742979276957396b793b763b7b276 10 11 (95243459325047) box30308_11_gram14 box30308_11_gram15
private theorem box30308_11_gram13_checked : box30308_11_gram13.checkToFrom row30308Orientation.signs (fun _ => false) box30308_11_gram12_left = true :=
  Tree.checkToFrom_split_eq box30308_11_gram13_run box30308_11_gram13_left_eq box30308_11_gram13_right_eq box30308_11_gram14_checked box30308_11_gram15_checked

private def box30308_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_11_gram12_right.bind (run row30308Orientation.signs 23 0x76424271425164a964b854a742972197927671b5b1a5b1a4b1947194917496b3b57374b993b763b7b597b397b487))).map Grid.toRows)
private def box30308_11_gram18_run0 : Option (Grid 12) := box30308_11_gram18_run0Rows.map Grid.ofRows
private theorem box30308_11_gram18_run0_eq : (box30308_11_gram12_right.bind (run row30308Orientation.signs 23 0x76424271425164a964b854a742972197927671b5b1a5b1a4b1947194917496b3b57374b993b763b7b597b397b487)) = box30308_11_gram18_run0 := by decide +kernel

private theorem box30308_11_gram18_run : box30308_11_gram12_right.bind (run row30308Orientation.signs 23 0x76424271425164a964b854a742972197927671b5b1a5b1a4b1947194917496b3b57374b993b763b7b597b397b487) = box30308_11_gram18_run0 :=
  box30308_11_gram18_run0_eq

def box30308_11_gram18 : Tree 12 := .close 23 0x76424271425164a964b854a742972197927671b5b1a5b1a4b1947194917496b3b57374b993b763b7b597b397b487
private theorem box30308_11_gram18_checked : box30308_11_gram18.checkToFrom row30308Orientation.signs (fun _ => false) box30308_11_gram12_right = true :=
  Tree.checkToFrom_close_eq box30308_11_gram18_run (by decide +kernel)

def box30308_11_gram12 : Tree 12 := .split 2 0x63a886ba 7 11 (91592069920696) box30308_11_gram13 box30308_11_gram18
private theorem box30308_11_gram12_checked : box30308_11_gram12.checkToFrom row30308Orientation.signs (fun _ => false) box30308_11_gram10_right = true :=
  Tree.checkToFrom_split_eq box30308_11_gram12_run box30308_11_gram12_left_eq box30308_11_gram12_right_eq box30308_11_gram13_checked box30308_11_gram18_checked

def box30308_11_gram10 : Tree 12 := .split 4 0xa397957393b7b573 10 11 (73370335857619) box30308_11_gram11 box30308_11_gram12
private theorem box30308_11_gram10_checked : box30308_11_gram10.checkToFrom row30308Orientation.signs (fun _ => false) box30308_11_gram2_right = true :=
  Tree.checkToFrom_split_eq box30308_11_gram10_run box30308_11_gram10_left_eq box30308_11_gram10_right_eq box30308_11_gram11_checked box30308_11_gram12_checked

def box30308_11_gram2 : Tree 12 := .split 3 0xb194b4a8b1a8 7 11 (69560036748830) box30308_11_gram3 box30308_11_gram10
private theorem box30308_11_gram2_checked : box30308_11_gram2.checkToFrom row30308Orientation.signs (fun _ => false) box30308_11_gram1_left = true :=
  Tree.checkToFrom_split_eq box30308_11_gram2_run box30308_11_gram2_left_eq box30308_11_gram2_right_eq box30308_11_gram3_checked box30308_11_gram10_checked

private def box30308_11_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_11_gram1_right.bind (run row30308Orientation.signs 2 0xb4a9a2b6))).map Grid.toRows)
private def box30308_11_gram19_run0 : Option (Grid 12) := box30308_11_gram19_run0Rows.map Grid.ofRows
private theorem box30308_11_gram19_run0_eq : (box30308_11_gram1_right.bind (run row30308Orientation.signs 2 0xb4a9a2b6)) = box30308_11_gram19_run0 := by decide +kernel

private theorem box30308_11_gram19_run : box30308_11_gram1_right.bind (run row30308Orientation.signs 2 0xb4a9a2b6) = box30308_11_gram19_run0 :=
  box30308_11_gram19_run0_eq

private def box30308_11_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_11_gram19_run0 0 0 7 11 (69560036748830) false).map Grid.toRows)
private def box30308_11_gram19_left : Option (Grid 12) := box30308_11_gram19_leftRows.map Grid.ofRows
private theorem box30308_11_gram19_left_eq : splitChild? row30308Orientation.signs box30308_11_gram19_run0 0 0 7 11 (69560036748830) false = box30308_11_gram19_left := by decide +kernel

private def box30308_11_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_11_gram19_run0 0 0 7 11 (69560036748830) true).map Grid.toRows)
private def box30308_11_gram19_right : Option (Grid 12) := box30308_11_gram19_rightRows.map Grid.ofRows
private theorem box30308_11_gram19_right_eq : splitChild? row30308Orientation.signs box30308_11_gram19_run0 0 0 7 11 (69560036748830) true = box30308_11_gram19_right := by decide +kernel

private def box30308_11_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_11_gram19_left.bind (run row30308Orientation.signs 1 0xb276))).map Grid.toRows)
private def box30308_11_gram20_run0 : Option (Grid 12) := box30308_11_gram20_run0Rows.map Grid.ofRows
private theorem box30308_11_gram20_run0_eq : (box30308_11_gram19_left.bind (run row30308Orientation.signs 1 0xb276)) = box30308_11_gram20_run0 := by decide +kernel

private theorem box30308_11_gram20_run : box30308_11_gram19_left.bind (run row30308Orientation.signs 1 0xb276) = box30308_11_gram20_run0 :=
  box30308_11_gram20_run0_eq

private def box30308_11_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_11_gram20_run0 0 0 10 11 (160862829727333) false).map Grid.toRows)
private def box30308_11_gram20_left : Option (Grid 12) := box30308_11_gram20_leftRows.map Grid.ofRows
private theorem box30308_11_gram20_left_eq : splitChild? row30308Orientation.signs box30308_11_gram20_run0 0 0 10 11 (160862829727333) false = box30308_11_gram20_left := by decide +kernel

private def box30308_11_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_11_gram20_run0 0 0 10 11 (160862829727333) true).map Grid.toRows)
private def box30308_11_gram20_right : Option (Grid 12) := box30308_11_gram20_rightRows.map Grid.ofRows
private theorem box30308_11_gram20_right_eq : splitChild? row30308Orientation.signs box30308_11_gram20_run0 0 0 10 11 (160862829727333) true = box30308_11_gram20_right := by decide +kernel

private def box30308_11_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_11_gram20_left.bind (run row30308Orientation.signs 3 0xb19491a4a4b8))).map Grid.toRows)
private def box30308_11_gram21_run0 : Option (Grid 12) := box30308_11_gram21_run0Rows.map Grid.ofRows
private theorem box30308_11_gram21_run0_eq : (box30308_11_gram20_left.bind (run row30308Orientation.signs 3 0xb19491a4a4b8)) = box30308_11_gram21_run0 := by decide +kernel

private theorem box30308_11_gram21_run : box30308_11_gram20_left.bind (run row30308Orientation.signs 3 0xb19491a4a4b8) = box30308_11_gram21_run0 :=
  box30308_11_gram21_run0_eq

private def box30308_11_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_11_gram21_run0 0 0 7 11 (47528003576964) false).map Grid.toRows)
private def box30308_11_gram21_left : Option (Grid 12) := box30308_11_gram21_leftRows.map Grid.ofRows
private theorem box30308_11_gram21_left_eq : splitChild? row30308Orientation.signs box30308_11_gram21_run0 0 0 7 11 (47528003576964) false = box30308_11_gram21_left := by decide +kernel

private def box30308_11_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_11_gram21_run0 0 0 7 11 (47528003576964) true).map Grid.toRows)
private def box30308_11_gram21_right : Option (Grid 12) := box30308_11_gram21_rightRows.map Grid.ofRows
private theorem box30308_11_gram21_right_eq : splitChild? row30308Orientation.signs box30308_11_gram21_run0 0 0 7 11 (47528003576964) true = box30308_11_gram21_right := by decide +kernel

private def box30308_11_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_11_gram21_left.bind (run row30308Orientation.signs 8 0x6032327063b732b7b3a896b7a3b7b276))).map Grid.toRows)
private def box30308_11_gram22_run0 : Option (Grid 12) := box30308_11_gram22_run0Rows.map Grid.ofRows
private theorem box30308_11_gram22_run0_eq : (box30308_11_gram21_left.bind (run row30308Orientation.signs 8 0x6032327063b732b7b3a896b7a3b7b276)) = box30308_11_gram22_run0 := by decide +kernel

private theorem box30308_11_gram22_run : box30308_11_gram21_left.bind (run row30308Orientation.signs 8 0x6032327063b732b7b3a896b7a3b7b276) = box30308_11_gram22_run0 :=
  box30308_11_gram22_run0_eq

private def box30308_11_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_11_gram22_run0 0 0 10 11 (138989706259904) false).map Grid.toRows)
private def box30308_11_gram22_left : Option (Grid 12) := box30308_11_gram22_leftRows.map Grid.ofRows
private theorem box30308_11_gram22_left_eq : splitChild? row30308Orientation.signs box30308_11_gram22_run0 0 0 10 11 (138989706259904) false = box30308_11_gram22_left := by decide +kernel

private def box30308_11_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_11_gram22_run0 0 0 10 11 (138989706259904) true).map Grid.toRows)
private def box30308_11_gram22_right : Option (Grid 12) := box30308_11_gram22_rightRows.map Grid.ofRows
private theorem box30308_11_gram22_right_eq : splitChild? row30308Orientation.signs box30308_11_gram22_run0 0 0 10 11 (138989706259904) true = box30308_11_gram22_right := by decide +kernel

private def box30308_11_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_11_gram22_left.bind (run row30308Orientation.signs 13 0x3120321021b731a771b5b1a571b2213031bab1a8a3b7b5a7b5a6))).map Grid.toRows)
private def box30308_11_gram23_run0 : Option (Grid 12) := box30308_11_gram23_run0Rows.map Grid.ofRows
private theorem box30308_11_gram23_run0_eq : (box30308_11_gram22_left.bind (run row30308Orientation.signs 13 0x3120321021b731a771b5b1a571b2213031bab1a8a3b7b5a7b5a6)) = box30308_11_gram23_run0 := by decide +kernel

private theorem box30308_11_gram23_run : box30308_11_gram22_left.bind (run row30308Orientation.signs 13 0x3120321021b731a771b5b1a571b2213031bab1a8a3b7b5a7b5a6) = box30308_11_gram23_run0 :=
  box30308_11_gram23_run0_eq

def box30308_11_gram23 : Tree 12 := .close 13 0x3120321021b731a771b5b1a571b2213031bab1a8a3b7b5a7b5a6
private theorem box30308_11_gram23_checked : box30308_11_gram23.checkToFrom row30308Orientation.signs (fun _ => false) box30308_11_gram22_left = true :=
  Tree.checkToFrom_close_eq box30308_11_gram23_run (by decide +kernel)

private def box30308_11_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_11_gram22_right.bind (run row30308Orientation.signs 32 0x9163615331b26172639196313270312091a4b19421b370b3b06361526032b1203120a4b865b793b763b732b7b5a691a465b321b3b073b063312021bab4a9b1a9a4b8b3a8a3b7b5a7a2b6b5a6))).map Grid.toRows)
private def box30308_11_gram24_run0 : Option (Grid 12) := box30308_11_gram24_run0Rows.map Grid.ofRows
private theorem box30308_11_gram24_run0_eq : (box30308_11_gram22_right.bind (run row30308Orientation.signs 32 0x9163615331b26172639196313270312091a4b19421b370b3b06361526032b1203120a4b865b793b763b732b7b5a691a465b321b3b073b063312021bab4a9b1a9a4b8b3a8a3b7b5a7a2b6b5a6)) = box30308_11_gram24_run0 := by decide +kernel

private def box30308_11_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_11_gram24_run0.bind (run row30308Orientation.signs 6 0x9163615331b2617263919631))).map Grid.toRows)
private def box30308_11_gram24_run32 : Option (Grid 12) := box30308_11_gram24_run32Rows.map Grid.ofRows
private theorem box30308_11_gram24_run32_eq : (box30308_11_gram24_run0.bind (run row30308Orientation.signs 6 0x9163615331b2617263919631)) = box30308_11_gram24_run32 := by decide +kernel

private theorem box30308_11_gram24_run : box30308_11_gram22_right.bind (run row30308Orientation.signs 38 0x9163615331b26172639196313270312091a4b19421b370b3b06361526032b1203120a4b865b793b763b732b7b5a691a465b321b3b073b063312021bab4a9b1a9a4b8b3a8a3b7b5a7a2b6b5a6) = box30308_11_gram24_run32 :=
  run_from_eq row30308Orientation.signs 32 6 0x9163615331b26172639196313270312091a4b19421b370b3b06361526032b1203120a4b865b793b763b732b7b5a691a465b321b3b073b063312021bab4a9b1a9a4b8b3a8a3b7b5a7a2b6b5a6 box30308_11_gram24_run0_eq (box30308_11_gram24_run32_eq)

def box30308_11_gram24 : Tree 12 := .close 38 0x9163615331b26172639196313270312091a4b19421b370b3b06361526032b1203120a4b865b793b763b732b7b5a691a465b321b3b073b063312021bab4a9b1a9a4b8b3a8a3b7b5a7a2b6b5a6
private theorem box30308_11_gram24_checked : box30308_11_gram24.checkToFrom row30308Orientation.signs (fun _ => false) box30308_11_gram22_right = true :=
  Tree.checkToFrom_close_eq box30308_11_gram24_run (by decide +kernel)

def box30308_11_gram22 : Tree 12 := .split 8 0x6032327063b732b7b3a896b7a3b7b276 10 11 (138989706259904) box30308_11_gram23 box30308_11_gram24
private theorem box30308_11_gram22_checked : box30308_11_gram22.checkToFrom row30308Orientation.signs (fun _ => false) box30308_11_gram21_left = true :=
  Tree.checkToFrom_split_eq box30308_11_gram22_run box30308_11_gram22_left_eq box30308_11_gram22_right_eq box30308_11_gram23_checked box30308_11_gram24_checked

private def box30308_11_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_11_gram21_right.bind (run row30308Orientation.signs 14 0x327065b3957393b763b7b5979276b573957331a9b3a896b7a3b793b7))).map Grid.toRows)
private def box30308_11_gram25_run0 : Option (Grid 12) := box30308_11_gram25_run0Rows.map Grid.ofRows
private theorem box30308_11_gram25_run0_eq : (box30308_11_gram21_right.bind (run row30308Orientation.signs 14 0x327065b3957393b763b7b5979276b573957331a9b3a896b7a3b793b7)) = box30308_11_gram25_run0 := by decide +kernel

private theorem box30308_11_gram25_run : box30308_11_gram21_right.bind (run row30308Orientation.signs 14 0x327065b3957393b763b7b5979276b573957331a9b3a896b7a3b793b7) = box30308_11_gram25_run0 :=
  box30308_11_gram25_run0_eq

private def box30308_11_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_11_gram25_run0 0 0 10 11 (138989706259904) false).map Grid.toRows)
private def box30308_11_gram25_left : Option (Grid 12) := box30308_11_gram25_leftRows.map Grid.ofRows
private theorem box30308_11_gram25_left_eq : splitChild? row30308Orientation.signs box30308_11_gram25_run0 0 0 10 11 (138989706259904) false = box30308_11_gram25_left := by decide +kernel

private def box30308_11_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_11_gram25_run0 0 0 10 11 (138989706259904) true).map Grid.toRows)
private def box30308_11_gram25_right : Option (Grid 12) := box30308_11_gram25_rightRows.map Grid.ofRows
private theorem box30308_11_gram25_right_eq : splitChild? row30308Orientation.signs box30308_11_gram25_run0 0 0 10 11 (138989706259904) true = box30308_11_gram25_right := by decide +kernel

private def box30308_11_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_11_gram25_left.bind (run row30308Orientation.signs 4 0x63a886baa2b6b5a6))).map Grid.toRows)
private def box30308_11_gram26_run0 : Option (Grid 12) := box30308_11_gram26_run0Rows.map Grid.ofRows
private theorem box30308_11_gram26_run0_eq : (box30308_11_gram25_left.bind (run row30308Orientation.signs 4 0x63a886baa2b6b5a6)) = box30308_11_gram26_run0 := by decide +kernel

private theorem box30308_11_gram26_run : box30308_11_gram25_left.bind (run row30308Orientation.signs 4 0x63a886baa2b6b5a6) = box30308_11_gram26_run0 :=
  box30308_11_gram26_run0_eq

private def box30308_11_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_11_gram26_run0 0 0 7 11 (58544020162897) false).map Grid.toRows)
private def box30308_11_gram26_left : Option (Grid 12) := box30308_11_gram26_leftRows.map Grid.ofRows
private theorem box30308_11_gram26_left_eq : splitChild? row30308Orientation.signs box30308_11_gram26_run0 0 0 7 11 (58544020162897) false = box30308_11_gram26_left := by decide +kernel

private def box30308_11_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_11_gram26_run0 0 0 7 11 (58544020162897) true).map Grid.toRows)
private def box30308_11_gram26_right : Option (Grid 12) := box30308_11_gram26_rightRows.map Grid.ofRows
private theorem box30308_11_gram26_right_eq : splitChild? row30308Orientation.signs box30308_11_gram26_run0 0 0 7 11 (58544020162897) true = box30308_11_gram26_right := by decide +kernel

private def box30308_11_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_11_gram26_left.bind (run row30308Orientation.signs 19 0xb1a6b1946193916361522130312031a921a996b765b793b763b792b732b7b5976197b27671b3))).map Grid.toRows)
private def box30308_11_gram27_run0 : Option (Grid 12) := box30308_11_gram27_run0Rows.map Grid.ofRows
private theorem box30308_11_gram27_run0_eq : (box30308_11_gram26_left.bind (run row30308Orientation.signs 19 0xb1a6b1946193916361522130312031a921a996b765b793b763b792b732b7b5976197b27671b3)) = box30308_11_gram27_run0 := by decide +kernel

private theorem box30308_11_gram27_run : box30308_11_gram26_left.bind (run row30308Orientation.signs 19 0xb1a6b1946193916361522130312031a921a996b765b793b763b792b732b7b5976197b27671b3) = box30308_11_gram27_run0 :=
  box30308_11_gram27_run0_eq

def box30308_11_gram27 : Tree 12 := .close 19 0xb1a6b1946193916361522130312031a921a996b765b793b763b792b732b7b5976197b27671b3
private theorem box30308_11_gram27_checked : box30308_11_gram27.checkToFrom row30308Orientation.signs (fun _ => false) box30308_11_gram26_left = true :=
  Tree.checkToFrom_close_eq box30308_11_gram27_run (by decide +kernel)

private def box30308_11_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_11_gram26_right.bind (run row30308Orientation.signs 13 0xb1a6b194619391636152312021a996b765b793b792b732b7b597))).map Grid.toRows)
private def box30308_11_gram28_run0 : Option (Grid 12) := box30308_11_gram28_run0Rows.map Grid.ofRows
private theorem box30308_11_gram28_run0_eq : (box30308_11_gram26_right.bind (run row30308Orientation.signs 13 0xb1a6b194619391636152312021a996b765b793b792b732b7b597)) = box30308_11_gram28_run0 := by decide +kernel

private theorem box30308_11_gram28_run : box30308_11_gram26_right.bind (run row30308Orientation.signs 13 0xb1a6b194619391636152312021a996b765b793b792b732b7b597) = box30308_11_gram28_run0 :=
  box30308_11_gram28_run0_eq

def box30308_11_gram28 : Tree 12 := .close 13 0xb1a6b194619391636152312021a996b765b793b792b732b7b597
private theorem box30308_11_gram28_checked : box30308_11_gram28.checkToFrom row30308Orientation.signs (fun _ => false) box30308_11_gram26_right = true :=
  Tree.checkToFrom_close_eq box30308_11_gram28_run (by decide +kernel)

def box30308_11_gram26 : Tree 12 := .split 4 0x63a886baa2b6b5a6 7 11 (58544020162897) box30308_11_gram27 box30308_11_gram28
private theorem box30308_11_gram26_checked : box30308_11_gram26.checkToFrom row30308Orientation.signs (fun _ => false) box30308_11_gram25_left = true :=
  Tree.checkToFrom_split_eq box30308_11_gram26_run box30308_11_gram26_left_eq box30308_11_gram26_right_eq box30308_11_gram27_checked box30308_11_gram28_checked

private def box30308_11_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_11_gram25_right.bind (run row30308Orientation.signs 17 0xa931a9212130312031a921a993b792b732b591a492b3a4b8b3a8a3b7b5a7a2b6b5a6))).map Grid.toRows)
private def box30308_11_gram29_run0 : Option (Grid 12) := box30308_11_gram29_run0Rows.map Grid.ofRows
private theorem box30308_11_gram29_run0_eq : (box30308_11_gram25_right.bind (run row30308Orientation.signs 17 0xa931a9212130312031a921a993b792b732b591a492b3a4b8b3a8a3b7b5a7a2b6b5a6)) = box30308_11_gram29_run0 := by decide +kernel

private theorem box30308_11_gram29_run : box30308_11_gram25_right.bind (run row30308Orientation.signs 17 0xa931a9212130312031a921a993b792b732b591a492b3a4b8b3a8a3b7b5a7a2b6b5a6) = box30308_11_gram29_run0 :=
  box30308_11_gram29_run0_eq

def box30308_11_gram29 : Tree 12 := .close 17 0xa931a9212130312031a921a993b792b732b591a492b3a4b8b3a8a3b7b5a7a2b6b5a6
private theorem box30308_11_gram29_checked : box30308_11_gram29.checkToFrom row30308Orientation.signs (fun _ => false) box30308_11_gram25_right = true :=
  Tree.checkToFrom_close_eq box30308_11_gram29_run (by decide +kernel)

def box30308_11_gram25 : Tree 12 := .split 14 0x327065b3957393b763b7b5979276b573957331a9b3a896b7a3b793b7 10 11 (138989706259904) box30308_11_gram26 box30308_11_gram29
private theorem box30308_11_gram25_checked : box30308_11_gram25.checkToFrom row30308Orientation.signs (fun _ => false) box30308_11_gram21_right = true :=
  Tree.checkToFrom_split_eq box30308_11_gram25_run box30308_11_gram25_left_eq box30308_11_gram25_right_eq box30308_11_gram26_checked box30308_11_gram29_checked

def box30308_11_gram21 : Tree 12 := .split 3 0xb19491a4a4b8 7 11 (47528003576964) box30308_11_gram22 box30308_11_gram25
private theorem box30308_11_gram21_checked : box30308_11_gram21.checkToFrom row30308Orientation.signs (fun _ => false) box30308_11_gram20_left = true :=
  Tree.checkToFrom_split_eq box30308_11_gram21_run box30308_11_gram21_left_eq box30308_11_gram21_right_eq box30308_11_gram22_checked box30308_11_gram25_checked

private def box30308_11_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_11_gram20_right.bind (run row30308Orientation.signs 7 0x3270a4b8b194b573b4a9b3a8a3b7))).map Grid.toRows)
private def box30308_11_gram30_run0 : Option (Grid 12) := box30308_11_gram30_run0Rows.map Grid.ofRows
private theorem box30308_11_gram30_run0_eq : (box30308_11_gram20_right.bind (run row30308Orientation.signs 7 0x3270a4b8b194b573b4a9b3a8a3b7)) = box30308_11_gram30_run0 := by decide +kernel

private theorem box30308_11_gram30_run : box30308_11_gram20_right.bind (run row30308Orientation.signs 7 0x3270a4b8b194b573b4a9b3a8a3b7) = box30308_11_gram30_run0 :=
  box30308_11_gram30_run0_eq

private def box30308_11_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_11_gram30_run0 0 0 7 11 (47528003576964) false).map Grid.toRows)
private def box30308_11_gram30_left : Option (Grid 12) := box30308_11_gram30_leftRows.map Grid.ofRows
private theorem box30308_11_gram30_left_eq : splitChild? row30308Orientation.signs box30308_11_gram30_run0 0 0 7 11 (47528003576964) false = box30308_11_gram30_left := by decide +kernel

private def box30308_11_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_11_gram30_run0 0 0 7 11 (47528003576964) true).map Grid.toRows)
private def box30308_11_gram30_right : Option (Grid 12) := box30308_11_gram30_rightRows.map Grid.ofRows
private theorem box30308_11_gram30_right_eq : splitChild? row30308Orientation.signs box30308_11_gram30_run0 0 0 7 11 (47528003576964) true = box30308_11_gram30_right := by decide +kernel

private def box30308_11_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_11_gram30_left.bind (run row30308Orientation.signs 32 0xb1a6b194916361526531312061b732b5b19461b321b39163b5313120619721b371b2b1526152312021b33120b19421b33270312032b591a421b3706365a23120b1a921a9a9b796b793b763b792b732b7b5a7a2b6b276))).map Grid.toRows)
private def box30308_11_gram31_run0 : Option (Grid 12) := box30308_11_gram31_run0Rows.map Grid.ofRows
private theorem box30308_11_gram31_run0_eq : (box30308_11_gram30_left.bind (run row30308Orientation.signs 32 0xb1a6b194916361526531312061b732b5b19461b321b39163b5313120619721b371b2b1526152312021b33120b19421b33270312032b591a421b3706365a23120b1a921a9a9b796b793b763b792b732b7b5a7a2b6b276)) = box30308_11_gram31_run0 := by decide +kernel

private def box30308_11_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_11_gram31_run0.bind (run row30308Orientation.signs 11 0xb1a6b194916361526531312061b732b5b19461b321b3))).map Grid.toRows)
private def box30308_11_gram31_run32 : Option (Grid 12) := box30308_11_gram31_run32Rows.map Grid.ofRows
private theorem box30308_11_gram31_run32_eq : (box30308_11_gram31_run0.bind (run row30308Orientation.signs 11 0xb1a6b194916361526531312061b732b5b19461b321b3)) = box30308_11_gram31_run32 := by decide +kernel

private theorem box30308_11_gram31_run : box30308_11_gram30_left.bind (run row30308Orientation.signs 43 0xb1a6b194916361526531312061b732b5b19461b321b39163b5313120619721b371b2b1526152312021b33120b19421b33270312032b591a421b3706365a23120b1a921a9a9b796b793b763b792b732b7b5a7a2b6b276) = box30308_11_gram31_run32 :=
  run_from_eq row30308Orientation.signs 32 11 0xb1a6b194916361526531312061b732b5b19461b321b39163b5313120619721b371b2b1526152312021b33120b19421b33270312032b591a421b3706365a23120b1a921a9a9b796b793b763b792b732b7b5a7a2b6b276 box30308_11_gram31_run0_eq (box30308_11_gram31_run32_eq)

def box30308_11_gram31 : Tree 12 := .close 43 0xb1a6b194916361526531312061b732b5b19461b321b39163b5313120619721b371b2b1526152312021b33120b19421b33270312032b591a421b3706365a23120b1a921a9a9b796b793b763b792b732b7b5a7a2b6b276
private theorem box30308_11_gram31_checked : box30308_11_gram31.checkToFrom row30308Orientation.signs (fun _ => false) box30308_11_gram30_left = true :=
  Tree.checkToFrom_close_eq box30308_11_gram31_run (by decide +kernel)

private def box30308_11_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_11_gram30_right.bind (run row30308Orientation.signs 1 0xb0a7))).map Grid.toRows)
private def box30308_11_gram32_run0 : Option (Grid 12) := box30308_11_gram32_run0Rows.map Grid.ofRows
private theorem box30308_11_gram32_run0_eq : (box30308_11_gram30_right.bind (run row30308Orientation.signs 1 0xb0a7)) = box30308_11_gram32_run0 := by decide +kernel

private theorem box30308_11_gram32_run : box30308_11_gram30_right.bind (run row30308Orientation.signs 1 0xb0a7) = box30308_11_gram32_run0 :=
  box30308_11_gram32_run0_eq

def box30308_11_gram32 : Tree 12 := .close 1 0xb0a7
private theorem box30308_11_gram32_checked : box30308_11_gram32.checkToFrom row30308Orientation.signs (fun _ => false) box30308_11_gram30_right = true :=
  Tree.checkToFrom_close_eq box30308_11_gram32_run (by decide +kernel)

def box30308_11_gram30 : Tree 12 := .split 7 0x3270a4b8b194b573b4a9b3a8a3b7 7 11 (47528003576964) box30308_11_gram31 box30308_11_gram32
private theorem box30308_11_gram30_checked : box30308_11_gram30.checkToFrom row30308Orientation.signs (fun _ => false) box30308_11_gram20_right = true :=
  Tree.checkToFrom_split_eq box30308_11_gram30_run box30308_11_gram30_left_eq box30308_11_gram30_right_eq box30308_11_gram31_checked box30308_11_gram32_checked

def box30308_11_gram20 : Tree 12 := .split 1 0xb276 10 11 (160862829727333) box30308_11_gram21 box30308_11_gram30
private theorem box30308_11_gram20_checked : box30308_11_gram20.checkToFrom row30308Orientation.signs (fun _ => false) box30308_11_gram19_left = true :=
  Tree.checkToFrom_split_eq box30308_11_gram20_run box30308_11_gram20_left_eq box30308_11_gram20_right_eq box30308_11_gram21_checked box30308_11_gram30_checked

private def box30308_11_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_11_gram19_right.bind (run row30308Orientation.signs 16 0x86ba91a4a4b8b597b48795b3b5738753215393b753a7b3a8a3b763b7b5a7ba76))).map Grid.toRows)
private def box30308_11_gram33_run0 : Option (Grid 12) := box30308_11_gram33_run0Rows.map Grid.ofRows
private theorem box30308_11_gram33_run0_eq : (box30308_11_gram19_right.bind (run row30308Orientation.signs 16 0x86ba91a4a4b8b597b48795b3b5738753215393b753a7b3a8a3b763b7b5a7ba76)) = box30308_11_gram33_run0 := by decide +kernel

private theorem box30308_11_gram33_run : box30308_11_gram19_right.bind (run row30308Orientation.signs 16 0x86ba91a4a4b8b597b48795b3b5738753215393b753a7b3a8a3b763b7b5a7ba76) = box30308_11_gram33_run0 :=
  box30308_11_gram33_run0_eq

private def box30308_11_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_11_gram33_run0 0 0 10 11 (142452329131908) false).map Grid.toRows)
private def box30308_11_gram33_left : Option (Grid 12) := box30308_11_gram33_leftRows.map Grid.ofRows
private theorem box30308_11_gram33_left_eq : splitChild? row30308Orientation.signs box30308_11_gram33_run0 0 0 10 11 (142452329131908) false = box30308_11_gram33_left := by decide +kernel

private def box30308_11_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_11_gram33_run0 0 0 10 11 (142452329131908) true).map Grid.toRows)
private def box30308_11_gram33_right : Option (Grid 12) := box30308_11_gram33_rightRows.map Grid.ofRows
private theorem box30308_11_gram33_right_eq : splitChild? row30308Orientation.signs box30308_11_gram33_run0 0 0 10 11 (142452329131908) true = box30308_11_gram33_right := by decide +kernel

private def box30308_11_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_11_gram33_left.bind (run row30308Orientation.signs 9 0x63a8927696b395b365b386ba63bab3a863a8))).map Grid.toRows)
private def box30308_11_gram34_run0 : Option (Grid 12) := box30308_11_gram34_run0Rows.map Grid.ofRows
private theorem box30308_11_gram34_run0_eq : (box30308_11_gram33_left.bind (run row30308Orientation.signs 9 0x63a8927696b395b365b386ba63bab3a863a8)) = box30308_11_gram34_run0 := by decide +kernel

private theorem box30308_11_gram34_run : box30308_11_gram33_left.bind (run row30308Orientation.signs 9 0x63a8927696b395b365b386ba63bab3a863a8) = box30308_11_gram34_run0 :=
  box30308_11_gram34_run0_eq

private def box30308_11_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_11_gram34_run0 0 0 7 11 (91592069920696) false).map Grid.toRows)
private def box30308_11_gram34_left : Option (Grid 12) := box30308_11_gram34_leftRows.map Grid.ofRows
private theorem box30308_11_gram34_left_eq : splitChild? row30308Orientation.signs box30308_11_gram34_run0 0 0 7 11 (91592069920696) false = box30308_11_gram34_left := by decide +kernel

private def box30308_11_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_11_gram34_run0 0 0 7 11 (91592069920696) true).map Grid.toRows)
private def box30308_11_gram34_right : Option (Grid 12) := box30308_11_gram34_rightRows.map Grid.ofRows
private theorem box30308_11_gram34_right_eq : splitChild? row30308Orientation.signs box30308_11_gram34_run0 0 0 7 11 (91592069920696) true = box30308_11_gram34_right := by decide +kernel

private def box30308_11_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_11_gram34_left.bind (run row30308Orientation.signs 17 0x10737162213061a96197319632b5719596b3615221a995b793b763b792b7b597b276))).map Grid.toRows)
private def box30308_11_gram35_run0 : Option (Grid 12) := box30308_11_gram35_run0Rows.map Grid.ofRows
private theorem box30308_11_gram35_run0_eq : (box30308_11_gram34_left.bind (run row30308Orientation.signs 17 0x10737162213061a96197319632b5719596b3615221a995b793b763b792b7b597b276)) = box30308_11_gram35_run0 := by decide +kernel

private theorem box30308_11_gram35_run : box30308_11_gram34_left.bind (run row30308Orientation.signs 17 0x10737162213061a96197319632b5719596b3615221a995b793b763b792b7b597b276) = box30308_11_gram35_run0 :=
  box30308_11_gram35_run0_eq

def box30308_11_gram35 : Tree 12 := .close 17 0x10737162213061a96197319632b5719596b3615221a995b793b763b792b7b597b276
private theorem box30308_11_gram35_checked : box30308_11_gram35.checkToFrom row30308Orientation.signs (fun _ => false) box30308_11_gram34_left = true :=
  Tree.checkToFrom_close_eq box30308_11_gram35_run (by decide +kernel)

private def box30308_11_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_11_gram34_right.bind (run row30308Orientation.signs 1 0xb0a7))).map Grid.toRows)
private def box30308_11_gram36_run0 : Option (Grid 12) := box30308_11_gram36_run0Rows.map Grid.ofRows
private theorem box30308_11_gram36_run0_eq : (box30308_11_gram34_right.bind (run row30308Orientation.signs 1 0xb0a7)) = box30308_11_gram36_run0 := by decide +kernel

private theorem box30308_11_gram36_run : box30308_11_gram34_right.bind (run row30308Orientation.signs 1 0xb0a7) = box30308_11_gram36_run0 :=
  box30308_11_gram36_run0_eq

def box30308_11_gram36 : Tree 12 := .close 1 0xb0a7
private theorem box30308_11_gram36_checked : box30308_11_gram36.checkToFrom row30308Orientation.signs (fun _ => false) box30308_11_gram34_right = true :=
  Tree.checkToFrom_close_eq box30308_11_gram36_run (by decide +kernel)

def box30308_11_gram34 : Tree 12 := .split 9 0x63a8927696b395b365b386ba63bab3a863a8 7 11 (91592069920696) box30308_11_gram35 box30308_11_gram36
private theorem box30308_11_gram34_checked : box30308_11_gram34.checkToFrom row30308Orientation.signs (fun _ => false) box30308_11_gram33_left = true :=
  Tree.checkToFrom_split_eq box30308_11_gram34_run box30308_11_gram34_left_eq box30308_11_gram34_right_eq box30308_11_gram35_checked box30308_11_gram36_checked

private def box30308_11_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_11_gram33_right.bind (run row30308Orientation.signs 1 0xb0a7))).map Grid.toRows)
private def box30308_11_gram37_run0 : Option (Grid 12) := box30308_11_gram37_run0Rows.map Grid.ofRows
private theorem box30308_11_gram37_run0_eq : (box30308_11_gram33_right.bind (run row30308Orientation.signs 1 0xb0a7)) = box30308_11_gram37_run0 := by decide +kernel

private theorem box30308_11_gram37_run : box30308_11_gram33_right.bind (run row30308Orientation.signs 1 0xb0a7) = box30308_11_gram37_run0 :=
  box30308_11_gram37_run0_eq

def box30308_11_gram37 : Tree 12 := .close 1 0xb0a7
private theorem box30308_11_gram37_checked : box30308_11_gram37.checkToFrom row30308Orientation.signs (fun _ => false) box30308_11_gram33_right = true :=
  Tree.checkToFrom_close_eq box30308_11_gram37_run (by decide +kernel)

def box30308_11_gram33 : Tree 12 := .split 16 0x86ba91a4a4b8b597b48795b3b5738753215393b753a7b3a8a3b763b7b5a7ba76 10 11 (142452329131908) box30308_11_gram34 box30308_11_gram37
private theorem box30308_11_gram33_checked : box30308_11_gram33.checkToFrom row30308Orientation.signs (fun _ => false) box30308_11_gram19_right = true :=
  Tree.checkToFrom_split_eq box30308_11_gram33_run box30308_11_gram33_left_eq box30308_11_gram33_right_eq box30308_11_gram34_checked box30308_11_gram37_checked

def box30308_11_gram19 : Tree 12 := .split 2 0xb4a9a2b6 7 11 (69560036748830) box30308_11_gram20 box30308_11_gram33
private theorem box30308_11_gram19_checked : box30308_11_gram19.checkToFrom row30308Orientation.signs (fun _ => false) box30308_11_gram1_right = true :=
  Tree.checkToFrom_split_eq box30308_11_gram19_run box30308_11_gram19_left_eq box30308_11_gram19_right_eq box30308_11_gram20_checked box30308_11_gram33_checked

def box30308_11_gram1 : Tree 12 := .split 0 0x0 10 11 (117116582792476) box30308_11_gram2 box30308_11_gram19
private theorem box30308_11_gram1_checked : box30308_11_gram1.checkToFrom row30308Orientation.signs (fun _ => false) box30308_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box30308_11_gram1_run box30308_11_gram1_left_eq box30308_11_gram1_right_eq box30308_11_gram2_checked box30308_11_gram19_checked

private def box30308_11_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_11_gram0_right.bind (run row30308Orientation.signs 1 0xb397))).map Grid.toRows)
private def box30308_11_gram38_run0 : Option (Grid 12) := box30308_11_gram38_run0Rows.map Grid.ofRows
private theorem box30308_11_gram38_run0_eq : (box30308_11_gram0_right.bind (run row30308Orientation.signs 1 0xb397)) = box30308_11_gram38_run0 := by decide +kernel

private theorem box30308_11_gram38_run : box30308_11_gram0_right.bind (run row30308Orientation.signs 1 0xb397) = box30308_11_gram38_run0 :=
  box30308_11_gram38_run0_eq

def box30308_11_gram38 : Tree 12 := .close 1 0xb397
private theorem box30308_11_gram38_checked : box30308_11_gram38.checkToFrom row30308Orientation.signs (fun _ => false) box30308_11_gram0_right = true :=
  Tree.checkToFrom_close_eq box30308_11_gram38_run (by decide +kernel)

def box30308_11_gram0 : Tree 12 := .split 5 0xba76a27691a487536572 7 11 (113624103092562) box30308_11_gram1 box30308_11_gram38
private theorem box30308_11_gram0_checked : box30308_11_gram0.checkToFrom row30308Orientation.signs (fun _ => false) box30308_11_start = true :=
  Tree.checkToFrom_split_eq box30308_11_gram0_run box30308_11_gram0_left_eq box30308_11_gram0_right_eq box30308_11_gram1_checked box30308_11_gram38_checked

def box30308_11 : CoherenceTree 12 := .box box30308_11_gram0

theorem box30308_11_checked : box30308_11.withAngles row30308Pattern row30308Orientation.signs row30308Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30308Pattern) (s := row30308Orientation.signs) (cuts := row30308Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box30308_11_gram0)
    box30308_11_start_eq box30308_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
