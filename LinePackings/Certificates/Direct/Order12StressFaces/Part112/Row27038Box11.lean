module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27038Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27038Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27038 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27038_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27038Pattern row27038Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box27038_11_start : Option (Grid 12) := box27038_11_startRows.map Grid.ofRows
private theorem box27038_11_start_eq : (some (angleStart row27038Pattern row27038Cuts (207851678114774, 208221114021707))) = box27038_11_start := by decide +kernel

private def box27038_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27038_11_start.bind (run row27038Orientation.signs 8 0x2130321060727062213060727062b051))).map Grid.toRows)
private def box27038_11_gram0_run0 : Option (Grid 12) := box27038_11_gram0_run0Rows.map Grid.ofRows
private theorem box27038_11_gram0_run0_eq : (box27038_11_start.bind (run row27038Orientation.signs 8 0x2130321060727062213060727062b051)) = box27038_11_gram0_run0 := by decide +kernel

private theorem box27038_11_gram0_run : box27038_11_start.bind (run row27038Orientation.signs 8 0x2130321060727062213060727062b051) = box27038_11_gram0_run0 :=
  box27038_11_gram0_run0_eq

private def box27038_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27038Orientation.signs box27038_11_gram0_run0 0 0 0 11 (21083029927479) false).map Grid.toRows)
private def box27038_11_gram0_left : Option (Grid 12) := box27038_11_gram0_leftRows.map Grid.ofRows
private theorem box27038_11_gram0_left_eq : splitChild? row27038Orientation.signs box27038_11_gram0_run0 0 0 0 11 (21083029927479) false = box27038_11_gram0_left := by decide +kernel

private def box27038_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27038Orientation.signs box27038_11_gram0_run0 0 0 0 11 (21083029927479) true).map Grid.toRows)
private def box27038_11_gram0_right : Option (Grid 12) := box27038_11_gram0_rightRows.map Grid.ofRows
private theorem box27038_11_gram0_right_eq : splitChild? row27038Orientation.signs box27038_11_gram0_run0 0 0 0 11 (21083029927479) true = box27038_11_gram0_right := by decide +kernel

private theorem box27038_11_gram1_run : box27038_11_gram0_left.bind (run row27038Orientation.signs 0 0x0) = box27038_11_gram0_left :=
  run_from_zero row27038Orientation.signs 0 box27038_11_gram0_left

private def box27038_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27038Orientation.signs box27038_11_gram0_left 0 0 0 11 (-72486012119635) false).map Grid.toRows)
private def box27038_11_gram1_left : Option (Grid 12) := box27038_11_gram1_leftRows.map Grid.ofRows
private theorem box27038_11_gram1_left_eq : splitChild? row27038Orientation.signs box27038_11_gram0_left 0 0 0 11 (-72486012119635) false = box27038_11_gram1_left := by decide +kernel

private def box27038_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27038Orientation.signs box27038_11_gram0_left 0 0 0 11 (-72486012119635) true).map Grid.toRows)
private def box27038_11_gram1_right : Option (Grid 12) := box27038_11_gram1_rightRows.map Grid.ofRows
private theorem box27038_11_gram1_right_eq : splitChild? row27038Orientation.signs box27038_11_gram0_left 0 0 0 11 (-72486012119635) true = box27038_11_gram1_right := by decide +kernel

private def box27038_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27038_11_gram1_left.bind (run row27038Orientation.signs 19 0x42b74297b496749674b274926492b96242312130b2103210b48342302130b320321021b0b410))).map Grid.toRows)
private def box27038_11_gram2_run0 : Option (Grid 12) := box27038_11_gram2_run0Rows.map Grid.ofRows
private theorem box27038_11_gram2_run0_eq : (box27038_11_gram1_left.bind (run row27038Orientation.signs 19 0x42b74297b496749674b274926492b96242312130b2103210b48342302130b320321021b0b410)) = box27038_11_gram2_run0 := by decide +kernel

private theorem box27038_11_gram2_run : box27038_11_gram1_left.bind (run row27038Orientation.signs 19 0x42b74297b496749674b274926492b96242312130b2103210b48342302130b320321021b0b410) = box27038_11_gram2_run0 :=
  box27038_11_gram2_run0_eq

def box27038_11_gram2 : Tree 12 := .close 19 0x42b74297b496749674b274926492b96242312130b2103210b48342302130b320321021b0b410
private theorem box27038_11_gram2_checked : box27038_11_gram2.checkToFrom row27038Orientation.signs (fun _ => false) box27038_11_gram1_left = true :=
  Tree.checkToFrom_close_eq box27038_11_gram2_run (by decide +kernel)

private def box27038_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27038_11_gram1_right.bind (run row27038Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27038_11_gram3_run0 : Option (Grid 12) := box27038_11_gram3_run0Rows.map Grid.ofRows
private theorem box27038_11_gram3_run0_eq : (box27038_11_gram1_right.bind (run row27038Orientation.signs 1 0xb410)) = box27038_11_gram3_run0 := by decide +kernel

private theorem box27038_11_gram3_run : box27038_11_gram1_right.bind (run row27038Orientation.signs 1 0xb410) = box27038_11_gram3_run0 :=
  box27038_11_gram3_run0_eq

private def box27038_11_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27038Orientation.signs box27038_11_gram3_run0 0 0 4 6 (-116858542213403) false).map Grid.toRows)
private def box27038_11_gram3_left : Option (Grid 12) := box27038_11_gram3_leftRows.map Grid.ofRows
private theorem box27038_11_gram3_left_eq : splitChild? row27038Orientation.signs box27038_11_gram3_run0 0 0 4 6 (-116858542213403) false = box27038_11_gram3_left := by decide +kernel

private def box27038_11_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27038Orientation.signs box27038_11_gram3_run0 0 0 4 6 (-116858542213403) true).map Grid.toRows)
private def box27038_11_gram3_right : Option (Grid 12) := box27038_11_gram3_rightRows.map Grid.ofRows
private theorem box27038_11_gram3_right_eq : splitChild? row27038Orientation.signs box27038_11_gram3_run0 0 0 4 6 (-116858542213403) true = box27038_11_gram3_right := by decide +kernel

private def box27038_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27038_11_gram3_left.bind (run row27038Orientation.signs 4 0x6497749674b0b460))).map Grid.toRows)
private def box27038_11_gram4_run0 : Option (Grid 12) := box27038_11_gram4_run0Rows.map Grid.ofRows
private theorem box27038_11_gram4_run0_eq : (box27038_11_gram3_left.bind (run row27038Orientation.signs 4 0x6497749674b0b460)) = box27038_11_gram4_run0 := by decide +kernel

private theorem box27038_11_gram4_run : box27038_11_gram3_left.bind (run row27038Orientation.signs 4 0x6497749674b0b460) = box27038_11_gram4_run0 :=
  box27038_11_gram4_run0_eq

def box27038_11_gram4 : Tree 12 := .close 4 0x6497749674b0b460
private theorem box27038_11_gram4_checked : box27038_11_gram4.checkToFrom row27038Orientation.signs (fun _ => false) box27038_11_gram3_left = true :=
  Tree.checkToFrom_close_eq box27038_11_gram4_run (by decide +kernel)

private def box27038_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27038_11_gram3_right.bind (run row27038Orientation.signs 1 0x7496))).map Grid.toRows)
private def box27038_11_gram5_run0 : Option (Grid 12) := box27038_11_gram5_run0Rows.map Grid.ofRows
private theorem box27038_11_gram5_run0_eq : (box27038_11_gram3_right.bind (run row27038Orientation.signs 1 0x7496)) = box27038_11_gram5_run0 := by decide +kernel

private theorem box27038_11_gram5_run : box27038_11_gram3_right.bind (run row27038Orientation.signs 1 0x7496) = box27038_11_gram5_run0 :=
  box27038_11_gram5_run0_eq

private def box27038_11_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27038Orientation.signs box27038_11_gram5_run0 0 0 0 6 (89686221105115) false).map Grid.toRows)
private def box27038_11_gram5_left : Option (Grid 12) := box27038_11_gram5_leftRows.map Grid.ofRows
private theorem box27038_11_gram5_left_eq : splitChild? row27038Orientation.signs box27038_11_gram5_run0 0 0 0 6 (89686221105115) false = box27038_11_gram5_left := by decide +kernel

private def box27038_11_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27038Orientation.signs box27038_11_gram5_run0 0 0 0 6 (89686221105115) true).map Grid.toRows)
private def box27038_11_gram5_right : Option (Grid 12) := box27038_11_gram5_rightRows.map Grid.ofRows
private theorem box27038_11_gram5_right_eq : splitChild? row27038Orientation.signs box27038_11_gram5_run0 0 0 0 6 (89686221105115) true = box27038_11_gram5_right := by decide +kernel

private def box27038_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27038_11_gram5_left.bind (run row27038Orientation.signs 7 0x3194934091409076706490627062))).map Grid.toRows)
private def box27038_11_gram6_run0 : Option (Grid 12) := box27038_11_gram6_run0Rows.map Grid.ofRows
private theorem box27038_11_gram6_run0_eq : (box27038_11_gram5_left.bind (run row27038Orientation.signs 7 0x3194934091409076706490627062)) = box27038_11_gram6_run0 := by decide +kernel

private theorem box27038_11_gram6_run : box27038_11_gram5_left.bind (run row27038Orientation.signs 7 0x3194934091409076706490627062) = box27038_11_gram6_run0 :=
  box27038_11_gram6_run0_eq

def box27038_11_gram6 : Tree 12 := .close 7 0x3194934091409076706490627062
private theorem box27038_11_gram6_checked : box27038_11_gram6.checkToFrom row27038Orientation.signs (fun _ => false) box27038_11_gram5_left = true :=
  Tree.checkToFrom_close_eq box27038_11_gram6_run (by decide +kernel)

private def box27038_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27038_11_gram5_right.bind (run row27038Orientation.signs 3 0x407660727062))).map Grid.toRows)
private def box27038_11_gram7_run0 : Option (Grid 12) := box27038_11_gram7_run0Rows.map Grid.ofRows
private theorem box27038_11_gram7_run0_eq : (box27038_11_gram5_right.bind (run row27038Orientation.signs 3 0x407660727062)) = box27038_11_gram7_run0 := by decide +kernel

private theorem box27038_11_gram7_run : box27038_11_gram5_right.bind (run row27038Orientation.signs 3 0x407660727062) = box27038_11_gram7_run0 :=
  box27038_11_gram7_run0_eq

def box27038_11_gram7 : Tree 12 := .close 3 0x407660727062
private theorem box27038_11_gram7_checked : box27038_11_gram7.checkToFrom row27038Orientation.signs (fun _ => false) box27038_11_gram5_right = true :=
  Tree.checkToFrom_close_eq box27038_11_gram7_run (by decide +kernel)

def box27038_11_gram5 : Tree 12 := .split 1 0x7496 0 6 (89686221105115) box27038_11_gram6 box27038_11_gram7
private theorem box27038_11_gram5_checked : box27038_11_gram5.checkToFrom row27038Orientation.signs (fun _ => false) box27038_11_gram3_right = true :=
  Tree.checkToFrom_split_eq box27038_11_gram5_run box27038_11_gram5_left_eq box27038_11_gram5_right_eq box27038_11_gram6_checked box27038_11_gram7_checked

def box27038_11_gram3 : Tree 12 := .split 1 0xb410 4 6 (-116858542213403) box27038_11_gram4 box27038_11_gram5
private theorem box27038_11_gram3_checked : box27038_11_gram3.checkToFrom row27038Orientation.signs (fun _ => false) box27038_11_gram1_right = true :=
  Tree.checkToFrom_split_eq box27038_11_gram3_run box27038_11_gram3_left_eq box27038_11_gram3_right_eq box27038_11_gram4_checked box27038_11_gram5_checked

def box27038_11_gram1 : Tree 12 := .split 0 0x0 0 11 (-72486012119635) box27038_11_gram2 box27038_11_gram3
private theorem box27038_11_gram1_checked : box27038_11_gram1.checkToFrom row27038Orientation.signs (fun _ => false) box27038_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box27038_11_gram1_run box27038_11_gram1_left_eq box27038_11_gram1_right_eq box27038_11_gram2_checked box27038_11_gram3_checked

private theorem box27038_11_gram8_run : box27038_11_gram0_right.bind (run row27038Orientation.signs 0 0x0) = box27038_11_gram0_right :=
  run_from_zero row27038Orientation.signs 0 box27038_11_gram0_right

private def box27038_11_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27038Orientation.signs box27038_11_gram0_right 0 0 0 11 (114652071974593) false).map Grid.toRows)
private def box27038_11_gram8_left : Option (Grid 12) := box27038_11_gram8_leftRows.map Grid.ofRows
private theorem box27038_11_gram8_left_eq : splitChild? row27038Orientation.signs box27038_11_gram0_right 0 0 0 11 (114652071974593) false = box27038_11_gram8_left := by decide +kernel

private def box27038_11_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27038Orientation.signs box27038_11_gram0_right 0 0 0 11 (114652071974593) true).map Grid.toRows)
private def box27038_11_gram8_right : Option (Grid 12) := box27038_11_gram8_rightRows.map Grid.ofRows
private theorem box27038_11_gram8_right_eq : splitChild? row27038Orientation.signs box27038_11_gram0_right 0 0 0 11 (114652071974593) true = box27038_11_gram8_right := by decide +kernel

private theorem box27038_11_gram9_run : box27038_11_gram8_left.bind (run row27038Orientation.signs 0 0x0) = box27038_11_gram8_left :=
  run_from_zero row27038Orientation.signs 0 box27038_11_gram8_left

private def box27038_11_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27038Orientation.signs box27038_11_gram8_left 0 0 4 6 (-116858542213403) false).map Grid.toRows)
private def box27038_11_gram9_left : Option (Grid 12) := box27038_11_gram9_leftRows.map Grid.ofRows
private theorem box27038_11_gram9_left_eq : splitChild? row27038Orientation.signs box27038_11_gram8_left 0 0 4 6 (-116858542213403) false = box27038_11_gram9_left := by decide +kernel

private def box27038_11_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27038Orientation.signs box27038_11_gram8_left 0 0 4 6 (-116858542213403) true).map Grid.toRows)
private def box27038_11_gram9_right : Option (Grid 12) := box27038_11_gram9_rightRows.map Grid.ofRows
private theorem box27038_11_gram9_right_eq : splitChild? row27038Orientation.signs box27038_11_gram8_left 0 0 4 6 (-116858542213403) true = box27038_11_gram9_right := by decide +kernel

private def box27038_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27038_11_gram9_left.bind (run row27038Orientation.signs 6 0x432121404296649742977496))).map Grid.toRows)
private def box27038_11_gram10_run0 : Option (Grid 12) := box27038_11_gram10_run0Rows.map Grid.ofRows
private theorem box27038_11_gram10_run0_eq : (box27038_11_gram9_left.bind (run row27038Orientation.signs 6 0x432121404296649742977496)) = box27038_11_gram10_run0 := by decide +kernel

private theorem box27038_11_gram10_run : box27038_11_gram9_left.bind (run row27038Orientation.signs 6 0x432121404296649742977496) = box27038_11_gram10_run0 :=
  box27038_11_gram10_run0_eq

def box27038_11_gram10 : Tree 12 := .close 6 0x432121404296649742977496
private theorem box27038_11_gram10_checked : box27038_11_gram10.checkToFrom row27038Orientation.signs (fun _ => false) box27038_11_gram9_left = true :=
  Tree.checkToFrom_close_eq box27038_11_gram10_run (by decide +kernel)

private def box27038_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27038_11_gram9_right.bind (run row27038Orientation.signs 2 0x74964296))).map Grid.toRows)
private def box27038_11_gram11_run0 : Option (Grid 12) := box27038_11_gram11_run0Rows.map Grid.ofRows
private theorem box27038_11_gram11_run0_eq : (box27038_11_gram9_right.bind (run row27038Orientation.signs 2 0x74964296)) = box27038_11_gram11_run0 := by decide +kernel

private theorem box27038_11_gram11_run : box27038_11_gram9_right.bind (run row27038Orientation.signs 2 0x74964296) = box27038_11_gram11_run0 :=
  box27038_11_gram11_run0_eq

private def box27038_11_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27038Orientation.signs box27038_11_gram11_run0 0 0 0 6 (89969324970444) false).map Grid.toRows)
private def box27038_11_gram11_left : Option (Grid 12) := box27038_11_gram11_leftRows.map Grid.ofRows
private theorem box27038_11_gram11_left_eq : splitChild? row27038Orientation.signs box27038_11_gram11_run0 0 0 0 6 (89969324970444) false = box27038_11_gram11_left := by decide +kernel

private def box27038_11_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27038Orientation.signs box27038_11_gram11_run0 0 0 0 6 (89969324970444) true).map Grid.toRows)
private def box27038_11_gram11_right : Option (Grid 12) := box27038_11_gram11_rightRows.map Grid.ofRows
private theorem box27038_11_gram11_right_eq : splitChild? row27038Orientation.signs box27038_11_gram11_run0 0 0 0 6 (89969324970444) true = box27038_11_gram11_right := by decide +kernel

private def box27038_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27038_11_gram11_left.bind (run row27038Orientation.signs 7 0x4321324021404297427674607062))).map Grid.toRows)
private def box27038_11_gram12_run0 : Option (Grid 12) := box27038_11_gram12_run0Rows.map Grid.ofRows
private theorem box27038_11_gram12_run0_eq : (box27038_11_gram11_left.bind (run row27038Orientation.signs 7 0x4321324021404297427674607062)) = box27038_11_gram12_run0 := by decide +kernel

private theorem box27038_11_gram12_run : box27038_11_gram11_left.bind (run row27038Orientation.signs 7 0x4321324021404297427674607062) = box27038_11_gram12_run0 :=
  box27038_11_gram12_run0_eq

def box27038_11_gram12 : Tree 12 := .close 7 0x4321324021404297427674607062
private theorem box27038_11_gram12_checked : box27038_11_gram12.checkToFrom row27038Orientation.signs (fun _ => false) box27038_11_gram11_left = true :=
  Tree.checkToFrom_close_eq box27038_11_gram12_run (by decide +kernel)

private def box27038_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27038_11_gram11_right.bind (run row27038Orientation.signs 3 0x407660727062))).map Grid.toRows)
private def box27038_11_gram13_run0 : Option (Grid 12) := box27038_11_gram13_run0Rows.map Grid.ofRows
private theorem box27038_11_gram13_run0_eq : (box27038_11_gram11_right.bind (run row27038Orientation.signs 3 0x407660727062)) = box27038_11_gram13_run0 := by decide +kernel

private theorem box27038_11_gram13_run : box27038_11_gram11_right.bind (run row27038Orientation.signs 3 0x407660727062) = box27038_11_gram13_run0 :=
  box27038_11_gram13_run0_eq

def box27038_11_gram13 : Tree 12 := .close 3 0x407660727062
private theorem box27038_11_gram13_checked : box27038_11_gram13.checkToFrom row27038Orientation.signs (fun _ => false) box27038_11_gram11_right = true :=
  Tree.checkToFrom_close_eq box27038_11_gram13_run (by decide +kernel)

def box27038_11_gram11 : Tree 12 := .split 2 0x74964296 0 6 (89969324970444) box27038_11_gram12 box27038_11_gram13
private theorem box27038_11_gram11_checked : box27038_11_gram11.checkToFrom row27038Orientation.signs (fun _ => false) box27038_11_gram9_right = true :=
  Tree.checkToFrom_split_eq box27038_11_gram11_run box27038_11_gram11_left_eq box27038_11_gram11_right_eq box27038_11_gram12_checked box27038_11_gram13_checked

def box27038_11_gram9 : Tree 12 := .split 0 0x0 4 6 (-116858542213403) box27038_11_gram10 box27038_11_gram11
private theorem box27038_11_gram9_checked : box27038_11_gram9.checkToFrom row27038Orientation.signs (fun _ => false) box27038_11_gram8_left = true :=
  Tree.checkToFrom_split_eq box27038_11_gram9_run box27038_11_gram9_left_eq box27038_11_gram9_right_eq box27038_11_gram10_checked box27038_11_gram11_checked

private theorem box27038_11_gram14_run : box27038_11_gram8_right.bind (run row27038Orientation.signs 0 0x0) = box27038_11_gram8_right :=
  run_from_zero row27038Orientation.signs 0 box27038_11_gram8_right

private def box27038_11_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27038Orientation.signs box27038_11_gram8_right 0 0 4 6 (-116858542213403) false).map Grid.toRows)
private def box27038_11_gram14_left : Option (Grid 12) := box27038_11_gram14_leftRows.map Grid.ofRows
private theorem box27038_11_gram14_left_eq : splitChild? row27038Orientation.signs box27038_11_gram8_right 0 0 4 6 (-116858542213403) false = box27038_11_gram14_left := by decide +kernel

private def box27038_11_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27038Orientation.signs box27038_11_gram8_right 0 0 4 6 (-116858542213403) true).map Grid.toRows)
private def box27038_11_gram14_right : Option (Grid 12) := box27038_11_gram14_rightRows.map Grid.ofRows
private theorem box27038_11_gram14_right_eq : splitChild? row27038Orientation.signs box27038_11_gram8_right 0 0 4 6 (-116858542213403) true = box27038_11_gram14_right := by decide +kernel

private def box27038_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27038_11_gram14_left.bind (run row27038Orientation.signs 6 0x432121404296649742977496))).map Grid.toRows)
private def box27038_11_gram15_run0 : Option (Grid 12) := box27038_11_gram15_run0Rows.map Grid.ofRows
private theorem box27038_11_gram15_run0_eq : (box27038_11_gram14_left.bind (run row27038Orientation.signs 6 0x432121404296649742977496)) = box27038_11_gram15_run0 := by decide +kernel

private theorem box27038_11_gram15_run : box27038_11_gram14_left.bind (run row27038Orientation.signs 6 0x432121404296649742977496) = box27038_11_gram15_run0 :=
  box27038_11_gram15_run0_eq

def box27038_11_gram15 : Tree 12 := .close 6 0x432121404296649742977496
private theorem box27038_11_gram15_checked : box27038_11_gram15.checkToFrom row27038Orientation.signs (fun _ => false) box27038_11_gram14_left = true :=
  Tree.checkToFrom_close_eq box27038_11_gram15_run (by decide +kernel)

private def box27038_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27038_11_gram14_right.bind (run row27038Orientation.signs 2 0x74964296))).map Grid.toRows)
private def box27038_11_gram16_run0 : Option (Grid 12) := box27038_11_gram16_run0Rows.map Grid.ofRows
private theorem box27038_11_gram16_run0_eq : (box27038_11_gram14_right.bind (run row27038Orientation.signs 2 0x74964296)) = box27038_11_gram16_run0 := by decide +kernel

private theorem box27038_11_gram16_run : box27038_11_gram14_right.bind (run row27038Orientation.signs 2 0x74964296) = box27038_11_gram16_run0 :=
  box27038_11_gram16_run0_eq

private def box27038_11_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27038Orientation.signs box27038_11_gram16_run0 0 0 0 6 (89969324970444) false).map Grid.toRows)
private def box27038_11_gram16_left : Option (Grid 12) := box27038_11_gram16_leftRows.map Grid.ofRows
private theorem box27038_11_gram16_left_eq : splitChild? row27038Orientation.signs box27038_11_gram16_run0 0 0 0 6 (89969324970444) false = box27038_11_gram16_left := by decide +kernel

private def box27038_11_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27038Orientation.signs box27038_11_gram16_run0 0 0 0 6 (89969324970444) true).map Grid.toRows)
private def box27038_11_gram16_right : Option (Grid 12) := box27038_11_gram16_rightRows.map Grid.ofRows
private theorem box27038_11_gram16_right_eq : splitChild? row27038Orientation.signs box27038_11_gram16_run0 0 0 0 6 (89969324970444) true = box27038_11_gram16_right := by decide +kernel

private def box27038_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27038_11_gram16_left.bind (run row27038Orientation.signs 7 0x4321324021404297427674607062))).map Grid.toRows)
private def box27038_11_gram17_run0 : Option (Grid 12) := box27038_11_gram17_run0Rows.map Grid.ofRows
private theorem box27038_11_gram17_run0_eq : (box27038_11_gram16_left.bind (run row27038Orientation.signs 7 0x4321324021404297427674607062)) = box27038_11_gram17_run0 := by decide +kernel

private theorem box27038_11_gram17_run : box27038_11_gram16_left.bind (run row27038Orientation.signs 7 0x4321324021404297427674607062) = box27038_11_gram17_run0 :=
  box27038_11_gram17_run0_eq

def box27038_11_gram17 : Tree 12 := .close 7 0x4321324021404297427674607062
private theorem box27038_11_gram17_checked : box27038_11_gram17.checkToFrom row27038Orientation.signs (fun _ => false) box27038_11_gram16_left = true :=
  Tree.checkToFrom_close_eq box27038_11_gram17_run (by decide +kernel)

private def box27038_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27038_11_gram16_right.bind (run row27038Orientation.signs 3 0x407660727062))).map Grid.toRows)
private def box27038_11_gram18_run0 : Option (Grid 12) := box27038_11_gram18_run0Rows.map Grid.ofRows
private theorem box27038_11_gram18_run0_eq : (box27038_11_gram16_right.bind (run row27038Orientation.signs 3 0x407660727062)) = box27038_11_gram18_run0 := by decide +kernel

private theorem box27038_11_gram18_run : box27038_11_gram16_right.bind (run row27038Orientation.signs 3 0x407660727062) = box27038_11_gram18_run0 :=
  box27038_11_gram18_run0_eq

def box27038_11_gram18 : Tree 12 := .close 3 0x407660727062
private theorem box27038_11_gram18_checked : box27038_11_gram18.checkToFrom row27038Orientation.signs (fun _ => false) box27038_11_gram16_right = true :=
  Tree.checkToFrom_close_eq box27038_11_gram18_run (by decide +kernel)

def box27038_11_gram16 : Tree 12 := .split 2 0x74964296 0 6 (89969324970444) box27038_11_gram17 box27038_11_gram18
private theorem box27038_11_gram16_checked : box27038_11_gram16.checkToFrom row27038Orientation.signs (fun _ => false) box27038_11_gram14_right = true :=
  Tree.checkToFrom_split_eq box27038_11_gram16_run box27038_11_gram16_left_eq box27038_11_gram16_right_eq box27038_11_gram17_checked box27038_11_gram18_checked

def box27038_11_gram14 : Tree 12 := .split 0 0x0 4 6 (-116858542213403) box27038_11_gram15 box27038_11_gram16
private theorem box27038_11_gram14_checked : box27038_11_gram14.checkToFrom row27038Orientation.signs (fun _ => false) box27038_11_gram8_right = true :=
  Tree.checkToFrom_split_eq box27038_11_gram14_run box27038_11_gram14_left_eq box27038_11_gram14_right_eq box27038_11_gram15_checked box27038_11_gram16_checked

def box27038_11_gram8 : Tree 12 := .split 0 0x0 0 11 (114652071974593) box27038_11_gram9 box27038_11_gram14
private theorem box27038_11_gram8_checked : box27038_11_gram8.checkToFrom row27038Orientation.signs (fun _ => false) box27038_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box27038_11_gram8_run box27038_11_gram8_left_eq box27038_11_gram8_right_eq box27038_11_gram9_checked box27038_11_gram14_checked

def box27038_11_gram0 : Tree 12 := .split 8 0x2130321060727062213060727062b051 0 11 (21083029927479) box27038_11_gram1 box27038_11_gram8
private theorem box27038_11_gram0_checked : box27038_11_gram0.checkToFrom row27038Orientation.signs (fun _ => false) box27038_11_start = true :=
  Tree.checkToFrom_split_eq box27038_11_gram0_run box27038_11_gram0_left_eq box27038_11_gram0_right_eq box27038_11_gram1_checked box27038_11_gram8_checked

def box27038_11 : CoherenceTree 12 := .box box27038_11_gram0

theorem box27038_11_checked : box27038_11.withAngles row27038Pattern row27038Orientation.signs row27038Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27038Pattern) (s := row27038Orientation.signs) (cuts := row27038Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box27038_11_gram0)
    box27038_11_start_eq box27038_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
