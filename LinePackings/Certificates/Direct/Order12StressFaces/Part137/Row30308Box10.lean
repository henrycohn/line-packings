module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30308Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30308Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30308 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30308_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30308Pattern row30308Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box30308_10_start : Option (Grid 12) := box30308_10_startRows.map Grid.ofRows
private theorem box30308_10_start_eq : (some (angleStart row30308Pattern row30308Cuts (207482242207841, 207851678114774))) = box30308_10_start := by decide +kernel

private def box30308_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_10_start.bind (run row30308Orientation.signs 4 0xba76a27691a46572))).map Grid.toRows)
private def box30308_10_gram0_run0 : Option (Grid 12) := box30308_10_gram0_run0Rows.map Grid.ofRows
private theorem box30308_10_gram0_run0_eq : (box30308_10_start.bind (run row30308Orientation.signs 4 0xba76a27691a46572)) = box30308_10_gram0_run0 := by decide +kernel

private theorem box30308_10_gram0_run : box30308_10_start.bind (run row30308Orientation.signs 4 0xba76a27691a46572) = box30308_10_gram0_run0 :=
  box30308_10_gram0_run0_eq

private def box30308_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_10_gram0_run0 0 0 7 11 (113523452323222) false).map Grid.toRows)
private def box30308_10_gram0_left : Option (Grid 12) := box30308_10_gram0_leftRows.map Grid.ofRows
private theorem box30308_10_gram0_left_eq : splitChild? row30308Orientation.signs box30308_10_gram0_run0 0 0 7 11 (113523452323222) false = box30308_10_gram0_left := by decide +kernel

private def box30308_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_10_gram0_run0 0 0 7 11 (113523452323222) true).map Grid.toRows)
private def box30308_10_gram0_right : Option (Grid 12) := box30308_10_gram0_rightRows.map Grid.ofRows
private theorem box30308_10_gram0_right_eq : splitChild? row30308Orientation.signs box30308_10_gram0_run0 0 0 7 11 (113523452323222) true = box30308_10_gram0_right := by decide +kernel

private theorem box30308_10_gram1_run : box30308_10_gram0_left.bind (run row30308Orientation.signs 0 0x0) = box30308_10_gram0_left :=
  run_from_zero row30308Orientation.signs 0 box30308_10_gram0_left

private def box30308_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_10_gram0_left 0 0 10 11 (117061413710058) false).map Grid.toRows)
private def box30308_10_gram1_left : Option (Grid 12) := box30308_10_gram1_leftRows.map Grid.ofRows
private theorem box30308_10_gram1_left_eq : splitChild? row30308Orientation.signs box30308_10_gram0_left 0 0 10 11 (117061413710058) false = box30308_10_gram1_left := by decide +kernel

private def box30308_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_10_gram0_left 0 0 10 11 (117061413710058) true).map Grid.toRows)
private def box30308_10_gram1_right : Option (Grid 12) := box30308_10_gram1_rightRows.map Grid.ofRows
private theorem box30308_10_gram1_right_eq : splitChild? row30308Orientation.signs box30308_10_gram0_left 0 0 10 11 (117061413710058) true = box30308_10_gram1_right := by decide +kernel

private def box30308_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_10_gram1_left.bind (run row30308Orientation.signs 3 0xb194b4a8b1a8))).map Grid.toRows)
private def box30308_10_gram2_run0 : Option (Grid 12) := box30308_10_gram2_run0Rows.map Grid.ofRows
private theorem box30308_10_gram2_run0_eq : (box30308_10_gram1_left.bind (run row30308Orientation.signs 3 0xb194b4a8b1a8)) = box30308_10_gram2_run0 := by decide +kernel

private theorem box30308_10_gram2_run : box30308_10_gram1_left.bind (run row30308Orientation.signs 3 0xb194b4a8b1a8) = box30308_10_gram2_run0 :=
  box30308_10_gram2_run0_eq

private def box30308_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_10_gram2_run0 0 0 7 11 (68964585593736) false).map Grid.toRows)
private def box30308_10_gram2_left : Option (Grid 12) := box30308_10_gram2_leftRows.map Grid.ofRows
private theorem box30308_10_gram2_left_eq : splitChild? row30308Orientation.signs box30308_10_gram2_run0 0 0 7 11 (68964585593736) false = box30308_10_gram2_left := by decide +kernel

private def box30308_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_10_gram2_run0 0 0 7 11 (68964585593736) true).map Grid.toRows)
private def box30308_10_gram2_right : Option (Grid 12) := box30308_10_gram2_rightRows.map Grid.ofRows
private theorem box30308_10_gram2_right_eq : splitChild? row30308Orientation.signs box30308_10_gram2_run0 0 0 7 11 (68964585593736) true = box30308_10_gram2_right := by decide +kernel

private def box30308_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_10_gram2_left.bind (run row30308Orientation.signs 1 0xb276))).map Grid.toRows)
private def box30308_10_gram3_run0 : Option (Grid 12) := box30308_10_gram3_run0Rows.map Grid.ofRows
private theorem box30308_10_gram3_run0_eq : (box30308_10_gram2_left.bind (run row30308Orientation.signs 1 0xb276)) = box30308_10_gram3_run0 := by decide +kernel

private theorem box30308_10_gram3_run : box30308_10_gram2_left.bind (run row30308Orientation.signs 1 0xb276) = box30308_10_gram3_run0 :=
  box30308_10_gram3_run0_eq

private def box30308_10_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_10_gram3_run0 0 0 10 11 (72829797055200) false).map Grid.toRows)
private def box30308_10_gram3_left : Option (Grid 12) := box30308_10_gram3_leftRows.map Grid.ofRows
private theorem box30308_10_gram3_left_eq : splitChild? row30308Orientation.signs box30308_10_gram3_run0 0 0 10 11 (72829797055200) false = box30308_10_gram3_left := by decide +kernel

private def box30308_10_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_10_gram3_run0 0 0 10 11 (72829797055200) true).map Grid.toRows)
private def box30308_10_gram3_right : Option (Grid 12) := box30308_10_gram3_rightRows.map Grid.ofRows
private theorem box30308_10_gram3_right_eq : splitChild? row30308Orientation.signs box30308_10_gram3_run0 0 0 10 11 (72829797055200) true = box30308_10_gram3_right := by decide +kernel

private def box30308_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_10_gram3_left.bind (run row30308Orientation.signs 4 0x43ba43b9b4a9a3b7))).map Grid.toRows)
private def box30308_10_gram4_run0 : Option (Grid 12) := box30308_10_gram4_run0Rows.map Grid.ofRows
private theorem box30308_10_gram4_run0_eq : (box30308_10_gram3_left.bind (run row30308Orientation.signs 4 0x43ba43b9b4a9a3b7)) = box30308_10_gram4_run0 := by decide +kernel

private theorem box30308_10_gram4_run : box30308_10_gram3_left.bind (run row30308Orientation.signs 4 0x43ba43b9b4a9a3b7) = box30308_10_gram4_run0 :=
  box30308_10_gram4_run0_eq

def box30308_10_gram4 : Tree 12 := .close 4 0x43ba43b9b4a9a3b7
private theorem box30308_10_gram4_checked : box30308_10_gram4.checkToFrom row30308Orientation.signs (fun _ => false) box30308_10_gram3_left = true :=
  Tree.checkToFrom_close_eq box30308_10_gram4_run (by decide +kernel)

private def box30308_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_10_gram3_right.bind (run row30308Orientation.signs 1 0x86ba))).map Grid.toRows)
private def box30308_10_gram5_run0 : Option (Grid 12) := box30308_10_gram5_run0Rows.map Grid.ofRows
private theorem box30308_10_gram5_run0_eq : (box30308_10_gram3_right.bind (run row30308Orientation.signs 1 0x86ba)) = box30308_10_gram5_run0 := by decide +kernel

private theorem box30308_10_gram5_run : box30308_10_gram3_right.bind (run row30308Orientation.signs 1 0x86ba) = box30308_10_gram5_run0 :=
  box30308_10_gram5_run0_eq

private def box30308_10_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_10_gram5_run0 0 0 7 11 (46685152228993) false).map Grid.toRows)
private def box30308_10_gram5_left : Option (Grid 12) := box30308_10_gram5_leftRows.map Grid.ofRows
private theorem box30308_10_gram5_left_eq : splitChild? row30308Orientation.signs box30308_10_gram5_run0 0 0 7 11 (46685152228993) false = box30308_10_gram5_left := by decide +kernel

private def box30308_10_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_10_gram5_run0 0 0 7 11 (46685152228993) true).map Grid.toRows)
private def box30308_10_gram5_right : Option (Grid 12) := box30308_10_gram5_rightRows.map Grid.ofRows
private theorem box30308_10_gram5_right_eq : splitChild? row30308Orientation.signs box30308_10_gram5_run0 0 0 7 11 (46685152228993) true = box30308_10_gram5_right := by decide +kernel

private def box30308_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_10_gram5_left.bind (run row30308Orientation.signs 10 0xb32121303120321031ba21baa3b7a2b732b7b276))).map Grid.toRows)
private def box30308_10_gram6_run0 : Option (Grid 12) := box30308_10_gram6_run0Rows.map Grid.ofRows
private theorem box30308_10_gram6_run0_eq : (box30308_10_gram5_left.bind (run row30308Orientation.signs 10 0xb32121303120321031ba21baa3b7a2b732b7b276)) = box30308_10_gram6_run0 := by decide +kernel

private theorem box30308_10_gram6_run : box30308_10_gram5_left.bind (run row30308Orientation.signs 10 0xb32121303120321031ba21baa3b7a2b732b7b276) = box30308_10_gram6_run0 :=
  box30308_10_gram6_run0_eq

def box30308_10_gram6 : Tree 12 := .close 10 0xb32121303120321031ba21baa3b7a2b732b7b276
private theorem box30308_10_gram6_checked : box30308_10_gram6.checkToFrom row30308Orientation.signs (fun _ => false) box30308_10_gram5_left = true :=
  Tree.checkToFrom_close_eq box30308_10_gram6_run (by decide +kernel)

private def box30308_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_10_gram5_right.bind (run row30308Orientation.signs 12 0x32b5b597b573957363a853a7a39796b7a3b793b763b7a2b7))).map Grid.toRows)
private def box30308_10_gram7_run0 : Option (Grid 12) := box30308_10_gram7_run0Rows.map Grid.ofRows
private theorem box30308_10_gram7_run0_eq : (box30308_10_gram5_right.bind (run row30308Orientation.signs 12 0x32b5b597b573957363a853a7a39796b7a3b793b763b7a2b7)) = box30308_10_gram7_run0 := by decide +kernel

private theorem box30308_10_gram7_run : box30308_10_gram5_right.bind (run row30308Orientation.signs 12 0x32b5b597b573957363a853a7a39796b7a3b793b763b7a2b7) = box30308_10_gram7_run0 :=
  box30308_10_gram7_run0_eq

private def box30308_10_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_10_gram7_run0 0 0 10 11 (94945605382629) false).map Grid.toRows)
private def box30308_10_gram7_left : Option (Grid 12) := box30308_10_gram7_leftRows.map Grid.ofRows
private theorem box30308_10_gram7_left_eq : splitChild? row30308Orientation.signs box30308_10_gram7_run0 0 0 10 11 (94945605382629) false = box30308_10_gram7_left := by decide +kernel

private def box30308_10_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_10_gram7_run0 0 0 10 11 (94945605382629) true).map Grid.toRows)
private def box30308_10_gram7_right : Option (Grid 12) := box30308_10_gram7_rightRows.map Grid.ofRows
private theorem box30308_10_gram7_right_eq : splitChild? row30308Orientation.signs box30308_10_gram7_run0 0 0 10 11 (94945605382629) true = box30308_10_gram7_right := by decide +kernel

private def box30308_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_10_gram7_left.bind (run row30308Orientation.signs 1 0xb5a7))).map Grid.toRows)
private def box30308_10_gram8_run0 : Option (Grid 12) := box30308_10_gram8_run0Rows.map Grid.ofRows
private theorem box30308_10_gram8_run0_eq : (box30308_10_gram7_left.bind (run row30308Orientation.signs 1 0xb5a7)) = box30308_10_gram8_run0 := by decide +kernel

private theorem box30308_10_gram8_run : box30308_10_gram7_left.bind (run row30308Orientation.signs 1 0xb5a7) = box30308_10_gram8_run0 :=
  box30308_10_gram8_run0_eq

def box30308_10_gram8 : Tree 12 := .close 1 0xb5a7
private theorem box30308_10_gram8_checked : box30308_10_gram8.checkToFrom row30308Orientation.signs (fun _ => false) box30308_10_gram7_left = true :=
  Tree.checkToFrom_close_eq box30308_10_gram8_run (by decide +kernel)

private def box30308_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_10_gram7_right.bind (run row30308Orientation.signs 13 0x21b5b1a5b194916361522130312065ba31ba21ba65b7b5a7b2a6))).map Grid.toRows)
private def box30308_10_gram9_run0 : Option (Grid 12) := box30308_10_gram9_run0Rows.map Grid.ofRows
private theorem box30308_10_gram9_run0_eq : (box30308_10_gram7_right.bind (run row30308Orientation.signs 13 0x21b5b1a5b194916361522130312065ba31ba21ba65b7b5a7b2a6)) = box30308_10_gram9_run0 := by decide +kernel

private theorem box30308_10_gram9_run : box30308_10_gram7_right.bind (run row30308Orientation.signs 13 0x21b5b1a5b194916361522130312065ba31ba21ba65b7b5a7b2a6) = box30308_10_gram9_run0 :=
  box30308_10_gram9_run0_eq

def box30308_10_gram9 : Tree 12 := .close 13 0x21b5b1a5b194916361522130312065ba31ba21ba65b7b5a7b2a6
private theorem box30308_10_gram9_checked : box30308_10_gram9.checkToFrom row30308Orientation.signs (fun _ => false) box30308_10_gram7_right = true :=
  Tree.checkToFrom_close_eq box30308_10_gram9_run (by decide +kernel)

def box30308_10_gram7 : Tree 12 := .split 12 0x32b5b597b573957363a853a7a39796b7a3b793b763b7a2b7 10 11 (94945605382629) box30308_10_gram8 box30308_10_gram9
private theorem box30308_10_gram7_checked : box30308_10_gram7.checkToFrom row30308Orientation.signs (fun _ => false) box30308_10_gram5_right = true :=
  Tree.checkToFrom_split_eq box30308_10_gram7_run box30308_10_gram7_left_eq box30308_10_gram7_right_eq box30308_10_gram8_checked box30308_10_gram9_checked

def box30308_10_gram5 : Tree 12 := .split 1 0x86ba 7 11 (46685152228993) box30308_10_gram6 box30308_10_gram7
private theorem box30308_10_gram5_checked : box30308_10_gram5.checkToFrom row30308Orientation.signs (fun _ => false) box30308_10_gram3_right = true :=
  Tree.checkToFrom_split_eq box30308_10_gram5_run box30308_10_gram5_left_eq box30308_10_gram5_right_eq box30308_10_gram6_checked box30308_10_gram7_checked

def box30308_10_gram3 : Tree 12 := .split 1 0xb276 10 11 (72829797055200) box30308_10_gram4 box30308_10_gram5
private theorem box30308_10_gram3_checked : box30308_10_gram3.checkToFrom row30308Orientation.signs (fun _ => false) box30308_10_gram2_left = true :=
  Tree.checkToFrom_split_eq box30308_10_gram3_run box30308_10_gram3_left_eq box30308_10_gram3_right_eq box30308_10_gram4_checked box30308_10_gram5_checked

private def box30308_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_10_gram2_right.bind (run row30308Orientation.signs 4 0xb597a397957393b7))).map Grid.toRows)
private def box30308_10_gram10_run0 : Option (Grid 12) := box30308_10_gram10_run0Rows.map Grid.ofRows
private theorem box30308_10_gram10_run0_eq : (box30308_10_gram2_right.bind (run row30308Orientation.signs 4 0xb597a397957393b7)) = box30308_10_gram10_run0 := by decide +kernel

private theorem box30308_10_gram10_run : box30308_10_gram2_right.bind (run row30308Orientation.signs 4 0xb597a397957393b7) = box30308_10_gram10_run0 :=
  box30308_10_gram10_run0_eq

private def box30308_10_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_10_gram10_run0 0 0 10 11 (72829797055200) false).map Grid.toRows)
private def box30308_10_gram10_left : Option (Grid 12) := box30308_10_gram10_leftRows.map Grid.ofRows
private theorem box30308_10_gram10_left_eq : splitChild? row30308Orientation.signs box30308_10_gram10_run0 0 0 10 11 (72829797055200) false = box30308_10_gram10_left := by decide +kernel

private def box30308_10_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_10_gram10_run0 0 0 10 11 (72829797055200) true).map Grid.toRows)
private def box30308_10_gram10_right : Option (Grid 12) := box30308_10_gram10_rightRows.map Grid.ofRows
private theorem box30308_10_gram10_right_eq : splitChild? row30308Orientation.signs box30308_10_gram10_run0 0 0 10 11 (72829797055200) true = box30308_10_gram10_right := by decide +kernel

private def box30308_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_10_gram10_left.bind (run row30308Orientation.signs 6 0xba4343baa4b943b9b4a9b4a8))).map Grid.toRows)
private def box30308_10_gram11_run0 : Option (Grid 12) := box30308_10_gram11_run0Rows.map Grid.ofRows
private theorem box30308_10_gram11_run0_eq : (box30308_10_gram10_left.bind (run row30308Orientation.signs 6 0xba4343baa4b943b9b4a9b4a8)) = box30308_10_gram11_run0 := by decide +kernel

private theorem box30308_10_gram11_run : box30308_10_gram10_left.bind (run row30308Orientation.signs 6 0xba4343baa4b943b9b4a9b4a8) = box30308_10_gram11_run0 :=
  box30308_10_gram11_run0_eq

def box30308_10_gram11 : Tree 12 := .close 6 0xba4343baa4b943b9b4a9b4a8
private theorem box30308_10_gram11_checked : box30308_10_gram11.checkToFrom row30308Orientation.signs (fun _ => false) box30308_10_gram10_left = true :=
  Tree.checkToFrom_close_eq box30308_10_gram11_run (by decide +kernel)

private def box30308_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_10_gram10_right.bind (run row30308Orientation.signs 2 0x63a886ba))).map Grid.toRows)
private def box30308_10_gram12_run0 : Option (Grid 12) := box30308_10_gram12_run0Rows.map Grid.ofRows
private theorem box30308_10_gram12_run0_eq : (box30308_10_gram10_right.bind (run row30308Orientation.signs 2 0x63a886ba)) = box30308_10_gram12_run0 := by decide +kernel

private theorem box30308_10_gram12_run : box30308_10_gram10_right.bind (run row30308Orientation.signs 2 0x63a886ba) = box30308_10_gram12_run0 :=
  box30308_10_gram12_run0_eq

private def box30308_10_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_10_gram12_run0 0 0 7 11 (91244018958479) false).map Grid.toRows)
private def box30308_10_gram12_left : Option (Grid 12) := box30308_10_gram12_leftRows.map Grid.ofRows
private theorem box30308_10_gram12_left_eq : splitChild? row30308Orientation.signs box30308_10_gram12_run0 0 0 7 11 (91244018958479) false = box30308_10_gram12_left := by decide +kernel

private def box30308_10_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_10_gram12_run0 0 0 7 11 (91244018958479) true).map Grid.toRows)
private def box30308_10_gram12_right : Option (Grid 12) := box30308_10_gram12_rightRows.map Grid.ofRows
private theorem box30308_10_gram12_right_eq : splitChild? row30308Orientation.signs box30308_10_gram12_run0 0 0 7 11 (91244018958479) true = box30308_10_gram12_right := by decide +kernel

private def box30308_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_10_gram12_left.bind (run row30308Orientation.signs 8 0x65b3b597a397957396b793b763b7b276))).map Grid.toRows)
private def box30308_10_gram13_run0 : Option (Grid 12) := box30308_10_gram13_run0Rows.map Grid.ofRows
private theorem box30308_10_gram13_run0_eq : (box30308_10_gram12_left.bind (run row30308Orientation.signs 8 0x65b3b597a397957396b793b763b7b276)) = box30308_10_gram13_run0 := by decide +kernel

private theorem box30308_10_gram13_run : box30308_10_gram12_left.bind (run row30308Orientation.signs 8 0x65b3b597a397957396b793b763b7b276) = box30308_10_gram13_run0 :=
  box30308_10_gram13_run0_eq

private def box30308_10_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_10_gram13_run0 0 0 10 11 (94945605382629) false).map Grid.toRows)
private def box30308_10_gram13_left : Option (Grid 12) := box30308_10_gram13_leftRows.map Grid.ofRows
private theorem box30308_10_gram13_left_eq : splitChild? row30308Orientation.signs box30308_10_gram13_run0 0 0 10 11 (94945605382629) false = box30308_10_gram13_left := by decide +kernel

private def box30308_10_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_10_gram13_run0 0 0 10 11 (94945605382629) true).map Grid.toRows)
private def box30308_10_gram13_right : Option (Grid 12) := box30308_10_gram13_rightRows.map Grid.ofRows
private theorem box30308_10_gram13_right_eq : splitChild? row30308Orientation.signs box30308_10_gram13_run0 0 0 10 11 (94945605382629) true = box30308_10_gram13_right := by decide +kernel

private def box30308_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_10_gram13_left.bind (run row30308Orientation.signs 2 0xb5a7b5a6))).map Grid.toRows)
private def box30308_10_gram14_run0 : Option (Grid 12) := box30308_10_gram14_run0Rows.map Grid.ofRows
private theorem box30308_10_gram14_run0_eq : (box30308_10_gram13_left.bind (run row30308Orientation.signs 2 0xb5a7b5a6)) = box30308_10_gram14_run0 := by decide +kernel

private theorem box30308_10_gram14_run : box30308_10_gram13_left.bind (run row30308Orientation.signs 2 0xb5a7b5a6) = box30308_10_gram14_run0 :=
  box30308_10_gram14_run0_eq

def box30308_10_gram14 : Tree 12 := .close 2 0xb5a7b5a6
private theorem box30308_10_gram14_checked : box30308_10_gram14.checkToFrom row30308Orientation.signs (fun _ => false) box30308_10_gram13_left = true :=
  Tree.checkToFrom_close_eq box30308_10_gram14_run (by decide +kernel)

private def box30308_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_10_gram13_right.bind (run row30308Orientation.signs 9 0x61977195615295b7b5a665b321bab3a8b5a6))).map Grid.toRows)
private def box30308_10_gram15_run0 : Option (Grid 12) := box30308_10_gram15_run0Rows.map Grid.ofRows
private theorem box30308_10_gram15_run0_eq : (box30308_10_gram13_right.bind (run row30308Orientation.signs 9 0x61977195615295b7b5a665b321bab3a8b5a6)) = box30308_10_gram15_run0 := by decide +kernel

private theorem box30308_10_gram15_run : box30308_10_gram13_right.bind (run row30308Orientation.signs 9 0x61977195615295b7b5a665b321bab3a8b5a6) = box30308_10_gram15_run0 :=
  box30308_10_gram15_run0_eq

private def box30308_10_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_10_gram15_run0 0 0 7 11 (80104302276107) false).map Grid.toRows)
private def box30308_10_gram15_left : Option (Grid 12) := box30308_10_gram15_leftRows.map Grid.ofRows
private theorem box30308_10_gram15_left_eq : splitChild? row30308Orientation.signs box30308_10_gram15_run0 0 0 7 11 (80104302276107) false = box30308_10_gram15_left := by decide +kernel

private def box30308_10_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_10_gram15_run0 0 0 7 11 (80104302276107) true).map Grid.toRows)
private def box30308_10_gram15_right : Option (Grid 12) := box30308_10_gram15_rightRows.map Grid.ofRows
private theorem box30308_10_gram15_right_eq : splitChild? row30308Orientation.signs box30308_10_gram15_run0 0 0 7 11 (80104302276107) true = box30308_10_gram15_right := by decide +kernel

private def box30308_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_10_gram15_left.bind (run row30308Orientation.signs 5 0x9175716261a996b795b7))).map Grid.toRows)
private def box30308_10_gram16_run0 : Option (Grid 12) := box30308_10_gram16_run0Rows.map Grid.ofRows
private theorem box30308_10_gram16_run0_eq : (box30308_10_gram15_left.bind (run row30308Orientation.signs 5 0x9175716261a996b795b7)) = box30308_10_gram16_run0 := by decide +kernel

private theorem box30308_10_gram16_run : box30308_10_gram15_left.bind (run row30308Orientation.signs 5 0x9175716261a996b795b7) = box30308_10_gram16_run0 :=
  box30308_10_gram16_run0_eq

def box30308_10_gram16 : Tree 12 := .close 5 0x9175716261a996b795b7
private theorem box30308_10_gram16_checked : box30308_10_gram16.checkToFrom row30308Orientation.signs (fun _ => false) box30308_10_gram15_left = true :=
  Tree.checkToFrom_close_eq box30308_10_gram16_run (by decide +kernel)

private def box30308_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_10_gram15_right.bind (run row30308Orientation.signs 5 0x9175716261a996b795b7))).map Grid.toRows)
private def box30308_10_gram17_run0 : Option (Grid 12) := box30308_10_gram17_run0Rows.map Grid.ofRows
private theorem box30308_10_gram17_run0_eq : (box30308_10_gram15_right.bind (run row30308Orientation.signs 5 0x9175716261a996b795b7)) = box30308_10_gram17_run0 := by decide +kernel

private theorem box30308_10_gram17_run : box30308_10_gram15_right.bind (run row30308Orientation.signs 5 0x9175716261a996b795b7) = box30308_10_gram17_run0 :=
  box30308_10_gram17_run0_eq

def box30308_10_gram17 : Tree 12 := .close 5 0x9175716261a996b795b7
private theorem box30308_10_gram17_checked : box30308_10_gram17.checkToFrom row30308Orientation.signs (fun _ => false) box30308_10_gram15_right = true :=
  Tree.checkToFrom_close_eq box30308_10_gram17_run (by decide +kernel)

def box30308_10_gram15 : Tree 12 := .split 9 0x61977195615295b7b5a665b321bab3a8b5a6 7 11 (80104302276107) box30308_10_gram16 box30308_10_gram17
private theorem box30308_10_gram15_checked : box30308_10_gram15.checkToFrom row30308Orientation.signs (fun _ => false) box30308_10_gram13_right = true :=
  Tree.checkToFrom_split_eq box30308_10_gram15_run box30308_10_gram15_left_eq box30308_10_gram15_right_eq box30308_10_gram16_checked box30308_10_gram17_checked

def box30308_10_gram13 : Tree 12 := .split 8 0x65b3b597a397957396b793b763b7b276 10 11 (94945605382629) box30308_10_gram14 box30308_10_gram15
private theorem box30308_10_gram13_checked : box30308_10_gram13.checkToFrom row30308Orientation.signs (fun _ => false) box30308_10_gram12_left = true :=
  Tree.checkToFrom_split_eq box30308_10_gram13_run box30308_10_gram13_left_eq box30308_10_gram13_right_eq box30308_10_gram14_checked box30308_10_gram15_checked

private def box30308_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_10_gram12_right.bind (run row30308Orientation.signs 24 0x76424271425174b964a964b854a742972197b48792767195917596b3875374b995b793b763b753b7b597b39795b3b573))).map Grid.toRows)
private def box30308_10_gram18_run0 : Option (Grid 12) := box30308_10_gram18_run0Rows.map Grid.ofRows
private theorem box30308_10_gram18_run0_eq : (box30308_10_gram12_right.bind (run row30308Orientation.signs 24 0x76424271425174b964a964b854a742972197b48792767195917596b3875374b995b793b763b753b7b597b39795b3b573)) = box30308_10_gram18_run0 := by decide +kernel

private theorem box30308_10_gram18_run : box30308_10_gram12_right.bind (run row30308Orientation.signs 24 0x76424271425174b964a964b854a742972197b48792767195917596b3875374b995b793b763b753b7b597b39795b3b573) = box30308_10_gram18_run0 :=
  box30308_10_gram18_run0_eq

def box30308_10_gram18 : Tree 12 := .close 24 0x76424271425174b964a964b854a742972197b48792767195917596b3875374b995b793b763b753b7b597b39795b3b573
private theorem box30308_10_gram18_checked : box30308_10_gram18.checkToFrom row30308Orientation.signs (fun _ => false) box30308_10_gram12_right = true :=
  Tree.checkToFrom_close_eq box30308_10_gram18_run (by decide +kernel)

def box30308_10_gram12 : Tree 12 := .split 2 0x63a886ba 7 11 (91244018958479) box30308_10_gram13 box30308_10_gram18
private theorem box30308_10_gram12_checked : box30308_10_gram12.checkToFrom row30308Orientation.signs (fun _ => false) box30308_10_gram10_right = true :=
  Tree.checkToFrom_split_eq box30308_10_gram12_run box30308_10_gram12_left_eq box30308_10_gram12_right_eq box30308_10_gram13_checked box30308_10_gram18_checked

def box30308_10_gram10 : Tree 12 := .split 4 0xb597a397957393b7 10 11 (72829797055200) box30308_10_gram11 box30308_10_gram12
private theorem box30308_10_gram10_checked : box30308_10_gram10.checkToFrom row30308Orientation.signs (fun _ => false) box30308_10_gram2_right = true :=
  Tree.checkToFrom_split_eq box30308_10_gram10_run box30308_10_gram10_left_eq box30308_10_gram10_right_eq box30308_10_gram11_checked box30308_10_gram12_checked

def box30308_10_gram2 : Tree 12 := .split 3 0xb194b4a8b1a8 7 11 (68964585593736) box30308_10_gram3 box30308_10_gram10
private theorem box30308_10_gram2_checked : box30308_10_gram2.checkToFrom row30308Orientation.signs (fun _ => false) box30308_10_gram1_left = true :=
  Tree.checkToFrom_split_eq box30308_10_gram2_run box30308_10_gram2_left_eq box30308_10_gram2_right_eq box30308_10_gram3_checked box30308_10_gram10_checked

private def box30308_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_10_gram1_right.bind (run row30308Orientation.signs 3 0xb194b4a9a2b6))).map Grid.toRows)
private def box30308_10_gram19_run0 : Option (Grid 12) := box30308_10_gram19_run0Rows.map Grid.ofRows
private theorem box30308_10_gram19_run0_eq : (box30308_10_gram1_right.bind (run row30308Orientation.signs 3 0xb194b4a9a2b6)) = box30308_10_gram19_run0 := by decide +kernel

private theorem box30308_10_gram19_run : box30308_10_gram1_right.bind (run row30308Orientation.signs 3 0xb194b4a9a2b6) = box30308_10_gram19_run0 :=
  box30308_10_gram19_run0_eq

private def box30308_10_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_10_gram19_run0 0 0 7 11 (68964585593736) false).map Grid.toRows)
private def box30308_10_gram19_left : Option (Grid 12) := box30308_10_gram19_leftRows.map Grid.ofRows
private theorem box30308_10_gram19_left_eq : splitChild? row30308Orientation.signs box30308_10_gram19_run0 0 0 7 11 (68964585593736) false = box30308_10_gram19_left := by decide +kernel

private def box30308_10_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_10_gram19_run0 0 0 7 11 (68964585593736) true).map Grid.toRows)
private def box30308_10_gram19_right : Option (Grid 12) := box30308_10_gram19_rightRows.map Grid.ofRows
private theorem box30308_10_gram19_right_eq : splitChild? row30308Orientation.signs box30308_10_gram19_run0 0 0 7 11 (68964585593736) true = box30308_10_gram19_right := by decide +kernel

private def box30308_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_10_gram19_left.bind (run row30308Orientation.signs 1 0xb276))).map Grid.toRows)
private def box30308_10_gram20_run0 : Option (Grid 12) := box30308_10_gram20_run0Rows.map Grid.ofRows
private theorem box30308_10_gram20_run0_eq : (box30308_10_gram19_left.bind (run row30308Orientation.signs 1 0xb276)) = box30308_10_gram20_run0 := by decide +kernel

private theorem box30308_10_gram20_run : box30308_10_gram19_left.bind (run row30308Orientation.signs 1 0xb276) = box30308_10_gram20_run0 :=
  box30308_10_gram20_run0_eq

private def box30308_10_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_10_gram20_run0 0 0 10 11 (161293030364916) false).map Grid.toRows)
private def box30308_10_gram20_left : Option (Grid 12) := box30308_10_gram20_leftRows.map Grid.ofRows
private theorem box30308_10_gram20_left_eq : splitChild? row30308Orientation.signs box30308_10_gram20_run0 0 0 10 11 (161293030364916) false = box30308_10_gram20_left := by decide +kernel

private def box30308_10_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_10_gram20_run0 0 0 10 11 (161293030364916) true).map Grid.toRows)
private def box30308_10_gram20_right : Option (Grid 12) := box30308_10_gram20_rightRows.map Grid.ofRows
private theorem box30308_10_gram20_right_eq : splitChild? row30308Orientation.signs box30308_10_gram20_run0 0 0 10 11 (161293030364916) true = box30308_10_gram20_right := by decide +kernel

private theorem box30308_10_gram21_run : box30308_10_gram20_left.bind (run row30308Orientation.signs 0 0x0) = box30308_10_gram20_left :=
  run_from_zero row30308Orientation.signs 0 box30308_10_gram20_left

private def box30308_10_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_10_gram20_left 0 0 7 11 (46685152228993) false).map Grid.toRows)
private def box30308_10_gram21_left : Option (Grid 12) := box30308_10_gram21_leftRows.map Grid.ofRows
private theorem box30308_10_gram21_left_eq : splitChild? row30308Orientation.signs box30308_10_gram20_left 0 0 7 11 (46685152228993) false = box30308_10_gram21_left := by decide +kernel

private def box30308_10_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_10_gram20_left 0 0 7 11 (46685152228993) true).map Grid.toRows)
private def box30308_10_gram21_right : Option (Grid 12) := box30308_10_gram21_rightRows.map Grid.ofRows
private theorem box30308_10_gram21_right_eq : splitChild? row30308Orientation.signs box30308_10_gram20_left 0 0 7 11 (46685152228993) true = box30308_10_gram21_right := by decide +kernel

private def box30308_10_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_10_gram21_left.bind (run row30308Orientation.signs 8 0x327032b76032b3a8a3b763b732b7b276))).map Grid.toRows)
private def box30308_10_gram22_run0 : Option (Grid 12) := box30308_10_gram22_run0Rows.map Grid.ofRows
private theorem box30308_10_gram22_run0_eq : (box30308_10_gram21_left.bind (run row30308Orientation.signs 8 0x327032b76032b3a8a3b763b732b7b276)) = box30308_10_gram22_run0 := by decide +kernel

private theorem box30308_10_gram22_run : box30308_10_gram21_left.bind (run row30308Orientation.signs 8 0x327032b76032b3a8a3b763b732b7b276) = box30308_10_gram22_run0 :=
  box30308_10_gram22_run0_eq

private def box30308_10_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_10_gram22_run0 0 0 10 11 (139177222037487) false).map Grid.toRows)
private def box30308_10_gram22_left : Option (Grid 12) := box30308_10_gram22_leftRows.map Grid.ofRows
private theorem box30308_10_gram22_left_eq : splitChild? row30308Orientation.signs box30308_10_gram22_run0 0 0 10 11 (139177222037487) false = box30308_10_gram22_left := by decide +kernel

private def box30308_10_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_10_gram22_run0 0 0 10 11 (139177222037487) true).map Grid.toRows)
private def box30308_10_gram22_right : Option (Grid 12) := box30308_10_gram22_rightRows.map Grid.ofRows
private theorem box30308_10_gram22_right_eq : splitChild? row30308Orientation.signs box30308_10_gram22_run0 0 0 10 11 (139177222037487) true = box30308_10_gram22_right := by decide +kernel

private def box30308_10_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_10_gram22_left.bind (run row30308Orientation.signs 11 0xb1a5b17571b2213031ba21bab1a8a3b7a2b7b5a7b5a6))).map Grid.toRows)
private def box30308_10_gram23_run0 : Option (Grid 12) := box30308_10_gram23_run0Rows.map Grid.ofRows
private theorem box30308_10_gram23_run0_eq : (box30308_10_gram22_left.bind (run row30308Orientation.signs 11 0xb1a5b17571b2213031ba21bab1a8a3b7a2b7b5a7b5a6)) = box30308_10_gram23_run0 := by decide +kernel

private theorem box30308_10_gram23_run : box30308_10_gram22_left.bind (run row30308Orientation.signs 11 0xb1a5b17571b2213031ba21bab1a8a3b7a2b7b5a7b5a6) = box30308_10_gram23_run0 :=
  box30308_10_gram23_run0_eq

def box30308_10_gram23 : Tree 12 := .close 11 0xb1a5b17571b2213031ba21bab1a8a3b7a2b7b5a7b5a6
private theorem box30308_10_gram23_checked : box30308_10_gram23.checkToFrom row30308Orientation.signs (fun _ => false) box30308_10_gram22_left = true :=
  Tree.checkToFrom_close_eq box30308_10_gram23_run (by decide +kernel)

private def box30308_10_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_10_gram22_right.bind (run row30308Orientation.signs 24 0xb19491b3b153b132b120312093b732b7b5a691a465b321b3b073b063312021bab4a9b1a9a4b8b3a8a3b7b5a7a2b6b5a6))).map Grid.toRows)
private def box30308_10_gram24_run0 : Option (Grid 12) := box30308_10_gram24_run0Rows.map Grid.ofRows
private theorem box30308_10_gram24_run0_eq : (box30308_10_gram22_right.bind (run row30308Orientation.signs 24 0xb19491b3b153b132b120312093b732b7b5a691a465b321b3b073b063312021bab4a9b1a9a4b8b3a8a3b7b5a7a2b6b5a6)) = box30308_10_gram24_run0 := by decide +kernel

private theorem box30308_10_gram24_run : box30308_10_gram22_right.bind (run row30308Orientation.signs 24 0xb19491b3b153b132b120312093b732b7b5a691a465b321b3b073b063312021bab4a9b1a9a4b8b3a8a3b7b5a7a2b6b5a6) = box30308_10_gram24_run0 :=
  box30308_10_gram24_run0_eq

def box30308_10_gram24 : Tree 12 := .close 24 0xb19491b3b153b132b120312093b732b7b5a691a465b321b3b073b063312021bab4a9b1a9a4b8b3a8a3b7b5a7a2b6b5a6
private theorem box30308_10_gram24_checked : box30308_10_gram24.checkToFrom row30308Orientation.signs (fun _ => false) box30308_10_gram22_right = true :=
  Tree.checkToFrom_close_eq box30308_10_gram24_run (by decide +kernel)

def box30308_10_gram22 : Tree 12 := .split 8 0x327032b76032b3a8a3b763b732b7b276 10 11 (139177222037487) box30308_10_gram23 box30308_10_gram24
private theorem box30308_10_gram22_checked : box30308_10_gram22.checkToFrom row30308Orientation.signs (fun _ => false) box30308_10_gram21_left = true :=
  Tree.checkToFrom_split_eq box30308_10_gram22_run box30308_10_gram22_left_eq box30308_10_gram22_right_eq box30308_10_gram23_checked box30308_10_gram24_checked

private def box30308_10_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_10_gram21_right.bind (run row30308Orientation.signs 18 0x619765b392b33270b59771b39573706331a993b763b732b79276b573b3a896b7a3b792b7))).map Grid.toRows)
private def box30308_10_gram25_run0 : Option (Grid 12) := box30308_10_gram25_run0Rows.map Grid.ofRows
private theorem box30308_10_gram25_run0_eq : (box30308_10_gram21_right.bind (run row30308Orientation.signs 18 0x619765b392b33270b59771b39573706331a993b763b732b79276b573b3a896b7a3b792b7)) = box30308_10_gram25_run0 := by decide +kernel

private theorem box30308_10_gram25_run : box30308_10_gram21_right.bind (run row30308Orientation.signs 18 0x619765b392b33270b59771b39573706331a993b763b732b79276b573b3a896b7a3b792b7) = box30308_10_gram25_run0 :=
  box30308_10_gram25_run0_eq

private def box30308_10_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_10_gram25_run0 0 0 10 11 (139177222037487) false).map Grid.toRows)
private def box30308_10_gram25_left : Option (Grid 12) := box30308_10_gram25_leftRows.map Grid.ofRows
private theorem box30308_10_gram25_left_eq : splitChild? row30308Orientation.signs box30308_10_gram25_run0 0 0 10 11 (139177222037487) false = box30308_10_gram25_left := by decide +kernel

private def box30308_10_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_10_gram25_run0 0 0 10 11 (139177222037487) true).map Grid.toRows)
private def box30308_10_gram25_right : Option (Grid 12) := box30308_10_gram25_rightRows.map Grid.ofRows
private theorem box30308_10_gram25_right_eq : splitChild? row30308Orientation.signs box30308_10_gram25_run0 0 0 10 11 (139177222037487) true = box30308_10_gram25_right := by decide +kernel

private def box30308_10_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_10_gram25_left.bind (run row30308Orientation.signs 28 0xb3212130321031b9b1a6b194619391636152312021ba6197b19471b391636152312021ba63a8b1a5b19491636152312086ba21a9a2b6b5a6))).map Grid.toRows)
private def box30308_10_gram26_run0 : Option (Grid 12) := box30308_10_gram26_run0Rows.map Grid.ofRows
private theorem box30308_10_gram26_run0_eq : (box30308_10_gram25_left.bind (run row30308Orientation.signs 28 0xb3212130321031b9b1a6b194619391636152312021ba6197b19471b391636152312021ba63a8b1a5b19491636152312086ba21a9a2b6b5a6)) = box30308_10_gram26_run0 := by decide +kernel

private theorem box30308_10_gram26_run : box30308_10_gram25_left.bind (run row30308Orientation.signs 28 0xb3212130321031b9b1a6b194619391636152312021ba6197b19471b391636152312021ba63a8b1a5b19491636152312086ba21a9a2b6b5a6) = box30308_10_gram26_run0 :=
  box30308_10_gram26_run0_eq

def box30308_10_gram26 : Tree 12 := .close 28 0xb3212130321031b9b1a6b194619391636152312021ba6197b19471b391636152312021ba63a8b1a5b19491636152312086ba21a9a2b6b5a6
private theorem box30308_10_gram26_checked : box30308_10_gram26.checkToFrom row30308Orientation.signs (fun _ => false) box30308_10_gram25_left = true :=
  Tree.checkToFrom_close_eq box30308_10_gram26_run (by decide +kernel)

private def box30308_10_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_10_gram25_right.bind (run row30308Orientation.signs 13 0x31b9b1a6b1a591a4b194619391636152312021a9a4b8b3a8a2b6))).map Grid.toRows)
private def box30308_10_gram27_run0 : Option (Grid 12) := box30308_10_gram27_run0Rows.map Grid.ofRows
private theorem box30308_10_gram27_run0_eq : (box30308_10_gram25_right.bind (run row30308Orientation.signs 13 0x31b9b1a6b1a591a4b194619391636152312021a9a4b8b3a8a2b6)) = box30308_10_gram27_run0 := by decide +kernel

private theorem box30308_10_gram27_run : box30308_10_gram25_right.bind (run row30308Orientation.signs 13 0x31b9b1a6b1a591a4b194619391636152312021a9a4b8b3a8a2b6) = box30308_10_gram27_run0 :=
  box30308_10_gram27_run0_eq

def box30308_10_gram27 : Tree 12 := .close 13 0x31b9b1a6b1a591a4b194619391636152312021a9a4b8b3a8a2b6
private theorem box30308_10_gram27_checked : box30308_10_gram27.checkToFrom row30308Orientation.signs (fun _ => false) box30308_10_gram25_right = true :=
  Tree.checkToFrom_close_eq box30308_10_gram27_run (by decide +kernel)

def box30308_10_gram25 : Tree 12 := .split 18 0x619765b392b33270b59771b39573706331a993b763b732b79276b573b3a896b7a3b792b7 10 11 (139177222037487) box30308_10_gram26 box30308_10_gram27
private theorem box30308_10_gram25_checked : box30308_10_gram25.checkToFrom row30308Orientation.signs (fun _ => false) box30308_10_gram21_right = true :=
  Tree.checkToFrom_split_eq box30308_10_gram25_run box30308_10_gram25_left_eq box30308_10_gram25_right_eq box30308_10_gram26_checked box30308_10_gram27_checked

def box30308_10_gram21 : Tree 12 := .split 0 0x0 7 11 (46685152228993) box30308_10_gram22 box30308_10_gram25
private theorem box30308_10_gram21_checked : box30308_10_gram21.checkToFrom row30308Orientation.signs (fun _ => false) box30308_10_gram20_left = true :=
  Tree.checkToFrom_split_eq box30308_10_gram21_run box30308_10_gram21_left_eq box30308_10_gram21_right_eq box30308_10_gram22_checked box30308_10_gram25_checked

private def box30308_10_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_10_gram20_right.bind (run row30308Orientation.signs 5 0x3270a4b8b4a9b3a8a3b7))).map Grid.toRows)
private def box30308_10_gram28_run0 : Option (Grid 12) := box30308_10_gram28_run0Rows.map Grid.ofRows
private theorem box30308_10_gram28_run0_eq : (box30308_10_gram20_right.bind (run row30308Orientation.signs 5 0x3270a4b8b4a9b3a8a3b7)) = box30308_10_gram28_run0 := by decide +kernel

private theorem box30308_10_gram28_run : box30308_10_gram20_right.bind (run row30308Orientation.signs 5 0x3270a4b8b4a9b3a8a3b7) = box30308_10_gram28_run0 :=
  box30308_10_gram28_run0_eq

private def box30308_10_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_10_gram28_run0 0 0 7 11 (46685152228993) false).map Grid.toRows)
private def box30308_10_gram28_left : Option (Grid 12) := box30308_10_gram28_leftRows.map Grid.ofRows
private theorem box30308_10_gram28_left_eq : splitChild? row30308Orientation.signs box30308_10_gram28_run0 0 0 7 11 (46685152228993) false = box30308_10_gram28_left := by decide +kernel

private def box30308_10_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_10_gram28_run0 0 0 7 11 (46685152228993) true).map Grid.toRows)
private def box30308_10_gram28_right : Option (Grid 12) := box30308_10_gram28_rightRows.map Grid.ofRows
private theorem box30308_10_gram28_right_eq : splitChild? row30308Orientation.signs box30308_10_gram28_run0 0 0 7 11 (46685152228993) true = box30308_10_gram28_right := by decide +kernel

private def box30308_10_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_10_gram28_left.bind (run row30308Orientation.signs 32 0xb194915331b295b1b531b1a6b19461b3916331b26152b1323120b1a9b19421b395739163615293a1312021b33120b19421b33270312053a791a421b3706365a23120b1a921a9a9b796b793b763b792b732b7b5a7a2b6b276))).map Grid.toRows)
private def box30308_10_gram29_run0 : Option (Grid 12) := box30308_10_gram29_run0Rows.map Grid.ofRows
private theorem box30308_10_gram29_run0_eq : (box30308_10_gram28_left.bind (run row30308Orientation.signs 32 0xb194915331b295b1b531b1a6b19461b3916331b26152b1323120b1a9b19421b395739163615293a1312021b33120b19421b33270312053a791a421b3706365a23120b1a921a9a9b796b793b763b792b732b7b5a7a2b6b276)) = box30308_10_gram29_run0 := by decide +kernel

private def box30308_10_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_10_gram29_run0.bind (run row30308Orientation.signs 12 0xb194915331b295b1b531b1a6b19461b3916331b26152b132))).map Grid.toRows)
private def box30308_10_gram29_run32 : Option (Grid 12) := box30308_10_gram29_run32Rows.map Grid.ofRows
private theorem box30308_10_gram29_run32_eq : (box30308_10_gram29_run0.bind (run row30308Orientation.signs 12 0xb194915331b295b1b531b1a6b19461b3916331b26152b132)) = box30308_10_gram29_run32 := by decide +kernel

private theorem box30308_10_gram29_run : box30308_10_gram28_left.bind (run row30308Orientation.signs 44 0xb194915331b295b1b531b1a6b19461b3916331b26152b1323120b1a9b19421b395739163615293a1312021b33120b19421b33270312053a791a421b3706365a23120b1a921a9a9b796b793b763b792b732b7b5a7a2b6b276) = box30308_10_gram29_run32 :=
  run_from_eq row30308Orientation.signs 32 12 0xb194915331b295b1b531b1a6b19461b3916331b26152b1323120b1a9b19421b395739163615293a1312021b33120b19421b33270312053a791a421b3706365a23120b1a921a9a9b796b793b763b792b732b7b5a7a2b6b276 box30308_10_gram29_run0_eq (box30308_10_gram29_run32_eq)

def box30308_10_gram29 : Tree 12 := .close 44 0xb194915331b295b1b531b1a6b19461b3916331b26152b1323120b1a9b19421b395739163615293a1312021b33120b19421b33270312053a791a421b3706365a23120b1a921a9a9b796b793b763b792b732b7b5a7a2b6b276
private theorem box30308_10_gram29_checked : box30308_10_gram29.checkToFrom row30308Orientation.signs (fun _ => false) box30308_10_gram28_left = true :=
  Tree.checkToFrom_close_eq box30308_10_gram29_run (by decide +kernel)

private def box30308_10_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_10_gram28_right.bind (run row30308Orientation.signs 1 0xb0a7))).map Grid.toRows)
private def box30308_10_gram30_run0 : Option (Grid 12) := box30308_10_gram30_run0Rows.map Grid.ofRows
private theorem box30308_10_gram30_run0_eq : (box30308_10_gram28_right.bind (run row30308Orientation.signs 1 0xb0a7)) = box30308_10_gram30_run0 := by decide +kernel

private theorem box30308_10_gram30_run : box30308_10_gram28_right.bind (run row30308Orientation.signs 1 0xb0a7) = box30308_10_gram30_run0 :=
  box30308_10_gram30_run0_eq

def box30308_10_gram30 : Tree 12 := .close 1 0xb0a7
private theorem box30308_10_gram30_checked : box30308_10_gram30.checkToFrom row30308Orientation.signs (fun _ => false) box30308_10_gram28_right = true :=
  Tree.checkToFrom_close_eq box30308_10_gram30_run (by decide +kernel)

def box30308_10_gram28 : Tree 12 := .split 5 0x3270a4b8b4a9b3a8a3b7 7 11 (46685152228993) box30308_10_gram29 box30308_10_gram30
private theorem box30308_10_gram28_checked : box30308_10_gram28.checkToFrom row30308Orientation.signs (fun _ => false) box30308_10_gram20_right = true :=
  Tree.checkToFrom_split_eq box30308_10_gram28_run box30308_10_gram28_left_eq box30308_10_gram28_right_eq box30308_10_gram29_checked box30308_10_gram30_checked

def box30308_10_gram20 : Tree 12 := .split 1 0xb276 10 11 (161293030364916) box30308_10_gram21 box30308_10_gram28
private theorem box30308_10_gram20_checked : box30308_10_gram20.checkToFrom row30308Orientation.signs (fun _ => false) box30308_10_gram19_left = true :=
  Tree.checkToFrom_split_eq box30308_10_gram20_run box30308_10_gram20_left_eq box30308_10_gram20_right_eq box30308_10_gram21_checked box30308_10_gram28_checked

private def box30308_10_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_10_gram19_right.bind (run row30308Orientation.signs 12 0x86baba73b59795b3b57393b72153b3a8a3b763b7b5a7ba76))).map Grid.toRows)
private def box30308_10_gram31_run0 : Option (Grid 12) := box30308_10_gram31_run0Rows.map Grid.ofRows
private theorem box30308_10_gram31_run0_eq : (box30308_10_gram19_right.bind (run row30308Orientation.signs 12 0x86baba73b59795b3b57393b72153b3a8a3b763b7b5a7ba76)) = box30308_10_gram31_run0 := by decide +kernel

private theorem box30308_10_gram31_run : box30308_10_gram19_right.bind (run row30308Orientation.signs 12 0x86baba73b59795b3b57393b72153b3a8a3b763b7b5a7ba76) = box30308_10_gram31_run0 :=
  box30308_10_gram31_run0_eq

private def box30308_10_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_10_gram31_run0 0 0 10 11 (143254539469219) false).map Grid.toRows)
private def box30308_10_gram31_left : Option (Grid 12) := box30308_10_gram31_leftRows.map Grid.ofRows
private theorem box30308_10_gram31_left_eq : splitChild? row30308Orientation.signs box30308_10_gram31_run0 0 0 10 11 (143254539469219) false = box30308_10_gram31_left := by decide +kernel

private def box30308_10_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_10_gram31_run0 0 0 10 11 (143254539469219) true).map Grid.toRows)
private def box30308_10_gram31_right : Option (Grid 12) := box30308_10_gram31_rightRows.map Grid.ofRows
private theorem box30308_10_gram31_right_eq : splitChild? row30308Orientation.signs box30308_10_gram31_run0 0 0 10 11 (143254539469219) true = box30308_10_gram31_right := by decide +kernel

private def box30308_10_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_10_gram31_left.bind (run row30308Orientation.signs 10 0x31a963a8927696b395b365b386ba63bab3a863a8))).map Grid.toRows)
private def box30308_10_gram32_run0 : Option (Grid 12) := box30308_10_gram32_run0Rows.map Grid.ofRows
private theorem box30308_10_gram32_run0_eq : (box30308_10_gram31_left.bind (run row30308Orientation.signs 10 0x31a963a8927696b395b365b386ba63bab3a863a8)) = box30308_10_gram32_run0 := by decide +kernel

private theorem box30308_10_gram32_run : box30308_10_gram31_left.bind (run row30308Orientation.signs 10 0x31a963a8927696b395b365b386ba63bab3a863a8) = box30308_10_gram32_run0 :=
  box30308_10_gram32_run0_eq

private def box30308_10_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_10_gram32_run0 0 0 7 11 (91244018958479) false).map Grid.toRows)
private def box30308_10_gram32_left : Option (Grid 12) := box30308_10_gram32_leftRows.map Grid.ofRows
private theorem box30308_10_gram32_left_eq : splitChild? row30308Orientation.signs box30308_10_gram32_run0 0 0 7 11 (91244018958479) false = box30308_10_gram32_left := by decide +kernel

private def box30308_10_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_10_gram32_run0 0 0 7 11 (91244018958479) true).map Grid.toRows)
private def box30308_10_gram32_right : Option (Grid 12) := box30308_10_gram32_rightRows.map Grid.ofRows
private theorem box30308_10_gram32_right_eq : splitChild? row30308Orientation.signs box30308_10_gram32_run0 0 0 7 11 (91244018958479) true = box30308_10_gram32_right := by decide +kernel

private def box30308_10_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_10_gram32_left.bind (run row30308Orientation.signs 27 0x9352953232b192a1a291923121303120321021a995b753a791a63196927632b5b1a596b3615221a993b763b792b7b5976197b27671b3))).map Grid.toRows)
private def box30308_10_gram33_run0 : Option (Grid 12) := box30308_10_gram33_run0Rows.map Grid.ofRows
private theorem box30308_10_gram33_run0_eq : (box30308_10_gram32_left.bind (run row30308Orientation.signs 27 0x9352953232b192a1a291923121303120321021a995b753a791a63196927632b5b1a596b3615221a993b763b792b7b5976197b27671b3)) = box30308_10_gram33_run0 := by decide +kernel

private theorem box30308_10_gram33_run : box30308_10_gram32_left.bind (run row30308Orientation.signs 27 0x9352953232b192a1a291923121303120321021a995b753a791a63196927632b5b1a596b3615221a993b763b792b7b5976197b27671b3) = box30308_10_gram33_run0 :=
  box30308_10_gram33_run0_eq

def box30308_10_gram33 : Tree 12 := .close 27 0x9352953232b192a1a291923121303120321021a995b753a791a63196927632b5b1a596b3615221a993b763b792b7b5976197b27671b3
private theorem box30308_10_gram33_checked : box30308_10_gram33.checkToFrom row30308Orientation.signs (fun _ => false) box30308_10_gram32_left = true :=
  Tree.checkToFrom_close_eq box30308_10_gram33_run (by decide +kernel)

private def box30308_10_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_10_gram32_right.bind (run row30308Orientation.signs 1 0xb0a7))).map Grid.toRows)
private def box30308_10_gram34_run0 : Option (Grid 12) := box30308_10_gram34_run0Rows.map Grid.ofRows
private theorem box30308_10_gram34_run0_eq : (box30308_10_gram32_right.bind (run row30308Orientation.signs 1 0xb0a7)) = box30308_10_gram34_run0 := by decide +kernel

private theorem box30308_10_gram34_run : box30308_10_gram32_right.bind (run row30308Orientation.signs 1 0xb0a7) = box30308_10_gram34_run0 :=
  box30308_10_gram34_run0_eq

def box30308_10_gram34 : Tree 12 := .close 1 0xb0a7
private theorem box30308_10_gram34_checked : box30308_10_gram34.checkToFrom row30308Orientation.signs (fun _ => false) box30308_10_gram32_right = true :=
  Tree.checkToFrom_close_eq box30308_10_gram34_run (by decide +kernel)

def box30308_10_gram32 : Tree 12 := .split 10 0x31a963a8927696b395b365b386ba63bab3a863a8 7 11 (91244018958479) box30308_10_gram33 box30308_10_gram34
private theorem box30308_10_gram32_checked : box30308_10_gram32.checkToFrom row30308Orientation.signs (fun _ => false) box30308_10_gram31_left = true :=
  Tree.checkToFrom_split_eq box30308_10_gram32_run box30308_10_gram32_left_eq box30308_10_gram32_right_eq box30308_10_gram33_checked box30308_10_gram34_checked

private def box30308_10_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_10_gram31_right.bind (run row30308Orientation.signs 1 0xb0a7))).map Grid.toRows)
private def box30308_10_gram35_run0 : Option (Grid 12) := box30308_10_gram35_run0Rows.map Grid.ofRows
private theorem box30308_10_gram35_run0_eq : (box30308_10_gram31_right.bind (run row30308Orientation.signs 1 0xb0a7)) = box30308_10_gram35_run0 := by decide +kernel

private theorem box30308_10_gram35_run : box30308_10_gram31_right.bind (run row30308Orientation.signs 1 0xb0a7) = box30308_10_gram35_run0 :=
  box30308_10_gram35_run0_eq

def box30308_10_gram35 : Tree 12 := .close 1 0xb0a7
private theorem box30308_10_gram35_checked : box30308_10_gram35.checkToFrom row30308Orientation.signs (fun _ => false) box30308_10_gram31_right = true :=
  Tree.checkToFrom_close_eq box30308_10_gram35_run (by decide +kernel)

def box30308_10_gram31 : Tree 12 := .split 12 0x86baba73b59795b3b57393b72153b3a8a3b763b7b5a7ba76 10 11 (143254539469219) box30308_10_gram32 box30308_10_gram35
private theorem box30308_10_gram31_checked : box30308_10_gram31.checkToFrom row30308Orientation.signs (fun _ => false) box30308_10_gram19_right = true :=
  Tree.checkToFrom_split_eq box30308_10_gram31_run box30308_10_gram31_left_eq box30308_10_gram31_right_eq box30308_10_gram32_checked box30308_10_gram35_checked

def box30308_10_gram19 : Tree 12 := .split 3 0xb194b4a9a2b6 7 11 (68964585593736) box30308_10_gram20 box30308_10_gram31
private theorem box30308_10_gram19_checked : box30308_10_gram19.checkToFrom row30308Orientation.signs (fun _ => false) box30308_10_gram1_right = true :=
  Tree.checkToFrom_split_eq box30308_10_gram19_run box30308_10_gram19_left_eq box30308_10_gram19_right_eq box30308_10_gram20_checked box30308_10_gram31_checked

def box30308_10_gram1 : Tree 12 := .split 0 0x0 10 11 (117061413710058) box30308_10_gram2 box30308_10_gram19
private theorem box30308_10_gram1_checked : box30308_10_gram1.checkToFrom row30308Orientation.signs (fun _ => false) box30308_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box30308_10_gram1_run box30308_10_gram1_left_eq box30308_10_gram1_right_eq box30308_10_gram2_checked box30308_10_gram19_checked

private def box30308_10_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_10_gram0_right.bind (run row30308Orientation.signs 1 0xb397))).map Grid.toRows)
private def box30308_10_gram36_run0 : Option (Grid 12) := box30308_10_gram36_run0Rows.map Grid.ofRows
private theorem box30308_10_gram36_run0_eq : (box30308_10_gram0_right.bind (run row30308Orientation.signs 1 0xb397)) = box30308_10_gram36_run0 := by decide +kernel

private theorem box30308_10_gram36_run : box30308_10_gram0_right.bind (run row30308Orientation.signs 1 0xb397) = box30308_10_gram36_run0 :=
  box30308_10_gram36_run0_eq

def box30308_10_gram36 : Tree 12 := .close 1 0xb397
private theorem box30308_10_gram36_checked : box30308_10_gram36.checkToFrom row30308Orientation.signs (fun _ => false) box30308_10_gram0_right = true :=
  Tree.checkToFrom_close_eq box30308_10_gram36_run (by decide +kernel)

def box30308_10_gram0 : Tree 12 := .split 4 0xba76a27691a46572 7 11 (113523452323222) box30308_10_gram1 box30308_10_gram36
private theorem box30308_10_gram0_checked : box30308_10_gram0.checkToFrom row30308Orientation.signs (fun _ => false) box30308_10_start = true :=
  Tree.checkToFrom_split_eq box30308_10_gram0_run box30308_10_gram0_left_eq box30308_10_gram0_right_eq box30308_10_gram1_checked box30308_10_gram36_checked

def box30308_10 : CoherenceTree 12 := .box box30308_10_gram0

theorem box30308_10_checked : box30308_10.withAngles row30308Pattern row30308Orientation.signs row30308Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30308Pattern) (s := row30308Orientation.signs) (cuts := row30308Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box30308_10_gram0)
    box30308_10_start_eq box30308_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
