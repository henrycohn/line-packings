module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part38.Row13283Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part38.Row13283Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 13283 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box13283_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row13283Pattern row13283Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box13283_5_start : Option (Grid 12) := box13283_5_startRows.map Grid.ofRows
private theorem box13283_5_start_eq : (some (angleStart row13283Pattern row13283Cuts (205635062673177, 206004498580110))) = box13283_5_start := by decide +kernel

private def box13283_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_5_start.bind (run row13283Orientation.signs 15 0x5062605221303210506260522130321040312130321043a5428595822130))).map Grid.toRows)
private def box13283_5_gram0_run0 : Option (Grid 12) := box13283_5_gram0_run0Rows.map Grid.ofRows
private theorem box13283_5_gram0_run0_eq : (box13283_5_start.bind (run row13283Orientation.signs 15 0x5062605221303210506260522130321040312130321043a5428595822130)) = box13283_5_gram0_run0 := by decide +kernel

private theorem box13283_5_gram0_run : box13283_5_start.bind (run row13283Orientation.signs 15 0x5062605221303210506260522130321040312130321043a5428595822130) = box13283_5_gram0_run0 :=
  box13283_5_gram0_run0_eq

private def box13283_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_5_gram0_run0 0 0 4 5 (112494026408898) false).map Grid.toRows)
private def box13283_5_gram0_left : Option (Grid 12) := box13283_5_gram0_leftRows.map Grid.ofRows
private theorem box13283_5_gram0_left_eq : splitChild? row13283Orientation.signs box13283_5_gram0_run0 0 0 4 5 (112494026408898) false = box13283_5_gram0_left := by decide +kernel

private def box13283_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_5_gram0_run0 0 0 4 5 (112494026408898) true).map Grid.toRows)
private def box13283_5_gram0_right : Option (Grid 12) := box13283_5_gram0_rightRows.map Grid.ofRows
private theorem box13283_5_gram0_right_eq : splitChild? row13283Orientation.signs box13283_5_gram0_run0 0 0 4 5 (112494026408898) true = box13283_5_gram0_right := by decide +kernel

private theorem box13283_5_gram1_run : box13283_5_gram0_left.bind (run row13283Orientation.signs 0 0x0) = box13283_5_gram0_left :=
  run_from_zero row13283Orientation.signs 0 box13283_5_gram0_left

private def box13283_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_5_gram0_left 0 0 4 6 (-112494026408898) false).map Grid.toRows)
private def box13283_5_gram1_left : Option (Grid 12) := box13283_5_gram1_leftRows.map Grid.ofRows
private theorem box13283_5_gram1_left_eq : splitChild? row13283Orientation.signs box13283_5_gram0_left 0 0 4 6 (-112494026408898) false = box13283_5_gram1_left := by decide +kernel

private def box13283_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_5_gram0_left 0 0 4 6 (-112494026408898) true).map Grid.toRows)
private def box13283_5_gram1_right : Option (Grid 12) := box13283_5_gram1_rightRows.map Grid.ofRows
private theorem box13283_5_gram1_right_eq : splitChild? row13283Orientation.signs box13283_5_gram0_left 0 0 4 6 (-112494026408898) true = box13283_5_gram1_right := by decide +kernel

private def box13283_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_5_gram1_left.bind (run row13283Orientation.signs 4 0x4031437174b68654))).map Grid.toRows)
private def box13283_5_gram2_run0 : Option (Grid 12) := box13283_5_gram2_run0Rows.map Grid.ofRows
private theorem box13283_5_gram2_run0_eq : (box13283_5_gram1_left.bind (run row13283Orientation.signs 4 0x4031437174b68654)) = box13283_5_gram2_run0 := by decide +kernel

private theorem box13283_5_gram2_run : box13283_5_gram1_left.bind (run row13283Orientation.signs 4 0x4031437174b68654) = box13283_5_gram2_run0 :=
  box13283_5_gram2_run0_eq

private def box13283_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_5_gram2_run0 0 0 4 5 (65738790323292) false).map Grid.toRows)
private def box13283_5_gram2_left : Option (Grid 12) := box13283_5_gram2_leftRows.map Grid.ofRows
private theorem box13283_5_gram2_left_eq : splitChild? row13283Orientation.signs box13283_5_gram2_run0 0 0 4 5 (65738790323292) false = box13283_5_gram2_left := by decide +kernel

private def box13283_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_5_gram2_run0 0 0 4 5 (65738790323292) true).map Grid.toRows)
private def box13283_5_gram2_right : Option (Grid 12) := box13283_5_gram2_rightRows.map Grid.ofRows
private theorem box13283_5_gram2_right_eq : splitChild? row13283Orientation.signs box13283_5_gram2_run0 0 0 4 5 (65738790323292) true = box13283_5_gram2_right := by decide +kernel

private theorem box13283_5_gram3_run : box13283_5_gram2_left.bind (run row13283Orientation.signs 0 0x0) = box13283_5_gram2_left :=
  run_from_zero row13283Orientation.signs 0 box13283_5_gram2_left

private def box13283_5_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_5_gram2_left 0 0 4 6 (-159249262494504) false).map Grid.toRows)
private def box13283_5_gram3_left : Option (Grid 12) := box13283_5_gram3_leftRows.map Grid.ofRows
private theorem box13283_5_gram3_left_eq : splitChild? row13283Orientation.signs box13283_5_gram2_left 0 0 4 6 (-159249262494504) false = box13283_5_gram3_left := by decide +kernel

private def box13283_5_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_5_gram2_left 0 0 4 6 (-159249262494504) true).map Grid.toRows)
private def box13283_5_gram3_right : Option (Grid 12) := box13283_5_gram3_rightRows.map Grid.ofRows
private theorem box13283_5_gram3_right_eq : splitChild? row13283Orientation.signs box13283_5_gram2_left 0 0 4 6 (-159249262494504) true = box13283_5_gram3_right := by decide +kernel

private def box13283_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_5_gram3_left.bind (run row13283Orientation.signs 27 0x65206098608580658694508484924082906250626052904140314285826586945084849240824371428074b68496426591a4a9648654))).map Grid.toRows)
private def box13283_5_gram4_run0 : Option (Grid 12) := box13283_5_gram4_run0Rows.map Grid.ofRows
private theorem box13283_5_gram4_run0_eq : (box13283_5_gram3_left.bind (run row13283Orientation.signs 27 0x65206098608580658694508484924082906250626052904140314285826586945084849240824371428074b68496426591a4a9648654)) = box13283_5_gram4_run0 := by decide +kernel

private theorem box13283_5_gram4_run : box13283_5_gram3_left.bind (run row13283Orientation.signs 27 0x65206098608580658694508484924082906250626052904140314285826586945084849240824371428074b68496426591a4a9648654) = box13283_5_gram4_run0 :=
  box13283_5_gram4_run0_eq

def box13283_5_gram4 : Tree 12 := .close 27 0x65206098608580658694508484924082906250626052904140314285826586945084849240824371428074b68496426591a4a9648654
private theorem box13283_5_gram4_checked : box13283_5_gram4.checkToFrom row13283Orientation.signs (fun _ => false) box13283_5_gram3_left = true :=
  Tree.checkToFrom_close_eq box13283_5_gram4_run (by decide +kernel)

private theorem box13283_5_gram5_run : box13283_5_gram3_right.bind (run row13283Orientation.signs 0 0x0) = box13283_5_gram3_right :=
  run_from_zero row13283Orientation.signs 0 box13283_5_gram3_right

private def box13283_5_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_5_gram3_right 0 0 4 5 (42361172280489) false).map Grid.toRows)
private def box13283_5_gram5_left : Option (Grid 12) := box13283_5_gram5_leftRows.map Grid.ofRows
private theorem box13283_5_gram5_left_eq : splitChild? row13283Orientation.signs box13283_5_gram3_right 0 0 4 5 (42361172280489) false = box13283_5_gram5_left := by decide +kernel

private def box13283_5_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_5_gram3_right 0 0 4 5 (42361172280489) true).map Grid.toRows)
private def box13283_5_gram5_right : Option (Grid 12) := box13283_5_gram5_rightRows.map Grid.ofRows
private theorem box13283_5_gram5_right_eq : splitChild? row13283Orientation.signs box13283_5_gram3_right 0 0 4 5 (42361172280489) true = box13283_5_gram5_right := by decide +kernel

private def box13283_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_5_gram5_left.bind (run row13283Orientation.signs 1 0x4265))).map Grid.toRows)
private def box13283_5_gram6_run0 : Option (Grid 12) := box13283_5_gram6_run0Rows.map Grid.ofRows
private theorem box13283_5_gram6_run0_eq : (box13283_5_gram5_left.bind (run row13283Orientation.signs 1 0x4265)) = box13283_5_gram6_run0 := by decide +kernel

private theorem box13283_5_gram6_run : box13283_5_gram5_left.bind (run row13283Orientation.signs 1 0x4265) = box13283_5_gram6_run0 :=
  box13283_5_gram6_run0_eq

private def box13283_5_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_5_gram6_run0 0 0 4 6 (-135871644451701) false).map Grid.toRows)
private def box13283_5_gram6_left : Option (Grid 12) := box13283_5_gram6_leftRows.map Grid.ofRows
private theorem box13283_5_gram6_left_eq : splitChild? row13283Orientation.signs box13283_5_gram6_run0 0 0 4 6 (-135871644451701) false = box13283_5_gram6_left := by decide +kernel

private def box13283_5_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_5_gram6_run0 0 0 4 6 (-135871644451701) true).map Grid.toRows)
private def box13283_5_gram6_right : Option (Grid 12) := box13283_5_gram6_rightRows.map Grid.ofRows
private theorem box13283_5_gram6_right_eq : splitChild? row13283Orientation.signs box13283_5_gram6_run0 0 0 4 6 (-135871644451701) true = box13283_5_gram6_right := by decide +kernel

private def box13283_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_5_gram6_left.bind (run row13283Orientation.signs 17 0x40855084805484925062605240314280431050848492408242a68496a2964265a964))).map Grid.toRows)
private def box13283_5_gram7_run0 : Option (Grid 12) := box13283_5_gram7_run0Rows.map Grid.ofRows
private theorem box13283_5_gram7_run0_eq : (box13283_5_gram6_left.bind (run row13283Orientation.signs 17 0x40855084805484925062605240314280431050848492408242a68496a2964265a964)) = box13283_5_gram7_run0 := by decide +kernel

private theorem box13283_5_gram7_run : box13283_5_gram6_left.bind (run row13283Orientation.signs 17 0x40855084805484925062605240314280431050848492408242a68496a2964265a964) = box13283_5_gram7_run0 :=
  box13283_5_gram7_run0_eq

def box13283_5_gram7 : Tree 12 := .close 17 0x40855084805484925062605240314280431050848492408242a68496a2964265a964
private theorem box13283_5_gram7_checked : box13283_5_gram7.checkToFrom row13283Orientation.signs (fun _ => false) box13283_5_gram6_left = true :=
  Tree.checkToFrom_close_eq box13283_5_gram7_run (by decide +kernel)

private def box13283_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_5_gram6_right.bind (run row13283Orientation.signs 14 0x408584658694508484925042428084204265849242a68496a296a964))).map Grid.toRows)
private def box13283_5_gram8_run0 : Option (Grid 12) := box13283_5_gram8_run0Rows.map Grid.ofRows
private theorem box13283_5_gram8_run0_eq : (box13283_5_gram6_right.bind (run row13283Orientation.signs 14 0x408584658694508484925042428084204265849242a68496a296a964)) = box13283_5_gram8_run0 := by decide +kernel

private theorem box13283_5_gram8_run : box13283_5_gram6_right.bind (run row13283Orientation.signs 14 0x408584658694508484925042428084204265849242a68496a296a964) = box13283_5_gram8_run0 :=
  box13283_5_gram8_run0_eq

def box13283_5_gram8 : Tree 12 := .close 14 0x408584658694508484925042428084204265849242a68496a296a964
private theorem box13283_5_gram8_checked : box13283_5_gram8.checkToFrom row13283Orientation.signs (fun _ => false) box13283_5_gram6_right = true :=
  Tree.checkToFrom_close_eq box13283_5_gram8_run (by decide +kernel)

def box13283_5_gram6 : Tree 12 := .split 1 0x4265 4 6 (-135871644451701) box13283_5_gram7 box13283_5_gram8
private theorem box13283_5_gram6_checked : box13283_5_gram6.checkToFrom row13283Orientation.signs (fun _ => false) box13283_5_gram5_left = true :=
  Tree.checkToFrom_split_eq box13283_5_gram6_run box13283_5_gram6_left_eq box13283_5_gram6_right_eq box13283_5_gram7_checked box13283_5_gram8_checked

private def box13283_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_5_gram5_right.bind (run row13283Orientation.signs 6 0x84924031849643a542854265))).map Grid.toRows)
private def box13283_5_gram9_run0 : Option (Grid 12) := box13283_5_gram9_run0Rows.map Grid.ofRows
private theorem box13283_5_gram9_run0_eq : (box13283_5_gram5_right.bind (run row13283Orientation.signs 6 0x84924031849643a542854265)) = box13283_5_gram9_run0 := by decide +kernel

private theorem box13283_5_gram9_run : box13283_5_gram5_right.bind (run row13283Orientation.signs 6 0x84924031849643a542854265) = box13283_5_gram9_run0 :=
  box13283_5_gram9_run0_eq

private def box13283_5_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_5_gram9_run0 0 0 4 6 (-135871644451701) false).map Grid.toRows)
private def box13283_5_gram9_left : Option (Grid 12) := box13283_5_gram9_leftRows.map Grid.ofRows
private theorem box13283_5_gram9_left_eq : splitChild? row13283Orientation.signs box13283_5_gram9_run0 0 0 4 6 (-135871644451701) false = box13283_5_gram9_left := by decide +kernel

private def box13283_5_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_5_gram9_run0 0 0 4 6 (-135871644451701) true).map Grid.toRows)
private def box13283_5_gram9_right : Option (Grid 12) := box13283_5_gram9_rightRows.map Grid.ofRows
private theorem box13283_5_gram9_right_eq : splitChild? row13283Orientation.signs box13283_5_gram9_run0 0 0 4 6 (-135871644451701) true = box13283_5_gram9_right := by decide +kernel

private def box13283_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_5_gram9_left.bind (run row13283Orientation.signs 19 0x3120329882658694219493849184825484924371428074b642a68496a295426595a4a9648654))).map Grid.toRows)
private def box13283_5_gram10_run0 : Option (Grid 12) := box13283_5_gram10_run0Rows.map Grid.ofRows
private theorem box13283_5_gram10_run0_eq : (box13283_5_gram9_left.bind (run row13283Orientation.signs 19 0x3120329882658694219493849184825484924371428074b642a68496a295426595a4a9648654)) = box13283_5_gram10_run0 := by decide +kernel

private theorem box13283_5_gram10_run : box13283_5_gram9_left.bind (run row13283Orientation.signs 19 0x3120329882658694219493849184825484924371428074b642a68496a295426595a4a9648654) = box13283_5_gram10_run0 :=
  box13283_5_gram10_run0_eq

def box13283_5_gram10 : Tree 12 := .close 19 0x3120329882658694219493849184825484924371428074b642a68496a295426595a4a9648654
private theorem box13283_5_gram10_checked : box13283_5_gram10.checkToFrom row13283Orientation.signs (fun _ => false) box13283_5_gram9_left = true :=
  Tree.checkToFrom_close_eq box13283_5_gram10_run (by decide +kernel)

private theorem box13283_5_gram11_run : box13283_5_gram9_right.bind (run row13283Orientation.signs 0 0x0) = box13283_5_gram9_right :=
  run_from_zero row13283Orientation.signs 0 box13283_5_gram9_right

private def box13283_5_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_5_gram9_right 0 0 4 5 (54049981301890) false).map Grid.toRows)
private def box13283_5_gram11_left : Option (Grid 12) := box13283_5_gram11_leftRows.map Grid.ofRows
private theorem box13283_5_gram11_left_eq : splitChild? row13283Orientation.signs box13283_5_gram9_right 0 0 4 5 (54049981301890) false = box13283_5_gram11_left := by decide +kernel

private def box13283_5_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_5_gram9_right 0 0 4 5 (54049981301890) true).map Grid.toRows)
private def box13283_5_gram11_right : Option (Grid 12) := box13283_5_gram11_rightRows.map Grid.ofRows
private theorem box13283_5_gram11_right_eq : splitChild? row13283Orientation.signs box13283_5_gram9_right 0 0 4 5 (54049981301890) true = box13283_5_gram11_right := by decide +kernel

private def box13283_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_5_gram11_left.bind (run row13283Orientation.signs 4 0x4082428084204265))).map Grid.toRows)
private def box13283_5_gram12_run0 : Option (Grid 12) := box13283_5_gram12_run0Rows.map Grid.ofRows
private theorem box13283_5_gram12_run0_eq : (box13283_5_gram11_left.bind (run row13283Orientation.signs 4 0x4082428084204265)) = box13283_5_gram12_run0 := by decide +kernel

private theorem box13283_5_gram12_run : box13283_5_gram11_left.bind (run row13283Orientation.signs 4 0x4082428084204265) = box13283_5_gram12_run0 :=
  box13283_5_gram12_run0_eq

def box13283_5_gram12 : Tree 12 := .close 4 0x4082428084204265
private theorem box13283_5_gram12_checked : box13283_5_gram12.checkToFrom row13283Orientation.signs (fun _ => false) box13283_5_gram11_left = true :=
  Tree.checkToFrom_close_eq box13283_5_gram12_run (by decide +kernel)

private def box13283_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_5_gram11_right.bind (run row13283Orientation.signs 14 0x40855084849240825062605240314280431050848492408242854265))).map Grid.toRows)
private def box13283_5_gram13_run0 : Option (Grid 12) := box13283_5_gram13_run0Rows.map Grid.ofRows
private theorem box13283_5_gram13_run0_eq : (box13283_5_gram11_right.bind (run row13283Orientation.signs 14 0x40855084849240825062605240314280431050848492408242854265)) = box13283_5_gram13_run0 := by decide +kernel

private theorem box13283_5_gram13_run : box13283_5_gram11_right.bind (run row13283Orientation.signs 14 0x40855084849240825062605240314280431050848492408242854265) = box13283_5_gram13_run0 :=
  box13283_5_gram13_run0_eq

def box13283_5_gram13 : Tree 12 := .close 14 0x40855084849240825062605240314280431050848492408242854265
private theorem box13283_5_gram13_checked : box13283_5_gram13.checkToFrom row13283Orientation.signs (fun _ => false) box13283_5_gram11_right = true :=
  Tree.checkToFrom_close_eq box13283_5_gram13_run (by decide +kernel)

def box13283_5_gram11 : Tree 12 := .split 0 0x0 4 5 (54049981301890) box13283_5_gram12 box13283_5_gram13
private theorem box13283_5_gram11_checked : box13283_5_gram11.checkToFrom row13283Orientation.signs (fun _ => false) box13283_5_gram9_right = true :=
  Tree.checkToFrom_split_eq box13283_5_gram11_run box13283_5_gram11_left_eq box13283_5_gram11_right_eq box13283_5_gram12_checked box13283_5_gram13_checked

def box13283_5_gram9 : Tree 12 := .split 6 0x84924031849643a542854265 4 6 (-135871644451701) box13283_5_gram10 box13283_5_gram11
private theorem box13283_5_gram9_checked : box13283_5_gram9.checkToFrom row13283Orientation.signs (fun _ => false) box13283_5_gram5_right = true :=
  Tree.checkToFrom_split_eq box13283_5_gram9_run box13283_5_gram9_left_eq box13283_5_gram9_right_eq box13283_5_gram10_checked box13283_5_gram11_checked

def box13283_5_gram5 : Tree 12 := .split 0 0x0 4 5 (42361172280489) box13283_5_gram6 box13283_5_gram9
private theorem box13283_5_gram5_checked : box13283_5_gram5.checkToFrom row13283Orientation.signs (fun _ => false) box13283_5_gram3_right = true :=
  Tree.checkToFrom_split_eq box13283_5_gram5_run box13283_5_gram5_left_eq box13283_5_gram5_right_eq box13283_5_gram6_checked box13283_5_gram9_checked

def box13283_5_gram3 : Tree 12 := .split 0 0x0 4 6 (-159249262494504) box13283_5_gram4 box13283_5_gram5
private theorem box13283_5_gram3_checked : box13283_5_gram3.checkToFrom row13283Orientation.signs (fun _ => false) box13283_5_gram2_left = true :=
  Tree.checkToFrom_split_eq box13283_5_gram3_run box13283_5_gram3_left_eq box13283_5_gram3_right_eq box13283_5_gram4_checked box13283_5_gram5_checked

private def box13283_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_5_gram2_right.bind (run row13283Orientation.signs 3 0x428542658654))).map Grid.toRows)
private def box13283_5_gram14_run0 : Option (Grid 12) := box13283_5_gram14_run0Rows.map Grid.ofRows
private theorem box13283_5_gram14_run0_eq : (box13283_5_gram2_right.bind (run row13283Orientation.signs 3 0x428542658654)) = box13283_5_gram14_run0 := by decide +kernel

private theorem box13283_5_gram14_run : box13283_5_gram2_right.bind (run row13283Orientation.signs 3 0x428542658654) = box13283_5_gram14_run0 :=
  box13283_5_gram14_run0_eq

private def box13283_5_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_5_gram14_run0 0 0 4 6 (-152639706166497) false).map Grid.toRows)
private def box13283_5_gram14_left : Option (Grid 12) := box13283_5_gram14_leftRows.map Grid.ofRows
private theorem box13283_5_gram14_left_eq : splitChild? row13283Orientation.signs box13283_5_gram14_run0 0 0 4 6 (-152639706166497) false = box13283_5_gram14_left := by decide +kernel

private def box13283_5_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_5_gram14_run0 0 0 4 6 (-152639706166497) true).map Grid.toRows)
private def box13283_5_gram14_right : Option (Grid 12) := box13283_5_gram14_rightRows.map Grid.ofRows
private theorem box13283_5_gram14_right_eq : splitChild? row13283Orientation.signs box13283_5_gram14_run0 0 0 4 6 (-152639706166497) true = box13283_5_gram14_right := by decide +kernel

private def box13283_5_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_5_gram14_left.bind (run row13283Orientation.signs 1 0x6054))).map Grid.toRows)
private def box13283_5_gram15_run0 : Option (Grid 12) := box13283_5_gram15_run0Rows.map Grid.ofRows
private theorem box13283_5_gram15_run0_eq : (box13283_5_gram14_left.bind (run row13283Orientation.signs 1 0x6054)) = box13283_5_gram15_run0 := by decide +kernel

private theorem box13283_5_gram15_run : box13283_5_gram14_left.bind (run row13283Orientation.signs 1 0x6054) = box13283_5_gram15_run0 :=
  box13283_5_gram15_run0_eq

def box13283_5_gram15 : Tree 12 := .close 1 0x6054
private theorem box13283_5_gram15_checked : box13283_5_gram15.checkToFrom row13283Orientation.signs (fun _ => false) box13283_5_gram14_left = true :=
  Tree.checkToFrom_close_eq box13283_5_gram15_run (by decide +kernel)

private def box13283_5_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_5_gram14_right.bind (run row13283Orientation.signs 9 0x321021943284918484924280431040828496))).map Grid.toRows)
private def box13283_5_gram16_run0 : Option (Grid 12) := box13283_5_gram16_run0Rows.map Grid.ofRows
private theorem box13283_5_gram16_run0_eq : (box13283_5_gram14_right.bind (run row13283Orientation.signs 9 0x321021943284918484924280431040828496)) = box13283_5_gram16_run0 := by decide +kernel

private theorem box13283_5_gram16_run : box13283_5_gram14_right.bind (run row13283Orientation.signs 9 0x321021943284918484924280431040828496) = box13283_5_gram16_run0 :=
  box13283_5_gram16_run0_eq

def box13283_5_gram16 : Tree 12 := .close 9 0x321021943284918484924280431040828496
private theorem box13283_5_gram16_checked : box13283_5_gram16.checkToFrom row13283Orientation.signs (fun _ => false) box13283_5_gram14_right = true :=
  Tree.checkToFrom_close_eq box13283_5_gram16_run (by decide +kernel)

def box13283_5_gram14 : Tree 12 := .split 3 0x428542658654 4 6 (-152639706166497) box13283_5_gram15 box13283_5_gram16
private theorem box13283_5_gram14_checked : box13283_5_gram14.checkToFrom row13283Orientation.signs (fun _ => false) box13283_5_gram2_right = true :=
  Tree.checkToFrom_split_eq box13283_5_gram14_run box13283_5_gram14_left_eq box13283_5_gram14_right_eq box13283_5_gram15_checked box13283_5_gram16_checked

def box13283_5_gram2 : Tree 12 := .split 4 0x4031437174b68654 4 5 (65738790323292) box13283_5_gram3 box13283_5_gram14
private theorem box13283_5_gram2_checked : box13283_5_gram2.checkToFrom row13283Orientation.signs (fun _ => false) box13283_5_gram1_left = true :=
  Tree.checkToFrom_split_eq box13283_5_gram2_run box13283_5_gram2_left_eq box13283_5_gram2_right_eq box13283_5_gram3_checked box13283_5_gram14_checked

private theorem box13283_5_gram17_run : box13283_5_gram1_right.bind (run row13283Orientation.signs 0 0x0) = box13283_5_gram1_right :=
  run_from_zero row13283Orientation.signs 0 box13283_5_gram1_right

private def box13283_5_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_5_gram1_right 0 0 4 5 (65738790323292) false).map Grid.toRows)
private def box13283_5_gram17_left : Option (Grid 12) := box13283_5_gram17_leftRows.map Grid.ofRows
private theorem box13283_5_gram17_left_eq : splitChild? row13283Orientation.signs box13283_5_gram1_right 0 0 4 5 (65738790323292) false = box13283_5_gram17_left := by decide +kernel

private def box13283_5_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_5_gram1_right 0 0 4 5 (65738790323292) true).map Grid.toRows)
private def box13283_5_gram17_right : Option (Grid 12) := box13283_5_gram17_rightRows.map Grid.ofRows
private theorem box13283_5_gram17_right_eq : splitChild? row13283Orientation.signs box13283_5_gram1_right 0 0 4 5 (65738790323292) true = box13283_5_gram17_right := by decide +kernel

private theorem box13283_5_gram18_run : box13283_5_gram17_left.bind (run row13283Orientation.signs 0 0x0) = box13283_5_gram17_left :=
  run_from_zero row13283Orientation.signs 0 box13283_5_gram17_left

private def box13283_5_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_5_gram17_left 0 0 4 6 (-65738790323292) false).map Grid.toRows)
private def box13283_5_gram18_left : Option (Grid 12) := box13283_5_gram18_leftRows.map Grid.ofRows
private theorem box13283_5_gram18_left_eq : splitChild? row13283Orientation.signs box13283_5_gram17_left 0 0 4 6 (-65738790323292) false = box13283_5_gram18_left := by decide +kernel

private def box13283_5_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_5_gram17_left 0 0 4 6 (-65738790323292) true).map Grid.toRows)
private def box13283_5_gram18_right : Option (Grid 12) := box13283_5_gram18_rightRows.map Grid.ofRows
private theorem box13283_5_gram18_right_eq : splitChild? row13283Orientation.signs box13283_5_gram17_left 0 0 4 6 (-65738790323292) true = box13283_5_gram18_right := by decide +kernel

private def box13283_5_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_5_gram18_left.bind (run row13283Orientation.signs 1 0xa964))).map Grid.toRows)
private def box13283_5_gram19_run0 : Option (Grid 12) := box13283_5_gram19_run0Rows.map Grid.ofRows
private theorem box13283_5_gram19_run0_eq : (box13283_5_gram18_left.bind (run row13283Orientation.signs 1 0xa964)) = box13283_5_gram19_run0 := by decide +kernel

private theorem box13283_5_gram19_run : box13283_5_gram18_left.bind (run row13283Orientation.signs 1 0xa964) = box13283_5_gram19_run0 :=
  box13283_5_gram19_run0_eq

private def box13283_5_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_5_gram19_run0 0 0 4 5 (42361172280489) false).map Grid.toRows)
private def box13283_5_gram19_left : Option (Grid 12) := box13283_5_gram19_leftRows.map Grid.ofRows
private theorem box13283_5_gram19_left_eq : splitChild? row13283Orientation.signs box13283_5_gram19_run0 0 0 4 5 (42361172280489) false = box13283_5_gram19_left := by decide +kernel

private def box13283_5_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_5_gram19_run0 0 0 4 5 (42361172280489) true).map Grid.toRows)
private def box13283_5_gram19_right : Option (Grid 12) := box13283_5_gram19_rightRows.map Grid.ofRows
private theorem box13283_5_gram19_right_eq : splitChild? row13283Orientation.signs box13283_5_gram19_run0 0 0 4 5 (42361172280489) true = box13283_5_gram19_right := by decide +kernel

private def box13283_5_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_5_gram19_left.bind (run row13283Orientation.signs 23 0x506260525098906560549062506290414031431060546052405250424031431095644052504240314320426595a4))).map Grid.toRows)
private def box13283_5_gram20_run0 : Option (Grid 12) := box13283_5_gram20_run0Rows.map Grid.ofRows
private theorem box13283_5_gram20_run0_eq : (box13283_5_gram19_left.bind (run row13283Orientation.signs 23 0x506260525098906560549062506290414031431060546052405250424031431095644052504240314320426595a4)) = box13283_5_gram20_run0 := by decide +kernel

private theorem box13283_5_gram20_run : box13283_5_gram19_left.bind (run row13283Orientation.signs 23 0x506260525098906560549062506290414031431060546052405250424031431095644052504240314320426595a4) = box13283_5_gram20_run0 :=
  box13283_5_gram20_run0_eq

def box13283_5_gram20 : Tree 12 := .close 23 0x506260525098906560549062506290414031431060546052405250424031431095644052504240314320426595a4
private theorem box13283_5_gram20_checked : box13283_5_gram20.checkToFrom row13283Orientation.signs (fun _ => false) box13283_5_gram19_left = true :=
  Tree.checkToFrom_close_eq box13283_5_gram20_run (by decide +kernel)

private def box13283_5_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_5_gram19_right.bind (run row13283Orientation.signs 3 0x428595a451a4))).map Grid.toRows)
private def box13283_5_gram21_run0 : Option (Grid 12) := box13283_5_gram21_run0Rows.map Grid.ofRows
private theorem box13283_5_gram21_run0_eq : (box13283_5_gram19_right.bind (run row13283Orientation.signs 3 0x428595a451a4)) = box13283_5_gram21_run0 := by decide +kernel

private theorem box13283_5_gram21_run : box13283_5_gram19_right.bind (run row13283Orientation.signs 3 0x428595a451a4) = box13283_5_gram21_run0 :=
  box13283_5_gram21_run0_eq

private def box13283_5_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_5_gram21_run0 0 0 4 6 (-89116408366095) false).map Grid.toRows)
private def box13283_5_gram21_left : Option (Grid 12) := box13283_5_gram21_leftRows.map Grid.ofRows
private theorem box13283_5_gram21_left_eq : splitChild? row13283Orientation.signs box13283_5_gram21_run0 0 0 4 6 (-89116408366095) false = box13283_5_gram21_left := by decide +kernel

private def box13283_5_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_5_gram21_run0 0 0 4 6 (-89116408366095) true).map Grid.toRows)
private def box13283_5_gram21_right : Option (Grid 12) := box13283_5_gram21_rightRows.map Grid.ofRows
private theorem box13283_5_gram21_right_eq : splitChild? row13283Orientation.signs box13283_5_gram21_run0 0 0 4 6 (-89116408366095) true = box13283_5_gram21_right := by decide +kernel

private def box13283_5_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_5_gram21_left.bind (run row13283Orientation.signs 32 0x6520509890b66085b9a495a48694ba548654b05490626052b042504284329041403143212130321021b9b1a7849691b4b9a4ba648654b254b1545142ba964265a964))).map Grid.toRows)
private def box13283_5_gram22_run0 : Option (Grid 12) := box13283_5_gram22_run0Rows.map Grid.ofRows
private theorem box13283_5_gram22_run0_eq : (box13283_5_gram21_left.bind (run row13283Orientation.signs 32 0x6520509890b66085b9a495a48694ba548654b05490626052b042504284329041403143212130321021b9b1a7849691b4b9a4ba648654b254b1545142ba964265a964)) = box13283_5_gram22_run0 := by decide +kernel

private def box13283_5_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_5_gram22_run0.bind (run row13283Orientation.signs 1 0x6520))).map Grid.toRows)
private def box13283_5_gram22_run32 : Option (Grid 12) := box13283_5_gram22_run32Rows.map Grid.ofRows
private theorem box13283_5_gram22_run32_eq : (box13283_5_gram22_run0.bind (run row13283Orientation.signs 1 0x6520)) = box13283_5_gram22_run32 := by decide +kernel

private theorem box13283_5_gram22_run : box13283_5_gram21_left.bind (run row13283Orientation.signs 33 0x6520509890b66085b9a495a48694ba548654b05490626052b042504284329041403143212130321021b9b1a7849691b4b9a4ba648654b254b1545142ba964265a964) = box13283_5_gram22_run32 :=
  run_from_eq row13283Orientation.signs 32 1 0x6520509890b66085b9a495a48694ba548654b05490626052b042504284329041403143212130321021b9b1a7849691b4b9a4ba648654b254b1545142ba964265a964 box13283_5_gram22_run0_eq (box13283_5_gram22_run32_eq)

def box13283_5_gram22 : Tree 12 := .close 33 0x6520509890b66085b9a495a48694ba548654b05490626052b042504284329041403143212130321021b9b1a7849691b4b9a4ba648654b254b1545142ba964265a964
private theorem box13283_5_gram22_checked : box13283_5_gram22.checkToFrom row13283Orientation.signs (fun _ => false) box13283_5_gram21_left = true :=
  Tree.checkToFrom_close_eq box13283_5_gram22_run (by decide +kernel)

private def box13283_5_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_5_gram21_right.bind (run row13283Orientation.signs 20 0x90656054908290626052504290414031431091b4b9a4ba54b15440525142ba96a5964265a9649564))).map Grid.toRows)
private def box13283_5_gram23_run0 : Option (Grid 12) := box13283_5_gram23_run0Rows.map Grid.ofRows
private theorem box13283_5_gram23_run0_eq : (box13283_5_gram21_right.bind (run row13283Orientation.signs 20 0x90656054908290626052504290414031431091b4b9a4ba54b15440525142ba96a5964265a9649564)) = box13283_5_gram23_run0 := by decide +kernel

private theorem box13283_5_gram23_run : box13283_5_gram21_right.bind (run row13283Orientation.signs 20 0x90656054908290626052504290414031431091b4b9a4ba54b15440525142ba96a5964265a9649564) = box13283_5_gram23_run0 :=
  box13283_5_gram23_run0_eq

def box13283_5_gram23 : Tree 12 := .close 20 0x90656054908290626052504290414031431091b4b9a4ba54b15440525142ba96a5964265a9649564
private theorem box13283_5_gram23_checked : box13283_5_gram23.checkToFrom row13283Orientation.signs (fun _ => false) box13283_5_gram21_right = true :=
  Tree.checkToFrom_close_eq box13283_5_gram23_run (by decide +kernel)

def box13283_5_gram21 : Tree 12 := .split 3 0x428595a451a4 4 6 (-89116408366095) box13283_5_gram22 box13283_5_gram23
private theorem box13283_5_gram21_checked : box13283_5_gram21.checkToFrom row13283Orientation.signs (fun _ => false) box13283_5_gram19_right = true :=
  Tree.checkToFrom_split_eq box13283_5_gram21_run box13283_5_gram21_left_eq box13283_5_gram21_right_eq box13283_5_gram22_checked box13283_5_gram23_checked

def box13283_5_gram19 : Tree 12 := .split 1 0xa964 4 5 (42361172280489) box13283_5_gram20 box13283_5_gram21
private theorem box13283_5_gram19_checked : box13283_5_gram19.checkToFrom row13283Orientation.signs (fun _ => false) box13283_5_gram18_left = true :=
  Tree.checkToFrom_split_eq box13283_5_gram19_run box13283_5_gram19_left_eq box13283_5_gram19_right_eq box13283_5_gram20_checked box13283_5_gram21_checked

private def box13283_5_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_5_gram18_right.bind (run row13283Orientation.signs 25 0x9085906590625062605290416041612061b421b4605440524031432042a9b1a74265ba64a964956464a9ba9695a461a4a964))).map Grid.toRows)
private def box13283_5_gram24_run0 : Option (Grid 12) := box13283_5_gram24_run0Rows.map Grid.ofRows
private theorem box13283_5_gram24_run0_eq : (box13283_5_gram18_right.bind (run row13283Orientation.signs 25 0x9085906590625062605290416041612061b421b4605440524031432042a9b1a74265ba64a964956464a9ba9695a461a4a964)) = box13283_5_gram24_run0 := by decide +kernel

private theorem box13283_5_gram24_run : box13283_5_gram18_right.bind (run row13283Orientation.signs 25 0x9085906590625062605290416041612061b421b4605440524031432042a9b1a74265ba64a964956464a9ba9695a461a4a964) = box13283_5_gram24_run0 :=
  box13283_5_gram24_run0_eq

def box13283_5_gram24 : Tree 12 := .close 25 0x9085906590625062605290416041612061b421b4605440524031432042a9b1a74265ba64a964956464a9ba9695a461a4a964
private theorem box13283_5_gram24_checked : box13283_5_gram24.checkToFrom row13283Orientation.signs (fun _ => false) box13283_5_gram18_right = true :=
  Tree.checkToFrom_close_eq box13283_5_gram24_run (by decide +kernel)

def box13283_5_gram18 : Tree 12 := .split 0 0x0 4 6 (-65738790323292) box13283_5_gram19 box13283_5_gram24
private theorem box13283_5_gram18_checked : box13283_5_gram18.checkToFrom row13283Orientation.signs (fun _ => false) box13283_5_gram17_left = true :=
  Tree.checkToFrom_split_eq box13283_5_gram18_run box13283_5_gram18_left_eq box13283_5_gram18_right_eq box13283_5_gram19_checked box13283_5_gram24_checked

private def box13283_5_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_5_gram17_right.bind (run row13283Orientation.signs 2 0x428551a4))).map Grid.toRows)
private def box13283_5_gram25_run0 : Option (Grid 12) := box13283_5_gram25_run0Rows.map Grid.ofRows
private theorem box13283_5_gram25_run0_eq : (box13283_5_gram17_right.bind (run row13283Orientation.signs 2 0x428551a4)) = box13283_5_gram25_run0 := by decide +kernel

private theorem box13283_5_gram25_run : box13283_5_gram17_right.bind (run row13283Orientation.signs 2 0x428551a4) = box13283_5_gram25_run0 :=
  box13283_5_gram25_run0_eq

private def box13283_5_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_5_gram25_run0 0 0 4 6 (-65738790323292) false).map Grid.toRows)
private def box13283_5_gram25_left : Option (Grid 12) := box13283_5_gram25_leftRows.map Grid.ofRows
private theorem box13283_5_gram25_left_eq : splitChild? row13283Orientation.signs box13283_5_gram25_run0 0 0 4 6 (-65738790323292) false = box13283_5_gram25_left := by decide +kernel

private def box13283_5_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_5_gram25_run0 0 0 4 6 (-65738790323292) true).map Grid.toRows)
private def box13283_5_gram25_right : Option (Grid 12) := box13283_5_gram25_rightRows.map Grid.ofRows
private theorem box13283_5_gram25_right_eq : splitChild? row13283Orientation.signs box13283_5_gram25_run0 0 0 4 6 (-65738790323292) true = box13283_5_gram25_right := by decide +kernel

private def box13283_5_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_5_gram25_left.bind (run row13283Orientation.signs 1 0xa964))).map Grid.toRows)
private def box13283_5_gram26_run0 : Option (Grid 12) := box13283_5_gram26_run0Rows.map Grid.ofRows
private theorem box13283_5_gram26_run0_eq : (box13283_5_gram25_left.bind (run row13283Orientation.signs 1 0xa964)) = box13283_5_gram26_run0 := by decide +kernel

private theorem box13283_5_gram26_run : box13283_5_gram25_left.bind (run row13283Orientation.signs 1 0xa964) = box13283_5_gram26_run0 :=
  box13283_5_gram26_run0_eq

private def box13283_5_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_5_gram26_run0 0 0 4 5 (89116408366095) false).map Grid.toRows)
private def box13283_5_gram26_left : Option (Grid 12) := box13283_5_gram26_leftRows.map Grid.ofRows
private theorem box13283_5_gram26_left_eq : splitChild? row13283Orientation.signs box13283_5_gram26_run0 0 0 4 5 (89116408366095) false = box13283_5_gram26_left := by decide +kernel

private def box13283_5_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_5_gram26_run0 0 0 4 5 (89116408366095) true).map Grid.toRows)
private def box13283_5_gram26_right : Option (Grid 12) := box13283_5_gram26_rightRows.map Grid.ofRows
private theorem box13283_5_gram26_right_eq : splitChild? row13283Orientation.signs box13283_5_gram26_run0 0 0 4 5 (89116408366095) true = box13283_5_gram26_right := by decide +kernel

private theorem box13283_5_gram27_run : box13283_5_gram26_left.bind (run row13283Orientation.signs 0 0x0) = box13283_5_gram26_left :=
  run_from_zero row13283Orientation.signs 0 box13283_5_gram26_left

private def box13283_5_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_5_gram26_left 0 0 4 6 (-89116408366095) false).map Grid.toRows)
private def box13283_5_gram27_left : Option (Grid 12) := box13283_5_gram27_leftRows.map Grid.ofRows
private theorem box13283_5_gram27_left_eq : splitChild? row13283Orientation.signs box13283_5_gram26_left 0 0 4 6 (-89116408366095) false = box13283_5_gram27_left := by decide +kernel

private def box13283_5_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_5_gram26_left 0 0 4 6 (-89116408366095) true).map Grid.toRows)
private def box13283_5_gram27_right : Option (Grid 12) := box13283_5_gram27_rightRows.map Grid.ofRows
private theorem box13283_5_gram27_right_eq : splitChild? row13283Orientation.signs box13283_5_gram26_left 0 0 4 6 (-89116408366095) true = box13283_5_gram27_right := by decide +kernel

private def box13283_5_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_5_gram27_left.bind (run row13283Orientation.signs 4 0xba968496a9648654))).map Grid.toRows)
private def box13283_5_gram28_run0 : Option (Grid 12) := box13283_5_gram28_run0Rows.map Grid.ofRows
private theorem box13283_5_gram28_run0_eq : (box13283_5_gram27_left.bind (run row13283Orientation.signs 4 0xba968496a9648654)) = box13283_5_gram28_run0 := by decide +kernel

private theorem box13283_5_gram28_run : box13283_5_gram27_left.bind (run row13283Orientation.signs 4 0xba968496a9648654) = box13283_5_gram28_run0 :=
  box13283_5_gram28_run0_eq

private def box13283_5_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_5_gram28_run0 0 0 4 5 (77427599344693) false).map Grid.toRows)
private def box13283_5_gram28_left : Option (Grid 12) := box13283_5_gram28_leftRows.map Grid.ofRows
private theorem box13283_5_gram28_left_eq : splitChild? row13283Orientation.signs box13283_5_gram28_run0 0 0 4 5 (77427599344693) false = box13283_5_gram28_left := by decide +kernel

private def box13283_5_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_5_gram28_run0 0 0 4 5 (77427599344693) true).map Grid.toRows)
private def box13283_5_gram28_right : Option (Grid 12) := box13283_5_gram28_rightRows.map Grid.ofRows
private theorem box13283_5_gram28_right_eq : splitChild? row13283Orientation.signs box13283_5_gram28_run0 0 0 4 5 (77427599344693) true = box13283_5_gram28_right := by decide +kernel

private def box13283_5_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_5_gram28_left.bind (run row13283Orientation.signs 7 0x8065869460525042428084204265))).map Grid.toRows)
private def box13283_5_gram29_run0 : Option (Grid 12) := box13283_5_gram29_run0Rows.map Grid.ofRows
private theorem box13283_5_gram29_run0_eq : (box13283_5_gram28_left.bind (run row13283Orientation.signs 7 0x8065869460525042428084204265)) = box13283_5_gram29_run0 := by decide +kernel

private theorem box13283_5_gram29_run : box13283_5_gram28_left.bind (run row13283Orientation.signs 7 0x8065869460525042428084204265) = box13283_5_gram29_run0 :=
  box13283_5_gram29_run0_eq

def box13283_5_gram29 : Tree 12 := .close 7 0x8065869460525042428084204265
private theorem box13283_5_gram29_checked : box13283_5_gram29.checkToFrom row13283Orientation.signs (fun _ => false) box13283_5_gram28_left = true :=
  Tree.checkToFrom_close_eq box13283_5_gram29_run (by decide +kernel)

private def box13283_5_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_5_gram28_right.bind (run row13283Orientation.signs 22 0x804242514031432142802130321021b9426551b4b254b15451424031b1a7849643a542854265b9a4ba548654))).map Grid.toRows)
private def box13283_5_gram30_run0 : Option (Grid 12) := box13283_5_gram30_run0Rows.map Grid.ofRows
private theorem box13283_5_gram30_run0_eq : (box13283_5_gram28_right.bind (run row13283Orientation.signs 22 0x804242514031432142802130321021b9426551b4b254b15451424031b1a7849643a542854265b9a4ba548654)) = box13283_5_gram30_run0 := by decide +kernel

private theorem box13283_5_gram30_run : box13283_5_gram28_right.bind (run row13283Orientation.signs 22 0x804242514031432142802130321021b9426551b4b254b15451424031b1a7849643a542854265b9a4ba548654) = box13283_5_gram30_run0 :=
  box13283_5_gram30_run0_eq

def box13283_5_gram30 : Tree 12 := .close 22 0x804242514031432142802130321021b9426551b4b254b15451424031b1a7849643a542854265b9a4ba548654
private theorem box13283_5_gram30_checked : box13283_5_gram30.checkToFrom row13283Orientation.signs (fun _ => false) box13283_5_gram28_right = true :=
  Tree.checkToFrom_close_eq box13283_5_gram30_run (by decide +kernel)

def box13283_5_gram28 : Tree 12 := .split 4 0xba968496a9648654 4 5 (77427599344693) box13283_5_gram29 box13283_5_gram30
private theorem box13283_5_gram28_checked : box13283_5_gram28.checkToFrom row13283Orientation.signs (fun _ => false) box13283_5_gram27_left = true :=
  Tree.checkToFrom_split_eq box13283_5_gram28_run box13283_5_gram28_left_eq box13283_5_gram28_right_eq box13283_5_gram29_checked box13283_5_gram30_checked

private def box13283_5_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_5_gram27_right.bind (run row13283Orientation.signs 16 0x51b45162615251422130321021b9b1a7ba54b254b1545142ba96426561a4a964))).map Grid.toRows)
private def box13283_5_gram31_run0 : Option (Grid 12) := box13283_5_gram31_run0Rows.map Grid.ofRows
private theorem box13283_5_gram31_run0_eq : (box13283_5_gram27_right.bind (run row13283Orientation.signs 16 0x51b45162615251422130321021b9b1a7ba54b254b1545142ba96426561a4a964)) = box13283_5_gram31_run0 := by decide +kernel

private theorem box13283_5_gram31_run : box13283_5_gram27_right.bind (run row13283Orientation.signs 16 0x51b45162615251422130321021b9b1a7ba54b254b1545142ba96426561a4a964) = box13283_5_gram31_run0 :=
  box13283_5_gram31_run0_eq

def box13283_5_gram31 : Tree 12 := .close 16 0x51b45162615251422130321021b9b1a7ba54b254b1545142ba96426561a4a964
private theorem box13283_5_gram31_checked : box13283_5_gram31.checkToFrom row13283Orientation.signs (fun _ => false) box13283_5_gram27_right = true :=
  Tree.checkToFrom_close_eq box13283_5_gram31_run (by decide +kernel)

def box13283_5_gram27 : Tree 12 := .split 0 0x0 4 6 (-89116408366095) box13283_5_gram28 box13283_5_gram31
private theorem box13283_5_gram27_checked : box13283_5_gram27.checkToFrom row13283Orientation.signs (fun _ => false) box13283_5_gram26_left = true :=
  Tree.checkToFrom_split_eq box13283_5_gram27_run box13283_5_gram27_left_eq box13283_5_gram27_right_eq box13283_5_gram28_checked box13283_5_gram31_checked

private def box13283_5_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_5_gram26_right.bind (run row13283Orientation.signs 7 0x84a54031a89643a5428551a48654))).map Grid.toRows)
private def box13283_5_gram32_run0 : Option (Grid 12) := box13283_5_gram32_run0Rows.map Grid.ofRows
private theorem box13283_5_gram32_run0_eq : (box13283_5_gram26_right.bind (run row13283Orientation.signs 7 0x84a54031a89643a5428551a48654)) = box13283_5_gram32_run0 := by decide +kernel

private theorem box13283_5_gram32_run : box13283_5_gram26_right.bind (run row13283Orientation.signs 7 0x84a54031a89643a5428551a48654) = box13283_5_gram32_run0 :=
  box13283_5_gram32_run0_eq

private def box13283_5_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_5_gram32_run0 0 0 4 6 (-89116408366095) false).map Grid.toRows)
private def box13283_5_gram32_left : Option (Grid 12) := box13283_5_gram32_leftRows.map Grid.ofRows
private theorem box13283_5_gram32_left_eq : splitChild? row13283Orientation.signs box13283_5_gram32_run0 0 0 4 6 (-89116408366095) false = box13283_5_gram32_left := by decide +kernel

private def box13283_5_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_5_gram32_run0 0 0 4 6 (-89116408366095) true).map Grid.toRows)
private def box13283_5_gram32_right : Option (Grid 12) := box13283_5_gram32_rightRows.map Grid.ofRows
private theorem box13283_5_gram32_right_eq : splitChild? row13283Orientation.signs box13283_5_gram32_run0 0 0 4 6 (-89116408366095) true = box13283_5_gram32_right := by decide +kernel

private def box13283_5_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_5_gram32_left.bind (run row13283Orientation.signs 5 0x86948654842084964265))).map Grid.toRows)
private def box13283_5_gram33_run0 : Option (Grid 12) := box13283_5_gram33_run0Rows.map Grid.ofRows
private theorem box13283_5_gram33_run0_eq : (box13283_5_gram32_left.bind (run row13283Orientation.signs 5 0x86948654842084964265)) = box13283_5_gram33_run0 := by decide +kernel

private theorem box13283_5_gram33_run : box13283_5_gram32_left.bind (run row13283Orientation.signs 5 0x86948654842084964265) = box13283_5_gram33_run0 :=
  box13283_5_gram33_run0_eq

def box13283_5_gram33 : Tree 12 := .close 5 0x86948654842084964265
private theorem box13283_5_gram33_checked : box13283_5_gram33.checkToFrom row13283Orientation.signs (fun _ => false) box13283_5_gram32_left = true :=
  Tree.checkToFrom_close_eq box13283_5_gram33_run (by decide +kernel)

private def box13283_5_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_5_gram32_right.bind (run row13283Orientation.signs 8 0x82312130812032102154514242804265))).map Grid.toRows)
private def box13283_5_gram34_run0 : Option (Grid 12) := box13283_5_gram34_run0Rows.map Grid.ofRows
private theorem box13283_5_gram34_run0_eq : (box13283_5_gram32_right.bind (run row13283Orientation.signs 8 0x82312130812032102154514242804265)) = box13283_5_gram34_run0 := by decide +kernel

private theorem box13283_5_gram34_run : box13283_5_gram32_right.bind (run row13283Orientation.signs 8 0x82312130812032102154514242804265) = box13283_5_gram34_run0 :=
  box13283_5_gram34_run0_eq

def box13283_5_gram34 : Tree 12 := .close 8 0x82312130812032102154514242804265
private theorem box13283_5_gram34_checked : box13283_5_gram34.checkToFrom row13283Orientation.signs (fun _ => false) box13283_5_gram32_right = true :=
  Tree.checkToFrom_close_eq box13283_5_gram34_run (by decide +kernel)

def box13283_5_gram32 : Tree 12 := .split 7 0x84a54031a89643a5428551a48654 4 6 (-89116408366095) box13283_5_gram33 box13283_5_gram34
private theorem box13283_5_gram32_checked : box13283_5_gram32.checkToFrom row13283Orientation.signs (fun _ => false) box13283_5_gram26_right = true :=
  Tree.checkToFrom_split_eq box13283_5_gram32_run box13283_5_gram32_left_eq box13283_5_gram32_right_eq box13283_5_gram33_checked box13283_5_gram34_checked

def box13283_5_gram26 : Tree 12 := .split 1 0xa964 4 5 (89116408366095) box13283_5_gram27 box13283_5_gram32
private theorem box13283_5_gram26_checked : box13283_5_gram26.checkToFrom row13283Orientation.signs (fun _ => false) box13283_5_gram25_left = true :=
  Tree.checkToFrom_split_eq box13283_5_gram26_run box13283_5_gram26_left_eq box13283_5_gram26_right_eq box13283_5_gram27_checked box13283_5_gram32_checked

private def box13283_5_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_5_gram25_right.bind (run row13283Orientation.signs 15 0x3120216561b451b46152514242a9b1a74265ba64a96464a9ba9661a4a964))).map Grid.toRows)
private def box13283_5_gram35_run0 : Option (Grid 12) := box13283_5_gram35_run0Rows.map Grid.ofRows
private theorem box13283_5_gram35_run0_eq : (box13283_5_gram25_right.bind (run row13283Orientation.signs 15 0x3120216561b451b46152514242a9b1a74265ba64a96464a9ba9661a4a964)) = box13283_5_gram35_run0 := by decide +kernel

private theorem box13283_5_gram35_run : box13283_5_gram25_right.bind (run row13283Orientation.signs 15 0x3120216561b451b46152514242a9b1a74265ba64a96464a9ba9661a4a964) = box13283_5_gram35_run0 :=
  box13283_5_gram35_run0_eq

def box13283_5_gram35 : Tree 12 := .close 15 0x3120216561b451b46152514242a9b1a74265ba64a96464a9ba9661a4a964
private theorem box13283_5_gram35_checked : box13283_5_gram35.checkToFrom row13283Orientation.signs (fun _ => false) box13283_5_gram25_right = true :=
  Tree.checkToFrom_close_eq box13283_5_gram35_run (by decide +kernel)

def box13283_5_gram25 : Tree 12 := .split 2 0x428551a4 4 6 (-65738790323292) box13283_5_gram26 box13283_5_gram35
private theorem box13283_5_gram25_checked : box13283_5_gram25.checkToFrom row13283Orientation.signs (fun _ => false) box13283_5_gram17_right = true :=
  Tree.checkToFrom_split_eq box13283_5_gram25_run box13283_5_gram25_left_eq box13283_5_gram25_right_eq box13283_5_gram26_checked box13283_5_gram35_checked

def box13283_5_gram17 : Tree 12 := .split 0 0x0 4 5 (65738790323292) box13283_5_gram18 box13283_5_gram25
private theorem box13283_5_gram17_checked : box13283_5_gram17.checkToFrom row13283Orientation.signs (fun _ => false) box13283_5_gram1_right = true :=
  Tree.checkToFrom_split_eq box13283_5_gram17_run box13283_5_gram17_left_eq box13283_5_gram17_right_eq box13283_5_gram18_checked box13283_5_gram25_checked

def box13283_5_gram1 : Tree 12 := .split 0 0x0 4 6 (-112494026408898) box13283_5_gram2 box13283_5_gram17
private theorem box13283_5_gram1_checked : box13283_5_gram1.checkToFrom row13283Orientation.signs (fun _ => false) box13283_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box13283_5_gram1_run box13283_5_gram1_left_eq box13283_5_gram1_right_eq box13283_5_gram2_checked box13283_5_gram17_checked

private def box13283_5_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_5_gram0_right.bind (run row13283Orientation.signs 32 0x815281328231213081203210218381a2a24142802130321021a881a2a241403121304320321021a8a241428084a5403154a8a89643a5428551a4a954a8548654))).map Grid.toRows)
private def box13283_5_gram36_run0 : Option (Grid 12) := box13283_5_gram36_run0Rows.map Grid.ofRows
private theorem box13283_5_gram36_run0_eq : (box13283_5_gram0_right.bind (run row13283Orientation.signs 32 0x815281328231213081203210218381a2a24142802130321021a881a2a241403121304320321021a8a241428084a5403154a8a89643a5428551a4a954a8548654)) = box13283_5_gram36_run0 := by decide +kernel

private theorem box13283_5_gram36_run : box13283_5_gram0_right.bind (run row13283Orientation.signs 32 0x815281328231213081203210218381a2a24142802130321021a881a2a241403121304320321021a8a241428084a5403154a8a89643a5428551a4a954a8548654) = box13283_5_gram36_run0 :=
  box13283_5_gram36_run0_eq

def box13283_5_gram36 : Tree 12 := .close 32 0x815281328231213081203210218381a2a24142802130321021a881a2a241403121304320321021a8a241428084a5403154a8a89643a5428551a4a954a8548654
private theorem box13283_5_gram36_checked : box13283_5_gram36.checkToFrom row13283Orientation.signs (fun _ => false) box13283_5_gram0_right = true :=
  Tree.checkToFrom_close_eq box13283_5_gram36_run (by decide +kernel)

def box13283_5_gram0 : Tree 12 := .split 15 0x5062605221303210506260522130321040312130321043a5428595822130 4 5 (112494026408898) box13283_5_gram1 box13283_5_gram36
private theorem box13283_5_gram0_checked : box13283_5_gram0.checkToFrom row13283Orientation.signs (fun _ => false) box13283_5_start = true :=
  Tree.checkToFrom_split_eq box13283_5_gram0_run box13283_5_gram0_left_eq box13283_5_gram0_right_eq box13283_5_gram1_checked box13283_5_gram36_checked

def box13283_5 : CoherenceTree 12 := .box box13283_5_gram0

theorem box13283_5_checked : box13283_5.withAngles row13283Pattern row13283Orientation.signs row13283Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row13283Pattern) (s := row13283Orientation.signs) (cuts := row13283Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box13283_5_gram0)
    box13283_5_start_eq box13283_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
