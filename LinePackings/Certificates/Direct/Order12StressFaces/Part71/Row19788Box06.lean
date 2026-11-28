module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part71.Row19788Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part71.Row19788Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 19788 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box19788_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row19788Pattern row19788Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box19788_6_start : Option (Grid 12) := box19788_6_startRows.map Grid.ofRows
private theorem box19788_6_start_eq : (some (angleStart row19788Pattern row19788Cuts (206004498580110, 206373934487043))) = box19788_6_start := by decide +kernel

private def box19788_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19788_6_start.bind (run row19788Orientation.signs 21 0x215365712130612032102153605260325021213032102153213032102153213032102153213032106375))).map Grid.toRows)
private def box19788_6_gram0_run0 : Option (Grid 12) := box19788_6_gram0_run0Rows.map Grid.ofRows
private theorem box19788_6_gram0_run0_eq : (box19788_6_start.bind (run row19788Orientation.signs 21 0x215365712130612032102153605260325021213032102153213032102153213032102153213032106375)) = box19788_6_gram0_run0 := by decide +kernel

private theorem box19788_6_gram0_run : box19788_6_start.bind (run row19788Orientation.signs 21 0x215365712130612032102153605260325021213032102153213032102153213032102153213032106375) = box19788_6_gram0_run0 :=
  box19788_6_gram0_run0_eq

private def box19788_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19788Orientation.signs box19788_6_gram0_run0 0 0 3 10 (-106375816831033) false).map Grid.toRows)
private def box19788_6_gram0_left : Option (Grid 12) := box19788_6_gram0_leftRows.map Grid.ofRows
private theorem box19788_6_gram0_left_eq : splitChild? row19788Orientation.signs box19788_6_gram0_run0 0 0 3 10 (-106375816831033) false = box19788_6_gram0_left := by decide +kernel

private def box19788_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19788Orientation.signs box19788_6_gram0_run0 0 0 3 10 (-106375816831033) true).map Grid.toRows)
private def box19788_6_gram0_right : Option (Grid 12) := box19788_6_gram0_rightRows.map Grid.ofRows
private theorem box19788_6_gram0_right_eq : splitChild? row19788Orientation.signs box19788_6_gram0_run0 0 0 3 10 (-106375816831033) true = box19788_6_gram0_right := by decide +kernel

private def box19788_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19788_6_gram0_left.bind (run row19788Orientation.signs 20 0x10535362653250212130321021535362213032102153536265322130321021a5a132213063203210))).map Grid.toRows)
private def box19788_6_gram1_run0 : Option (Grid 12) := box19788_6_gram1_run0Rows.map Grid.ofRows
private theorem box19788_6_gram1_run0_eq : (box19788_6_gram0_left.bind (run row19788Orientation.signs 20 0x10535362653250212130321021535362213032102153536265322130321021a5a132213063203210)) = box19788_6_gram1_run0 := by decide +kernel

private theorem box19788_6_gram1_run : box19788_6_gram0_left.bind (run row19788Orientation.signs 20 0x10535362653250212130321021535362213032102153536265322130321021a5a132213063203210) = box19788_6_gram1_run0 :=
  box19788_6_gram1_run0_eq

def box19788_6_gram1 : Tree 12 := .close 20 0x10535362653250212130321021535362213032102153536265322130321021a5a132213063203210
private theorem box19788_6_gram1_checked : box19788_6_gram1.checkToFrom row19788Orientation.signs (fun _ => false) box19788_6_gram0_left = true :=
  Tree.checkToFrom_close_eq box19788_6_gram1_run (by decide +kernel)

private def box19788_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19788_6_gram0_right.bind (run row19788Orientation.signs 6 0x213063203210215321303210))).map Grid.toRows)
private def box19788_6_gram2_run0 : Option (Grid 12) := box19788_6_gram2_run0Rows.map Grid.ofRows
private theorem box19788_6_gram2_run0_eq : (box19788_6_gram0_right.bind (run row19788Orientation.signs 6 0x213063203210215321303210)) = box19788_6_gram2_run0 := by decide +kernel

private theorem box19788_6_gram2_run : box19788_6_gram0_right.bind (run row19788Orientation.signs 6 0x213063203210215321303210) = box19788_6_gram2_run0 :=
  box19788_6_gram2_run0_eq

private def box19788_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19788Orientation.signs box19788_6_gram2_run0 0 0 1 10 (128094201590957) false).map Grid.toRows)
private def box19788_6_gram2_left : Option (Grid 12) := box19788_6_gram2_leftRows.map Grid.ofRows
private theorem box19788_6_gram2_left_eq : splitChild? row19788Orientation.signs box19788_6_gram2_run0 0 0 1 10 (128094201590957) false = box19788_6_gram2_left := by decide +kernel

private def box19788_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19788Orientation.signs box19788_6_gram2_run0 0 0 1 10 (128094201590957) true).map Grid.toRows)
private def box19788_6_gram2_right : Option (Grid 12) := box19788_6_gram2_rightRows.map Grid.ofRows
private theorem box19788_6_gram2_right_eq : splitChild? row19788Orientation.signs box19788_6_gram2_run0 0 0 1 10 (128094201590957) true = box19788_6_gram2_right := by decide +kernel

private def box19788_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19788_6_gram2_left.bind (run row19788Orientation.signs 12 0x5362653253212130632032102153536265322130321021a5))).map Grid.toRows)
private def box19788_6_gram3_run0 : Option (Grid 12) := box19788_6_gram3_run0Rows.map Grid.ofRows
private theorem box19788_6_gram3_run0_eq : (box19788_6_gram2_left.bind (run row19788Orientation.signs 12 0x5362653253212130632032102153536265322130321021a5)) = box19788_6_gram3_run0 := by decide +kernel

private theorem box19788_6_gram3_run : box19788_6_gram2_left.bind (run row19788Orientation.signs 12 0x5362653253212130632032102153536265322130321021a5) = box19788_6_gram3_run0 :=
  box19788_6_gram3_run0_eq

def box19788_6_gram3 : Tree 12 := .close 12 0x5362653253212130632032102153536265322130321021a5
private theorem box19788_6_gram3_checked : box19788_6_gram3.checkToFrom row19788Orientation.signs (fun _ => false) box19788_6_gram2_left = true :=
  Tree.checkToFrom_close_eq box19788_6_gram3_run (by decide +kernel)

private theorem box19788_6_gram4_run : box19788_6_gram2_right.bind (run row19788Orientation.signs 0 0x0) = box19788_6_gram2_right :=
  run_from_zero row19788Orientation.signs 0 box19788_6_gram2_right

private def box19788_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19788Orientation.signs box19788_6_gram2_right 0 0 3 10 (-63219962458506) false).map Grid.toRows)
private def box19788_6_gram4_left : Option (Grid 12) := box19788_6_gram4_leftRows.map Grid.ofRows
private theorem box19788_6_gram4_left_eq : splitChild? row19788Orientation.signs box19788_6_gram2_right 0 0 3 10 (-63219962458506) false = box19788_6_gram4_left := by decide +kernel

private def box19788_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19788Orientation.signs box19788_6_gram2_right 0 0 3 10 (-63219962458506) true).map Grid.toRows)
private def box19788_6_gram4_right : Option (Grid 12) := box19788_6_gram4_rightRows.map Grid.ofRows
private theorem box19788_6_gram4_right_eq : splitChild? row19788Orientation.signs box19788_6_gram2_right 0 0 3 10 (-63219962458506) true = box19788_6_gram4_right := by decide +kernel

private theorem box19788_6_gram5_run : box19788_6_gram4_left.bind (run row19788Orientation.signs 0 0x0) = box19788_6_gram4_left :=
  run_from_zero row19788Orientation.signs 0 box19788_6_gram4_left

private def box19788_6_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19788Orientation.signs box19788_6_gram4_left 0 0 1 10 (155185994880952) false).map Grid.toRows)
private def box19788_6_gram5_left : Option (Grid 12) := box19788_6_gram5_leftRows.map Grid.ofRows
private theorem box19788_6_gram5_left_eq : splitChild? row19788Orientation.signs box19788_6_gram4_left 0 0 1 10 (155185994880952) false = box19788_6_gram5_left := by decide +kernel

private def box19788_6_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19788Orientation.signs box19788_6_gram4_left 0 0 1 10 (155185994880952) true).map Grid.toRows)
private def box19788_6_gram5_right : Option (Grid 12) := box19788_6_gram5_rightRows.map Grid.ofRows
private theorem box19788_6_gram5_right_eq : splitChild? row19788Orientation.signs box19788_6_gram4_left 0 0 1 10 (155185994880952) true = box19788_6_gram5_right := by decide +kernel

private theorem box19788_6_gram6_run : box19788_6_gram5_left.bind (run row19788Orientation.signs 0 0x0) = box19788_6_gram5_left :=
  run_from_zero row19788Orientation.signs 0 box19788_6_gram5_left

private def box19788_6_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19788Orientation.signs box19788_6_gram5_left 0 0 3 10 (-84797889644770) false).map Grid.toRows)
private def box19788_6_gram6_left : Option (Grid 12) := box19788_6_gram6_leftRows.map Grid.ofRows
private theorem box19788_6_gram6_left_eq : splitChild? row19788Orientation.signs box19788_6_gram5_left 0 0 3 10 (-84797889644770) false = box19788_6_gram6_left := by decide +kernel

private def box19788_6_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19788Orientation.signs box19788_6_gram5_left 0 0 3 10 (-84797889644770) true).map Grid.toRows)
private def box19788_6_gram6_right : Option (Grid 12) := box19788_6_gram6_rightRows.map Grid.ofRows
private theorem box19788_6_gram6_right_eq : splitChild? row19788Orientation.signs box19788_6_gram5_left 0 0 3 10 (-84797889644770) true = box19788_6_gram6_right := by decide +kernel

private def box19788_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19788_6_gram6_left.bind (run row19788Orientation.signs 1 0xa031))).map Grid.toRows)
private def box19788_6_gram7_run0 : Option (Grid 12) := box19788_6_gram7_run0Rows.map Grid.ofRows
private theorem box19788_6_gram7_run0_eq : (box19788_6_gram6_left.bind (run row19788Orientation.signs 1 0xa031)) = box19788_6_gram7_run0 := by decide +kernel

private theorem box19788_6_gram7_run : box19788_6_gram6_left.bind (run row19788Orientation.signs 1 0xa031) = box19788_6_gram7_run0 :=
  box19788_6_gram7_run0_eq

def box19788_6_gram7 : Tree 12 := .close 1 0xa031
private theorem box19788_6_gram7_checked : box19788_6_gram7.checkToFrom row19788Orientation.signs (fun _ => false) box19788_6_gram6_left = true :=
  Tree.checkToFrom_close_eq box19788_6_gram7_run (by decide +kernel)

private theorem box19788_6_gram8_run : box19788_6_gram6_right.bind (run row19788Orientation.signs 0 0x0) = box19788_6_gram6_right :=
  run_from_zero row19788Orientation.signs 0 box19788_6_gram6_right

private def box19788_6_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19788Orientation.signs box19788_6_gram6_right 0 0 1 10 (141640098235954) false).map Grid.toRows)
private def box19788_6_gram8_left : Option (Grid 12) := box19788_6_gram8_leftRows.map Grid.ofRows
private theorem box19788_6_gram8_left_eq : splitChild? row19788Orientation.signs box19788_6_gram6_right 0 0 1 10 (141640098235954) false = box19788_6_gram8_left := by decide +kernel

private def box19788_6_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19788Orientation.signs box19788_6_gram6_right 0 0 1 10 (141640098235954) true).map Grid.toRows)
private def box19788_6_gram8_right : Option (Grid 12) := box19788_6_gram8_rightRows.map Grid.ofRows
private theorem box19788_6_gram8_right_eq : splitChild? row19788Orientation.signs box19788_6_gram6_right 0 0 1 10 (141640098235954) true = box19788_6_gram8_right := by decide +kernel

private def box19788_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19788_6_gram8_left.bind (run row19788Orientation.signs 15 0x53626532321021535362321021535362653253412130321021a554a143a1))).map Grid.toRows)
private def box19788_6_gram9_run0 : Option (Grid 12) := box19788_6_gram9_run0Rows.map Grid.ofRows
private theorem box19788_6_gram9_run0_eq : (box19788_6_gram8_left.bind (run row19788Orientation.signs 15 0x53626532321021535362321021535362653253412130321021a554a143a1)) = box19788_6_gram9_run0 := by decide +kernel

private theorem box19788_6_gram9_run : box19788_6_gram8_left.bind (run row19788Orientation.signs 15 0x53626532321021535362321021535362653253412130321021a554a143a1) = box19788_6_gram9_run0 :=
  box19788_6_gram9_run0_eq

def box19788_6_gram9 : Tree 12 := .close 15 0x53626532321021535362321021535362653253412130321021a554a143a1
private theorem box19788_6_gram9_checked : box19788_6_gram9.checkToFrom row19788Orientation.signs (fun _ => false) box19788_6_gram8_left = true :=
  Tree.checkToFrom_close_eq box19788_6_gram9_run (by decide +kernel)

private def box19788_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19788_6_gram8_right.bind (run row19788Orientation.signs 1 0xa031))).map Grid.toRows)
private def box19788_6_gram10_run0 : Option (Grid 12) := box19788_6_gram10_run0Rows.map Grid.ofRows
private theorem box19788_6_gram10_run0_eq : (box19788_6_gram8_right.bind (run row19788Orientation.signs 1 0xa031)) = box19788_6_gram10_run0 := by decide +kernel

private theorem box19788_6_gram10_run : box19788_6_gram8_right.bind (run row19788Orientation.signs 1 0xa031) = box19788_6_gram10_run0 :=
  box19788_6_gram10_run0_eq

def box19788_6_gram10 : Tree 12 := .close 1 0xa031
private theorem box19788_6_gram10_checked : box19788_6_gram10.checkToFrom row19788Orientation.signs (fun _ => false) box19788_6_gram8_right = true :=
  Tree.checkToFrom_close_eq box19788_6_gram10_run (by decide +kernel)

def box19788_6_gram8 : Tree 12 := .split 0 0x0 1 10 (141640098235954) box19788_6_gram9 box19788_6_gram10
private theorem box19788_6_gram8_checked : box19788_6_gram8.checkToFrom row19788Orientation.signs (fun _ => false) box19788_6_gram6_right = true :=
  Tree.checkToFrom_split_eq box19788_6_gram8_run box19788_6_gram8_left_eq box19788_6_gram8_right_eq box19788_6_gram9_checked box19788_6_gram10_checked

def box19788_6_gram6 : Tree 12 := .split 0 0x0 3 10 (-84797889644770) box19788_6_gram7 box19788_6_gram8
private theorem box19788_6_gram6_checked : box19788_6_gram6.checkToFrom row19788Orientation.signs (fun _ => false) box19788_6_gram5_left = true :=
  Tree.checkToFrom_split_eq box19788_6_gram6_run box19788_6_gram6_left_eq box19788_6_gram6_right_eq box19788_6_gram7_checked box19788_6_gram8_checked

private def box19788_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19788_6_gram5_right.bind (run row19788Orientation.signs 1 0xa031))).map Grid.toRows)
private def box19788_6_gram11_run0 : Option (Grid 12) := box19788_6_gram11_run0Rows.map Grid.ofRows
private theorem box19788_6_gram11_run0_eq : (box19788_6_gram5_right.bind (run row19788Orientation.signs 1 0xa031)) = box19788_6_gram11_run0 := by decide +kernel

private theorem box19788_6_gram11_run : box19788_6_gram5_right.bind (run row19788Orientation.signs 1 0xa031) = box19788_6_gram11_run0 :=
  box19788_6_gram11_run0_eq

def box19788_6_gram11 : Tree 12 := .close 1 0xa031
private theorem box19788_6_gram11_checked : box19788_6_gram11.checkToFrom row19788Orientation.signs (fun _ => false) box19788_6_gram5_right = true :=
  Tree.checkToFrom_close_eq box19788_6_gram11_run (by decide +kernel)

def box19788_6_gram5 : Tree 12 := .split 0 0x0 1 10 (155185994880952) box19788_6_gram6 box19788_6_gram11
private theorem box19788_6_gram5_checked : box19788_6_gram5.checkToFrom row19788Orientation.signs (fun _ => false) box19788_6_gram4_left = true :=
  Tree.checkToFrom_split_eq box19788_6_gram5_run box19788_6_gram5_left_eq box19788_6_gram5_right_eq box19788_6_gram6_checked box19788_6_gram11_checked

private theorem box19788_6_gram12_run : box19788_6_gram4_right.bind (run row19788Orientation.signs 0 0x0) = box19788_6_gram4_right :=
  run_from_zero row19788Orientation.signs 0 box19788_6_gram4_right

private def box19788_6_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19788Orientation.signs box19788_6_gram4_right 0 0 1 10 (167234068039000) false).map Grid.toRows)
private def box19788_6_gram12_left : Option (Grid 12) := box19788_6_gram12_leftRows.map Grid.ofRows
private theorem box19788_6_gram12_left_eq : splitChild? row19788Orientation.signs box19788_6_gram4_right 0 0 1 10 (167234068039000) false = box19788_6_gram12_left := by decide +kernel

private def box19788_6_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19788Orientation.signs box19788_6_gram4_right 0 0 1 10 (167234068039000) true).map Grid.toRows)
private def box19788_6_gram12_right : Option (Grid 12) := box19788_6_gram12_rightRows.map Grid.ofRows
private theorem box19788_6_gram12_right_eq : splitChild? row19788Orientation.signs box19788_6_gram4_right 0 0 1 10 (167234068039000) true = box19788_6_gram12_right := by decide +kernel

private theorem box19788_6_gram13_run : box19788_6_gram12_left.bind (run row19788Orientation.signs 0 0x0) = box19788_6_gram12_left :=
  run_from_zero row19788Orientation.signs 0 box19788_6_gram12_left

private def box19788_6_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19788Orientation.signs box19788_6_gram12_left 0 0 3 10 (-41642035272242) false).map Grid.toRows)
private def box19788_6_gram13_left : Option (Grid 12) := box19788_6_gram13_leftRows.map Grid.ofRows
private theorem box19788_6_gram13_left_eq : splitChild? row19788Orientation.signs box19788_6_gram12_left 0 0 3 10 (-41642035272242) false = box19788_6_gram13_left := by decide +kernel

private def box19788_6_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19788Orientation.signs box19788_6_gram12_left 0 0 3 10 (-41642035272242) true).map Grid.toRows)
private def box19788_6_gram13_right : Option (Grid 12) := box19788_6_gram13_rightRows.map Grid.ofRows
private theorem box19788_6_gram13_right_eq : splitChild? row19788Orientation.signs box19788_6_gram12_left 0 0 3 10 (-41642035272242) true = box19788_6_gram13_right := by decide +kernel

private theorem box19788_6_gram14_run : box19788_6_gram13_left.bind (run row19788Orientation.signs 0 0x0) = box19788_6_gram13_left :=
  run_from_zero row19788Orientation.signs 0 box19788_6_gram13_left

private def box19788_6_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19788Orientation.signs box19788_6_gram13_left 0 0 1 10 (147664134814978) false).map Grid.toRows)
private def box19788_6_gram14_left : Option (Grid 12) := box19788_6_gram14_leftRows.map Grid.ofRows
private theorem box19788_6_gram14_left_eq : splitChild? row19788Orientation.signs box19788_6_gram13_left 0 0 1 10 (147664134814978) false = box19788_6_gram14_left := by decide +kernel

private def box19788_6_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19788Orientation.signs box19788_6_gram13_left 0 0 1 10 (147664134814978) true).map Grid.toRows)
private def box19788_6_gram14_right : Option (Grid 12) := box19788_6_gram14_rightRows.map Grid.ofRows
private theorem box19788_6_gram14_right_eq : splitChild? row19788Orientation.signs box19788_6_gram13_left 0 0 1 10 (147664134814978) true = box19788_6_gram14_right := by decide +kernel

private def box19788_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19788_6_gram14_left.bind (run row19788Orientation.signs 20 0x53626532532121303210215353623210215353622130321021a5a2535362653221306320321021a5))).map Grid.toRows)
private def box19788_6_gram15_run0 : Option (Grid 12) := box19788_6_gram15_run0Rows.map Grid.ofRows
private theorem box19788_6_gram15_run0_eq : (box19788_6_gram14_left.bind (run row19788Orientation.signs 20 0x53626532532121303210215353623210215353622130321021a5a2535362653221306320321021a5)) = box19788_6_gram15_run0 := by decide +kernel

private theorem box19788_6_gram15_run : box19788_6_gram14_left.bind (run row19788Orientation.signs 20 0x53626532532121303210215353623210215353622130321021a5a2535362653221306320321021a5) = box19788_6_gram15_run0 :=
  box19788_6_gram15_run0_eq

def box19788_6_gram15 : Tree 12 := .close 20 0x53626532532121303210215353623210215353622130321021a5a2535362653221306320321021a5
private theorem box19788_6_gram15_checked : box19788_6_gram15.checkToFrom row19788Orientation.signs (fun _ => false) box19788_6_gram14_left = true :=
  Tree.checkToFrom_close_eq box19788_6_gram15_run (by decide +kernel)

private def box19788_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19788_6_gram14_right.bind (run row19788Orientation.signs 22 0x5362653263203210215353622130321021535362213032106375215353626532534132a054a143a1a051a031))).map Grid.toRows)
private def box19788_6_gram16_run0 : Option (Grid 12) := box19788_6_gram16_run0Rows.map Grid.ofRows
private theorem box19788_6_gram16_run0_eq : (box19788_6_gram14_right.bind (run row19788Orientation.signs 22 0x5362653263203210215353622130321021535362213032106375215353626532534132a054a143a1a051a031)) = box19788_6_gram16_run0 := by decide +kernel

private theorem box19788_6_gram16_run : box19788_6_gram14_right.bind (run row19788Orientation.signs 22 0x5362653263203210215353622130321021535362213032106375215353626532534132a054a143a1a051a031) = box19788_6_gram16_run0 :=
  box19788_6_gram16_run0_eq

def box19788_6_gram16 : Tree 12 := .close 22 0x5362653263203210215353622130321021535362213032106375215353626532534132a054a143a1a051a031
private theorem box19788_6_gram16_checked : box19788_6_gram16.checkToFrom row19788Orientation.signs (fun _ => false) box19788_6_gram14_right = true :=
  Tree.checkToFrom_close_eq box19788_6_gram16_run (by decide +kernel)

def box19788_6_gram14 : Tree 12 := .split 0 0x0 1 10 (147664134814978) box19788_6_gram15 box19788_6_gram16
private theorem box19788_6_gram14_checked : box19788_6_gram14.checkToFrom row19788Orientation.signs (fun _ => false) box19788_6_gram13_left = true :=
  Tree.checkToFrom_split_eq box19788_6_gram14_run box19788_6_gram14_left_eq box19788_6_gram14_right_eq box19788_6_gram15_checked box19788_6_gram16_checked

private def box19788_6_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19788_6_gram13_right.bind (run row19788Orientation.signs 25 0x5362653263203210637575a3215353623210637575a321535362653232a0213063203210637575a3a2532153a051503153a7))).map Grid.toRows)
private def box19788_6_gram17_run0 : Option (Grid 12) := box19788_6_gram17_run0Rows.map Grid.ofRows
private theorem box19788_6_gram17_run0_eq : (box19788_6_gram13_right.bind (run row19788Orientation.signs 25 0x5362653263203210637575a3215353623210637575a321535362653232a0213063203210637575a3a2532153a051503153a7)) = box19788_6_gram17_run0 := by decide +kernel

private theorem box19788_6_gram17_run : box19788_6_gram13_right.bind (run row19788Orientation.signs 25 0x5362653263203210637575a3215353623210637575a321535362653232a0213063203210637575a3a2532153a051503153a7) = box19788_6_gram17_run0 :=
  box19788_6_gram17_run0_eq

def box19788_6_gram17 : Tree 12 := .close 25 0x5362653263203210637575a3215353623210637575a321535362653232a0213063203210637575a3a2532153a051503153a7
private theorem box19788_6_gram17_checked : box19788_6_gram17.checkToFrom row19788Orientation.signs (fun _ => false) box19788_6_gram13_right = true :=
  Tree.checkToFrom_close_eq box19788_6_gram17_run (by decide +kernel)

def box19788_6_gram13 : Tree 12 := .split 0 0x0 3 10 (-41642035272242) box19788_6_gram14 box19788_6_gram17
private theorem box19788_6_gram13_checked : box19788_6_gram13.checkToFrom row19788Orientation.signs (fun _ => false) box19788_6_gram12_left = true :=
  Tree.checkToFrom_split_eq box19788_6_gram13_run box19788_6_gram13_left_eq box19788_6_gram13_right_eq box19788_6_gram14_checked box19788_6_gram17_checked

private theorem box19788_6_gram18_run : box19788_6_gram12_right.bind (run row19788Orientation.signs 0 0x0) = box19788_6_gram12_right :=
  run_from_zero row19788Orientation.signs 0 box19788_6_gram12_right

private def box19788_6_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19788Orientation.signs box19788_6_gram12_right 0 0 3 10 (-41476126011657) false).map Grid.toRows)
private def box19788_6_gram18_left : Option (Grid 12) := box19788_6_gram18_leftRows.map Grid.ofRows
private theorem box19788_6_gram18_left_eq : splitChild? row19788Orientation.signs box19788_6_gram12_right 0 0 3 10 (-41476126011657) false = box19788_6_gram18_left := by decide +kernel

private def box19788_6_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19788Orientation.signs box19788_6_gram12_right 0 0 3 10 (-41476126011657) true).map Grid.toRows)
private def box19788_6_gram18_right : Option (Grid 12) := box19788_6_gram18_rightRows.map Grid.ofRows
private theorem box19788_6_gram18_right_eq : splitChild? row19788Orientation.signs box19788_6_gram12_right 0 0 3 10 (-41476126011657) true = box19788_6_gram18_right := by decide +kernel

private def box19788_6_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19788_6_gram18_left.bind (run row19788Orientation.signs 1 0xa031))).map Grid.toRows)
private def box19788_6_gram19_run0 : Option (Grid 12) := box19788_6_gram19_run0Rows.map Grid.ofRows
private theorem box19788_6_gram19_run0_eq : (box19788_6_gram18_left.bind (run row19788Orientation.signs 1 0xa031)) = box19788_6_gram19_run0 := by decide +kernel

private theorem box19788_6_gram19_run : box19788_6_gram18_left.bind (run row19788Orientation.signs 1 0xa031) = box19788_6_gram19_run0 :=
  box19788_6_gram19_run0_eq

def box19788_6_gram19 : Tree 12 := .close 1 0xa031
private theorem box19788_6_gram19_checked : box19788_6_gram19.checkToFrom row19788Orientation.signs (fun _ => false) box19788_6_gram18_left = true :=
  Tree.checkToFrom_close_eq box19788_6_gram19_run (by decide +kernel)

private def box19788_6_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19788_6_gram18_right.bind (run row19788Orientation.signs 30 0xa17575a371535362653263203210637575a32153536221303210637575a32153536221303210637575a321535362657121303210637575a3215353a7))).map Grid.toRows)
private def box19788_6_gram20_run0 : Option (Grid 12) := box19788_6_gram20_run0Rows.map Grid.ofRows
private theorem box19788_6_gram20_run0_eq : (box19788_6_gram18_right.bind (run row19788Orientation.signs 30 0xa17575a371535362653263203210637575a32153536221303210637575a32153536221303210637575a321535362657121303210637575a3215353a7)) = box19788_6_gram20_run0 := by decide +kernel

private theorem box19788_6_gram20_run : box19788_6_gram18_right.bind (run row19788Orientation.signs 30 0xa17575a371535362653263203210637575a32153536221303210637575a32153536221303210637575a321535362657121303210637575a3215353a7) = box19788_6_gram20_run0 :=
  box19788_6_gram20_run0_eq

def box19788_6_gram20 : Tree 12 := .close 30 0xa17575a371535362653263203210637575a32153536221303210637575a32153536221303210637575a321535362657121303210637575a3215353a7
private theorem box19788_6_gram20_checked : box19788_6_gram20.checkToFrom row19788Orientation.signs (fun _ => false) box19788_6_gram18_right = true :=
  Tree.checkToFrom_close_eq box19788_6_gram20_run (by decide +kernel)

def box19788_6_gram18 : Tree 12 := .split 0 0x0 3 10 (-41476126011657) box19788_6_gram19 box19788_6_gram20
private theorem box19788_6_gram18_checked : box19788_6_gram18.checkToFrom row19788Orientation.signs (fun _ => false) box19788_6_gram12_right = true :=
  Tree.checkToFrom_split_eq box19788_6_gram18_run box19788_6_gram18_left_eq box19788_6_gram18_right_eq box19788_6_gram19_checked box19788_6_gram20_checked

def box19788_6_gram12 : Tree 12 := .split 0 0x0 1 10 (167234068039000) box19788_6_gram13 box19788_6_gram18
private theorem box19788_6_gram12_checked : box19788_6_gram12.checkToFrom row19788Orientation.signs (fun _ => false) box19788_6_gram4_right = true :=
  Tree.checkToFrom_split_eq box19788_6_gram12_run box19788_6_gram12_left_eq box19788_6_gram12_right_eq box19788_6_gram13_checked box19788_6_gram18_checked

def box19788_6_gram4 : Tree 12 := .split 0 0x0 3 10 (-63219962458506) box19788_6_gram5 box19788_6_gram12
private theorem box19788_6_gram4_checked : box19788_6_gram4.checkToFrom row19788Orientation.signs (fun _ => false) box19788_6_gram2_right = true :=
  Tree.checkToFrom_split_eq box19788_6_gram4_run box19788_6_gram4_left_eq box19788_6_gram4_right_eq box19788_6_gram5_checked box19788_6_gram12_checked

def box19788_6_gram2 : Tree 12 := .split 6 0x213063203210215321303210 1 10 (128094201590957) box19788_6_gram3 box19788_6_gram4
private theorem box19788_6_gram2_checked : box19788_6_gram2.checkToFrom row19788Orientation.signs (fun _ => false) box19788_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box19788_6_gram2_run box19788_6_gram2_left_eq box19788_6_gram2_right_eq box19788_6_gram3_checked box19788_6_gram4_checked

def box19788_6_gram0 : Tree 12 := .split 21 0x215365712130612032102153605260325021213032102153213032102153213032102153213032106375 3 10 (-106375816831033) box19788_6_gram1 box19788_6_gram2
private theorem box19788_6_gram0_checked : box19788_6_gram0.checkToFrom row19788Orientation.signs (fun _ => false) box19788_6_start = true :=
  Tree.checkToFrom_split_eq box19788_6_gram0_run box19788_6_gram0_left_eq box19788_6_gram0_right_eq box19788_6_gram1_checked box19788_6_gram2_checked

def box19788_6 : CoherenceTree 12 := .box box19788_6_gram0

theorem box19788_6_checked : box19788_6.withAngles row19788Pattern row19788Orientation.signs row19788Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row19788Pattern) (s := row19788Orientation.signs) (cuts := row19788Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box19788_6_gram0)
    box19788_6_start_eq box19788_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
