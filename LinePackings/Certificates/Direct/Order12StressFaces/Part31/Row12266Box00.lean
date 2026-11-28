module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12266Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12266Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12266 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12266_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12266Pattern row12266Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box12266_0_start : Option (Grid 12) := box12266_0_startRows.map Grid.ofRows
private theorem box12266_0_start_eq : (some (angleStart row12266Pattern row12266Cuts (203787883138514, 204157319045446))) = box12266_0_start := by decide +kernel

private def box12266_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_0_start.bind (run row12266Orientation.signs 6 0x321021303210213032102130))).map Grid.toRows)
private def box12266_0_gram0_run0 : Option (Grid 12) := box12266_0_gram0_run0Rows.map Grid.ofRows
private theorem box12266_0_gram0_run0_eq : (box12266_0_start.bind (run row12266Orientation.signs 6 0x321021303210213032102130)) = box12266_0_gram0_run0 := by decide +kernel

private theorem box12266_0_gram0_run : box12266_0_start.bind (run row12266Orientation.signs 6 0x321021303210213032102130) = box12266_0_gram0_run0 :=
  box12266_0_gram0_run0_eq

private def box12266_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_0_gram0_run0 0 0 3 4 (108883598559678) false).map Grid.toRows)
private def box12266_0_gram0_left : Option (Grid 12) := box12266_0_gram0_leftRows.map Grid.ofRows
private theorem box12266_0_gram0_left_eq : splitChild? row12266Orientation.signs box12266_0_gram0_run0 0 0 3 4 (108883598559678) false = box12266_0_gram0_left := by decide +kernel

private def box12266_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_0_gram0_run0 0 0 3 4 (108883598559678) true).map Grid.toRows)
private def box12266_0_gram0_right : Option (Grid 12) := box12266_0_gram0_rightRows.map Grid.ofRows
private theorem box12266_0_gram0_right_eq : splitChild? row12266Orientation.signs box12266_0_gram0_run0 0 0 3 4 (108883598559678) true = box12266_0_gram0_right := by decide +kernel

private theorem box12266_0_gram1_run : box12266_0_gram0_left.bind (run row12266Orientation.signs 0 0x0) = box12266_0_gram0_left :=
  run_from_zero row12266Orientation.signs 0 box12266_0_gram0_left

private def box12266_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_0_gram0_left 0 0 3 6 (108883598559678) false).map Grid.toRows)
private def box12266_0_gram1_left : Option (Grid 12) := box12266_0_gram1_leftRows.map Grid.ofRows
private theorem box12266_0_gram1_left_eq : splitChild? row12266Orientation.signs box12266_0_gram0_left 0 0 3 6 (108883598559678) false = box12266_0_gram1_left := by decide +kernel

private def box12266_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_0_gram0_left 0 0 3 6 (108883598559678) true).map Grid.toRows)
private def box12266_0_gram1_right : Option (Grid 12) := box12266_0_gram1_rightRows.map Grid.ofRows
private theorem box12266_0_gram1_right_eq : splitChild? row12266Orientation.signs box12266_0_gram0_left 0 0 3 6 (108883598559678) true = box12266_0_gram1_right := by decide +kernel

private def box12266_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_0_gram1_left.bind (run row12266Orientation.signs 1 0x6173))).map Grid.toRows)
private def box12266_0_gram2_run0 : Option (Grid 12) := box12266_0_gram2_run0Rows.map Grid.ofRows
private theorem box12266_0_gram2_run0_eq : (box12266_0_gram1_left.bind (run row12266Orientation.signs 1 0x6173)) = box12266_0_gram2_run0 := by decide +kernel

private theorem box12266_0_gram2_run : box12266_0_gram1_left.bind (run row12266Orientation.signs 1 0x6173) = box12266_0_gram2_run0 :=
  box12266_0_gram2_run0_eq

private def box12266_0_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_0_gram2_run0 0 0 4 6 (-108883598559678) false).map Grid.toRows)
private def box12266_0_gram2_left : Option (Grid 12) := box12266_0_gram2_leftRows.map Grid.ofRows
private theorem box12266_0_gram2_left_eq : splitChild? row12266Orientation.signs box12266_0_gram2_run0 0 0 4 6 (-108883598559678) false = box12266_0_gram2_left := by decide +kernel

private def box12266_0_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_0_gram2_run0 0 0 4 6 (-108883598559678) true).map Grid.toRows)
private def box12266_0_gram2_right : Option (Grid 12) := box12266_0_gram2_rightRows.map Grid.ofRows
private theorem box12266_0_gram2_right_eq : splitChild? row12266Orientation.signs box12266_0_gram2_run0 0 0 4 6 (-108883598559678) true = box12266_0_gram2_right := by decide +kernel

private theorem box12266_0_gram3_run : box12266_0_gram2_left.bind (run row12266Orientation.signs 0 0x0) = box12266_0_gram2_left :=
  run_from_zero row12266Orientation.signs 0 box12266_0_gram2_left

private def box12266_0_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_0_gram2_left 0 0 3 4 (61246738316794) false).map Grid.toRows)
private def box12266_0_gram3_left : Option (Grid 12) := box12266_0_gram3_leftRows.map Grid.ofRows
private theorem box12266_0_gram3_left_eq : splitChild? row12266Orientation.signs box12266_0_gram2_left 0 0 3 4 (61246738316794) false = box12266_0_gram3_left := by decide +kernel

private def box12266_0_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_0_gram2_left 0 0 3 4 (61246738316794) true).map Grid.toRows)
private def box12266_0_gram3_right : Option (Grid 12) := box12266_0_gram3_rightRows.map Grid.ofRows
private theorem box12266_0_gram3_right_eq : splitChild? row12266Orientation.signs box12266_0_gram2_left 0 0 3 4 (61246738316794) true = box12266_0_gram3_right := by decide +kernel

private def box12266_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_0_gram3_left.bind (run row12266Orientation.signs 2 0x74314031))).map Grid.toRows)
private def box12266_0_gram4_run0 : Option (Grid 12) := box12266_0_gram4_run0Rows.map Grid.ofRows
private theorem box12266_0_gram4_run0_eq : (box12266_0_gram3_left.bind (run row12266Orientation.signs 2 0x74314031)) = box12266_0_gram4_run0 := by decide +kernel

private theorem box12266_0_gram4_run : box12266_0_gram3_left.bind (run row12266Orientation.signs 2 0x74314031) = box12266_0_gram4_run0 :=
  box12266_0_gram4_run0_eq

private def box12266_0_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_0_gram4_run0 0 0 3 6 (61246738316794) false).map Grid.toRows)
private def box12266_0_gram4_left : Option (Grid 12) := box12266_0_gram4_leftRows.map Grid.ofRows
private theorem box12266_0_gram4_left_eq : splitChild? row12266Orientation.signs box12266_0_gram4_run0 0 0 3 6 (61246738316794) false = box12266_0_gram4_left := by decide +kernel

private def box12266_0_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_0_gram4_run0 0 0 3 6 (61246738316794) true).map Grid.toRows)
private def box12266_0_gram4_right : Option (Grid 12) := box12266_0_gram4_rightRows.map Grid.ofRows
private theorem box12266_0_gram4_right_eq : splitChild? row12266Orientation.signs box12266_0_gram4_run0 0 0 3 6 (61246738316794) true = box12266_0_gram4_right := by decide +kernel

private def box12266_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_0_gram4_left.bind (run row12266Orientation.signs 3 0xa7b2a3767263))).map Grid.toRows)
private def box12266_0_gram5_run0 : Option (Grid 12) := box12266_0_gram5_run0Rows.map Grid.ofRows
private theorem box12266_0_gram5_run0_eq : (box12266_0_gram4_left.bind (run row12266Orientation.signs 3 0xa7b2a3767263)) = box12266_0_gram5_run0 := by decide +kernel

private theorem box12266_0_gram5_run : box12266_0_gram4_left.bind (run row12266Orientation.signs 3 0xa7b2a3767263) = box12266_0_gram5_run0 :=
  box12266_0_gram5_run0_eq

private def box12266_0_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_0_gram5_run0 0 0 4 6 (-156520458802562) false).map Grid.toRows)
private def box12266_0_gram5_left : Option (Grid 12) := box12266_0_gram5_leftRows.map Grid.ofRows
private theorem box12266_0_gram5_left_eq : splitChild? row12266Orientation.signs box12266_0_gram5_run0 0 0 4 6 (-156520458802562) false = box12266_0_gram5_left := by decide +kernel

private def box12266_0_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_0_gram5_run0 0 0 4 6 (-156520458802562) true).map Grid.toRows)
private def box12266_0_gram5_right : Option (Grid 12) := box12266_0_gram5_rightRows.map Grid.ofRows
private theorem box12266_0_gram5_right_eq : splitChild? row12266Orientation.signs box12266_0_gram5_run0 0 0 4 6 (-156520458802562) true = box12266_0_gram5_right := by decide +kernel

private def box12266_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_0_gram5_left.bind (run row12266Orientation.signs 5 0x74a6a796a394a9649364))).map Grid.toRows)
private def box12266_0_gram6_run0 : Option (Grid 12) := box12266_0_gram6_run0Rows.map Grid.ofRows
private theorem box12266_0_gram6_run0_eq : (box12266_0_gram5_left.bind (run row12266Orientation.signs 5 0x74a6a796a394a9649364)) = box12266_0_gram6_run0 := by decide +kernel

private theorem box12266_0_gram6_run : box12266_0_gram5_left.bind (run row12266Orientation.signs 5 0x74a6a796a394a9649364) = box12266_0_gram6_run0 :=
  box12266_0_gram6_run0_eq

private def box12266_0_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_0_gram6_run0 0 0 3 4 (37428308195352) false).map Grid.toRows)
private def box12266_0_gram6_left : Option (Grid 12) := box12266_0_gram6_leftRows.map Grid.ofRows
private theorem box12266_0_gram6_left_eq : splitChild? row12266Orientation.signs box12266_0_gram6_run0 0 0 3 4 (37428308195352) false = box12266_0_gram6_left := by decide +kernel

private def box12266_0_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_0_gram6_run0 0 0 3 4 (37428308195352) true).map Grid.toRows)
private def box12266_0_gram6_right : Option (Grid 12) := box12266_0_gram6_rightRows.map Grid.ofRows
private theorem box12266_0_gram6_right_eq : splitChild? row12266Orientation.signs box12266_0_gram6_run0 0 0 3 4 (37428308195352) true = box12266_0_gram6_right := by decide +kernel

private def box12266_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_0_gram6_left.bind (run row12266Orientation.signs 2 0x63a4a364))).map Grid.toRows)
private def box12266_0_gram7_run0 : Option (Grid 12) := box12266_0_gram7_run0Rows.map Grid.ofRows
private theorem box12266_0_gram7_run0_eq : (box12266_0_gram6_left.bind (run row12266Orientation.signs 2 0x63a4a364)) = box12266_0_gram7_run0 := by decide +kernel

private theorem box12266_0_gram7_run : box12266_0_gram6_left.bind (run row12266Orientation.signs 2 0x63a4a364) = box12266_0_gram7_run0 :=
  box12266_0_gram7_run0_eq

def box12266_0_gram7 : Tree 12 := .close 2 0x63a4a364
private theorem box12266_0_gram7_checked : box12266_0_gram7.checkToFrom row12266Orientation.signs (fun _ => false) box12266_0_gram6_left = true :=
  Tree.checkToFrom_close_eq box12266_0_gram7_run (by decide +kernel)

private def box12266_0_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_0_gram6_right.bind (run row12266Orientation.signs 4 0x7063704360434031))).map Grid.toRows)
private def box12266_0_gram8_run0 : Option (Grid 12) := box12266_0_gram8_run0Rows.map Grid.ofRows
private theorem box12266_0_gram8_run0_eq : (box12266_0_gram6_right.bind (run row12266Orientation.signs 4 0x7063704360434031)) = box12266_0_gram8_run0 := by decide +kernel

private theorem box12266_0_gram8_run : box12266_0_gram6_right.bind (run row12266Orientation.signs 4 0x7063704360434031) = box12266_0_gram8_run0 :=
  box12266_0_gram8_run0_eq

def box12266_0_gram8 : Tree 12 := .close 4 0x7063704360434031
private theorem box12266_0_gram8_checked : box12266_0_gram8.checkToFrom row12266Orientation.signs (fun _ => false) box12266_0_gram6_right = true :=
  Tree.checkToFrom_close_eq box12266_0_gram8_run (by decide +kernel)

def box12266_0_gram6 : Tree 12 := .split 5 0x74a6a796a394a9649364 3 4 (37428308195352) box12266_0_gram7 box12266_0_gram8
private theorem box12266_0_gram6_checked : box12266_0_gram6.checkToFrom row12266Orientation.signs (fun _ => false) box12266_0_gram5_left = true :=
  Tree.checkToFrom_split_eq box12266_0_gram6_run box12266_0_gram6_left_eq box12266_0_gram6_right_eq box12266_0_gram7_checked box12266_0_gram8_checked

private def box12266_0_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_0_gram5_right.bind (run row12266Orientation.signs 9 0x4073704374a6a794743074a6a96470636043))).map Grid.toRows)
private def box12266_0_gram9_run0 : Option (Grid 12) := box12266_0_gram9_run0Rows.map Grid.ofRows
private theorem box12266_0_gram9_run0_eq : (box12266_0_gram5_right.bind (run row12266Orientation.signs 9 0x4073704374a6a794743074a6a96470636043)) = box12266_0_gram9_run0 := by decide +kernel

private theorem box12266_0_gram9_run : box12266_0_gram5_right.bind (run row12266Orientation.signs 9 0x4073704374a6a794743074a6a96470636043) = box12266_0_gram9_run0 :=
  box12266_0_gram9_run0_eq

def box12266_0_gram9 : Tree 12 := .close 9 0x4073704374a6a794743074a6a96470636043
private theorem box12266_0_gram9_checked : box12266_0_gram9.checkToFrom row12266Orientation.signs (fun _ => false) box12266_0_gram5_right = true :=
  Tree.checkToFrom_close_eq box12266_0_gram9_run (by decide +kernel)

def box12266_0_gram5 : Tree 12 := .split 3 0xa7b2a3767263 4 6 (-156520458802562) box12266_0_gram6 box12266_0_gram9
private theorem box12266_0_gram5_checked : box12266_0_gram5.checkToFrom row12266Orientation.signs (fun _ => false) box12266_0_gram4_left = true :=
  Tree.checkToFrom_split_eq box12266_0_gram5_run box12266_0_gram5_left_eq box12266_0_gram5_right_eq box12266_0_gram6_checked box12266_0_gram9_checked

private def box12266_0_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_0_gram4_right.bind (run row12266Orientation.signs 1 0xa376))).map Grid.toRows)
private def box12266_0_gram10_run0 : Option (Grid 12) := box12266_0_gram10_run0Rows.map Grid.ofRows
private theorem box12266_0_gram10_run0_eq : (box12266_0_gram4_right.bind (run row12266Orientation.signs 1 0xa376)) = box12266_0_gram10_run0 := by decide +kernel

private theorem box12266_0_gram10_run : box12266_0_gram4_right.bind (run row12266Orientation.signs 1 0xa376) = box12266_0_gram10_run0 :=
  box12266_0_gram10_run0_eq

private def box12266_0_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_0_gram10_run0 0 0 4 6 (-156520458802562) false).map Grid.toRows)
private def box12266_0_gram10_left : Option (Grid 12) := box12266_0_gram10_leftRows.map Grid.ofRows
private theorem box12266_0_gram10_left_eq : splitChild? row12266Orientation.signs box12266_0_gram10_run0 0 0 4 6 (-156520458802562) false = box12266_0_gram10_left := by decide +kernel

private def box12266_0_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_0_gram10_run0 0 0 4 6 (-156520458802562) true).map Grid.toRows)
private def box12266_0_gram10_right : Option (Grid 12) := box12266_0_gram10_rightRows.map Grid.ofRows
private theorem box12266_0_gram10_right_eq : splitChild? row12266Orientation.signs box12266_0_gram10_run0 0 0 4 6 (-156520458802562) true = box12266_0_gram10_right := by decide +kernel

private def box12266_0_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_0_gram10_left.bind (run row12266Orientation.signs 12 0x63a4a36464a3a342423032a4a3944296a37692a6a796a964))).map Grid.toRows)
private def box12266_0_gram11_run0 : Option (Grid 12) := box12266_0_gram11_run0Rows.map Grid.ofRows
private theorem box12266_0_gram11_run0_eq : (box12266_0_gram10_left.bind (run row12266Orientation.signs 12 0x63a4a36464a3a342423032a4a3944296a37692a6a796a964)) = box12266_0_gram11_run0 := by decide +kernel

private theorem box12266_0_gram11_run : box12266_0_gram10_left.bind (run row12266Orientation.signs 12 0x63a4a36464a3a342423032a4a3944296a37692a6a796a964) = box12266_0_gram11_run0 :=
  box12266_0_gram11_run0_eq

def box12266_0_gram11 : Tree 12 := .close 12 0x63a4a36464a3a342423032a4a3944296a37692a6a796a964
private theorem box12266_0_gram11_checked : box12266_0_gram11.checkToFrom row12266Orientation.signs (fun _ => false) box12266_0_gram10_left = true :=
  Tree.checkToFrom_close_eq box12266_0_gram11_run (by decide +kernel)

private def box12266_0_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_0_gram10_right.bind (run row12266Orientation.signs 3 0x93a6a394a964))).map Grid.toRows)
private def box12266_0_gram12_run0 : Option (Grid 12) := box12266_0_gram12_run0Rows.map Grid.ofRows
private theorem box12266_0_gram12_run0_eq : (box12266_0_gram10_right.bind (run row12266Orientation.signs 3 0x93a6a394a964)) = box12266_0_gram12_run0 := by decide +kernel

private theorem box12266_0_gram12_run : box12266_0_gram10_right.bind (run row12266Orientation.signs 3 0x93a6a394a964) = box12266_0_gram12_run0 :=
  box12266_0_gram12_run0_eq

private def box12266_0_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_0_gram12_run0 0 0 3 4 (37428308195352) false).map Grid.toRows)
private def box12266_0_gram12_left : Option (Grid 12) := box12266_0_gram12_leftRows.map Grid.ofRows
private theorem box12266_0_gram12_left_eq : splitChild? row12266Orientation.signs box12266_0_gram12_run0 0 0 3 4 (37428308195352) false = box12266_0_gram12_left := by decide +kernel

private def box12266_0_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_0_gram12_run0 0 0 3 4 (37428308195352) true).map Grid.toRows)
private def box12266_0_gram12_right : Option (Grid 12) := box12266_0_gram12_rightRows.map Grid.ofRows
private theorem box12266_0_gram12_right_eq : splitChild? row12266Orientation.signs box12266_0_gram12_run0 0 0 3 4 (37428308195352) true = box12266_0_gram12_right := by decide +kernel

private def box12266_0_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_0_gram12_left.bind (run row12266Orientation.signs 4 0x43a663a4a3949341))).map Grid.toRows)
private def box12266_0_gram13_run0 : Option (Grid 12) := box12266_0_gram13_run0Rows.map Grid.ofRows
private theorem box12266_0_gram13_run0_eq : (box12266_0_gram12_left.bind (run row12266Orientation.signs 4 0x43a663a4a3949341)) = box12266_0_gram13_run0 := by decide +kernel

private theorem box12266_0_gram13_run : box12266_0_gram12_left.bind (run row12266Orientation.signs 4 0x43a663a4a3949341) = box12266_0_gram13_run0 :=
  box12266_0_gram13_run0_eq

def box12266_0_gram13 : Tree 12 := .close 4 0x43a663a4a3949341
private theorem box12266_0_gram13_checked : box12266_0_gram13.checkToFrom row12266Orientation.signs (fun _ => false) box12266_0_gram12_left = true :=
  Tree.checkToFrom_close_eq box12266_0_gram13_run (by decide +kernel)

private def box12266_0_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_0_gram12_right.bind (run row12266Orientation.signs 4 0x63a4a36463a4a394))).map Grid.toRows)
private def box12266_0_gram14_run0 : Option (Grid 12) := box12266_0_gram14_run0Rows.map Grid.ofRows
private theorem box12266_0_gram14_run0_eq : (box12266_0_gram12_right.bind (run row12266Orientation.signs 4 0x63a4a36463a4a394)) = box12266_0_gram14_run0 := by decide +kernel

private theorem box12266_0_gram14_run : box12266_0_gram12_right.bind (run row12266Orientation.signs 4 0x63a4a36463a4a394) = box12266_0_gram14_run0 :=
  box12266_0_gram14_run0_eq

def box12266_0_gram14 : Tree 12 := .close 4 0x63a4a36463a4a394
private theorem box12266_0_gram14_checked : box12266_0_gram14.checkToFrom row12266Orientation.signs (fun _ => false) box12266_0_gram12_right = true :=
  Tree.checkToFrom_close_eq box12266_0_gram14_run (by decide +kernel)

def box12266_0_gram12 : Tree 12 := .split 3 0x93a6a394a964 3 4 (37428308195352) box12266_0_gram13 box12266_0_gram14
private theorem box12266_0_gram12_checked : box12266_0_gram12.checkToFrom row12266Orientation.signs (fun _ => false) box12266_0_gram10_right = true :=
  Tree.checkToFrom_split_eq box12266_0_gram12_run box12266_0_gram12_left_eq box12266_0_gram12_right_eq box12266_0_gram13_checked box12266_0_gram14_checked

def box12266_0_gram10 : Tree 12 := .split 1 0xa376 4 6 (-156520458802562) box12266_0_gram11 box12266_0_gram12
private theorem box12266_0_gram10_checked : box12266_0_gram10.checkToFrom row12266Orientation.signs (fun _ => false) box12266_0_gram4_right = true :=
  Tree.checkToFrom_split_eq box12266_0_gram10_run box12266_0_gram10_left_eq box12266_0_gram10_right_eq box12266_0_gram11_checked box12266_0_gram12_checked

def box12266_0_gram4 : Tree 12 := .split 2 0x74314031 3 6 (61246738316794) box12266_0_gram5 box12266_0_gram10
private theorem box12266_0_gram4_checked : box12266_0_gram4.checkToFrom row12266Orientation.signs (fun _ => false) box12266_0_gram3_left = true :=
  Tree.checkToFrom_split_eq box12266_0_gram4_run box12266_0_gram4_left_eq box12266_0_gram4_right_eq box12266_0_gram5_checked box12266_0_gram10_checked

private def box12266_0_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_0_gram3_right.bind (run row12266Orientation.signs 1 0x4031))).map Grid.toRows)
private def box12266_0_gram15_run0 : Option (Grid 12) := box12266_0_gram15_run0Rows.map Grid.ofRows
private theorem box12266_0_gram15_run0_eq : (box12266_0_gram3_right.bind (run row12266Orientation.signs 1 0x4031)) = box12266_0_gram15_run0 := by decide +kernel

private theorem box12266_0_gram15_run : box12266_0_gram3_right.bind (run row12266Orientation.signs 1 0x4031) = box12266_0_gram15_run0 :=
  box12266_0_gram15_run0_eq

private def box12266_0_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_0_gram15_run0 0 0 3 6 (61246738316794) false).map Grid.toRows)
private def box12266_0_gram15_left : Option (Grid 12) := box12266_0_gram15_leftRows.map Grid.ofRows
private theorem box12266_0_gram15_left_eq : splitChild? row12266Orientation.signs box12266_0_gram15_run0 0 0 3 6 (61246738316794) false = box12266_0_gram15_left := by decide +kernel

private def box12266_0_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_0_gram15_run0 0 0 3 6 (61246738316794) true).map Grid.toRows)
private def box12266_0_gram15_right : Option (Grid 12) := box12266_0_gram15_rightRows.map Grid.ofRows
private theorem box12266_0_gram15_right_eq : splitChild? row12266Orientation.signs box12266_0_gram15_run0 0 0 3 6 (61246738316794) true = box12266_0_gram15_right := by decide +kernel

private def box12266_0_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_0_gram15_left.bind (run row12266Orientation.signs 3 0xa7b2a3767263))).map Grid.toRows)
private def box12266_0_gram16_run0 : Option (Grid 12) := box12266_0_gram16_run0Rows.map Grid.ofRows
private theorem box12266_0_gram16_run0_eq : (box12266_0_gram15_left.bind (run row12266Orientation.signs 3 0xa7b2a3767263)) = box12266_0_gram16_run0 := by decide +kernel

private theorem box12266_0_gram16_run : box12266_0_gram15_left.bind (run row12266Orientation.signs 3 0xa7b2a3767263) = box12266_0_gram16_run0 :=
  box12266_0_gram16_run0_eq

private def box12266_0_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_0_gram16_run0 0 0 4 6 (-156520458802562) false).map Grid.toRows)
private def box12266_0_gram16_left : Option (Grid 12) := box12266_0_gram16_leftRows.map Grid.ofRows
private theorem box12266_0_gram16_left_eq : splitChild? row12266Orientation.signs box12266_0_gram16_run0 0 0 4 6 (-156520458802562) false = box12266_0_gram16_left := by decide +kernel

private def box12266_0_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_0_gram16_run0 0 0 4 6 (-156520458802562) true).map Grid.toRows)
private def box12266_0_gram16_right : Option (Grid 12) := box12266_0_gram16_rightRows.map Grid.ofRows
private theorem box12266_0_gram16_right_eq : splitChild? row12266Orientation.signs box12266_0_gram16_run0 0 0 4 6 (-156520458802562) true = box12266_0_gram16_right := by decide +kernel

private def box12266_0_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_0_gram16_left.bind (run row12266Orientation.signs 7 0x42633240429692a642a6a394a964))).map Grid.toRows)
private def box12266_0_gram17_run0 : Option (Grid 12) := box12266_0_gram17_run0Rows.map Grid.ofRows
private theorem box12266_0_gram17_run0_eq : (box12266_0_gram16_left.bind (run row12266Orientation.signs 7 0x42633240429692a642a6a394a964)) = box12266_0_gram17_run0 := by decide +kernel

private theorem box12266_0_gram17_run : box12266_0_gram16_left.bind (run row12266Orientation.signs 7 0x42633240429692a642a6a394a964) = box12266_0_gram17_run0 :=
  box12266_0_gram17_run0_eq

private def box12266_0_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_0_gram17_run0 0 0 3 4 (85065168438236) false).map Grid.toRows)
private def box12266_0_gram17_left : Option (Grid 12) := box12266_0_gram17_leftRows.map Grid.ofRows
private theorem box12266_0_gram17_left_eq : splitChild? row12266Orientation.signs box12266_0_gram17_run0 0 0 3 4 (85065168438236) false = box12266_0_gram17_left := by decide +kernel

private def box12266_0_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_0_gram17_run0 0 0 3 4 (85065168438236) true).map Grid.toRows)
private def box12266_0_gram17_right : Option (Grid 12) := box12266_0_gram17_rightRows.map Grid.ofRows
private theorem box12266_0_gram17_right_eq : splitChild? row12266Orientation.signs box12266_0_gram17_run0 0 0 3 4 (85065168438236) true = box12266_0_gram17_right := by decide +kernel

private def box12266_0_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_0_gram17_left.bind (run row12266Orientation.signs 15 0x207372437043423132407430213074a6a76342637063a342423132402130))).map Grid.toRows)
private def box12266_0_gram18_run0 : Option (Grid 12) := box12266_0_gram18_run0Rows.map Grid.ofRows
private theorem box12266_0_gram18_run0_eq : (box12266_0_gram17_left.bind (run row12266Orientation.signs 15 0x207372437043423132407430213074a6a76342637063a342423132402130)) = box12266_0_gram18_run0 := by decide +kernel

private theorem box12266_0_gram18_run : box12266_0_gram17_left.bind (run row12266Orientation.signs 15 0x207372437043423132407430213074a6a76342637063a342423132402130) = box12266_0_gram18_run0 :=
  box12266_0_gram18_run0_eq

def box12266_0_gram18 : Tree 12 := .close 15 0x207372437043423132407430213074a6a76342637063a342423132402130
private theorem box12266_0_gram18_checked : box12266_0_gram18.checkToFrom row12266Orientation.signs (fun _ => false) box12266_0_gram17_left = true :=
  Tree.checkToFrom_close_eq box12266_0_gram18_run (by decide +kernel)

private def box12266_0_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_0_gram17_right.bind (run row12266Orientation.signs 29 0x72a1a271a7217240a1407430213074a670a6a07672a37263426370636043a342a04260324031a7213240a14043104263a0424231403132402130))).map Grid.toRows)
private def box12266_0_gram19_run0 : Option (Grid 12) := box12266_0_gram19_run0Rows.map Grid.ofRows
private theorem box12266_0_gram19_run0_eq : (box12266_0_gram17_right.bind (run row12266Orientation.signs 29 0x72a1a271a7217240a1407430213074a670a6a07672a37263426370636043a342a04260324031a7213240a14043104263a0424231403132402130)) = box12266_0_gram19_run0 := by decide +kernel

private theorem box12266_0_gram19_run : box12266_0_gram17_right.bind (run row12266Orientation.signs 29 0x72a1a271a7217240a1407430213074a670a6a07672a37263426370636043a342a04260324031a7213240a14043104263a0424231403132402130) = box12266_0_gram19_run0 :=
  box12266_0_gram19_run0_eq

def box12266_0_gram19 : Tree 12 := .close 29 0x72a1a271a7217240a1407430213074a670a6a07672a37263426370636043a342a04260324031a7213240a14043104263a0424231403132402130
private theorem box12266_0_gram19_checked : box12266_0_gram19.checkToFrom row12266Orientation.signs (fun _ => false) box12266_0_gram17_right = true :=
  Tree.checkToFrom_close_eq box12266_0_gram19_run (by decide +kernel)

def box12266_0_gram17 : Tree 12 := .split 7 0x42633240429692a642a6a394a964 3 4 (85065168438236) box12266_0_gram18 box12266_0_gram19
private theorem box12266_0_gram17_checked : box12266_0_gram17.checkToFrom row12266Orientation.signs (fun _ => false) box12266_0_gram16_left = true :=
  Tree.checkToFrom_split_eq box12266_0_gram17_run box12266_0_gram17_left_eq box12266_0_gram17_right_eq box12266_0_gram18_checked box12266_0_gram19_checked

private def box12266_0_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_0_gram16_right.bind (run row12266Orientation.signs 9 0x704374a6a794743074a67496a96470636043))).map Grid.toRows)
private def box12266_0_gram20_run0 : Option (Grid 12) := box12266_0_gram20_run0Rows.map Grid.ofRows
private theorem box12266_0_gram20_run0_eq : (box12266_0_gram16_right.bind (run row12266Orientation.signs 9 0x704374a6a794743074a67496a96470636043)) = box12266_0_gram20_run0 := by decide +kernel

private theorem box12266_0_gram20_run : box12266_0_gram16_right.bind (run row12266Orientation.signs 9 0x704374a6a794743074a67496a96470636043) = box12266_0_gram20_run0 :=
  box12266_0_gram20_run0_eq

def box12266_0_gram20 : Tree 12 := .close 9 0x704374a6a794743074a67496a96470636043
private theorem box12266_0_gram20_checked : box12266_0_gram20.checkToFrom row12266Orientation.signs (fun _ => false) box12266_0_gram16_right = true :=
  Tree.checkToFrom_close_eq box12266_0_gram20_run (by decide +kernel)

def box12266_0_gram16 : Tree 12 := .split 3 0xa7b2a3767263 4 6 (-156520458802562) box12266_0_gram17 box12266_0_gram20
private theorem box12266_0_gram16_checked : box12266_0_gram16.checkToFrom row12266Orientation.signs (fun _ => false) box12266_0_gram15_left = true :=
  Tree.checkToFrom_split_eq box12266_0_gram16_run box12266_0_gram16_left_eq box12266_0_gram16_right_eq box12266_0_gram17_checked box12266_0_gram20_checked

private def box12266_0_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_0_gram15_right.bind (run row12266Orientation.signs 1 0xa376))).map Grid.toRows)
private def box12266_0_gram21_run0 : Option (Grid 12) := box12266_0_gram21_run0Rows.map Grid.ofRows
private theorem box12266_0_gram21_run0_eq : (box12266_0_gram15_right.bind (run row12266Orientation.signs 1 0xa376)) = box12266_0_gram21_run0 := by decide +kernel

private theorem box12266_0_gram21_run : box12266_0_gram15_right.bind (run row12266Orientation.signs 1 0xa376) = box12266_0_gram21_run0 :=
  box12266_0_gram21_run0_eq

private def box12266_0_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_0_gram21_run0 0 0 4 6 (-156520458802562) false).map Grid.toRows)
private def box12266_0_gram21_left : Option (Grid 12) := box12266_0_gram21_leftRows.map Grid.ofRows
private theorem box12266_0_gram21_left_eq : splitChild? row12266Orientation.signs box12266_0_gram21_run0 0 0 4 6 (-156520458802562) false = box12266_0_gram21_left := by decide +kernel

private def box12266_0_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_0_gram21_run0 0 0 4 6 (-156520458802562) true).map Grid.toRows)
private def box12266_0_gram21_right : Option (Grid 12) := box12266_0_gram21_rightRows.map Grid.ofRows
private theorem box12266_0_gram21_right_eq : splitChild? row12266Orientation.signs box12266_0_gram21_run0 0 0 4 6 (-156520458802562) true = box12266_0_gram21_right := by decide +kernel

private def box12266_0_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_0_gram21_left.bind (run row12266Orientation.signs 24 0xa3424296a3769274a7327432324042a37263a3424231324021304276a394726332404296a37674a692a642a6a796a964))).map Grid.toRows)
private def box12266_0_gram22_run0 : Option (Grid 12) := box12266_0_gram22_run0Rows.map Grid.ofRows
private theorem box12266_0_gram22_run0_eq : (box12266_0_gram21_left.bind (run row12266Orientation.signs 24 0xa3424296a3769274a7327432324042a37263a3424231324021304276a394726332404296a37674a692a642a6a796a964)) = box12266_0_gram22_run0 := by decide +kernel

private theorem box12266_0_gram22_run : box12266_0_gram21_left.bind (run row12266Orientation.signs 24 0xa3424296a3769274a7327432324042a37263a3424231324021304276a394726332404296a37674a692a642a6a796a964) = box12266_0_gram22_run0 :=
  box12266_0_gram22_run0_eq

def box12266_0_gram22 : Tree 12 := .close 24 0xa3424296a3769274a7327432324042a37263a3424231324021304276a394726332404296a37674a692a642a6a796a964
private theorem box12266_0_gram22_checked : box12266_0_gram22.checkToFrom row12266Orientation.signs (fun _ => false) box12266_0_gram21_left = true :=
  Tree.checkToFrom_close_eq box12266_0_gram22_run (by decide +kernel)

private def box12266_0_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_0_gram21_right.bind (run row12266Orientation.signs 2 0x4296a964))).map Grid.toRows)
private def box12266_0_gram23_run0 : Option (Grid 12) := box12266_0_gram23_run0Rows.map Grid.ofRows
private theorem box12266_0_gram23_run0_eq : (box12266_0_gram21_right.bind (run row12266Orientation.signs 2 0x4296a964)) = box12266_0_gram23_run0 := by decide +kernel

private theorem box12266_0_gram23_run : box12266_0_gram21_right.bind (run row12266Orientation.signs 2 0x4296a964) = box12266_0_gram23_run0 :=
  box12266_0_gram23_run0_eq

private def box12266_0_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_0_gram23_run0 0 0 3 4 (85065168438236) false).map Grid.toRows)
private def box12266_0_gram23_left : Option (Grid 12) := box12266_0_gram23_leftRows.map Grid.ofRows
private theorem box12266_0_gram23_left_eq : splitChild? row12266Orientation.signs box12266_0_gram23_run0 0 0 3 4 (85065168438236) false = box12266_0_gram23_left := by decide +kernel

private def box12266_0_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_0_gram23_run0 0 0 3 4 (85065168438236) true).map Grid.toRows)
private def box12266_0_gram23_right : Option (Grid 12) := box12266_0_gram23_rightRows.map Grid.ofRows
private theorem box12266_0_gram23_right_eq : splitChild? row12266Orientation.signs box12266_0_gram23_run0 0 0 3 4 (85065168438236) true = box12266_0_gram23_right := by decide +kernel

private def box12266_0_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_0_gram23_left.bind (run row12266Orientation.signs 12 0x432043a6a376a36442636340324064304210a39460434031))).map Grid.toRows)
private def box12266_0_gram24_run0 : Option (Grid 12) := box12266_0_gram24_run0Rows.map Grid.ofRows
private theorem box12266_0_gram24_run0_eq : (box12266_0_gram23_left.bind (run row12266Orientation.signs 12 0x432043a6a376a36442636340324064304210a39460434031)) = box12266_0_gram24_run0 := by decide +kernel

private theorem box12266_0_gram24_run : box12266_0_gram23_left.bind (run row12266Orientation.signs 12 0x432043a6a376a36442636340324064304210a39460434031) = box12266_0_gram24_run0 :=
  box12266_0_gram24_run0_eq

def box12266_0_gram24 : Tree 12 := .close 12 0x432043a6a376a36442636340324064304210a39460434031
private theorem box12266_0_gram24_checked : box12266_0_gram24.checkToFrom row12266Orientation.signs (fun _ => false) box12266_0_gram23_left = true :=
  Tree.checkToFrom_close_eq box12266_0_gram24_run (by decide +kernel)

private def box12266_0_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_0_gram23_right.bind (run row12266Orientation.signs 19 0xa376a342a732423132402130431042969276a364726342314031324043104210a39493644031))).map Grid.toRows)
private def box12266_0_gram25_run0 : Option (Grid 12) := box12266_0_gram25_run0Rows.map Grid.ofRows
private theorem box12266_0_gram25_run0_eq : (box12266_0_gram23_right.bind (run row12266Orientation.signs 19 0xa376a342a732423132402130431042969276a364726342314031324043104210a39493644031)) = box12266_0_gram25_run0 := by decide +kernel

private theorem box12266_0_gram25_run : box12266_0_gram23_right.bind (run row12266Orientation.signs 19 0xa376a342a732423132402130431042969276a364726342314031324043104210a39493644031) = box12266_0_gram25_run0 :=
  box12266_0_gram25_run0_eq

def box12266_0_gram25 : Tree 12 := .close 19 0xa376a342a732423132402130431042969276a364726342314031324043104210a39493644031
private theorem box12266_0_gram25_checked : box12266_0_gram25.checkToFrom row12266Orientation.signs (fun _ => false) box12266_0_gram23_right = true :=
  Tree.checkToFrom_close_eq box12266_0_gram25_run (by decide +kernel)

def box12266_0_gram23 : Tree 12 := .split 2 0x4296a964 3 4 (85065168438236) box12266_0_gram24 box12266_0_gram25
private theorem box12266_0_gram23_checked : box12266_0_gram23.checkToFrom row12266Orientation.signs (fun _ => false) box12266_0_gram21_right = true :=
  Tree.checkToFrom_split_eq box12266_0_gram23_run box12266_0_gram23_left_eq box12266_0_gram23_right_eq box12266_0_gram24_checked box12266_0_gram25_checked

def box12266_0_gram21 : Tree 12 := .split 1 0xa376 4 6 (-156520458802562) box12266_0_gram22 box12266_0_gram23
private theorem box12266_0_gram21_checked : box12266_0_gram21.checkToFrom row12266Orientation.signs (fun _ => false) box12266_0_gram15_right = true :=
  Tree.checkToFrom_split_eq box12266_0_gram21_run box12266_0_gram21_left_eq box12266_0_gram21_right_eq box12266_0_gram22_checked box12266_0_gram23_checked

def box12266_0_gram15 : Tree 12 := .split 1 0x4031 3 6 (61246738316794) box12266_0_gram16 box12266_0_gram21
private theorem box12266_0_gram15_checked : box12266_0_gram15.checkToFrom row12266Orientation.signs (fun _ => false) box12266_0_gram3_right = true :=
  Tree.checkToFrom_split_eq box12266_0_gram15_run box12266_0_gram15_left_eq box12266_0_gram15_right_eq box12266_0_gram16_checked box12266_0_gram21_checked

def box12266_0_gram3 : Tree 12 := .split 0 0x0 3 4 (61246738316794) box12266_0_gram4 box12266_0_gram15
private theorem box12266_0_gram3_checked : box12266_0_gram3.checkToFrom row12266Orientation.signs (fun _ => false) box12266_0_gram2_left = true :=
  Tree.checkToFrom_split_eq box12266_0_gram3_run box12266_0_gram3_left_eq box12266_0_gram3_right_eq box12266_0_gram4_checked box12266_0_gram15_checked

private def box12266_0_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_0_gram2_right.bind (run row12266Orientation.signs 4 0x42a6749691a4a964))).map Grid.toRows)
private def box12266_0_gram26_run0 : Option (Grid 12) := box12266_0_gram26_run0Rows.map Grid.ofRows
private theorem box12266_0_gram26_run0_eq : (box12266_0_gram2_right.bind (run row12266Orientation.signs 4 0x42a6749691a4a964)) = box12266_0_gram26_run0 := by decide +kernel

private theorem box12266_0_gram26_run : box12266_0_gram2_right.bind (run row12266Orientation.signs 4 0x42a6749691a4a964) = box12266_0_gram26_run0 :=
  box12266_0_gram26_run0_eq

private def box12266_0_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_0_gram26_run0 0 0 3 4 (61246738316794) false).map Grid.toRows)
private def box12266_0_gram26_left : Option (Grid 12) := box12266_0_gram26_leftRows.map Grid.ofRows
private theorem box12266_0_gram26_left_eq : splitChild? row12266Orientation.signs box12266_0_gram26_run0 0 0 3 4 (61246738316794) false = box12266_0_gram26_left := by decide +kernel

private def box12266_0_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_0_gram26_run0 0 0 3 4 (61246738316794) true).map Grid.toRows)
private def box12266_0_gram26_right : Option (Grid 12) := box12266_0_gram26_rightRows.map Grid.ofRows
private theorem box12266_0_gram26_right_eq : splitChild? row12266Orientation.signs box12266_0_gram26_run0 0 0 3 4 (61246738316794) true = box12266_0_gram26_right := by decide +kernel

private def box12266_0_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_0_gram26_left.bind (run row12266Orientation.signs 16 0x93747493934191a4a176619491a4a176619491a4a176a794a194619491747431))).map Grid.toRows)
private def box12266_0_gram27_run0 : Option (Grid 12) := box12266_0_gram27_run0Rows.map Grid.ofRows
private theorem box12266_0_gram27_run0_eq : (box12266_0_gram26_left.bind (run row12266Orientation.signs 16 0x93747493934191a4a176619491a4a176619491a4a176a794a194619491747431)) = box12266_0_gram27_run0 := by decide +kernel

private theorem box12266_0_gram27_run : box12266_0_gram26_left.bind (run row12266Orientation.signs 16 0x93747493934191a4a176619491a4a176619491a4a176a794a194619491747431) = box12266_0_gram27_run0 :=
  box12266_0_gram27_run0_eq

def box12266_0_gram27 : Tree 12 := .close 16 0x93747493934191a4a176619491a4a176619491a4a176a794a194619491747431
private theorem box12266_0_gram27_checked : box12266_0_gram27.checkToFrom row12266Orientation.signs (fun _ => false) box12266_0_gram26_left = true :=
  Tree.checkToFrom_close_eq box12266_0_gram27_run (by decide +kernel)

private def box12266_0_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_0_gram26_right.bind (run row12266Orientation.signs 13 0x6341643163406430642061736032634032406140421060434031))).map Grid.toRows)
private def box12266_0_gram28_run0 : Option (Grid 12) := box12266_0_gram28_run0Rows.map Grid.ofRows
private theorem box12266_0_gram28_run0_eq : (box12266_0_gram26_right.bind (run row12266Orientation.signs 13 0x6341643163406430642061736032634032406140421060434031)) = box12266_0_gram28_run0 := by decide +kernel

private theorem box12266_0_gram28_run : box12266_0_gram26_right.bind (run row12266Orientation.signs 13 0x6341643163406430642061736032634032406140421060434031) = box12266_0_gram28_run0 :=
  box12266_0_gram28_run0_eq

def box12266_0_gram28 : Tree 12 := .close 13 0x6341643163406430642061736032634032406140421060434031
private theorem box12266_0_gram28_checked : box12266_0_gram28.checkToFrom row12266Orientation.signs (fun _ => false) box12266_0_gram26_right = true :=
  Tree.checkToFrom_close_eq box12266_0_gram28_run (by decide +kernel)

def box12266_0_gram26 : Tree 12 := .split 4 0x42a6749691a4a964 3 4 (61246738316794) box12266_0_gram27 box12266_0_gram28
private theorem box12266_0_gram26_checked : box12266_0_gram26.checkToFrom row12266Orientation.signs (fun _ => false) box12266_0_gram2_right = true :=
  Tree.checkToFrom_split_eq box12266_0_gram26_run box12266_0_gram26_left_eq box12266_0_gram26_right_eq box12266_0_gram27_checked box12266_0_gram28_checked

def box12266_0_gram2 : Tree 12 := .split 1 0x6173 4 6 (-108883598559678) box12266_0_gram3 box12266_0_gram26
private theorem box12266_0_gram2_checked : box12266_0_gram2.checkToFrom row12266Orientation.signs (fun _ => false) box12266_0_gram1_left = true :=
  Tree.checkToFrom_split_eq box12266_0_gram2_run box12266_0_gram2_left_eq box12266_0_gram2_right_eq box12266_0_gram3_checked box12266_0_gram26_checked

private def box12266_0_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_0_gram1_right.bind (run row12266Orientation.signs 1 0x9376))).map Grid.toRows)
private def box12266_0_gram29_run0 : Option (Grid 12) := box12266_0_gram29_run0Rows.map Grid.ofRows
private theorem box12266_0_gram29_run0_eq : (box12266_0_gram1_right.bind (run row12266Orientation.signs 1 0x9376)) = box12266_0_gram29_run0 := by decide +kernel

private theorem box12266_0_gram29_run : box12266_0_gram1_right.bind (run row12266Orientation.signs 1 0x9376) = box12266_0_gram29_run0 :=
  box12266_0_gram29_run0_eq

private def box12266_0_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_0_gram29_run0 0 0 4 6 (-108883598559678) false).map Grid.toRows)
private def box12266_0_gram29_left : Option (Grid 12) := box12266_0_gram29_leftRows.map Grid.ofRows
private theorem box12266_0_gram29_left_eq : splitChild? row12266Orientation.signs box12266_0_gram29_run0 0 0 4 6 (-108883598559678) false = box12266_0_gram29_left := by decide +kernel

private def box12266_0_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_0_gram29_run0 0 0 4 6 (-108883598559678) true).map Grid.toRows)
private def box12266_0_gram29_right : Option (Grid 12) := box12266_0_gram29_rightRows.map Grid.ofRows
private theorem box12266_0_gram29_right_eq : splitChild? row12266Orientation.signs box12266_0_gram29_run0 0 0 4 6 (-108883598559678) true = box12266_0_gram29_right := by decide +kernel

private theorem box12266_0_gram30_run : box12266_0_gram29_left.bind (run row12266Orientation.signs 0 0x0) = box12266_0_gram29_left :=
  run_from_zero row12266Orientation.signs 0 box12266_0_gram29_left

private def box12266_0_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_0_gram29_left 0 0 3 4 (61246738316794) false).map Grid.toRows)
private def box12266_0_gram30_left : Option (Grid 12) := box12266_0_gram30_leftRows.map Grid.ofRows
private theorem box12266_0_gram30_left_eq : splitChild? row12266Orientation.signs box12266_0_gram29_left 0 0 3 4 (61246738316794) false = box12266_0_gram30_left := by decide +kernel

private def box12266_0_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_0_gram29_left 0 0 3 4 (61246738316794) true).map Grid.toRows)
private def box12266_0_gram30_right : Option (Grid 12) := box12266_0_gram30_rightRows.map Grid.ofRows
private theorem box12266_0_gram30_right_eq : splitChild? row12266Orientation.signs box12266_0_gram29_left 0 0 3 4 (61246738316794) true = box12266_0_gram30_right := by decide +kernel

private def box12266_0_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_0_gram30_left.bind (run row12266Orientation.signs 2 0x74314031))).map Grid.toRows)
private def box12266_0_gram31_run0 : Option (Grid 12) := box12266_0_gram31_run0Rows.map Grid.ofRows
private theorem box12266_0_gram31_run0_eq : (box12266_0_gram30_left.bind (run row12266Orientation.signs 2 0x74314031)) = box12266_0_gram31_run0 := by decide +kernel

private theorem box12266_0_gram31_run : box12266_0_gram30_left.bind (run row12266Orientation.signs 2 0x74314031) = box12266_0_gram31_run0 :=
  box12266_0_gram31_run0_eq

private def box12266_0_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_0_gram31_run0 0 0 3 6 (156520458802562) false).map Grid.toRows)
private def box12266_0_gram31_left : Option (Grid 12) := box12266_0_gram31_leftRows.map Grid.ofRows
private theorem box12266_0_gram31_left_eq : splitChild? row12266Orientation.signs box12266_0_gram31_run0 0 0 3 6 (156520458802562) false = box12266_0_gram31_left := by decide +kernel

private def box12266_0_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_0_gram31_run0 0 0 3 6 (156520458802562) true).map Grid.toRows)
private def box12266_0_gram31_right : Option (Grid 12) := box12266_0_gram31_rightRows.map Grid.ofRows
private theorem box12266_0_gram31_right_eq : splitChild? row12266Orientation.signs box12266_0_gram31_run0 0 0 3 6 (156520458802562) true = box12266_0_gram31_right := by decide +kernel

private def box12266_0_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_0_gram31_left.bind (run row12266Orientation.signs 3 0xa37692767263))).map Grid.toRows)
private def box12266_0_gram32_run0 : Option (Grid 12) := box12266_0_gram32_run0Rows.map Grid.ofRows
private theorem box12266_0_gram32_run0_eq : (box12266_0_gram31_left.bind (run row12266Orientation.signs 3 0xa37692767263)) = box12266_0_gram32_run0 := by decide +kernel

private theorem box12266_0_gram32_run : box12266_0_gram31_left.bind (run row12266Orientation.signs 3 0xa37692767263) = box12266_0_gram32_run0 :=
  box12266_0_gram32_run0_eq

private def box12266_0_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_0_gram32_run0 0 0 4 6 (-156520458802562) false).map Grid.toRows)
private def box12266_0_gram32_left : Option (Grid 12) := box12266_0_gram32_leftRows.map Grid.ofRows
private theorem box12266_0_gram32_left_eq : splitChild? row12266Orientation.signs box12266_0_gram32_run0 0 0 4 6 (-156520458802562) false = box12266_0_gram32_left := by decide +kernel

private def box12266_0_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_0_gram32_run0 0 0 4 6 (-156520458802562) true).map Grid.toRows)
private def box12266_0_gram32_right : Option (Grid 12) := box12266_0_gram32_rightRows.map Grid.ofRows
private theorem box12266_0_gram32_right_eq : splitChild? row12266Orientation.signs box12266_0_gram32_run0 0 0 4 6 (-156520458802562) true = box12266_0_gram32_right := by decide +kernel

private def box12266_0_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_0_gram32_left.bind (run row12266Orientation.signs 20 0x724174214230213072a974a6a796429632a492a3a94393a64296a376427674a692a6a796a394a964))).map Grid.toRows)
private def box12266_0_gram33_run0 : Option (Grid 12) := box12266_0_gram33_run0Rows.map Grid.ofRows
private theorem box12266_0_gram33_run0_eq : (box12266_0_gram32_left.bind (run row12266Orientation.signs 20 0x724174214230213072a974a6a796429632a492a3a94393a64296a376427674a692a6a796a394a964)) = box12266_0_gram33_run0 := by decide +kernel

private theorem box12266_0_gram33_run : box12266_0_gram32_left.bind (run row12266Orientation.signs 20 0x724174214230213072a974a6a796429632a492a3a94393a64296a376427674a692a6a796a394a964) = box12266_0_gram33_run0 :=
  box12266_0_gram33_run0_eq

def box12266_0_gram33 : Tree 12 := .close 20 0x724174214230213072a974a6a796429632a492a3a94393a64296a376427674a692a6a796a394a964
private theorem box12266_0_gram33_checked : box12266_0_gram33.checkToFrom row12266Orientation.signs (fun _ => false) box12266_0_gram32_left = true :=
  Tree.checkToFrom_close_eq box12266_0_gram33_run (by decide +kernel)

private def box12266_0_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_0_gram32_right.bind (run row12266Orientation.signs 5 0x74a693a64296a394a964))).map Grid.toRows)
private def box12266_0_gram34_run0 : Option (Grid 12) := box12266_0_gram34_run0Rows.map Grid.ofRows
private theorem box12266_0_gram34_run0_eq : (box12266_0_gram32_right.bind (run row12266Orientation.signs 5 0x74a693a64296a394a964)) = box12266_0_gram34_run0 := by decide +kernel

private theorem box12266_0_gram34_run : box12266_0_gram32_right.bind (run row12266Orientation.signs 5 0x74a693a64296a394a964) = box12266_0_gram34_run0 :=
  box12266_0_gram34_run0_eq

private def box12266_0_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_0_gram34_run0 0 0 3 4 (37428308195352) false).map Grid.toRows)
private def box12266_0_gram34_left : Option (Grid 12) := box12266_0_gram34_leftRows.map Grid.ofRows
private theorem box12266_0_gram34_left_eq : splitChild? row12266Orientation.signs box12266_0_gram34_run0 0 0 3 4 (37428308195352) false = box12266_0_gram34_left := by decide +kernel

private def box12266_0_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_0_gram34_run0 0 0 3 4 (37428308195352) true).map Grid.toRows)
private def box12266_0_gram34_right : Option (Grid 12) := box12266_0_gram34_rightRows.map Grid.ofRows
private theorem box12266_0_gram34_right_eq : splitChild? row12266Orientation.signs box12266_0_gram34_run0 0 0 3 4 (37428308195352) true = box12266_0_gram34_right := by decide +kernel

private def box12266_0_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_0_gram34_left.bind (run row12266Orientation.signs 6 0x76a4a794a964647374637431))).map Grid.toRows)
private def box12266_0_gram35_run0 : Option (Grid 12) := box12266_0_gram35_run0Rows.map Grid.ofRows
private theorem box12266_0_gram35_run0_eq : (box12266_0_gram34_left.bind (run row12266Orientation.signs 6 0x76a4a794a964647374637431)) = box12266_0_gram35_run0 := by decide +kernel

private theorem box12266_0_gram35_run : box12266_0_gram34_left.bind (run row12266Orientation.signs 6 0x76a4a794a964647374637431) = box12266_0_gram35_run0 :=
  box12266_0_gram35_run0_eq

def box12266_0_gram35 : Tree 12 := .close 6 0x76a4a794a964647374637431
private theorem box12266_0_gram35_checked : box12266_0_gram35.checkToFrom row12266Orientation.signs (fun _ => false) box12266_0_gram34_left = true :=
  Tree.checkToFrom_close_eq box12266_0_gram35_run (by decide +kernel)

private def box12266_0_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_0_gram34_right.bind (run row12266Orientation.signs 14 0xa643643043a6a376a79460436032a72132404210a394a19491434031))).map Grid.toRows)
private def box12266_0_gram36_run0 : Option (Grid 12) := box12266_0_gram36_run0Rows.map Grid.ofRows
private theorem box12266_0_gram36_run0_eq : (box12266_0_gram34_right.bind (run row12266Orientation.signs 14 0xa643643043a6a376a79460436032a72132404210a394a19491434031)) = box12266_0_gram36_run0 := by decide +kernel

private theorem box12266_0_gram36_run : box12266_0_gram34_right.bind (run row12266Orientation.signs 14 0xa643643043a6a376a79460436032a72132404210a394a19491434031) = box12266_0_gram36_run0 :=
  box12266_0_gram36_run0_eq

def box12266_0_gram36 : Tree 12 := .close 14 0xa643643043a6a376a79460436032a72132404210a394a19491434031
private theorem box12266_0_gram36_checked : box12266_0_gram36.checkToFrom row12266Orientation.signs (fun _ => false) box12266_0_gram34_right = true :=
  Tree.checkToFrom_close_eq box12266_0_gram36_run (by decide +kernel)

def box12266_0_gram34 : Tree 12 := .split 5 0x74a693a64296a394a964 3 4 (37428308195352) box12266_0_gram35 box12266_0_gram36
private theorem box12266_0_gram34_checked : box12266_0_gram34.checkToFrom row12266Orientation.signs (fun _ => false) box12266_0_gram32_right = true :=
  Tree.checkToFrom_split_eq box12266_0_gram34_run box12266_0_gram34_left_eq box12266_0_gram34_right_eq box12266_0_gram35_checked box12266_0_gram36_checked

def box12266_0_gram32 : Tree 12 := .split 3 0xa37692767263 4 6 (-156520458802562) box12266_0_gram33 box12266_0_gram34
private theorem box12266_0_gram32_checked : box12266_0_gram32.checkToFrom row12266Orientation.signs (fun _ => false) box12266_0_gram31_left = true :=
  Tree.checkToFrom_split_eq box12266_0_gram32_run box12266_0_gram32_left_eq box12266_0_gram32_right_eq box12266_0_gram33_checked box12266_0_gram34_checked

private def box12266_0_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_0_gram31_right.bind (run row12266Orientation.signs 22 0x21a7a794a19471947493a97291727432726121304210321074a6429672639271a72161302130937632766083))).map Grid.toRows)
private def box12266_0_gram37_run0 : Option (Grid 12) := box12266_0_gram37_run0Rows.map Grid.ofRows
private theorem box12266_0_gram37_run0_eq : (box12266_0_gram31_right.bind (run row12266Orientation.signs 22 0x21a7a794a19471947493a97291727432726121304210321074a6429672639271a72161302130937632766083)) = box12266_0_gram37_run0 := by decide +kernel

private theorem box12266_0_gram37_run : box12266_0_gram31_right.bind (run row12266Orientation.signs 22 0x21a7a794a19471947493a97291727432726121304210321074a6429672639271a72161302130937632766083) = box12266_0_gram37_run0 :=
  box12266_0_gram37_run0_eq

def box12266_0_gram37 : Tree 12 := .close 22 0x21a7a794a19471947493a97291727432726121304210321074a6429672639271a72161302130937632766083
private theorem box12266_0_gram37_checked : box12266_0_gram37.checkToFrom row12266Orientation.signs (fun _ => false) box12266_0_gram31_right = true :=
  Tree.checkToFrom_close_eq box12266_0_gram37_run (by decide +kernel)

def box12266_0_gram31 : Tree 12 := .split 2 0x74314031 3 6 (156520458802562) box12266_0_gram32 box12266_0_gram37
private theorem box12266_0_gram31_checked : box12266_0_gram31.checkToFrom row12266Orientation.signs (fun _ => false) box12266_0_gram30_left = true :=
  Tree.checkToFrom_split_eq box12266_0_gram31_run box12266_0_gram31_left_eq box12266_0_gram31_right_eq box12266_0_gram32_checked box12266_0_gram37_checked

private def box12266_0_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_0_gram30_right.bind (run row12266Orientation.signs 2 0x42104031))).map Grid.toRows)
private def box12266_0_gram38_run0 : Option (Grid 12) := box12266_0_gram38_run0Rows.map Grid.ofRows
private theorem box12266_0_gram38_run0_eq : (box12266_0_gram30_right.bind (run row12266Orientation.signs 2 0x42104031)) = box12266_0_gram38_run0 := by decide +kernel

private theorem box12266_0_gram38_run : box12266_0_gram30_right.bind (run row12266Orientation.signs 2 0x42104031) = box12266_0_gram38_run0 :=
  box12266_0_gram38_run0_eq

private def box12266_0_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_0_gram38_run0 0 0 3 6 (156520458802562) false).map Grid.toRows)
private def box12266_0_gram38_left : Option (Grid 12) := box12266_0_gram38_leftRows.map Grid.ofRows
private theorem box12266_0_gram38_left_eq : splitChild? row12266Orientation.signs box12266_0_gram38_run0 0 0 3 6 (156520458802562) false = box12266_0_gram38_left := by decide +kernel

private def box12266_0_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_0_gram38_run0 0 0 3 6 (156520458802562) true).map Grid.toRows)
private def box12266_0_gram38_right : Option (Grid 12) := box12266_0_gram38_rightRows.map Grid.ofRows
private theorem box12266_0_gram38_right_eq : splitChild? row12266Orientation.signs box12266_0_gram38_run0 0 0 3 6 (156520458802562) true = box12266_0_gram38_right := by decide +kernel

private def box12266_0_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_0_gram38_left.bind (run row12266Orientation.signs 3 0xa37692767263))).map Grid.toRows)
private def box12266_0_gram39_run0 : Option (Grid 12) := box12266_0_gram39_run0Rows.map Grid.ofRows
private theorem box12266_0_gram39_run0_eq : (box12266_0_gram38_left.bind (run row12266Orientation.signs 3 0xa37692767263)) = box12266_0_gram39_run0 := by decide +kernel

private theorem box12266_0_gram39_run : box12266_0_gram38_left.bind (run row12266Orientation.signs 3 0xa37692767263) = box12266_0_gram39_run0 :=
  box12266_0_gram39_run0_eq

private def box12266_0_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_0_gram39_run0 0 0 4 6 (-156520458802562) false).map Grid.toRows)
private def box12266_0_gram39_left : Option (Grid 12) := box12266_0_gram39_leftRows.map Grid.ofRows
private theorem box12266_0_gram39_left_eq : splitChild? row12266Orientation.signs box12266_0_gram39_run0 0 0 4 6 (-156520458802562) false = box12266_0_gram39_left := by decide +kernel

private def box12266_0_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_0_gram39_run0 0 0 4 6 (-156520458802562) true).map Grid.toRows)
private def box12266_0_gram39_right : Option (Grid 12) := box12266_0_gram39_rightRows.map Grid.ofRows
private theorem box12266_0_gram39_right_eq : splitChild? row12266Orientation.signs box12266_0_gram39_run0 0 0 4 6 (-156520458802562) true = box12266_0_gram39_right := by decide +kernel

private def box12266_0_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_0_gram39_left.bind (run row12266Orientation.signs 19 0x327672a3a2737263a342423132402130429692a3324093a64296a37692a642a6a796a396a964))).map Grid.toRows)
private def box12266_0_gram40_run0 : Option (Grid 12) := box12266_0_gram40_run0Rows.map Grid.ofRows
private theorem box12266_0_gram40_run0_eq : (box12266_0_gram39_left.bind (run row12266Orientation.signs 19 0x327672a3a2737263a342423132402130429692a3324093a64296a37692a642a6a796a396a964)) = box12266_0_gram40_run0 := by decide +kernel

private theorem box12266_0_gram40_run : box12266_0_gram39_left.bind (run row12266Orientation.signs 19 0x327672a3a2737263a342423132402130429692a3324093a64296a37692a642a6a796a396a964) = box12266_0_gram40_run0 :=
  box12266_0_gram40_run0_eq

def box12266_0_gram40 : Tree 12 := .close 19 0x327672a3a2737263a342423132402130429692a3324093a64296a37692a642a6a796a396a964
private theorem box12266_0_gram40_checked : box12266_0_gram40.checkToFrom row12266Orientation.signs (fun _ => false) box12266_0_gram39_left = true :=
  Tree.checkToFrom_close_eq box12266_0_gram40_run (by decide +kernel)

private def box12266_0_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_0_gram39_right.bind (run row12266Orientation.signs 27 0xa3424271324021307420421074a64296a37692767263a7323240213042104296927672633240213042969276a394726332404296a964))).map Grid.toRows)
private def box12266_0_gram41_run0 : Option (Grid 12) := box12266_0_gram41_run0Rows.map Grid.ofRows
private theorem box12266_0_gram41_run0_eq : (box12266_0_gram39_right.bind (run row12266Orientation.signs 27 0xa3424271324021307420421074a64296a37692767263a7323240213042104296927672633240213042969276a394726332404296a964)) = box12266_0_gram41_run0 := by decide +kernel

private theorem box12266_0_gram41_run : box12266_0_gram39_right.bind (run row12266Orientation.signs 27 0xa3424271324021307420421074a64296a37692767263a7323240213042104296927672633240213042969276a394726332404296a964) = box12266_0_gram41_run0 :=
  box12266_0_gram41_run0_eq

def box12266_0_gram41 : Tree 12 := .close 27 0xa3424271324021307420421074a64296a37692767263a7323240213042104296927672633240213042969276a394726332404296a964
private theorem box12266_0_gram41_checked : box12266_0_gram41.checkToFrom row12266Orientation.signs (fun _ => false) box12266_0_gram39_right = true :=
  Tree.checkToFrom_close_eq box12266_0_gram41_run (by decide +kernel)

def box12266_0_gram39 : Tree 12 := .split 3 0xa37692767263 4 6 (-156520458802562) box12266_0_gram40 box12266_0_gram41
private theorem box12266_0_gram39_checked : box12266_0_gram39.checkToFrom row12266Orientation.signs (fun _ => false) box12266_0_gram38_left = true :=
  Tree.checkToFrom_split_eq box12266_0_gram39_run box12266_0_gram39_left_eq box12266_0_gram39_right_eq box12266_0_gram40_checked box12266_0_gram41_checked

private def box12266_0_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_0_gram38_right.bind (run row12266Orientation.signs 5 0x43204296927121303276))).map Grid.toRows)
private def box12266_0_gram42_run0 : Option (Grid 12) := box12266_0_gram42_run0Rows.map Grid.ofRows
private theorem box12266_0_gram42_run0_eq : (box12266_0_gram38_right.bind (run row12266Orientation.signs 5 0x43204296927121303276)) = box12266_0_gram42_run0 := by decide +kernel

private theorem box12266_0_gram42_run : box12266_0_gram38_right.bind (run row12266Orientation.signs 5 0x43204296927121303276) = box12266_0_gram42_run0 :=
  box12266_0_gram42_run0_eq

def box12266_0_gram42 : Tree 12 := .close 5 0x43204296927121303276
private theorem box12266_0_gram42_checked : box12266_0_gram42.checkToFrom row12266Orientation.signs (fun _ => false) box12266_0_gram38_right = true :=
  Tree.checkToFrom_close_eq box12266_0_gram42_run (by decide +kernel)

def box12266_0_gram38 : Tree 12 := .split 2 0x42104031 3 6 (156520458802562) box12266_0_gram39 box12266_0_gram42
private theorem box12266_0_gram38_checked : box12266_0_gram38.checkToFrom row12266Orientation.signs (fun _ => false) box12266_0_gram30_right = true :=
  Tree.checkToFrom_split_eq box12266_0_gram38_run box12266_0_gram38_left_eq box12266_0_gram38_right_eq box12266_0_gram39_checked box12266_0_gram42_checked

def box12266_0_gram30 : Tree 12 := .split 0 0x0 3 4 (61246738316794) box12266_0_gram31 box12266_0_gram38
private theorem box12266_0_gram30_checked : box12266_0_gram30.checkToFrom row12266Orientation.signs (fun _ => false) box12266_0_gram29_left = true :=
  Tree.checkToFrom_split_eq box12266_0_gram30_run box12266_0_gram30_left_eq box12266_0_gram30_right_eq box12266_0_gram31_checked box12266_0_gram38_checked

private def box12266_0_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_0_gram29_right.bind (run row12266Orientation.signs 4 0x42a6749691a4a964))).map Grid.toRows)
private def box12266_0_gram43_run0 : Option (Grid 12) := box12266_0_gram43_run0Rows.map Grid.ofRows
private theorem box12266_0_gram43_run0_eq : (box12266_0_gram29_right.bind (run row12266Orientation.signs 4 0x42a6749691a4a964)) = box12266_0_gram43_run0 := by decide +kernel

private theorem box12266_0_gram43_run : box12266_0_gram29_right.bind (run row12266Orientation.signs 4 0x42a6749691a4a964) = box12266_0_gram43_run0 :=
  box12266_0_gram43_run0_eq

private def box12266_0_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_0_gram43_run0 0 0 3 4 (61246738316794) false).map Grid.toRows)
private def box12266_0_gram43_left : Option (Grid 12) := box12266_0_gram43_leftRows.map Grid.ofRows
private theorem box12266_0_gram43_left_eq : splitChild? row12266Orientation.signs box12266_0_gram43_run0 0 0 3 4 (61246738316794) false = box12266_0_gram43_left := by decide +kernel

private def box12266_0_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_0_gram43_run0 0 0 3 4 (61246738316794) true).map Grid.toRows)
private def box12266_0_gram43_right : Option (Grid 12) := box12266_0_gram43_rightRows.map Grid.ofRows
private theorem box12266_0_gram43_right_eq : splitChild? row12266Orientation.signs box12266_0_gram43_run0 0 0 3 4 (61246738316794) true = box12266_0_gram43_right := by decide +kernel

private def box12266_0_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_0_gram43_left.bind (run row12266Orientation.signs 10 0x43a9439793a4a394a9439341a376a79491747431))).map Grid.toRows)
private def box12266_0_gram44_run0 : Option (Grid 12) := box12266_0_gram44_run0Rows.map Grid.ofRows
private theorem box12266_0_gram44_run0_eq : (box12266_0_gram43_left.bind (run row12266Orientation.signs 10 0x43a9439793a4a394a9439341a376a79491747431)) = box12266_0_gram44_run0 := by decide +kernel

private theorem box12266_0_gram44_run : box12266_0_gram43_left.bind (run row12266Orientation.signs 10 0x43a9439793a4a394a9439341a376a79491747431) = box12266_0_gram44_run0 :=
  box12266_0_gram44_run0_eq

def box12266_0_gram44 : Tree 12 := .close 10 0x43a9439793a4a394a9439341a376a79491747431
private theorem box12266_0_gram44_checked : box12266_0_gram44.checkToFrom row12266Orientation.signs (fun _ => false) box12266_0_gram43_left = true :=
  Tree.checkToFrom_close_eq box12266_0_gram44_run (by decide +kernel)

private def box12266_0_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_0_gram43_right.bind (run row12266Orientation.signs 13 0x6032324042102130324042102130324042102130324042104031))).map Grid.toRows)
private def box12266_0_gram45_run0 : Option (Grid 12) := box12266_0_gram45_run0Rows.map Grid.ofRows
private theorem box12266_0_gram45_run0_eq : (box12266_0_gram43_right.bind (run row12266Orientation.signs 13 0x6032324042102130324042102130324042102130324042104031)) = box12266_0_gram45_run0 := by decide +kernel

private theorem box12266_0_gram45_run : box12266_0_gram43_right.bind (run row12266Orientation.signs 13 0x6032324042102130324042102130324042102130324042104031) = box12266_0_gram45_run0 :=
  box12266_0_gram45_run0_eq

private def box12266_0_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_0_gram45_run0 0 0 3 6 (156520458802562) false).map Grid.toRows)
private def box12266_0_gram45_left : Option (Grid 12) := box12266_0_gram45_leftRows.map Grid.ofRows
private theorem box12266_0_gram45_left_eq : splitChild? row12266Orientation.signs box12266_0_gram45_run0 0 0 3 6 (156520458802562) false = box12266_0_gram45_left := by decide +kernel

private def box12266_0_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_0_gram45_run0 0 0 3 6 (156520458802562) true).map Grid.toRows)
private def box12266_0_gram45_right : Option (Grid 12) := box12266_0_gram45_rightRows.map Grid.ofRows
private theorem box12266_0_gram45_right_eq : splitChild? row12266Orientation.signs box12266_0_gram45_run0 0 0 3 6 (156520458802562) true = box12266_0_gram45_right := by decide +kernel

private def box12266_0_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_0_gram45_left.bind (run row12266Orientation.signs 9 0x106361436043436063406430613060436430))).map Grid.toRows)
private def box12266_0_gram46_run0 : Option (Grid 12) := box12266_0_gram46_run0Rows.map Grid.ofRows
private theorem box12266_0_gram46_run0_eq : (box12266_0_gram45_left.bind (run row12266Orientation.signs 9 0x106361436043436063406430613060436430)) = box12266_0_gram46_run0 := by decide +kernel

private theorem box12266_0_gram46_run : box12266_0_gram45_left.bind (run row12266Orientation.signs 9 0x106361436043436063406430613060436430) = box12266_0_gram46_run0 :=
  box12266_0_gram46_run0_eq

def box12266_0_gram46 : Tree 12 := .close 9 0x106361436043436063406430613060436430
private theorem box12266_0_gram46_checked : box12266_0_gram46.checkToFrom row12266Orientation.signs (fun _ => false) box12266_0_gram45_left = true :=
  Tree.checkToFrom_close_eq box12266_0_gram46_run (by decide +kernel)

private def box12266_0_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_0_gram45_right.bind (run row12266Orientation.signs 2 0x43203276))).map Grid.toRows)
private def box12266_0_gram47_run0 : Option (Grid 12) := box12266_0_gram47_run0Rows.map Grid.ofRows
private theorem box12266_0_gram47_run0_eq : (box12266_0_gram45_right.bind (run row12266Orientation.signs 2 0x43203276)) = box12266_0_gram47_run0 := by decide +kernel

private theorem box12266_0_gram47_run : box12266_0_gram45_right.bind (run row12266Orientation.signs 2 0x43203276) = box12266_0_gram47_run0 :=
  box12266_0_gram47_run0_eq

def box12266_0_gram47 : Tree 12 := .close 2 0x43203276
private theorem box12266_0_gram47_checked : box12266_0_gram47.checkToFrom row12266Orientation.signs (fun _ => false) box12266_0_gram45_right = true :=
  Tree.checkToFrom_close_eq box12266_0_gram47_run (by decide +kernel)

def box12266_0_gram45 : Tree 12 := .split 13 0x6032324042102130324042102130324042102130324042104031 3 6 (156520458802562) box12266_0_gram46 box12266_0_gram47
private theorem box12266_0_gram45_checked : box12266_0_gram45.checkToFrom row12266Orientation.signs (fun _ => false) box12266_0_gram43_right = true :=
  Tree.checkToFrom_split_eq box12266_0_gram45_run box12266_0_gram45_left_eq box12266_0_gram45_right_eq box12266_0_gram46_checked box12266_0_gram47_checked

def box12266_0_gram43 : Tree 12 := .split 4 0x42a6749691a4a964 3 4 (61246738316794) box12266_0_gram44 box12266_0_gram45
private theorem box12266_0_gram43_checked : box12266_0_gram43.checkToFrom row12266Orientation.signs (fun _ => false) box12266_0_gram29_right = true :=
  Tree.checkToFrom_split_eq box12266_0_gram43_run box12266_0_gram43_left_eq box12266_0_gram43_right_eq box12266_0_gram44_checked box12266_0_gram45_checked

def box12266_0_gram29 : Tree 12 := .split 1 0x9376 4 6 (-108883598559678) box12266_0_gram30 box12266_0_gram43
private theorem box12266_0_gram29_checked : box12266_0_gram29.checkToFrom row12266Orientation.signs (fun _ => false) box12266_0_gram1_right = true :=
  Tree.checkToFrom_split_eq box12266_0_gram29_run box12266_0_gram29_left_eq box12266_0_gram29_right_eq box12266_0_gram30_checked box12266_0_gram43_checked

def box12266_0_gram1 : Tree 12 := .split 0 0x0 3 6 (108883598559678) box12266_0_gram2 box12266_0_gram29
private theorem box12266_0_gram1_checked : box12266_0_gram1.checkToFrom row12266Orientation.signs (fun _ => false) box12266_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box12266_0_gram1_run box12266_0_gram1_left_eq box12266_0_gram1_right_eq box12266_0_gram2_checked box12266_0_gram29_checked

private def box12266_0_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_0_gram0_right.bind (run row12266Orientation.signs 1 0x3041))).map Grid.toRows)
private def box12266_0_gram48_run0 : Option (Grid 12) := box12266_0_gram48_run0Rows.map Grid.ofRows
private theorem box12266_0_gram48_run0_eq : (box12266_0_gram0_right.bind (run row12266Orientation.signs 1 0x3041)) = box12266_0_gram48_run0 := by decide +kernel

private theorem box12266_0_gram48_run : box12266_0_gram0_right.bind (run row12266Orientation.signs 1 0x3041) = box12266_0_gram48_run0 :=
  box12266_0_gram48_run0_eq

def box12266_0_gram48 : Tree 12 := .close 1 0x3041
private theorem box12266_0_gram48_checked : box12266_0_gram48.checkToFrom row12266Orientation.signs (fun _ => false) box12266_0_gram0_right = true :=
  Tree.checkToFrom_close_eq box12266_0_gram48_run (by decide +kernel)

def box12266_0_gram0 : Tree 12 := .split 6 0x321021303210213032102130 3 4 (108883598559678) box12266_0_gram1 box12266_0_gram48
private theorem box12266_0_gram0_checked : box12266_0_gram0.checkToFrom row12266Orientation.signs (fun _ => false) box12266_0_start = true :=
  Tree.checkToFrom_split_eq box12266_0_gram0_run box12266_0_gram0_left_eq box12266_0_gram0_right_eq box12266_0_gram1_checked box12266_0_gram48_checked

def box12266_0 : CoherenceTree 12 := .box box12266_0_gram0

theorem box12266_0_checked : box12266_0.withAngles row12266Pattern row12266Orientation.signs row12266Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12266Pattern) (s := row12266Orientation.signs) (cuts := row12266Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box12266_0_gram0)
    box12266_0_start_eq box12266_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
