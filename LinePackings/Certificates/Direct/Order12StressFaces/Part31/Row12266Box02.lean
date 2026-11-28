module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12266Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12266Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12266 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12266_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12266Pattern row12266Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box12266_2_start : Option (Grid 12) := box12266_2_startRows.map Grid.ofRows
private theorem box12266_2_start_eq : (some (angleStart row12266Pattern row12266Cuts (204526754952379, 204896190859312))) = box12266_2_start := by decide +kernel

private def box12266_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_2_start.bind (run row12266Orientation.signs 7 0x321021303210213032102130a7b2))).map Grid.toRows)
private def box12266_2_gram0_run0 : Option (Grid 12) := box12266_2_gram0_run0Rows.map Grid.ofRows
private theorem box12266_2_gram0_run0_eq : (box12266_2_start.bind (run row12266Orientation.signs 7 0x321021303210213032102130a7b2)) = box12266_2_gram0_run0 := by decide +kernel

private theorem box12266_2_gram0_run : box12266_2_start.bind (run row12266Orientation.signs 7 0x321021303210213032102130a7b2) = box12266_2_gram0_run0 :=
  box12266_2_gram0_run0_eq

private def box12266_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_2_gram0_run0 0 0 3 4 (110324860391599) false).map Grid.toRows)
private def box12266_2_gram0_left : Option (Grid 12) := box12266_2_gram0_leftRows.map Grid.ofRows
private theorem box12266_2_gram0_left_eq : splitChild? row12266Orientation.signs box12266_2_gram0_run0 0 0 3 4 (110324860391599) false = box12266_2_gram0_left := by decide +kernel

private def box12266_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_2_gram0_run0 0 0 3 4 (110324860391599) true).map Grid.toRows)
private def box12266_2_gram0_right : Option (Grid 12) := box12266_2_gram0_rightRows.map Grid.ofRows
private theorem box12266_2_gram0_right_eq : splitChild? row12266Orientation.signs box12266_2_gram0_run0 0 0 3 4 (110324860391599) true = box12266_2_gram0_right := by decide +kernel

private def box12266_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_2_gram0_left.bind (run row12266Orientation.signs 1 0x7431))).map Grid.toRows)
private def box12266_2_gram1_run0 : Option (Grid 12) := box12266_2_gram1_run0Rows.map Grid.ofRows
private theorem box12266_2_gram1_run0_eq : (box12266_2_gram0_left.bind (run row12266Orientation.signs 1 0x7431)) = box12266_2_gram1_run0 := by decide +kernel

private theorem box12266_2_gram1_run : box12266_2_gram0_left.bind (run row12266Orientation.signs 1 0x7431) = box12266_2_gram1_run0 :=
  box12266_2_gram1_run0_eq

private def box12266_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_2_gram1_run0 0 0 3 6 (110324860391599) false).map Grid.toRows)
private def box12266_2_gram1_left : Option (Grid 12) := box12266_2_gram1_leftRows.map Grid.ofRows
private theorem box12266_2_gram1_left_eq : splitChild? row12266Orientation.signs box12266_2_gram1_run0 0 0 3 6 (110324860391599) false = box12266_2_gram1_left := by decide +kernel

private def box12266_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_2_gram1_run0 0 0 3 6 (110324860391599) true).map Grid.toRows)
private def box12266_2_gram1_right : Option (Grid 12) := box12266_2_gram1_rightRows.map Grid.ofRows
private theorem box12266_2_gram1_right_eq : splitChild? row12266Orientation.signs box12266_2_gram1_run0 0 0 3 6 (110324860391599) true = box12266_2_gram1_right := by decide +kernel

private theorem box12266_2_gram2_run : box12266_2_gram1_left.bind (run row12266Orientation.signs 0 0x0) = box12266_2_gram1_left :=
  run_from_zero row12266Orientation.signs 0 box12266_2_gram1_left

private def box12266_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_2_gram1_left 0 0 4 6 (-110324860391599) false).map Grid.toRows)
private def box12266_2_gram2_left : Option (Grid 12) := box12266_2_gram2_leftRows.map Grid.ofRows
private theorem box12266_2_gram2_left_eq : splitChild? row12266Orientation.signs box12266_2_gram1_left 0 0 4 6 (-110324860391599) false = box12266_2_gram2_left := by decide +kernel

private def box12266_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_2_gram1_left 0 0 4 6 (-110324860391599) true).map Grid.toRows)
private def box12266_2_gram2_right : Option (Grid 12) := box12266_2_gram2_rightRows.map Grid.ofRows
private theorem box12266_2_gram2_right_eq : splitChild? row12266Orientation.signs box12266_2_gram1_left 0 0 4 6 (-110324860391599) true = box12266_2_gram2_right := by decide +kernel

private theorem box12266_2_gram3_run : box12266_2_gram2_left.bind (run row12266Orientation.signs 0 0x0) = box12266_2_gram2_left :=
  run_from_zero row12266Orientation.signs 0 box12266_2_gram2_left

private def box12266_2_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_2_gram2_left 0 0 3 4 (63039195157742) false).map Grid.toRows)
private def box12266_2_gram3_left : Option (Grid 12) := box12266_2_gram3_leftRows.map Grid.ofRows
private theorem box12266_2_gram3_left_eq : splitChild? row12266Orientation.signs box12266_2_gram2_left 0 0 3 4 (63039195157742) false = box12266_2_gram3_left := by decide +kernel

private def box12266_2_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_2_gram2_left 0 0 3 4 (63039195157742) true).map Grid.toRows)
private def box12266_2_gram3_right : Option (Grid 12) := box12266_2_gram3_rightRows.map Grid.ofRows
private theorem box12266_2_gram3_right_eq : splitChild? row12266Orientation.signs box12266_2_gram2_left 0 0 3 4 (63039195157742) true = box12266_2_gram3_right := by decide +kernel

private def box12266_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_2_gram3_left.bind (run row12266Orientation.signs 2 0x74314031))).map Grid.toRows)
private def box12266_2_gram4_run0 : Option (Grid 12) := box12266_2_gram4_run0Rows.map Grid.ofRows
private theorem box12266_2_gram4_run0_eq : (box12266_2_gram3_left.bind (run row12266Orientation.signs 2 0x74314031)) = box12266_2_gram4_run0 := by decide +kernel

private theorem box12266_2_gram4_run : box12266_2_gram3_left.bind (run row12266Orientation.signs 2 0x74314031) = box12266_2_gram4_run0 :=
  box12266_2_gram4_run0_eq

private def box12266_2_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_2_gram4_run0 0 0 3 6 (63039195157742) false).map Grid.toRows)
private def box12266_2_gram4_left : Option (Grid 12) := box12266_2_gram4_leftRows.map Grid.ofRows
private theorem box12266_2_gram4_left_eq : splitChild? row12266Orientation.signs box12266_2_gram4_run0 0 0 3 6 (63039195157742) false = box12266_2_gram4_left := by decide +kernel

private def box12266_2_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_2_gram4_run0 0 0 3 6 (63039195157742) true).map Grid.toRows)
private def box12266_2_gram4_right : Option (Grid 12) := box12266_2_gram4_rightRows.map Grid.ofRows
private theorem box12266_2_gram4_right_eq : splitChild? row12266Orientation.signs box12266_2_gram4_run0 0 0 3 6 (63039195157742) true = box12266_2_gram4_right := by decide +kernel

private def box12266_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_2_gram4_left.bind (run row12266Orientation.signs 3 0xa7b2a3767263))).map Grid.toRows)
private def box12266_2_gram5_run0 : Option (Grid 12) := box12266_2_gram5_run0Rows.map Grid.ofRows
private theorem box12266_2_gram5_run0_eq : (box12266_2_gram4_left.bind (run row12266Orientation.signs 3 0xa7b2a3767263)) = box12266_2_gram5_run0 := by decide +kernel

private theorem box12266_2_gram5_run : box12266_2_gram4_left.bind (run row12266Orientation.signs 3 0xa7b2a3767263) = box12266_2_gram5_run0 :=
  box12266_2_gram5_run0_eq

private def box12266_2_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_2_gram5_run0 0 0 4 6 (-157610525625456) false).map Grid.toRows)
private def box12266_2_gram5_left : Option (Grid 12) := box12266_2_gram5_leftRows.map Grid.ofRows
private theorem box12266_2_gram5_left_eq : splitChild? row12266Orientation.signs box12266_2_gram5_run0 0 0 4 6 (-157610525625456) false = box12266_2_gram5_left := by decide +kernel

private def box12266_2_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_2_gram5_run0 0 0 4 6 (-157610525625456) true).map Grid.toRows)
private def box12266_2_gram5_right : Option (Grid 12) := box12266_2_gram5_rightRows.map Grid.ofRows
private theorem box12266_2_gram5_right_eq : splitChild? row12266Orientation.signs box12266_2_gram5_run0 0 0 4 6 (-157610525625456) true = box12266_2_gram5_right := by decide +kernel

private def box12266_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_2_gram5_left.bind (run row12266Orientation.signs 5 0x74a6a796a394a9649364))).map Grid.toRows)
private def box12266_2_gram6_run0 : Option (Grid 12) := box12266_2_gram6_run0Rows.map Grid.ofRows
private theorem box12266_2_gram6_run0_eq : (box12266_2_gram5_left.bind (run row12266Orientation.signs 5 0x74a6a796a394a9649364)) = box12266_2_gram6_run0 := by decide +kernel

private theorem box12266_2_gram6_run : box12266_2_gram5_left.bind (run row12266Orientation.signs 5 0x74a6a796a394a9649364) = box12266_2_gram6_run0 :=
  box12266_2_gram6_run0_eq

private def box12266_2_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_2_gram6_run0 0 0 3 4 (39396362540814) false).map Grid.toRows)
private def box12266_2_gram6_left : Option (Grid 12) := box12266_2_gram6_leftRows.map Grid.ofRows
private theorem box12266_2_gram6_left_eq : splitChild? row12266Orientation.signs box12266_2_gram6_run0 0 0 3 4 (39396362540814) false = box12266_2_gram6_left := by decide +kernel

private def box12266_2_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_2_gram6_run0 0 0 3 4 (39396362540814) true).map Grid.toRows)
private def box12266_2_gram6_right : Option (Grid 12) := box12266_2_gram6_rightRows.map Grid.ofRows
private theorem box12266_2_gram6_right_eq : splitChild? row12266Orientation.signs box12266_2_gram6_run0 0 0 3 4 (39396362540814) true = box12266_2_gram6_right := by decide +kernel

private def box12266_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_2_gram6_left.bind (run row12266Orientation.signs 3 0x63a4a36464a3))).map Grid.toRows)
private def box12266_2_gram7_run0 : Option (Grid 12) := box12266_2_gram7_run0Rows.map Grid.ofRows
private theorem box12266_2_gram7_run0_eq : (box12266_2_gram6_left.bind (run row12266Orientation.signs 3 0x63a4a36464a3)) = box12266_2_gram7_run0 := by decide +kernel

private theorem box12266_2_gram7_run : box12266_2_gram6_left.bind (run row12266Orientation.signs 3 0x63a4a36464a3) = box12266_2_gram7_run0 :=
  box12266_2_gram7_run0_eq

def box12266_2_gram7 : Tree 12 := .close 3 0x63a4a36464a3
private theorem box12266_2_gram7_checked : box12266_2_gram7.checkToFrom row12266Orientation.signs (fun _ => false) box12266_2_gram6_left = true :=
  Tree.checkToFrom_close_eq box12266_2_gram7_run (by decide +kernel)

private def box12266_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_2_gram6_right.bind (run row12266Orientation.signs 4 0x7063704360434031))).map Grid.toRows)
private def box12266_2_gram8_run0 : Option (Grid 12) := box12266_2_gram8_run0Rows.map Grid.ofRows
private theorem box12266_2_gram8_run0_eq : (box12266_2_gram6_right.bind (run row12266Orientation.signs 4 0x7063704360434031)) = box12266_2_gram8_run0 := by decide +kernel

private theorem box12266_2_gram8_run : box12266_2_gram6_right.bind (run row12266Orientation.signs 4 0x7063704360434031) = box12266_2_gram8_run0 :=
  box12266_2_gram8_run0_eq

def box12266_2_gram8 : Tree 12 := .close 4 0x7063704360434031
private theorem box12266_2_gram8_checked : box12266_2_gram8.checkToFrom row12266Orientation.signs (fun _ => false) box12266_2_gram6_right = true :=
  Tree.checkToFrom_close_eq box12266_2_gram8_run (by decide +kernel)

def box12266_2_gram6 : Tree 12 := .split 5 0x74a6a796a394a9649364 3 4 (39396362540814) box12266_2_gram7 box12266_2_gram8
private theorem box12266_2_gram6_checked : box12266_2_gram6.checkToFrom row12266Orientation.signs (fun _ => false) box12266_2_gram5_left = true :=
  Tree.checkToFrom_split_eq box12266_2_gram6_run box12266_2_gram6_left_eq box12266_2_gram6_right_eq box12266_2_gram7_checked box12266_2_gram8_checked

private def box12266_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_2_gram5_right.bind (run row12266Orientation.signs 10 0x30744073704374a6a794743074a6a96470636043))).map Grid.toRows)
private def box12266_2_gram9_run0 : Option (Grid 12) := box12266_2_gram9_run0Rows.map Grid.ofRows
private theorem box12266_2_gram9_run0_eq : (box12266_2_gram5_right.bind (run row12266Orientation.signs 10 0x30744073704374a6a794743074a6a96470636043)) = box12266_2_gram9_run0 := by decide +kernel

private theorem box12266_2_gram9_run : box12266_2_gram5_right.bind (run row12266Orientation.signs 10 0x30744073704374a6a794743074a6a96470636043) = box12266_2_gram9_run0 :=
  box12266_2_gram9_run0_eq

def box12266_2_gram9 : Tree 12 := .close 10 0x30744073704374a6a794743074a6a96470636043
private theorem box12266_2_gram9_checked : box12266_2_gram9.checkToFrom row12266Orientation.signs (fun _ => false) box12266_2_gram5_right = true :=
  Tree.checkToFrom_close_eq box12266_2_gram9_run (by decide +kernel)

def box12266_2_gram5 : Tree 12 := .split 3 0xa7b2a3767263 4 6 (-157610525625456) box12266_2_gram6 box12266_2_gram9
private theorem box12266_2_gram5_checked : box12266_2_gram5.checkToFrom row12266Orientation.signs (fun _ => false) box12266_2_gram4_left = true :=
  Tree.checkToFrom_split_eq box12266_2_gram5_run box12266_2_gram5_left_eq box12266_2_gram5_right_eq box12266_2_gram6_checked box12266_2_gram9_checked

private def box12266_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_2_gram4_right.bind (run row12266Orientation.signs 2 0xa3767263))).map Grid.toRows)
private def box12266_2_gram10_run0 : Option (Grid 12) := box12266_2_gram10_run0Rows.map Grid.ofRows
private theorem box12266_2_gram10_run0_eq : (box12266_2_gram4_right.bind (run row12266Orientation.signs 2 0xa3767263)) = box12266_2_gram10_run0 := by decide +kernel

private theorem box12266_2_gram10_run : box12266_2_gram4_right.bind (run row12266Orientation.signs 2 0xa3767263) = box12266_2_gram10_run0 :=
  box12266_2_gram10_run0_eq

private def box12266_2_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_2_gram10_run0 0 0 4 6 (-157610525625456) false).map Grid.toRows)
private def box12266_2_gram10_left : Option (Grid 12) := box12266_2_gram10_leftRows.map Grid.ofRows
private theorem box12266_2_gram10_left_eq : splitChild? row12266Orientation.signs box12266_2_gram10_run0 0 0 4 6 (-157610525625456) false = box12266_2_gram10_left := by decide +kernel

private def box12266_2_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_2_gram10_run0 0 0 4 6 (-157610525625456) true).map Grid.toRows)
private def box12266_2_gram10_right : Option (Grid 12) := box12266_2_gram10_rightRows.map Grid.ofRows
private theorem box12266_2_gram10_right_eq : splitChild? row12266Orientation.signs box12266_2_gram10_run0 0 0 4 6 (-157610525625456) true = box12266_2_gram10_right := by decide +kernel

private def box12266_2_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_2_gram10_left.bind (run row12266Orientation.signs 16 0xa37663a4a36464a3a342a7214230213032a4a3944296a37692a642a6a796a964))).map Grid.toRows)
private def box12266_2_gram11_run0 : Option (Grid 12) := box12266_2_gram11_run0Rows.map Grid.ofRows
private theorem box12266_2_gram11_run0_eq : (box12266_2_gram10_left.bind (run row12266Orientation.signs 16 0xa37663a4a36464a3a342a7214230213032a4a3944296a37692a642a6a796a964)) = box12266_2_gram11_run0 := by decide +kernel

private theorem box12266_2_gram11_run : box12266_2_gram10_left.bind (run row12266Orientation.signs 16 0xa37663a4a36464a3a342a7214230213032a4a3944296a37692a642a6a796a964) = box12266_2_gram11_run0 :=
  box12266_2_gram11_run0_eq

def box12266_2_gram11 : Tree 12 := .close 16 0xa37663a4a36464a3a342a7214230213032a4a3944296a37692a642a6a796a964
private theorem box12266_2_gram11_checked : box12266_2_gram11.checkToFrom row12266Orientation.signs (fun _ => false) box12266_2_gram10_left = true :=
  Tree.checkToFrom_close_eq box12266_2_gram11_run (by decide +kernel)

private def box12266_2_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_2_gram10_right.bind (run row12266Orientation.signs 4 0xa39493a6a394a964))).map Grid.toRows)
private def box12266_2_gram12_run0 : Option (Grid 12) := box12266_2_gram12_run0Rows.map Grid.ofRows
private theorem box12266_2_gram12_run0_eq : (box12266_2_gram10_right.bind (run row12266Orientation.signs 4 0xa39493a6a394a964)) = box12266_2_gram12_run0 := by decide +kernel

private theorem box12266_2_gram12_run : box12266_2_gram10_right.bind (run row12266Orientation.signs 4 0xa39493a6a394a964) = box12266_2_gram12_run0 :=
  box12266_2_gram12_run0_eq

private def box12266_2_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_2_gram12_run0 0 0 3 6 (86682027774670) false).map Grid.toRows)
private def box12266_2_gram12_left : Option (Grid 12) := box12266_2_gram12_leftRows.map Grid.ofRows
private theorem box12266_2_gram12_left_eq : splitChild? row12266Orientation.signs box12266_2_gram12_run0 0 0 3 6 (86682027774670) false = box12266_2_gram12_left := by decide +kernel

private def box12266_2_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_2_gram12_run0 0 0 3 6 (86682027774670) true).map Grid.toRows)
private def box12266_2_gram12_right : Option (Grid 12) := box12266_2_gram12_rightRows.map Grid.ofRows
private theorem box12266_2_gram12_right_eq : splitChild? row12266Orientation.signs box12266_2_gram12_run0 0 0 3 6 (86682027774670) true = box12266_2_gram12_right := by decide +kernel

private def box12266_2_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_2_gram12_left.bind (run row12266Orientation.signs 3 0x43a6a376a364))).map Grid.toRows)
private def box12266_2_gram13_run0 : Option (Grid 12) := box12266_2_gram13_run0Rows.map Grid.ofRows
private theorem box12266_2_gram13_run0_eq : (box12266_2_gram12_left.bind (run row12266Orientation.signs 3 0x43a6a376a364)) = box12266_2_gram13_run0 := by decide +kernel

private theorem box12266_2_gram13_run : box12266_2_gram12_left.bind (run row12266Orientation.signs 3 0x43a6a376a364) = box12266_2_gram13_run0 :=
  box12266_2_gram13_run0_eq

def box12266_2_gram13 : Tree 12 := .close 3 0x43a6a376a364
private theorem box12266_2_gram13_checked : box12266_2_gram13.checkToFrom row12266Orientation.signs (fun _ => false) box12266_2_gram12_left = true :=
  Tree.checkToFrom_close_eq box12266_2_gram13_run (by decide +kernel)

private def box12266_2_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_2_gram12_right.bind (run row12266Orientation.signs 5 0x43a663a4a39493a6a376))).map Grid.toRows)
private def box12266_2_gram14_run0 : Option (Grid 12) := box12266_2_gram14_run0Rows.map Grid.ofRows
private theorem box12266_2_gram14_run0_eq : (box12266_2_gram12_right.bind (run row12266Orientation.signs 5 0x43a663a4a39493a6a376)) = box12266_2_gram14_run0 := by decide +kernel

private theorem box12266_2_gram14_run : box12266_2_gram12_right.bind (run row12266Orientation.signs 5 0x43a663a4a39493a6a376) = box12266_2_gram14_run0 :=
  box12266_2_gram14_run0_eq

def box12266_2_gram14 : Tree 12 := .close 5 0x43a663a4a39493a6a376
private theorem box12266_2_gram14_checked : box12266_2_gram14.checkToFrom row12266Orientation.signs (fun _ => false) box12266_2_gram12_right = true :=
  Tree.checkToFrom_close_eq box12266_2_gram14_run (by decide +kernel)

def box12266_2_gram12 : Tree 12 := .split 4 0xa39493a6a394a964 3 6 (86682027774670) box12266_2_gram13 box12266_2_gram14
private theorem box12266_2_gram12_checked : box12266_2_gram12.checkToFrom row12266Orientation.signs (fun _ => false) box12266_2_gram10_right = true :=
  Tree.checkToFrom_split_eq box12266_2_gram12_run box12266_2_gram12_left_eq box12266_2_gram12_right_eq box12266_2_gram13_checked box12266_2_gram14_checked

def box12266_2_gram10 : Tree 12 := .split 2 0xa3767263 4 6 (-157610525625456) box12266_2_gram11 box12266_2_gram12
private theorem box12266_2_gram10_checked : box12266_2_gram10.checkToFrom row12266Orientation.signs (fun _ => false) box12266_2_gram4_right = true :=
  Tree.checkToFrom_split_eq box12266_2_gram10_run box12266_2_gram10_left_eq box12266_2_gram10_right_eq box12266_2_gram11_checked box12266_2_gram12_checked

def box12266_2_gram4 : Tree 12 := .split 2 0x74314031 3 6 (63039195157742) box12266_2_gram5 box12266_2_gram10
private theorem box12266_2_gram4_checked : box12266_2_gram4.checkToFrom row12266Orientation.signs (fun _ => false) box12266_2_gram3_left = true :=
  Tree.checkToFrom_split_eq box12266_2_gram4_run box12266_2_gram4_left_eq box12266_2_gram4_right_eq box12266_2_gram5_checked box12266_2_gram10_checked

private def box12266_2_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_2_gram3_right.bind (run row12266Orientation.signs 1 0x4031))).map Grid.toRows)
private def box12266_2_gram15_run0 : Option (Grid 12) := box12266_2_gram15_run0Rows.map Grid.ofRows
private theorem box12266_2_gram15_run0_eq : (box12266_2_gram3_right.bind (run row12266Orientation.signs 1 0x4031)) = box12266_2_gram15_run0 := by decide +kernel

private theorem box12266_2_gram15_run : box12266_2_gram3_right.bind (run row12266Orientation.signs 1 0x4031) = box12266_2_gram15_run0 :=
  box12266_2_gram15_run0_eq

private def box12266_2_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_2_gram15_run0 0 0 3 6 (63039195157742) false).map Grid.toRows)
private def box12266_2_gram15_left : Option (Grid 12) := box12266_2_gram15_leftRows.map Grid.ofRows
private theorem box12266_2_gram15_left_eq : splitChild? row12266Orientation.signs box12266_2_gram15_run0 0 0 3 6 (63039195157742) false = box12266_2_gram15_left := by decide +kernel

private def box12266_2_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_2_gram15_run0 0 0 3 6 (63039195157742) true).map Grid.toRows)
private def box12266_2_gram15_right : Option (Grid 12) := box12266_2_gram15_rightRows.map Grid.ofRows
private theorem box12266_2_gram15_right_eq : splitChild? row12266Orientation.signs box12266_2_gram15_run0 0 0 3 6 (63039195157742) true = box12266_2_gram15_right := by decide +kernel

private def box12266_2_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_2_gram15_left.bind (run row12266Orientation.signs 2 0xa7b27263))).map Grid.toRows)
private def box12266_2_gram16_run0 : Option (Grid 12) := box12266_2_gram16_run0Rows.map Grid.ofRows
private theorem box12266_2_gram16_run0_eq : (box12266_2_gram15_left.bind (run row12266Orientation.signs 2 0xa7b27263)) = box12266_2_gram16_run0 := by decide +kernel

private theorem box12266_2_gram16_run : box12266_2_gram15_left.bind (run row12266Orientation.signs 2 0xa7b27263) = box12266_2_gram16_run0 :=
  box12266_2_gram16_run0_eq

private def box12266_2_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_2_gram16_run0 0 0 4 6 (-157610525625456) false).map Grid.toRows)
private def box12266_2_gram16_left : Option (Grid 12) := box12266_2_gram16_leftRows.map Grid.ofRows
private theorem box12266_2_gram16_left_eq : splitChild? row12266Orientation.signs box12266_2_gram16_run0 0 0 4 6 (-157610525625456) false = box12266_2_gram16_left := by decide +kernel

private def box12266_2_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_2_gram16_run0 0 0 4 6 (-157610525625456) true).map Grid.toRows)
private def box12266_2_gram16_right : Option (Grid 12) := box12266_2_gram16_rightRows.map Grid.ofRows
private theorem box12266_2_gram16_right_eq : splitChild? row12266Orientation.signs box12266_2_gram16_run0 0 0 4 6 (-157610525625456) true = box12266_2_gram16_right := by decide +kernel

private def box12266_2_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_2_gram16_left.bind (run row12266Orientation.signs 11 0x21303240426360323240429674a692a642a6a796a964))).map Grid.toRows)
private def box12266_2_gram17_run0 : Option (Grid 12) := box12266_2_gram17_run0Rows.map Grid.ofRows
private theorem box12266_2_gram17_run0_eq : (box12266_2_gram16_left.bind (run row12266Orientation.signs 11 0x21303240426360323240429674a692a642a6a796a964)) = box12266_2_gram17_run0 := by decide +kernel

private theorem box12266_2_gram17_run : box12266_2_gram16_left.bind (run row12266Orientation.signs 11 0x21303240426360323240429674a692a642a6a796a964) = box12266_2_gram17_run0 :=
  box12266_2_gram17_run0_eq

private def box12266_2_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_2_gram17_run0 0 0 3 4 (86682027774670) false).map Grid.toRows)
private def box12266_2_gram17_left : Option (Grid 12) := box12266_2_gram17_leftRows.map Grid.ofRows
private theorem box12266_2_gram17_left_eq : splitChild? row12266Orientation.signs box12266_2_gram17_run0 0 0 3 4 (86682027774670) false = box12266_2_gram17_left := by decide +kernel

private def box12266_2_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_2_gram17_run0 0 0 3 4 (86682027774670) true).map Grid.toRows)
private def box12266_2_gram17_right : Option (Grid 12) := box12266_2_gram17_rightRows.map Grid.ofRows
private theorem box12266_2_gram17_right_eq : splitChild? row12266Orientation.signs box12266_2_gram17_run0 0 0 3 4 (86682027774670) true = box12266_2_gram17_right := by decide +kernel

private def box12266_2_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_2_gram17_left.bind (run row12266Orientation.signs 30 0x72a1a2717241a72142707240a140213074a670a6a07672a472634263a742a04260324231a7213240a14074302130426370636043a042423140313240))).map Grid.toRows)
private def box12266_2_gram18_run0 : Option (Grid 12) := box12266_2_gram18_run0Rows.map Grid.ofRows
private theorem box12266_2_gram18_run0_eq : (box12266_2_gram17_left.bind (run row12266Orientation.signs 30 0x72a1a2717241a72142707240a140213074a670a6a07672a472634263a742a04260324231a7213240a14074302130426370636043a042423140313240)) = box12266_2_gram18_run0 := by decide +kernel

private theorem box12266_2_gram18_run : box12266_2_gram17_left.bind (run row12266Orientation.signs 30 0x72a1a2717241a72142707240a140213074a670a6a07672a472634263a742a04260324231a7213240a14074302130426370636043a042423140313240) = box12266_2_gram18_run0 :=
  box12266_2_gram18_run0_eq

def box12266_2_gram18 : Tree 12 := .close 30 0x72a1a2717241a72142707240a140213074a670a6a07672a472634263a742a04260324231a7213240a14074302130426370636043a042423140313240
private theorem box12266_2_gram18_checked : box12266_2_gram18.checkToFrom row12266Orientation.signs (fun _ => false) box12266_2_gram17_left = true :=
  Tree.checkToFrom_close_eq box12266_2_gram18_run (by decide +kernel)

private def box12266_2_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_2_gram17_right.bind (run row12266Orientation.signs 29 0x9074704390626032403132407430431074a69274726342637063604342314031a7213240a14074304310a07642637063604360a2a04242314031))).map Grid.toRows)
private def box12266_2_gram19_run0 : Option (Grid 12) := box12266_2_gram19_run0Rows.map Grid.ofRows
private theorem box12266_2_gram19_run0_eq : (box12266_2_gram17_right.bind (run row12266Orientation.signs 29 0x9074704390626032403132407430431074a69274726342637063604342314031a7213240a14074304310a07642637063604360a2a04242314031)) = box12266_2_gram19_run0 := by decide +kernel

private theorem box12266_2_gram19_run : box12266_2_gram17_right.bind (run row12266Orientation.signs 29 0x9074704390626032403132407430431074a69274726342637063604342314031a7213240a14074304310a07642637063604360a2a04242314031) = box12266_2_gram19_run0 :=
  box12266_2_gram19_run0_eq

def box12266_2_gram19 : Tree 12 := .close 29 0x9074704390626032403132407430431074a69274726342637063604342314031a7213240a14074304310a07642637063604360a2a04242314031
private theorem box12266_2_gram19_checked : box12266_2_gram19.checkToFrom row12266Orientation.signs (fun _ => false) box12266_2_gram17_right = true :=
  Tree.checkToFrom_close_eq box12266_2_gram19_run (by decide +kernel)

def box12266_2_gram17 : Tree 12 := .split 11 0x21303240426360323240429674a692a642a6a796a964 3 4 (86682027774670) box12266_2_gram18 box12266_2_gram19
private theorem box12266_2_gram17_checked : box12266_2_gram17.checkToFrom row12266Orientation.signs (fun _ => false) box12266_2_gram16_left = true :=
  Tree.checkToFrom_split_eq box12266_2_gram17_run box12266_2_gram17_left_eq box12266_2_gram17_right_eq box12266_2_gram18_checked box12266_2_gram19_checked

private def box12266_2_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_2_gram16_right.bind (run row12266Orientation.signs 8 0x704374a6a794743074a6a96470636043))).map Grid.toRows)
private def box12266_2_gram20_run0 : Option (Grid 12) := box12266_2_gram20_run0Rows.map Grid.ofRows
private theorem box12266_2_gram20_run0_eq : (box12266_2_gram16_right.bind (run row12266Orientation.signs 8 0x704374a6a794743074a6a96470636043)) = box12266_2_gram20_run0 := by decide +kernel

private theorem box12266_2_gram20_run : box12266_2_gram16_right.bind (run row12266Orientation.signs 8 0x704374a6a794743074a6a96470636043) = box12266_2_gram20_run0 :=
  box12266_2_gram20_run0_eq

def box12266_2_gram20 : Tree 12 := .close 8 0x704374a6a794743074a6a96470636043
private theorem box12266_2_gram20_checked : box12266_2_gram20.checkToFrom row12266Orientation.signs (fun _ => false) box12266_2_gram16_right = true :=
  Tree.checkToFrom_close_eq box12266_2_gram20_run (by decide +kernel)

def box12266_2_gram16 : Tree 12 := .split 2 0xa7b27263 4 6 (-157610525625456) box12266_2_gram17 box12266_2_gram20
private theorem box12266_2_gram16_checked : box12266_2_gram16.checkToFrom row12266Orientation.signs (fun _ => false) box12266_2_gram15_left = true :=
  Tree.checkToFrom_split_eq box12266_2_gram16_run box12266_2_gram16_left_eq box12266_2_gram16_right_eq box12266_2_gram17_checked box12266_2_gram20_checked

private def box12266_2_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_2_gram15_right.bind (run row12266Orientation.signs 1 0xa376))).map Grid.toRows)
private def box12266_2_gram21_run0 : Option (Grid 12) := box12266_2_gram21_run0Rows.map Grid.ofRows
private theorem box12266_2_gram21_run0_eq : (box12266_2_gram15_right.bind (run row12266Orientation.signs 1 0xa376)) = box12266_2_gram21_run0 := by decide +kernel

private theorem box12266_2_gram21_run : box12266_2_gram15_right.bind (run row12266Orientation.signs 1 0xa376) = box12266_2_gram21_run0 :=
  box12266_2_gram21_run0_eq

private def box12266_2_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_2_gram21_run0 0 0 4 6 (-157610525625456) false).map Grid.toRows)
private def box12266_2_gram21_left : Option (Grid 12) := box12266_2_gram21_leftRows.map Grid.ofRows
private theorem box12266_2_gram21_left_eq : splitChild? row12266Orientation.signs box12266_2_gram21_run0 0 0 4 6 (-157610525625456) false = box12266_2_gram21_left := by decide +kernel

private def box12266_2_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_2_gram21_run0 0 0 4 6 (-157610525625456) true).map Grid.toRows)
private def box12266_2_gram21_right : Option (Grid 12) := box12266_2_gram21_rightRows.map Grid.ofRows
private theorem box12266_2_gram21_right_eq : splitChild? row12266Orientation.signs box12266_2_gram21_run0 0 0 4 6 (-157610525625456) true = box12266_2_gram21_right := by decide +kernel

private def box12266_2_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_2_gram21_left.bind (run row12266Orientation.signs 32 0x3276729442a3a342743242713240213074a64296a37692767263a7324231324021307263a3424231324021304276a394726332404296a37674a692a6a796a964))).map Grid.toRows)
private def box12266_2_gram22_run0 : Option (Grid 12) := box12266_2_gram22_run0Rows.map Grid.ofRows
private theorem box12266_2_gram22_run0_eq : (box12266_2_gram21_left.bind (run row12266Orientation.signs 32 0x3276729442a3a342743242713240213074a64296a37692767263a7324231324021307263a3424231324021304276a394726332404296a37674a692a6a796a964)) = box12266_2_gram22_run0 := by decide +kernel

private theorem box12266_2_gram22_run : box12266_2_gram21_left.bind (run row12266Orientation.signs 32 0x3276729442a3a342743242713240213074a64296a37692767263a7324231324021307263a3424231324021304276a394726332404296a37674a692a6a796a964) = box12266_2_gram22_run0 :=
  box12266_2_gram22_run0_eq

def box12266_2_gram22 : Tree 12 := .close 32 0x3276729442a3a342743242713240213074a64296a37692767263a7324231324021307263a3424231324021304276a394726332404296a37674a692a6a796a964
private theorem box12266_2_gram22_checked : box12266_2_gram22.checkToFrom row12266Orientation.signs (fun _ => false) box12266_2_gram21_left = true :=
  Tree.checkToFrom_close_eq box12266_2_gram22_run (by decide +kernel)

private def box12266_2_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_2_gram21_right.bind (run row12266Orientation.signs 4 0x93a64296a394a964))).map Grid.toRows)
private def box12266_2_gram23_run0 : Option (Grid 12) := box12266_2_gram23_run0Rows.map Grid.ofRows
private theorem box12266_2_gram23_run0_eq : (box12266_2_gram21_right.bind (run row12266Orientation.signs 4 0x93a64296a394a964)) = box12266_2_gram23_run0 := by decide +kernel

private theorem box12266_2_gram23_run : box12266_2_gram21_right.bind (run row12266Orientation.signs 4 0x93a64296a394a964) = box12266_2_gram23_run0 :=
  box12266_2_gram23_run0_eq

private def box12266_2_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_2_gram23_run0 0 0 3 4 (86682027774670) false).map Grid.toRows)
private def box12266_2_gram23_left : Option (Grid 12) := box12266_2_gram23_leftRows.map Grid.ofRows
private theorem box12266_2_gram23_left_eq : splitChild? row12266Orientation.signs box12266_2_gram23_run0 0 0 3 4 (86682027774670) false = box12266_2_gram23_left := by decide +kernel

private def box12266_2_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_2_gram23_run0 0 0 3 4 (86682027774670) true).map Grid.toRows)
private def box12266_2_gram23_right : Option (Grid 12) := box12266_2_gram23_rightRows.map Grid.ofRows
private theorem box12266_2_gram23_right_eq : splitChild? row12266Orientation.signs box12266_2_gram23_run0 0 0 3 4 (86682027774670) true = box12266_2_gram23_right := by decide +kernel

private def box12266_2_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_2_gram23_left.bind (run row12266Orientation.signs 20 0xa2737263a742a342a7324231324074302130421074a6726342637063604332402130421040313240))).map Grid.toRows)
private def box12266_2_gram24_run0 : Option (Grid 12) := box12266_2_gram24_run0Rows.map Grid.ofRows
private theorem box12266_2_gram24_run0_eq : (box12266_2_gram23_left.bind (run row12266Orientation.signs 20 0xa2737263a742a342a7324231324074302130421074a6726342637063604332402130421040313240)) = box12266_2_gram24_run0 := by decide +kernel

private theorem box12266_2_gram24_run : box12266_2_gram23_left.bind (run row12266Orientation.signs 20 0xa2737263a742a342a7324231324074302130421074a6726342637063604332402130421040313240) = box12266_2_gram24_run0 :=
  box12266_2_gram24_run0_eq

def box12266_2_gram24 : Tree 12 := .close 20 0xa2737263a742a342a7324231324074302130421074a6726342637063604332402130421040313240
private theorem box12266_2_gram24_checked : box12266_2_gram24.checkToFrom row12266Orientation.signs (fun _ => false) box12266_2_gram23_left = true :=
  Tree.checkToFrom_close_eq box12266_2_gram24_run (by decide +kernel)

private def box12266_2_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_2_gram23_right.bind (run row12266Orientation.signs 21 0x432043a64296a37692a4a342a732423140313240213042969276a36472634231324043104210a3944031))).map Grid.toRows)
private def box12266_2_gram25_run0 : Option (Grid 12) := box12266_2_gram25_run0Rows.map Grid.ofRows
private theorem box12266_2_gram25_run0_eq : (box12266_2_gram23_right.bind (run row12266Orientation.signs 21 0x432043a64296a37692a4a342a732423140313240213042969276a36472634231324043104210a3944031)) = box12266_2_gram25_run0 := by decide +kernel

private theorem box12266_2_gram25_run : box12266_2_gram23_right.bind (run row12266Orientation.signs 21 0x432043a64296a37692a4a342a732423140313240213042969276a36472634231324043104210a3944031) = box12266_2_gram25_run0 :=
  box12266_2_gram25_run0_eq

def box12266_2_gram25 : Tree 12 := .close 21 0x432043a64296a37692a4a342a732423140313240213042969276a36472634231324043104210a3944031
private theorem box12266_2_gram25_checked : box12266_2_gram25.checkToFrom row12266Orientation.signs (fun _ => false) box12266_2_gram23_right = true :=
  Tree.checkToFrom_close_eq box12266_2_gram25_run (by decide +kernel)

def box12266_2_gram23 : Tree 12 := .split 4 0x93a64296a394a964 3 4 (86682027774670) box12266_2_gram24 box12266_2_gram25
private theorem box12266_2_gram23_checked : box12266_2_gram23.checkToFrom row12266Orientation.signs (fun _ => false) box12266_2_gram21_right = true :=
  Tree.checkToFrom_split_eq box12266_2_gram23_run box12266_2_gram23_left_eq box12266_2_gram23_right_eq box12266_2_gram24_checked box12266_2_gram25_checked

def box12266_2_gram21 : Tree 12 := .split 1 0xa376 4 6 (-157610525625456) box12266_2_gram22 box12266_2_gram23
private theorem box12266_2_gram21_checked : box12266_2_gram21.checkToFrom row12266Orientation.signs (fun _ => false) box12266_2_gram15_right = true :=
  Tree.checkToFrom_split_eq box12266_2_gram21_run box12266_2_gram21_left_eq box12266_2_gram21_right_eq box12266_2_gram22_checked box12266_2_gram23_checked

def box12266_2_gram15 : Tree 12 := .split 1 0x4031 3 6 (63039195157742) box12266_2_gram16 box12266_2_gram21
private theorem box12266_2_gram15_checked : box12266_2_gram15.checkToFrom row12266Orientation.signs (fun _ => false) box12266_2_gram3_right = true :=
  Tree.checkToFrom_split_eq box12266_2_gram15_run box12266_2_gram15_left_eq box12266_2_gram15_right_eq box12266_2_gram16_checked box12266_2_gram21_checked

def box12266_2_gram3 : Tree 12 := .split 0 0x0 3 4 (63039195157742) box12266_2_gram4 box12266_2_gram15
private theorem box12266_2_gram3_checked : box12266_2_gram3.checkToFrom row12266Orientation.signs (fun _ => false) box12266_2_gram2_left = true :=
  Tree.checkToFrom_split_eq box12266_2_gram3_run box12266_2_gram3_left_eq box12266_2_gram3_right_eq box12266_2_gram4_checked box12266_2_gram15_checked

private def box12266_2_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_2_gram2_right.bind (run row12266Orientation.signs 4 0x42a6749691a4a964))).map Grid.toRows)
private def box12266_2_gram26_run0 : Option (Grid 12) := box12266_2_gram26_run0Rows.map Grid.ofRows
private theorem box12266_2_gram26_run0_eq : (box12266_2_gram2_right.bind (run row12266Orientation.signs 4 0x42a6749691a4a964)) = box12266_2_gram26_run0 := by decide +kernel

private theorem box12266_2_gram26_run : box12266_2_gram2_right.bind (run row12266Orientation.signs 4 0x42a6749691a4a964) = box12266_2_gram26_run0 :=
  box12266_2_gram26_run0_eq

private def box12266_2_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_2_gram26_run0 0 0 3 4 (63039195157742) false).map Grid.toRows)
private def box12266_2_gram26_left : Option (Grid 12) := box12266_2_gram26_leftRows.map Grid.ofRows
private theorem box12266_2_gram26_left_eq : splitChild? row12266Orientation.signs box12266_2_gram26_run0 0 0 3 4 (63039195157742) false = box12266_2_gram26_left := by decide +kernel

private def box12266_2_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_2_gram26_run0 0 0 3 4 (63039195157742) true).map Grid.toRows)
private def box12266_2_gram26_right : Option (Grid 12) := box12266_2_gram26_rightRows.map Grid.ofRows
private theorem box12266_2_gram26_right_eq : splitChild? row12266Orientation.signs box12266_2_gram26_run0 0 0 3 4 (63039195157742) true = box12266_2_gram26_right := by decide +kernel

private def box12266_2_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_2_gram26_left.bind (run row12266Orientation.signs 6 0xa394a1949143934191747431))).map Grid.toRows)
private def box12266_2_gram27_run0 : Option (Grid 12) := box12266_2_gram27_run0Rows.map Grid.ofRows
private theorem box12266_2_gram27_run0_eq : (box12266_2_gram26_left.bind (run row12266Orientation.signs 6 0xa394a1949143934191747431)) = box12266_2_gram27_run0 := by decide +kernel

private theorem box12266_2_gram27_run : box12266_2_gram26_left.bind (run row12266Orientation.signs 6 0xa394a1949143934191747431) = box12266_2_gram27_run0 :=
  box12266_2_gram27_run0_eq

private def box12266_2_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_2_gram27_run0 0 0 3 6 (63039195157742) false).map Grid.toRows)
private def box12266_2_gram27_left : Option (Grid 12) := box12266_2_gram27_leftRows.map Grid.ofRows
private theorem box12266_2_gram27_left_eq : splitChild? row12266Orientation.signs box12266_2_gram27_run0 0 0 3 6 (63039195157742) false = box12266_2_gram27_left := by decide +kernel

private def box12266_2_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_2_gram27_run0 0 0 3 6 (63039195157742) true).map Grid.toRows)
private def box12266_2_gram27_right : Option (Grid 12) := box12266_2_gram27_rightRows.map Grid.ofRows
private theorem box12266_2_gram27_right_eq : splitChild? row12266Orientation.signs box12266_2_gram27_run0 0 0 3 6 (63039195157742) true = box12266_2_gram27_right := by decide +kernel

private def box12266_2_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_2_gram27_left.bind (run row12266Orientation.signs 7 0xa17661a4a194a96464936173a791))).map Grid.toRows)
private def box12266_2_gram28_run0 : Option (Grid 12) := box12266_2_gram28_run0Rows.map Grid.ofRows
private theorem box12266_2_gram28_run0_eq : (box12266_2_gram27_left.bind (run row12266Orientation.signs 7 0xa17661a4a194a96464936173a791)) = box12266_2_gram28_run0 := by decide +kernel

private theorem box12266_2_gram28_run : box12266_2_gram27_left.bind (run row12266Orientation.signs 7 0xa17661a4a194a96464936173a791) = box12266_2_gram28_run0 :=
  box12266_2_gram28_run0_eq

def box12266_2_gram28 : Tree 12 := .close 7 0xa17661a4a194a96464936173a791
private theorem box12266_2_gram28_checked : box12266_2_gram28.checkToFrom row12266Orientation.signs (fun _ => false) box12266_2_gram27_left = true :=
  Tree.checkToFrom_close_eq box12266_2_gram28_run (by decide +kernel)

private def box12266_2_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_2_gram27_right.bind (run row12266Orientation.signs 2 0xa376a791))).map Grid.toRows)
private def box12266_2_gram29_run0 : Option (Grid 12) := box12266_2_gram29_run0Rows.map Grid.ofRows
private theorem box12266_2_gram29_run0_eq : (box12266_2_gram27_right.bind (run row12266Orientation.signs 2 0xa376a791)) = box12266_2_gram29_run0 := by decide +kernel

private theorem box12266_2_gram29_run : box12266_2_gram27_right.bind (run row12266Orientation.signs 2 0xa376a791) = box12266_2_gram29_run0 :=
  box12266_2_gram29_run0_eq

def box12266_2_gram29 : Tree 12 := .close 2 0xa376a791
private theorem box12266_2_gram29_checked : box12266_2_gram29.checkToFrom row12266Orientation.signs (fun _ => false) box12266_2_gram27_right = true :=
  Tree.checkToFrom_close_eq box12266_2_gram29_run (by decide +kernel)

def box12266_2_gram27 : Tree 12 := .split 6 0xa394a1949143934191747431 3 6 (63039195157742) box12266_2_gram28 box12266_2_gram29
private theorem box12266_2_gram27_checked : box12266_2_gram27.checkToFrom row12266Orientation.signs (fun _ => false) box12266_2_gram26_left = true :=
  Tree.checkToFrom_split_eq box12266_2_gram27_run box12266_2_gram27_left_eq box12266_2_gram27_right_eq box12266_2_gram28_checked box12266_2_gram29_checked

private def box12266_2_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_2_gram26_right.bind (run row12266Orientation.signs 19 0x63424361643142a063406140a076a79461736043a04260326340324074304210706360434031))).map Grid.toRows)
private def box12266_2_gram30_run0 : Option (Grid 12) := box12266_2_gram30_run0Rows.map Grid.ofRows
private theorem box12266_2_gram30_run0_eq : (box12266_2_gram26_right.bind (run row12266Orientation.signs 19 0x63424361643142a063406140a076a79461736043a04260326340324074304210706360434031)) = box12266_2_gram30_run0 := by decide +kernel

private theorem box12266_2_gram30_run : box12266_2_gram26_right.bind (run row12266Orientation.signs 19 0x63424361643142a063406140a076a79461736043a04260326340324074304210706360434031) = box12266_2_gram30_run0 :=
  box12266_2_gram30_run0_eq

def box12266_2_gram30 : Tree 12 := .close 19 0x63424361643142a063406140a076a79461736043a04260326340324074304210706360434031
private theorem box12266_2_gram30_checked : box12266_2_gram30.checkToFrom row12266Orientation.signs (fun _ => false) box12266_2_gram26_right = true :=
  Tree.checkToFrom_close_eq box12266_2_gram30_run (by decide +kernel)

def box12266_2_gram26 : Tree 12 := .split 4 0x42a6749691a4a964 3 4 (63039195157742) box12266_2_gram27 box12266_2_gram30
private theorem box12266_2_gram26_checked : box12266_2_gram26.checkToFrom row12266Orientation.signs (fun _ => false) box12266_2_gram2_right = true :=
  Tree.checkToFrom_split_eq box12266_2_gram26_run box12266_2_gram26_left_eq box12266_2_gram26_right_eq box12266_2_gram27_checked box12266_2_gram30_checked

def box12266_2_gram2 : Tree 12 := .split 0 0x0 4 6 (-110324860391599) box12266_2_gram3 box12266_2_gram26
private theorem box12266_2_gram2_checked : box12266_2_gram2.checkToFrom row12266Orientation.signs (fun _ => false) box12266_2_gram1_left = true :=
  Tree.checkToFrom_split_eq box12266_2_gram2_run box12266_2_gram2_left_eq box12266_2_gram2_right_eq box12266_2_gram3_checked box12266_2_gram26_checked

private def box12266_2_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_2_gram1_right.bind (run row12266Orientation.signs 1 0x9376))).map Grid.toRows)
private def box12266_2_gram31_run0 : Option (Grid 12) := box12266_2_gram31_run0Rows.map Grid.ofRows
private theorem box12266_2_gram31_run0_eq : (box12266_2_gram1_right.bind (run row12266Orientation.signs 1 0x9376)) = box12266_2_gram31_run0 := by decide +kernel

private theorem box12266_2_gram31_run : box12266_2_gram1_right.bind (run row12266Orientation.signs 1 0x9376) = box12266_2_gram31_run0 :=
  box12266_2_gram31_run0_eq

private def box12266_2_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_2_gram31_run0 0 0 4 6 (-110324860391599) false).map Grid.toRows)
private def box12266_2_gram31_left : Option (Grid 12) := box12266_2_gram31_leftRows.map Grid.ofRows
private theorem box12266_2_gram31_left_eq : splitChild? row12266Orientation.signs box12266_2_gram31_run0 0 0 4 6 (-110324860391599) false = box12266_2_gram31_left := by decide +kernel

private def box12266_2_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_2_gram31_run0 0 0 4 6 (-110324860391599) true).map Grid.toRows)
private def box12266_2_gram31_right : Option (Grid 12) := box12266_2_gram31_rightRows.map Grid.ofRows
private theorem box12266_2_gram31_right_eq : splitChild? row12266Orientation.signs box12266_2_gram31_run0 0 0 4 6 (-110324860391599) true = box12266_2_gram31_right := by decide +kernel

private theorem box12266_2_gram32_run : box12266_2_gram31_left.bind (run row12266Orientation.signs 0 0x0) = box12266_2_gram31_left :=
  run_from_zero row12266Orientation.signs 0 box12266_2_gram31_left

private def box12266_2_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_2_gram31_left 0 0 3 4 (63039195157742) false).map Grid.toRows)
private def box12266_2_gram32_left : Option (Grid 12) := box12266_2_gram32_leftRows.map Grid.ofRows
private theorem box12266_2_gram32_left_eq : splitChild? row12266Orientation.signs box12266_2_gram31_left 0 0 3 4 (63039195157742) false = box12266_2_gram32_left := by decide +kernel

private def box12266_2_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_2_gram31_left 0 0 3 4 (63039195157742) true).map Grid.toRows)
private def box12266_2_gram32_right : Option (Grid 12) := box12266_2_gram32_rightRows.map Grid.ofRows
private theorem box12266_2_gram32_right_eq : splitChild? row12266Orientation.signs box12266_2_gram31_left 0 0 3 4 (63039195157742) true = box12266_2_gram32_right := by decide +kernel

private def box12266_2_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_2_gram32_left.bind (run row12266Orientation.signs 2 0x74314031))).map Grid.toRows)
private def box12266_2_gram33_run0 : Option (Grid 12) := box12266_2_gram33_run0Rows.map Grid.ofRows
private theorem box12266_2_gram33_run0_eq : (box12266_2_gram32_left.bind (run row12266Orientation.signs 2 0x74314031)) = box12266_2_gram33_run0 := by decide +kernel

private theorem box12266_2_gram33_run : box12266_2_gram32_left.bind (run row12266Orientation.signs 2 0x74314031) = box12266_2_gram33_run0 :=
  box12266_2_gram33_run0_eq

private def box12266_2_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_2_gram33_run0 0 0 3 6 (157610525625455) false).map Grid.toRows)
private def box12266_2_gram33_left : Option (Grid 12) := box12266_2_gram33_leftRows.map Grid.ofRows
private theorem box12266_2_gram33_left_eq : splitChild? row12266Orientation.signs box12266_2_gram33_run0 0 0 3 6 (157610525625455) false = box12266_2_gram33_left := by decide +kernel

private def box12266_2_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_2_gram33_run0 0 0 3 6 (157610525625455) true).map Grid.toRows)
private def box12266_2_gram33_right : Option (Grid 12) := box12266_2_gram33_rightRows.map Grid.ofRows
private theorem box12266_2_gram33_right_eq : splitChild? row12266Orientation.signs box12266_2_gram33_run0 0 0 3 6 (157610525625455) true = box12266_2_gram33_right := by decide +kernel

private def box12266_2_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_2_gram33_left.bind (run row12266Orientation.signs 1 0x7263))).map Grid.toRows)
private def box12266_2_gram34_run0 : Option (Grid 12) := box12266_2_gram34_run0Rows.map Grid.ofRows
private theorem box12266_2_gram34_run0_eq : (box12266_2_gram33_left.bind (run row12266Orientation.signs 1 0x7263)) = box12266_2_gram34_run0 := by decide +kernel

private theorem box12266_2_gram34_run : box12266_2_gram33_left.bind (run row12266Orientation.signs 1 0x7263) = box12266_2_gram34_run0 :=
  box12266_2_gram34_run0_eq

private def box12266_2_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_2_gram34_run0 0 0 4 6 (-157610525625456) false).map Grid.toRows)
private def box12266_2_gram34_left : Option (Grid 12) := box12266_2_gram34_leftRows.map Grid.ofRows
private theorem box12266_2_gram34_left_eq : splitChild? row12266Orientation.signs box12266_2_gram34_run0 0 0 4 6 (-157610525625456) false = box12266_2_gram34_left := by decide +kernel

private def box12266_2_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_2_gram34_run0 0 0 4 6 (-157610525625456) true).map Grid.toRows)
private def box12266_2_gram34_right : Option (Grid 12) := box12266_2_gram34_rightRows.map Grid.ofRows
private theorem box12266_2_gram34_right_eq : splitChild? row12266Orientation.signs box12266_2_gram34_run0 0 0 4 6 (-157610525625456) true = box12266_2_gram34_right := by decide +kernel

private def box12266_2_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_2_gram34_left.bind (run row12266Orientation.signs 20 0x4271724174214230213074a6a796429632a492a3a94393a64296a376427674a692a6a796a394a964))).map Grid.toRows)
private def box12266_2_gram35_run0 : Option (Grid 12) := box12266_2_gram35_run0Rows.map Grid.ofRows
private theorem box12266_2_gram35_run0_eq : (box12266_2_gram34_left.bind (run row12266Orientation.signs 20 0x4271724174214230213074a6a796429632a492a3a94393a64296a376427674a692a6a796a394a964)) = box12266_2_gram35_run0 := by decide +kernel

private theorem box12266_2_gram35_run : box12266_2_gram34_left.bind (run row12266Orientation.signs 20 0x4271724174214230213074a6a796429632a492a3a94393a64296a376427674a692a6a796a394a964) = box12266_2_gram35_run0 :=
  box12266_2_gram35_run0_eq

def box12266_2_gram35 : Tree 12 := .close 20 0x4271724174214230213074a6a796429632a492a3a94393a64296a376427674a692a6a796a394a964
private theorem box12266_2_gram35_checked : box12266_2_gram35.checkToFrom row12266Orientation.signs (fun _ => false) box12266_2_gram34_left = true :=
  Tree.checkToFrom_close_eq box12266_2_gram35_run (by decide +kernel)

private def box12266_2_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_2_gram34_right.bind (run row12266Orientation.signs 3 0xa39474a6a964))).map Grid.toRows)
private def box12266_2_gram36_run0 : Option (Grid 12) := box12266_2_gram36_run0Rows.map Grid.ofRows
private theorem box12266_2_gram36_run0_eq : (box12266_2_gram34_right.bind (run row12266Orientation.signs 3 0xa39474a6a964)) = box12266_2_gram36_run0 := by decide +kernel

private theorem box12266_2_gram36_run : box12266_2_gram34_right.bind (run row12266Orientation.signs 3 0xa39474a6a964) = box12266_2_gram36_run0 :=
  box12266_2_gram36_run0_eq

private def box12266_2_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_2_gram36_run0 0 0 4 6 (-133967693008528) false).map Grid.toRows)
private def box12266_2_gram36_left : Option (Grid 12) := box12266_2_gram36_leftRows.map Grid.ofRows
private theorem box12266_2_gram36_left_eq : splitChild? row12266Orientation.signs box12266_2_gram36_run0 0 0 4 6 (-133967693008528) false = box12266_2_gram36_left := by decide +kernel

private def box12266_2_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_2_gram36_run0 0 0 4 6 (-133967693008528) true).map Grid.toRows)
private def box12266_2_gram36_right : Option (Grid 12) := box12266_2_gram36_rightRows.map Grid.ofRows
private theorem box12266_2_gram36_right_eq : splitChild? row12266Orientation.signs box12266_2_gram36_run0 0 0 4 6 (-133967693008528) true = box12266_2_gram36_right := by decide +kernel

private def box12266_2_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_2_gram36_left.bind (run row12266Orientation.signs 4 0xa376a794a964a364))).map Grid.toRows)
private def box12266_2_gram37_run0 : Option (Grid 12) := box12266_2_gram37_run0Rows.map Grid.ofRows
private theorem box12266_2_gram37_run0_eq : (box12266_2_gram36_left.bind (run row12266Orientation.signs 4 0xa376a794a964a364)) = box12266_2_gram37_run0 := by decide +kernel

private theorem box12266_2_gram37_run : box12266_2_gram36_left.bind (run row12266Orientation.signs 4 0xa376a794a964a364) = box12266_2_gram37_run0 :=
  box12266_2_gram37_run0_eq

def box12266_2_gram37 : Tree 12 := .close 4 0xa376a794a964a364
private theorem box12266_2_gram37_checked : box12266_2_gram37.checkToFrom row12266Orientation.signs (fun _ => false) box12266_2_gram36_left = true :=
  Tree.checkToFrom_close_eq box12266_2_gram37_run (by decide +kernel)

private def box12266_2_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_2_gram36_right.bind (run row12266Orientation.signs 4 0xa376a794a394a964))).map Grid.toRows)
private def box12266_2_gram38_run0 : Option (Grid 12) := box12266_2_gram38_run0Rows.map Grid.ofRows
private theorem box12266_2_gram38_run0_eq : (box12266_2_gram36_right.bind (run row12266Orientation.signs 4 0xa376a794a394a964)) = box12266_2_gram38_run0 := by decide +kernel

private theorem box12266_2_gram38_run : box12266_2_gram36_right.bind (run row12266Orientation.signs 4 0xa376a794a394a964) = box12266_2_gram38_run0 :=
  box12266_2_gram38_run0_eq

def box12266_2_gram38 : Tree 12 := .close 4 0xa376a794a394a964
private theorem box12266_2_gram38_checked : box12266_2_gram38.checkToFrom row12266Orientation.signs (fun _ => false) box12266_2_gram36_right = true :=
  Tree.checkToFrom_close_eq box12266_2_gram38_run (by decide +kernel)

def box12266_2_gram36 : Tree 12 := .split 3 0xa39474a6a964 4 6 (-133967693008528) box12266_2_gram37 box12266_2_gram38
private theorem box12266_2_gram36_checked : box12266_2_gram36.checkToFrom row12266Orientation.signs (fun _ => false) box12266_2_gram34_right = true :=
  Tree.checkToFrom_split_eq box12266_2_gram36_run box12266_2_gram36_left_eq box12266_2_gram36_right_eq box12266_2_gram37_checked box12266_2_gram38_checked

def box12266_2_gram34 : Tree 12 := .split 1 0x7263 4 6 (-157610525625456) box12266_2_gram35 box12266_2_gram36
private theorem box12266_2_gram34_checked : box12266_2_gram34.checkToFrom row12266Orientation.signs (fun _ => false) box12266_2_gram33_left = true :=
  Tree.checkToFrom_split_eq box12266_2_gram34_run box12266_2_gram34_left_eq box12266_2_gram34_right_eq box12266_2_gram35_checked box12266_2_gram36_checked

private def box12266_2_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_2_gram33_right.bind (run row12266Orientation.signs 14 0x3210219791a4a972a172927172612130321072636130213032766083))).map Grid.toRows)
private def box12266_2_gram39_run0 : Option (Grid 12) := box12266_2_gram39_run0Rows.map Grid.ofRows
private theorem box12266_2_gram39_run0_eq : (box12266_2_gram33_right.bind (run row12266Orientation.signs 14 0x3210219791a4a972a172927172612130321072636130213032766083)) = box12266_2_gram39_run0 := by decide +kernel

private theorem box12266_2_gram39_run : box12266_2_gram33_right.bind (run row12266Orientation.signs 14 0x3210219791a4a972a172927172612130321072636130213032766083) = box12266_2_gram39_run0 :=
  box12266_2_gram39_run0_eq

def box12266_2_gram39 : Tree 12 := .close 14 0x3210219791a4a972a172927172612130321072636130213032766083
private theorem box12266_2_gram39_checked : box12266_2_gram39.checkToFrom row12266Orientation.signs (fun _ => false) box12266_2_gram33_right = true :=
  Tree.checkToFrom_close_eq box12266_2_gram39_run (by decide +kernel)

def box12266_2_gram33 : Tree 12 := .split 2 0x74314031 3 6 (157610525625455) box12266_2_gram34 box12266_2_gram39
private theorem box12266_2_gram33_checked : box12266_2_gram33.checkToFrom row12266Orientation.signs (fun _ => false) box12266_2_gram32_left = true :=
  Tree.checkToFrom_split_eq box12266_2_gram33_run box12266_2_gram33_left_eq box12266_2_gram33_right_eq box12266_2_gram34_checked box12266_2_gram39_checked

private def box12266_2_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_2_gram32_right.bind (run row12266Orientation.signs 2 0x42104031))).map Grid.toRows)
private def box12266_2_gram40_run0 : Option (Grid 12) := box12266_2_gram40_run0Rows.map Grid.ofRows
private theorem box12266_2_gram40_run0_eq : (box12266_2_gram32_right.bind (run row12266Orientation.signs 2 0x42104031)) = box12266_2_gram40_run0 := by decide +kernel

private theorem box12266_2_gram40_run : box12266_2_gram32_right.bind (run row12266Orientation.signs 2 0x42104031) = box12266_2_gram40_run0 :=
  box12266_2_gram40_run0_eq

private def box12266_2_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_2_gram40_run0 0 0 3 6 (157610525625455) false).map Grid.toRows)
private def box12266_2_gram40_left : Option (Grid 12) := box12266_2_gram40_leftRows.map Grid.ofRows
private theorem box12266_2_gram40_left_eq : splitChild? row12266Orientation.signs box12266_2_gram40_run0 0 0 3 6 (157610525625455) false = box12266_2_gram40_left := by decide +kernel

private def box12266_2_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_2_gram40_run0 0 0 3 6 (157610525625455) true).map Grid.toRows)
private def box12266_2_gram40_right : Option (Grid 12) := box12266_2_gram40_rightRows.map Grid.ofRows
private theorem box12266_2_gram40_right_eq : splitChild? row12266Orientation.signs box12266_2_gram40_run0 0 0 3 6 (157610525625455) true = box12266_2_gram40_right := by decide +kernel

private def box12266_2_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_2_gram40_left.bind (run row12266Orientation.signs 3 0x927672637063))).map Grid.toRows)
private def box12266_2_gram41_run0 : Option (Grid 12) := box12266_2_gram41_run0Rows.map Grid.ofRows
private theorem box12266_2_gram41_run0_eq : (box12266_2_gram40_left.bind (run row12266Orientation.signs 3 0x927672637063)) = box12266_2_gram41_run0 := by decide +kernel

private theorem box12266_2_gram41_run : box12266_2_gram40_left.bind (run row12266Orientation.signs 3 0x927672637063) = box12266_2_gram41_run0 :=
  box12266_2_gram41_run0_eq

private def box12266_2_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_2_gram41_run0 0 0 4 6 (-157610525625456) false).map Grid.toRows)
private def box12266_2_gram41_left : Option (Grid 12) := box12266_2_gram41_leftRows.map Grid.ofRows
private theorem box12266_2_gram41_left_eq : splitChild? row12266Orientation.signs box12266_2_gram41_run0 0 0 4 6 (-157610525625456) false = box12266_2_gram41_left := by decide +kernel

private def box12266_2_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_2_gram41_run0 0 0 4 6 (-157610525625456) true).map Grid.toRows)
private def box12266_2_gram41_right : Option (Grid 12) := box12266_2_gram41_rightRows.map Grid.ofRows
private theorem box12266_2_gram41_right_eq : splitChild? row12266Orientation.signs box12266_2_gram41_run0 0 0 4 6 (-157610525625456) true = box12266_2_gram41_right := by decide +kernel

private def box12266_2_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_2_gram41_left.bind (run row12266Orientation.signs 32 0xa43242a032a0a097a376a0767094904343a29062a742a342a042a9327432603242319031324021304296427692a372639143324093a64296a37674a692a642a6a796a396a964))).map Grid.toRows)
private def box12266_2_gram42_run0 : Option (Grid 12) := box12266_2_gram42_run0Rows.map Grid.ofRows
private theorem box12266_2_gram42_run0_eq : (box12266_2_gram41_left.bind (run row12266Orientation.signs 32 0xa43242a032a0a097a376a0767094904343a29062a742a342a042a9327432603242319031324021304296427692a372639143324093a64296a37674a692a642a6a796a396a964)) = box12266_2_gram42_run0 := by decide +kernel

private def box12266_2_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_2_gram42_run0.bind (run row12266Orientation.signs 3 0xa43242a032a0))).map Grid.toRows)
private def box12266_2_gram42_run32 : Option (Grid 12) := box12266_2_gram42_run32Rows.map Grid.ofRows
private theorem box12266_2_gram42_run32_eq : (box12266_2_gram42_run0.bind (run row12266Orientation.signs 3 0xa43242a032a0)) = box12266_2_gram42_run32 := by decide +kernel

private theorem box12266_2_gram42_run : box12266_2_gram41_left.bind (run row12266Orientation.signs 35 0xa43242a032a0a097a376a0767094904343a29062a742a342a042a9327432603242319031324021304296427692a372639143324093a64296a37674a692a642a6a796a396a964) = box12266_2_gram42_run32 :=
  run_from_eq row12266Orientation.signs 32 3 0xa43242a032a0a097a376a0767094904343a29062a742a342a042a9327432603242319031324021304296427692a372639143324093a64296a37674a692a642a6a796a396a964 box12266_2_gram42_run0_eq (box12266_2_gram42_run32_eq)

def box12266_2_gram42 : Tree 12 := .close 35 0xa43242a032a0a097a376a0767094904343a29062a742a342a042a9327432603242319031324021304296427692a372639143324093a64296a37674a692a642a6a796a396a964
private theorem box12266_2_gram42_checked : box12266_2_gram42.checkToFrom row12266Orientation.signs (fun _ => false) box12266_2_gram41_left = true :=
  Tree.checkToFrom_close_eq box12266_2_gram42_run (by decide +kernel)

private def box12266_2_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_2_gram41_right.bind (run row12266Orientation.signs 3 0x74964296a964))).map Grid.toRows)
private def box12266_2_gram43_run0 : Option (Grid 12) := box12266_2_gram43_run0Rows.map Grid.ofRows
private theorem box12266_2_gram43_run0_eq : (box12266_2_gram41_right.bind (run row12266Orientation.signs 3 0x74964296a964)) = box12266_2_gram43_run0 := by decide +kernel

private theorem box12266_2_gram43_run : box12266_2_gram41_right.bind (run row12266Orientation.signs 3 0x74964296a964) = box12266_2_gram43_run0 :=
  box12266_2_gram43_run0_eq

private def box12266_2_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_2_gram43_run0 0 0 3 4 (86682027774670) false).map Grid.toRows)
private def box12266_2_gram43_left : Option (Grid 12) := box12266_2_gram43_leftRows.map Grid.ofRows
private theorem box12266_2_gram43_left_eq : splitChild? row12266Orientation.signs box12266_2_gram43_run0 0 0 3 4 (86682027774670) false = box12266_2_gram43_left := by decide +kernel

private def box12266_2_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_2_gram43_run0 0 0 3 4 (86682027774670) true).map Grid.toRows)
private def box12266_2_gram43_right : Option (Grid 12) := box12266_2_gram43_rightRows.map Grid.ofRows
private theorem box12266_2_gram43_right_eq : splitChild? row12266Orientation.signs box12266_2_gram43_run0 0 0 3 4 (86682027774670) true = box12266_2_gram43_right := by decide +kernel

private def box12266_2_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_2_gram43_left.bind (run row12266Orientation.signs 24 0xa372a742a34274324231a7213240a1402130429672639243a0424231324021402130421042969276a394726340313240))).map Grid.toRows)
private def box12266_2_gram44_run0 : Option (Grid 12) := box12266_2_gram44_run0Rows.map Grid.ofRows
private theorem box12266_2_gram44_run0_eq : (box12266_2_gram43_left.bind (run row12266Orientation.signs 24 0xa372a742a34274324231a7213240a1402130429672639243a0424231324021402130421042969276a394726340313240)) = box12266_2_gram44_run0 := by decide +kernel

private theorem box12266_2_gram44_run : box12266_2_gram43_left.bind (run row12266Orientation.signs 24 0xa372a742a34274324231a7213240a1402130429672639243a0424231324021402130421042969276a394726340313240) = box12266_2_gram44_run0 :=
  box12266_2_gram44_run0_eq

def box12266_2_gram44 : Tree 12 := .close 24 0xa372a742a34274324231a7213240a1402130429672639243a0424231324021402130421042969276a394726340313240
private theorem box12266_2_gram44_checked : box12266_2_gram44.checkToFrom row12266Orientation.signs (fun _ => false) box12266_2_gram43_left = true :=
  Tree.checkToFrom_close_eq box12266_2_gram44_run (by decide +kernel)

private def box12266_2_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_2_gram43_right.bind (run row12266Orientation.signs 21 0xa2737263a342a7324231a7213240a1402130431042969276a3947263a042423140313240431042104031))).map Grid.toRows)
private def box12266_2_gram45_run0 : Option (Grid 12) := box12266_2_gram45_run0Rows.map Grid.ofRows
private theorem box12266_2_gram45_run0_eq : (box12266_2_gram43_right.bind (run row12266Orientation.signs 21 0xa2737263a342a7324231a7213240a1402130431042969276a3947263a042423140313240431042104031)) = box12266_2_gram45_run0 := by decide +kernel

private theorem box12266_2_gram45_run : box12266_2_gram43_right.bind (run row12266Orientation.signs 21 0xa2737263a342a7324231a7213240a1402130431042969276a3947263a042423140313240431042104031) = box12266_2_gram45_run0 :=
  box12266_2_gram45_run0_eq

def box12266_2_gram45 : Tree 12 := .close 21 0xa2737263a342a7324231a7213240a1402130431042969276a3947263a042423140313240431042104031
private theorem box12266_2_gram45_checked : box12266_2_gram45.checkToFrom row12266Orientation.signs (fun _ => false) box12266_2_gram43_right = true :=
  Tree.checkToFrom_close_eq box12266_2_gram45_run (by decide +kernel)

def box12266_2_gram43 : Tree 12 := .split 3 0x74964296a964 3 4 (86682027774670) box12266_2_gram44 box12266_2_gram45
private theorem box12266_2_gram43_checked : box12266_2_gram43.checkToFrom row12266Orientation.signs (fun _ => false) box12266_2_gram41_right = true :=
  Tree.checkToFrom_split_eq box12266_2_gram43_run box12266_2_gram43_left_eq box12266_2_gram43_right_eq box12266_2_gram44_checked box12266_2_gram45_checked

def box12266_2_gram41 : Tree 12 := .split 3 0x927672637063 4 6 (-157610525625456) box12266_2_gram42 box12266_2_gram43
private theorem box12266_2_gram41_checked : box12266_2_gram41.checkToFrom row12266Orientation.signs (fun _ => false) box12266_2_gram40_left = true :=
  Tree.checkToFrom_split_eq box12266_2_gram41_run box12266_2_gram41_left_eq box12266_2_gram41_right_eq box12266_2_gram42_checked box12266_2_gram43_checked

private def box12266_2_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_2_gram40_right.bind (run row12266Orientation.signs 6 0x432042969271213032769143))).map Grid.toRows)
private def box12266_2_gram46_run0 : Option (Grid 12) := box12266_2_gram46_run0Rows.map Grid.ofRows
private theorem box12266_2_gram46_run0_eq : (box12266_2_gram40_right.bind (run row12266Orientation.signs 6 0x432042969271213032769143)) = box12266_2_gram46_run0 := by decide +kernel

private theorem box12266_2_gram46_run : box12266_2_gram40_right.bind (run row12266Orientation.signs 6 0x432042969271213032769143) = box12266_2_gram46_run0 :=
  box12266_2_gram46_run0_eq

def box12266_2_gram46 : Tree 12 := .close 6 0x432042969271213032769143
private theorem box12266_2_gram46_checked : box12266_2_gram46.checkToFrom row12266Orientation.signs (fun _ => false) box12266_2_gram40_right = true :=
  Tree.checkToFrom_close_eq box12266_2_gram46_run (by decide +kernel)

def box12266_2_gram40 : Tree 12 := .split 2 0x42104031 3 6 (157610525625455) box12266_2_gram41 box12266_2_gram46
private theorem box12266_2_gram40_checked : box12266_2_gram40.checkToFrom row12266Orientation.signs (fun _ => false) box12266_2_gram32_right = true :=
  Tree.checkToFrom_split_eq box12266_2_gram40_run box12266_2_gram40_left_eq box12266_2_gram40_right_eq box12266_2_gram41_checked box12266_2_gram46_checked

def box12266_2_gram32 : Tree 12 := .split 0 0x0 3 4 (63039195157742) box12266_2_gram33 box12266_2_gram40
private theorem box12266_2_gram32_checked : box12266_2_gram32.checkToFrom row12266Orientation.signs (fun _ => false) box12266_2_gram31_left = true :=
  Tree.checkToFrom_split_eq box12266_2_gram32_run box12266_2_gram32_left_eq box12266_2_gram32_right_eq box12266_2_gram33_checked box12266_2_gram40_checked

private def box12266_2_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_2_gram31_right.bind (run row12266Orientation.signs 4 0x42a6749691a4a964))).map Grid.toRows)
private def box12266_2_gram47_run0 : Option (Grid 12) := box12266_2_gram47_run0Rows.map Grid.ofRows
private theorem box12266_2_gram47_run0_eq : (box12266_2_gram31_right.bind (run row12266Orientation.signs 4 0x42a6749691a4a964)) = box12266_2_gram47_run0 := by decide +kernel

private theorem box12266_2_gram47_run : box12266_2_gram31_right.bind (run row12266Orientation.signs 4 0x42a6749691a4a964) = box12266_2_gram47_run0 :=
  box12266_2_gram47_run0_eq

private def box12266_2_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_2_gram47_run0 0 0 3 4 (63039195157742) false).map Grid.toRows)
private def box12266_2_gram47_left : Option (Grid 12) := box12266_2_gram47_leftRows.map Grid.ofRows
private theorem box12266_2_gram47_left_eq : splitChild? row12266Orientation.signs box12266_2_gram47_run0 0 0 3 4 (63039195157742) false = box12266_2_gram47_left := by decide +kernel

private def box12266_2_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_2_gram47_run0 0 0 3 4 (63039195157742) true).map Grid.toRows)
private def box12266_2_gram47_right : Option (Grid 12) := box12266_2_gram47_rightRows.map Grid.ofRows
private theorem box12266_2_gram47_right_eq : splitChild? row12266Orientation.signs box12266_2_gram47_run0 0 0 3 4 (63039195157742) true = box12266_2_gram47_right := by decide +kernel

private def box12266_2_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_2_gram47_left.bind (run row12266Orientation.signs 10 0x94a3a943439193a4a3949341a376a79491747431))).map Grid.toRows)
private def box12266_2_gram48_run0 : Option (Grid 12) := box12266_2_gram48_run0Rows.map Grid.ofRows
private theorem box12266_2_gram48_run0_eq : (box12266_2_gram47_left.bind (run row12266Orientation.signs 10 0x94a3a943439193a4a3949341a376a79491747431)) = box12266_2_gram48_run0 := by decide +kernel

private theorem box12266_2_gram48_run : box12266_2_gram47_left.bind (run row12266Orientation.signs 10 0x94a3a943439193a4a3949341a376a79491747431) = box12266_2_gram48_run0 :=
  box12266_2_gram48_run0_eq

def box12266_2_gram48 : Tree 12 := .close 10 0x94a3a943439193a4a3949341a376a79491747431
private theorem box12266_2_gram48_checked : box12266_2_gram48.checkToFrom row12266Orientation.signs (fun _ => false) box12266_2_gram47_left = true :=
  Tree.checkToFrom_close_eq box12266_2_gram48_run (by decide +kernel)

private def box12266_2_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_2_gram47_right.bind (run row12266Orientation.signs 7 0x32404210213032404210a3944031))).map Grid.toRows)
private def box12266_2_gram49_run0 : Option (Grid 12) := box12266_2_gram49_run0Rows.map Grid.ofRows
private theorem box12266_2_gram49_run0_eq : (box12266_2_gram47_right.bind (run row12266Orientation.signs 7 0x32404210213032404210a3944031)) = box12266_2_gram49_run0 := by decide +kernel

private theorem box12266_2_gram49_run : box12266_2_gram47_right.bind (run row12266Orientation.signs 7 0x32404210213032404210a3944031) = box12266_2_gram49_run0 :=
  box12266_2_gram49_run0_eq

private def box12266_2_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_2_gram49_run0 0 0 3 6 (157610525625455) false).map Grid.toRows)
private def box12266_2_gram49_left : Option (Grid 12) := box12266_2_gram49_leftRows.map Grid.ofRows
private theorem box12266_2_gram49_left_eq : splitChild? row12266Orientation.signs box12266_2_gram49_run0 0 0 3 6 (157610525625455) false = box12266_2_gram49_left := by decide +kernel

private def box12266_2_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_2_gram49_run0 0 0 3 6 (157610525625455) true).map Grid.toRows)
private def box12266_2_gram49_right : Option (Grid 12) := box12266_2_gram49_rightRows.map Grid.ofRows
private theorem box12266_2_gram49_right_eq : splitChild? row12266Orientation.signs box12266_2_gram49_run0 0 0 3 6 (157610525625455) true = box12266_2_gram49_right := by decide +kernel

private def box12266_2_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_2_gram49_left.bind (run row12266Orientation.signs 26 0x706464a3604343a2a342704274326032427142312130742032102197a376927691a47263a172a73232404210a376726370632130))).map Grid.toRows)
private def box12266_2_gram50_run0 : Option (Grid 12) := box12266_2_gram50_run0Rows.map Grid.ofRows
private theorem box12266_2_gram50_run0_eq : (box12266_2_gram49_left.bind (run row12266Orientation.signs 26 0x706464a3604343a2a342704274326032427142312130742032102197a376927691a47263a172a73232404210a376726370632130)) = box12266_2_gram50_run0 := by decide +kernel

private theorem box12266_2_gram50_run : box12266_2_gram49_left.bind (run row12266Orientation.signs 26 0x706464a3604343a2a342704274326032427142312130742032102197a376927691a47263a172a73232404210a376726370632130) = box12266_2_gram50_run0 :=
  box12266_2_gram50_run0_eq

def box12266_2_gram50 : Tree 12 := .close 26 0x706464a3604343a2a342704274326032427142312130742032102197a376927691a47263a172a73232404210a376726370632130
private theorem box12266_2_gram50_checked : box12266_2_gram50.checkToFrom row12266Orientation.signs (fun _ => false) box12266_2_gram49_left = true :=
  Tree.checkToFrom_close_eq box12266_2_gram50_run (by decide +kernel)

private def box12266_2_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_2_gram49_right.bind (run row12266Orientation.signs 2 0x43203276))).map Grid.toRows)
private def box12266_2_gram51_run0 : Option (Grid 12) := box12266_2_gram51_run0Rows.map Grid.ofRows
private theorem box12266_2_gram51_run0_eq : (box12266_2_gram49_right.bind (run row12266Orientation.signs 2 0x43203276)) = box12266_2_gram51_run0 := by decide +kernel

private theorem box12266_2_gram51_run : box12266_2_gram49_right.bind (run row12266Orientation.signs 2 0x43203276) = box12266_2_gram51_run0 :=
  box12266_2_gram51_run0_eq

def box12266_2_gram51 : Tree 12 := .close 2 0x43203276
private theorem box12266_2_gram51_checked : box12266_2_gram51.checkToFrom row12266Orientation.signs (fun _ => false) box12266_2_gram49_right = true :=
  Tree.checkToFrom_close_eq box12266_2_gram51_run (by decide +kernel)

def box12266_2_gram49 : Tree 12 := .split 7 0x32404210213032404210a3944031 3 6 (157610525625455) box12266_2_gram50 box12266_2_gram51
private theorem box12266_2_gram49_checked : box12266_2_gram49.checkToFrom row12266Orientation.signs (fun _ => false) box12266_2_gram47_right = true :=
  Tree.checkToFrom_split_eq box12266_2_gram49_run box12266_2_gram49_left_eq box12266_2_gram49_right_eq box12266_2_gram50_checked box12266_2_gram51_checked

def box12266_2_gram47 : Tree 12 := .split 4 0x42a6749691a4a964 3 4 (63039195157742) box12266_2_gram48 box12266_2_gram49
private theorem box12266_2_gram47_checked : box12266_2_gram47.checkToFrom row12266Orientation.signs (fun _ => false) box12266_2_gram31_right = true :=
  Tree.checkToFrom_split_eq box12266_2_gram47_run box12266_2_gram47_left_eq box12266_2_gram47_right_eq box12266_2_gram48_checked box12266_2_gram49_checked

def box12266_2_gram31 : Tree 12 := .split 1 0x9376 4 6 (-110324860391599) box12266_2_gram32 box12266_2_gram47
private theorem box12266_2_gram31_checked : box12266_2_gram31.checkToFrom row12266Orientation.signs (fun _ => false) box12266_2_gram1_right = true :=
  Tree.checkToFrom_split_eq box12266_2_gram31_run box12266_2_gram31_left_eq box12266_2_gram31_right_eq box12266_2_gram32_checked box12266_2_gram47_checked

def box12266_2_gram1 : Tree 12 := .split 1 0x7431 3 6 (110324860391599) box12266_2_gram2 box12266_2_gram31
private theorem box12266_2_gram1_checked : box12266_2_gram1.checkToFrom row12266Orientation.signs (fun _ => false) box12266_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box12266_2_gram1_run box12266_2_gram1_left_eq box12266_2_gram1_right_eq box12266_2_gram2_checked box12266_2_gram31_checked

private def box12266_2_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_2_gram0_right.bind (run row12266Orientation.signs 1 0x3041))).map Grid.toRows)
private def box12266_2_gram52_run0 : Option (Grid 12) := box12266_2_gram52_run0Rows.map Grid.ofRows
private theorem box12266_2_gram52_run0_eq : (box12266_2_gram0_right.bind (run row12266Orientation.signs 1 0x3041)) = box12266_2_gram52_run0 := by decide +kernel

private theorem box12266_2_gram52_run : box12266_2_gram0_right.bind (run row12266Orientation.signs 1 0x3041) = box12266_2_gram52_run0 :=
  box12266_2_gram52_run0_eq

def box12266_2_gram52 : Tree 12 := .close 1 0x3041
private theorem box12266_2_gram52_checked : box12266_2_gram52.checkToFrom row12266Orientation.signs (fun _ => false) box12266_2_gram0_right = true :=
  Tree.checkToFrom_close_eq box12266_2_gram52_run (by decide +kernel)

def box12266_2_gram0 : Tree 12 := .split 7 0x321021303210213032102130a7b2 3 4 (110324860391599) box12266_2_gram1 box12266_2_gram52
private theorem box12266_2_gram0_checked : box12266_2_gram0.checkToFrom row12266Orientation.signs (fun _ => false) box12266_2_start = true :=
  Tree.checkToFrom_split_eq box12266_2_gram0_run box12266_2_gram0_left_eq box12266_2_gram0_right_eq box12266_2_gram1_checked box12266_2_gram52_checked

def box12266_2 : CoherenceTree 12 := .box box12266_2_gram0

theorem box12266_2_checked : box12266_2.withAngles row12266Pattern row12266Orientation.signs row12266Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12266Pattern) (s := row12266Orientation.signs) (cuts := row12266Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box12266_2_gram0)
    box12266_2_start_eq box12266_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
