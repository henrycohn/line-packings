module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12266Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12266Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12266 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12266_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12266Pattern row12266Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box12266_8_start : Option (Grid 12) := box12266_8_startRows.map Grid.ofRows
private theorem box12266_8_start_eq : (some (angleStart row12266Pattern row12266Cuts (206743370393976, 207112806300908))) = box12266_8_start := by decide +kernel

private def box12266_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_8_start.bind (run row12266Orientation.signs 9 0x3210213032102130321021303210a7b22130))).map Grid.toRows)
private def box12266_8_gram0_run0 : Option (Grid 12) := box12266_8_gram0_run0Rows.map Grid.ofRows
private theorem box12266_8_gram0_run0_eq : (box12266_8_start.bind (run row12266Orientation.signs 9 0x3210213032102130321021303210a7b22130)) = box12266_8_gram0_run0 := by decide +kernel

private theorem box12266_8_gram0_run : box12266_8_start.bind (run row12266Orientation.signs 9 0x3210213032102130321021303210a7b22130) = box12266_8_gram0_run0 :=
  box12266_8_gram0_run0_eq

private def box12266_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_8_gram0_run0 0 0 3 4 (114671920349500) false).map Grid.toRows)
private def box12266_8_gram0_left : Option (Grid 12) := box12266_8_gram0_leftRows.map Grid.ofRows
private theorem box12266_8_gram0_left_eq : splitChild? row12266Orientation.signs box12266_8_gram0_run0 0 0 3 4 (114671920349500) false = box12266_8_gram0_left := by decide +kernel

private def box12266_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_8_gram0_run0 0 0 3 4 (114671920349500) true).map Grid.toRows)
private def box12266_8_gram0_right : Option (Grid 12) := box12266_8_gram0_rightRows.map Grid.ofRows
private theorem box12266_8_gram0_right_eq : splitChild? row12266Orientation.signs box12266_8_gram0_run0 0 0 3 4 (114671920349500) true = box12266_8_gram0_right := by decide +kernel

private theorem box12266_8_gram1_run : box12266_8_gram0_left.bind (run row12266Orientation.signs 0 0x0) = box12266_8_gram0_left :=
  run_from_zero row12266Orientation.signs 0 box12266_8_gram0_left

private def box12266_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_8_gram0_left 0 0 3 6 (114671920349500) false).map Grid.toRows)
private def box12266_8_gram1_left : Option (Grid 12) := box12266_8_gram1_leftRows.map Grid.ofRows
private theorem box12266_8_gram1_left_eq : splitChild? row12266Orientation.signs box12266_8_gram0_left 0 0 3 6 (114671920349500) false = box12266_8_gram1_left := by decide +kernel

private def box12266_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_8_gram0_left 0 0 3 6 (114671920349500) true).map Grid.toRows)
private def box12266_8_gram1_right : Option (Grid 12) := box12266_8_gram1_rightRows.map Grid.ofRows
private theorem box12266_8_gram1_right_eq : splitChild? row12266Orientation.signs box12266_8_gram0_left 0 0 3 6 (114671920349500) true = box12266_8_gram1_right := by decide +kernel

private theorem box12266_8_gram2_run : box12266_8_gram1_left.bind (run row12266Orientation.signs 0 0x0) = box12266_8_gram1_left :=
  run_from_zero row12266Orientation.signs 0 box12266_8_gram1_left

private def box12266_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_8_gram1_left 0 0 4 6 (-114671920349500) false).map Grid.toRows)
private def box12266_8_gram2_left : Option (Grid 12) := box12266_8_gram2_leftRows.map Grid.ofRows
private theorem box12266_8_gram2_left_eq : splitChild? row12266Orientation.signs box12266_8_gram1_left 0 0 4 6 (-114671920349500) false = box12266_8_gram2_left := by decide +kernel

private def box12266_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_8_gram1_left 0 0 4 6 (-114671920349500) true).map Grid.toRows)
private def box12266_8_gram2_right : Option (Grid 12) := box12266_8_gram2_rightRows.map Grid.ofRows
private theorem box12266_8_gram2_right_eq : splitChild? row12266Orientation.signs box12266_8_gram1_left 0 0 4 6 (-114671920349500) true = box12266_8_gram2_right := by decide +kernel

private theorem box12266_8_gram3_run : box12266_8_gram2_left.bind (run row12266Orientation.signs 0 0x0) = box12266_8_gram2_left :=
  run_from_zero row12266Orientation.signs 0 box12266_8_gram2_left

private def box12266_8_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_8_gram2_left 0 0 3 4 (68451477373796) false).map Grid.toRows)
private def box12266_8_gram3_left : Option (Grid 12) := box12266_8_gram3_leftRows.map Grid.ofRows
private theorem box12266_8_gram3_left_eq : splitChild? row12266Orientation.signs box12266_8_gram2_left 0 0 3 4 (68451477373796) false = box12266_8_gram3_left := by decide +kernel

private def box12266_8_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_8_gram2_left 0 0 3 4 (68451477373796) true).map Grid.toRows)
private def box12266_8_gram3_right : Option (Grid 12) := box12266_8_gram3_rightRows.map Grid.ofRows
private theorem box12266_8_gram3_right_eq : splitChild? row12266Orientation.signs box12266_8_gram2_left 0 0 3 4 (68451477373796) true = box12266_8_gram3_right := by decide +kernel

private def box12266_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_8_gram3_left.bind (run row12266Orientation.signs 2 0x74314031))).map Grid.toRows)
private def box12266_8_gram4_run0 : Option (Grid 12) := box12266_8_gram4_run0Rows.map Grid.ofRows
private theorem box12266_8_gram4_run0_eq : (box12266_8_gram3_left.bind (run row12266Orientation.signs 2 0x74314031)) = box12266_8_gram4_run0 := by decide +kernel

private theorem box12266_8_gram4_run : box12266_8_gram3_left.bind (run row12266Orientation.signs 2 0x74314031) = box12266_8_gram4_run0 :=
  box12266_8_gram4_run0_eq

private def box12266_8_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_8_gram4_run0 0 0 3 6 (68451477373796) false).map Grid.toRows)
private def box12266_8_gram4_left : Option (Grid 12) := box12266_8_gram4_leftRows.map Grid.ofRows
private theorem box12266_8_gram4_left_eq : splitChild? row12266Orientation.signs box12266_8_gram4_run0 0 0 3 6 (68451477373796) false = box12266_8_gram4_left := by decide +kernel

private def box12266_8_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_8_gram4_run0 0 0 3 6 (68451477373796) true).map Grid.toRows)
private def box12266_8_gram4_right : Option (Grid 12) := box12266_8_gram4_rightRows.map Grid.ofRows
private theorem box12266_8_gram4_right_eq : splitChild? row12266Orientation.signs box12266_8_gram4_run0 0 0 3 6 (68451477373796) true = box12266_8_gram4_right := by decide +kernel

private def box12266_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_8_gram4_left.bind (run row12266Orientation.signs 1 0xa376))).map Grid.toRows)
private def box12266_8_gram5_run0 : Option (Grid 12) := box12266_8_gram5_run0Rows.map Grid.ofRows
private theorem box12266_8_gram5_run0_eq : (box12266_8_gram4_left.bind (run row12266Orientation.signs 1 0xa376)) = box12266_8_gram5_run0 := by decide +kernel

private theorem box12266_8_gram5_run : box12266_8_gram4_left.bind (run row12266Orientation.signs 1 0xa376) = box12266_8_gram5_run0 :=
  box12266_8_gram5_run0_eq

private def box12266_8_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_8_gram5_run0 0 0 4 6 (-160892363325204) false).map Grid.toRows)
private def box12266_8_gram5_left : Option (Grid 12) := box12266_8_gram5_leftRows.map Grid.ofRows
private theorem box12266_8_gram5_left_eq : splitChild? row12266Orientation.signs box12266_8_gram5_run0 0 0 4 6 (-160892363325204) false = box12266_8_gram5_left := by decide +kernel

private def box12266_8_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_8_gram5_run0 0 0 4 6 (-160892363325204) true).map Grid.toRows)
private def box12266_8_gram5_right : Option (Grid 12) := box12266_8_gram5_rightRows.map Grid.ofRows
private theorem box12266_8_gram5_right_eq : splitChild? row12266Orientation.signs box12266_8_gram5_run0 0 0 4 6 (-160892363325204) true = box12266_8_gram5_right := by decide +kernel

private def box12266_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_8_gram5_left.bind (run row12266Orientation.signs 3 0x74a6a796a964))).map Grid.toRows)
private def box12266_8_gram6_run0 : Option (Grid 12) := box12266_8_gram6_run0Rows.map Grid.ofRows
private theorem box12266_8_gram6_run0_eq : (box12266_8_gram5_left.bind (run row12266Orientation.signs 3 0x74a6a796a964)) = box12266_8_gram6_run0 := by decide +kernel

private theorem box12266_8_gram6_run : box12266_8_gram5_left.bind (run row12266Orientation.signs 3 0x74a6a796a964) = box12266_8_gram6_run0 :=
  box12266_8_gram6_run0_eq

private def box12266_8_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_8_gram6_run0 0 0 3 4 (45341255885944) false).map Grid.toRows)
private def box12266_8_gram6_left : Option (Grid 12) := box12266_8_gram6_leftRows.map Grid.ofRows
private theorem box12266_8_gram6_left_eq : splitChild? row12266Orientation.signs box12266_8_gram6_run0 0 0 3 4 (45341255885944) false = box12266_8_gram6_left := by decide +kernel

private def box12266_8_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_8_gram6_run0 0 0 3 4 (45341255885944) true).map Grid.toRows)
private def box12266_8_gram6_right : Option (Grid 12) := box12266_8_gram6_rightRows.map Grid.ofRows
private theorem box12266_8_gram6_right_eq : splitChild? row12266Orientation.signs box12266_8_gram6_run0 0 0 3 4 (45341255885944) true = box12266_8_gram6_right := by decide +kernel

private def box12266_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_8_gram6_left.bind (run row12266Orientation.signs 5 0x43a6a37663a4a3949364))).map Grid.toRows)
private def box12266_8_gram7_run0 : Option (Grid 12) := box12266_8_gram7_run0Rows.map Grid.ofRows
private theorem box12266_8_gram7_run0_eq : (box12266_8_gram6_left.bind (run row12266Orientation.signs 5 0x43a6a37663a4a3949364)) = box12266_8_gram7_run0 := by decide +kernel

private theorem box12266_8_gram7_run : box12266_8_gram6_left.bind (run row12266Orientation.signs 5 0x43a6a37663a4a3949364) = box12266_8_gram7_run0 :=
  box12266_8_gram7_run0_eq

def box12266_8_gram7 : Tree 12 := .close 5 0x43a6a37663a4a3949364
private theorem box12266_8_gram7_checked : box12266_8_gram7.checkToFrom row12266Orientation.signs (fun _ => false) box12266_8_gram6_left = true :=
  Tree.checkToFrom_close_eq box12266_8_gram7_run (by decide +kernel)

private def box12266_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_8_gram6_right.bind (run row12266Orientation.signs 8 0x704374a6a796a9747430706360434031))).map Grid.toRows)
private def box12266_8_gram8_run0 : Option (Grid 12) := box12266_8_gram8_run0Rows.map Grid.ofRows
private theorem box12266_8_gram8_run0_eq : (box12266_8_gram6_right.bind (run row12266Orientation.signs 8 0x704374a6a796a9747430706360434031)) = box12266_8_gram8_run0 := by decide +kernel

private theorem box12266_8_gram8_run : box12266_8_gram6_right.bind (run row12266Orientation.signs 8 0x704374a6a796a9747430706360434031) = box12266_8_gram8_run0 :=
  box12266_8_gram8_run0_eq

def box12266_8_gram8 : Tree 12 := .close 8 0x704374a6a796a9747430706360434031
private theorem box12266_8_gram8_checked : box12266_8_gram8.checkToFrom row12266Orientation.signs (fun _ => false) box12266_8_gram6_right = true :=
  Tree.checkToFrom_close_eq box12266_8_gram8_run (by decide +kernel)

def box12266_8_gram6 : Tree 12 := .split 3 0x74a6a796a964 3 4 (45341255885944) box12266_8_gram7 box12266_8_gram8
private theorem box12266_8_gram6_checked : box12266_8_gram6.checkToFrom row12266Orientation.signs (fun _ => false) box12266_8_gram5_left = true :=
  Tree.checkToFrom_split_eq box12266_8_gram6_run box12266_8_gram6_left_eq box12266_8_gram6_right_eq box12266_8_gram7_checked box12266_8_gram8_checked

private def box12266_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_8_gram5_right.bind (run row12266Orientation.signs 14 0x319493749174743074a6a794407374a6a794743074a6a96470636043))).map Grid.toRows)
private def box12266_8_gram9_run0 : Option (Grid 12) := box12266_8_gram9_run0Rows.map Grid.ofRows
private theorem box12266_8_gram9_run0_eq : (box12266_8_gram5_right.bind (run row12266Orientation.signs 14 0x319493749174743074a6a794407374a6a794743074a6a96470636043)) = box12266_8_gram9_run0 := by decide +kernel

private theorem box12266_8_gram9_run : box12266_8_gram5_right.bind (run row12266Orientation.signs 14 0x319493749174743074a6a794407374a6a794743074a6a96470636043) = box12266_8_gram9_run0 :=
  box12266_8_gram9_run0_eq

def box12266_8_gram9 : Tree 12 := .close 14 0x319493749174743074a6a794407374a6a794743074a6a96470636043
private theorem box12266_8_gram9_checked : box12266_8_gram9.checkToFrom row12266Orientation.signs (fun _ => false) box12266_8_gram5_right = true :=
  Tree.checkToFrom_close_eq box12266_8_gram9_run (by decide +kernel)

def box12266_8_gram5 : Tree 12 := .split 1 0xa376 4 6 (-160892363325204) box12266_8_gram6 box12266_8_gram9
private theorem box12266_8_gram5_checked : box12266_8_gram5.checkToFrom row12266Orientation.signs (fun _ => false) box12266_8_gram4_left = true :=
  Tree.checkToFrom_split_eq box12266_8_gram5_run box12266_8_gram5_left_eq box12266_8_gram5_right_eq box12266_8_gram6_checked box12266_8_gram9_checked

private def box12266_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_8_gram4_right.bind (run row12266Orientation.signs 2 0xa3769376))).map Grid.toRows)
private def box12266_8_gram10_run0 : Option (Grid 12) := box12266_8_gram10_run0Rows.map Grid.ofRows
private theorem box12266_8_gram10_run0_eq : (box12266_8_gram4_right.bind (run row12266Orientation.signs 2 0xa3769376)) = box12266_8_gram10_run0 := by decide +kernel

private theorem box12266_8_gram10_run : box12266_8_gram4_right.bind (run row12266Orientation.signs 2 0xa3769376) = box12266_8_gram10_run0 :=
  box12266_8_gram10_run0_eq

private def box12266_8_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_8_gram10_run0 0 0 4 6 (-160892363325204) false).map Grid.toRows)
private def box12266_8_gram10_left : Option (Grid 12) := box12266_8_gram10_leftRows.map Grid.ofRows
private theorem box12266_8_gram10_left_eq : splitChild? row12266Orientation.signs box12266_8_gram10_run0 0 0 4 6 (-160892363325204) false = box12266_8_gram10_left := by decide +kernel

private def box12266_8_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_8_gram10_run0 0 0 4 6 (-160892363325204) true).map Grid.toRows)
private def box12266_8_gram10_right : Option (Grid 12) := box12266_8_gram10_rightRows.map Grid.ofRows
private theorem box12266_8_gram10_right_eq : splitChild? row12266Orientation.signs box12266_8_gram10_run0 0 0 4 6 (-160892363325204) true = box12266_8_gram10_right := by decide +kernel

private def box12266_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_8_gram10_left.bind (run row12266Orientation.signs 13 0x21303210213032a4a39493a64296a37674a692a642a6a796a964))).map Grid.toRows)
private def box12266_8_gram11_run0 : Option (Grid 12) := box12266_8_gram11_run0Rows.map Grid.ofRows
private theorem box12266_8_gram11_run0_eq : (box12266_8_gram10_left.bind (run row12266Orientation.signs 13 0x21303210213032a4a39493a64296a37674a692a642a6a796a964)) = box12266_8_gram11_run0 := by decide +kernel

private theorem box12266_8_gram11_run : box12266_8_gram10_left.bind (run row12266Orientation.signs 13 0x21303210213032a4a39493a64296a37674a692a642a6a796a964) = box12266_8_gram11_run0 :=
  box12266_8_gram11_run0_eq

private def box12266_8_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_8_gram11_run0 0 0 3 4 (45341255885944) false).map Grid.toRows)
private def box12266_8_gram11_left : Option (Grid 12) := box12266_8_gram11_leftRows.map Grid.ofRows
private theorem box12266_8_gram11_left_eq : splitChild? row12266Orientation.signs box12266_8_gram11_run0 0 0 3 4 (45341255885944) false = box12266_8_gram11_left := by decide +kernel

private def box12266_8_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_8_gram11_run0 0 0 3 4 (45341255885944) true).map Grid.toRows)
private def box12266_8_gram11_right : Option (Grid 12) := box12266_8_gram11_rightRows.map Grid.ofRows
private theorem box12266_8_gram11_right_eq : splitChild? row12266Orientation.signs box12266_8_gram11_run0 0 0 3 4 (45341255885944) true = box12266_8_gram11_right := by decide +kernel

private def box12266_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_8_gram11_left.bind (run row12266Orientation.signs 6 0x43a6a37663a4a39493747431))).map Grid.toRows)
private def box12266_8_gram12_run0 : Option (Grid 12) := box12266_8_gram12_run0Rows.map Grid.ofRows
private theorem box12266_8_gram12_run0_eq : (box12266_8_gram11_left.bind (run row12266Orientation.signs 6 0x43a6a37663a4a39493747431)) = box12266_8_gram12_run0 := by decide +kernel

private theorem box12266_8_gram12_run : box12266_8_gram11_left.bind (run row12266Orientation.signs 6 0x43a6a37663a4a39493747431) = box12266_8_gram12_run0 :=
  box12266_8_gram12_run0_eq

def box12266_8_gram12 : Tree 12 := .close 6 0x43a6a37663a4a39493747431
private theorem box12266_8_gram12_checked : box12266_8_gram12.checkToFrom row12266Orientation.signs (fun _ => false) box12266_8_gram11_left = true :=
  Tree.checkToFrom_close_eq box12266_8_gram12_run (by decide +kernel)

private def box12266_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_8_gram11_right.bind (run row12266Orientation.signs 11 0x327663a472a3a243a342324042304210403121303210))).map Grid.toRows)
private def box12266_8_gram13_run0 : Option (Grid 12) := box12266_8_gram13_run0Rows.map Grid.ofRows
private theorem box12266_8_gram13_run0_eq : (box12266_8_gram11_right.bind (run row12266Orientation.signs 11 0x327663a472a3a243a342324042304210403121303210)) = box12266_8_gram13_run0 := by decide +kernel

private theorem box12266_8_gram13_run : box12266_8_gram11_right.bind (run row12266Orientation.signs 11 0x327663a472a3a243a342324042304210403121303210) = box12266_8_gram13_run0 :=
  box12266_8_gram13_run0_eq

def box12266_8_gram13 : Tree 12 := .close 11 0x327663a472a3a243a342324042304210403121303210
private theorem box12266_8_gram13_checked : box12266_8_gram13.checkToFrom row12266Orientation.signs (fun _ => false) box12266_8_gram11_right = true :=
  Tree.checkToFrom_close_eq box12266_8_gram13_run (by decide +kernel)

def box12266_8_gram11 : Tree 12 := .split 13 0x21303210213032a4a39493a64296a37674a692a642a6a796a964 3 4 (45341255885944) box12266_8_gram12 box12266_8_gram13
private theorem box12266_8_gram11_checked : box12266_8_gram11.checkToFrom row12266Orientation.signs (fun _ => false) box12266_8_gram10_left = true :=
  Tree.checkToFrom_split_eq box12266_8_gram11_run box12266_8_gram11_left_eq box12266_8_gram11_right_eq box12266_8_gram12_checked box12266_8_gram13_checked

private def box12266_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_8_gram10_right.bind (run row12266Orientation.signs 11 0x43a663a4a36443a6a376a794a39474a693a6a394a964))).map Grid.toRows)
private def box12266_8_gram14_run0 : Option (Grid 12) := box12266_8_gram14_run0Rows.map Grid.ofRows
private theorem box12266_8_gram14_run0_eq : (box12266_8_gram10_right.bind (run row12266Orientation.signs 11 0x43a663a4a36443a6a376a794a39474a693a6a394a964)) = box12266_8_gram14_run0 := by decide +kernel

private theorem box12266_8_gram14_run : box12266_8_gram10_right.bind (run row12266Orientation.signs 11 0x43a663a4a36443a6a376a794a39474a693a6a394a964) = box12266_8_gram14_run0 :=
  box12266_8_gram14_run0_eq

def box12266_8_gram14 : Tree 12 := .close 11 0x43a663a4a36443a6a376a794a39474a693a6a394a964
private theorem box12266_8_gram14_checked : box12266_8_gram14.checkToFrom row12266Orientation.signs (fun _ => false) box12266_8_gram10_right = true :=
  Tree.checkToFrom_close_eq box12266_8_gram14_run (by decide +kernel)

def box12266_8_gram10 : Tree 12 := .split 2 0xa3769376 4 6 (-160892363325204) box12266_8_gram11 box12266_8_gram14
private theorem box12266_8_gram10_checked : box12266_8_gram10.checkToFrom row12266Orientation.signs (fun _ => false) box12266_8_gram4_right = true :=
  Tree.checkToFrom_split_eq box12266_8_gram10_run box12266_8_gram10_left_eq box12266_8_gram10_right_eq box12266_8_gram11_checked box12266_8_gram14_checked

def box12266_8_gram4 : Tree 12 := .split 2 0x74314031 3 6 (68451477373796) box12266_8_gram5 box12266_8_gram10
private theorem box12266_8_gram4_checked : box12266_8_gram4.checkToFrom row12266Orientation.signs (fun _ => false) box12266_8_gram3_left = true :=
  Tree.checkToFrom_split_eq box12266_8_gram4_run box12266_8_gram4_left_eq box12266_8_gram4_right_eq box12266_8_gram5_checked box12266_8_gram10_checked

private def box12266_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_8_gram3_right.bind (run row12266Orientation.signs 1 0x4031))).map Grid.toRows)
private def box12266_8_gram15_run0 : Option (Grid 12) := box12266_8_gram15_run0Rows.map Grid.ofRows
private theorem box12266_8_gram15_run0_eq : (box12266_8_gram3_right.bind (run row12266Orientation.signs 1 0x4031)) = box12266_8_gram15_run0 := by decide +kernel

private theorem box12266_8_gram15_run : box12266_8_gram3_right.bind (run row12266Orientation.signs 1 0x4031) = box12266_8_gram15_run0 :=
  box12266_8_gram15_run0_eq

private def box12266_8_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_8_gram15_run0 0 0 3 6 (68451477373796) false).map Grid.toRows)
private def box12266_8_gram15_left : Option (Grid 12) := box12266_8_gram15_leftRows.map Grid.ofRows
private theorem box12266_8_gram15_left_eq : splitChild? row12266Orientation.signs box12266_8_gram15_run0 0 0 3 6 (68451477373796) false = box12266_8_gram15_left := by decide +kernel

private def box12266_8_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_8_gram15_run0 0 0 3 6 (68451477373796) true).map Grid.toRows)
private def box12266_8_gram15_right : Option (Grid 12) := box12266_8_gram15_rightRows.map Grid.ofRows
private theorem box12266_8_gram15_right_eq : splitChild? row12266Orientation.signs box12266_8_gram15_run0 0 0 3 6 (68451477373796) true = box12266_8_gram15_right := by decide +kernel

private theorem box12266_8_gram16_run : box12266_8_gram15_left.bind (run row12266Orientation.signs 0 0x0) = box12266_8_gram15_left :=
  run_from_zero row12266Orientation.signs 0 box12266_8_gram15_left

private def box12266_8_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_8_gram15_left 0 0 4 6 (-160892363325204) false).map Grid.toRows)
private def box12266_8_gram16_left : Option (Grid 12) := box12266_8_gram16_leftRows.map Grid.ofRows
private theorem box12266_8_gram16_left_eq : splitChild? row12266Orientation.signs box12266_8_gram15_left 0 0 4 6 (-160892363325204) false = box12266_8_gram16_left := by decide +kernel

private def box12266_8_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_8_gram15_left 0 0 4 6 (-160892363325204) true).map Grid.toRows)
private def box12266_8_gram16_right : Option (Grid 12) := box12266_8_gram16_rightRows.map Grid.ofRows
private theorem box12266_8_gram16_right_eq : splitChild? row12266Orientation.signs box12266_8_gram15_left 0 0 4 6 (-160892363325204) true = box12266_8_gram16_right := by decide +kernel

private def box12266_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_8_gram16_left.bind (run row12266Orientation.signs 8 0x21303240429674a692a642a6a796a964))).map Grid.toRows)
private def box12266_8_gram17_run0 : Option (Grid 12) := box12266_8_gram17_run0Rows.map Grid.ofRows
private theorem box12266_8_gram17_run0_eq : (box12266_8_gram16_left.bind (run row12266Orientation.signs 8 0x21303240429674a692a642a6a796a964)) = box12266_8_gram17_run0 := by decide +kernel

private theorem box12266_8_gram17_run : box12266_8_gram16_left.bind (run row12266Orientation.signs 8 0x21303240429674a692a642a6a796a964) = box12266_8_gram17_run0 :=
  box12266_8_gram17_run0_eq

private def box12266_8_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_8_gram17_run0 0 0 3 4 (91561698861648) false).map Grid.toRows)
private def box12266_8_gram17_left : Option (Grid 12) := box12266_8_gram17_leftRows.map Grid.ofRows
private theorem box12266_8_gram17_left_eq : splitChild? row12266Orientation.signs box12266_8_gram17_run0 0 0 3 4 (91561698861648) false = box12266_8_gram17_left := by decide +kernel

private def box12266_8_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_8_gram17_run0 0 0 3 4 (91561698861648) true).map Grid.toRows)
private def box12266_8_gram17_right : Option (Grid 12) := box12266_8_gram17_rightRows.map Grid.ofRows
private theorem box12266_8_gram17_right_eq : splitChild? row12266Orientation.signs box12266_8_gram17_run0 0 0 3 4 (91561698861648) true = box12266_8_gram17_right := by decide +kernel

private def box12266_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_8_gram17_left.bind (run row12266Orientation.signs 32 0x20737243704342313240213074a64263a74242313240213074a67263a7424231a7213240a1402130a07672634263a04260324231324074302130426370636043423140313240))).map Grid.toRows)
private def box12266_8_gram18_run0 : Option (Grid 12) := box12266_8_gram18_run0Rows.map Grid.ofRows
private theorem box12266_8_gram18_run0_eq : (box12266_8_gram17_left.bind (run row12266Orientation.signs 32 0x20737243704342313240213074a64263a74242313240213074a67263a7424231a7213240a1402130a07672634263a04260324231324074302130426370636043423140313240)) = box12266_8_gram18_run0 := by decide +kernel

private def box12266_8_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_8_gram18_run0.bind (run row12266Orientation.signs 3 0x207372437043))).map Grid.toRows)
private def box12266_8_gram18_run32 : Option (Grid 12) := box12266_8_gram18_run32Rows.map Grid.ofRows
private theorem box12266_8_gram18_run32_eq : (box12266_8_gram18_run0.bind (run row12266Orientation.signs 3 0x207372437043)) = box12266_8_gram18_run32 := by decide +kernel

private theorem box12266_8_gram18_run : box12266_8_gram17_left.bind (run row12266Orientation.signs 35 0x20737243704342313240213074a64263a74242313240213074a67263a7424231a7213240a1402130a07672634263a04260324231324074302130426370636043423140313240) = box12266_8_gram18_run32 :=
  run_from_eq row12266Orientation.signs 32 3 0x20737243704342313240213074a64263a74242313240213074a67263a7424231a7213240a1402130a07672634263a04260324231324074302130426370636043423140313240 box12266_8_gram18_run0_eq (box12266_8_gram18_run32_eq)

def box12266_8_gram18 : Tree 12 := .close 35 0x20737243704342313240213074a64263a74242313240213074a67263a7424231a7213240a1402130a07672634263a04260324231324074302130426370636043423140313240
private theorem box12266_8_gram18_checked : box12266_8_gram18.checkToFrom row12266Orientation.signs (fun _ => false) box12266_8_gram17_left = true :=
  Tree.checkToFrom_close_eq box12266_8_gram18_run (by decide +kernel)

private def box12266_8_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_8_gram17_right.bind (run row12266Orientation.signs 32 0x704343a2a372a742a342704272403240431074a642967094927472639062a74242314031324074302130431074a642969274726342637063604342314031a7213240a14074302130431074a6a076a04242314031a7213240a140214021304310a0767263426370636043a0426032423140313240431042314031))).map Grid.toRows)
private def box12266_8_gram19_run0 : Option (Grid 12) := box12266_8_gram19_run0Rows.map Grid.ofRows
private theorem box12266_8_gram19_run0_eq : (box12266_8_gram17_right.bind (run row12266Orientation.signs 32 0x704343a2a372a742a342704272403240431074a642967094927472639062a74242314031324074302130431074a642969274726342637063604342314031a7213240a14074302130431074a6a076a04242314031a7213240a140214021304310a0767263426370636043a0426032423140313240431042314031)) = box12266_8_gram19_run0 := by decide +kernel

private def box12266_8_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_8_gram19_run0.bind (run row12266Orientation.signs 29 0x704343a2a372a742a342704272403240431074a642967094927472639062a74242314031324074302130431074a6429692747263426370636043))).map Grid.toRows)
private def box12266_8_gram19_run32 : Option (Grid 12) := box12266_8_gram19_run32Rows.map Grid.ofRows
private theorem box12266_8_gram19_run32_eq : (box12266_8_gram19_run0.bind (run row12266Orientation.signs 29 0x704343a2a372a742a342704272403240431074a642967094927472639062a74242314031324074302130431074a6429692747263426370636043)) = box12266_8_gram19_run32 := by decide +kernel

private theorem box12266_8_gram19_run : box12266_8_gram17_right.bind (run row12266Orientation.signs 61 0x704343a2a372a742a342704272403240431074a642967094927472639062a74242314031324074302130431074a642969274726342637063604342314031a7213240a14074302130431074a6a076a04242314031a7213240a140214021304310a0767263426370636043a0426032423140313240431042314031) = box12266_8_gram19_run32 :=
  run_from_eq row12266Orientation.signs 32 29 0x704343a2a372a742a342704272403240431074a642967094927472639062a74242314031324074302130431074a642969274726342637063604342314031a7213240a14074302130431074a6a076a04242314031a7213240a140214021304310a0767263426370636043a0426032423140313240431042314031 box12266_8_gram19_run0_eq (box12266_8_gram19_run32_eq)

def box12266_8_gram19 : Tree 12 := .close 61 0x704343a2a372a742a342704272403240431074a642967094927472639062a74242314031324074302130431074a642969274726342637063604342314031a7213240a14074302130431074a6a076a04242314031a7213240a140214021304310a0767263426370636043a0426032423140313240431042314031
private theorem box12266_8_gram19_checked : box12266_8_gram19.checkToFrom row12266Orientation.signs (fun _ => false) box12266_8_gram17_right = true :=
  Tree.checkToFrom_close_eq box12266_8_gram19_run (by decide +kernel)

def box12266_8_gram17 : Tree 12 := .split 8 0x21303240429674a692a642a6a796a964 3 4 (91561698861648) box12266_8_gram18 box12266_8_gram19
private theorem box12266_8_gram17_checked : box12266_8_gram17.checkToFrom row12266Orientation.signs (fun _ => false) box12266_8_gram16_left = true :=
  Tree.checkToFrom_split_eq box12266_8_gram17_run box12266_8_gram17_left_eq box12266_8_gram17_right_eq box12266_8_gram18_checked box12266_8_gram19_checked

private def box12266_8_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_8_gram16_right.bind (run row12266Orientation.signs 9 0x6073704374a6a794743074a6a96470636043))).map Grid.toRows)
private def box12266_8_gram20_run0 : Option (Grid 12) := box12266_8_gram20_run0Rows.map Grid.ofRows
private theorem box12266_8_gram20_run0_eq : (box12266_8_gram16_right.bind (run row12266Orientation.signs 9 0x6073704374a6a794743074a6a96470636043)) = box12266_8_gram20_run0 := by decide +kernel

private theorem box12266_8_gram20_run : box12266_8_gram16_right.bind (run row12266Orientation.signs 9 0x6073704374a6a794743074a6a96470636043) = box12266_8_gram20_run0 :=
  box12266_8_gram20_run0_eq

def box12266_8_gram20 : Tree 12 := .close 9 0x6073704374a6a794743074a6a96470636043
private theorem box12266_8_gram20_checked : box12266_8_gram20.checkToFrom row12266Orientation.signs (fun _ => false) box12266_8_gram16_right = true :=
  Tree.checkToFrom_close_eq box12266_8_gram20_run (by decide +kernel)

def box12266_8_gram16 : Tree 12 := .split 0 0x0 4 6 (-160892363325204) box12266_8_gram17 box12266_8_gram20
private theorem box12266_8_gram16_checked : box12266_8_gram16.checkToFrom row12266Orientation.signs (fun _ => false) box12266_8_gram15_left = true :=
  Tree.checkToFrom_split_eq box12266_8_gram16_run box12266_8_gram16_left_eq box12266_8_gram16_right_eq box12266_8_gram17_checked box12266_8_gram20_checked

private def box12266_8_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_8_gram15_right.bind (run row12266Orientation.signs 1 0xa376))).map Grid.toRows)
private def box12266_8_gram21_run0 : Option (Grid 12) := box12266_8_gram21_run0Rows.map Grid.ofRows
private theorem box12266_8_gram21_run0_eq : (box12266_8_gram15_right.bind (run row12266Orientation.signs 1 0xa376)) = box12266_8_gram21_run0 := by decide +kernel

private theorem box12266_8_gram21_run : box12266_8_gram15_right.bind (run row12266Orientation.signs 1 0xa376) = box12266_8_gram21_run0 :=
  box12266_8_gram21_run0_eq

private def box12266_8_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_8_gram21_run0 0 0 4 6 (-160892363325204) false).map Grid.toRows)
private def box12266_8_gram21_left : Option (Grid 12) := box12266_8_gram21_leftRows.map Grid.ofRows
private theorem box12266_8_gram21_left_eq : splitChild? row12266Orientation.signs box12266_8_gram21_run0 0 0 4 6 (-160892363325204) false = box12266_8_gram21_left := by decide +kernel

private def box12266_8_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_8_gram21_run0 0 0 4 6 (-160892363325204) true).map Grid.toRows)
private def box12266_8_gram21_right : Option (Grid 12) := box12266_8_gram21_rightRows.map Grid.ofRows
private theorem box12266_8_gram21_right_eq : splitChild? row12266Orientation.signs box12266_8_gram21_run0 0 0 4 6 (-160892363325204) true = box12266_8_gram21_right := by decide +kernel

private def box12266_8_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_8_gram21_left.bind (run row12266Orientation.signs 22 0x42313240213042313240423121303240423121304276a3947263324093a64296a37674a692a642a6a796a964))).map Grid.toRows)
private def box12266_8_gram22_run0 : Option (Grid 12) := box12266_8_gram22_run0Rows.map Grid.ofRows
private theorem box12266_8_gram22_run0_eq : (box12266_8_gram21_left.bind (run row12266Orientation.signs 22 0x42313240213042313240423121303240423121304276a3947263324093a64296a37674a692a642a6a796a964)) = box12266_8_gram22_run0 := by decide +kernel

private theorem box12266_8_gram22_run : box12266_8_gram21_left.bind (run row12266Orientation.signs 22 0x42313240213042313240423121303240423121304276a3947263324093a64296a37674a692a642a6a796a964) = box12266_8_gram22_run0 :=
  box12266_8_gram22_run0_eq

private def box12266_8_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_8_gram22_run0 0 0 3 4 (91561698861648) false).map Grid.toRows)
private def box12266_8_gram22_left : Option (Grid 12) := box12266_8_gram22_leftRows.map Grid.ofRows
private theorem box12266_8_gram22_left_eq : splitChild? row12266Orientation.signs box12266_8_gram22_run0 0 0 3 4 (91561698861648) false = box12266_8_gram22_left := by decide +kernel

private def box12266_8_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_8_gram22_run0 0 0 3 4 (91561698861648) true).map Grid.toRows)
private def box12266_8_gram22_right : Option (Grid 12) := box12266_8_gram22_rightRows.map Grid.ofRows
private theorem box12266_8_gram22_right_eq : splitChild? row12266Orientation.signs box12266_8_gram22_run0 0 0 3 4 (91561698861648) true = box12266_8_gram22_right := by decide +kernel

private def box12266_8_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_8_gram22_left.bind (run row12266Orientation.signs 14 0xa43232404296a376927442a3a7327432324042a37263a34240313240))).map Grid.toRows)
private def box12266_8_gram23_run0 : Option (Grid 12) := box12266_8_gram23_run0Rows.map Grid.ofRows
private theorem box12266_8_gram23_run0_eq : (box12266_8_gram22_left.bind (run row12266Orientation.signs 14 0xa43232404296a376927442a3a7327432324042a37263a34240313240)) = box12266_8_gram23_run0 := by decide +kernel

private theorem box12266_8_gram23_run : box12266_8_gram22_left.bind (run row12266Orientation.signs 14 0xa43232404296a376927442a3a7327432324042a37263a34240313240) = box12266_8_gram23_run0 :=
  box12266_8_gram23_run0_eq

def box12266_8_gram23 : Tree 12 := .close 14 0xa43232404296a376927442a3a7327432324042a37263a34240313240
private theorem box12266_8_gram23_checked : box12266_8_gram23.checkToFrom row12266Orientation.signs (fun _ => false) box12266_8_gram22_left = true :=
  Tree.checkToFrom_close_eq box12266_8_gram23_run (by decide +kernel)

private def box12266_8_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_8_gram22_right.bind (run row12266Orientation.signs 29 0xa04343a2a342a042a0414031324043104296a376927442a37263a342a7327432a1324031324021304310429672639243a3424231403132402130))).map Grid.toRows)
private def box12266_8_gram24_run0 : Option (Grid 12) := box12266_8_gram24_run0Rows.map Grid.ofRows
private theorem box12266_8_gram24_run0_eq : (box12266_8_gram22_right.bind (run row12266Orientation.signs 29 0xa04343a2a342a042a0414031324043104296a376927442a37263a342a7327432a1324031324021304310429672639243a3424231403132402130)) = box12266_8_gram24_run0 := by decide +kernel

private theorem box12266_8_gram24_run : box12266_8_gram22_right.bind (run row12266Orientation.signs 29 0xa04343a2a342a042a0414031324043104296a376927442a37263a342a7327432a1324031324021304310429672639243a3424231403132402130) = box12266_8_gram24_run0 :=
  box12266_8_gram24_run0_eq

def box12266_8_gram24 : Tree 12 := .close 29 0xa04343a2a342a042a0414031324043104296a376927442a37263a342a7327432a1324031324021304310429672639243a3424231403132402130
private theorem box12266_8_gram24_checked : box12266_8_gram24.checkToFrom row12266Orientation.signs (fun _ => false) box12266_8_gram22_right = true :=
  Tree.checkToFrom_close_eq box12266_8_gram24_run (by decide +kernel)

def box12266_8_gram22 : Tree 12 := .split 22 0x42313240213042313240423121303240423121304276a3947263324093a64296a37674a692a642a6a796a964 3 4 (91561698861648) box12266_8_gram23 box12266_8_gram24
private theorem box12266_8_gram22_checked : box12266_8_gram22.checkToFrom row12266Orientation.signs (fun _ => false) box12266_8_gram21_left = true :=
  Tree.checkToFrom_split_eq box12266_8_gram22_run box12266_8_gram22_left_eq box12266_8_gram22_right_eq box12266_8_gram23_checked box12266_8_gram24_checked

private def box12266_8_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_8_gram21_right.bind (run row12266Orientation.signs 3 0x74a64296a964))).map Grid.toRows)
private def box12266_8_gram25_run0 : Option (Grid 12) := box12266_8_gram25_run0Rows.map Grid.ofRows
private theorem box12266_8_gram25_run0_eq : (box12266_8_gram21_right.bind (run row12266Orientation.signs 3 0x74a64296a964)) = box12266_8_gram25_run0 := by decide +kernel

private theorem box12266_8_gram25_run : box12266_8_gram21_right.bind (run row12266Orientation.signs 3 0x74a64296a964) = box12266_8_gram25_run0 :=
  box12266_8_gram25_run0_eq

private def box12266_8_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_8_gram25_run0 0 0 3 4 (91561698861648) false).map Grid.toRows)
private def box12266_8_gram25_left : Option (Grid 12) := box12266_8_gram25_leftRows.map Grid.ofRows
private theorem box12266_8_gram25_left_eq : splitChild? row12266Orientation.signs box12266_8_gram25_run0 0 0 3 4 (91561698861648) false = box12266_8_gram25_left := by decide +kernel

private def box12266_8_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_8_gram25_run0 0 0 3 4 (91561698861648) true).map Grid.toRows)
private def box12266_8_gram25_right : Option (Grid 12) := box12266_8_gram25_rightRows.map Grid.ofRows
private theorem box12266_8_gram25_right_eq : splitChild? row12266Orientation.signs box12266_8_gram25_run0 0 0 3 4 (91561698861648) true = box12266_8_gram25_right := by decide +kernel

private def box12266_8_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_8_gram25_left.bind (run row12266Orientation.signs 22 0x74324271724074a6a79472633240743042637063604360323240429692767263324042102130324042104031))).map Grid.toRows)
private def box12266_8_gram26_run0 : Option (Grid 12) := box12266_8_gram26_run0Rows.map Grid.ofRows
private theorem box12266_8_gram26_run0_eq : (box12266_8_gram25_left.bind (run row12266Orientation.signs 22 0x74324271724074a6a79472633240743042637063604360323240429692767263324042102130324042104031)) = box12266_8_gram26_run0 := by decide +kernel

private theorem box12266_8_gram26_run : box12266_8_gram25_left.bind (run row12266Orientation.signs 22 0x74324271724074a6a79472633240743042637063604360323240429692767263324042102130324042104031) = box12266_8_gram26_run0 :=
  box12266_8_gram26_run0_eq

def box12266_8_gram26 : Tree 12 := .close 22 0x74324271724074a6a79472633240743042637063604360323240429692767263324042102130324042104031
private theorem box12266_8_gram26_checked : box12266_8_gram26.checkToFrom row12266Orientation.signs (fun _ => false) box12266_8_gram25_left = true :=
  Tree.checkToFrom_close_eq box12266_8_gram26_run (by decide +kernel)

private def box12266_8_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_8_gram25_right.bind (run row12266Orientation.signs 27 0x327672a3a2737263a742a34274324231324021307420429692a4426342313240213042969276726332404310421040314310a3944031))).map Grid.toRows)
private def box12266_8_gram27_run0 : Option (Grid 12) := box12266_8_gram27_run0Rows.map Grid.ofRows
private theorem box12266_8_gram27_run0_eq : (box12266_8_gram25_right.bind (run row12266Orientation.signs 27 0x327672a3a2737263a742a34274324231324021307420429692a4426342313240213042969276726332404310421040314310a3944031)) = box12266_8_gram27_run0 := by decide +kernel

private theorem box12266_8_gram27_run : box12266_8_gram25_right.bind (run row12266Orientation.signs 27 0x327672a3a2737263a742a34274324231324021307420429692a4426342313240213042969276726332404310421040314310a3944031) = box12266_8_gram27_run0 :=
  box12266_8_gram27_run0_eq

def box12266_8_gram27 : Tree 12 := .close 27 0x327672a3a2737263a742a34274324231324021307420429692a4426342313240213042969276726332404310421040314310a3944031
private theorem box12266_8_gram27_checked : box12266_8_gram27.checkToFrom row12266Orientation.signs (fun _ => false) box12266_8_gram25_right = true :=
  Tree.checkToFrom_close_eq box12266_8_gram27_run (by decide +kernel)

def box12266_8_gram25 : Tree 12 := .split 3 0x74a64296a964 3 4 (91561698861648) box12266_8_gram26 box12266_8_gram27
private theorem box12266_8_gram25_checked : box12266_8_gram25.checkToFrom row12266Orientation.signs (fun _ => false) box12266_8_gram21_right = true :=
  Tree.checkToFrom_split_eq box12266_8_gram25_run box12266_8_gram25_left_eq box12266_8_gram25_right_eq box12266_8_gram26_checked box12266_8_gram27_checked

def box12266_8_gram21 : Tree 12 := .split 1 0xa376 4 6 (-160892363325204) box12266_8_gram22 box12266_8_gram25
private theorem box12266_8_gram21_checked : box12266_8_gram21.checkToFrom row12266Orientation.signs (fun _ => false) box12266_8_gram15_right = true :=
  Tree.checkToFrom_split_eq box12266_8_gram21_run box12266_8_gram21_left_eq box12266_8_gram21_right_eq box12266_8_gram22_checked box12266_8_gram25_checked

def box12266_8_gram15 : Tree 12 := .split 1 0x4031 3 6 (68451477373796) box12266_8_gram16 box12266_8_gram21
private theorem box12266_8_gram15_checked : box12266_8_gram15.checkToFrom row12266Orientation.signs (fun _ => false) box12266_8_gram3_right = true :=
  Tree.checkToFrom_split_eq box12266_8_gram15_run box12266_8_gram15_left_eq box12266_8_gram15_right_eq box12266_8_gram16_checked box12266_8_gram21_checked

def box12266_8_gram3 : Tree 12 := .split 0 0x0 3 4 (68451477373796) box12266_8_gram4 box12266_8_gram15
private theorem box12266_8_gram3_checked : box12266_8_gram3.checkToFrom row12266Orientation.signs (fun _ => false) box12266_8_gram2_left = true :=
  Tree.checkToFrom_split_eq box12266_8_gram3_run box12266_8_gram3_left_eq box12266_8_gram3_right_eq box12266_8_gram4_checked box12266_8_gram15_checked

private def box12266_8_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_8_gram2_right.bind (run row12266Orientation.signs 4 0x42a6749691a4a964))).map Grid.toRows)
private def box12266_8_gram28_run0 : Option (Grid 12) := box12266_8_gram28_run0Rows.map Grid.ofRows
private theorem box12266_8_gram28_run0_eq : (box12266_8_gram2_right.bind (run row12266Orientation.signs 4 0x42a6749691a4a964)) = box12266_8_gram28_run0 := by decide +kernel

private theorem box12266_8_gram28_run : box12266_8_gram2_right.bind (run row12266Orientation.signs 4 0x42a6749691a4a964) = box12266_8_gram28_run0 :=
  box12266_8_gram28_run0_eq

private def box12266_8_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_8_gram28_run0 0 0 3 4 (68451477373796) false).map Grid.toRows)
private def box12266_8_gram28_left : Option (Grid 12) := box12266_8_gram28_leftRows.map Grid.ofRows
private theorem box12266_8_gram28_left_eq : splitChild? row12266Orientation.signs box12266_8_gram28_run0 0 0 3 4 (68451477373796) false = box12266_8_gram28_left := by decide +kernel

private def box12266_8_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_8_gram28_run0 0 0 3 4 (68451477373796) true).map Grid.toRows)
private def box12266_8_gram28_right : Option (Grid 12) := box12266_8_gram28_rightRows.map Grid.ofRows
private theorem box12266_8_gram28_right_eq : splitChild? row12266Orientation.signs box12266_8_gram28_run0 0 0 3 4 (68451477373796) true = box12266_8_gram28_right := by decide +kernel

private def box12266_8_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_8_gram28_left.bind (run row12266Orientation.signs 7 0xa34161a4a794a194914393417431))).map Grid.toRows)
private def box12266_8_gram29_run0 : Option (Grid 12) := box12266_8_gram29_run0Rows.map Grid.ofRows
private theorem box12266_8_gram29_run0_eq : (box12266_8_gram28_left.bind (run row12266Orientation.signs 7 0xa34161a4a794a194914393417431)) = box12266_8_gram29_run0 := by decide +kernel

private theorem box12266_8_gram29_run : box12266_8_gram28_left.bind (run row12266Orientation.signs 7 0xa34161a4a794a194914393417431) = box12266_8_gram29_run0 :=
  box12266_8_gram29_run0_eq

private def box12266_8_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_8_gram29_run0 0 0 3 6 (68451477373796) false).map Grid.toRows)
private def box12266_8_gram29_left : Option (Grid 12) := box12266_8_gram29_leftRows.map Grid.ofRows
private theorem box12266_8_gram29_left_eq : splitChild? row12266Orientation.signs box12266_8_gram29_run0 0 0 3 6 (68451477373796) false = box12266_8_gram29_left := by decide +kernel

private def box12266_8_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_8_gram29_run0 0 0 3 6 (68451477373796) true).map Grid.toRows)
private def box12266_8_gram29_right : Option (Grid 12) := box12266_8_gram29_rightRows.map Grid.ofRows
private theorem box12266_8_gram29_right_eq : splitChild? row12266Orientation.signs box12266_8_gram29_run0 0 0 3 6 (68451477373796) true = box12266_8_gram29_right := by decide +kernel

private def box12266_8_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_8_gram29_left.bind (run row12266Orientation.signs 8 0xa94191a6a19691a4a19491a6a1766173))).map Grid.toRows)
private def box12266_8_gram30_run0 : Option (Grid 12) := box12266_8_gram30_run0Rows.map Grid.ofRows
private theorem box12266_8_gram30_run0_eq : (box12266_8_gram29_left.bind (run row12266Orientation.signs 8 0xa94191a6a19691a4a19491a6a1766173)) = box12266_8_gram30_run0 := by decide +kernel

private theorem box12266_8_gram30_run : box12266_8_gram29_left.bind (run row12266Orientation.signs 8 0xa94191a6a19691a4a19491a6a1766173) = box12266_8_gram30_run0 :=
  box12266_8_gram30_run0_eq

def box12266_8_gram30 : Tree 12 := .close 8 0xa94191a6a19691a4a19491a6a1766173
private theorem box12266_8_gram30_checked : box12266_8_gram30.checkToFrom row12266Orientation.signs (fun _ => false) box12266_8_gram29_left = true :=
  Tree.checkToFrom_close_eq box12266_8_gram30_run (by decide +kernel)

private def box12266_8_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_8_gram29_right.bind (run row12266Orientation.signs 8 0x31949174749693a491a4a96464a3a376))).map Grid.toRows)
private def box12266_8_gram31_run0 : Option (Grid 12) := box12266_8_gram31_run0Rows.map Grid.ofRows
private theorem box12266_8_gram31_run0_eq : (box12266_8_gram29_right.bind (run row12266Orientation.signs 8 0x31949174749693a491a4a96464a3a376)) = box12266_8_gram31_run0 := by decide +kernel

private theorem box12266_8_gram31_run : box12266_8_gram29_right.bind (run row12266Orientation.signs 8 0x31949174749693a491a4a96464a3a376) = box12266_8_gram31_run0 :=
  box12266_8_gram31_run0_eq

def box12266_8_gram31 : Tree 12 := .close 8 0x31949174749693a491a4a96464a3a376
private theorem box12266_8_gram31_checked : box12266_8_gram31.checkToFrom row12266Orientation.signs (fun _ => false) box12266_8_gram29_right = true :=
  Tree.checkToFrom_close_eq box12266_8_gram31_run (by decide +kernel)

def box12266_8_gram29 : Tree 12 := .split 7 0xa34161a4a794a194914393417431 3 6 (68451477373796) box12266_8_gram30 box12266_8_gram31
private theorem box12266_8_gram29_checked : box12266_8_gram29.checkToFrom row12266Orientation.signs (fun _ => false) box12266_8_gram28_left = true :=
  Tree.checkToFrom_split_eq box12266_8_gram29_run box12266_8_gram29_left_eq box12266_8_gram29_right_eq box12266_8_gram30_checked box12266_8_gram31_checked

private def box12266_8_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_8_gram28_right.bind (run row12266Orientation.signs 4 0x3240421060434031))).map Grid.toRows)
private def box12266_8_gram32_run0 : Option (Grid 12) := box12266_8_gram32_run0Rows.map Grid.ofRows
private theorem box12266_8_gram32_run0_eq : (box12266_8_gram28_right.bind (run row12266Orientation.signs 4 0x3240421060434031)) = box12266_8_gram32_run0 := by decide +kernel

private theorem box12266_8_gram32_run : box12266_8_gram28_right.bind (run row12266Orientation.signs 4 0x3240421060434031) = box12266_8_gram32_run0 :=
  box12266_8_gram32_run0_eq

private def box12266_8_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_8_gram32_run0 0 0 3 6 (68451477373796) false).map Grid.toRows)
private def box12266_8_gram32_left : Option (Grid 12) := box12266_8_gram32_leftRows.map Grid.ofRows
private theorem box12266_8_gram32_left_eq : splitChild? row12266Orientation.signs box12266_8_gram32_run0 0 0 3 6 (68451477373796) false = box12266_8_gram32_left := by decide +kernel

private def box12266_8_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_8_gram32_run0 0 0 3 6 (68451477373796) true).map Grid.toRows)
private def box12266_8_gram32_right : Option (Grid 12) := box12266_8_gram32_rightRows.map Grid.ofRows
private theorem box12266_8_gram32_right_eq : splitChild? row12266Orientation.signs box12266_8_gram32_run0 0 0 3 6 (68451477373796) true = box12266_8_gram32_right := by decide +kernel

private def box12266_8_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_8_gram32_left.bind (run row12266Orientation.signs 8 0x63416431634061406430617360436032))).map Grid.toRows)
private def box12266_8_gram33_run0 : Option (Grid 12) := box12266_8_gram33_run0Rows.map Grid.ofRows
private theorem box12266_8_gram33_run0_eq : (box12266_8_gram32_left.bind (run row12266Orientation.signs 8 0x63416431634061406430617360436032)) = box12266_8_gram33_run0 := by decide +kernel

private theorem box12266_8_gram33_run : box12266_8_gram32_left.bind (run row12266Orientation.signs 8 0x63416431634061406430617360436032) = box12266_8_gram33_run0 :=
  box12266_8_gram33_run0_eq

def box12266_8_gram33 : Tree 12 := .close 8 0x63416431634061406430617360436032
private theorem box12266_8_gram33_checked : box12266_8_gram33.checkToFrom row12266Orientation.signs (fun _ => false) box12266_8_gram32_left = true :=
  Tree.checkToFrom_close_eq box12266_8_gram33_run (by decide +kernel)

private def box12266_8_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_8_gram32_right.bind (run row12266Orientation.signs 6 0x436063404320426360436430))).map Grid.toRows)
private def box12266_8_gram34_run0 : Option (Grid 12) := box12266_8_gram34_run0Rows.map Grid.ofRows
private theorem box12266_8_gram34_run0_eq : (box12266_8_gram32_right.bind (run row12266Orientation.signs 6 0x436063404320426360436430)) = box12266_8_gram34_run0 := by decide +kernel

private theorem box12266_8_gram34_run : box12266_8_gram32_right.bind (run row12266Orientation.signs 6 0x436063404320426360436430) = box12266_8_gram34_run0 :=
  box12266_8_gram34_run0_eq

def box12266_8_gram34 : Tree 12 := .close 6 0x436063404320426360436430
private theorem box12266_8_gram34_checked : box12266_8_gram34.checkToFrom row12266Orientation.signs (fun _ => false) box12266_8_gram32_right = true :=
  Tree.checkToFrom_close_eq box12266_8_gram34_run (by decide +kernel)

def box12266_8_gram32 : Tree 12 := .split 4 0x3240421060434031 3 6 (68451477373796) box12266_8_gram33 box12266_8_gram34
private theorem box12266_8_gram32_checked : box12266_8_gram32.checkToFrom row12266Orientation.signs (fun _ => false) box12266_8_gram28_right = true :=
  Tree.checkToFrom_split_eq box12266_8_gram32_run box12266_8_gram32_left_eq box12266_8_gram32_right_eq box12266_8_gram33_checked box12266_8_gram34_checked

def box12266_8_gram28 : Tree 12 := .split 4 0x42a6749691a4a964 3 4 (68451477373796) box12266_8_gram29 box12266_8_gram32
private theorem box12266_8_gram28_checked : box12266_8_gram28.checkToFrom row12266Orientation.signs (fun _ => false) box12266_8_gram2_right = true :=
  Tree.checkToFrom_split_eq box12266_8_gram28_run box12266_8_gram28_left_eq box12266_8_gram28_right_eq box12266_8_gram29_checked box12266_8_gram32_checked

def box12266_8_gram2 : Tree 12 := .split 0 0x0 4 6 (-114671920349500) box12266_8_gram3 box12266_8_gram28
private theorem box12266_8_gram2_checked : box12266_8_gram2.checkToFrom row12266Orientation.signs (fun _ => false) box12266_8_gram1_left = true :=
  Tree.checkToFrom_split_eq box12266_8_gram2_run box12266_8_gram2_left_eq box12266_8_gram2_right_eq box12266_8_gram3_checked box12266_8_gram28_checked

private def box12266_8_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_8_gram1_right.bind (run row12266Orientation.signs 1 0x9376))).map Grid.toRows)
private def box12266_8_gram35_run0 : Option (Grid 12) := box12266_8_gram35_run0Rows.map Grid.ofRows
private theorem box12266_8_gram35_run0_eq : (box12266_8_gram1_right.bind (run row12266Orientation.signs 1 0x9376)) = box12266_8_gram35_run0 := by decide +kernel

private theorem box12266_8_gram35_run : box12266_8_gram1_right.bind (run row12266Orientation.signs 1 0x9376) = box12266_8_gram35_run0 :=
  box12266_8_gram35_run0_eq

private def box12266_8_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_8_gram35_run0 0 0 4 6 (-114671920349500) false).map Grid.toRows)
private def box12266_8_gram35_left : Option (Grid 12) := box12266_8_gram35_leftRows.map Grid.ofRows
private theorem box12266_8_gram35_left_eq : splitChild? row12266Orientation.signs box12266_8_gram35_run0 0 0 4 6 (-114671920349500) false = box12266_8_gram35_left := by decide +kernel

private def box12266_8_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_8_gram35_run0 0 0 4 6 (-114671920349500) true).map Grid.toRows)
private def box12266_8_gram35_right : Option (Grid 12) := box12266_8_gram35_rightRows.map Grid.ofRows
private theorem box12266_8_gram35_right_eq : splitChild? row12266Orientation.signs box12266_8_gram35_run0 0 0 4 6 (-114671920349500) true = box12266_8_gram35_right := by decide +kernel

private theorem box12266_8_gram36_run : box12266_8_gram35_left.bind (run row12266Orientation.signs 0 0x0) = box12266_8_gram35_left :=
  run_from_zero row12266Orientation.signs 0 box12266_8_gram35_left

private def box12266_8_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_8_gram35_left 0 0 3 4 (68451477373796) false).map Grid.toRows)
private def box12266_8_gram36_left : Option (Grid 12) := box12266_8_gram36_leftRows.map Grid.ofRows
private theorem box12266_8_gram36_left_eq : splitChild? row12266Orientation.signs box12266_8_gram35_left 0 0 3 4 (68451477373796) false = box12266_8_gram36_left := by decide +kernel

private def box12266_8_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_8_gram35_left 0 0 3 4 (68451477373796) true).map Grid.toRows)
private def box12266_8_gram36_right : Option (Grid 12) := box12266_8_gram36_rightRows.map Grid.ofRows
private theorem box12266_8_gram36_right_eq : splitChild? row12266Orientation.signs box12266_8_gram35_left 0 0 3 4 (68451477373796) true = box12266_8_gram36_right := by decide +kernel

private def box12266_8_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_8_gram36_left.bind (run row12266Orientation.signs 2 0x74314031))).map Grid.toRows)
private def box12266_8_gram37_run0 : Option (Grid 12) := box12266_8_gram37_run0Rows.map Grid.ofRows
private theorem box12266_8_gram37_run0_eq : (box12266_8_gram36_left.bind (run row12266Orientation.signs 2 0x74314031)) = box12266_8_gram37_run0 := by decide +kernel

private theorem box12266_8_gram37_run : box12266_8_gram36_left.bind (run row12266Orientation.signs 2 0x74314031) = box12266_8_gram37_run0 :=
  box12266_8_gram37_run0_eq

private def box12266_8_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_8_gram37_run0 0 0 3 6 (160892363325204) false).map Grid.toRows)
private def box12266_8_gram37_left : Option (Grid 12) := box12266_8_gram37_leftRows.map Grid.ofRows
private theorem box12266_8_gram37_left_eq : splitChild? row12266Orientation.signs box12266_8_gram37_run0 0 0 3 6 (160892363325204) false = box12266_8_gram37_left := by decide +kernel

private def box12266_8_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_8_gram37_run0 0 0 3 6 (160892363325204) true).map Grid.toRows)
private def box12266_8_gram37_right : Option (Grid 12) := box12266_8_gram37_rightRows.map Grid.ofRows
private theorem box12266_8_gram37_right_eq : splitChild? row12266Orientation.signs box12266_8_gram37_run0 0 0 3 6 (160892363325204) true = box12266_8_gram37_right := by decide +kernel

private def box12266_8_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_8_gram37_left.bind (run row12266Orientation.signs 2 0xa3767263))).map Grid.toRows)
private def box12266_8_gram38_run0 : Option (Grid 12) := box12266_8_gram38_run0Rows.map Grid.ofRows
private theorem box12266_8_gram38_run0_eq : (box12266_8_gram37_left.bind (run row12266Orientation.signs 2 0xa3767263)) = box12266_8_gram38_run0 := by decide +kernel

private theorem box12266_8_gram38_run : box12266_8_gram37_left.bind (run row12266Orientation.signs 2 0xa3767263) = box12266_8_gram38_run0 :=
  box12266_8_gram38_run0_eq

private def box12266_8_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_8_gram38_run0 0 0 4 6 (-160892363325204) false).map Grid.toRows)
private def box12266_8_gram38_left : Option (Grid 12) := box12266_8_gram38_leftRows.map Grid.ofRows
private theorem box12266_8_gram38_left_eq : splitChild? row12266Orientation.signs box12266_8_gram38_run0 0 0 4 6 (-160892363325204) false = box12266_8_gram38_left := by decide +kernel

private def box12266_8_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_8_gram38_run0 0 0 4 6 (-160892363325204) true).map Grid.toRows)
private def box12266_8_gram38_right : Option (Grid 12) := box12266_8_gram38_rightRows.map Grid.ofRows
private theorem box12266_8_gram38_right_eq : splitChild? row12266Orientation.signs box12266_8_gram38_run0 0 0 4 6 (-160892363325204) true = box12266_8_gram38_right := by decide +kernel

private def box12266_8_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_8_gram38_left.bind (run row12266Orientation.signs 26 0x974343a274214230213072a932a974a693a64296a37692a3a793a943a34293a64296a39492a3a94393a6a376a39493a6a796a964))).map Grid.toRows)
private def box12266_8_gram39_run0 : Option (Grid 12) := box12266_8_gram39_run0Rows.map Grid.ofRows
private theorem box12266_8_gram39_run0_eq : (box12266_8_gram38_left.bind (run row12266Orientation.signs 26 0x974343a274214230213072a932a974a693a64296a37692a3a793a943a34293a64296a39492a3a94393a6a376a39493a6a796a964)) = box12266_8_gram39_run0 := by decide +kernel

private theorem box12266_8_gram39_run : box12266_8_gram38_left.bind (run row12266Orientation.signs 26 0x974343a274214230213072a932a974a693a64296a37692a3a793a943a34293a64296a39492a3a94393a6a376a39493a6a796a964) = box12266_8_gram39_run0 :=
  box12266_8_gram39_run0_eq

def box12266_8_gram39 : Tree 12 := .close 26 0x974343a274214230213072a932a974a693a64296a37692a3a793a943a34293a64296a39492a3a94393a6a376a39493a6a796a964
private theorem box12266_8_gram39_checked : box12266_8_gram39.checkToFrom row12266Orientation.signs (fun _ => false) box12266_8_gram38_left = true :=
  Tree.checkToFrom_close_eq box12266_8_gram39_run (by decide +kernel)

private def box12266_8_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_8_gram38_right.bind (run row12266Orientation.signs 18 0xa64343a6a37663a4a794a394a96464a374a693a643a6a376a794a39474a693a6a394a964))).map Grid.toRows)
private def box12266_8_gram40_run0 : Option (Grid 12) := box12266_8_gram40_run0Rows.map Grid.ofRows
private theorem box12266_8_gram40_run0_eq : (box12266_8_gram38_right.bind (run row12266Orientation.signs 18 0xa64343a6a37663a4a794a394a96464a374a693a643a6a376a794a39474a693a6a394a964)) = box12266_8_gram40_run0 := by decide +kernel

private theorem box12266_8_gram40_run : box12266_8_gram38_right.bind (run row12266Orientation.signs 18 0xa64343a6a37663a4a794a394a96464a374a693a643a6a376a794a39474a693a6a394a964) = box12266_8_gram40_run0 :=
  box12266_8_gram40_run0_eq

def box12266_8_gram40 : Tree 12 := .close 18 0xa64343a6a37663a4a794a394a96464a374a693a643a6a376a794a39474a693a6a394a964
private theorem box12266_8_gram40_checked : box12266_8_gram40.checkToFrom row12266Orientation.signs (fun _ => false) box12266_8_gram38_right = true :=
  Tree.checkToFrom_close_eq box12266_8_gram40_run (by decide +kernel)

def box12266_8_gram38 : Tree 12 := .split 2 0xa3767263 4 6 (-160892363325204) box12266_8_gram39 box12266_8_gram40
private theorem box12266_8_gram38_checked : box12266_8_gram38.checkToFrom row12266Orientation.signs (fun _ => false) box12266_8_gram37_left = true :=
  Tree.checkToFrom_split_eq box12266_8_gram38_run box12266_8_gram38_left_eq box12266_8_gram38_right_eq box12266_8_gram39_checked box12266_8_gram40_checked

private def box12266_8_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_8_gram37_right.bind (run row12266Orientation.signs 26 0xa271a241a721213032102197429691a4a194a972a1729172a7329271726121303210a3947263914361302130a376937632766083))).map Grid.toRows)
private def box12266_8_gram41_run0 : Option (Grid 12) := box12266_8_gram41_run0Rows.map Grid.ofRows
private theorem box12266_8_gram41_run0_eq : (box12266_8_gram37_right.bind (run row12266Orientation.signs 26 0xa271a241a721213032102197429691a4a194a972a1729172a7329271726121303210a3947263914361302130a376937632766083)) = box12266_8_gram41_run0 := by decide +kernel

private theorem box12266_8_gram41_run : box12266_8_gram37_right.bind (run row12266Orientation.signs 26 0xa271a241a721213032102197429691a4a194a972a1729172a7329271726121303210a3947263914361302130a376937632766083) = box12266_8_gram41_run0 :=
  box12266_8_gram41_run0_eq

def box12266_8_gram41 : Tree 12 := .close 26 0xa271a241a721213032102197429691a4a194a972a1729172a7329271726121303210a3947263914361302130a376937632766083
private theorem box12266_8_gram41_checked : box12266_8_gram41.checkToFrom row12266Orientation.signs (fun _ => false) box12266_8_gram37_right = true :=
  Tree.checkToFrom_close_eq box12266_8_gram41_run (by decide +kernel)

def box12266_8_gram37 : Tree 12 := .split 2 0x74314031 3 6 (160892363325204) box12266_8_gram38 box12266_8_gram41
private theorem box12266_8_gram37_checked : box12266_8_gram37.checkToFrom row12266Orientation.signs (fun _ => false) box12266_8_gram36_left = true :=
  Tree.checkToFrom_split_eq box12266_8_gram37_run box12266_8_gram37_left_eq box12266_8_gram37_right_eq box12266_8_gram38_checked box12266_8_gram41_checked

private def box12266_8_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_8_gram36_right.bind (run row12266Orientation.signs 1 0x4031))).map Grid.toRows)
private def box12266_8_gram42_run0 : Option (Grid 12) := box12266_8_gram42_run0Rows.map Grid.ofRows
private theorem box12266_8_gram42_run0_eq : (box12266_8_gram36_right.bind (run row12266Orientation.signs 1 0x4031)) = box12266_8_gram42_run0 := by decide +kernel

private theorem box12266_8_gram42_run : box12266_8_gram36_right.bind (run row12266Orientation.signs 1 0x4031) = box12266_8_gram42_run0 :=
  box12266_8_gram42_run0_eq

private def box12266_8_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_8_gram42_run0 0 0 3 6 (160892363325204) false).map Grid.toRows)
private def box12266_8_gram42_left : Option (Grid 12) := box12266_8_gram42_leftRows.map Grid.ofRows
private theorem box12266_8_gram42_left_eq : splitChild? row12266Orientation.signs box12266_8_gram42_run0 0 0 3 6 (160892363325204) false = box12266_8_gram42_left := by decide +kernel

private def box12266_8_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_8_gram42_run0 0 0 3 6 (160892363325204) true).map Grid.toRows)
private def box12266_8_gram42_right : Option (Grid 12) := box12266_8_gram42_rightRows.map Grid.ofRows
private theorem box12266_8_gram42_right_eq : splitChild? row12266Orientation.signs box12266_8_gram42_run0 0 0 3 6 (160892363325204) true = box12266_8_gram42_right := by decide +kernel

private def box12266_8_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_8_gram42_left.bind (run row12266Orientation.signs 3 0xa37672637063))).map Grid.toRows)
private def box12266_8_gram43_run0 : Option (Grid 12) := box12266_8_gram43_run0Rows.map Grid.ofRows
private theorem box12266_8_gram43_run0_eq : (box12266_8_gram42_left.bind (run row12266Orientation.signs 3 0xa37672637063)) = box12266_8_gram43_run0 := by decide +kernel

private theorem box12266_8_gram43_run : box12266_8_gram42_left.bind (run row12266Orientation.signs 3 0xa37672637063) = box12266_8_gram43_run0 :=
  box12266_8_gram43_run0_eq

private def box12266_8_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_8_gram43_run0 0 0 4 6 (-160892363325204) false).map Grid.toRows)
private def box12266_8_gram43_left : Option (Grid 12) := box12266_8_gram43_leftRows.map Grid.ofRows
private theorem box12266_8_gram43_left_eq : splitChild? row12266Orientation.signs box12266_8_gram43_run0 0 0 4 6 (-160892363325204) false = box12266_8_gram43_left := by decide +kernel

private def box12266_8_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_8_gram43_run0 0 0 4 6 (-160892363325204) true).map Grid.toRows)
private def box12266_8_gram43_right : Option (Grid 12) := box12266_8_gram43_rightRows.map Grid.ofRows
private theorem box12266_8_gram43_right_eq : splitChild? row12266Orientation.signs box12266_8_gram43_run0 0 0 4 6 (-160892363325204) true = box12266_8_gram43_right := by decide +kernel

private def box12266_8_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_8_gram43_left.bind (run row12266Orientation.signs 32 0xa94393a243a2a342a93242a032a0a09793a6a296a376a07692a3607390439062a342a0427042a932a732603242313240213074a693a64296a37692a372634263a342a732903132404296427692a372639143324093a64296a37674a692a642a6a796a396a964))).map Grid.toRows)
private def box12266_8_gram44_run0 : Option (Grid 12) := box12266_8_gram44_run0Rows.map Grid.ofRows
private theorem box12266_8_gram44_run0_eq : (box12266_8_gram43_left.bind (run row12266Orientation.signs 32 0xa94393a243a2a342a93242a032a0a09793a6a296a376a07692a3607390439062a342a0427042a932a732603242313240213074a693a64296a37692a372634263a342a732903132404296427692a372639143324093a64296a37674a692a642a6a796a396a964)) = box12266_8_gram44_run0 := by decide +kernel

private def box12266_8_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_8_gram44_run0.bind (run row12266Orientation.signs 19 0xa94393a243a2a342a93242a032a0a09793a6a296a376a07692a3607390439062a342a0427042))).map Grid.toRows)
private def box12266_8_gram44_run32 : Option (Grid 12) := box12266_8_gram44_run32Rows.map Grid.ofRows
private theorem box12266_8_gram44_run32_eq : (box12266_8_gram44_run0.bind (run row12266Orientation.signs 19 0xa94393a243a2a342a93242a032a0a09793a6a296a376a07692a3607390439062a342a0427042)) = box12266_8_gram44_run32 := by decide +kernel

private theorem box12266_8_gram44_run : box12266_8_gram43_left.bind (run row12266Orientation.signs 51 0xa94393a243a2a342a93242a032a0a09793a6a296a376a07692a3607390439062a342a0427042a932a732603242313240213074a693a64296a37692a372634263a342a732903132404296427692a372639143324093a64296a37674a692a642a6a796a396a964) = box12266_8_gram44_run32 :=
  run_from_eq row12266Orientation.signs 32 19 0xa94393a243a2a342a93242a032a0a09793a6a296a376a07692a3607390439062a342a0427042a932a732603242313240213074a693a64296a37692a372634263a342a732903132404296427692a372639143324093a64296a37674a692a642a6a796a396a964 box12266_8_gram44_run0_eq (box12266_8_gram44_run32_eq)

def box12266_8_gram44 : Tree 12 := .close 51 0xa94393a243a2a342a93242a032a0a09793a6a296a376a07692a3607390439062a342a0427042a932a732603242313240213074a693a64296a37692a372634263a342a732903132404296427692a372639143324093a64296a37674a692a642a6a796a396a964
private theorem box12266_8_gram44_checked : box12266_8_gram44.checkToFrom row12266Orientation.signs (fun _ => false) box12266_8_gram43_left = true :=
  Tree.checkToFrom_close_eq box12266_8_gram44_run (by decide +kernel)

private def box12266_8_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_8_gram43_right.bind (run row12266Orientation.signs 4 0x93a64296a394a964))).map Grid.toRows)
private def box12266_8_gram45_run0 : Option (Grid 12) := box12266_8_gram45_run0Rows.map Grid.ofRows
private theorem box12266_8_gram45_run0_eq : (box12266_8_gram43_right.bind (run row12266Orientation.signs 4 0x93a64296a394a964)) = box12266_8_gram45_run0 := by decide +kernel

private theorem box12266_8_gram45_run : box12266_8_gram43_right.bind (run row12266Orientation.signs 4 0x93a64296a394a964) = box12266_8_gram45_run0 :=
  box12266_8_gram45_run0_eq

private def box12266_8_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_8_gram45_run0 0 0 3 4 (91561698861648) false).map Grid.toRows)
private def box12266_8_gram45_left : Option (Grid 12) := box12266_8_gram45_leftRows.map Grid.ofRows
private theorem box12266_8_gram45_left_eq : splitChild? row12266Orientation.signs box12266_8_gram45_run0 0 0 3 4 (91561698861648) false = box12266_8_gram45_left := by decide +kernel

private def box12266_8_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_8_gram45_run0 0 0 3 4 (91561698861648) true).map Grid.toRows)
private def box12266_8_gram45_right : Option (Grid 12) := box12266_8_gram45_rightRows.map Grid.ofRows
private theorem box12266_8_gram45_right_eq : splitChild? row12266Orientation.signs box12266_8_gram45_run0 0 0 3 4 (91561698861648) true = box12266_8_gram45_right := by decide +kernel

private def box12266_8_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_8_gram45_left.bind (run row12266Orientation.signs 20 0xa3424271423132402130742074a64296a37692767263a732324042969276a3947263324042104031))).map Grid.toRows)
private def box12266_8_gram46_run0 : Option (Grid 12) := box12266_8_gram46_run0Rows.map Grid.ofRows
private theorem box12266_8_gram46_run0_eq : (box12266_8_gram45_left.bind (run row12266Orientation.signs 20 0xa3424271423132402130742074a64296a37692767263a732324042969276a3947263324042104031)) = box12266_8_gram46_run0 := by decide +kernel

private theorem box12266_8_gram46_run : box12266_8_gram45_left.bind (run row12266Orientation.signs 20 0xa3424271423132402130742074a64296a37692767263a732324042969276a3947263324042104031) = box12266_8_gram46_run0 :=
  box12266_8_gram46_run0_eq

def box12266_8_gram46 : Tree 12 := .close 20 0xa3424271423132402130742074a64296a37692767263a732324042969276a3947263324042104031
private theorem box12266_8_gram46_checked : box12266_8_gram46.checkToFrom row12266Orientation.signs (fun _ => false) box12266_8_gram45_left = true :=
  Tree.checkToFrom_close_eq box12266_8_gram46_run (by decide +kernel)

private def box12266_8_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_8_gram45_right.bind (run row12266Orientation.signs 25 0x327672a3a2737263a372a342a732423132402130431042967263924342314031324043104210429692714031431091434031))).map Grid.toRows)
private def box12266_8_gram47_run0 : Option (Grid 12) := box12266_8_gram47_run0Rows.map Grid.ofRows
private theorem box12266_8_gram47_run0_eq : (box12266_8_gram45_right.bind (run row12266Orientation.signs 25 0x327672a3a2737263a372a342a732423132402130431042967263924342314031324043104210429692714031431091434031)) = box12266_8_gram47_run0 := by decide +kernel

private theorem box12266_8_gram47_run : box12266_8_gram45_right.bind (run row12266Orientation.signs 25 0x327672a3a2737263a372a342a732423132402130431042967263924342314031324043104210429692714031431091434031) = box12266_8_gram47_run0 :=
  box12266_8_gram47_run0_eq

def box12266_8_gram47 : Tree 12 := .close 25 0x327672a3a2737263a372a342a732423132402130431042967263924342314031324043104210429692714031431091434031
private theorem box12266_8_gram47_checked : box12266_8_gram47.checkToFrom row12266Orientation.signs (fun _ => false) box12266_8_gram45_right = true :=
  Tree.checkToFrom_close_eq box12266_8_gram47_run (by decide +kernel)

def box12266_8_gram45 : Tree 12 := .split 4 0x93a64296a394a964 3 4 (91561698861648) box12266_8_gram46 box12266_8_gram47
private theorem box12266_8_gram45_checked : box12266_8_gram45.checkToFrom row12266Orientation.signs (fun _ => false) box12266_8_gram43_right = true :=
  Tree.checkToFrom_split_eq box12266_8_gram45_run box12266_8_gram45_left_eq box12266_8_gram45_right_eq box12266_8_gram46_checked box12266_8_gram47_checked

def box12266_8_gram43 : Tree 12 := .split 3 0xa37672637063 4 6 (-160892363325204) box12266_8_gram44 box12266_8_gram45
private theorem box12266_8_gram43_checked : box12266_8_gram43.checkToFrom row12266Orientation.signs (fun _ => false) box12266_8_gram42_left = true :=
  Tree.checkToFrom_split_eq box12266_8_gram43_run box12266_8_gram43_left_eq box12266_8_gram43_right_eq box12266_8_gram44_checked box12266_8_gram45_checked

private def box12266_8_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_8_gram42_right.bind (run row12266Orientation.signs 25 0x9043439290629342927172614231403132404230213043204210321042967263914392716130213093763276608391439362))).map Grid.toRows)
private def box12266_8_gram48_run0 : Option (Grid 12) := box12266_8_gram48_run0Rows.map Grid.ofRows
private theorem box12266_8_gram48_run0_eq : (box12266_8_gram42_right.bind (run row12266Orientation.signs 25 0x9043439290629342927172614231403132404230213043204210321042967263914392716130213093763276608391439362)) = box12266_8_gram48_run0 := by decide +kernel

private theorem box12266_8_gram48_run : box12266_8_gram42_right.bind (run row12266Orientation.signs 25 0x9043439290629342927172614231403132404230213043204210321042967263914392716130213093763276608391439362) = box12266_8_gram48_run0 :=
  box12266_8_gram48_run0_eq

def box12266_8_gram48 : Tree 12 := .close 25 0x9043439290629342927172614231403132404230213043204210321042967263914392716130213093763276608391439362
private theorem box12266_8_gram48_checked : box12266_8_gram48.checkToFrom row12266Orientation.signs (fun _ => false) box12266_8_gram42_right = true :=
  Tree.checkToFrom_close_eq box12266_8_gram48_run (by decide +kernel)

def box12266_8_gram42 : Tree 12 := .split 1 0x4031 3 6 (160892363325204) box12266_8_gram43 box12266_8_gram48
private theorem box12266_8_gram42_checked : box12266_8_gram42.checkToFrom row12266Orientation.signs (fun _ => false) box12266_8_gram36_right = true :=
  Tree.checkToFrom_split_eq box12266_8_gram42_run box12266_8_gram42_left_eq box12266_8_gram42_right_eq box12266_8_gram43_checked box12266_8_gram48_checked

def box12266_8_gram36 : Tree 12 := .split 0 0x0 3 4 (68451477373796) box12266_8_gram37 box12266_8_gram42
private theorem box12266_8_gram36_checked : box12266_8_gram36.checkToFrom row12266Orientation.signs (fun _ => false) box12266_8_gram35_left = true :=
  Tree.checkToFrom_split_eq box12266_8_gram36_run box12266_8_gram36_left_eq box12266_8_gram36_right_eq box12266_8_gram37_checked box12266_8_gram42_checked

private def box12266_8_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_8_gram35_right.bind (run row12266Orientation.signs 3 0x42a67496a964))).map Grid.toRows)
private def box12266_8_gram49_run0 : Option (Grid 12) := box12266_8_gram49_run0Rows.map Grid.ofRows
private theorem box12266_8_gram49_run0_eq : (box12266_8_gram35_right.bind (run row12266Orientation.signs 3 0x42a67496a964)) = box12266_8_gram49_run0 := by decide +kernel

private theorem box12266_8_gram49_run : box12266_8_gram35_right.bind (run row12266Orientation.signs 3 0x42a67496a964) = box12266_8_gram49_run0 :=
  box12266_8_gram49_run0_eq

private def box12266_8_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_8_gram49_run0 0 0 3 4 (68451477373796) false).map Grid.toRows)
private def box12266_8_gram49_left : Option (Grid 12) := box12266_8_gram49_leftRows.map Grid.ofRows
private theorem box12266_8_gram49_left_eq : splitChild? row12266Orientation.signs box12266_8_gram49_run0 0 0 3 4 (68451477373796) false = box12266_8_gram49_left := by decide +kernel

private def box12266_8_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_8_gram49_run0 0 0 3 4 (68451477373796) true).map Grid.toRows)
private def box12266_8_gram49_right : Option (Grid 12) := box12266_8_gram49_rightRows.map Grid.ofRows
private theorem box12266_8_gram49_right_eq : splitChild? row12266Orientation.signs box12266_8_gram49_run0 0 0 3 4 (68451477373796) true = box12266_8_gram49_right := by decide +kernel

private def box12266_8_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_8_gram49_left.bind (run row12266Orientation.signs 21 0x607370436043403163977496439693a464a3a341a3766394a194914393a491a4a943a376a794a3947431))).map Grid.toRows)
private def box12266_8_gram50_run0 : Option (Grid 12) := box12266_8_gram50_run0Rows.map Grid.ofRows
private theorem box12266_8_gram50_run0_eq : (box12266_8_gram49_left.bind (run row12266Orientation.signs 21 0x607370436043403163977496439693a464a3a341a3766394a194914393a491a4a943a376a794a3947431)) = box12266_8_gram50_run0 := by decide +kernel

private theorem box12266_8_gram50_run : box12266_8_gram49_left.bind (run row12266Orientation.signs 21 0x607370436043403163977496439693a464a3a341a3766394a194914393a491a4a943a376a794a3947431) = box12266_8_gram50_run0 :=
  box12266_8_gram50_run0_eq

def box12266_8_gram50 : Tree 12 := .close 21 0x607370436043403163977496439693a464a3a341a3766394a194914393a491a4a943a376a794a3947431
private theorem box12266_8_gram50_checked : box12266_8_gram50.checkToFrom row12266Orientation.signs (fun _ => false) box12266_8_gram49_left = true :=
  Tree.checkToFrom_close_eq box12266_8_gram50_run (by decide +kernel)

private def box12266_8_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_8_gram49_right.bind (run row12266Orientation.signs 4 0x32404210a3944031))).map Grid.toRows)
private def box12266_8_gram51_run0 : Option (Grid 12) := box12266_8_gram51_run0Rows.map Grid.ofRows
private theorem box12266_8_gram51_run0_eq : (box12266_8_gram49_right.bind (run row12266Orientation.signs 4 0x32404210a3944031)) = box12266_8_gram51_run0 := by decide +kernel

private theorem box12266_8_gram51_run : box12266_8_gram49_right.bind (run row12266Orientation.signs 4 0x32404210a3944031) = box12266_8_gram51_run0 :=
  box12266_8_gram51_run0_eq

private def box12266_8_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_8_gram51_run0 0 0 3 6 (160892363325204) false).map Grid.toRows)
private def box12266_8_gram51_left : Option (Grid 12) := box12266_8_gram51_leftRows.map Grid.ofRows
private theorem box12266_8_gram51_left_eq : splitChild? row12266Orientation.signs box12266_8_gram51_run0 0 0 3 6 (160892363325204) false = box12266_8_gram51_left := by decide +kernel

private def box12266_8_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_8_gram51_run0 0 0 3 6 (160892363325204) true).map Grid.toRows)
private def box12266_8_gram51_right : Option (Grid 12) := box12266_8_gram51_rightRows.map Grid.ofRows
private theorem box12266_8_gram51_right_eq : splitChild? row12266Orientation.signs box12266_8_gram51_run0 0 0 3 6 (160892363325204) true = box12266_8_gram51_right := by decide +kernel

private def box12266_8_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_8_gram51_left.bind (run row12266Orientation.signs 23 0x906260329271904191a4a13232404210a376a73221307420a376a3947263a7323240421093a6a376726370632130))).map Grid.toRows)
private def box12266_8_gram52_run0 : Option (Grid 12) := box12266_8_gram52_run0Rows.map Grid.ofRows
private theorem box12266_8_gram52_run0_eq : (box12266_8_gram51_left.bind (run row12266Orientation.signs 23 0x906260329271904191a4a13232404210a376a73221307420a376a3947263a7323240421093a6a376726370632130)) = box12266_8_gram52_run0 := by decide +kernel

private theorem box12266_8_gram52_run : box12266_8_gram51_left.bind (run row12266Orientation.signs 23 0x906260329271904191a4a13232404210a376a73221307420a376a3947263a7323240421093a6a376726370632130) = box12266_8_gram52_run0 :=
  box12266_8_gram52_run0_eq

private def box12266_8_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_8_gram52_run0 0 0 4 6 (-68451477373796) false).map Grid.toRows)
private def box12266_8_gram52_left : Option (Grid 12) := box12266_8_gram52_leftRows.map Grid.ofRows
private theorem box12266_8_gram52_left_eq : splitChild? row12266Orientation.signs box12266_8_gram52_run0 0 0 4 6 (-68451477373796) false = box12266_8_gram52_left := by decide +kernel

private def box12266_8_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_8_gram52_run0 0 0 4 6 (-68451477373796) true).map Grid.toRows)
private def box12266_8_gram52_right : Option (Grid 12) := box12266_8_gram52_rightRows.map Grid.ofRows
private theorem box12266_8_gram52_right_eq : splitChild? row12266Orientation.signs box12266_8_gram52_run0 0 0 4 6 (-68451477373796) true = box12266_8_gram52_right := by decide +kernel

private def box12266_8_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_8_gram52_left.bind (run row12266Orientation.signs 8 0x709490737043742074a6429693a4a964))).map Grid.toRows)
private def box12266_8_gram53_run0 : Option (Grid 12) := box12266_8_gram53_run0Rows.map Grid.ofRows
private theorem box12266_8_gram53_run0_eq : (box12266_8_gram52_left.bind (run row12266Orientation.signs 8 0x709490737043742074a6429693a4a964)) = box12266_8_gram53_run0 := by decide +kernel

private theorem box12266_8_gram53_run : box12266_8_gram52_left.bind (run row12266Orientation.signs 8 0x709490737043742074a6429693a4a964) = box12266_8_gram53_run0 :=
  box12266_8_gram53_run0_eq

def box12266_8_gram53 : Tree 12 := .close 8 0x709490737043742074a6429693a4a964
private theorem box12266_8_gram53_checked : box12266_8_gram53.checkToFrom row12266Orientation.signs (fun _ => false) box12266_8_gram52_left = true :=
  Tree.checkToFrom_close_eq box12266_8_gram53_run (by decide +kernel)

private def box12266_8_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_8_gram52_right.bind (run row12266Orientation.signs 11 0x409790a670a67496a076a094a964a064706340636043))).map Grid.toRows)
private def box12266_8_gram54_run0 : Option (Grid 12) := box12266_8_gram54_run0Rows.map Grid.ofRows
private theorem box12266_8_gram54_run0_eq : (box12266_8_gram52_right.bind (run row12266Orientation.signs 11 0x409790a670a67496a076a094a964a064706340636043)) = box12266_8_gram54_run0 := by decide +kernel

private theorem box12266_8_gram54_run : box12266_8_gram52_right.bind (run row12266Orientation.signs 11 0x409790a670a67496a076a094a964a064706340636043) = box12266_8_gram54_run0 :=
  box12266_8_gram54_run0_eq

def box12266_8_gram54 : Tree 12 := .close 11 0x409790a670a67496a076a094a964a064706340636043
private theorem box12266_8_gram54_checked : box12266_8_gram54.checkToFrom row12266Orientation.signs (fun _ => false) box12266_8_gram52_right = true :=
  Tree.checkToFrom_close_eq box12266_8_gram54_run (by decide +kernel)

def box12266_8_gram52 : Tree 12 := .split 23 0x906260329271904191a4a13232404210a376a73221307420a376a3947263a7323240421093a6a376726370632130 4 6 (-68451477373796) box12266_8_gram53 box12266_8_gram54
private theorem box12266_8_gram52_checked : box12266_8_gram52.checkToFrom row12266Orientation.signs (fun _ => false) box12266_8_gram51_left = true :=
  Tree.checkToFrom_split_eq box12266_8_gram52_run box12266_8_gram52_left_eq box12266_8_gram52_right_eq box12266_8_gram53_checked box12266_8_gram54_checked

private def box12266_8_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_8_gram51_right.bind (run row12266Orientation.signs 2 0x43203276))).map Grid.toRows)
private def box12266_8_gram55_run0 : Option (Grid 12) := box12266_8_gram55_run0Rows.map Grid.ofRows
private theorem box12266_8_gram55_run0_eq : (box12266_8_gram51_right.bind (run row12266Orientation.signs 2 0x43203276)) = box12266_8_gram55_run0 := by decide +kernel

private theorem box12266_8_gram55_run : box12266_8_gram51_right.bind (run row12266Orientation.signs 2 0x43203276) = box12266_8_gram55_run0 :=
  box12266_8_gram55_run0_eq

def box12266_8_gram55 : Tree 12 := .close 2 0x43203276
private theorem box12266_8_gram55_checked : box12266_8_gram55.checkToFrom row12266Orientation.signs (fun _ => false) box12266_8_gram51_right = true :=
  Tree.checkToFrom_close_eq box12266_8_gram55_run (by decide +kernel)

def box12266_8_gram51 : Tree 12 := .split 4 0x32404210a3944031 3 6 (160892363325204) box12266_8_gram52 box12266_8_gram55
private theorem box12266_8_gram51_checked : box12266_8_gram51.checkToFrom row12266Orientation.signs (fun _ => false) box12266_8_gram49_right = true :=
  Tree.checkToFrom_split_eq box12266_8_gram51_run box12266_8_gram51_left_eq box12266_8_gram51_right_eq box12266_8_gram52_checked box12266_8_gram55_checked

def box12266_8_gram49 : Tree 12 := .split 3 0x42a67496a964 3 4 (68451477373796) box12266_8_gram50 box12266_8_gram51
private theorem box12266_8_gram49_checked : box12266_8_gram49.checkToFrom row12266Orientation.signs (fun _ => false) box12266_8_gram35_right = true :=
  Tree.checkToFrom_split_eq box12266_8_gram49_run box12266_8_gram49_left_eq box12266_8_gram49_right_eq box12266_8_gram50_checked box12266_8_gram51_checked

def box12266_8_gram35 : Tree 12 := .split 1 0x9376 4 6 (-114671920349500) box12266_8_gram36 box12266_8_gram49
private theorem box12266_8_gram35_checked : box12266_8_gram35.checkToFrom row12266Orientation.signs (fun _ => false) box12266_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box12266_8_gram35_run box12266_8_gram35_left_eq box12266_8_gram35_right_eq box12266_8_gram36_checked box12266_8_gram49_checked

def box12266_8_gram1 : Tree 12 := .split 0 0x0 3 6 (114671920349500) box12266_8_gram2 box12266_8_gram35
private theorem box12266_8_gram1_checked : box12266_8_gram1.checkToFrom row12266Orientation.signs (fun _ => false) box12266_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box12266_8_gram1_run box12266_8_gram1_left_eq box12266_8_gram1_right_eq box12266_8_gram2_checked box12266_8_gram35_checked

private def box12266_8_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_8_gram0_right.bind (run row12266Orientation.signs 1 0x3041))).map Grid.toRows)
private def box12266_8_gram56_run0 : Option (Grid 12) := box12266_8_gram56_run0Rows.map Grid.ofRows
private theorem box12266_8_gram56_run0_eq : (box12266_8_gram0_right.bind (run row12266Orientation.signs 1 0x3041)) = box12266_8_gram56_run0 := by decide +kernel

private theorem box12266_8_gram56_run : box12266_8_gram0_right.bind (run row12266Orientation.signs 1 0x3041) = box12266_8_gram56_run0 :=
  box12266_8_gram56_run0_eq

def box12266_8_gram56 : Tree 12 := .close 1 0x3041
private theorem box12266_8_gram56_checked : box12266_8_gram56.checkToFrom row12266Orientation.signs (fun _ => false) box12266_8_gram0_right = true :=
  Tree.checkToFrom_close_eq box12266_8_gram56_run (by decide +kernel)

def box12266_8_gram0 : Tree 12 := .split 9 0x3210213032102130321021303210a7b22130 3 4 (114671920349500) box12266_8_gram1 box12266_8_gram56
private theorem box12266_8_gram0_checked : box12266_8_gram0.checkToFrom row12266Orientation.signs (fun _ => false) box12266_8_start = true :=
  Tree.checkToFrom_split_eq box12266_8_gram0_run box12266_8_gram0_left_eq box12266_8_gram0_right_eq box12266_8_gram1_checked box12266_8_gram56_checked

def box12266_8 : CoherenceTree 12 := .box box12266_8_gram0

theorem box12266_8_checked : box12266_8.withAngles row12266Pattern row12266Orientation.signs row12266Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12266Pattern) (s := row12266Orientation.signs) (cuts := row12266Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box12266_8_gram0)
    box12266_8_start_eq box12266_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
