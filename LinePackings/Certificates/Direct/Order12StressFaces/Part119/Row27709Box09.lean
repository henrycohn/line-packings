module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27709Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27709Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27709 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27709_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27709Pattern row27709Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box27709_9_start : Option (Grid 12) := box27709_9_startRows.map Grid.ofRows
private theorem box27709_9_start_eq : (some (angleStart row27709Pattern row27709Cuts (208590549928640, 208959985835573))) = box27709_9_start := by decide +kernel

private def box27709_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27709_9_start.bind (run row27709Orientation.signs 7 0xb1a5b296a1b5b1a592b6b2965481))).map Grid.toRows)
private def box27709_9_gram0_run0 : Option (Grid 12) := box27709_9_gram0_run0Rows.map Grid.ofRows
private theorem box27709_9_gram0_run0_eq : (box27709_9_start.bind (run row27709Orientation.signs 7 0xb1a5b296a1b5b1a592b6b2965481)) = box27709_9_gram0_run0 := by decide +kernel

private theorem box27709_9_gram0_run : box27709_9_start.bind (run row27709Orientation.signs 7 0xb1a5b296a1b5b1a592b6b2965481) = box27709_9_gram0_run0 :=
  box27709_9_gram0_run0_eq

private def box27709_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27709Orientation.signs box27709_9_gram0_run0 0 0 1 9 (127393702979731) false).map Grid.toRows)
private def box27709_9_gram0_left : Option (Grid 12) := box27709_9_gram0_leftRows.map Grid.ofRows
private theorem box27709_9_gram0_left_eq : splitChild? row27709Orientation.signs box27709_9_gram0_run0 0 0 1 9 (127393702979731) false = box27709_9_gram0_left := by decide +kernel

private def box27709_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27709Orientation.signs box27709_9_gram0_run0 0 0 1 9 (127393702979731) true).map Grid.toRows)
private def box27709_9_gram0_right : Option (Grid 12) := box27709_9_gram0_rightRows.map Grid.ofRows
private theorem box27709_9_gram0_right_eq : splitChild? row27709Orientation.signs box27709_9_gram0_run0 0 0 1 9 (127393702979731) true = box27709_9_gram0_right := by decide +kernel

private theorem box27709_9_gram1_run : box27709_9_gram0_left.bind (run row27709Orientation.signs 0 0x0) = box27709_9_gram0_left :=
  run_from_zero row27709Orientation.signs 0 box27709_9_gram0_left

private def box27709_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27709Orientation.signs box27709_9_gram0_left 0 0 1 11 (91611540557104) false).map Grid.toRows)
private def box27709_9_gram1_left : Option (Grid 12) := box27709_9_gram1_leftRows.map Grid.ofRows
private theorem box27709_9_gram1_left_eq : splitChild? row27709Orientation.signs box27709_9_gram0_left 0 0 1 11 (91611540557104) false = box27709_9_gram1_left := by decide +kernel

private def box27709_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27709Orientation.signs box27709_9_gram0_left 0 0 1 11 (91611540557104) true).map Grid.toRows)
private def box27709_9_gram1_right : Option (Grid 12) := box27709_9_gram1_rightRows.map Grid.ofRows
private theorem box27709_9_gram1_right_eq : splitChild? row27709Orientation.signs box27709_9_gram0_left 0 0 1 11 (91611540557104) true = box27709_9_gram1_right := by decide +kernel

private theorem box27709_9_gram2_run : box27709_9_gram1_left.bind (run row27709Orientation.signs 0 0x0) = box27709_9_gram1_left :=
  run_from_zero row27709Orientation.signs 0 box27709_9_gram1_left

private def box27709_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27709Orientation.signs box27709_9_gram1_left 0 0 1 9 (91663043268169) false).map Grid.toRows)
private def box27709_9_gram2_left : Option (Grid 12) := box27709_9_gram2_leftRows.map Grid.ofRows
private theorem box27709_9_gram2_left_eq : splitChild? row27709Orientation.signs box27709_9_gram1_left 0 0 1 9 (91663043268169) false = box27709_9_gram2_left := by decide +kernel

private def box27709_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27709Orientation.signs box27709_9_gram1_left 0 0 1 9 (91663043268169) true).map Grid.toRows)
private def box27709_9_gram2_right : Option (Grid 12) := box27709_9_gram2_rightRows.map Grid.ofRows
private theorem box27709_9_gram2_right_eq : splitChild? row27709Orientation.signs box27709_9_gram1_left 0 0 1 9 (91663043268169) true = box27709_9_gram2_right := by decide +kernel

private def box27709_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27709_9_gram2_left.bind (run row27709Orientation.signs 3 0x985198419831))).map Grid.toRows)
private def box27709_9_gram3_run0 : Option (Grid 12) := box27709_9_gram3_run0Rows.map Grid.ofRows
private theorem box27709_9_gram3_run0_eq : (box27709_9_gram2_left.bind (run row27709Orientation.signs 3 0x985198419831)) = box27709_9_gram3_run0 := by decide +kernel

private theorem box27709_9_gram3_run : box27709_9_gram2_left.bind (run row27709Orientation.signs 3 0x985198419831) = box27709_9_gram3_run0 :=
  box27709_9_gram3_run0_eq

def box27709_9_gram3 : Tree 12 := .close 3 0x985198419831
private theorem box27709_9_gram3_checked : box27709_9_gram3.checkToFrom row27709Orientation.signs (fun _ => false) box27709_9_gram2_left = true :=
  Tree.checkToFrom_close_eq box27709_9_gram3_run (by decide +kernel)

private def box27709_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27709_9_gram2_right.bind (run row27709Orientation.signs 2 0x21304391))).map Grid.toRows)
private def box27709_9_gram4_run0 : Option (Grid 12) := box27709_9_gram4_run0Rows.map Grid.ofRows
private theorem box27709_9_gram4_run0_eq : (box27709_9_gram2_right.bind (run row27709Orientation.signs 2 0x21304391)) = box27709_9_gram4_run0 := by decide +kernel

private theorem box27709_9_gram4_run : box27709_9_gram2_right.bind (run row27709Orientation.signs 2 0x21304391) = box27709_9_gram4_run0 :=
  box27709_9_gram4_run0_eq

private def box27709_9_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27709Orientation.signs box27709_9_gram4_run0 0 0 1 11 (59646916329716) false).map Grid.toRows)
private def box27709_9_gram4_left : Option (Grid 12) := box27709_9_gram4_leftRows.map Grid.ofRows
private theorem box27709_9_gram4_left_eq : splitChild? row27709Orientation.signs box27709_9_gram4_run0 0 0 1 11 (59646916329716) false = box27709_9_gram4_left := by decide +kernel

private def box27709_9_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27709Orientation.signs box27709_9_gram4_run0 0 0 1 11 (59646916329716) true).map Grid.toRows)
private def box27709_9_gram4_right : Option (Grid 12) := box27709_9_gram4_rightRows.map Grid.ofRows
private theorem box27709_9_gram4_right_eq : splitChild? row27709Orientation.signs box27709_9_gram4_run0 0 0 1 11 (59646916329716) true = box27709_9_gram4_right := by decide +kernel

private def box27709_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27709_9_gram4_left.bind (run row27709Orientation.signs 11 0x2130321021303210213032a6a3877341a1b571b43210))).map Grid.toRows)
private def box27709_9_gram5_run0 : Option (Grid 12) := box27709_9_gram5_run0Rows.map Grid.ofRows
private theorem box27709_9_gram5_run0_eq : (box27709_9_gram4_left.bind (run row27709Orientation.signs 11 0x2130321021303210213032a6a3877341a1b571b43210)) = box27709_9_gram5_run0 := by decide +kernel

private theorem box27709_9_gram5_run : box27709_9_gram4_left.bind (run row27709Orientation.signs 11 0x2130321021303210213032a6a3877341a1b571b43210) = box27709_9_gram5_run0 :=
  box27709_9_gram5_run0_eq

private def box27709_9_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27709Orientation.signs box27709_9_gram5_run0 0 0 1 9 (109528373123950) false).map Grid.toRows)
private def box27709_9_gram5_left : Option (Grid 12) := box27709_9_gram5_leftRows.map Grid.ofRows
private theorem box27709_9_gram5_left_eq : splitChild? row27709Orientation.signs box27709_9_gram5_run0 0 0 1 9 (109528373123950) false = box27709_9_gram5_left := by decide +kernel

private def box27709_9_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27709Orientation.signs box27709_9_gram5_run0 0 0 1 9 (109528373123950) true).map Grid.toRows)
private def box27709_9_gram5_right : Option (Grid 12) := box27709_9_gram5_rightRows.map Grid.ofRows
private theorem box27709_9_gram5_right_eq : splitChild? row27709Orientation.signs box27709_9_gram5_run0 0 0 1 9 (109528373123950) true = box27709_9_gram5_right := by decide +kernel

private def box27709_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27709_9_gram5_left.bind (run row27709Orientation.signs 11 0x321032a621a6a1b5b1a5a16261b9a387738461934391))).map Grid.toRows)
private def box27709_9_gram6_run0 : Option (Grid 12) := box27709_9_gram6_run0Rows.map Grid.ofRows
private theorem box27709_9_gram6_run0_eq : (box27709_9_gram5_left.bind (run row27709Orientation.signs 11 0x321032a621a6a1b5b1a5a16261b9a387738461934391)) = box27709_9_gram6_run0 := by decide +kernel

private theorem box27709_9_gram6_run : box27709_9_gram5_left.bind (run row27709Orientation.signs 11 0x321032a621a6a1b5b1a5a16261b9a387738461934391) = box27709_9_gram6_run0 :=
  box27709_9_gram6_run0_eq

def box27709_9_gram6 : Tree 12 := .close 11 0x321032a621a6a1b5b1a5a16261b9a387738461934391
private theorem box27709_9_gram6_checked : box27709_9_gram6.checkToFrom row27709Orientation.signs (fun _ => false) box27709_9_gram5_left = true :=
  Tree.checkToFrom_close_eq box27709_9_gram6_run (by decide +kernel)

private def box27709_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27709_9_gram5_right.bind (run row27709Orientation.signs 20 0xa1b5a1b2b1a2b261219061b992b6619461a2b2a16431213032a661a261b9a3876194738443919031))).map Grid.toRows)
private def box27709_9_gram7_run0 : Option (Grid 12) := box27709_9_gram7_run0Rows.map Grid.ofRows
private theorem box27709_9_gram7_run0_eq : (box27709_9_gram5_right.bind (run row27709Orientation.signs 20 0xa1b5a1b2b1a2b261219061b992b6619461a2b2a16431213032a661a261b9a3876194738443919031)) = box27709_9_gram7_run0 := by decide +kernel

private theorem box27709_9_gram7_run : box27709_9_gram5_right.bind (run row27709Orientation.signs 20 0xa1b5a1b2b1a2b261219061b992b6619461a2b2a16431213032a661a261b9a3876194738443919031) = box27709_9_gram7_run0 :=
  box27709_9_gram7_run0_eq

def box27709_9_gram7 : Tree 12 := .close 20 0xa1b5a1b2b1a2b261219061b992b6619461a2b2a16431213032a661a261b9a3876194738443919031
private theorem box27709_9_gram7_checked : box27709_9_gram7.checkToFrom row27709Orientation.signs (fun _ => false) box27709_9_gram5_right = true :=
  Tree.checkToFrom_close_eq box27709_9_gram7_run (by decide +kernel)

def box27709_9_gram5 : Tree 12 := .split 11 0x2130321021303210213032a6a3877341a1b571b43210 1 9 (109528373123950) box27709_9_gram6 box27709_9_gram7
private theorem box27709_9_gram5_checked : box27709_9_gram5.checkToFrom row27709Orientation.signs (fun _ => false) box27709_9_gram4_left = true :=
  Tree.checkToFrom_split_eq box27709_9_gram5_run box27709_9_gram5_left_eq box27709_9_gram5_right_eq box27709_9_gram6_checked box27709_9_gram7_checked

private def box27709_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27709_9_gram4_right.bind (run row27709Orientation.signs 15 0xb962b2a192a1a281a94121a792b6a1b581b5b185b8a1b2a1827171a8a1b5))).map Grid.toRows)
private def box27709_9_gram8_run0 : Option (Grid 12) := box27709_9_gram8_run0Rows.map Grid.ofRows
private theorem box27709_9_gram8_run0_eq : (box27709_9_gram4_right.bind (run row27709Orientation.signs 15 0xb962b2a192a1a281a94121a792b6a1b581b5b185b8a1b2a1827171a8a1b5)) = box27709_9_gram8_run0 := by decide +kernel

private theorem box27709_9_gram8_run : box27709_9_gram4_right.bind (run row27709Orientation.signs 15 0xb962b2a192a1a281a94121a792b6a1b581b5b185b8a1b2a1827171a8a1b5) = box27709_9_gram8_run0 :=
  box27709_9_gram8_run0_eq

def box27709_9_gram8 : Tree 12 := .close 15 0xb962b2a192a1a281a94121a792b6a1b581b5b185b8a1b2a1827171a8a1b5
private theorem box27709_9_gram8_checked : box27709_9_gram8.checkToFrom row27709Orientation.signs (fun _ => false) box27709_9_gram4_right = true :=
  Tree.checkToFrom_close_eq box27709_9_gram8_run (by decide +kernel)

def box27709_9_gram4 : Tree 12 := .split 2 0x21304391 1 11 (59646916329716) box27709_9_gram5 box27709_9_gram8
private theorem box27709_9_gram4_checked : box27709_9_gram4.checkToFrom row27709Orientation.signs (fun _ => false) box27709_9_gram2_right = true :=
  Tree.checkToFrom_split_eq box27709_9_gram4_run box27709_9_gram4_left_eq box27709_9_gram4_right_eq box27709_9_gram5_checked box27709_9_gram8_checked

def box27709_9_gram2 : Tree 12 := .split 0 0x0 1 9 (91663043268169) box27709_9_gram3 box27709_9_gram4
private theorem box27709_9_gram2_checked : box27709_9_gram2.checkToFrom row27709Orientation.signs (fun _ => false) box27709_9_gram1_left = true :=
  Tree.checkToFrom_split_eq box27709_9_gram2_run box27709_9_gram2_left_eq box27709_9_gram2_right_eq box27709_9_gram3_checked box27709_9_gram4_checked

private def box27709_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27709_9_gram1_right.bind (run row27709Orientation.signs 5 0x81baa1b5b184b851b841))).map Grid.toRows)
private def box27709_9_gram9_run0 : Option (Grid 12) := box27709_9_gram9_run0Rows.map Grid.ofRows
private theorem box27709_9_gram9_run0_eq : (box27709_9_gram1_right.bind (run row27709Orientation.signs 5 0x81baa1b5b184b851b841)) = box27709_9_gram9_run0 := by decide +kernel

private theorem box27709_9_gram9_run : box27709_9_gram1_right.bind (run row27709Orientation.signs 5 0x81baa1b5b184b851b841) = box27709_9_gram9_run0 :=
  box27709_9_gram9_run0_eq

def box27709_9_gram9 : Tree 12 := .close 5 0x81baa1b5b184b851b841
private theorem box27709_9_gram9_checked : box27709_9_gram9.checkToFrom row27709Orientation.signs (fun _ => false) box27709_9_gram1_right = true :=
  Tree.checkToFrom_close_eq box27709_9_gram9_run (by decide +kernel)

def box27709_9_gram1 : Tree 12 := .split 0 0x0 1 11 (91611540557104) box27709_9_gram2 box27709_9_gram9
private theorem box27709_9_gram1_checked : box27709_9_gram1.checkToFrom row27709Orientation.signs (fun _ => false) box27709_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box27709_9_gram1_run box27709_9_gram1_left_eq box27709_9_gram1_right_eq box27709_9_gram2_checked box27709_9_gram9_checked

private def box27709_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27709_9_gram0_right.bind (run row27709Orientation.signs 1 0xb195))).map Grid.toRows)
private def box27709_9_gram10_run0 : Option (Grid 12) := box27709_9_gram10_run0Rows.map Grid.ofRows
private theorem box27709_9_gram10_run0_eq : (box27709_9_gram0_right.bind (run row27709Orientation.signs 1 0xb195)) = box27709_9_gram10_run0 := by decide +kernel

private theorem box27709_9_gram10_run : box27709_9_gram0_right.bind (run row27709Orientation.signs 1 0xb195) = box27709_9_gram10_run0 :=
  box27709_9_gram10_run0_eq

private def box27709_9_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27709Orientation.signs box27709_9_gram10_run0 0 0 1 11 (73509967202729) false).map Grid.toRows)
private def box27709_9_gram10_left : Option (Grid 12) := box27709_9_gram10_leftRows.map Grid.ofRows
private theorem box27709_9_gram10_left_eq : splitChild? row27709Orientation.signs box27709_9_gram10_run0 0 0 1 11 (73509967202729) false = box27709_9_gram10_left := by decide +kernel

private def box27709_9_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27709Orientation.signs box27709_9_gram10_run0 0 0 1 11 (73509967202729) true).map Grid.toRows)
private def box27709_9_gram10_right : Option (Grid 12) := box27709_9_gram10_rightRows.map Grid.ofRows
private theorem box27709_9_gram10_right_eq : splitChild? row27709Orientation.signs box27709_9_gram10_run0 0 0 1 11 (73509967202729) true = box27709_9_gram10_right := by decide +kernel

private theorem box27709_9_gram11_run : box27709_9_gram10_left.bind (run row27709Orientation.signs 0 0x0) = box27709_9_gram10_left :=
  run_from_zero row27709Orientation.signs 0 box27709_9_gram10_left

private def box27709_9_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27709Orientation.signs box27709_9_gram10_left 0 0 1 9 (165065889096051) false).map Grid.toRows)
private def box27709_9_gram11_left : Option (Grid 12) := box27709_9_gram11_leftRows.map Grid.ofRows
private theorem box27709_9_gram11_left_eq : splitChild? row27709Orientation.signs box27709_9_gram10_left 0 0 1 9 (165065889096051) false = box27709_9_gram11_left := by decide +kernel

private def box27709_9_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27709Orientation.signs box27709_9_gram10_left 0 0 1 9 (165065889096051) true).map Grid.toRows)
private def box27709_9_gram11_right : Option (Grid 12) := box27709_9_gram11_rightRows.map Grid.ofRows
private theorem box27709_9_gram11_right_eq : splitChild? row27709Orientation.signs box27709_9_gram10_left 0 0 1 9 (165065889096051) true = box27709_9_gram11_right := by decide +kernel

private theorem box27709_9_gram12_run : box27709_9_gram11_left.bind (run row27709Orientation.signs 0 0x0) = box27709_9_gram11_left :=
  run_from_zero row27709Orientation.signs 0 box27709_9_gram11_left

private def box27709_9_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27709Orientation.signs box27709_9_gram11_left 0 0 1 11 (50596129652528) false).map Grid.toRows)
private def box27709_9_gram12_left : Option (Grid 12) := box27709_9_gram12_leftRows.map Grid.ofRows
private theorem box27709_9_gram12_left_eq : splitChild? row27709Orientation.signs box27709_9_gram11_left 0 0 1 11 (50596129652528) false = box27709_9_gram12_left := by decide +kernel

private def box27709_9_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27709Orientation.signs box27709_9_gram11_left 0 0 1 11 (50596129652528) true).map Grid.toRows)
private def box27709_9_gram12_right : Option (Grid 12) := box27709_9_gram12_rightRows.map Grid.ofRows
private theorem box27709_9_gram12_right_eq : splitChild? row27709Orientation.signs box27709_9_gram11_left 0 0 1 11 (50596129652528) true = box27709_9_gram12_right := by decide +kernel

private theorem box27709_9_gram13_run : box27709_9_gram12_left.bind (run row27709Orientation.signs 0 0x0) = box27709_9_gram12_left :=
  run_from_zero row27709Orientation.signs 0 box27709_9_gram12_left

private def box27709_9_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27709Orientation.signs box27709_9_gram12_left 0 0 1 9 (146229796037891) false).map Grid.toRows)
private def box27709_9_gram13_left : Option (Grid 12) := box27709_9_gram13_leftRows.map Grid.ofRows
private theorem box27709_9_gram13_left_eq : splitChild? row27709Orientation.signs box27709_9_gram12_left 0 0 1 9 (146229796037891) false = box27709_9_gram13_left := by decide +kernel

private def box27709_9_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27709Orientation.signs box27709_9_gram12_left 0 0 1 9 (146229796037891) true).map Grid.toRows)
private def box27709_9_gram13_right : Option (Grid 12) := box27709_9_gram13_rightRows.map Grid.ofRows
private theorem box27709_9_gram13_right_eq : splitChild? row27709Orientation.signs box27709_9_gram12_left 0 0 1 9 (146229796037891) true = box27709_9_gram13_right := by decide +kernel

private def box27709_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27709_9_gram13_left.bind (run row27709Orientation.signs 8 0x21303210213032a6a387738443919031))).map Grid.toRows)
private def box27709_9_gram14_run0 : Option (Grid 12) := box27709_9_gram14_run0Rows.map Grid.ofRows
private theorem box27709_9_gram14_run0_eq : (box27709_9_gram13_left.bind (run row27709Orientation.signs 8 0x21303210213032a6a387738443919031)) = box27709_9_gram14_run0 := by decide +kernel

private theorem box27709_9_gram14_run : box27709_9_gram13_left.bind (run row27709Orientation.signs 8 0x21303210213032a6a387738443919031) = box27709_9_gram14_run0 :=
  box27709_9_gram14_run0_eq

private def box27709_9_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27709Orientation.signs box27709_9_gram14_run0 0 0 1 11 (39139210877428) false).map Grid.toRows)
private def box27709_9_gram14_left : Option (Grid 12) := box27709_9_gram14_leftRows.map Grid.ofRows
private theorem box27709_9_gram14_left_eq : splitChild? row27709Orientation.signs box27709_9_gram14_run0 0 0 1 11 (39139210877428) false = box27709_9_gram14_left := by decide +kernel

private def box27709_9_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27709Orientation.signs box27709_9_gram14_run0 0 0 1 11 (39139210877428) true).map Grid.toRows)
private def box27709_9_gram14_right : Option (Grid 12) := box27709_9_gram14_rightRows.map Grid.ofRows
private theorem box27709_9_gram14_right_eq : splitChild? row27709Orientation.signs box27709_9_gram14_run0 0 0 1 11 (39139210877428) true = box27709_9_gram14_right := by decide +kernel

private def box27709_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27709_9_gram14_left.bind (run row27709Orientation.signs 10 0x312032a621a6a36163b961b9a1b5619464b3b341))).map Grid.toRows)
private def box27709_9_gram15_run0 : Option (Grid 12) := box27709_9_gram15_run0Rows.map Grid.ofRows
private theorem box27709_9_gram15_run0_eq : (box27709_9_gram14_left.bind (run row27709Orientation.signs 10 0x312032a621a6a36163b961b9a1b5619464b3b341)) = box27709_9_gram15_run0 := by decide +kernel

private theorem box27709_9_gram15_run : box27709_9_gram14_left.bind (run row27709Orientation.signs 10 0x312032a621a6a36163b961b9a1b5619464b3b341) = box27709_9_gram15_run0 :=
  box27709_9_gram15_run0_eq

def box27709_9_gram15 : Tree 12 := .close 10 0x312032a621a6a36163b961b9a1b5619464b3b341
private theorem box27709_9_gram15_checked : box27709_9_gram15.checkToFrom row27709Orientation.signs (fun _ => false) box27709_9_gram14_left = true :=
  Tree.checkToFrom_close_eq box27709_9_gram15_run (by decide +kernel)

private def box27709_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27709_9_gram14_right.bind (run row27709Orientation.signs 18 0x93219210321021a792b621a6619464a1b2a1a481a47161b971a8a1b571b4619464b3b341))).map Grid.toRows)
private def box27709_9_gram16_run0 : Option (Grid 12) := box27709_9_gram16_run0Rows.map Grid.ofRows
private theorem box27709_9_gram16_run0_eq : (box27709_9_gram14_right.bind (run row27709Orientation.signs 18 0x93219210321021a792b621a6619464a1b2a1a481a47161b971a8a1b571b4619464b3b341)) = box27709_9_gram16_run0 := by decide +kernel

private theorem box27709_9_gram16_run : box27709_9_gram14_right.bind (run row27709Orientation.signs 18 0x93219210321021a792b621a6619464a1b2a1a481a47161b971a8a1b571b4619464b3b341) = box27709_9_gram16_run0 :=
  box27709_9_gram16_run0_eq

def box27709_9_gram16 : Tree 12 := .close 18 0x93219210321021a792b621a6619464a1b2a1a481a47161b971a8a1b571b4619464b3b341
private theorem box27709_9_gram16_checked : box27709_9_gram16.checkToFrom row27709Orientation.signs (fun _ => false) box27709_9_gram14_right = true :=
  Tree.checkToFrom_close_eq box27709_9_gram16_run (by decide +kernel)

def box27709_9_gram14 : Tree 12 := .split 8 0x21303210213032a6a387738443919031 1 11 (39139210877428) box27709_9_gram15 box27709_9_gram16
private theorem box27709_9_gram14_checked : box27709_9_gram14.checkToFrom row27709Orientation.signs (fun _ => false) box27709_9_gram13_left = true :=
  Tree.checkToFrom_split_eq box27709_9_gram14_run box27709_9_gram14_left_eq box27709_9_gram14_right_eq box27709_9_gram15_checked box27709_9_gram16_checked

private def box27709_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27709_9_gram13_right.bind (run row27709Orientation.signs 8 0x6194b09464b3b34161b9439140919031))).map Grid.toRows)
private def box27709_9_gram17_run0 : Option (Grid 12) := box27709_9_gram17_run0Rows.map Grid.ofRows
private theorem box27709_9_gram17_run0_eq : (box27709_9_gram13_right.bind (run row27709Orientation.signs 8 0x6194b09464b3b34161b9439140919031)) = box27709_9_gram17_run0 := by decide +kernel

private theorem box27709_9_gram17_run : box27709_9_gram13_right.bind (run row27709Orientation.signs 8 0x6194b09464b3b34161b9439140919031) = box27709_9_gram17_run0 :=
  box27709_9_gram17_run0_eq

private def box27709_9_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27709Orientation.signs box27709_9_gram17_run0 0 0 1 11 (39139210877428) false).map Grid.toRows)
private def box27709_9_gram17_left : Option (Grid 12) := box27709_9_gram17_leftRows.map Grid.ofRows
private theorem box27709_9_gram17_left_eq : splitChild? row27709Orientation.signs box27709_9_gram17_run0 0 0 1 11 (39139210877428) false = box27709_9_gram17_left := by decide +kernel

private def box27709_9_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27709Orientation.signs box27709_9_gram17_run0 0 0 1 11 (39139210877428) true).map Grid.toRows)
private def box27709_9_gram17_right : Option (Grid 12) := box27709_9_gram17_rightRows.map Grid.ofRows
private theorem box27709_9_gram17_right_eq : splitChild? row27709Orientation.signs box27709_9_gram17_run0 0 0 1 11 (39139210877428) true = box27709_9_gram17_right := by decide +kernel

private def box27709_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27709_9_gram17_left.bind (run row27709Orientation.signs 32 0xb21021bab092b062b2a1b261b031219092b66194609464b1b2a1b2612190213092b632a6b2a1b26121303210a38732a6619464b1a3612130321073a832a6619464b1a361216061b9a1b5619464b1b341))).map Grid.toRows)
private def box27709_9_gram18_run0 : Option (Grid 12) := box27709_9_gram18_run0Rows.map Grid.ofRows
private theorem box27709_9_gram18_run0_eq : (box27709_9_gram17_left.bind (run row27709Orientation.signs 32 0xb21021bab092b062b2a1b261b031219092b66194609464b1b2a1b2612190213092b632a6b2a1b26121303210a38732a6619464b1a3612130321073a832a6619464b1a361216061b9a1b5619464b1b341)) = box27709_9_gram18_run0 := by decide +kernel

private def box27709_9_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27709_9_gram18_run0.bind (run row27709Orientation.signs 8 0xb21021bab092b062b2a1b261b0312190))).map Grid.toRows)
private def box27709_9_gram18_run32 : Option (Grid 12) := box27709_9_gram18_run32Rows.map Grid.ofRows
private theorem box27709_9_gram18_run32_eq : (box27709_9_gram18_run0.bind (run row27709Orientation.signs 8 0xb21021bab092b062b2a1b261b0312190)) = box27709_9_gram18_run32 := by decide +kernel

private theorem box27709_9_gram18_run : box27709_9_gram17_left.bind (run row27709Orientation.signs 40 0xb21021bab092b062b2a1b261b031219092b66194609464b1b2a1b2612190213092b632a6b2a1b26121303210a38732a6619464b1a3612130321073a832a6619464b1a361216061b9a1b5619464b1b341) = box27709_9_gram18_run32 :=
  run_from_eq row27709Orientation.signs 32 8 0xb21021bab092b062b2a1b261b031219092b66194609464b1b2a1b2612190213092b632a6b2a1b26121303210a38732a6619464b1a3612130321073a832a6619464b1a361216061b9a1b5619464b1b341 box27709_9_gram18_run0_eq (box27709_9_gram18_run32_eq)

def box27709_9_gram18 : Tree 12 := .close 40 0xb21021bab092b062b2a1b261b031219092b66194609464b1b2a1b2612190213092b632a6b2a1b26121303210a38732a6619464b1a3612130321073a832a6619464b1a361216061b9a1b5619464b1b341
private theorem box27709_9_gram18_checked : box27709_9_gram18.checkToFrom row27709Orientation.signs (fun _ => false) box27709_9_gram17_left = true :=
  Tree.checkToFrom_close_eq box27709_9_gram18_run (by decide +kernel)

private def box27709_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27709_9_gram17_right.bind (run row27709Orientation.signs 21 0x92309210321021a792b621a66194a6b164a1b2a1a481a47121b061b971a8a1b571b4619464b3b091b341))).map Grid.toRows)
private def box27709_9_gram19_run0 : Option (Grid 12) := box27709_9_gram19_run0Rows.map Grid.ofRows
private theorem box27709_9_gram19_run0_eq : (box27709_9_gram17_right.bind (run row27709Orientation.signs 21 0x92309210321021a792b621a66194a6b164a1b2a1a481a47121b061b971a8a1b571b4619464b3b091b341)) = box27709_9_gram19_run0 := by decide +kernel

private theorem box27709_9_gram19_run : box27709_9_gram17_right.bind (run row27709Orientation.signs 21 0x92309210321021a792b621a66194a6b164a1b2a1a481a47121b061b971a8a1b571b4619464b3b091b341) = box27709_9_gram19_run0 :=
  box27709_9_gram19_run0_eq

def box27709_9_gram19 : Tree 12 := .close 21 0x92309210321021a792b621a66194a6b164a1b2a1a481a47121b061b971a8a1b571b4619464b3b091b341
private theorem box27709_9_gram19_checked : box27709_9_gram19.checkToFrom row27709Orientation.signs (fun _ => false) box27709_9_gram17_right = true :=
  Tree.checkToFrom_close_eq box27709_9_gram19_run (by decide +kernel)

def box27709_9_gram17 : Tree 12 := .split 8 0x6194b09464b3b34161b9439140919031 1 11 (39139210877428) box27709_9_gram18 box27709_9_gram19
private theorem box27709_9_gram17_checked : box27709_9_gram17.checkToFrom row27709Orientation.signs (fun _ => false) box27709_9_gram13_right = true :=
  Tree.checkToFrom_split_eq box27709_9_gram17_run box27709_9_gram17_left_eq box27709_9_gram17_right_eq box27709_9_gram18_checked box27709_9_gram19_checked

def box27709_9_gram13 : Tree 12 := .split 0 0x0 1 9 (146229796037891) box27709_9_gram14 box27709_9_gram17
private theorem box27709_9_gram13_checked : box27709_9_gram13.checkToFrom row27709Orientation.signs (fun _ => false) box27709_9_gram12_left = true :=
  Tree.checkToFrom_split_eq box27709_9_gram13_run box27709_9_gram13_left_eq box27709_9_gram13_right_eq box27709_9_gram14_checked box27709_9_gram17_checked

private def box27709_9_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27709_9_gram12_right.bind (run row27709Orientation.signs 11 0xb962b2a19231321021a792b6b2a171a821a7a1b571b4))).map Grid.toRows)
private def box27709_9_gram20_run0 : Option (Grid 12) := box27709_9_gram20_run0Rows.map Grid.ofRows
private theorem box27709_9_gram20_run0_eq : (box27709_9_gram12_right.bind (run row27709Orientation.signs 11 0xb962b2a19231321021a792b6b2a171a821a7a1b571b4)) = box27709_9_gram20_run0 := by decide +kernel

private theorem box27709_9_gram20_run : box27709_9_gram12_right.bind (run row27709Orientation.signs 11 0xb962b2a19231321021a792b6b2a171a821a7a1b571b4) = box27709_9_gram20_run0 :=
  box27709_9_gram20_run0_eq

def box27709_9_gram20 : Tree 12 := .close 11 0xb962b2a19231321021a792b6b2a171a821a7a1b571b4
private theorem box27709_9_gram20_checked : box27709_9_gram20.checkToFrom row27709Orientation.signs (fun _ => false) box27709_9_gram12_right = true :=
  Tree.checkToFrom_close_eq box27709_9_gram20_run (by decide +kernel)

def box27709_9_gram12 : Tree 12 := .split 0 0x0 1 11 (50596129652528) box27709_9_gram13 box27709_9_gram20
private theorem box27709_9_gram12_checked : box27709_9_gram12.checkToFrom row27709Orientation.signs (fun _ => false) box27709_9_gram11_left = true :=
  Tree.checkToFrom_split_eq box27709_9_gram12_run box27709_9_gram12_left_eq box27709_9_gram12_right_eq box27709_9_gram13_checked box27709_9_gram20_checked

private def box27709_9_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27709_9_gram11_right.bind (run row27709Orientation.signs 11 0x92b6b26143512160531061b9b1955491439150919531))).map Grid.toRows)
private def box27709_9_gram21_run0 : Option (Grid 12) := box27709_9_gram21_run0Rows.map Grid.ofRows
private theorem box27709_9_gram21_run0_eq : (box27709_9_gram11_right.bind (run row27709Orientation.signs 11 0x92b6b26143512160531061b9b1955491439150919531)) = box27709_9_gram21_run0 := by decide +kernel

private theorem box27709_9_gram21_run : box27709_9_gram11_right.bind (run row27709Orientation.signs 11 0x92b6b26143512160531061b9b1955491439150919531) = box27709_9_gram21_run0 :=
  box27709_9_gram21_run0_eq

private def box27709_9_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27709Orientation.signs box27709_9_gram21_run0 0 0 1 9 (182039151958408) false).map Grid.toRows)
private def box27709_9_gram21_left : Option (Grid 12) := box27709_9_gram21_leftRows.map Grid.ofRows
private theorem box27709_9_gram21_left_eq : splitChild? row27709Orientation.signs box27709_9_gram21_run0 0 0 1 9 (182039151958408) false = box27709_9_gram21_left := by decide +kernel

private def box27709_9_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27709Orientation.signs box27709_9_gram21_run0 0 0 1 9 (182039151958408) true).map Grid.toRows)
private def box27709_9_gram21_right : Option (Grid 12) := box27709_9_gram21_rightRows.map Grid.ofRows
private theorem box27709_9_gram21_right_eq : splitChild? row27709Orientation.signs box27709_9_gram21_run0 0 0 1 9 (182039151958408) true = box27709_9_gram21_right := by decide +kernel

private def box27709_9_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27709_9_gram21_left.bind (run row27709Orientation.signs 32 0x92b6b296b2a192312130321092b6b296a1b53295b195b2a195315290219092b6b296a1b5b19595415341543121b0b210521092b6b296b195b09454914391b0915091953190314031))).map Grid.toRows)
private def box27709_9_gram22_run0 : Option (Grid 12) := box27709_9_gram22_run0Rows.map Grid.ofRows
private theorem box27709_9_gram22_run0_eq : (box27709_9_gram21_left.bind (run row27709Orientation.signs 32 0x92b6b296b2a192312130321092b6b296a1b53295b195b2a195315290219092b6b296a1b5b19595415341543121b0b210521092b6b296b195b09454914391b0915091953190314031)) = box27709_9_gram22_run0 := by decide +kernel

private def box27709_9_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27709_9_gram22_run0.bind (run row27709Orientation.signs 4 0x92b6b296b2a19231))).map Grid.toRows)
private def box27709_9_gram22_run32 : Option (Grid 12) := box27709_9_gram22_run32Rows.map Grid.ofRows
private theorem box27709_9_gram22_run32_eq : (box27709_9_gram22_run0.bind (run row27709Orientation.signs 4 0x92b6b296b2a19231)) = box27709_9_gram22_run32 := by decide +kernel

private theorem box27709_9_gram22_run : box27709_9_gram21_left.bind (run row27709Orientation.signs 36 0x92b6b296b2a192312130321092b6b296a1b53295b195b2a195315290219092b6b296a1b5b19595415341543121b0b210521092b6b296b195b09454914391b0915091953190314031) = box27709_9_gram22_run32 :=
  run_from_eq row27709Orientation.signs 32 4 0x92b6b296b2a192312130321092b6b296a1b53295b195b2a195315290219092b6b296a1b5b19595415341543121b0b210521092b6b296b195b09454914391b0915091953190314031 box27709_9_gram22_run0_eq (box27709_9_gram22_run32_eq)

def box27709_9_gram22 : Tree 12 := .close 36 0x92b6b296b2a192312130321092b6b296a1b53295b195b2a195315290219092b6b296a1b5b19595415341543121b0b210521092b6b296b195b09454914391b0915091953190314031
private theorem box27709_9_gram22_checked : box27709_9_gram22.checkToFrom row27709Orientation.signs (fun _ => false) box27709_9_gram21_left = true :=
  Tree.checkToFrom_close_eq box27709_9_gram22_run (by decide +kernel)

private def box27709_9_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27709_9_gram21_right.bind (run row27709Orientation.signs 1 0x9051))).map Grid.toRows)
private def box27709_9_gram23_run0 : Option (Grid 12) := box27709_9_gram23_run0Rows.map Grid.ofRows
private theorem box27709_9_gram23_run0_eq : (box27709_9_gram21_right.bind (run row27709Orientation.signs 1 0x9051)) = box27709_9_gram23_run0 := by decide +kernel

private theorem box27709_9_gram23_run : box27709_9_gram21_right.bind (run row27709Orientation.signs 1 0x9051) = box27709_9_gram23_run0 :=
  box27709_9_gram23_run0_eq

def box27709_9_gram23 : Tree 12 := .close 1 0x9051
private theorem box27709_9_gram23_checked : box27709_9_gram23.checkToFrom row27709Orientation.signs (fun _ => false) box27709_9_gram21_right = true :=
  Tree.checkToFrom_close_eq box27709_9_gram23_run (by decide +kernel)

def box27709_9_gram21 : Tree 12 := .split 11 0x92b6b26143512160531061b9b1955491439150919531 1 9 (182039151958408) box27709_9_gram22 box27709_9_gram23
private theorem box27709_9_gram21_checked : box27709_9_gram21.checkToFrom row27709Orientation.signs (fun _ => false) box27709_9_gram11_right = true :=
  Tree.checkToFrom_split_eq box27709_9_gram21_run box27709_9_gram21_left_eq box27709_9_gram21_right_eq box27709_9_gram22_checked box27709_9_gram23_checked

def box27709_9_gram11 : Tree 12 := .split 0 0x0 1 9 (165065889096051) box27709_9_gram12 box27709_9_gram21
private theorem box27709_9_gram11_checked : box27709_9_gram11.checkToFrom row27709Orientation.signs (fun _ => false) box27709_9_gram10_left = true :=
  Tree.checkToFrom_split_eq box27709_9_gram11_run box27709_9_gram11_left_eq box27709_9_gram11_right_eq box27709_9_gram12_checked box27709_9_gram21_checked

private def box27709_9_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27709_9_gram10_right.bind (run row27709Orientation.signs 14 0x21a721a6a1b5b185b8a4619464a1a481a45191ba61b971a8a1b5b841))).map Grid.toRows)
private def box27709_9_gram24_run0 : Option (Grid 12) := box27709_9_gram24_run0Rows.map Grid.ofRows
private theorem box27709_9_gram24_run0_eq : (box27709_9_gram10_right.bind (run row27709Orientation.signs 14 0x21a721a6a1b5b185b8a4619464a1a481a45191ba61b971a8a1b5b841)) = box27709_9_gram24_run0 := by decide +kernel

private theorem box27709_9_gram24_run : box27709_9_gram10_right.bind (run row27709Orientation.signs 14 0x21a721a6a1b5b185b8a4619464a1a481a45191ba61b971a8a1b5b841) = box27709_9_gram24_run0 :=
  box27709_9_gram24_run0_eq

def box27709_9_gram24 : Tree 12 := .close 14 0x21a721a6a1b5b185b8a4619464a1a481a45191ba61b971a8a1b5b841
private theorem box27709_9_gram24_checked : box27709_9_gram24.checkToFrom row27709Orientation.signs (fun _ => false) box27709_9_gram10_right = true :=
  Tree.checkToFrom_close_eq box27709_9_gram24_run (by decide +kernel)

def box27709_9_gram10 : Tree 12 := .split 1 0xb195 1 11 (73509967202729) box27709_9_gram11 box27709_9_gram24
private theorem box27709_9_gram10_checked : box27709_9_gram10.checkToFrom row27709Orientation.signs (fun _ => false) box27709_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box27709_9_gram10_run box27709_9_gram10_left_eq box27709_9_gram10_right_eq box27709_9_gram11_checked box27709_9_gram24_checked

def box27709_9_gram0 : Tree 12 := .split 7 0xb1a5b296a1b5b1a592b6b2965481 1 9 (127393702979731) box27709_9_gram1 box27709_9_gram10
private theorem box27709_9_gram0_checked : box27709_9_gram0.checkToFrom row27709Orientation.signs (fun _ => false) box27709_9_start = true :=
  Tree.checkToFrom_split_eq box27709_9_gram0_run box27709_9_gram0_left_eq box27709_9_gram0_right_eq box27709_9_gram1_checked box27709_9_gram10_checked

def box27709_9 : CoherenceTree 12 := .box box27709_9_gram0

theorem box27709_9_checked : box27709_9.withAngles row27709Pattern row27709Orientation.signs row27709Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27709Pattern) (s := row27709Orientation.signs) (cuts := row27709Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box27709_9_gram0)
    box27709_9_start_eq box27709_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
