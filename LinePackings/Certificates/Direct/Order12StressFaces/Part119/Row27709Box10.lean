module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27709Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27709Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27709 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27709_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27709Pattern row27709Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box27709_10_start : Option (Grid 12) := box27709_10_startRows.map Grid.ofRows
private theorem box27709_10_start_eq : (some (angleStart row27709Pattern row27709Cuts (208959985835573, 209329421742506))) = box27709_10_start := by decide +kernel

private def box27709_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27709_10_start.bind (run row27709Orientation.signs 6 0xb29692b6b296b39792b671b4))).map Grid.toRows)
private def box27709_10_gram0_run0 : Option (Grid 12) := box27709_10_gram0_run0Rows.map Grid.ofRows
private theorem box27709_10_gram0_run0_eq : (box27709_10_start.bind (run row27709Orientation.signs 6 0xb29692b6b296b39792b671b4)) = box27709_10_gram0_run0 := by decide +kernel

private theorem box27709_10_gram0_run : box27709_10_start.bind (run row27709Orientation.signs 6 0xb29692b6b296b39792b671b4) = box27709_10_gram0_run0 :=
  box27709_10_gram0_run0_eq

private def box27709_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27709Orientation.signs box27709_10_gram0_run0 0 0 1 9 (126587037229733) false).map Grid.toRows)
private def box27709_10_gram0_left : Option (Grid 12) := box27709_10_gram0_leftRows.map Grid.ofRows
private theorem box27709_10_gram0_left_eq : splitChild? row27709Orientation.signs box27709_10_gram0_run0 0 0 1 9 (126587037229733) false = box27709_10_gram0_left := by decide +kernel

private def box27709_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27709Orientation.signs box27709_10_gram0_run0 0 0 1 9 (126587037229733) true).map Grid.toRows)
private def box27709_10_gram0_right : Option (Grid 12) := box27709_10_gram0_rightRows.map Grid.ofRows
private theorem box27709_10_gram0_right_eq : splitChild? row27709Orientation.signs box27709_10_gram0_run0 0 0 1 9 (126587037229733) true = box27709_10_gram0_right := by decide +kernel

private def box27709_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27709_10_gram0_left.bind (run row27709Orientation.signs 3 0x9140b1747193))).map Grid.toRows)
private def box27709_10_gram1_run0 : Option (Grid 12) := box27709_10_gram1_run0Rows.map Grid.ofRows
private theorem box27709_10_gram1_run0_eq : (box27709_10_gram0_left.bind (run row27709Orientation.signs 3 0x9140b1747193)) = box27709_10_gram1_run0 := by decide +kernel

private theorem box27709_10_gram1_run : box27709_10_gram0_left.bind (run row27709Orientation.signs 3 0x9140b1747193) = box27709_10_gram1_run0 :=
  box27709_10_gram1_run0_eq

private def box27709_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27709Orientation.signs box27709_10_gram1_run0 0 0 1 11 (91949558219977) false).map Grid.toRows)
private def box27709_10_gram1_left : Option (Grid 12) := box27709_10_gram1_leftRows.map Grid.ofRows
private theorem box27709_10_gram1_left_eq : splitChild? row27709Orientation.signs box27709_10_gram1_run0 0 0 1 11 (91949558219977) false = box27709_10_gram1_left := by decide +kernel

private def box27709_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27709Orientation.signs box27709_10_gram1_run0 0 0 1 11 (91949558219977) true).map Grid.toRows)
private def box27709_10_gram1_right : Option (Grid 12) := box27709_10_gram1_rightRows.map Grid.ofRows
private theorem box27709_10_gram1_right_eq : splitChild? row27709Orientation.signs box27709_10_gram1_run0 0 0 1 11 (91949558219977) true = box27709_10_gram1_right := by decide +kernel

private theorem box27709_10_gram2_run : box27709_10_gram1_left.bind (run row27709Orientation.signs 0 0x0) = box27709_10_gram1_left :=
  run_from_zero row27709Orientation.signs 0 box27709_10_gram1_left

private def box27709_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27709Orientation.signs box27709_10_gram1_left 0 0 1 9 (92392158750762) false).map Grid.toRows)
private def box27709_10_gram2_left : Option (Grid 12) := box27709_10_gram2_leftRows.map Grid.ofRows
private theorem box27709_10_gram2_left_eq : splitChild? row27709Orientation.signs box27709_10_gram1_left 0 0 1 9 (92392158750762) false = box27709_10_gram2_left := by decide +kernel

private def box27709_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27709Orientation.signs box27709_10_gram1_left 0 0 1 9 (92392158750762) true).map Grid.toRows)
private def box27709_10_gram2_right : Option (Grid 12) := box27709_10_gram2_rightRows.map Grid.ofRows
private theorem box27709_10_gram2_right_eq : splitChild? row27709Orientation.signs box27709_10_gram1_left 0 0 1 9 (92392158750762) true = box27709_10_gram2_right := by decide +kernel

private def box27709_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27709_10_gram2_left.bind (run row27709Orientation.signs 3 0x985198419831))).map Grid.toRows)
private def box27709_10_gram3_run0 : Option (Grid 12) := box27709_10_gram3_run0Rows.map Grid.ofRows
private theorem box27709_10_gram3_run0_eq : (box27709_10_gram2_left.bind (run row27709Orientation.signs 3 0x985198419831)) = box27709_10_gram3_run0 := by decide +kernel

private theorem box27709_10_gram3_run : box27709_10_gram2_left.bind (run row27709Orientation.signs 3 0x985198419831) = box27709_10_gram3_run0 :=
  box27709_10_gram3_run0_eq

def box27709_10_gram3 : Tree 12 := .close 3 0x985198419831
private theorem box27709_10_gram3_checked : box27709_10_gram3.checkToFrom row27709Orientation.signs (fun _ => false) box27709_10_gram2_left = true :=
  Tree.checkToFrom_close_eq box27709_10_gram3_run (by decide +kernel)

private def box27709_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27709_10_gram2_right.bind (run row27709Orientation.signs 7 0x21303210213032a6a38773414391))).map Grid.toRows)
private def box27709_10_gram4_run0 : Option (Grid 12) := box27709_10_gram4_run0Rows.map Grid.ofRows
private theorem box27709_10_gram4_run0_eq : (box27709_10_gram2_right.bind (run row27709Orientation.signs 7 0x21303210213032a6a38773414391)) = box27709_10_gram4_run0 := by decide +kernel

private theorem box27709_10_gram4_run : box27709_10_gram2_right.bind (run row27709Orientation.signs 7 0x21303210213032a6a38773414391) = box27709_10_gram4_run0 :=
  box27709_10_gram4_run0_eq

private def box27709_10_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27709Orientation.signs box27709_10_gram4_run0 0 0 1 11 (60363960239343) false).map Grid.toRows)
private def box27709_10_gram4_left : Option (Grid 12) := box27709_10_gram4_leftRows.map Grid.ofRows
private theorem box27709_10_gram4_left_eq : splitChild? row27709Orientation.signs box27709_10_gram4_run0 0 0 1 11 (60363960239343) false = box27709_10_gram4_left := by decide +kernel

private def box27709_10_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27709Orientation.signs box27709_10_gram4_run0 0 0 1 11 (60363960239343) true).map Grid.toRows)
private def box27709_10_gram4_right : Option (Grid 12) := box27709_10_gram4_rightRows.map Grid.ofRows
private theorem box27709_10_gram4_right_eq : splitChild? row27709Orientation.signs box27709_10_gram4_run0 0 0 1 11 (60363960239343) true = box27709_10_gram4_right := by decide +kernel

private def box27709_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27709_10_gram4_left.bind (run row27709Orientation.signs 2 0xa1b53210))).map Grid.toRows)
private def box27709_10_gram5_run0 : Option (Grid 12) := box27709_10_gram5_run0Rows.map Grid.ofRows
private theorem box27709_10_gram5_run0_eq : (box27709_10_gram4_left.bind (run row27709Orientation.signs 2 0xa1b53210)) = box27709_10_gram5_run0 := by decide +kernel

private theorem box27709_10_gram5_run : box27709_10_gram4_left.bind (run row27709Orientation.signs 2 0xa1b53210) = box27709_10_gram5_run0 :=
  box27709_10_gram5_run0_eq

private def box27709_10_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27709Orientation.signs box27709_10_gram5_run0 0 0 1 9 (109489597990247) false).map Grid.toRows)
private def box27709_10_gram5_left : Option (Grid 12) := box27709_10_gram5_leftRows.map Grid.ofRows
private theorem box27709_10_gram5_left_eq : splitChild? row27709Orientation.signs box27709_10_gram5_run0 0 0 1 9 (109489597990247) false = box27709_10_gram5_left := by decide +kernel

private def box27709_10_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27709Orientation.signs box27709_10_gram5_run0 0 0 1 9 (109489597990247) true).map Grid.toRows)
private def box27709_10_gram5_right : Option (Grid 12) := box27709_10_gram5_rightRows.map Grid.ofRows
private theorem box27709_10_gram5_right_eq : splitChild? row27709Orientation.signs box27709_10_gram5_run0 0 0 1 9 (109489597990247) true = box27709_10_gram5_right := by decide +kernel

private def box27709_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27709_10_gram5_left.bind (run row27709Orientation.signs 4 0x312021a661b96193))).map Grid.toRows)
private def box27709_10_gram6_run0 : Option (Grid 12) := box27709_10_gram6_run0Rows.map Grid.ofRows
private theorem box27709_10_gram6_run0_eq : (box27709_10_gram5_left.bind (run row27709Orientation.signs 4 0x312021a661b96193)) = box27709_10_gram6_run0 := by decide +kernel

private theorem box27709_10_gram6_run : box27709_10_gram5_left.bind (run row27709Orientation.signs 4 0x312021a661b96193) = box27709_10_gram6_run0 :=
  box27709_10_gram6_run0_eq

def box27709_10_gram6 : Tree 12 := .close 4 0x312021a661b96193
private theorem box27709_10_gram6_checked : box27709_10_gram6.checkToFrom row27709Orientation.signs (fun _ => false) box27709_10_gram5_left = true :=
  Tree.checkToFrom_close_eq box27709_10_gram6_run (by decide +kernel)

private def box27709_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27709_10_gram5_right.bind (run row27709Orientation.signs 28 0x902121909120921092b621a6a162b2612130321061b9619461a264312130321032a6619461a22130a38732a6734161b9a387738443919031))).map Grid.toRows)
private def box27709_10_gram7_run0 : Option (Grid 12) := box27709_10_gram7_run0Rows.map Grid.ofRows
private theorem box27709_10_gram7_run0_eq : (box27709_10_gram5_right.bind (run row27709Orientation.signs 28 0x902121909120921092b621a6a162b2612130321061b9619461a264312130321032a6619461a22130a38732a6734161b9a387738443919031)) = box27709_10_gram7_run0 := by decide +kernel

private theorem box27709_10_gram7_run : box27709_10_gram5_right.bind (run row27709Orientation.signs 28 0x902121909120921092b621a6a162b2612130321061b9619461a264312130321032a6619461a22130a38732a6734161b9a387738443919031) = box27709_10_gram7_run0 :=
  box27709_10_gram7_run0_eq

def box27709_10_gram7 : Tree 12 := .close 28 0x902121909120921092b621a6a162b2612130321061b9619461a264312130321032a6619461a22130a38732a6734161b9a387738443919031
private theorem box27709_10_gram7_checked : box27709_10_gram7.checkToFrom row27709Orientation.signs (fun _ => false) box27709_10_gram5_right = true :=
  Tree.checkToFrom_close_eq box27709_10_gram7_run (by decide +kernel)

def box27709_10_gram5 : Tree 12 := .split 2 0xa1b53210 1 9 (109489597990247) box27709_10_gram6 box27709_10_gram7
private theorem box27709_10_gram5_checked : box27709_10_gram5.checkToFrom row27709Orientation.signs (fun _ => false) box27709_10_gram4_left = true :=
  Tree.checkToFrom_split_eq box27709_10_gram5_run box27709_10_gram5_left_eq box27709_10_gram5_right_eq box27709_10_gram6_checked box27709_10_gram7_checked

private def box27709_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27709_10_gram4_right.bind (run row27709Orientation.signs 13 0xb296b2a192a1a94121a792b6a1b5b185b8a1b2a171a8a1b5b841))).map Grid.toRows)
private def box27709_10_gram8_run0 : Option (Grid 12) := box27709_10_gram8_run0Rows.map Grid.ofRows
private theorem box27709_10_gram8_run0_eq : (box27709_10_gram4_right.bind (run row27709Orientation.signs 13 0xb296b2a192a1a94121a792b6a1b5b185b8a1b2a171a8a1b5b841)) = box27709_10_gram8_run0 := by decide +kernel

private theorem box27709_10_gram8_run : box27709_10_gram4_right.bind (run row27709Orientation.signs 13 0xb296b2a192a1a94121a792b6a1b5b185b8a1b2a171a8a1b5b841) = box27709_10_gram8_run0 :=
  box27709_10_gram8_run0_eq

def box27709_10_gram8 : Tree 12 := .close 13 0xb296b2a192a1a94121a792b6a1b5b185b8a1b2a171a8a1b5b841
private theorem box27709_10_gram8_checked : box27709_10_gram8.checkToFrom row27709Orientation.signs (fun _ => false) box27709_10_gram4_right = true :=
  Tree.checkToFrom_close_eq box27709_10_gram8_run (by decide +kernel)

def box27709_10_gram4 : Tree 12 := .split 7 0x21303210213032a6a38773414391 1 11 (60363960239343) box27709_10_gram5 box27709_10_gram8
private theorem box27709_10_gram4_checked : box27709_10_gram4.checkToFrom row27709Orientation.signs (fun _ => false) box27709_10_gram2_right = true :=
  Tree.checkToFrom_split_eq box27709_10_gram4_run box27709_10_gram4_left_eq box27709_10_gram4_right_eq box27709_10_gram5_checked box27709_10_gram8_checked

def box27709_10_gram2 : Tree 12 := .split 0 0x0 1 9 (92392158750762) box27709_10_gram3 box27709_10_gram4
private theorem box27709_10_gram2_checked : box27709_10_gram2.checkToFrom row27709Orientation.signs (fun _ => false) box27709_10_gram1_left = true :=
  Tree.checkToFrom_split_eq box27709_10_gram2_run box27709_10_gram2_left_eq box27709_10_gram2_right_eq box27709_10_gram3_checked box27709_10_gram4_checked

private def box27709_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27709_10_gram1_right.bind (run row27709Orientation.signs 8 0x71bab1a871a8a1b581b5b184b851b841))).map Grid.toRows)
private def box27709_10_gram9_run0 : Option (Grid 12) := box27709_10_gram9_run0Rows.map Grid.ofRows
private theorem box27709_10_gram9_run0_eq : (box27709_10_gram1_right.bind (run row27709Orientation.signs 8 0x71bab1a871a8a1b581b5b184b851b841)) = box27709_10_gram9_run0 := by decide +kernel

private theorem box27709_10_gram9_run : box27709_10_gram1_right.bind (run row27709Orientation.signs 8 0x71bab1a871a8a1b581b5b184b851b841) = box27709_10_gram9_run0 :=
  box27709_10_gram9_run0_eq

def box27709_10_gram9 : Tree 12 := .close 8 0x71bab1a871a8a1b581b5b184b851b841
private theorem box27709_10_gram9_checked : box27709_10_gram9.checkToFrom row27709Orientation.signs (fun _ => false) box27709_10_gram1_right = true :=
  Tree.checkToFrom_close_eq box27709_10_gram9_run (by decide +kernel)

def box27709_10_gram1 : Tree 12 := .split 3 0x9140b1747193 1 11 (91949558219977) box27709_10_gram2 box27709_10_gram9
private theorem box27709_10_gram1_checked : box27709_10_gram1.checkToFrom row27709Orientation.signs (fun _ => false) box27709_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box27709_10_gram1_run box27709_10_gram1_left_eq box27709_10_gram1_right_eq box27709_10_gram2_checked box27709_10_gram9_checked

private def box27709_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27709_10_gram0_right.bind (run row27709Orientation.signs 1 0xb195))).map Grid.toRows)
private def box27709_10_gram10_run0 : Option (Grid 12) := box27709_10_gram10_run0Rows.map Grid.ofRows
private theorem box27709_10_gram10_run0_eq : (box27709_10_gram0_right.bind (run row27709Orientation.signs 1 0xb195)) = box27709_10_gram10_run0 := by decide +kernel

private theorem box27709_10_gram10_run : box27709_10_gram0_right.bind (run row27709Orientation.signs 1 0xb195) = box27709_10_gram10_run0 :=
  box27709_10_gram10_run0_eq

private def box27709_10_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27709Orientation.signs box27709_10_gram10_run0 0 0 1 11 (74230384269230) false).map Grid.toRows)
private def box27709_10_gram10_left : Option (Grid 12) := box27709_10_gram10_leftRows.map Grid.ofRows
private theorem box27709_10_gram10_left_eq : splitChild? row27709Orientation.signs box27709_10_gram10_run0 0 0 1 11 (74230384269230) false = box27709_10_gram10_left := by decide +kernel

private def box27709_10_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27709Orientation.signs box27709_10_gram10_run0 0 0 1 11 (74230384269230) true).map Grid.toRows)
private def box27709_10_gram10_right : Option (Grid 12) := box27709_10_gram10_rightRows.map Grid.ofRows
private theorem box27709_10_gram10_right_eq : splitChild? row27709Orientation.signs box27709_10_gram10_run0 0 0 1 11 (74230384269230) true = box27709_10_gram10_right := by decide +kernel

private theorem box27709_10_gram11_run : box27709_10_gram10_left.bind (run row27709Orientation.signs 0 0x0) = box27709_10_gram10_left :=
  run_from_zero row27709Orientation.signs 0 box27709_10_gram10_left

private def box27709_10_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27709Orientation.signs box27709_10_gram10_left 0 0 1 9 (164184541844309) false).map Grid.toRows)
private def box27709_10_gram11_left : Option (Grid 12) := box27709_10_gram11_leftRows.map Grid.ofRows
private theorem box27709_10_gram11_left_eq : splitChild? row27709Orientation.signs box27709_10_gram10_left 0 0 1 9 (164184541844309) false = box27709_10_gram11_left := by decide +kernel

private def box27709_10_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27709Orientation.signs box27709_10_gram10_left 0 0 1 9 (164184541844309) true).map Grid.toRows)
private def box27709_10_gram11_right : Option (Grid 12) := box27709_10_gram11_rightRows.map Grid.ofRows
private theorem box27709_10_gram11_right_eq : splitChild? row27709Orientation.signs box27709_10_gram10_left 0 0 1 9 (164184541844309) true = box27709_10_gram11_right := by decide +kernel

private theorem box27709_10_gram12_run : box27709_10_gram11_left.bind (run row27709Orientation.signs 0 0x0) = box27709_10_gram11_left :=
  run_from_zero row27709Orientation.signs 0 box27709_10_gram11_left

private def box27709_10_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27709Orientation.signs box27709_10_gram11_left 0 0 1 11 (51504373263970) false).map Grid.toRows)
private def box27709_10_gram12_left : Option (Grid 12) := box27709_10_gram12_leftRows.map Grid.ofRows
private theorem box27709_10_gram12_left_eq : splitChild? row27709Orientation.signs box27709_10_gram11_left 0 0 1 11 (51504373263970) false = box27709_10_gram12_left := by decide +kernel

private def box27709_10_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27709Orientation.signs box27709_10_gram11_left 0 0 1 11 (51504373263970) true).map Grid.toRows)
private def box27709_10_gram12_right : Option (Grid 12) := box27709_10_gram12_rightRows.map Grid.ofRows
private theorem box27709_10_gram12_right_eq : splitChild? row27709Orientation.signs box27709_10_gram11_left 0 0 1 11 (51504373263970) true = box27709_10_gram12_right := by decide +kernel

private theorem box27709_10_gram13_run : box27709_10_gram12_left.bind (run row27709Orientation.signs 0 0x0) = box27709_10_gram12_left :=
  run_from_zero row27709Orientation.signs 0 box27709_10_gram12_left

private def box27709_10_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27709Orientation.signs box27709_10_gram12_left 0 0 1 9 (145385789537021) false).map Grid.toRows)
private def box27709_10_gram13_left : Option (Grid 12) := box27709_10_gram13_leftRows.map Grid.ofRows
private theorem box27709_10_gram13_left_eq : splitChild? row27709Orientation.signs box27709_10_gram12_left 0 0 1 9 (145385789537021) false = box27709_10_gram13_left := by decide +kernel

private def box27709_10_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27709Orientation.signs box27709_10_gram12_left 0 0 1 9 (145385789537021) true).map Grid.toRows)
private def box27709_10_gram13_right : Option (Grid 12) := box27709_10_gram13_rightRows.map Grid.ofRows
private theorem box27709_10_gram13_right_eq : splitChild? row27709Orientation.signs box27709_10_gram12_left 0 0 1 9 (145385789537021) true = box27709_10_gram13_right := by decide +kernel

private def box27709_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27709_10_gram13_left.bind (run row27709Orientation.signs 1 0x4391))).map Grid.toRows)
private def box27709_10_gram14_run0 : Option (Grid 12) := box27709_10_gram14_run0Rows.map Grid.ofRows
private theorem box27709_10_gram14_run0_eq : (box27709_10_gram13_left.bind (run row27709Orientation.signs 1 0x4391)) = box27709_10_gram14_run0 := by decide +kernel

private theorem box27709_10_gram14_run : box27709_10_gram13_left.bind (run row27709Orientation.signs 1 0x4391) = box27709_10_gram14_run0 :=
  box27709_10_gram14_run0_eq

private def box27709_10_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27709Orientation.signs box27709_10_gram14_run0 0 0 1 11 (40141367761340) false).map Grid.toRows)
private def box27709_10_gram14_left : Option (Grid 12) := box27709_10_gram14_leftRows.map Grid.ofRows
private theorem box27709_10_gram14_left_eq : splitChild? row27709Orientation.signs box27709_10_gram14_run0 0 0 1 11 (40141367761340) false = box27709_10_gram14_left := by decide +kernel

private def box27709_10_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27709Orientation.signs box27709_10_gram14_run0 0 0 1 11 (40141367761340) true).map Grid.toRows)
private def box27709_10_gram14_right : Option (Grid 12) := box27709_10_gram14_rightRows.map Grid.ofRows
private theorem box27709_10_gram14_right_eq : splitChild? row27709Orientation.signs box27709_10_gram14_run0 0 0 1 11 (40141367761340) true = box27709_10_gram14_right := by decide +kernel

private def box27709_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27709_10_gram14_left.bind (run row27709Orientation.signs 11 0x312032a621a6a36163b961b9a1b5619464b3b391b341))).map Grid.toRows)
private def box27709_10_gram15_run0 : Option (Grid 12) := box27709_10_gram15_run0Rows.map Grid.ofRows
private theorem box27709_10_gram15_run0_eq : (box27709_10_gram14_left.bind (run row27709Orientation.signs 11 0x312032a621a6a36163b961b9a1b5619464b3b391b341)) = box27709_10_gram15_run0 := by decide +kernel

private theorem box27709_10_gram15_run : box27709_10_gram14_left.bind (run row27709Orientation.signs 11 0x312032a621a6a36163b961b9a1b5619464b3b391b341) = box27709_10_gram15_run0 :=
  box27709_10_gram15_run0_eq

def box27709_10_gram15 : Tree 12 := .close 11 0x312032a621a6a36163b961b9a1b5619464b3b391b341
private theorem box27709_10_gram15_checked : box27709_10_gram15.checkToFrom row27709Orientation.signs (fun _ => false) box27709_10_gram14_left = true :=
  Tree.checkToFrom_close_eq box27709_10_gram15_run (by decide +kernel)

private def box27709_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27709_10_gram14_right.bind (run row27709Orientation.signs 17 0x21b6619464a26492b2a142a142a721a7a48792b6a4b184b1b8a1b2a171a821a7a1b5))).map Grid.toRows)
private def box27709_10_gram16_run0 : Option (Grid 12) := box27709_10_gram16_run0Rows.map Grid.ofRows
private theorem box27709_10_gram16_run0_eq : (box27709_10_gram14_right.bind (run row27709Orientation.signs 17 0x21b6619464a26492b2a142a142a721a7a48792b6a4b184b1b8a1b2a171a821a7a1b5)) = box27709_10_gram16_run0 := by decide +kernel

private theorem box27709_10_gram16_run : box27709_10_gram14_right.bind (run row27709Orientation.signs 17 0x21b6619464a26492b2a142a142a721a7a48792b6a4b184b1b8a1b2a171a821a7a1b5) = box27709_10_gram16_run0 :=
  box27709_10_gram16_run0_eq

def box27709_10_gram16 : Tree 12 := .close 17 0x21b6619464a26492b2a142a142a721a7a48792b6a4b184b1b8a1b2a171a821a7a1b5
private theorem box27709_10_gram16_checked : box27709_10_gram16.checkToFrom row27709Orientation.signs (fun _ => false) box27709_10_gram14_right = true :=
  Tree.checkToFrom_close_eq box27709_10_gram16_run (by decide +kernel)

def box27709_10_gram14 : Tree 12 := .split 1 0x4391 1 11 (40141367761340) box27709_10_gram15 box27709_10_gram16
private theorem box27709_10_gram14_checked : box27709_10_gram14.checkToFrom row27709Orientation.signs (fun _ => false) box27709_10_gram13_left = true :=
  Tree.checkToFrom_split_eq box27709_10_gram14_run box27709_10_gram14_left_eq box27709_10_gram14_right_eq box27709_10_gram15_checked box27709_10_gram16_checked

private def box27709_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27709_10_gram13_right.bind (run row27709Orientation.signs 8 0x6194b09464b3b341403161b943919031))).map Grid.toRows)
private def box27709_10_gram17_run0 : Option (Grid 12) := box27709_10_gram17_run0Rows.map Grid.ofRows
private theorem box27709_10_gram17_run0_eq : (box27709_10_gram13_right.bind (run row27709Orientation.signs 8 0x6194b09464b3b341403161b943919031)) = box27709_10_gram17_run0 := by decide +kernel

private theorem box27709_10_gram17_run : box27709_10_gram13_right.bind (run row27709Orientation.signs 8 0x6194b09464b3b341403161b943919031) = box27709_10_gram17_run0 :=
  box27709_10_gram17_run0_eq

private def box27709_10_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27709Orientation.signs box27709_10_gram17_run0 0 0 1 11 (40141367761340) false).map Grid.toRows)
private def box27709_10_gram17_left : Option (Grid 12) := box27709_10_gram17_leftRows.map Grid.ofRows
private theorem box27709_10_gram17_left_eq : splitChild? row27709Orientation.signs box27709_10_gram17_run0 0 0 1 11 (40141367761340) false = box27709_10_gram17_left := by decide +kernel

private def box27709_10_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27709Orientation.signs box27709_10_gram17_run0 0 0 1 11 (40141367761340) true).map Grid.toRows)
private def box27709_10_gram17_right : Option (Grid 12) := box27709_10_gram17_rightRows.map Grid.ofRows
private theorem box27709_10_gram17_right_eq : splitChild? row27709Orientation.signs box27709_10_gram17_run0 0 0 1 11 (40141367761340) true = box27709_10_gram17_right := by decide +kernel

private def box27709_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27709_10_gram17_left.bind (run row27709Orientation.signs 32 0x913232912130321092b6b2a13291b261219092b6b2a1b26121902130321092b632a6619464b1b2a1b26121303210a38732a6a36173a8a38773a8619464b1a361216061b9a1b56194609464b1))).map Grid.toRows)
private def box27709_10_gram18_run0 : Option (Grid 12) := box27709_10_gram18_run0Rows.map Grid.ofRows
private theorem box27709_10_gram18_run0_eq : (box27709_10_gram17_left.bind (run row27709Orientation.signs 32 0x913232912130321092b6b2a13291b261219092b6b2a1b26121902130321092b632a6619464b1b2a1b26121303210a38732a6a36173a8a38773a8619464b1a361216061b9a1b56194609464b1)) = box27709_10_gram18_run0 := by decide +kernel

private def box27709_10_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27709_10_gram18_run0.bind (run row27709Orientation.signs 6 0x913232912130321092b6b2a1))).map Grid.toRows)
private def box27709_10_gram18_run32 : Option (Grid 12) := box27709_10_gram18_run32Rows.map Grid.ofRows
private theorem box27709_10_gram18_run32_eq : (box27709_10_gram18_run0.bind (run row27709Orientation.signs 6 0x913232912130321092b6b2a1)) = box27709_10_gram18_run32 := by decide +kernel

private theorem box27709_10_gram18_run : box27709_10_gram17_left.bind (run row27709Orientation.signs 38 0x913232912130321092b6b2a13291b261219092b6b2a1b26121902130321092b632a6619464b1b2a1b26121303210a38732a6a36173a8a38773a8619464b1a361216061b9a1b56194609464b1) = box27709_10_gram18_run32 :=
  run_from_eq row27709Orientation.signs 32 6 0x913232912130321092b6b2a13291b261219092b6b2a1b26121902130321092b632a6619464b1b2a1b26121303210a38732a6a36173a8a38773a8619464b1a361216061b9a1b56194609464b1 box27709_10_gram18_run0_eq (box27709_10_gram18_run32_eq)

def box27709_10_gram18 : Tree 12 := .close 38 0x913232912130321092b6b2a13291b261219092b6b2a1b26121902130321092b632a6619464b1b2a1b26121303210a38732a6a36173a8a38773a8619464b1a361216061b9a1b56194609464b1
private theorem box27709_10_gram18_checked : box27709_10_gram18.checkToFrom row27709Orientation.signs (fun _ => false) box27709_10_gram17_left = true :=
  Tree.checkToFrom_close_eq box27709_10_gram18_run (by decide +kernel)

private def box27709_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27709_10_gram17_right.bind (run row27709Orientation.signs 17 0x9321321021a792b621a66194a6b164b1b2a121b061b971a8a1b5619464b3b091b341))).map Grid.toRows)
private def box27709_10_gram19_run0 : Option (Grid 12) := box27709_10_gram19_run0Rows.map Grid.ofRows
private theorem box27709_10_gram19_run0_eq : (box27709_10_gram17_right.bind (run row27709Orientation.signs 17 0x9321321021a792b621a66194a6b164b1b2a121b061b971a8a1b5619464b3b091b341)) = box27709_10_gram19_run0 := by decide +kernel

private theorem box27709_10_gram19_run : box27709_10_gram17_right.bind (run row27709Orientation.signs 17 0x9321321021a792b621a66194a6b164b1b2a121b061b971a8a1b5619464b3b091b341) = box27709_10_gram19_run0 :=
  box27709_10_gram19_run0_eq

def box27709_10_gram19 : Tree 12 := .close 17 0x9321321021a792b621a66194a6b164b1b2a121b061b971a8a1b5619464b3b091b341
private theorem box27709_10_gram19_checked : box27709_10_gram19.checkToFrom row27709Orientation.signs (fun _ => false) box27709_10_gram17_right = true :=
  Tree.checkToFrom_close_eq box27709_10_gram19_run (by decide +kernel)

def box27709_10_gram17 : Tree 12 := .split 8 0x6194b09464b3b341403161b943919031 1 11 (40141367761340) box27709_10_gram18 box27709_10_gram19
private theorem box27709_10_gram17_checked : box27709_10_gram17.checkToFrom row27709Orientation.signs (fun _ => false) box27709_10_gram13_right = true :=
  Tree.checkToFrom_split_eq box27709_10_gram17_run box27709_10_gram17_left_eq box27709_10_gram17_right_eq box27709_10_gram18_checked box27709_10_gram19_checked

def box27709_10_gram13 : Tree 12 := .split 0 0x0 1 9 (145385789537021) box27709_10_gram14 box27709_10_gram17
private theorem box27709_10_gram13_checked : box27709_10_gram13.checkToFrom row27709Orientation.signs (fun _ => false) box27709_10_gram12_left = true :=
  Tree.checkToFrom_split_eq box27709_10_gram13_run box27709_10_gram13_left_eq box27709_10_gram13_right_eq box27709_10_gram14_checked box27709_10_gram17_checked

private def box27709_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27709_10_gram12_right.bind (run row27709Orientation.signs 14 0x321021ba32b6b296b2a1b38121a792b6b8a1b2a171a821a7a1b571b4))).map Grid.toRows)
private def box27709_10_gram20_run0 : Option (Grid 12) := box27709_10_gram20_run0Rows.map Grid.ofRows
private theorem box27709_10_gram20_run0_eq : (box27709_10_gram12_right.bind (run row27709Orientation.signs 14 0x321021ba32b6b296b2a1b38121a792b6b8a1b2a171a821a7a1b571b4)) = box27709_10_gram20_run0 := by decide +kernel

private theorem box27709_10_gram20_run : box27709_10_gram12_right.bind (run row27709Orientation.signs 14 0x321021ba32b6b296b2a1b38121a792b6b8a1b2a171a821a7a1b571b4) = box27709_10_gram20_run0 :=
  box27709_10_gram20_run0_eq

def box27709_10_gram20 : Tree 12 := .close 14 0x321021ba32b6b296b2a1b38121a792b6b8a1b2a171a821a7a1b571b4
private theorem box27709_10_gram20_checked : box27709_10_gram20.checkToFrom row27709Orientation.signs (fun _ => false) box27709_10_gram12_right = true :=
  Tree.checkToFrom_close_eq box27709_10_gram20_run (by decide +kernel)

def box27709_10_gram12 : Tree 12 := .split 0 0x0 1 11 (51504373263970) box27709_10_gram13 box27709_10_gram20
private theorem box27709_10_gram12_checked : box27709_10_gram12.checkToFrom row27709Orientation.signs (fun _ => false) box27709_10_gram11_left = true :=
  Tree.checkToFrom_split_eq box27709_10_gram12_run box27709_10_gram12_left_eq box27709_10_gram12_right_eq box27709_10_gram13_checked box27709_10_gram20_checked

private def box27709_10_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27709_10_gram11_right.bind (run row27709Orientation.signs 14 0xb19595b1435161b992b6b19595b154914391b261b1959153216061b9))).map Grid.toRows)
private def box27709_10_gram21_run0 : Option (Grid 12) := box27709_10_gram21_run0Rows.map Grid.ofRows
private theorem box27709_10_gram21_run0_eq : (box27709_10_gram11_right.bind (run row27709Orientation.signs 14 0xb19595b1435161b992b6b19595b154914391b261b1959153216061b9)) = box27709_10_gram21_run0 := by decide +kernel

private theorem box27709_10_gram21_run : box27709_10_gram11_right.bind (run row27709Orientation.signs 14 0xb19595b1435161b992b6b19595b154914391b261b1959153216061b9) = box27709_10_gram21_run0 :=
  box27709_10_gram21_run0_eq

private def box27709_10_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27709Orientation.signs box27709_10_gram21_run0 0 0 1 9 (180745360649140) false).map Grid.toRows)
private def box27709_10_gram21_left : Option (Grid 12) := box27709_10_gram21_leftRows.map Grid.ofRows
private theorem box27709_10_gram21_left_eq : splitChild? row27709Orientation.signs box27709_10_gram21_run0 0 0 1 9 (180745360649140) false = box27709_10_gram21_left := by decide +kernel

private def box27709_10_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27709Orientation.signs box27709_10_gram21_run0 0 0 1 9 (180745360649140) true).map Grid.toRows)
private def box27709_10_gram21_right : Option (Grid 12) := box27709_10_gram21_rightRows.map Grid.ofRows
private theorem box27709_10_gram21_right_eq : splitChild? row27709Orientation.signs box27709_10_gram21_run0 0 0 1 9 (180745360649140) true = box27709_10_gram21_right := by decide +kernel

private def box27709_10_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27709_10_gram21_left.bind (run row27709Orientation.signs 32 0xb962b2a1b26192312130321092b6b296a1b53295b1956194953152902190b21092b6b2966495b19565b164b1534195316431543121b05310b210521061b992b6b296b1956194b09495b154914391b0915091b261643190314031))).map Grid.toRows)
private def box27709_10_gram22_run0 : Option (Grid 12) := box27709_10_gram22_run0Rows.map Grid.ofRows
private theorem box27709_10_gram22_run0_eq : (box27709_10_gram21_left.bind (run row27709Orientation.signs 32 0xb962b2a1b26192312130321092b6b296a1b53295b1956194953152902190b21092b6b2966495b19565b164b1534195316431543121b05310b210521061b992b6b296b1956194b09495b154914391b0915091b261643190314031)) = box27709_10_gram22_run0 := by decide +kernel

private def box27709_10_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27709_10_gram22_run0.bind (run row27709Orientation.signs 13 0xb962b2a1b26192312130321092b6b296a1b53295b19561949531))).map Grid.toRows)
private def box27709_10_gram22_run32 : Option (Grid 12) := box27709_10_gram22_run32Rows.map Grid.ofRows
private theorem box27709_10_gram22_run32_eq : (box27709_10_gram22_run0.bind (run row27709Orientation.signs 13 0xb962b2a1b26192312130321092b6b296a1b53295b19561949531)) = box27709_10_gram22_run32 := by decide +kernel

private theorem box27709_10_gram22_run : box27709_10_gram21_left.bind (run row27709Orientation.signs 45 0xb962b2a1b26192312130321092b6b296a1b53295b1956194953152902190b21092b6b2966495b19565b164b1534195316431543121b05310b210521061b992b6b296b1956194b09495b154914391b0915091b261643190314031) = box27709_10_gram22_run32 :=
  run_from_eq row27709Orientation.signs 32 13 0xb962b2a1b26192312130321092b6b296a1b53295b1956194953152902190b21092b6b2966495b19565b164b1534195316431543121b05310b210521061b992b6b296b1956194b09495b154914391b0915091b261643190314031 box27709_10_gram22_run0_eq (box27709_10_gram22_run32_eq)

def box27709_10_gram22 : Tree 12 := .close 45 0xb962b2a1b26192312130321092b6b296a1b53295b1956194953152902190b21092b6b2966495b19565b164b1534195316431543121b05310b210521061b992b6b296b1956194b09495b154914391b0915091b261643190314031
private theorem box27709_10_gram22_checked : box27709_10_gram22.checkToFrom row27709Orientation.signs (fun _ => false) box27709_10_gram21_left = true :=
  Tree.checkToFrom_close_eq box27709_10_gram22_run (by decide +kernel)

private def box27709_10_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27709_10_gram21_right.bind (run row27709Orientation.signs 1 0x9051))).map Grid.toRows)
private def box27709_10_gram23_run0 : Option (Grid 12) := box27709_10_gram23_run0Rows.map Grid.ofRows
private theorem box27709_10_gram23_run0_eq : (box27709_10_gram21_right.bind (run row27709Orientation.signs 1 0x9051)) = box27709_10_gram23_run0 := by decide +kernel

private theorem box27709_10_gram23_run : box27709_10_gram21_right.bind (run row27709Orientation.signs 1 0x9051) = box27709_10_gram23_run0 :=
  box27709_10_gram23_run0_eq

def box27709_10_gram23 : Tree 12 := .close 1 0x9051
private theorem box27709_10_gram23_checked : box27709_10_gram23.checkToFrom row27709Orientation.signs (fun _ => false) box27709_10_gram21_right = true :=
  Tree.checkToFrom_close_eq box27709_10_gram23_run (by decide +kernel)

def box27709_10_gram21 : Tree 12 := .split 14 0xb19595b1435161b992b6b19595b154914391b261b1959153216061b9 1 9 (180745360649140) box27709_10_gram22 box27709_10_gram23
private theorem box27709_10_gram21_checked : box27709_10_gram21.checkToFrom row27709Orientation.signs (fun _ => false) box27709_10_gram11_right = true :=
  Tree.checkToFrom_split_eq box27709_10_gram21_run box27709_10_gram21_left_eq box27709_10_gram21_right_eq box27709_10_gram22_checked box27709_10_gram23_checked

def box27709_10_gram11 : Tree 12 := .split 0 0x0 1 9 (164184541844309) box27709_10_gram12 box27709_10_gram21
private theorem box27709_10_gram11_checked : box27709_10_gram11.checkToFrom row27709Orientation.signs (fun _ => false) box27709_10_gram10_left = true :=
  Tree.checkToFrom_split_eq box27709_10_gram11_run box27709_10_gram11_left_eq box27709_10_gram11_right_eq box27709_10_gram12_checked box27709_10_gram21_checked

private def box27709_10_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27709_10_gram10_right.bind (run row27709Orientation.signs 19 0x9321321091ba21a792b621a6b296a1b5b1a5a9b1b2a161b971a821a792b6a1b591b471b4b291))).map Grid.toRows)
private def box27709_10_gram24_run0 : Option (Grid 12) := box27709_10_gram24_run0Rows.map Grid.ofRows
private theorem box27709_10_gram24_run0_eq : (box27709_10_gram10_right.bind (run row27709Orientation.signs 19 0x9321321091ba21a792b621a6b296a1b5b1a5a9b1b2a161b971a821a792b6a1b591b471b4b291)) = box27709_10_gram24_run0 := by decide +kernel

private theorem box27709_10_gram24_run : box27709_10_gram10_right.bind (run row27709Orientation.signs 19 0x9321321091ba21a792b621a6b296a1b5b1a5a9b1b2a161b971a821a792b6a1b591b471b4b291) = box27709_10_gram24_run0 :=
  box27709_10_gram24_run0_eq

def box27709_10_gram24 : Tree 12 := .close 19 0x9321321091ba21a792b621a6b296a1b5b1a5a9b1b2a161b971a821a792b6a1b591b471b4b291
private theorem box27709_10_gram24_checked : box27709_10_gram24.checkToFrom row27709Orientation.signs (fun _ => false) box27709_10_gram10_right = true :=
  Tree.checkToFrom_close_eq box27709_10_gram24_run (by decide +kernel)

def box27709_10_gram10 : Tree 12 := .split 1 0xb195 1 11 (74230384269230) box27709_10_gram11 box27709_10_gram24
private theorem box27709_10_gram10_checked : box27709_10_gram10.checkToFrom row27709Orientation.signs (fun _ => false) box27709_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box27709_10_gram10_run box27709_10_gram10_left_eq box27709_10_gram10_right_eq box27709_10_gram11_checked box27709_10_gram24_checked

def box27709_10_gram0 : Tree 12 := .split 6 0xb29692b6b296b39792b671b4 1 9 (126587037229733) box27709_10_gram1 box27709_10_gram10
private theorem box27709_10_gram0_checked : box27709_10_gram0.checkToFrom row27709Orientation.signs (fun _ => false) box27709_10_start = true :=
  Tree.checkToFrom_split_eq box27709_10_gram0_run box27709_10_gram0_left_eq box27709_10_gram0_right_eq box27709_10_gram1_checked box27709_10_gram10_checked

def box27709_10 : CoherenceTree 12 := .box box27709_10_gram0

theorem box27709_10_checked : box27709_10.withAngles row27709Pattern row27709Orientation.signs row27709Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27709Pattern) (s := row27709Orientation.signs) (cuts := row27709Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box27709_10_gram0)
    box27709_10_start_eq box27709_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
