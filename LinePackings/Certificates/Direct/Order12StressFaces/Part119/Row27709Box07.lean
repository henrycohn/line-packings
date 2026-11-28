module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27709Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27709Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27709 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27709_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27709Pattern row27709Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box27709_7_start : Option (Grid 12) := box27709_7_startRows.map Grid.ofRows
private theorem box27709_7_start_eq : (some (angleStart row27709Pattern row27709Cuts (207851678114774, 208221114021707))) = box27709_7_start := by decide +kernel

private def box27709_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27709_7_start.bind (run row27709Orientation.signs 12 0x3210b1a52130321032a6b296a1b592b6b296918398535481))).map Grid.toRows)
private def box27709_7_gram0_run0 : Option (Grid 12) := box27709_7_gram0_run0Rows.map Grid.ofRows
private theorem box27709_7_gram0_run0_eq : (box27709_7_start.bind (run row27709Orientation.signs 12 0x3210b1a52130321032a6b296a1b592b6b296918398535481)) = box27709_7_gram0_run0 := by decide +kernel

private theorem box27709_7_gram0_run : box27709_7_start.bind (run row27709Orientation.signs 12 0x3210b1a52130321032a6b296a1b592b6b296918398535481) = box27709_7_gram0_run0 :=
  box27709_7_gram0_run0_eq

private def box27709_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27709Orientation.signs box27709_7_gram0_run0 0 0 1 9 (130789966081306) false).map Grid.toRows)
private def box27709_7_gram0_left : Option (Grid 12) := box27709_7_gram0_leftRows.map Grid.ofRows
private theorem box27709_7_gram0_left_eq : splitChild? row27709Orientation.signs box27709_7_gram0_run0 0 0 1 9 (130789966081306) false = box27709_7_gram0_left := by decide +kernel

private def box27709_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27709Orientation.signs box27709_7_gram0_run0 0 0 1 9 (130789966081306) true).map Grid.toRows)
private def box27709_7_gram0_right : Option (Grid 12) := box27709_7_gram0_rightRows.map Grid.ofRows
private theorem box27709_7_gram0_right_eq : splitChild? row27709Orientation.signs box27709_7_gram0_run0 0 0 1 9 (130789966081306) true = box27709_7_gram0_right := by decide +kernel

private theorem box27709_7_gram1_run : box27709_7_gram0_left.bind (run row27709Orientation.signs 0 0x0) = box27709_7_gram0_left :=
  run_from_zero row27709Orientation.signs 0 box27709_7_gram0_left

private def box27709_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27709Orientation.signs box27709_7_gram0_left 0 0 1 11 (89969325093667) false).map Grid.toRows)
private def box27709_7_gram1_left : Option (Grid 12) := box27709_7_gram1_leftRows.map Grid.ofRows
private theorem box27709_7_gram1_left_eq : splitChild? row27709Orientation.signs box27709_7_gram0_left 0 0 1 11 (89969325093667) false = box27709_7_gram1_left := by decide +kernel

private def box27709_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27709Orientation.signs box27709_7_gram0_left 0 0 1 11 (89969325093667) true).map Grid.toRows)
private def box27709_7_gram1_right : Option (Grid 12) := box27709_7_gram1_rightRows.map Grid.ofRows
private theorem box27709_7_gram1_right_eq : splitChild? row27709Orientation.signs box27709_7_gram0_left 0 0 1 11 (89969325093667) true = box27709_7_gram1_right := by decide +kernel

private theorem box27709_7_gram2_run : box27709_7_gram1_left.bind (run row27709Orientation.signs 0 0x0) = box27709_7_gram1_left :=
  run_from_zero row27709Orientation.signs 0 box27709_7_gram1_left

private def box27709_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27709Orientation.signs box27709_7_gram1_left 0 0 1 9 (93880410790864) false).map Grid.toRows)
private def box27709_7_gram2_left : Option (Grid 12) := box27709_7_gram2_leftRows.map Grid.ofRows
private theorem box27709_7_gram2_left_eq : splitChild? row27709Orientation.signs box27709_7_gram1_left 0 0 1 9 (93880410790864) false = box27709_7_gram2_left := by decide +kernel

private def box27709_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27709Orientation.signs box27709_7_gram1_left 0 0 1 9 (93880410790864) true).map Grid.toRows)
private def box27709_7_gram2_right : Option (Grid 12) := box27709_7_gram2_rightRows.map Grid.ofRows
private theorem box27709_7_gram2_right_eq : splitChild? row27709Orientation.signs box27709_7_gram1_left 0 0 1 9 (93880410790864) true = box27709_7_gram2_right := by decide +kernel

private def box27709_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27709_7_gram2_left.bind (run row27709Orientation.signs 3 0x985198419831))).map Grid.toRows)
private def box27709_7_gram3_run0 : Option (Grid 12) := box27709_7_gram3_run0Rows.map Grid.ofRows
private theorem box27709_7_gram3_run0_eq : (box27709_7_gram2_left.bind (run row27709Orientation.signs 3 0x985198419831)) = box27709_7_gram3_run0 := by decide +kernel

private theorem box27709_7_gram3_run : box27709_7_gram2_left.bind (run row27709Orientation.signs 3 0x985198419831) = box27709_7_gram3_run0 :=
  box27709_7_gram3_run0_eq

def box27709_7_gram3 : Tree 12 := .close 3 0x985198419831
private theorem box27709_7_gram3_checked : box27709_7_gram3.checkToFrom row27709Orientation.signs (fun _ => false) box27709_7_gram2_left = true :=
  Tree.checkToFrom_close_eq box27709_7_gram3_run (by decide +kernel)

private def box27709_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27709_7_gram2_right.bind (run row27709Orientation.signs 10 0x2130321021303210213032a6a387738443919031))).map Grid.toRows)
private def box27709_7_gram4_run0 : Option (Grid 12) := box27709_7_gram4_run0Rows.map Grid.ofRows
private theorem box27709_7_gram4_run0_eq : (box27709_7_gram2_right.bind (run row27709Orientation.signs 10 0x2130321021303210213032a6a387738443919031)) = box27709_7_gram4_run0 := by decide +kernel

private theorem box27709_7_gram4_run : box27709_7_gram2_right.bind (run row27709Orientation.signs 10 0x2130321021303210213032a6a387738443919031) = box27709_7_gram4_run0 :=
  box27709_7_gram4_run0_eq

private def box27709_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27709Orientation.signs box27709_7_gram4_run0 0 0 1 11 (57732647749382) false).map Grid.toRows)
private def box27709_7_gram4_left : Option (Grid 12) := box27709_7_gram4_leftRows.map Grid.ofRows
private theorem box27709_7_gram4_left_eq : splitChild? row27709Orientation.signs box27709_7_gram4_run0 0 0 1 11 (57732647749382) false = box27709_7_gram4_left := by decide +kernel

private def box27709_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27709Orientation.signs box27709_7_gram4_run0 0 0 1 11 (57732647749382) true).map Grid.toRows)
private def box27709_7_gram4_right : Option (Grid 12) := box27709_7_gram4_rightRows.map Grid.ofRows
private theorem box27709_7_gram4_right_eq : splitChild? row27709Orientation.signs box27709_7_gram4_run0 0 0 1 11 (57732647749382) true = box27709_7_gram4_right := by decide +kernel

private def box27709_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27709_7_gram4_left.bind (run row27709Orientation.signs 25 0xa192a972913292b13291b2612190321092b6b296619461a26492619242b1b2a14231219092b6b296b2a1219092b6b2a1a1b5))).map Grid.toRows)
private def box27709_7_gram5_run0 : Option (Grid 12) := box27709_7_gram5_run0Rows.map Grid.ofRows
private theorem box27709_7_gram5_run0_eq : (box27709_7_gram4_left.bind (run row27709Orientation.signs 25 0xa192a972913292b13291b2612190321092b6b296619461a26492619242b1b2a14231219092b6b296b2a1219092b6b2a1a1b5)) = box27709_7_gram5_run0 := by decide +kernel

private theorem box27709_7_gram5_run : box27709_7_gram4_left.bind (run row27709Orientation.signs 25 0xa192a972913292b13291b2612190321092b6b296619461a26492619242b1b2a14231219092b6b296b2a1219092b6b2a1a1b5) = box27709_7_gram5_run0 :=
  box27709_7_gram5_run0_eq

def box27709_7_gram5 : Tree 12 := .close 25 0xa192a972913292b13291b2612190321092b6b296619461a26492619242b1b2a14231219092b6b296b2a1219092b6b2a1a1b5
private theorem box27709_7_gram5_checked : box27709_7_gram5.checkToFrom row27709Orientation.signs (fun _ => false) box27709_7_gram4_left = true :=
  Tree.checkToFrom_close_eq box27709_7_gram5_run (by decide +kernel)

private def box27709_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27709_7_gram4_right.bind (run row27709Orientation.signs 18 0x9231321021a792b621a6a1b5b18561a461a2b8a164a1b2a1a481a45161b971a8a1b561b5))).map Grid.toRows)
private def box27709_7_gram6_run0 : Option (Grid 12) := box27709_7_gram6_run0Rows.map Grid.ofRows
private theorem box27709_7_gram6_run0_eq : (box27709_7_gram4_right.bind (run row27709Orientation.signs 18 0x9231321021a792b621a6a1b5b18561a461a2b8a164a1b2a1a481a45161b971a8a1b561b5)) = box27709_7_gram6_run0 := by decide +kernel

private theorem box27709_7_gram6_run : box27709_7_gram4_right.bind (run row27709Orientation.signs 18 0x9231321021a792b621a6a1b5b18561a461a2b8a164a1b2a1a481a45161b971a8a1b561b5) = box27709_7_gram6_run0 :=
  box27709_7_gram6_run0_eq

def box27709_7_gram6 : Tree 12 := .close 18 0x9231321021a792b621a6a1b5b18561a461a2b8a164a1b2a1a481a45161b971a8a1b561b5
private theorem box27709_7_gram6_checked : box27709_7_gram6.checkToFrom row27709Orientation.signs (fun _ => false) box27709_7_gram4_right = true :=
  Tree.checkToFrom_close_eq box27709_7_gram6_run (by decide +kernel)

def box27709_7_gram4 : Tree 12 := .split 10 0x2130321021303210213032a6a387738443919031 1 11 (57732647749382) box27709_7_gram5 box27709_7_gram6
private theorem box27709_7_gram4_checked : box27709_7_gram4.checkToFrom row27709Orientation.signs (fun _ => false) box27709_7_gram2_right = true :=
  Tree.checkToFrom_split_eq box27709_7_gram4_run box27709_7_gram4_left_eq box27709_7_gram4_right_eq box27709_7_gram5_checked box27709_7_gram6_checked

def box27709_7_gram2 : Tree 12 := .split 0 0x0 1 9 (93880410790864) box27709_7_gram3 box27709_7_gram4
private theorem box27709_7_gram2_checked : box27709_7_gram2.checkToFrom row27709Orientation.signs (fun _ => false) box27709_7_gram1_left = true :=
  Tree.checkToFrom_split_eq box27709_7_gram2_run box27709_7_gram2_left_eq box27709_7_gram2_right_eq box27709_7_gram3_checked box27709_7_gram4_checked

private def box27709_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27709_7_gram1_right.bind (run row27709Orientation.signs 7 0xb84181bab1a8a1b5b184b851b841))).map Grid.toRows)
private def box27709_7_gram7_run0 : Option (Grid 12) := box27709_7_gram7_run0Rows.map Grid.ofRows
private theorem box27709_7_gram7_run0_eq : (box27709_7_gram1_right.bind (run row27709Orientation.signs 7 0xb84181bab1a8a1b5b184b851b841)) = box27709_7_gram7_run0 := by decide +kernel

private theorem box27709_7_gram7_run : box27709_7_gram1_right.bind (run row27709Orientation.signs 7 0xb84181bab1a8a1b5b184b851b841) = box27709_7_gram7_run0 :=
  box27709_7_gram7_run0_eq

def box27709_7_gram7 : Tree 12 := .close 7 0xb84181bab1a8a1b5b184b851b841
private theorem box27709_7_gram7_checked : box27709_7_gram7.checkToFrom row27709Orientation.signs (fun _ => false) box27709_7_gram1_right = true :=
  Tree.checkToFrom_close_eq box27709_7_gram7_run (by decide +kernel)

def box27709_7_gram1 : Tree 12 := .split 0 0x0 1 11 (89969325093667) box27709_7_gram2 box27709_7_gram7
private theorem box27709_7_gram1_checked : box27709_7_gram1.checkToFrom row27709Orientation.signs (fun _ => false) box27709_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box27709_7_gram1_run box27709_7_gram1_left_eq box27709_7_gram1_right_eq box27709_7_gram2_checked box27709_7_gram7_checked

private def box27709_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27709_7_gram0_right.bind (run row27709Orientation.signs 1 0xb194))).map Grid.toRows)
private def box27709_7_gram8_run0 : Option (Grid 12) := box27709_7_gram8_run0Rows.map Grid.ofRows
private theorem box27709_7_gram8_run0_eq : (box27709_7_gram0_right.bind (run row27709Orientation.signs 1 0xb194)) = box27709_7_gram8_run0 := by decide +kernel

private theorem box27709_7_gram8_run : box27709_7_gram0_right.bind (run row27709Orientation.signs 1 0xb194) = box27709_7_gram8_run0 :=
  box27709_7_gram8_run0_eq

private def box27709_7_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27709Orientation.signs box27709_7_gram8_run0 0 0 1 11 (70441349927055) false).map Grid.toRows)
private def box27709_7_gram8_left : Option (Grid 12) := box27709_7_gram8_leftRows.map Grid.ofRows
private theorem box27709_7_gram8_left_eq : splitChild? row27709Orientation.signs box27709_7_gram8_run0 0 0 1 11 (70441349927055) false = box27709_7_gram8_left := by decide +kernel

private def box27709_7_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27709Orientation.signs box27709_7_gram8_run0 0 0 1 11 (70441349927055) true).map Grid.toRows)
private def box27709_7_gram8_right : Option (Grid 12) := box27709_7_gram8_rightRows.map Grid.ofRows
private theorem box27709_7_gram8_right_eq : splitChild? row27709Orientation.signs box27709_7_gram8_run0 0 0 1 11 (70441349927055) true = box27709_7_gram8_right := by decide +kernel

private theorem box27709_7_gram9_run : box27709_7_gram8_left.bind (run row27709Orientation.signs 0 0x0) = box27709_7_gram8_left :=
  run_from_zero row27709Orientation.signs 0 box27709_7_gram8_left

private def box27709_7_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27709Orientation.signs box27709_7_gram8_left 0 0 1 9 (167699521371748) false).map Grid.toRows)
private def box27709_7_gram9_left : Option (Grid 12) := box27709_7_gram9_leftRows.map Grid.ofRows
private theorem box27709_7_gram9_left_eq : splitChild? row27709Orientation.signs box27709_7_gram8_left 0 0 1 9 (167699521371748) false = box27709_7_gram9_left := by decide +kernel

private def box27709_7_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27709Orientation.signs box27709_7_gram8_left 0 0 1 9 (167699521371748) true).map Grid.toRows)
private def box27709_7_gram9_right : Option (Grid 12) := box27709_7_gram9_rightRows.map Grid.ofRows
private theorem box27709_7_gram9_right_eq : splitChild? row27709Orientation.signs box27709_7_gram8_left 0 0 1 9 (167699521371748) true = box27709_7_gram9_right := by decide +kernel

private def box27709_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27709_7_gram9_left.bind (run row27709Orientation.signs 1 0x4391))).map Grid.toRows)
private def box27709_7_gram10_run0 : Option (Grid 12) := box27709_7_gram10_run0Rows.map Grid.ofRows
private theorem box27709_7_gram10_run0_eq : (box27709_7_gram9_left.bind (run row27709Orientation.signs 1 0x4391)) = box27709_7_gram10_run0 := by decide +kernel

private theorem box27709_7_gram10_run : box27709_7_gram9_left.bind (run row27709Orientation.signs 1 0x4391) = box27709_7_gram10_run0 :=
  box27709_7_gram10_run0_eq

private def box27709_7_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27709Orientation.signs box27709_7_gram10_run0 0 0 1 11 (47968660166076) false).map Grid.toRows)
private def box27709_7_gram10_left : Option (Grid 12) := box27709_7_gram10_leftRows.map Grid.ofRows
private theorem box27709_7_gram10_left_eq : splitChild? row27709Orientation.signs box27709_7_gram10_run0 0 0 1 11 (47968660166076) false = box27709_7_gram10_left := by decide +kernel

private def box27709_7_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27709Orientation.signs box27709_7_gram10_run0 0 0 1 11 (47968660166076) true).map Grid.toRows)
private def box27709_7_gram10_right : Option (Grid 12) := box27709_7_gram10_rightRows.map Grid.ofRows
private theorem box27709_7_gram10_right_eq : splitChild? row27709Orientation.signs box27709_7_gram10_run0 0 0 1 11 (47968660166076) true = box27709_7_gram10_right := by decide +kernel

private def box27709_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27709_7_gram10_left.bind (run row27709Orientation.signs 2 0xa1b571b4))).map Grid.toRows)
private def box27709_7_gram11_run0 : Option (Grid 12) := box27709_7_gram11_run0Rows.map Grid.ofRows
private theorem box27709_7_gram11_run0_eq : (box27709_7_gram10_left.bind (run row27709Orientation.signs 2 0xa1b571b4)) = box27709_7_gram11_run0 := by decide +kernel

private theorem box27709_7_gram11_run : box27709_7_gram10_left.bind (run row27709Orientation.signs 2 0xa1b571b4) = box27709_7_gram11_run0 :=
  box27709_7_gram11_run0_eq

private def box27709_7_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27709Orientation.signs box27709_7_gram11_run0 0 0 1 9 (149244743726527) false).map Grid.toRows)
private def box27709_7_gram11_left : Option (Grid 12) := box27709_7_gram11_leftRows.map Grid.ofRows
private theorem box27709_7_gram11_left_eq : splitChild? row27709Orientation.signs box27709_7_gram11_run0 0 0 1 9 (149244743726527) false = box27709_7_gram11_left := by decide +kernel

private def box27709_7_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27709Orientation.signs box27709_7_gram11_run0 0 0 1 9 (149244743726527) true).map Grid.toRows)
private def box27709_7_gram11_right : Option (Grid 12) := box27709_7_gram11_rightRows.map Grid.ofRows
private theorem box27709_7_gram11_right_eq : splitChild? row27709Orientation.signs box27709_7_gram11_run0 0 0 1 9 (149244743726527) true = box27709_7_gram11_right := by decide +kernel

private def box27709_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27709_7_gram11_left.bind (run row27709Orientation.signs 22 0x321021b66194b2a132916431219092b661a2b2a1219092b6b2a1213032a6619464b3b341a387738443919031))).map Grid.toRows)
private def box27709_7_gram12_run0 : Option (Grid 12) := box27709_7_gram12_run0Rows.map Grid.ofRows
private theorem box27709_7_gram12_run0_eq : (box27709_7_gram11_left.bind (run row27709Orientation.signs 22 0x321021b66194b2a132916431219092b661a2b2a1219092b6b2a1213032a6619464b3b341a387738443919031)) = box27709_7_gram12_run0 := by decide +kernel

private theorem box27709_7_gram12_run : box27709_7_gram11_left.bind (run row27709Orientation.signs 22 0x321021b66194b2a132916431219092b661a2b2a1219092b6b2a1213032a6619464b3b341a387738443919031) = box27709_7_gram12_run0 :=
  box27709_7_gram12_run0_eq

def box27709_7_gram12 : Tree 12 := .close 22 0x321021b66194b2a132916431219092b661a2b2a1219092b6b2a1213032a6619464b3b341a387738443919031
private theorem box27709_7_gram12_checked : box27709_7_gram12.checkToFrom row27709Orientation.signs (fun _ => false) box27709_7_gram11_left = true :=
  Tree.checkToFrom_close_eq box27709_7_gram12_run (by decide +kernel)

private def box27709_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27709_7_gram11_right.bind (run row27709Orientation.signs 21 0x92b6b2962130321092b6b2a12130321021303210213032a6a3877395619464b3b341534161b943919031))).map Grid.toRows)
private def box27709_7_gram13_run0 : Option (Grid 12) := box27709_7_gram13_run0Rows.map Grid.ofRows
private theorem box27709_7_gram13_run0_eq : (box27709_7_gram11_right.bind (run row27709Orientation.signs 21 0x92b6b2962130321092b6b2a12130321021303210213032a6a3877395619464b3b341534161b943919031)) = box27709_7_gram13_run0 := by decide +kernel

private theorem box27709_7_gram13_run : box27709_7_gram11_right.bind (run row27709Orientation.signs 21 0x92b6b2962130321092b6b2a12130321021303210213032a6a3877395619464b3b341534161b943919031) = box27709_7_gram13_run0 :=
  box27709_7_gram13_run0_eq

private def box27709_7_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27709Orientation.signs box27709_7_gram13_run0 0 0 1 11 (36732315285587) false).map Grid.toRows)
private def box27709_7_gram13_left : Option (Grid 12) := box27709_7_gram13_leftRows.map Grid.ofRows
private theorem box27709_7_gram13_left_eq : splitChild? row27709Orientation.signs box27709_7_gram13_run0 0 0 1 11 (36732315285587) false = box27709_7_gram13_left := by decide +kernel

private def box27709_7_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27709Orientation.signs box27709_7_gram13_run0 0 0 1 11 (36732315285587) true).map Grid.toRows)
private def box27709_7_gram13_right : Option (Grid 12) := box27709_7_gram13_rightRows.map Grid.ofRows
private theorem box27709_7_gram13_right_eq : splitChild? row27709Orientation.signs box27709_7_gram13_run0 0 0 1 11 (36732315285587) true = box27709_7_gram13_right := by decide +kernel

private def box27709_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27709_7_gram13_left.bind (run row27709Orientation.signs 31 0xb17471b2b7a2b1a2a2b1b2a1b2612130321032b992b6619464b1b2a1b2612190213092b632a6b296619464b1b2a1a36161b992b6b296a1b5619464b1b341))).map Grid.toRows)
private def box27709_7_gram14_run0 : Option (Grid 12) := box27709_7_gram14_run0Rows.map Grid.ofRows
private theorem box27709_7_gram14_run0_eq : (box27709_7_gram13_left.bind (run row27709Orientation.signs 31 0xb17471b2b7a2b1a2a2b1b2a1b2612130321032b992b6619464b1b2a1b2612190213092b632a6b296619464b1b2a1a36161b992b6b296a1b5619464b1b341)) = box27709_7_gram14_run0 := by decide +kernel

private theorem box27709_7_gram14_run : box27709_7_gram13_left.bind (run row27709Orientation.signs 31 0xb17471b2b7a2b1a2a2b1b2a1b2612130321032b992b6619464b1b2a1b2612190213092b632a6b296619464b1b2a1a36161b992b6b296a1b5619464b1b341) = box27709_7_gram14_run0 :=
  box27709_7_gram14_run0_eq

def box27709_7_gram14 : Tree 12 := .close 31 0xb17471b2b7a2b1a2a2b1b2a1b2612130321032b992b6619464b1b2a1b2612190213092b632a6b296619464b1b2a1a36161b992b6b296a1b5619464b1b341
private theorem box27709_7_gram14_checked : box27709_7_gram14.checkToFrom row27709Orientation.signs (fun _ => false) box27709_7_gram13_left = true :=
  Tree.checkToFrom_close_eq box27709_7_gram14_run (by decide +kernel)

private def box27709_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27709_7_gram13_right.bind (run row27709Orientation.signs 9 0xa874a4b184b1b8a1a481a47171a881a7a1b5))).map Grid.toRows)
private def box27709_7_gram15_run0 : Option (Grid 12) := box27709_7_gram15_run0Rows.map Grid.ofRows
private theorem box27709_7_gram15_run0_eq : (box27709_7_gram13_right.bind (run row27709Orientation.signs 9 0xa874a4b184b1b8a1a481a47171a881a7a1b5)) = box27709_7_gram15_run0 := by decide +kernel

private theorem box27709_7_gram15_run : box27709_7_gram13_right.bind (run row27709Orientation.signs 9 0xa874a4b184b1b8a1a481a47171a881a7a1b5) = box27709_7_gram15_run0 :=
  box27709_7_gram15_run0_eq

def box27709_7_gram15 : Tree 12 := .close 9 0xa874a4b184b1b8a1a481a47171a881a7a1b5
private theorem box27709_7_gram15_checked : box27709_7_gram15.checkToFrom row27709Orientation.signs (fun _ => false) box27709_7_gram13_right = true :=
  Tree.checkToFrom_close_eq box27709_7_gram15_run (by decide +kernel)

def box27709_7_gram13 : Tree 12 := .split 21 0x92b6b2962130321092b6b2a12130321021303210213032a6a3877395619464b3b341534161b943919031 1 11 (36732315285587) box27709_7_gram14 box27709_7_gram15
private theorem box27709_7_gram13_checked : box27709_7_gram13.checkToFrom row27709Orientation.signs (fun _ => false) box27709_7_gram11_right = true :=
  Tree.checkToFrom_split_eq box27709_7_gram13_run box27709_7_gram13_left_eq box27709_7_gram13_right_eq box27709_7_gram14_checked box27709_7_gram15_checked

def box27709_7_gram11 : Tree 12 := .split 2 0xa1b571b4 1 9 (149244743726527) box27709_7_gram12 box27709_7_gram13
private theorem box27709_7_gram11_checked : box27709_7_gram11.checkToFrom row27709Orientation.signs (fun _ => false) box27709_7_gram10_left = true :=
  Tree.checkToFrom_split_eq box27709_7_gram11_run box27709_7_gram11_left_eq box27709_7_gram11_right_eq box27709_7_gram12_checked box27709_7_gram13_checked

private def box27709_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27709_7_gram10_right.bind (run row27709Orientation.signs 17 0x9321321021a792b621a6619464a1b2a1a481a47161b971a8a1b571b4619464b3b341))).map Grid.toRows)
private def box27709_7_gram16_run0 : Option (Grid 12) := box27709_7_gram16_run0Rows.map Grid.ofRows
private theorem box27709_7_gram16_run0_eq : (box27709_7_gram10_right.bind (run row27709Orientation.signs 17 0x9321321021a792b621a6619464a1b2a1a481a47161b971a8a1b571b4619464b3b341)) = box27709_7_gram16_run0 := by decide +kernel

private theorem box27709_7_gram16_run : box27709_7_gram10_right.bind (run row27709Orientation.signs 17 0x9321321021a792b621a6619464a1b2a1a481a47161b971a8a1b571b4619464b3b341) = box27709_7_gram16_run0 :=
  box27709_7_gram16_run0_eq

def box27709_7_gram16 : Tree 12 := .close 17 0x9321321021a792b621a6619464a1b2a1a481a47161b971a8a1b571b4619464b3b341
private theorem box27709_7_gram16_checked : box27709_7_gram16.checkToFrom row27709Orientation.signs (fun _ => false) box27709_7_gram10_right = true :=
  Tree.checkToFrom_close_eq box27709_7_gram16_run (by decide +kernel)

def box27709_7_gram10 : Tree 12 := .split 1 0x4391 1 11 (47968660166076) box27709_7_gram11 box27709_7_gram16
private theorem box27709_7_gram10_checked : box27709_7_gram10.checkToFrom row27709Orientation.signs (fun _ => false) box27709_7_gram9_left = true :=
  Tree.checkToFrom_split_eq box27709_7_gram10_run box27709_7_gram10_left_eq box27709_7_gram10_right_eq box27709_7_gram11_checked box27709_7_gram16_checked

private def box27709_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27709_7_gram9_right.bind (run row27709Orientation.signs 29 0xb2a12130321092b6b296b2a140312130321092b6b2964351213092b632a6b29654914391b26161b9a38792b6a1b57395b1959153953153105091))).map Grid.toRows)
private def box27709_7_gram17_run0 : Option (Grid 12) := box27709_7_gram17_run0Rows.map Grid.ofRows
private theorem box27709_7_gram17_run0_eq : (box27709_7_gram9_right.bind (run row27709Orientation.signs 29 0xb2a12130321092b6b296b2a140312130321092b6b2964351213092b632a6b29654914391b26161b9a38792b6a1b57395b1959153953153105091)) = box27709_7_gram17_run0 := by decide +kernel

private theorem box27709_7_gram17_run : box27709_7_gram9_right.bind (run row27709Orientation.signs 29 0xb2a12130321092b6b296b2a140312130321092b6b2964351213092b632a6b29654914391b26161b9a38792b6a1b57395b1959153953153105091) = box27709_7_gram17_run0 :=
  box27709_7_gram17_run0_eq

private def box27709_7_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27709Orientation.signs box27709_7_gram17_run0 0 0 1 9 (183572418453385) false).map Grid.toRows)
private def box27709_7_gram17_left : Option (Grid 12) := box27709_7_gram17_leftRows.map Grid.ofRows
private theorem box27709_7_gram17_left_eq : splitChild? row27709Orientation.signs box27709_7_gram17_run0 0 0 1 9 (183572418453385) false = box27709_7_gram17_left := by decide +kernel

private def box27709_7_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27709Orientation.signs box27709_7_gram17_run0 0 0 1 9 (183572418453385) true).map Grid.toRows)
private def box27709_7_gram17_right : Option (Grid 12) := box27709_7_gram17_rightRows.map Grid.ofRows
private theorem box27709_7_gram17_right_eq : splitChild? row27709Orientation.signs box27709_7_gram17_run0 0 0 1 9 (183572418453385) true = box27709_7_gram17_right := by decide +kernel

private def box27709_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27709_7_gram17_left.bind (run row27709Orientation.signs 31 0x312021bab296a1b53295b19592533291953152902190321092b6b29695415341543121b0b210521092b6b296b195b09495b1b49154914391b09150919031))).map Grid.toRows)
private def box27709_7_gram18_run0 : Option (Grid 12) := box27709_7_gram18_run0Rows.map Grid.ofRows
private theorem box27709_7_gram18_run0_eq : (box27709_7_gram17_left.bind (run row27709Orientation.signs 31 0x312021bab296a1b53295b19592533291953152902190321092b6b29695415341543121b0b210521092b6b296b195b09495b1b49154914391b09150919031)) = box27709_7_gram18_run0 := by decide +kernel

private theorem box27709_7_gram18_run : box27709_7_gram17_left.bind (run row27709Orientation.signs 31 0x312021bab296a1b53295b19592533291953152902190321092b6b29695415341543121b0b210521092b6b296b195b09495b1b49154914391b09150919031) = box27709_7_gram18_run0 :=
  box27709_7_gram18_run0_eq

def box27709_7_gram18 : Tree 12 := .close 31 0x312021bab296a1b53295b19592533291953152902190321092b6b29695415341543121b0b210521092b6b296b195b09495b1b49154914391b09150919031
private theorem box27709_7_gram18_checked : box27709_7_gram18.checkToFrom row27709Orientation.signs (fun _ => false) box27709_7_gram17_left = true :=
  Tree.checkToFrom_close_eq box27709_7_gram18_run (by decide +kernel)

private def box27709_7_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27709_7_gram17_right.bind (run row27709Orientation.signs 1 0x9051))).map Grid.toRows)
private def box27709_7_gram19_run0 : Option (Grid 12) := box27709_7_gram19_run0Rows.map Grid.ofRows
private theorem box27709_7_gram19_run0_eq : (box27709_7_gram17_right.bind (run row27709Orientation.signs 1 0x9051)) = box27709_7_gram19_run0 := by decide +kernel

private theorem box27709_7_gram19_run : box27709_7_gram17_right.bind (run row27709Orientation.signs 1 0x9051) = box27709_7_gram19_run0 :=
  box27709_7_gram19_run0_eq

def box27709_7_gram19 : Tree 12 := .close 1 0x9051
private theorem box27709_7_gram19_checked : box27709_7_gram19.checkToFrom row27709Orientation.signs (fun _ => false) box27709_7_gram17_right = true :=
  Tree.checkToFrom_close_eq box27709_7_gram19_run (by decide +kernel)

def box27709_7_gram17 : Tree 12 := .split 29 0xb2a12130321092b6b296b2a140312130321092b6b2964351213092b632a6b29654914391b26161b9a38792b6a1b57395b1959153953153105091 1 9 (183572418453385) box27709_7_gram18 box27709_7_gram19
private theorem box27709_7_gram17_checked : box27709_7_gram17.checkToFrom row27709Orientation.signs (fun _ => false) box27709_7_gram9_right = true :=
  Tree.checkToFrom_split_eq box27709_7_gram17_run box27709_7_gram17_left_eq box27709_7_gram17_right_eq box27709_7_gram18_checked box27709_7_gram19_checked

def box27709_7_gram9 : Tree 12 := .split 0 0x0 1 9 (167699521371748) box27709_7_gram10 box27709_7_gram17
private theorem box27709_7_gram9_checked : box27709_7_gram9.checkToFrom row27709Orientation.signs (fun _ => false) box27709_7_gram8_left = true :=
  Tree.checkToFrom_split_eq box27709_7_gram9_run box27709_7_gram9_left_eq box27709_7_gram9_right_eq box27709_7_gram10_checked box27709_7_gram17_checked

private def box27709_7_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27709_7_gram8_right.bind (run row27709Orientation.signs 10 0x21a721a6619464a1a481a45191ba61b971a8a1b5))).map Grid.toRows)
private def box27709_7_gram20_run0 : Option (Grid 12) := box27709_7_gram20_run0Rows.map Grid.ofRows
private theorem box27709_7_gram20_run0_eq : (box27709_7_gram8_right.bind (run row27709Orientation.signs 10 0x21a721a6619464a1a481a45191ba61b971a8a1b5)) = box27709_7_gram20_run0 := by decide +kernel

private theorem box27709_7_gram20_run : box27709_7_gram8_right.bind (run row27709Orientation.signs 10 0x21a721a6619464a1a481a45191ba61b971a8a1b5) = box27709_7_gram20_run0 :=
  box27709_7_gram20_run0_eq

def box27709_7_gram20 : Tree 12 := .close 10 0x21a721a6619464a1a481a45191ba61b971a8a1b5
private theorem box27709_7_gram20_checked : box27709_7_gram20.checkToFrom row27709Orientation.signs (fun _ => false) box27709_7_gram8_right = true :=
  Tree.checkToFrom_close_eq box27709_7_gram20_run (by decide +kernel)

def box27709_7_gram8 : Tree 12 := .split 1 0xb194 1 11 (70441349927055) box27709_7_gram9 box27709_7_gram20
private theorem box27709_7_gram8_checked : box27709_7_gram8.checkToFrom row27709Orientation.signs (fun _ => false) box27709_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box27709_7_gram8_run box27709_7_gram8_left_eq box27709_7_gram8_right_eq box27709_7_gram9_checked box27709_7_gram20_checked

def box27709_7_gram0 : Tree 12 := .split 12 0x3210b1a52130321032a6b296a1b592b6b296918398535481 1 9 (130789966081306) box27709_7_gram1 box27709_7_gram8
private theorem box27709_7_gram0_checked : box27709_7_gram0.checkToFrom row27709Orientation.signs (fun _ => false) box27709_7_start = true :=
  Tree.checkToFrom_split_eq box27709_7_gram0_run box27709_7_gram0_left_eq box27709_7_gram0_right_eq box27709_7_gram1_checked box27709_7_gram8_checked

def box27709_7 : CoherenceTree 12 := .box box27709_7_gram0

theorem box27709_7_checked : box27709_7.withAngles row27709Pattern row27709Orientation.signs row27709Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27709Pattern) (s := row27709Orientation.signs) (cuts := row27709Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box27709_7_gram0)
    box27709_7_start_eq box27709_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
