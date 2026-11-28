module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27709Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27709Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27709 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27709_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27709Pattern row27709Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box27709_11_start : Option (Grid 12) := box27709_11_startRows.map Grid.ofRows
private theorem box27709_11_start_eq : (some (angleStart row27709Pattern row27709Cuts (209329421742506, 209698857649439))) = box27709_11_start := by decide +kernel

private def box27709_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27709_11_start.bind (run row27709Orientation.signs 6 0x3210b2962130b39792b6b296))).map Grid.toRows)
private def box27709_11_gram0_run0 : Option (Grid 12) := box27709_11_gram0_run0Rows.map Grid.ofRows
private theorem box27709_11_gram0_run0_eq : (box27709_11_start.bind (run row27709Orientation.signs 6 0x3210b2962130b39792b6b296)) = box27709_11_gram0_run0 := by decide +kernel

private theorem box27709_11_gram0_run : box27709_11_start.bind (run row27709Orientation.signs 6 0x3210b2962130b39792b6b296) = box27709_11_gram0_run0 :=
  box27709_11_gram0_run0_eq

private def box27709_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27709Orientation.signs box27709_11_gram0_run0 0 0 1 9 (126491482290291) false).map Grid.toRows)
private def box27709_11_gram0_left : Option (Grid 12) := box27709_11_gram0_leftRows.map Grid.ofRows
private theorem box27709_11_gram0_left_eq : splitChild? row27709Orientation.signs box27709_11_gram0_run0 0 0 1 9 (126491482290291) false = box27709_11_gram0_left := by decide +kernel

private def box27709_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27709Orientation.signs box27709_11_gram0_run0 0 0 1 9 (126491482290291) true).map Grid.toRows)
private def box27709_11_gram0_right : Option (Grid 12) := box27709_11_gram0_rightRows.map Grid.ofRows
private theorem box27709_11_gram0_right_eq : splitChild? row27709Orientation.signs box27709_11_gram0_run0 0 0 1 9 (126491482290291) true = box27709_11_gram0_right := by decide +kernel

private def box27709_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27709_11_gram0_left.bind (run row27709Orientation.signs 4 0x43919140b1747193))).map Grid.toRows)
private def box27709_11_gram1_run0 : Option (Grid 12) := box27709_11_gram1_run0Rows.map Grid.ofRows
private theorem box27709_11_gram1_run0_eq : (box27709_11_gram0_left.bind (run row27709Orientation.signs 4 0x43919140b1747193)) = box27709_11_gram1_run0 := by decide +kernel

private theorem box27709_11_gram1_run : box27709_11_gram0_left.bind (run row27709Orientation.signs 4 0x43919140b1747193) = box27709_11_gram1_run0 :=
  box27709_11_gram1_run0_eq

private def box27709_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27709Orientation.signs box27709_11_gram1_run0 0 0 1 11 (90475407441287) false).map Grid.toRows)
private def box27709_11_gram1_left : Option (Grid 12) := box27709_11_gram1_leftRows.map Grid.ofRows
private theorem box27709_11_gram1_left_eq : splitChild? row27709Orientation.signs box27709_11_gram1_run0 0 0 1 11 (90475407441287) false = box27709_11_gram1_left := by decide +kernel

private def box27709_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27709Orientation.signs box27709_11_gram1_run0 0 0 1 11 (90475407441287) true).map Grid.toRows)
private def box27709_11_gram1_right : Option (Grid 12) := box27709_11_gram1_rightRows.map Grid.ofRows
private theorem box27709_11_gram1_right_eq : splitChild? row27709Orientation.signs box27709_11_gram1_run0 0 0 1 11 (90475407441287) true = box27709_11_gram1_right := by decide +kernel

private theorem box27709_11_gram2_run : box27709_11_gram1_left.bind (run row27709Orientation.signs 0 0x0) = box27709_11_gram1_left :=
  run_from_zero row27709Orientation.signs 0 box27709_11_gram1_left

private def box27709_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27709Orientation.signs box27709_11_gram1_left 0 0 1 9 (93484952077589) false).map Grid.toRows)
private def box27709_11_gram2_left : Option (Grid 12) := box27709_11_gram2_leftRows.map Grid.ofRows
private theorem box27709_11_gram2_left_eq : splitChild? row27709Orientation.signs box27709_11_gram1_left 0 0 1 9 (93484952077589) false = box27709_11_gram2_left := by decide +kernel

private def box27709_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27709Orientation.signs box27709_11_gram1_left 0 0 1 9 (93484952077589) true).map Grid.toRows)
private def box27709_11_gram2_right : Option (Grid 12) := box27709_11_gram2_rightRows.map Grid.ofRows
private theorem box27709_11_gram2_right_eq : splitChild? row27709Orientation.signs box27709_11_gram1_left 0 0 1 9 (93484952077589) true = box27709_11_gram2_right := by decide +kernel

private def box27709_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27709_11_gram2_left.bind (run row27709Orientation.signs 3 0x985198419831))).map Grid.toRows)
private def box27709_11_gram3_run0 : Option (Grid 12) := box27709_11_gram3_run0Rows.map Grid.ofRows
private theorem box27709_11_gram3_run0_eq : (box27709_11_gram2_left.bind (run row27709Orientation.signs 3 0x985198419831)) = box27709_11_gram3_run0 := by decide +kernel

private theorem box27709_11_gram3_run : box27709_11_gram2_left.bind (run row27709Orientation.signs 3 0x985198419831) = box27709_11_gram3_run0 :=
  box27709_11_gram3_run0_eq

def box27709_11_gram3 : Tree 12 := .close 3 0x985198419831
private theorem box27709_11_gram3_checked : box27709_11_gram3.checkToFrom row27709Orientation.signs (fun _ => false) box27709_11_gram2_left = true :=
  Tree.checkToFrom_close_eq box27709_11_gram3_run (by decide +kernel)

private theorem box27709_11_gram4_run : box27709_11_gram2_right.bind (run row27709Orientation.signs 0 0x0) = box27709_11_gram2_right :=
  run_from_zero row27709Orientation.signs 0 box27709_11_gram2_right

private def box27709_11_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27709Orientation.signs box27709_11_gram2_right 0 0 1 11 (60175889697444) false).map Grid.toRows)
private def box27709_11_gram4_left : Option (Grid 12) := box27709_11_gram4_leftRows.map Grid.ofRows
private theorem box27709_11_gram4_left_eq : splitChild? row27709Orientation.signs box27709_11_gram2_right 0 0 1 11 (60175889697444) false = box27709_11_gram4_left := by decide +kernel

private def box27709_11_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27709Orientation.signs box27709_11_gram2_right 0 0 1 11 (60175889697444) true).map Grid.toRows)
private def box27709_11_gram4_right : Option (Grid 12) := box27709_11_gram4_rightRows.map Grid.ofRows
private theorem box27709_11_gram4_right_eq : splitChild? row27709Orientation.signs box27709_11_gram2_right 0 0 1 11 (60175889697444) true = box27709_11_gram4_right := by decide +kernel

private def box27709_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27709_11_gram4_left.bind (run row27709Orientation.signs 1 0xa1b5))).map Grid.toRows)
private def box27709_11_gram5_run0 : Option (Grid 12) := box27709_11_gram5_run0Rows.map Grid.ofRows
private theorem box27709_11_gram5_run0_eq : (box27709_11_gram4_left.bind (run row27709Orientation.signs 1 0xa1b5)) = box27709_11_gram5_run0 := by decide +kernel

private theorem box27709_11_gram5_run : box27709_11_gram4_left.bind (run row27709Orientation.signs 1 0xa1b5) = box27709_11_gram5_run0 :=
  box27709_11_gram5_run0_eq

private def box27709_11_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27709Orientation.signs box27709_11_gram5_run0 0 0 1 9 (109988217183940) false).map Grid.toRows)
private def box27709_11_gram5_left : Option (Grid 12) := box27709_11_gram5_leftRows.map Grid.ofRows
private theorem box27709_11_gram5_left_eq : splitChild? row27709Orientation.signs box27709_11_gram5_run0 0 0 1 9 (109988217183940) false = box27709_11_gram5_left := by decide +kernel

private def box27709_11_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27709Orientation.signs box27709_11_gram5_run0 0 0 1 9 (109988217183940) true).map Grid.toRows)
private def box27709_11_gram5_right : Option (Grid 12) := box27709_11_gram5_rightRows.map Grid.ofRows
private theorem box27709_11_gram5_right_eq : splitChild? row27709Orientation.signs box27709_11_gram5_run0 0 0 1 9 (109988217183940) true = box27709_11_gram5_right := by decide +kernel

private def box27709_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27709_11_gram5_left.bind (run row27709Orientation.signs 8 0x312032a621a661b9a387738461934391))).map Grid.toRows)
private def box27709_11_gram6_run0 : Option (Grid 12) := box27709_11_gram6_run0Rows.map Grid.ofRows
private theorem box27709_11_gram6_run0_eq : (box27709_11_gram5_left.bind (run row27709Orientation.signs 8 0x312032a621a661b9a387738461934391)) = box27709_11_gram6_run0 := by decide +kernel

private theorem box27709_11_gram6_run : box27709_11_gram5_left.bind (run row27709Orientation.signs 8 0x312032a621a661b9a387738461934391) = box27709_11_gram6_run0 :=
  box27709_11_gram6_run0_eq

def box27709_11_gram6 : Tree 12 := .close 8 0x312032a621a661b9a387738461934391
private theorem box27709_11_gram6_checked : box27709_11_gram6.checkToFrom row27709Orientation.signs (fun _ => false) box27709_11_gram5_left = true :=
  Tree.checkToFrom_close_eq box27709_11_gram6_run (by decide +kernel)

private def box27709_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27709_11_gram5_right.bind (run row27709Orientation.signs 3 0xa38773844391))).map Grid.toRows)
private def box27709_11_gram7_run0 : Option (Grid 12) := box27709_11_gram7_run0Rows.map Grid.ofRows
private theorem box27709_11_gram7_run0_eq : (box27709_11_gram5_right.bind (run row27709Orientation.signs 3 0xa38773844391)) = box27709_11_gram7_run0 := by decide +kernel

private theorem box27709_11_gram7_run : box27709_11_gram5_right.bind (run row27709Orientation.signs 3 0xa38773844391) = box27709_11_gram7_run0 :=
  box27709_11_gram7_run0_eq

private def box27709_11_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27709Orientation.signs box27709_11_gram7_run0 0 0 1 11 (45026130825523) false).map Grid.toRows)
private def box27709_11_gram7_left : Option (Grid 12) := box27709_11_gram7_leftRows.map Grid.ofRows
private theorem box27709_11_gram7_left_eq : splitChild? row27709Orientation.signs box27709_11_gram7_run0 0 0 1 11 (45026130825523) false = box27709_11_gram7_left := by decide +kernel

private def box27709_11_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27709Orientation.signs box27709_11_gram7_run0 0 0 1 11 (45026130825523) true).map Grid.toRows)
private def box27709_11_gram7_right : Option (Grid 12) := box27709_11_gram7_rightRows.map Grid.ofRows
private theorem box27709_11_gram7_right_eq : splitChild? row27709Orientation.signs box27709_11_gram7_run0 0 0 1 11 (45026130825523) true = box27709_11_gram7_right := by decide +kernel

private def box27709_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27709_11_gram7_left.bind (run row27709Orientation.signs 8 0x312032a621a663b961b961b3b391b341))).map Grid.toRows)
private def box27709_11_gram8_run0 : Option (Grid 12) := box27709_11_gram8_run0Rows.map Grid.ofRows
private theorem box27709_11_gram8_run0_eq : (box27709_11_gram7_left.bind (run row27709Orientation.signs 8 0x312032a621a663b961b961b3b391b341)) = box27709_11_gram8_run0 := by decide +kernel

private theorem box27709_11_gram8_run : box27709_11_gram7_left.bind (run row27709Orientation.signs 8 0x312032a621a663b961b961b3b391b341) = box27709_11_gram8_run0 :=
  box27709_11_gram8_run0_eq

def box27709_11_gram8 : Tree 12 := .close 8 0x312032a621a663b961b961b3b391b341
private theorem box27709_11_gram8_checked : box27709_11_gram8.checkToFrom row27709Orientation.signs (fun _ => false) box27709_11_gram7_left = true :=
  Tree.checkToFrom_close_eq box27709_11_gram8_run (by decide +kernel)

private def box27709_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27709_11_gram7_right.bind (run row27709Orientation.signs 9 0xa62161b921a761b363b971a8a1b5b391b341))).map Grid.toRows)
private def box27709_11_gram9_run0 : Option (Grid 12) := box27709_11_gram9_run0Rows.map Grid.ofRows
private theorem box27709_11_gram9_run0_eq : (box27709_11_gram7_right.bind (run row27709Orientation.signs 9 0xa62161b921a761b363b971a8a1b5b391b341)) = box27709_11_gram9_run0 := by decide +kernel

private theorem box27709_11_gram9_run : box27709_11_gram7_right.bind (run row27709Orientation.signs 9 0xa62161b921a761b363b971a8a1b5b391b341) = box27709_11_gram9_run0 :=
  box27709_11_gram9_run0_eq

def box27709_11_gram9 : Tree 12 := .close 9 0xa62161b921a761b363b971a8a1b5b391b341
private theorem box27709_11_gram9_checked : box27709_11_gram9.checkToFrom row27709Orientation.signs (fun _ => false) box27709_11_gram7_right = true :=
  Tree.checkToFrom_close_eq box27709_11_gram9_run (by decide +kernel)

def box27709_11_gram7 : Tree 12 := .split 3 0xa38773844391 1 11 (45026130825523) box27709_11_gram8 box27709_11_gram9
private theorem box27709_11_gram7_checked : box27709_11_gram7.checkToFrom row27709Orientation.signs (fun _ => false) box27709_11_gram5_right = true :=
  Tree.checkToFrom_split_eq box27709_11_gram7_run box27709_11_gram7_left_eq box27709_11_gram7_right_eq box27709_11_gram8_checked box27709_11_gram9_checked

def box27709_11_gram5 : Tree 12 := .split 1 0xa1b5 1 9 (109988217183940) box27709_11_gram6 box27709_11_gram7
private theorem box27709_11_gram5_checked : box27709_11_gram5.checkToFrom row27709Orientation.signs (fun _ => false) box27709_11_gram4_left = true :=
  Tree.checkToFrom_split_eq box27709_11_gram5_run box27709_11_gram5_left_eq box27709_11_gram5_right_eq box27709_11_gram6_checked box27709_11_gram7_checked

private def box27709_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27709_11_gram4_right.bind (run row27709Orientation.signs 14 0xa29792b6b29697a2a972b2a1a92121a792b6b2a171a821a7a1b571b4))).map Grid.toRows)
private def box27709_11_gram10_run0 : Option (Grid 12) := box27709_11_gram10_run0Rows.map Grid.ofRows
private theorem box27709_11_gram10_run0_eq : (box27709_11_gram4_right.bind (run row27709Orientation.signs 14 0xa29792b6b29697a2a972b2a1a92121a792b6b2a171a821a7a1b571b4)) = box27709_11_gram10_run0 := by decide +kernel

private theorem box27709_11_gram10_run : box27709_11_gram4_right.bind (run row27709Orientation.signs 14 0xa29792b6b29697a2a972b2a1a92121a792b6b2a171a821a7a1b571b4) = box27709_11_gram10_run0 :=
  box27709_11_gram10_run0_eq

def box27709_11_gram10 : Tree 12 := .close 14 0xa29792b6b29697a2a972b2a1a92121a792b6b2a171a821a7a1b571b4
private theorem box27709_11_gram10_checked : box27709_11_gram10.checkToFrom row27709Orientation.signs (fun _ => false) box27709_11_gram4_right = true :=
  Tree.checkToFrom_close_eq box27709_11_gram10_run (by decide +kernel)

def box27709_11_gram4 : Tree 12 := .split 0 0x0 1 11 (60175889697444) box27709_11_gram5 box27709_11_gram10
private theorem box27709_11_gram4_checked : box27709_11_gram4.checkToFrom row27709Orientation.signs (fun _ => false) box27709_11_gram2_right = true :=
  Tree.checkToFrom_split_eq box27709_11_gram4_run box27709_11_gram4_left_eq box27709_11_gram4_right_eq box27709_11_gram5_checked box27709_11_gram10_checked

def box27709_11_gram2 : Tree 12 := .split 0 0x0 1 9 (93484952077589) box27709_11_gram3 box27709_11_gram4
private theorem box27709_11_gram2_checked : box27709_11_gram2.checkToFrom row27709Orientation.signs (fun _ => false) box27709_11_gram1_left = true :=
  Tree.checkToFrom_split_eq box27709_11_gram2_run box27709_11_gram2_left_eq box27709_11_gram2_right_eq box27709_11_gram3_checked box27709_11_gram4_checked

private def box27709_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27709_11_gram1_right.bind (run row27709Orientation.signs 17 0x7321321071a821a721a6a1b581b5b1856173b8a1b841734171a8a1b581b561b5b841))).map Grid.toRows)
private def box27709_11_gram11_run0 : Option (Grid 12) := box27709_11_gram11_run0Rows.map Grid.ofRows
private theorem box27709_11_gram11_run0_eq : (box27709_11_gram1_right.bind (run row27709Orientation.signs 17 0x7321321071a821a721a6a1b581b5b1856173b8a1b841734171a8a1b581b561b5b841)) = box27709_11_gram11_run0 := by decide +kernel

private theorem box27709_11_gram11_run : box27709_11_gram1_right.bind (run row27709Orientation.signs 17 0x7321321071a821a721a6a1b581b5b1856173b8a1b841734171a8a1b581b561b5b841) = box27709_11_gram11_run0 :=
  box27709_11_gram11_run0_eq

def box27709_11_gram11 : Tree 12 := .close 17 0x7321321071a821a721a6a1b581b5b1856173b8a1b841734171a8a1b581b561b5b841
private theorem box27709_11_gram11_checked : box27709_11_gram11.checkToFrom row27709Orientation.signs (fun _ => false) box27709_11_gram1_right = true :=
  Tree.checkToFrom_close_eq box27709_11_gram11_run (by decide +kernel)

def box27709_11_gram1 : Tree 12 := .split 4 0x43919140b1747193 1 11 (90475407441287) box27709_11_gram2 box27709_11_gram11
private theorem box27709_11_gram1_checked : box27709_11_gram1.checkToFrom row27709Orientation.signs (fun _ => false) box27709_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box27709_11_gram1_run box27709_11_gram1_left_eq box27709_11_gram1_right_eq box27709_11_gram2_checked box27709_11_gram11_checked

private theorem box27709_11_gram12_run : box27709_11_gram0_right.bind (run row27709Orientation.signs 0 0x0) = box27709_11_gram0_right :=
  run_from_zero row27709Orientation.signs 0 box27709_11_gram0_right

private def box27709_11_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27709Orientation.signs box27709_11_gram0_right 0 0 1 11 (74572513370781) false).map Grid.toRows)
private def box27709_11_gram12_left : Option (Grid 12) := box27709_11_gram12_leftRows.map Grid.ofRows
private theorem box27709_11_gram12_left_eq : splitChild? row27709Orientation.signs box27709_11_gram0_right 0 0 1 11 (74572513370781) false = box27709_11_gram12_left := by decide +kernel

private def box27709_11_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27709Orientation.signs box27709_11_gram0_right 0 0 1 11 (74572513370781) true).map Grid.toRows)
private def box27709_11_gram12_right : Option (Grid 12) := box27709_11_gram12_rightRows.map Grid.ofRows
private theorem box27709_11_gram12_right_eq : splitChild? row27709Orientation.signs box27709_11_gram0_right 0 0 1 11 (74572513370781) true = box27709_11_gram12_right := by decide +kernel

private theorem box27709_11_gram13_run : box27709_11_gram12_left.bind (run row27709Orientation.signs 0 0x0) = box27709_11_gram12_left :=
  run_from_zero row27709Orientation.signs 0 box27709_11_gram12_left

private def box27709_11_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27709Orientation.signs box27709_11_gram12_left 0 0 1 9 (163651696754916) false).map Grid.toRows)
private def box27709_11_gram13_left : Option (Grid 12) := box27709_11_gram13_leftRows.map Grid.ofRows
private theorem box27709_11_gram13_left_eq : splitChild? row27709Orientation.signs box27709_11_gram12_left 0 0 1 9 (163651696754916) false = box27709_11_gram13_left := by decide +kernel

private def box27709_11_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27709Orientation.signs box27709_11_gram12_left 0 0 1 9 (163651696754916) true).map Grid.toRows)
private def box27709_11_gram13_right : Option (Grid 12) := box27709_11_gram13_rightRows.map Grid.ofRows
private theorem box27709_11_gram13_right_eq : splitChild? row27709Orientation.signs box27709_11_gram12_left 0 0 1 9 (163651696754916) true = box27709_11_gram13_right := by decide +kernel

private theorem box27709_11_gram14_run : box27709_11_gram13_left.bind (run row27709Orientation.signs 0 0x0) = box27709_11_gram13_left :=
  run_from_zero row27709Orientation.signs 0 box27709_11_gram13_left

private def box27709_11_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27709Orientation.signs box27709_11_gram13_left 0 0 1 11 (52224442662191) false).map Grid.toRows)
private def box27709_11_gram14_left : Option (Grid 12) := box27709_11_gram14_leftRows.map Grid.ofRows
private theorem box27709_11_gram14_left_eq : splitChild? row27709Orientation.signs box27709_11_gram13_left 0 0 1 11 (52224442662191) false = box27709_11_gram14_left := by decide +kernel

private def box27709_11_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27709Orientation.signs box27709_11_gram13_left 0 0 1 11 (52224442662191) true).map Grid.toRows)
private def box27709_11_gram14_right : Option (Grid 12) := box27709_11_gram14_rightRows.map Grid.ofRows
private theorem box27709_11_gram14_right_eq : splitChild? row27709Orientation.signs box27709_11_gram13_left 0 0 1 11 (52224442662191) true = box27709_11_gram14_right := by decide +kernel

private def box27709_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27709_11_gram14_left.bind (run row27709Orientation.signs 1 0xa1b5))).map Grid.toRows)
private def box27709_11_gram15_run0 : Option (Grid 12) := box27709_11_gram15_run0Rows.map Grid.ofRows
private theorem box27709_11_gram15_run0_eq : (box27709_11_gram14_left.bind (run row27709Orientation.signs 1 0xa1b5)) = box27709_11_gram15_run0 := by decide +kernel

private theorem box27709_11_gram15_run : box27709_11_gram14_left.bind (run row27709Orientation.signs 1 0xa1b5) = box27709_11_gram15_run0 :=
  box27709_11_gram15_run0_eq

private def box27709_11_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27709Orientation.signs box27709_11_gram15_run0 0 0 1 9 (145071589522603) false).map Grid.toRows)
private def box27709_11_gram15_left : Option (Grid 12) := box27709_11_gram15_leftRows.map Grid.ofRows
private theorem box27709_11_gram15_left_eq : splitChild? row27709Orientation.signs box27709_11_gram15_run0 0 0 1 9 (145071589522603) false = box27709_11_gram15_left := by decide +kernel

private def box27709_11_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27709Orientation.signs box27709_11_gram15_run0 0 0 1 9 (145071589522603) true).map Grid.toRows)
private def box27709_11_gram15_right : Option (Grid 12) := box27709_11_gram15_rightRows.map Grid.ofRows
private theorem box27709_11_gram15_right_eq : splitChild? row27709Orientation.signs box27709_11_gram15_run0 0 0 1 9 (145071589522603) true = box27709_11_gram15_right := by decide +kernel

private def box27709_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27709_11_gram15_left.bind (run row27709Orientation.signs 2 0x43919031))).map Grid.toRows)
private def box27709_11_gram16_run0 : Option (Grid 12) := box27709_11_gram16_run0Rows.map Grid.ofRows
private theorem box27709_11_gram16_run0_eq : (box27709_11_gram15_left.bind (run row27709Orientation.signs 2 0x43919031)) = box27709_11_gram16_run0 := by decide +kernel

private theorem box27709_11_gram16_run : box27709_11_gram15_left.bind (run row27709Orientation.signs 2 0x43919031) = box27709_11_gram16_run0 :=
  box27709_11_gram16_run0_eq

private def box27709_11_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27709Orientation.signs box27709_11_gram16_run0 0 0 1 11 (41050407307896) false).map Grid.toRows)
private def box27709_11_gram16_left : Option (Grid 12) := box27709_11_gram16_leftRows.map Grid.ofRows
private theorem box27709_11_gram16_left_eq : splitChild? row27709Orientation.signs box27709_11_gram16_run0 0 0 1 11 (41050407307896) false = box27709_11_gram16_left := by decide +kernel

private def box27709_11_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27709Orientation.signs box27709_11_gram16_run0 0 0 1 11 (41050407307896) true).map Grid.toRows)
private def box27709_11_gram16_right : Option (Grid 12) := box27709_11_gram16_rightRows.map Grid.ofRows
private theorem box27709_11_gram16_right_eq : splitChild? row27709Orientation.signs box27709_11_gram16_run0 0 0 1 11 (41050407307896) true = box27709_11_gram16_right := by decide +kernel

private def box27709_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27709_11_gram16_left.bind (run row27709Orientation.signs 16 0x321021ba32b992b6b2a1b261213061b932a661b3a34163b9a1b5a4b1b391b341))).map Grid.toRows)
private def box27709_11_gram17_run0 : Option (Grid 12) := box27709_11_gram17_run0Rows.map Grid.ofRows
private theorem box27709_11_gram17_run0_eq : (box27709_11_gram16_left.bind (run row27709Orientation.signs 16 0x321021ba32b992b6b2a1b261213061b932a661b3a34163b9a1b5a4b1b391b341)) = box27709_11_gram17_run0 := by decide +kernel

private theorem box27709_11_gram17_run : box27709_11_gram16_left.bind (run row27709Orientation.signs 16 0x321021ba32b992b6b2a1b261213061b932a661b3a34163b9a1b5a4b1b391b341) = box27709_11_gram17_run0 :=
  box27709_11_gram17_run0_eq

def box27709_11_gram17 : Tree 12 := .close 16 0x321021ba32b992b6b2a1b261213061b932a661b3a34163b9a1b5a4b1b391b341
private theorem box27709_11_gram17_checked : box27709_11_gram17.checkToFrom row27709Orientation.signs (fun _ => false) box27709_11_gram16_left = true :=
  Tree.checkToFrom_close_eq box27709_11_gram17_run (by decide +kernel)

private def box27709_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27709_11_gram16_right.bind (run row27709Orientation.signs 30 0x321032b9b3a8a38792b621b6b296619464a1b2a1a481219073a8a38792b6a4b184b1b8a1b2a1a341734161b971a821a7a1b571b4619464b3a4b1b341))).map Grid.toRows)
private def box27709_11_gram18_run0 : Option (Grid 12) := box27709_11_gram18_run0Rows.map Grid.ofRows
private theorem box27709_11_gram18_run0_eq : (box27709_11_gram16_right.bind (run row27709Orientation.signs 30 0x321032b9b3a8a38792b621b6b296619464a1b2a1a481219073a8a38792b6a4b184b1b8a1b2a1a341734161b971a821a7a1b571b4619464b3a4b1b341)) = box27709_11_gram18_run0 := by decide +kernel

private theorem box27709_11_gram18_run : box27709_11_gram16_right.bind (run row27709Orientation.signs 30 0x321032b9b3a8a38792b621b6b296619464a1b2a1a481219073a8a38792b6a4b184b1b8a1b2a1a341734161b971a821a7a1b571b4619464b3a4b1b341) = box27709_11_gram18_run0 :=
  box27709_11_gram18_run0_eq

def box27709_11_gram18 : Tree 12 := .close 30 0x321032b9b3a8a38792b621b6b296619464a1b2a1a481219073a8a38792b6a4b184b1b8a1b2a1a341734161b971a821a7a1b571b4619464b3a4b1b341
private theorem box27709_11_gram18_checked : box27709_11_gram18.checkToFrom row27709Orientation.signs (fun _ => false) box27709_11_gram16_right = true :=
  Tree.checkToFrom_close_eq box27709_11_gram18_run (by decide +kernel)

def box27709_11_gram16 : Tree 12 := .split 2 0x43919031 1 11 (41050407307896) box27709_11_gram17 box27709_11_gram18
private theorem box27709_11_gram16_checked : box27709_11_gram16.checkToFrom row27709Orientation.signs (fun _ => false) box27709_11_gram15_left = true :=
  Tree.checkToFrom_split_eq box27709_11_gram16_run box27709_11_gram16_left_eq box27709_11_gram16_right_eq box27709_11_gram17_checked box27709_11_gram18_checked

private def box27709_11_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27709_11_gram15_right.bind (run row27709Orientation.signs 8 0x6194b09464b3b341403161b943919031))).map Grid.toRows)
private def box27709_11_gram19_run0 : Option (Grid 12) := box27709_11_gram19_run0Rows.map Grid.ofRows
private theorem box27709_11_gram19_run0_eq : (box27709_11_gram15_right.bind (run row27709Orientation.signs 8 0x6194b09464b3b341403161b943919031)) = box27709_11_gram19_run0 := by decide +kernel

private theorem box27709_11_gram19_run : box27709_11_gram15_right.bind (run row27709Orientation.signs 8 0x6194b09464b3b341403161b943919031) = box27709_11_gram19_run0 :=
  box27709_11_gram19_run0_eq

private def box27709_11_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27709Orientation.signs box27709_11_gram19_run0 0 0 1 11 (41050407307896) false).map Grid.toRows)
private def box27709_11_gram19_left : Option (Grid 12) := box27709_11_gram19_leftRows.map Grid.ofRows
private theorem box27709_11_gram19_left_eq : splitChild? row27709Orientation.signs box27709_11_gram19_run0 0 0 1 11 (41050407307896) false = box27709_11_gram19_left := by decide +kernel

private def box27709_11_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27709Orientation.signs box27709_11_gram19_run0 0 0 1 11 (41050407307896) true).map Grid.toRows)
private def box27709_11_gram19_right : Option (Grid 12) := box27709_11_gram19_rightRows.map Grid.ofRows
private theorem box27709_11_gram19_right_eq : splitChild? row27709Orientation.signs box27709_11_gram19_run0 0 0 1 11 (41050407307896) true = box27709_11_gram19_right := by decide +kernel

private def box27709_11_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27709_11_gram19_left.bind (run row27709Orientation.signs 32 0x2193321092b6b2a1b261219092b6b2a1b261219092b6b2a1b2612130321032a6619464b121303210a38732a62130321073a8a38732a673a8a387a36173a8a387619464b1a36173a8619464b1a361216061b9a1b56194609464b1))).map Grid.toRows)
private def box27709_11_gram20_run0 : Option (Grid 12) := box27709_11_gram20_run0Rows.map Grid.ofRows
private theorem box27709_11_gram20_run0_eq : (box27709_11_gram19_left.bind (run row27709Orientation.signs 32 0x2193321092b6b2a1b261219092b6b2a1b261219092b6b2a1b2612130321032a6619464b121303210a38732a62130321073a8a38732a673a8a387a36173a8a387619464b1a36173a8619464b1a361216061b9a1b56194609464b1)) = box27709_11_gram20_run0 := by decide +kernel

private def box27709_11_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27709_11_gram20_run0.bind (run row27709Orientation.signs 13 0x2193321092b6b2a1b261219092b6b2a1b261219092b6b2a1b261))).map Grid.toRows)
private def box27709_11_gram20_run32 : Option (Grid 12) := box27709_11_gram20_run32Rows.map Grid.ofRows
private theorem box27709_11_gram20_run32_eq : (box27709_11_gram20_run0.bind (run row27709Orientation.signs 13 0x2193321092b6b2a1b261219092b6b2a1b261219092b6b2a1b261)) = box27709_11_gram20_run32 := by decide +kernel

private theorem box27709_11_gram20_run : box27709_11_gram19_left.bind (run row27709Orientation.signs 45 0x2193321092b6b2a1b261219092b6b2a1b261219092b6b2a1b2612130321032a6619464b121303210a38732a62130321073a8a38732a673a8a387a36173a8a387619464b1a36173a8619464b1a361216061b9a1b56194609464b1) = box27709_11_gram20_run32 :=
  run_from_eq row27709Orientation.signs 32 13 0x2193321092b6b2a1b261219092b6b2a1b261219092b6b2a1b2612130321032a6619464b121303210a38732a62130321073a8a38732a673a8a387a36173a8a387619464b1a36173a8619464b1a361216061b9a1b56194609464b1 box27709_11_gram20_run0_eq (box27709_11_gram20_run32_eq)

def box27709_11_gram20 : Tree 12 := .close 45 0x2193321092b6b2a1b261219092b6b2a1b261219092b6b2a1b2612130321032a6619464b121303210a38732a62130321073a8a38732a673a8a387a36173a8a387619464b1a36173a8619464b1a361216061b9a1b56194609464b1
private theorem box27709_11_gram20_checked : box27709_11_gram20.checkToFrom row27709Orientation.signs (fun _ => false) box27709_11_gram19_left = true :=
  Tree.checkToFrom_close_eq box27709_11_gram20_run (by decide +kernel)

private def box27709_11_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27709_11_gram19_right.bind (run row27709Orientation.signs 17 0xa6212190612092b621a661946094a6b164b1b2a121b061b9a1b5619464b3b091b341))).map Grid.toRows)
private def box27709_11_gram21_run0 : Option (Grid 12) := box27709_11_gram21_run0Rows.map Grid.ofRows
private theorem box27709_11_gram21_run0_eq : (box27709_11_gram19_right.bind (run row27709Orientation.signs 17 0xa6212190612092b621a661946094a6b164b1b2a121b061b9a1b5619464b3b091b341)) = box27709_11_gram21_run0 := by decide +kernel

private theorem box27709_11_gram21_run : box27709_11_gram19_right.bind (run row27709Orientation.signs 17 0xa6212190612092b621a661946094a6b164b1b2a121b061b9a1b5619464b3b091b341) = box27709_11_gram21_run0 :=
  box27709_11_gram21_run0_eq

def box27709_11_gram21 : Tree 12 := .close 17 0xa6212190612092b621a661946094a6b164b1b2a121b061b9a1b5619464b3b091b341
private theorem box27709_11_gram21_checked : box27709_11_gram21.checkToFrom row27709Orientation.signs (fun _ => false) box27709_11_gram19_right = true :=
  Tree.checkToFrom_close_eq box27709_11_gram21_run (by decide +kernel)

def box27709_11_gram19 : Tree 12 := .split 8 0x6194b09464b3b341403161b943919031 1 11 (41050407307896) box27709_11_gram20 box27709_11_gram21
private theorem box27709_11_gram19_checked : box27709_11_gram19.checkToFrom row27709Orientation.signs (fun _ => false) box27709_11_gram15_right = true :=
  Tree.checkToFrom_split_eq box27709_11_gram19_run box27709_11_gram19_left_eq box27709_11_gram19_right_eq box27709_11_gram20_checked box27709_11_gram21_checked

def box27709_11_gram15 : Tree 12 := .split 1 0xa1b5 1 9 (145071589522603) box27709_11_gram16 box27709_11_gram19
private theorem box27709_11_gram15_checked : box27709_11_gram15.checkToFrom row27709Orientation.signs (fun _ => false) box27709_11_gram14_left = true :=
  Tree.checkToFrom_split_eq box27709_11_gram15_run box27709_11_gram15_left_eq box27709_11_gram15_right_eq box27709_11_gram16_checked box27709_11_gram19_checked

private def box27709_11_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27709_11_gram14_right.bind (run row27709Orientation.signs 24 0xa4212130321042b992b632b621a6b296619464a26492b2a142a1a481b38121a792b6a4b1b8a1b2a171a821a7a1b571b4))).map Grid.toRows)
private def box27709_11_gram22_run0 : Option (Grid 12) := box27709_11_gram22_run0Rows.map Grid.ofRows
private theorem box27709_11_gram22_run0_eq : (box27709_11_gram14_right.bind (run row27709Orientation.signs 24 0xa4212130321042b992b632b621a6b296619464a26492b2a142a1a481b38121a792b6a4b1b8a1b2a171a821a7a1b571b4)) = box27709_11_gram22_run0 := by decide +kernel

private theorem box27709_11_gram22_run : box27709_11_gram14_right.bind (run row27709Orientation.signs 24 0xa4212130321042b992b632b621a6b296619464a26492b2a142a1a481b38121a792b6a4b1b8a1b2a171a821a7a1b571b4) = box27709_11_gram22_run0 :=
  box27709_11_gram22_run0_eq

def box27709_11_gram22 : Tree 12 := .close 24 0xa4212130321042b992b632b621a6b296619464a26492b2a142a1a481b38121a792b6a4b1b8a1b2a171a821a7a1b571b4
private theorem box27709_11_gram22_checked : box27709_11_gram22.checkToFrom row27709Orientation.signs (fun _ => false) box27709_11_gram14_right = true :=
  Tree.checkToFrom_close_eq box27709_11_gram22_run (by decide +kernel)

def box27709_11_gram14 : Tree 12 := .split 0 0x0 1 11 (52224442662191) box27709_11_gram15 box27709_11_gram22
private theorem box27709_11_gram14_checked : box27709_11_gram14.checkToFrom row27709Orientation.signs (fun _ => false) box27709_11_gram13_left = true :=
  Tree.checkToFrom_split_eq box27709_11_gram14_run box27709_11_gram14_left_eq box27709_11_gram14_right_eq box27709_11_gram15_checked box27709_11_gram22_checked

private def box27709_11_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27709_11_gram13_right.bind (run row27709Orientation.signs 32 0x913292312130321092b6b296329595b1b2a1923152902130321092b6b2963295b195915395b1b2a15290213053105210321092b6b296a1b53295b19595b1b2a15091903152902130321092b6b296a1b53295b195915395b121b052905310b210521092b652a6b296b195b09495b165b1b09150919031403121b0b21061b992b6b296b1956194b094915395b15310b2104391b09150919031403192b6b2966495b195915395b165b164b14351543121b05310b1956194b09495b154914391b0915091b2616431903161b992b6b296b1959153b26143519531531061b992b65491b2915091))).map Grid.toRows)
private def box27709_11_gram23_run0 : Option (Grid 12) := box27709_11_gram23_run0Rows.map Grid.ofRows
private theorem box27709_11_gram23_run0_eq : (box27709_11_gram13_right.bind (run row27709Orientation.signs 32 0x913292312130321092b6b296329595b1b2a1923152902130321092b6b2963295b195915395b1b2a15290213053105210321092b6b296a1b53295b19595b1b2a15091903152902130321092b6b296a1b53295b195915395b121b052905310b210521092b652a6b296b195b09495b165b1b09150919031403121b0b21061b992b6b296b1956194b094915395b15310b2104391b09150919031403192b6b2966495b195915395b165b164b14351543121b05310b1956194b09495b154914391b0915091b2616431903161b992b6b296b1959153b26143519531531061b992b65491b2915091)) = box27709_11_gram23_run0 := by decide +kernel

private def box27709_11_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27709_11_gram23_run0.bind (run row27709Orientation.signs 32 0x913292312130321092b6b296329595b1b2a1923152902130321092b6b2963295b195915395b1b2a15290213053105210321092b6b296a1b53295b19595b1b2a15091903152902130321092b6b296a1b53295b195915395b121b052905310b210521092b652a6b296b195b09495b165b1b09150919031403121b0b21061b992b6b296b1956194b094915395b15310b2104391b09150919031403192b6b2966495b1959153))).map Grid.toRows)
private def box27709_11_gram23_run32 : Option (Grid 12) := box27709_11_gram23_run32Rows.map Grid.ofRows
private theorem box27709_11_gram23_run32_eq : (box27709_11_gram23_run0.bind (run row27709Orientation.signs 32 0x913292312130321092b6b296329595b1b2a1923152902130321092b6b2963295b195915395b1b2a15290213053105210321092b6b296a1b53295b19595b1b2a15091903152902130321092b6b296a1b53295b195915395b121b052905310b210521092b652a6b296b195b09495b165b1b09150919031403121b0b21061b992b6b296b1956194b094915395b15310b2104391b09150919031403192b6b2966495b1959153)) = box27709_11_gram23_run32 := by decide +kernel

private def box27709_11_gram23_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27709_11_gram23_run32.bind (run row27709Orientation.signs 32 0x913292312130321092b6b296329595b1b2a1923152902130321092b6b2963295b195915395b1b2a15290213053105210321092b6b296a1b53295b19595b1b2a15091903152902130321092b6b296a1b53295b195915395b121b052905310b210521092b6))).map Grid.toRows)
private def box27709_11_gram23_run64 : Option (Grid 12) := box27709_11_gram23_run64Rows.map Grid.ofRows
private theorem box27709_11_gram23_run64_eq : (box27709_11_gram23_run32.bind (run row27709Orientation.signs 32 0x913292312130321092b6b296329595b1b2a1923152902130321092b6b2963295b195915395b1b2a15290213053105210321092b6b296a1b53295b19595b1b2a15091903152902130321092b6b296a1b53295b195915395b121b052905310b210521092b6)) = box27709_11_gram23_run64 := by decide +kernel

private def box27709_11_gram23_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27709_11_gram23_run64.bind (run row27709Orientation.signs 18 0x913292312130321092b6b296329595b1b2a1923152902130321092b6b2963295b1959153))).map Grid.toRows)
private def box27709_11_gram23_run96 : Option (Grid 12) := box27709_11_gram23_run96Rows.map Grid.ofRows
private theorem box27709_11_gram23_run96_eq : (box27709_11_gram23_run64.bind (run row27709Orientation.signs 18 0x913292312130321092b6b296329595b1b2a1923152902130321092b6b2963295b1959153)) = box27709_11_gram23_run96 := by decide +kernel

private theorem box27709_11_gram23_run : box27709_11_gram13_right.bind (run row27709Orientation.signs 114 0x913292312130321092b6b296329595b1b2a1923152902130321092b6b2963295b195915395b1b2a15290213053105210321092b6b296a1b53295b19595b1b2a15091903152902130321092b6b296a1b53295b195915395b121b052905310b210521092b652a6b296b195b09495b165b1b09150919031403121b0b21061b992b6b296b1956194b094915395b15310b2104391b09150919031403192b6b2966495b195915395b165b164b14351543121b05310b1956194b09495b154914391b0915091b2616431903161b992b6b296b1959153b26143519531531061b992b65491b2915091) = box27709_11_gram23_run96 :=
  run_from_eq row27709Orientation.signs 32 82 0x913292312130321092b6b296329595b1b2a1923152902130321092b6b2963295b195915395b1b2a15290213053105210321092b6b296a1b53295b19595b1b2a15091903152902130321092b6b296a1b53295b195915395b121b052905310b210521092b652a6b296b195b09495b165b1b09150919031403121b0b21061b992b6b296b1956194b094915395b15310b2104391b09150919031403192b6b2966495b195915395b165b164b14351543121b05310b1956194b09495b154914391b0915091b2616431903161b992b6b296b1959153b26143519531531061b992b65491b2915091 box27709_11_gram23_run0_eq (run_from_eq row27709Orientation.signs 32 50 0x913292312130321092b6b296329595b1b2a1923152902130321092b6b2963295b195915395b1b2a15290213053105210321092b6b296a1b53295b19595b1b2a15091903152902130321092b6b296a1b53295b195915395b121b052905310b210521092b652a6b296b195b09495b165b1b09150919031403121b0b21061b992b6b296b1956194b094915395b15310b2104391b09150919031403192b6b2966495b1959153 box27709_11_gram23_run32_eq (run_from_eq row27709Orientation.signs 32 18 0x913292312130321092b6b296329595b1b2a1923152902130321092b6b2963295b195915395b1b2a15290213053105210321092b6b296a1b53295b19595b1b2a15091903152902130321092b6b296a1b53295b195915395b121b052905310b210521092b6 box27709_11_gram23_run64_eq (box27709_11_gram23_run96_eq)))

def box27709_11_gram23 : Tree 12 := .close 114 0x913292312130321092b6b296329595b1b2a1923152902130321092b6b2963295b195915395b1b2a15290213053105210321092b6b296a1b53295b19595b1b2a15091903152902130321092b6b296a1b53295b195915395b121b052905310b210521092b652a6b296b195b09495b165b1b09150919031403121b0b21061b992b6b296b1956194b094915395b15310b2104391b09150919031403192b6b2966495b195915395b165b164b14351543121b05310b1956194b09495b154914391b0915091b2616431903161b992b6b296b1959153b26143519531531061b992b65491b2915091
private theorem box27709_11_gram23_checked : box27709_11_gram23.checkToFrom row27709Orientation.signs (fun _ => false) box27709_11_gram13_right = true :=
  Tree.checkToFrom_close_eq box27709_11_gram23_run (by decide +kernel)

def box27709_11_gram13 : Tree 12 := .split 0 0x0 1 9 (163651696754916) box27709_11_gram14 box27709_11_gram23
private theorem box27709_11_gram13_checked : box27709_11_gram13.checkToFrom row27709Orientation.signs (fun _ => false) box27709_11_gram12_left = true :=
  Tree.checkToFrom_split_eq box27709_11_gram13_run box27709_11_gram13_left_eq box27709_11_gram13_right_eq box27709_11_gram14_checked box27709_11_gram23_checked

private def box27709_11_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27709_11_gram12_right.bind (run row27709Orientation.signs 1 0xb091))).map Grid.toRows)
private def box27709_11_gram24_run0 : Option (Grid 12) := box27709_11_gram24_run0Rows.map Grid.ofRows
private theorem box27709_11_gram24_run0_eq : (box27709_11_gram12_right.bind (run row27709Orientation.signs 1 0xb091)) = box27709_11_gram24_run0 := by decide +kernel

private theorem box27709_11_gram24_run : box27709_11_gram12_right.bind (run row27709Orientation.signs 1 0xb091) = box27709_11_gram24_run0 :=
  box27709_11_gram24_run0_eq

def box27709_11_gram24 : Tree 12 := .close 1 0xb091
private theorem box27709_11_gram24_checked : box27709_11_gram24.checkToFrom row27709Orientation.signs (fun _ => false) box27709_11_gram12_right = true :=
  Tree.checkToFrom_close_eq box27709_11_gram24_run (by decide +kernel)

def box27709_11_gram12 : Tree 12 := .split 0 0x0 1 11 (74572513370781) box27709_11_gram13 box27709_11_gram24
private theorem box27709_11_gram12_checked : box27709_11_gram12.checkToFrom row27709Orientation.signs (fun _ => false) box27709_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box27709_11_gram12_run box27709_11_gram12_left_eq box27709_11_gram12_right_eq box27709_11_gram13_checked box27709_11_gram24_checked

def box27709_11_gram0 : Tree 12 := .split 6 0x3210b2962130b39792b6b296 1 9 (126491482290291) box27709_11_gram1 box27709_11_gram12
private theorem box27709_11_gram0_checked : box27709_11_gram0.checkToFrom row27709Orientation.signs (fun _ => false) box27709_11_start = true :=
  Tree.checkToFrom_split_eq box27709_11_gram0_run box27709_11_gram0_left_eq box27709_11_gram0_right_eq box27709_11_gram1_checked box27709_11_gram12_checked

def box27709_11 : CoherenceTree 12 := .box box27709_11_gram0

theorem box27709_11_checked : box27709_11.withAngles row27709Pattern row27709Orientation.signs row27709Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27709Pattern) (s := row27709Orientation.signs) (cuts := row27709Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box27709_11_gram0)
    box27709_11_start_eq box27709_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
