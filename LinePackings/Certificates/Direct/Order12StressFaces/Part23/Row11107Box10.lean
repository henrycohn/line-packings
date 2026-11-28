module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11107Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11107Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11107 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11107_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11107Pattern row11107Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box11107_10_start : Option (Grid 12) := box11107_10_startRows.map Grid.ofRows
private theorem box11107_10_start_eq : (some (angleStart row11107Pattern row11107Cuts (207851678114774, 208221114021707))) = box11107_10_start := by decide +kernel

private def box11107_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_10_start.bind (run row11107Orientation.signs 5 0xb4a9b387a04240212140))).map Grid.toRows)
private def box11107_10_gram0_run0 : Option (Grid 12) := box11107_10_gram0_run0Rows.map Grid.ofRows
private theorem box11107_10_gram0_run0_eq : (box11107_10_start.bind (run row11107Orientation.signs 5 0xb4a9b387a04240212140)) = box11107_10_gram0_run0 := by decide +kernel

private theorem box11107_10_gram0_run : box11107_10_start.bind (run row11107Orientation.signs 5 0xb4a9b387a04240212140) = box11107_10_gram0_run0 :=
  box11107_10_gram0_run0_eq

private def box11107_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_10_gram0_run0 0 0 1 9 (118922601472234) false).map Grid.toRows)
private def box11107_10_gram0_left : Option (Grid 12) := box11107_10_gram0_leftRows.map Grid.ofRows
private theorem box11107_10_gram0_left_eq : splitChild? row11107Orientation.signs box11107_10_gram0_run0 0 0 1 9 (118922601472234) false = box11107_10_gram0_left := by decide +kernel

private def box11107_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_10_gram0_run0 0 0 1 9 (118922601472234) true).map Grid.toRows)
private def box11107_10_gram0_right : Option (Grid 12) := box11107_10_gram0_rightRows.map Grid.ofRows
private theorem box11107_10_gram0_right_eq : splitChild? row11107Orientation.signs box11107_10_gram0_run0 0 0 1 9 (118922601472234) true = box11107_10_gram0_right := by decide +kernel

private def box11107_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_10_gram0_left.bind (run row11107Orientation.signs 2 0xb1a4a194))).map Grid.toRows)
private def box11107_10_gram1_run0 : Option (Grid 12) := box11107_10_gram1_run0Rows.map Grid.ofRows
private theorem box11107_10_gram1_run0_eq : (box11107_10_gram0_left.bind (run row11107Orientation.signs 2 0xb1a4a194)) = box11107_10_gram1_run0 := by decide +kernel

private theorem box11107_10_gram1_run : box11107_10_gram0_left.bind (run row11107Orientation.signs 2 0xb1a4a194) = box11107_10_gram1_run0 :=
  box11107_10_gram1_run0_eq

private def box11107_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_10_gram1_run0 0 0 3 9 (118922601472234) false).map Grid.toRows)
private def box11107_10_gram1_left : Option (Grid 12) := box11107_10_gram1_leftRows.map Grid.ofRows
private theorem box11107_10_gram1_left_eq : splitChild? row11107Orientation.signs box11107_10_gram1_run0 0 0 3 9 (118922601472234) false = box11107_10_gram1_left := by decide +kernel

private def box11107_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_10_gram1_run0 0 0 3 9 (118922601472234) true).map Grid.toRows)
private def box11107_10_gram1_right : Option (Grid 12) := box11107_10_gram1_rightRows.map Grid.ofRows
private theorem box11107_10_gram1_right_eq : splitChild? row11107Orientation.signs box11107_10_gram1_run0 0 0 3 9 (118922601472234) true = box11107_10_gram1_right := by decide +kernel

private def box11107_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_10_gram1_left.bind (run row11107Orientation.signs 7 0xa9b7a79191baa1b9b197b173b397))).map Grid.toRows)
private def box11107_10_gram2_run0 : Option (Grid 12) := box11107_10_gram2_run0Rows.map Grid.ofRows
private theorem box11107_10_gram2_run0_eq : (box11107_10_gram1_left.bind (run row11107Orientation.signs 7 0xa9b7a79191baa1b9b197b173b397)) = box11107_10_gram2_run0 := by decide +kernel

private theorem box11107_10_gram2_run : box11107_10_gram1_left.bind (run row11107Orientation.signs 7 0xa9b7a79191baa1b9b197b173b397) = box11107_10_gram2_run0 :=
  box11107_10_gram2_run0_eq

def box11107_10_gram2 : Tree 12 := .close 7 0xa9b7a79191baa1b9b197b173b397
private theorem box11107_10_gram2_checked : box11107_10_gram2.checkToFrom row11107Orientation.signs (fun _ => false) box11107_10_gram1_left = true :=
  Tree.checkToFrom_close_eq box11107_10_gram2_run (by decide +kernel)

private theorem box11107_10_gram3_run : box11107_10_gram1_right.bind (run row11107Orientation.signs 0 0x0) = box11107_10_gram1_right :=
  run_from_zero row11107Orientation.signs 0 box11107_10_gram1_right

private def box11107_10_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_10_gram1_right 0 0 1 9 (74273345197498) false).map Grid.toRows)
private def box11107_10_gram3_left : Option (Grid 12) := box11107_10_gram3_leftRows.map Grid.ofRows
private theorem box11107_10_gram3_left_eq : splitChild? row11107Orientation.signs box11107_10_gram1_right 0 0 1 9 (74273345197498) false = box11107_10_gram3_left := by decide +kernel

private def box11107_10_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_10_gram1_right 0 0 1 9 (74273345197498) true).map Grid.toRows)
private def box11107_10_gram3_right : Option (Grid 12) := box11107_10_gram3_rightRows.map Grid.ofRows
private theorem box11107_10_gram3_right_eq : splitChild? row11107Orientation.signs box11107_10_gram1_right 0 0 1 9 (74273345197498) true = box11107_10_gram3_right := by decide +kernel

private def box11107_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_10_gram3_left.bind (run row11107Orientation.signs 2 0xa9b7a791))).map Grid.toRows)
private def box11107_10_gram4_run0 : Option (Grid 12) := box11107_10_gram4_run0Rows.map Grid.ofRows
private theorem box11107_10_gram4_run0_eq : (box11107_10_gram3_left.bind (run row11107Orientation.signs 2 0xa9b7a791)) = box11107_10_gram4_run0 := by decide +kernel

private theorem box11107_10_gram4_run : box11107_10_gram3_left.bind (run row11107Orientation.signs 2 0xa9b7a791) = box11107_10_gram4_run0 :=
  box11107_10_gram4_run0_eq

def box11107_10_gram4 : Tree 12 := .close 2 0xa9b7a791
private theorem box11107_10_gram4_checked : box11107_10_gram4.checkToFrom row11107Orientation.signs (fun _ => false) box11107_10_gram3_left = true :=
  Tree.checkToFrom_close_eq box11107_10_gram4_run (by decide +kernel)

private def box11107_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_10_gram3_right.bind (run row11107Orientation.signs 7 0x40314310403143104031a7914391))).map Grid.toRows)
private def box11107_10_gram5_run0 : Option (Grid 12) := box11107_10_gram5_run0Rows.map Grid.ofRows
private theorem box11107_10_gram5_run0_eq : (box11107_10_gram3_right.bind (run row11107Orientation.signs 7 0x40314310403143104031a7914391)) = box11107_10_gram5_run0 := by decide +kernel

private theorem box11107_10_gram5_run : box11107_10_gram3_right.bind (run row11107Orientation.signs 7 0x40314310403143104031a7914391) = box11107_10_gram5_run0 :=
  box11107_10_gram5_run0_eq

private def box11107_10_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_10_gram5_run0 0 0 3 9 (152948693068607) false).map Grid.toRows)
private def box11107_10_gram5_left : Option (Grid 12) := box11107_10_gram5_leftRows.map Grid.ofRows
private theorem box11107_10_gram5_left_eq : splitChild? row11107Orientation.signs box11107_10_gram5_run0 0 0 3 9 (152948693068607) false = box11107_10_gram5_left := by decide +kernel

private def box11107_10_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_10_gram5_run0 0 0 3 9 (152948693068607) true).map Grid.toRows)
private def box11107_10_gram5_right : Option (Grid 12) := box11107_10_gram5_rightRows.map Grid.ofRows
private theorem box11107_10_gram5_right_eq : splitChild? row11107Orientation.signs box11107_10_gram5_run0 0 0 3 9 (152948693068607) true = box11107_10_gram5_right := by decide +kernel

private def box11107_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_10_gram5_left.bind (run row11107Orientation.signs 2 0xa9b79783))).map Grid.toRows)
private def box11107_10_gram6_run0 : Option (Grid 12) := box11107_10_gram6_run0Rows.map Grid.ofRows
private theorem box11107_10_gram6_run0_eq : (box11107_10_gram5_left.bind (run row11107Orientation.signs 2 0xa9b79783)) = box11107_10_gram6_run0 := by decide +kernel

private theorem box11107_10_gram6_run : box11107_10_gram5_left.bind (run row11107Orientation.signs 2 0xa9b79783) = box11107_10_gram6_run0 :=
  box11107_10_gram6_run0_eq

def box11107_10_gram6 : Tree 12 := .close 2 0xa9b79783
private theorem box11107_10_gram6_checked : box11107_10_gram6.checkToFrom row11107Orientation.signs (fun _ => false) box11107_10_gram5_left = true :=
  Tree.checkToFrom_close_eq box11107_10_gram6_run (by decide +kernel)

private def box11107_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_10_gram5_right.bind (run row11107Orientation.signs 6 0x97baa7b9a9b7978393414310))).map Grid.toRows)
private def box11107_10_gram7_run0 : Option (Grid 12) := box11107_10_gram7_run0Rows.map Grid.ofRows
private theorem box11107_10_gram7_run0_eq : (box11107_10_gram5_right.bind (run row11107Orientation.signs 6 0x97baa7b9a9b7978393414310)) = box11107_10_gram7_run0 := by decide +kernel

private theorem box11107_10_gram7_run : box11107_10_gram5_right.bind (run row11107Orientation.signs 6 0x97baa7b9a9b7978393414310) = box11107_10_gram7_run0 :=
  box11107_10_gram7_run0_eq

def box11107_10_gram7 : Tree 12 := .close 6 0x97baa7b9a9b7978393414310
private theorem box11107_10_gram7_checked : box11107_10_gram7.checkToFrom row11107Orientation.signs (fun _ => false) box11107_10_gram5_right = true :=
  Tree.checkToFrom_close_eq box11107_10_gram7_run (by decide +kernel)

def box11107_10_gram5 : Tree 12 := .split 7 0x40314310403143104031a7914391 3 9 (152948693068607) box11107_10_gram6 box11107_10_gram7
private theorem box11107_10_gram5_checked : box11107_10_gram5.checkToFrom row11107Orientation.signs (fun _ => false) box11107_10_gram3_right = true :=
  Tree.checkToFrom_split_eq box11107_10_gram5_run box11107_10_gram5_left_eq box11107_10_gram5_right_eq box11107_10_gram6_checked box11107_10_gram7_checked

def box11107_10_gram3 : Tree 12 := .split 0 0x0 1 9 (74273345197498) box11107_10_gram4 box11107_10_gram5
private theorem box11107_10_gram3_checked : box11107_10_gram3.checkToFrom row11107Orientation.signs (fun _ => false) box11107_10_gram1_right = true :=
  Tree.checkToFrom_split_eq box11107_10_gram3_run box11107_10_gram3_left_eq box11107_10_gram3_right_eq box11107_10_gram4_checked box11107_10_gram5_checked

def box11107_10_gram1 : Tree 12 := .split 2 0xb1a4a194 3 9 (118922601472234) box11107_10_gram2 box11107_10_gram3
private theorem box11107_10_gram1_checked : box11107_10_gram1.checkToFrom row11107Orientation.signs (fun _ => false) box11107_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box11107_10_gram1_run box11107_10_gram1_left_eq box11107_10_gram1_right_eq box11107_10_gram2_checked box11107_10_gram3_checked

private theorem box11107_10_gram8_run : box11107_10_gram0_right.bind (run row11107Orientation.signs 0 0x0) = box11107_10_gram0_right :=
  run_from_zero row11107Orientation.signs 0 box11107_10_gram0_right

private def box11107_10_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_10_gram0_right 0 0 3 9 (118922601472234) false).map Grid.toRows)
private def box11107_10_gram8_left : Option (Grid 12) := box11107_10_gram8_leftRows.map Grid.ofRows
private theorem box11107_10_gram8_left_eq : splitChild? row11107Orientation.signs box11107_10_gram0_right 0 0 3 9 (118922601472234) false = box11107_10_gram8_left := by decide +kernel

private def box11107_10_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_10_gram0_right 0 0 3 9 (118922601472234) true).map Grid.toRows)
private def box11107_10_gram8_right : Option (Grid 12) := box11107_10_gram8_rightRows.map Grid.ofRows
private theorem box11107_10_gram8_right_eq : splitChild? row11107Orientation.signs box11107_10_gram0_right 0 0 3 9 (118922601472234) true = box11107_10_gram8_right := by decide +kernel

private def box11107_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_10_gram8_left.bind (run row11107Orientation.signs 2 0xb173b397))).map Grid.toRows)
private def box11107_10_gram9_run0 : Option (Grid 12) := box11107_10_gram9_run0Rows.map Grid.ofRows
private theorem box11107_10_gram9_run0_eq : (box11107_10_gram8_left.bind (run row11107Orientation.signs 2 0xb173b397)) = box11107_10_gram9_run0 := by decide +kernel

private theorem box11107_10_gram9_run : box11107_10_gram8_left.bind (run row11107Orientation.signs 2 0xb173b397) = box11107_10_gram9_run0 :=
  box11107_10_gram9_run0_eq

private def box11107_10_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_10_gram9_run0 0 0 1 9 (163571857746970) false).map Grid.toRows)
private def box11107_10_gram9_left : Option (Grid 12) := box11107_10_gram9_leftRows.map Grid.ofRows
private theorem box11107_10_gram9_left_eq : splitChild? row11107Orientation.signs box11107_10_gram9_run0 0 0 1 9 (163571857746970) false = box11107_10_gram9_left := by decide +kernel

private def box11107_10_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_10_gram9_run0 0 0 1 9 (163571857746970) true).map Grid.toRows)
private def box11107_10_gram9_right : Option (Grid 12) := box11107_10_gram9_rightRows.map Grid.ofRows
private theorem box11107_10_gram9_right_eq : splitChild? row11107Orientation.signs box11107_10_gram9_run0 0 0 1 9 (163571857746970) true = box11107_10_gram9_right := by decide +kernel

private def box11107_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_10_gram9_left.bind (run row11107Orientation.signs 2 0xb1966194))).map Grid.toRows)
private def box11107_10_gram10_run0 : Option (Grid 12) := box11107_10_gram10_run0Rows.map Grid.ofRows
private theorem box11107_10_gram10_run0_eq : (box11107_10_gram9_left.bind (run row11107Orientation.signs 2 0xb1966194)) = box11107_10_gram10_run0 := by decide +kernel

private theorem box11107_10_gram10_run : box11107_10_gram9_left.bind (run row11107Orientation.signs 2 0xb1966194) = box11107_10_gram10_run0 :=
  box11107_10_gram10_run0_eq

private def box11107_10_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_10_gram10_run0 0 0 3 9 (74273345197498) false).map Grid.toRows)
private def box11107_10_gram10_left : Option (Grid 12) := box11107_10_gram10_leftRows.map Grid.ofRows
private theorem box11107_10_gram10_left_eq : splitChild? row11107Orientation.signs box11107_10_gram10_run0 0 0 3 9 (74273345197498) false = box11107_10_gram10_left := by decide +kernel

private def box11107_10_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_10_gram10_run0 0 0 3 9 (74273345197498) true).map Grid.toRows)
private def box11107_10_gram10_right : Option (Grid 12) := box11107_10_gram10_rightRows.map Grid.ofRows
private theorem box11107_10_gram10_right_eq : splitChild? row11107Orientation.signs box11107_10_gram10_run0 0 0 3 9 (74273345197498) true = box11107_10_gram10_right := by decide +kernel

private def box11107_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_10_gram10_left.bind (run row11107Orientation.signs 14 0xb194b9a391a3a193b183b873a93193baa3b9b3a9a398a3b7b3978193))).map Grid.toRows)
private def box11107_10_gram11_run0 : Option (Grid 12) := box11107_10_gram11_run0Rows.map Grid.ofRows
private theorem box11107_10_gram11_run0_eq : (box11107_10_gram10_left.bind (run row11107Orientation.signs 14 0xb194b9a391a3a193b183b873a93193baa3b9b3a9a398a3b7b3978193)) = box11107_10_gram11_run0 := by decide +kernel

private theorem box11107_10_gram11_run : box11107_10_gram10_left.bind (run row11107Orientation.signs 14 0xb194b9a391a3a193b183b873a93193baa3b9b3a9a398a3b7b3978193) = box11107_10_gram11_run0 :=
  box11107_10_gram11_run0_eq

def box11107_10_gram11 : Tree 12 := .close 14 0xb194b9a391a3a193b183b873a93193baa3b9b3a9a398a3b7b3978193
private theorem box11107_10_gram11_checked : box11107_10_gram11.checkToFrom row11107Orientation.signs (fun _ => false) box11107_10_gram10_left = true :=
  Tree.checkToFrom_close_eq box11107_10_gram11_run (by decide +kernel)

private def box11107_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_10_gram10_right.bind (run row11107Orientation.signs 6 0xb961b931b397b197b1939783))).map Grid.toRows)
private def box11107_10_gram12_run0 : Option (Grid 12) := box11107_10_gram12_run0Rows.map Grid.ofRows
private theorem box11107_10_gram12_run0_eq : (box11107_10_gram10_right.bind (run row11107Orientation.signs 6 0xb961b931b397b197b1939783)) = box11107_10_gram12_run0 := by decide +kernel

private theorem box11107_10_gram12_run : box11107_10_gram10_right.bind (run row11107Orientation.signs 6 0xb961b931b397b197b1939783) = box11107_10_gram12_run0 :=
  box11107_10_gram12_run0_eq

def box11107_10_gram12 : Tree 12 := .close 6 0xb961b931b397b197b1939783
private theorem box11107_10_gram12_checked : box11107_10_gram12.checkToFrom row11107Orientation.signs (fun _ => false) box11107_10_gram10_right = true :=
  Tree.checkToFrom_close_eq box11107_10_gram12_run (by decide +kernel)

def box11107_10_gram10 : Tree 12 := .split 2 0xb1966194 3 9 (74273345197498) box11107_10_gram11 box11107_10_gram12
private theorem box11107_10_gram10_checked : box11107_10_gram10.checkToFrom row11107Orientation.signs (fun _ => false) box11107_10_gram9_left = true :=
  Tree.checkToFrom_split_eq box11107_10_gram10_run box11107_10_gram10_left_eq box11107_10_gram10_right_eq box11107_10_gram11_checked box11107_10_gram12_checked

private def box11107_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_10_gram9_right.bind (run row11107Orientation.signs 3 0xb19661949341))).map Grid.toRows)
private def box11107_10_gram13_run0 : Option (Grid 12) := box11107_10_gram13_run0Rows.map Grid.ofRows
private theorem box11107_10_gram13_run0_eq : (box11107_10_gram9_right.bind (run row11107Orientation.signs 3 0xb19661949341)) = box11107_10_gram13_run0 := by decide +kernel

private theorem box11107_10_gram13_run : box11107_10_gram9_right.bind (run row11107Orientation.signs 3 0xb19661949341) = box11107_10_gram13_run0 :=
  box11107_10_gram13_run0_eq

private def box11107_10_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_10_gram13_run0 0 0 3 9 (75763684426593) false).map Grid.toRows)
private def box11107_10_gram13_left : Option (Grid 12) := box11107_10_gram13_leftRows.map Grid.ofRows
private theorem box11107_10_gram13_left_eq : splitChild? row11107Orientation.signs box11107_10_gram13_run0 0 0 3 9 (75763684426593) false = box11107_10_gram13_left := by decide +kernel

private def box11107_10_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_10_gram13_run0 0 0 3 9 (75763684426593) true).map Grid.toRows)
private def box11107_10_gram13_right : Option (Grid 12) := box11107_10_gram13_rightRows.map Grid.ofRows
private theorem box11107_10_gram13_right_eq : splitChild? row11107Orientation.signs box11107_10_gram13_run0 0 0 3 9 (75763684426593) true = box11107_10_gram13_right := by decide +kernel

private def box11107_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_10_gram13_left.bind (run row11107Orientation.signs 16 0x10a3a193a093a983a1434391907193baa3b9a398a3b7b397a097709390839031))).map Grid.toRows)
private def box11107_10_gram14_run0 : Option (Grid 12) := box11107_10_gram14_run0Rows.map Grid.ofRows
private theorem box11107_10_gram14_run0_eq : (box11107_10_gram13_left.bind (run row11107Orientation.signs 16 0x10a3a193a093a983a1434391907193baa3b9a398a3b7b397a097709390839031)) = box11107_10_gram14_run0 := by decide +kernel

private theorem box11107_10_gram14_run : box11107_10_gram13_left.bind (run row11107Orientation.signs 16 0x10a3a193a093a983a1434391907193baa3b9a398a3b7b397a097709390839031) = box11107_10_gram14_run0 :=
  box11107_10_gram14_run0_eq

def box11107_10_gram14 : Tree 12 := .close 16 0x10a3a193a093a983a1434391907193baa3b9a398a3b7b397a097709390839031
private theorem box11107_10_gram14_checked : box11107_10_gram14.checkToFrom row11107Orientation.signs (fun _ => false) box11107_10_gram13_left = true :=
  Tree.checkToFrom_close_eq box11107_10_gram14_run (by decide +kernel)

private def box11107_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_10_gram13_right.bind (run row11107Orientation.signs 12 0x978397b193b1b971b96171b9b197b183b873b39781939783))).map Grid.toRows)
private def box11107_10_gram15_run0 : Option (Grid 12) := box11107_10_gram15_run0Rows.map Grid.ofRows
private theorem box11107_10_gram15_run0_eq : (box11107_10_gram13_right.bind (run row11107Orientation.signs 12 0x978397b193b1b971b96171b9b197b183b873b39781939783)) = box11107_10_gram15_run0 := by decide +kernel

private theorem box11107_10_gram15_run : box11107_10_gram13_right.bind (run row11107Orientation.signs 12 0x978397b193b1b971b96171b9b197b183b873b39781939783) = box11107_10_gram15_run0 :=
  box11107_10_gram15_run0_eq

def box11107_10_gram15 : Tree 12 := .close 12 0x978397b193b1b971b96171b9b197b183b873b39781939783
private theorem box11107_10_gram15_checked : box11107_10_gram15.checkToFrom row11107Orientation.signs (fun _ => false) box11107_10_gram13_right = true :=
  Tree.checkToFrom_close_eq box11107_10_gram15_run (by decide +kernel)

def box11107_10_gram13 : Tree 12 := .split 3 0xb19661949341 3 9 (75763684426593) box11107_10_gram14 box11107_10_gram15
private theorem box11107_10_gram13_checked : box11107_10_gram13.checkToFrom row11107Orientation.signs (fun _ => false) box11107_10_gram9_right = true :=
  Tree.checkToFrom_split_eq box11107_10_gram13_run box11107_10_gram13_left_eq box11107_10_gram13_right_eq box11107_10_gram14_checked box11107_10_gram15_checked

def box11107_10_gram9 : Tree 12 := .split 2 0xb173b397 1 9 (163571857746970) box11107_10_gram10 box11107_10_gram13
private theorem box11107_10_gram9_checked : box11107_10_gram9.checkToFrom row11107Orientation.signs (fun _ => false) box11107_10_gram8_left = true :=
  Tree.checkToFrom_split_eq box11107_10_gram9_run box11107_10_gram9_left_eq box11107_10_gram9_right_eq box11107_10_gram10_checked box11107_10_gram13_checked

private theorem box11107_10_gram16_run : box11107_10_gram8_right.bind (run row11107Orientation.signs 0 0x0) = box11107_10_gram8_right :=
  run_from_zero row11107Orientation.signs 0 box11107_10_gram8_right

private def box11107_10_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_10_gram8_right 0 0 1 9 (163571857746970) false).map Grid.toRows)
private def box11107_10_gram16_left : Option (Grid 12) := box11107_10_gram16_leftRows.map Grid.ofRows
private theorem box11107_10_gram16_left_eq : splitChild? row11107Orientation.signs box11107_10_gram8_right 0 0 1 9 (163571857746970) false = box11107_10_gram16_left := by decide +kernel

private def box11107_10_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_10_gram8_right 0 0 1 9 (163571857746970) true).map Grid.toRows)
private def box11107_10_gram16_right : Option (Grid 12) := box11107_10_gram16_rightRows.map Grid.ofRows
private theorem box11107_10_gram16_right_eq : splitChild? row11107Orientation.signs box11107_10_gram8_right 0 0 1 9 (163571857746970) true = box11107_10_gram16_right := by decide +kernel

private def box11107_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_10_gram16_left.bind (run row11107Orientation.signs 1 0x6194))).map Grid.toRows)
private def box11107_10_gram17_run0 : Option (Grid 12) := box11107_10_gram17_run0Rows.map Grid.ofRows
private theorem box11107_10_gram17_run0_eq : (box11107_10_gram16_left.bind (run row11107Orientation.signs 1 0x6194)) = box11107_10_gram17_run0 := by decide +kernel

private theorem box11107_10_gram17_run : box11107_10_gram16_left.bind (run row11107Orientation.signs 1 0x6194) = box11107_10_gram17_run0 :=
  box11107_10_gram17_run0_eq

private def box11107_10_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_10_gram17_run0 0 0 3 9 (163571857746970) false).map Grid.toRows)
private def box11107_10_gram17_left : Option (Grid 12) := box11107_10_gram17_leftRows.map Grid.ofRows
private theorem box11107_10_gram17_left_eq : splitChild? row11107Orientation.signs box11107_10_gram17_run0 0 0 3 9 (163571857746970) false = box11107_10_gram17_left := by decide +kernel

private def box11107_10_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_10_gram17_run0 0 0 3 9 (163571857746970) true).map Grid.toRows)
private def box11107_10_gram17_right : Option (Grid 12) := box11107_10_gram17_rightRows.map Grid.ofRows
private theorem box11107_10_gram17_right_eq : splitChild? row11107Orientation.signs box11107_10_gram17_run0 0 0 3 9 (163571857746970) true = box11107_10_gram17_right := by decide +kernel

private def box11107_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_10_gram17_left.bind (run row11107Orientation.signs 10 0x41a9a9b791a7a19797a1a791a971a7b9a1979783))).map Grid.toRows)
private def box11107_10_gram18_run0 : Option (Grid 12) := box11107_10_gram18_run0Rows.map Grid.ofRows
private theorem box11107_10_gram18_run0_eq : (box11107_10_gram17_left.bind (run row11107Orientation.signs 10 0x41a9a9b791a7a19797a1a791a971a7b9a1979783)) = box11107_10_gram18_run0 := by decide +kernel

private theorem box11107_10_gram18_run : box11107_10_gram17_left.bind (run row11107Orientation.signs 10 0x41a9a9b791a7a19797a1a791a971a7b9a1979783) = box11107_10_gram18_run0 :=
  box11107_10_gram18_run0_eq

def box11107_10_gram18 : Tree 12 := .close 10 0x41a9a9b791a7a19797a1a791a971a7b9a1979783
private theorem box11107_10_gram18_checked : box11107_10_gram18.checkToFrom row11107Orientation.signs (fun _ => false) box11107_10_gram17_left = true :=
  Tree.checkToFrom_close_eq box11107_10_gram18_run (by decide +kernel)

private def box11107_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_10_gram17_right.bind (run row11107Orientation.signs 1 0x3210))).map Grid.toRows)
private def box11107_10_gram19_run0 : Option (Grid 12) := box11107_10_gram19_run0Rows.map Grid.ofRows
private theorem box11107_10_gram19_run0_eq : (box11107_10_gram17_right.bind (run row11107Orientation.signs 1 0x3210)) = box11107_10_gram19_run0 := by decide +kernel

private theorem box11107_10_gram19_run : box11107_10_gram17_right.bind (run row11107Orientation.signs 1 0x3210) = box11107_10_gram19_run0 :=
  box11107_10_gram19_run0_eq

private def box11107_10_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_10_gram19_run0 0 0 3 9 (185896485884338) false).map Grid.toRows)
private def box11107_10_gram19_left : Option (Grid 12) := box11107_10_gram19_leftRows.map Grid.ofRows
private theorem box11107_10_gram19_left_eq : splitChild? row11107Orientation.signs box11107_10_gram19_run0 0 0 3 9 (185896485884338) false = box11107_10_gram19_left := by decide +kernel

private def box11107_10_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_10_gram19_run0 0 0 3 9 (185896485884338) true).map Grid.toRows)
private def box11107_10_gram19_right : Option (Grid 12) := box11107_10_gram19_rightRows.map Grid.ofRows
private theorem box11107_10_gram19_right_eq : splitChild? row11107Orientation.signs box11107_10_gram19_run0 0 0 3 9 (185896485884338) true = box11107_10_gram19_right := by decide +kernel

private def box11107_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_10_gram19_left.bind (run row11107Orientation.signs 5 0x97a1a971a7b9a1979783))).map Grid.toRows)
private def box11107_10_gram20_run0 : Option (Grid 12) := box11107_10_gram20_run0Rows.map Grid.ofRows
private theorem box11107_10_gram20_run0_eq : (box11107_10_gram19_left.bind (run row11107Orientation.signs 5 0x97a1a971a7b9a1979783)) = box11107_10_gram20_run0 := by decide +kernel

private theorem box11107_10_gram20_run : box11107_10_gram19_left.bind (run row11107Orientation.signs 5 0x97a1a971a7b9a1979783) = box11107_10_gram20_run0 :=
  box11107_10_gram20_run0_eq

def box11107_10_gram20 : Tree 12 := .close 5 0x97a1a971a7b9a1979783
private theorem box11107_10_gram20_checked : box11107_10_gram20.checkToFrom row11107Orientation.signs (fun _ => false) box11107_10_gram19_left = true :=
  Tree.checkToFrom_close_eq box11107_10_gram20_run (by decide +kernel)

private def box11107_10_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_10_gram19_right.bind (run row11107Orientation.signs 14 0x4081904184906094408190418490408184904031a197819343919031))).map Grid.toRows)
private def box11107_10_gram21_run0 : Option (Grid 12) := box11107_10_gram21_run0Rows.map Grid.ofRows
private theorem box11107_10_gram21_run0_eq : (box11107_10_gram19_right.bind (run row11107Orientation.signs 14 0x4081904184906094408190418490408184904031a197819343919031)) = box11107_10_gram21_run0 := by decide +kernel

private theorem box11107_10_gram21_run : box11107_10_gram19_right.bind (run row11107Orientation.signs 14 0x4081904184906094408190418490408184904031a197819343919031) = box11107_10_gram21_run0 :=
  box11107_10_gram21_run0_eq

private def box11107_10_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_10_gram21_run0 0 0 1 9 (141247229609602) false).map Grid.toRows)
private def box11107_10_gram21_left : Option (Grid 12) := box11107_10_gram21_leftRows.map Grid.ofRows
private theorem box11107_10_gram21_left_eq : splitChild? row11107Orientation.signs box11107_10_gram21_run0 0 0 1 9 (141247229609602) false = box11107_10_gram21_left := by decide +kernel

private def box11107_10_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_10_gram21_run0 0 0 1 9 (141247229609602) true).map Grid.toRows)
private def box11107_10_gram21_right : Option (Grid 12) := box11107_10_gram21_rightRows.map Grid.ofRows
private theorem box11107_10_gram21_right_eq : splitChild? row11107Orientation.signs box11107_10_gram21_run0 0 0 1 9 (141247229609602) true = box11107_10_gram21_right := by decide +kernel

private def box11107_10_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_10_gram21_left.bind (run row11107Orientation.signs 9 0x74baa7b9b4a9a9b797837483a79143914310))).map Grid.toRows)
private def box11107_10_gram22_run0 : Option (Grid 12) := box11107_10_gram22_run0Rows.map Grid.ofRows
private theorem box11107_10_gram22_run0_eq : (box11107_10_gram21_left.bind (run row11107Orientation.signs 9 0x74baa7b9b4a9a9b797837483a79143914310)) = box11107_10_gram22_run0 := by decide +kernel

private theorem box11107_10_gram22_run : box11107_10_gram21_left.bind (run row11107Orientation.signs 9 0x74baa7b9b4a9a9b797837483a79143914310) = box11107_10_gram22_run0 :=
  box11107_10_gram22_run0_eq

def box11107_10_gram22 : Tree 12 := .close 9 0x74baa7b9b4a9a9b797837483a79143914310
private theorem box11107_10_gram22_checked : box11107_10_gram22.checkToFrom row11107Orientation.signs (fun _ => false) box11107_10_gram21_left = true :=
  Tree.checkToFrom_close_eq box11107_10_gram22_run (by decide +kernel)

private def box11107_10_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_10_gram21_right.bind (run row11107Orientation.signs 28 0x906363b7b3966321213032102163632121303210216376916321324021306320639461946094216363914391408190318490324063204310))).map Grid.toRows)
private def box11107_10_gram23_run0 : Option (Grid 12) := box11107_10_gram23_run0Rows.map Grid.ofRows
private theorem box11107_10_gram23_run0_eq : (box11107_10_gram21_right.bind (run row11107Orientation.signs 28 0x906363b7b3966321213032102163632121303210216376916321324021306320639461946094216363914391408190318490324063204310)) = box11107_10_gram23_run0 := by decide +kernel

private theorem box11107_10_gram23_run : box11107_10_gram21_right.bind (run row11107Orientation.signs 28 0x906363b7b3966321213032102163632121303210216376916321324021306320639461946094216363914391408190318490324063204310) = box11107_10_gram23_run0 :=
  box11107_10_gram23_run0_eq

def box11107_10_gram23 : Tree 12 := .close 28 0x906363b7b3966321213032102163632121303210216376916321324021306320639461946094216363914391408190318490324063204310
private theorem box11107_10_gram23_checked : box11107_10_gram23.checkToFrom row11107Orientation.signs (fun _ => false) box11107_10_gram21_right = true :=
  Tree.checkToFrom_close_eq box11107_10_gram23_run (by decide +kernel)

def box11107_10_gram21 : Tree 12 := .split 14 0x4081904184906094408190418490408184904031a197819343919031 1 9 (141247229609602) box11107_10_gram22 box11107_10_gram23
private theorem box11107_10_gram21_checked : box11107_10_gram21.checkToFrom row11107Orientation.signs (fun _ => false) box11107_10_gram19_right = true :=
  Tree.checkToFrom_split_eq box11107_10_gram21_run box11107_10_gram21_left_eq box11107_10_gram21_right_eq box11107_10_gram22_checked box11107_10_gram23_checked

def box11107_10_gram19 : Tree 12 := .split 1 0x3210 3 9 (185896485884338) box11107_10_gram20 box11107_10_gram21
private theorem box11107_10_gram19_checked : box11107_10_gram19.checkToFrom row11107Orientation.signs (fun _ => false) box11107_10_gram17_right = true :=
  Tree.checkToFrom_split_eq box11107_10_gram19_run box11107_10_gram19_left_eq box11107_10_gram19_right_eq box11107_10_gram20_checked box11107_10_gram21_checked

def box11107_10_gram17 : Tree 12 := .split 1 0x6194 3 9 (163571857746970) box11107_10_gram18 box11107_10_gram19
private theorem box11107_10_gram17_checked : box11107_10_gram17.checkToFrom row11107Orientation.signs (fun _ => false) box11107_10_gram16_left = true :=
  Tree.checkToFrom_split_eq box11107_10_gram17_run box11107_10_gram17_left_eq box11107_10_gram17_right_eq box11107_10_gram18_checked box11107_10_gram19_checked

private def box11107_10_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_10_gram16_right.bind (run row11107Orientation.signs 1 0xb196))).map Grid.toRows)
private def box11107_10_gram24_run0 : Option (Grid 12) := box11107_10_gram24_run0Rows.map Grid.ofRows
private theorem box11107_10_gram24_run0_eq : (box11107_10_gram16_right.bind (run row11107Orientation.signs 1 0xb196)) = box11107_10_gram24_run0 := by decide +kernel

private theorem box11107_10_gram24_run : box11107_10_gram16_right.bind (run row11107Orientation.signs 1 0xb196) = box11107_10_gram24_run0 :=
  box11107_10_gram24_run0_eq

private def box11107_10_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_10_gram24_run0 0 0 3 9 (163571857746970) false).map Grid.toRows)
private def box11107_10_gram24_left : Option (Grid 12) := box11107_10_gram24_leftRows.map Grid.ofRows
private theorem box11107_10_gram24_left_eq : splitChild? row11107Orientation.signs box11107_10_gram24_run0 0 0 3 9 (163571857746970) false = box11107_10_gram24_left := by decide +kernel

private def box11107_10_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_10_gram24_run0 0 0 3 9 (163571857746970) true).map Grid.toRows)
private def box11107_10_gram24_right : Option (Grid 12) := box11107_10_gram24_rightRows.map Grid.ofRows
private theorem box11107_10_gram24_right_eq : splitChild? row11107Orientation.signs box11107_10_gram24_run0 0 0 3 9 (163571857746970) true = box11107_10_gram24_right := by decide +kernel

private def box11107_10_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_10_gram24_left.bind (run row11107Orientation.signs 6 0xb173b397b387b8a7a7b99783))).map Grid.toRows)
private def box11107_10_gram25_run0 : Option (Grid 12) := box11107_10_gram25_run0Rows.map Grid.ofRows
private theorem box11107_10_gram25_run0_eq : (box11107_10_gram24_left.bind (run row11107Orientation.signs 6 0xb173b397b387b8a7a7b99783)) = box11107_10_gram25_run0 := by decide +kernel

private theorem box11107_10_gram25_run : box11107_10_gram24_left.bind (run row11107Orientation.signs 6 0xb173b397b387b8a7a7b99783) = box11107_10_gram25_run0 :=
  box11107_10_gram25_run0_eq

private def box11107_10_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_10_gram25_run0 0 0 1 9 (185896485884338) false).map Grid.toRows)
private def box11107_10_gram25_left : Option (Grid 12) := box11107_10_gram25_leftRows.map Grid.ofRows
private theorem box11107_10_gram25_left_eq : splitChild? row11107Orientation.signs box11107_10_gram25_run0 0 0 1 9 (185896485884338) false = box11107_10_gram25_left := by decide +kernel

private def box11107_10_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_10_gram25_run0 0 0 1 9 (185896485884338) true).map Grid.toRows)
private def box11107_10_gram25_right : Option (Grid 12) := box11107_10_gram25_rightRows.map Grid.ofRows
private theorem box11107_10_gram25_right_eq : splitChild? row11107Orientation.signs box11107_10_gram25_run0 0 0 1 9 (185896485884338) true = box11107_10_gram25_right := by decide +kernel

private def box11107_10_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_10_gram25_left.bind (run row11107Orientation.signs 10 0x31b993b8b39891b7b197b1966194b193b873b391))).map Grid.toRows)
private def box11107_10_gram26_run0 : Option (Grid 12) := box11107_10_gram26_run0Rows.map Grid.ofRows
private theorem box11107_10_gram26_run0_eq : (box11107_10_gram25_left.bind (run row11107Orientation.signs 10 0x31b993b8b39891b7b197b1966194b193b873b391)) = box11107_10_gram26_run0 := by decide +kernel

private theorem box11107_10_gram26_run : box11107_10_gram25_left.bind (run row11107Orientation.signs 10 0x31b993b8b39891b7b197b1966194b193b873b391) = box11107_10_gram26_run0 :=
  box11107_10_gram26_run0_eq

def box11107_10_gram26 : Tree 12 := .close 10 0x31b993b8b39891b7b197b1966194b193b873b391
private theorem box11107_10_gram26_checked : box11107_10_gram26.checkToFrom row11107Orientation.signs (fun _ => false) box11107_10_gram25_left = true :=
  Tree.checkToFrom_close_eq box11107_10_gram26_run (by decide +kernel)

private def box11107_10_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_10_gram25_right.bind (run row11107Orientation.signs 7 0xb97393b1b391b931b1a9a197b196))).map Grid.toRows)
private def box11107_10_gram27_run0 : Option (Grid 12) := box11107_10_gram27_run0Rows.map Grid.ofRows
private theorem box11107_10_gram27_run0_eq : (box11107_10_gram25_right.bind (run row11107Orientation.signs 7 0xb97393b1b391b931b1a9a197b196)) = box11107_10_gram27_run0 := by decide +kernel

private theorem box11107_10_gram27_run : box11107_10_gram25_right.bind (run row11107Orientation.signs 7 0xb97393b1b391b931b1a9a197b196) = box11107_10_gram27_run0 :=
  box11107_10_gram27_run0_eq

def box11107_10_gram27 : Tree 12 := .close 7 0xb97393b1b391b931b1a9a197b196
private theorem box11107_10_gram27_checked : box11107_10_gram27.checkToFrom row11107Orientation.signs (fun _ => false) box11107_10_gram25_right = true :=
  Tree.checkToFrom_close_eq box11107_10_gram27_run (by decide +kernel)

def box11107_10_gram25 : Tree 12 := .split 6 0xb173b397b387b8a7a7b99783 1 9 (185896485884338) box11107_10_gram26 box11107_10_gram27
private theorem box11107_10_gram25_checked : box11107_10_gram25.checkToFrom row11107Orientation.signs (fun _ => false) box11107_10_gram24_left = true :=
  Tree.checkToFrom_split_eq box11107_10_gram25_run box11107_10_gram25_left_eq box11107_10_gram25_right_eq box11107_10_gram26_checked box11107_10_gram27_checked

private def box11107_10_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_10_gram24_right.bind (run row11107Orientation.signs 1 0x8193))).map Grid.toRows)
private def box11107_10_gram28_run0 : Option (Grid 12) := box11107_10_gram28_run0Rows.map Grid.ofRows
private theorem box11107_10_gram28_run0_eq : (box11107_10_gram24_right.bind (run row11107Orientation.signs 1 0x8193)) = box11107_10_gram28_run0 := by decide +kernel

private theorem box11107_10_gram28_run : box11107_10_gram24_right.bind (run row11107Orientation.signs 1 0x8193) = box11107_10_gram28_run0 :=
  box11107_10_gram28_run0_eq

private def box11107_10_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_10_gram28_run0 0 0 1 9 (185896485884338) false).map Grid.toRows)
private def box11107_10_gram28_left : Option (Grid 12) := box11107_10_gram28_leftRows.map Grid.ofRows
private theorem box11107_10_gram28_left_eq : splitChild? row11107Orientation.signs box11107_10_gram28_run0 0 0 1 9 (185896485884338) false = box11107_10_gram28_left := by decide +kernel

private def box11107_10_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_10_gram28_run0 0 0 1 9 (185896485884338) true).map Grid.toRows)
private def box11107_10_gram28_right : Option (Grid 12) := box11107_10_gram28_rightRows.map Grid.ofRows
private theorem box11107_10_gram28_right_eq : splitChild? row11107Orientation.signs box11107_10_gram28_run0 0 0 1 9 (185896485884338) true = box11107_10_gram28_right := by decide +kernel

private def box11107_10_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_10_gram28_left.bind (run row11107Orientation.signs 2 0xb1966194))).map Grid.toRows)
private def box11107_10_gram29_run0 : Option (Grid 12) := box11107_10_gram29_run0Rows.map Grid.ofRows
private theorem box11107_10_gram29_run0_eq : (box11107_10_gram28_left.bind (run row11107Orientation.signs 2 0xb1966194)) = box11107_10_gram29_run0 := by decide +kernel

private theorem box11107_10_gram29_run : box11107_10_gram28_left.bind (run row11107Orientation.signs 2 0xb1966194) = box11107_10_gram29_run0 :=
  box11107_10_gram29_run0_eq

private def box11107_10_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_10_gram29_run0 0 0 3 9 (185896485884338) false).map Grid.toRows)
private def box11107_10_gram29_left : Option (Grid 12) := box11107_10_gram29_leftRows.map Grid.ofRows
private theorem box11107_10_gram29_left_eq : splitChild? row11107Orientation.signs box11107_10_gram29_run0 0 0 3 9 (185896485884338) false = box11107_10_gram29_left := by decide +kernel

private def box11107_10_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_10_gram29_run0 0 0 3 9 (185896485884338) true).map Grid.toRows)
private def box11107_10_gram29_right : Option (Grid 12) := box11107_10_gram29_rightRows.map Grid.ofRows
private theorem box11107_10_gram29_right_eq : splitChild? row11107Orientation.signs box11107_10_gram29_run0 0 0 3 9 (185896485884338) true = box11107_10_gram29_right := by decide +kernel

private def box11107_10_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_10_gram29_left.bind (run row11107Orientation.signs 7 0x973171b9b1a9a197a971a7b99783))).map Grid.toRows)
private def box11107_10_gram30_run0 : Option (Grid 12) := box11107_10_gram30_run0Rows.map Grid.ofRows
private theorem box11107_10_gram30_run0_eq : (box11107_10_gram29_left.bind (run row11107Orientation.signs 7 0x973171b9b1a9a197a971a7b99783)) = box11107_10_gram30_run0 := by decide +kernel

private theorem box11107_10_gram30_run : box11107_10_gram29_left.bind (run row11107Orientation.signs 7 0x973171b9b1a9a197a971a7b99783) = box11107_10_gram30_run0 :=
  box11107_10_gram30_run0_eq

def box11107_10_gram30 : Tree 12 := .close 7 0x973171b9b1a9a197a971a7b99783
private theorem box11107_10_gram30_checked : box11107_10_gram30.checkToFrom row11107Orientation.signs (fun _ => false) box11107_10_gram29_left = true :=
  Tree.checkToFrom_close_eq box11107_10_gram30_run (by decide +kernel)

private theorem box11107_10_gram31_run : box11107_10_gram29_right.bind (run row11107Orientation.signs 0 0x0) = box11107_10_gram29_right :=
  run_from_zero row11107Orientation.signs 0 box11107_10_gram29_right

private def box11107_10_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_10_gram29_right 0 0 3 9 (197058799953022) false).map Grid.toRows)
private def box11107_10_gram31_left : Option (Grid 12) := box11107_10_gram31_leftRows.map Grid.ofRows
private theorem box11107_10_gram31_left_eq : splitChild? row11107Orientation.signs box11107_10_gram29_right 0 0 3 9 (197058799953022) false = box11107_10_gram31_left := by decide +kernel

private def box11107_10_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_10_gram29_right 0 0 3 9 (197058799953022) true).map Grid.toRows)
private def box11107_10_gram31_right : Option (Grid 12) := box11107_10_gram31_rightRows.map Grid.ofRows
private theorem box11107_10_gram31_right_eq : splitChild? row11107Orientation.signs box11107_10_gram29_right 0 0 3 9 (197058799953022) true = box11107_10_gram31_right := by decide +kernel

private def box11107_10_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_10_gram31_left.bind (run row11107Orientation.signs 5 0xa971a7b9a1b9b1979783))).map Grid.toRows)
private def box11107_10_gram32_run0 : Option (Grid 12) := box11107_10_gram32_run0Rows.map Grid.ofRows
private theorem box11107_10_gram32_run0_eq : (box11107_10_gram31_left.bind (run row11107Orientation.signs 5 0xa971a7b9a1b9b1979783)) = box11107_10_gram32_run0 := by decide +kernel

private theorem box11107_10_gram32_run : box11107_10_gram31_left.bind (run row11107Orientation.signs 5 0xa971a7b9a1b9b1979783) = box11107_10_gram32_run0 :=
  box11107_10_gram32_run0_eq

def box11107_10_gram32 : Tree 12 := .close 5 0xa971a7b9a1b9b1979783
private theorem box11107_10_gram32_checked : box11107_10_gram32.checkToFrom row11107Orientation.signs (fun _ => false) box11107_10_gram31_left = true :=
  Tree.checkToFrom_close_eq box11107_10_gram32_run (by decide +kernel)

private def box11107_10_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_10_gram31_right.bind (run row11107Orientation.signs 5 0xa971a7b9a1b9b1979783))).map Grid.toRows)
private def box11107_10_gram33_run0 : Option (Grid 12) := box11107_10_gram33_run0Rows.map Grid.ofRows
private theorem box11107_10_gram33_run0_eq : (box11107_10_gram31_right.bind (run row11107Orientation.signs 5 0xa971a7b9a1b9b1979783)) = box11107_10_gram33_run0 := by decide +kernel

private theorem box11107_10_gram33_run : box11107_10_gram31_right.bind (run row11107Orientation.signs 5 0xa971a7b9a1b9b1979783) = box11107_10_gram33_run0 :=
  box11107_10_gram33_run0_eq

def box11107_10_gram33 : Tree 12 := .close 5 0xa971a7b9a1b9b1979783
private theorem box11107_10_gram33_checked : box11107_10_gram33.checkToFrom row11107Orientation.signs (fun _ => false) box11107_10_gram31_right = true :=
  Tree.checkToFrom_close_eq box11107_10_gram33_run (by decide +kernel)

def box11107_10_gram31 : Tree 12 := .split 0 0x0 3 9 (197058799953022) box11107_10_gram32 box11107_10_gram33
private theorem box11107_10_gram31_checked : box11107_10_gram31.checkToFrom row11107Orientation.signs (fun _ => false) box11107_10_gram29_right = true :=
  Tree.checkToFrom_split_eq box11107_10_gram31_run box11107_10_gram31_left_eq box11107_10_gram31_right_eq box11107_10_gram32_checked box11107_10_gram33_checked

def box11107_10_gram29 : Tree 12 := .split 2 0xb1966194 3 9 (185896485884338) box11107_10_gram30 box11107_10_gram31
private theorem box11107_10_gram29_checked : box11107_10_gram29.checkToFrom row11107Orientation.signs (fun _ => false) box11107_10_gram28_left = true :=
  Tree.checkToFrom_split_eq box11107_10_gram29_run box11107_10_gram29_left_eq box11107_10_gram29_right_eq box11107_10_gram30_checked box11107_10_gram31_checked

private def box11107_10_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_10_gram28_right.bind (run row11107Orientation.signs 7 0x40818490b1966194845343919031))).map Grid.toRows)
private def box11107_10_gram34_run0 : Option (Grid 12) := box11107_10_gram34_run0Rows.map Grid.ofRows
private theorem box11107_10_gram34_run0_eq : (box11107_10_gram28_right.bind (run row11107Orientation.signs 7 0x40818490b1966194845343919031)) = box11107_10_gram34_run0 := by decide +kernel

private theorem box11107_10_gram34_run : box11107_10_gram28_right.bind (run row11107Orientation.signs 7 0x40818490b1966194845343919031) = box11107_10_gram34_run0 :=
  box11107_10_gram34_run0_eq

private def box11107_10_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_10_gram34_run0 0 0 3 9 (185896485884338) false).map Grid.toRows)
private def box11107_10_gram34_left : Option (Grid 12) := box11107_10_gram34_leftRows.map Grid.ofRows
private theorem box11107_10_gram34_left_eq : splitChild? row11107Orientation.signs box11107_10_gram34_run0 0 0 3 9 (185896485884338) false = box11107_10_gram34_left := by decide +kernel

private def box11107_10_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_10_gram34_run0 0 0 3 9 (185896485884338) true).map Grid.toRows)
private def box11107_10_gram34_right : Option (Grid 12) := box11107_10_gram34_rightRows.map Grid.ofRows
private theorem box11107_10_gram34_right_eq : splitChild? row11107Orientation.signs box11107_10_gram34_run0 0 0 3 9 (185896485884338) true = box11107_10_gram34_right := by decide +kernel

private def box11107_10_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_10_gram34_left.bind (run row11107Orientation.signs 23 0xb983b873b391b130b0a9b397a097b387b0966094709370838043408184904398b8a74081a7b98193978343919031))).map Grid.toRows)
private def box11107_10_gram35_run0 : Option (Grid 12) := box11107_10_gram35_run0Rows.map Grid.ofRows
private theorem box11107_10_gram35_run0_eq : (box11107_10_gram34_left.bind (run row11107Orientation.signs 23 0xb983b873b391b130b0a9b397a097b387b0966094709370838043408184904398b8a74081a7b98193978343919031)) = box11107_10_gram35_run0 := by decide +kernel

private theorem box11107_10_gram35_run : box11107_10_gram34_left.bind (run row11107Orientation.signs 23 0xb983b873b391b130b0a9b397a097b387b0966094709370838043408184904398b8a74081a7b98193978343919031) = box11107_10_gram35_run0 :=
  box11107_10_gram35_run0_eq

def box11107_10_gram35 : Tree 12 := .close 23 0xb983b873b391b130b0a9b397a097b387b0966094709370838043408184904398b8a74081a7b98193978343919031
private theorem box11107_10_gram35_checked : box11107_10_gram35.checkToFrom row11107Orientation.signs (fun _ => false) box11107_10_gram34_left = true :=
  Tree.checkToFrom_close_eq box11107_10_gram35_run (by decide +kernel)

private def box11107_10_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_10_gram34_right.bind (run row11107Orientation.signs 32 0x817686946194918481b3718386b176b18490b398b197b38781b3b1837183804376814081b871b3718641b1804398b3878694819481b37183b871b371b0318490b180b197b387819481b371838043b081b871b37140318490b1804398b197b097b3878194718370838043b0817081b871b0618490b1a94398b197a1978194609471838043a79140318490a1b94398b197a1978194403184904398b897819397839031))).map Grid.toRows)
private def box11107_10_gram36_run0 : Option (Grid 12) := box11107_10_gram36_run0Rows.map Grid.ofRows
private theorem box11107_10_gram36_run0_eq : (box11107_10_gram34_right.bind (run row11107Orientation.signs 32 0x817686946194918481b3718386b176b18490b398b197b38781b3b1837183804376814081b871b3718641b1804398b3878694819481b37183b871b371b0318490b180b197b387819481b371838043b081b871b37140318490b1804398b197b097b3878194718370838043b0817081b871b0618490b1a94398b197a1978194609471838043a79140318490a1b94398b197a1978194403184904398b897819397839031)) = box11107_10_gram36_run0 := by decide +kernel

private def box11107_10_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_10_gram36_run0.bind (run row11107Orientation.signs 32 0x817686946194918481b3718386b176b18490b398b197b38781b3b1837183804376814081b871b3718641b1804398b3878694819481b37183b871b371b0318490b180b197b387819481b371838043b081b871b37140318490b1804398b197b097b387))).map Grid.toRows)
private def box11107_10_gram36_run32 : Option (Grid 12) := box11107_10_gram36_run32Rows.map Grid.ofRows
private theorem box11107_10_gram36_run32_eq : (box11107_10_gram36_run0.bind (run row11107Orientation.signs 32 0x817686946194918481b3718386b176b18490b398b197b38781b3b1837183804376814081b871b3718641b1804398b3878694819481b37183b871b371b0318490b180b197b387819481b371838043b081b871b37140318490b1804398b197b097b387)) = box11107_10_gram36_run32 := by decide +kernel

private def box11107_10_gram36_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_10_gram36_run32.bind (run row11107Orientation.signs 17 0x817686946194918481b3718386b176b18490b398b197b38781b3b183718380437681))).map Grid.toRows)
private def box11107_10_gram36_run64 : Option (Grid 12) := box11107_10_gram36_run64Rows.map Grid.ofRows
private theorem box11107_10_gram36_run64_eq : (box11107_10_gram36_run32.bind (run row11107Orientation.signs 17 0x817686946194918481b3718386b176b18490b398b197b38781b3b183718380437681)) = box11107_10_gram36_run64 := by decide +kernel

private theorem box11107_10_gram36_run : box11107_10_gram34_right.bind (run row11107Orientation.signs 81 0x817686946194918481b3718386b176b18490b398b197b38781b3b1837183804376814081b871b3718641b1804398b3878694819481b37183b871b371b0318490b180b197b387819481b371838043b081b871b37140318490b1804398b197b097b3878194718370838043b0817081b871b0618490b1a94398b197a1978194609471838043a79140318490a1b94398b197a1978194403184904398b897819397839031) = box11107_10_gram36_run64 :=
  run_from_eq row11107Orientation.signs 32 49 0x817686946194918481b3718386b176b18490b398b197b38781b3b1837183804376814081b871b3718641b1804398b3878694819481b37183b871b371b0318490b180b197b387819481b371838043b081b871b37140318490b1804398b197b097b3878194718370838043b0817081b871b0618490b1a94398b197a1978194609471838043a79140318490a1b94398b197a1978194403184904398b897819397839031 box11107_10_gram36_run0_eq (run_from_eq row11107Orientation.signs 32 17 0x817686946194918481b3718386b176b18490b398b197b38781b3b1837183804376814081b871b3718641b1804398b3878694819481b37183b871b371b0318490b180b197b387819481b371838043b081b871b37140318490b1804398b197b097b387 box11107_10_gram36_run32_eq (box11107_10_gram36_run64_eq))

def box11107_10_gram36 : Tree 12 := .close 81 0x817686946194918481b3718386b176b18490b398b197b38781b3b1837183804376814081b871b3718641b1804398b3878694819481b37183b871b371b0318490b180b197b387819481b371838043b081b871b37140318490b1804398b197b097b3878194718370838043b0817081b871b0618490b1a94398b197a1978194609471838043a79140318490a1b94398b197a1978194403184904398b897819397839031
private theorem box11107_10_gram36_checked : box11107_10_gram36.checkToFrom row11107Orientation.signs (fun _ => false) box11107_10_gram34_right = true :=
  Tree.checkToFrom_close_eq box11107_10_gram36_run (by decide +kernel)

def box11107_10_gram34 : Tree 12 := .split 7 0x40818490b1966194845343919031 3 9 (185896485884338) box11107_10_gram35 box11107_10_gram36
private theorem box11107_10_gram34_checked : box11107_10_gram34.checkToFrom row11107Orientation.signs (fun _ => false) box11107_10_gram28_right = true :=
  Tree.checkToFrom_split_eq box11107_10_gram34_run box11107_10_gram34_left_eq box11107_10_gram34_right_eq box11107_10_gram35_checked box11107_10_gram36_checked

def box11107_10_gram28 : Tree 12 := .split 1 0x8193 1 9 (185896485884338) box11107_10_gram29 box11107_10_gram34
private theorem box11107_10_gram28_checked : box11107_10_gram28.checkToFrom row11107Orientation.signs (fun _ => false) box11107_10_gram24_right = true :=
  Tree.checkToFrom_split_eq box11107_10_gram28_run box11107_10_gram28_left_eq box11107_10_gram28_right_eq box11107_10_gram29_checked box11107_10_gram34_checked

def box11107_10_gram24 : Tree 12 := .split 1 0xb196 3 9 (163571857746970) box11107_10_gram25 box11107_10_gram28
private theorem box11107_10_gram24_checked : box11107_10_gram24.checkToFrom row11107Orientation.signs (fun _ => false) box11107_10_gram16_right = true :=
  Tree.checkToFrom_split_eq box11107_10_gram24_run box11107_10_gram24_left_eq box11107_10_gram24_right_eq box11107_10_gram25_checked box11107_10_gram28_checked

def box11107_10_gram16 : Tree 12 := .split 0 0x0 1 9 (163571857746970) box11107_10_gram17 box11107_10_gram24
private theorem box11107_10_gram16_checked : box11107_10_gram16.checkToFrom row11107Orientation.signs (fun _ => false) box11107_10_gram8_right = true :=
  Tree.checkToFrom_split_eq box11107_10_gram16_run box11107_10_gram16_left_eq box11107_10_gram16_right_eq box11107_10_gram17_checked box11107_10_gram24_checked

def box11107_10_gram8 : Tree 12 := .split 0 0x0 3 9 (118922601472234) box11107_10_gram9 box11107_10_gram16
private theorem box11107_10_gram8_checked : box11107_10_gram8.checkToFrom row11107Orientation.signs (fun _ => false) box11107_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box11107_10_gram8_run box11107_10_gram8_left_eq box11107_10_gram8_right_eq box11107_10_gram9_checked box11107_10_gram16_checked

def box11107_10_gram0 : Tree 12 := .split 5 0xb4a9b387a04240212140 1 9 (118922601472234) box11107_10_gram1 box11107_10_gram8
private theorem box11107_10_gram0_checked : box11107_10_gram0.checkToFrom row11107Orientation.signs (fun _ => false) box11107_10_start = true :=
  Tree.checkToFrom_split_eq box11107_10_gram0_run box11107_10_gram0_left_eq box11107_10_gram0_right_eq box11107_10_gram1_checked box11107_10_gram8_checked

def box11107_10 : CoherenceTree 12 := .box box11107_10_gram0

theorem box11107_10_checked : box11107_10.withAngles row11107Pattern row11107Orientation.signs row11107Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11107Pattern) (s := row11107Orientation.signs) (cuts := row11107Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box11107_10_gram0)
    box11107_10_start_eq box11107_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
