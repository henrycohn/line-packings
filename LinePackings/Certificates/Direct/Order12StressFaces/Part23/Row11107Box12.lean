module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11107Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11107Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11107 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11107_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11107Pattern row11107Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box11107_12_start : Option (Grid 12) := box11107_12_startRows.map Grid.ofRows
private theorem box11107_12_start_eq : (some (angleStart row11107Pattern row11107Cuts (208590549928640, 208959985835573))) = box11107_12_start := by decide +kernel

private def box11107_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_12_start.bind (run row11107Orientation.signs 7 0x40212140b3874021b897b4a2a042))).map Grid.toRows)
private def box11107_12_gram0_run0 : Option (Grid 12) := box11107_12_gram0_run0Rows.map Grid.ofRows
private theorem box11107_12_gram0_run0_eq : (box11107_12_start.bind (run row11107Orientation.signs 7 0x40212140b3874021b897b4a2a042)) = box11107_12_gram0_run0 := by decide +kernel

private theorem box11107_12_gram0_run : box11107_12_start.bind (run row11107Orientation.signs 7 0x40212140b3874021b897b4a2a042) = box11107_12_gram0_run0 :=
  box11107_12_gram0_run0_eq

private def box11107_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_12_gram0_run0 0 0 1 9 (120321873988820) false).map Grid.toRows)
private def box11107_12_gram0_left : Option (Grid 12) := box11107_12_gram0_leftRows.map Grid.ofRows
private theorem box11107_12_gram0_left_eq : splitChild? row11107Orientation.signs box11107_12_gram0_run0 0 0 1 9 (120321873988820) false = box11107_12_gram0_left := by decide +kernel

private def box11107_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_12_gram0_run0 0 0 1 9 (120321873988820) true).map Grid.toRows)
private def box11107_12_gram0_right : Option (Grid 12) := box11107_12_gram0_rightRows.map Grid.ofRows
private theorem box11107_12_gram0_right_eq : splitChild? row11107Orientation.signs box11107_12_gram0_run0 0 0 1 9 (120321873988820) true = box11107_12_gram0_right := by decide +kernel

private def box11107_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_12_gram0_left.bind (run row11107Orientation.signs 2 0xb1a4a194))).map Grid.toRows)
private def box11107_12_gram1_run0 : Option (Grid 12) := box11107_12_gram1_run0Rows.map Grid.ofRows
private theorem box11107_12_gram1_run0_eq : (box11107_12_gram0_left.bind (run row11107Orientation.signs 2 0xb1a4a194)) = box11107_12_gram1_run0 := by decide +kernel

private theorem box11107_12_gram1_run : box11107_12_gram0_left.bind (run row11107Orientation.signs 2 0xb1a4a194) = box11107_12_gram1_run0 :=
  box11107_12_gram1_run0_eq

private def box11107_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_12_gram1_run0 0 0 3 9 (120321873988820) false).map Grid.toRows)
private def box11107_12_gram1_left : Option (Grid 12) := box11107_12_gram1_leftRows.map Grid.ofRows
private theorem box11107_12_gram1_left_eq : splitChild? row11107Orientation.signs box11107_12_gram1_run0 0 0 3 9 (120321873988820) false = box11107_12_gram1_left := by decide +kernel

private def box11107_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_12_gram1_run0 0 0 3 9 (120321873988820) true).map Grid.toRows)
private def box11107_12_gram1_right : Option (Grid 12) := box11107_12_gram1_rightRows.map Grid.ofRows
private theorem box11107_12_gram1_right_eq : splitChild? row11107Orientation.signs box11107_12_gram1_run0 0 0 3 9 (120321873988820) true = box11107_12_gram1_right := by decide +kernel

private def box11107_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_12_gram1_left.bind (run row11107Orientation.signs 16 0x917397b193b1b97191ba71b9b1a9b197b1a4b46191baa1b9b197b193b173b397))).map Grid.toRows)
private def box11107_12_gram2_run0 : Option (Grid 12) := box11107_12_gram2_run0Rows.map Grid.ofRows
private theorem box11107_12_gram2_run0_eq : (box11107_12_gram1_left.bind (run row11107Orientation.signs 16 0x917397b193b1b97191ba71b9b1a9b197b1a4b46191baa1b9b197b193b173b397)) = box11107_12_gram2_run0 := by decide +kernel

private theorem box11107_12_gram2_run : box11107_12_gram1_left.bind (run row11107Orientation.signs 16 0x917397b193b1b97191ba71b9b1a9b197b1a4b46191baa1b9b197b193b173b397) = box11107_12_gram2_run0 :=
  box11107_12_gram2_run0_eq

def box11107_12_gram2 : Tree 12 := .close 16 0x917397b193b1b97191ba71b9b1a9b197b1a4b46191baa1b9b197b193b173b397
private theorem box11107_12_gram2_checked : box11107_12_gram2.checkToFrom row11107Orientation.signs (fun _ => false) box11107_12_gram1_left = true :=
  Tree.checkToFrom_close_eq box11107_12_gram2_run (by decide +kernel)

private def box11107_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_12_gram1_right.bind (run row11107Orientation.signs 3 0x403143104391))).map Grid.toRows)
private def box11107_12_gram3_run0 : Option (Grid 12) := box11107_12_gram3_run0Rows.map Grid.ofRows
private theorem box11107_12_gram3_run0_eq : (box11107_12_gram1_right.bind (run row11107Orientation.signs 3 0x403143104391)) = box11107_12_gram3_run0 := by decide +kernel

private theorem box11107_12_gram3_run : box11107_12_gram1_right.bind (run row11107Orientation.signs 3 0x403143104391) = box11107_12_gram3_run0 :=
  box11107_12_gram3_run0_eq

private def box11107_12_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_12_gram3_run0 0 0 1 9 (76002818065444) false).map Grid.toRows)
private def box11107_12_gram3_left : Option (Grid 12) := box11107_12_gram3_leftRows.map Grid.ofRows
private theorem box11107_12_gram3_left_eq : splitChild? row11107Orientation.signs box11107_12_gram3_run0 0 0 1 9 (76002818065444) false = box11107_12_gram3_left := by decide +kernel

private def box11107_12_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_12_gram3_run0 0 0 1 9 (76002818065444) true).map Grid.toRows)
private def box11107_12_gram3_right : Option (Grid 12) := box11107_12_gram3_rightRows.map Grid.ofRows
private theorem box11107_12_gram3_right_eq : splitChild? row11107Orientation.signs box11107_12_gram3_run0 0 0 1 9 (76002818065444) true = box11107_12_gram3_right := by decide +kernel

private def box11107_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_12_gram3_left.bind (run row11107Orientation.signs 5 0xa9b79783a79193414310))).map Grid.toRows)
private def box11107_12_gram4_run0 : Option (Grid 12) := box11107_12_gram4_run0Rows.map Grid.ofRows
private theorem box11107_12_gram4_run0_eq : (box11107_12_gram3_left.bind (run row11107Orientation.signs 5 0xa9b79783a79193414310)) = box11107_12_gram4_run0 := by decide +kernel

private theorem box11107_12_gram4_run : box11107_12_gram3_left.bind (run row11107Orientation.signs 5 0xa9b79783a79193414310) = box11107_12_gram4_run0 :=
  box11107_12_gram4_run0_eq

def box11107_12_gram4 : Tree 12 := .close 5 0xa9b79783a79193414310
private theorem box11107_12_gram4_checked : box11107_12_gram4.checkToFrom row11107Orientation.signs (fun _ => false) box11107_12_gram3_left = true :=
  Tree.checkToFrom_close_eq box11107_12_gram4_run (by decide +kernel)

private def box11107_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_12_gram3_right.bind (run row11107Orientation.signs 2 0xa7914391))).map Grid.toRows)
private def box11107_12_gram5_run0 : Option (Grid 12) := box11107_12_gram5_run0Rows.map Grid.ofRows
private theorem box11107_12_gram5_run0_eq : (box11107_12_gram3_right.bind (run row11107Orientation.signs 2 0xa7914391)) = box11107_12_gram5_run0 := by decide +kernel

private theorem box11107_12_gram5_run : box11107_12_gram3_right.bind (run row11107Orientation.signs 2 0xa7914391) = box11107_12_gram5_run0 :=
  box11107_12_gram5_run0_eq

private def box11107_12_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_12_gram5_run0 0 0 3 9 (153850954625896) false).map Grid.toRows)
private def box11107_12_gram5_left : Option (Grid 12) := box11107_12_gram5_leftRows.map Grid.ofRows
private theorem box11107_12_gram5_left_eq : splitChild? row11107Orientation.signs box11107_12_gram5_run0 0 0 3 9 (153850954625896) false = box11107_12_gram5_left := by decide +kernel

private def box11107_12_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_12_gram5_run0 0 0 3 9 (153850954625896) true).map Grid.toRows)
private def box11107_12_gram5_right : Option (Grid 12) := box11107_12_gram5_rightRows.map Grid.ofRows
private theorem box11107_12_gram5_right_eq : splitChild? row11107Orientation.signs box11107_12_gram5_run0 0 0 3 9 (153850954625896) true = box11107_12_gram5_right := by decide +kernel

private def box11107_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_12_gram5_left.bind (run row11107Orientation.signs 2 0xa9b79783))).map Grid.toRows)
private def box11107_12_gram6_run0 : Option (Grid 12) := box11107_12_gram6_run0Rows.map Grid.ofRows
private theorem box11107_12_gram6_run0_eq : (box11107_12_gram5_left.bind (run row11107Orientation.signs 2 0xa9b79783)) = box11107_12_gram6_run0 := by decide +kernel

private theorem box11107_12_gram6_run : box11107_12_gram5_left.bind (run row11107Orientation.signs 2 0xa9b79783) = box11107_12_gram6_run0 :=
  box11107_12_gram6_run0_eq

def box11107_12_gram6 : Tree 12 := .close 2 0xa9b79783
private theorem box11107_12_gram6_checked : box11107_12_gram6.checkToFrom row11107Orientation.signs (fun _ => false) box11107_12_gram5_left = true :=
  Tree.checkToFrom_close_eq box11107_12_gram6_run (by decide +kernel)

private def box11107_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_12_gram5_right.bind (run row11107Orientation.signs 9 0xa9b797839341431040314310439140314310))).map Grid.toRows)
private def box11107_12_gram7_run0 : Option (Grid 12) := box11107_12_gram7_run0Rows.map Grid.ofRows
private theorem box11107_12_gram7_run0_eq : (box11107_12_gram5_right.bind (run row11107Orientation.signs 9 0xa9b797839341431040314310439140314310)) = box11107_12_gram7_run0 := by decide +kernel

private theorem box11107_12_gram7_run : box11107_12_gram5_right.bind (run row11107Orientation.signs 9 0xa9b797839341431040314310439140314310) = box11107_12_gram7_run0 :=
  box11107_12_gram7_run0_eq

def box11107_12_gram7 : Tree 12 := .close 9 0xa9b797839341431040314310439140314310
private theorem box11107_12_gram7_checked : box11107_12_gram7.checkToFrom row11107Orientation.signs (fun _ => false) box11107_12_gram5_right = true :=
  Tree.checkToFrom_close_eq box11107_12_gram7_run (by decide +kernel)

def box11107_12_gram5 : Tree 12 := .split 2 0xa7914391 3 9 (153850954625896) box11107_12_gram6 box11107_12_gram7
private theorem box11107_12_gram5_checked : box11107_12_gram5.checkToFrom row11107Orientation.signs (fun _ => false) box11107_12_gram3_right = true :=
  Tree.checkToFrom_split_eq box11107_12_gram5_run box11107_12_gram5_left_eq box11107_12_gram5_right_eq box11107_12_gram6_checked box11107_12_gram7_checked

def box11107_12_gram3 : Tree 12 := .split 3 0x403143104391 1 9 (76002818065444) box11107_12_gram4 box11107_12_gram5
private theorem box11107_12_gram3_checked : box11107_12_gram3.checkToFrom row11107Orientation.signs (fun _ => false) box11107_12_gram1_right = true :=
  Tree.checkToFrom_split_eq box11107_12_gram3_run box11107_12_gram3_left_eq box11107_12_gram3_right_eq box11107_12_gram4_checked box11107_12_gram5_checked

def box11107_12_gram1 : Tree 12 := .split 2 0xb1a4a194 3 9 (120321873988820) box11107_12_gram2 box11107_12_gram3
private theorem box11107_12_gram1_checked : box11107_12_gram1.checkToFrom row11107Orientation.signs (fun _ => false) box11107_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box11107_12_gram1_run box11107_12_gram1_left_eq box11107_12_gram1_right_eq box11107_12_gram2_checked box11107_12_gram3_checked

private theorem box11107_12_gram8_run : box11107_12_gram0_right.bind (run row11107Orientation.signs 0 0x0) = box11107_12_gram0_right :=
  run_from_zero row11107Orientation.signs 0 box11107_12_gram0_right

private def box11107_12_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_12_gram0_right 0 0 3 9 (120321873988820) false).map Grid.toRows)
private def box11107_12_gram8_left : Option (Grid 12) := box11107_12_gram8_leftRows.map Grid.ofRows
private theorem box11107_12_gram8_left_eq : splitChild? row11107Orientation.signs box11107_12_gram0_right 0 0 3 9 (120321873988820) false = box11107_12_gram8_left := by decide +kernel

private def box11107_12_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_12_gram0_right 0 0 3 9 (120321873988820) true).map Grid.toRows)
private def box11107_12_gram8_right : Option (Grid 12) := box11107_12_gram8_rightRows.map Grid.ofRows
private theorem box11107_12_gram8_right_eq : splitChild? row11107Orientation.signs box11107_12_gram0_right 0 0 3 9 (120321873988820) true = box11107_12_gram8_right := by decide +kernel

private def box11107_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_12_gram8_left.bind (run row11107Orientation.signs 2 0xb173b397))).map Grid.toRows)
private def box11107_12_gram9_run0 : Option (Grid 12) := box11107_12_gram9_run0Rows.map Grid.ofRows
private theorem box11107_12_gram9_run0_eq : (box11107_12_gram8_left.bind (run row11107Orientation.signs 2 0xb173b397)) = box11107_12_gram9_run0 := by decide +kernel

private theorem box11107_12_gram9_run : box11107_12_gram8_left.bind (run row11107Orientation.signs 2 0xb173b397) = box11107_12_gram9_run0 :=
  box11107_12_gram9_run0_eq

private def box11107_12_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_12_gram9_run0 0 0 1 9 (164640929912196) false).map Grid.toRows)
private def box11107_12_gram9_left : Option (Grid 12) := box11107_12_gram9_leftRows.map Grid.ofRows
private theorem box11107_12_gram9_left_eq : splitChild? row11107Orientation.signs box11107_12_gram9_run0 0 0 1 9 (164640929912196) false = box11107_12_gram9_left := by decide +kernel

private def box11107_12_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_12_gram9_run0 0 0 1 9 (164640929912196) true).map Grid.toRows)
private def box11107_12_gram9_right : Option (Grid 12) := box11107_12_gram9_rightRows.map Grid.ofRows
private theorem box11107_12_gram9_right_eq : splitChild? row11107Orientation.signs box11107_12_gram9_run0 0 0 1 9 (164640929912196) true = box11107_12_gram9_right := by decide +kernel

private def box11107_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_12_gram9_left.bind (run row11107Orientation.signs 1 0xb196))).map Grid.toRows)
private def box11107_12_gram10_run0 : Option (Grid 12) := box11107_12_gram10_run0Rows.map Grid.ofRows
private theorem box11107_12_gram10_run0_eq : (box11107_12_gram9_left.bind (run row11107Orientation.signs 1 0xb196)) = box11107_12_gram10_run0 := by decide +kernel

private theorem box11107_12_gram10_run : box11107_12_gram9_left.bind (run row11107Orientation.signs 1 0xb196) = box11107_12_gram10_run0 :=
  box11107_12_gram10_run0_eq

private def box11107_12_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_12_gram10_run0 0 0 3 9 (76002818065444) false).map Grid.toRows)
private def box11107_12_gram10_left : Option (Grid 12) := box11107_12_gram10_leftRows.map Grid.ofRows
private theorem box11107_12_gram10_left_eq : splitChild? row11107Orientation.signs box11107_12_gram10_run0 0 0 3 9 (76002818065444) false = box11107_12_gram10_left := by decide +kernel

private def box11107_12_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_12_gram10_run0 0 0 3 9 (76002818065444) true).map Grid.toRows)
private def box11107_12_gram10_right : Option (Grid 12) := box11107_12_gram10_rightRows.map Grid.ofRows
private theorem box11107_12_gram10_right_eq : splitChild? row11107Orientation.signs box11107_12_gram10_run0 0 0 3 9 (76002818065444) true = box11107_12_gram10_right := by decide +kernel

private def box11107_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_12_gram10_left.bind (run row11107Orientation.signs 14 0xb197b1a4b9a3b4a3b493a19371939783439193baa3b9a398a3b7b397))).map Grid.toRows)
private def box11107_12_gram11_run0 : Option (Grid 12) := box11107_12_gram11_run0Rows.map Grid.ofRows
private theorem box11107_12_gram11_run0_eq : (box11107_12_gram10_left.bind (run row11107Orientation.signs 14 0xb197b1a4b9a3b4a3b493a19371939783439193baa3b9a398a3b7b397)) = box11107_12_gram11_run0 := by decide +kernel

private theorem box11107_12_gram11_run : box11107_12_gram10_left.bind (run row11107Orientation.signs 14 0xb197b1a4b9a3b4a3b493a19371939783439193baa3b9a398a3b7b397) = box11107_12_gram11_run0 :=
  box11107_12_gram11_run0_eq

def box11107_12_gram11 : Tree 12 := .close 14 0xb197b1a4b9a3b4a3b493a19371939783439193baa3b9a398a3b7b397
private theorem box11107_12_gram11_checked : box11107_12_gram11.checkToFrom row11107Orientation.signs (fun _ => false) box11107_12_gram10_left = true :=
  Tree.checkToFrom_close_eq box11107_12_gram11_run (by decide +kernel)

private def box11107_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_12_gram10_right.bind (run row11107Orientation.signs 12 0xa973a391a341a7b9a3b9a1b9a3b7b397a197b19397834391))).map Grid.toRows)
private def box11107_12_gram12_run0 : Option (Grid 12) := box11107_12_gram12_run0Rows.map Grid.ofRows
private theorem box11107_12_gram12_run0_eq : (box11107_12_gram10_right.bind (run row11107Orientation.signs 12 0xa973a391a341a7b9a3b9a1b9a3b7b397a197b19397834391)) = box11107_12_gram12_run0 := by decide +kernel

private theorem box11107_12_gram12_run : box11107_12_gram10_right.bind (run row11107Orientation.signs 12 0xa973a391a341a7b9a3b9a1b9a3b7b397a197b19397834391) = box11107_12_gram12_run0 :=
  box11107_12_gram12_run0_eq

def box11107_12_gram12 : Tree 12 := .close 12 0xa973a391a341a7b9a3b9a1b9a3b7b397a197b19397834391
private theorem box11107_12_gram12_checked : box11107_12_gram12.checkToFrom row11107Orientation.signs (fun _ => false) box11107_12_gram10_right = true :=
  Tree.checkToFrom_close_eq box11107_12_gram12_run (by decide +kernel)

def box11107_12_gram10 : Tree 12 := .split 1 0xb196 3 9 (76002818065444) box11107_12_gram11 box11107_12_gram12
private theorem box11107_12_gram10_checked : box11107_12_gram10.checkToFrom row11107Orientation.signs (fun _ => false) box11107_12_gram9_left = true :=
  Tree.checkToFrom_split_eq box11107_12_gram10_run box11107_12_gram10_left_eq box11107_12_gram10_right_eq box11107_12_gram11_checked box11107_12_gram12_checked

private def box11107_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_12_gram9_right.bind (run row11107Orientation.signs 3 0xb19661949341))).map Grid.toRows)
private def box11107_12_gram13_run0 : Option (Grid 12) := box11107_12_gram13_run0Rows.map Grid.ofRows
private theorem box11107_12_gram13_run0_eq : (box11107_12_gram9_right.bind (run row11107Orientation.signs 3 0xb19661949341)) = box11107_12_gram13_run0 := by decide +kernel

private theorem box11107_12_gram13_run : box11107_12_gram9_right.bind (run row11107Orientation.signs 3 0xb19661949341) = box11107_12_gram13_run0 :=
  box11107_12_gram13_run0_eq

private def box11107_12_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_12_gram13_run0 0 0 3 9 (77313014733820) false).map Grid.toRows)
private def box11107_12_gram13_left : Option (Grid 12) := box11107_12_gram13_leftRows.map Grid.ofRows
private theorem box11107_12_gram13_left_eq : splitChild? row11107Orientation.signs box11107_12_gram13_run0 0 0 3 9 (77313014733820) false = box11107_12_gram13_left := by decide +kernel

private def box11107_12_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_12_gram13_run0 0 0 3 9 (77313014733820) true).map Grid.toRows)
private def box11107_12_gram13_right : Option (Grid 12) := box11107_12_gram13_rightRows.map Grid.ofRows
private theorem box11107_12_gram13_right_eq : splitChild? row11107Orientation.signs box11107_12_gram13_run0 0 0 3 9 (77313014733820) true = box11107_12_gram13_right := by decide +kernel

private def box11107_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_12_gram13_left.bind (run row11107Orientation.signs 13 0xb164b4a3b493b183b873439193baa3b9b3a9a398a3b7b3978193))).map Grid.toRows)
private def box11107_12_gram14_run0 : Option (Grid 12) := box11107_12_gram14_run0Rows.map Grid.ofRows
private theorem box11107_12_gram14_run0_eq : (box11107_12_gram13_left.bind (run row11107Orientation.signs 13 0xb164b4a3b493b183b873439193baa3b9b3a9a398a3b7b3978193)) = box11107_12_gram14_run0 := by decide +kernel

private theorem box11107_12_gram14_run : box11107_12_gram13_left.bind (run row11107Orientation.signs 13 0xb164b4a3b493b183b873439193baa3b9b3a9a398a3b7b3978193) = box11107_12_gram14_run0 :=
  box11107_12_gram14_run0_eq

def box11107_12_gram14 : Tree 12 := .close 13 0xb164b4a3b493b183b873439193baa3b9b3a9a398a3b7b3978193
private theorem box11107_12_gram14_checked : box11107_12_gram14.checkToFrom row11107Orientation.signs (fun _ => false) box11107_12_gram13_left = true :=
  Tree.checkToFrom_close_eq box11107_12_gram14_run (by decide +kernel)

private def box11107_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_12_gram13_right.bind (run row11107Orientation.signs 14 0x987397b193b1b97171b9b397b19791b6b961b197b183b87381939783))).map Grid.toRows)
private def box11107_12_gram15_run0 : Option (Grid 12) := box11107_12_gram15_run0Rows.map Grid.ofRows
private theorem box11107_12_gram15_run0_eq : (box11107_12_gram13_right.bind (run row11107Orientation.signs 14 0x987397b193b1b97171b9b397b19791b6b961b197b183b87381939783)) = box11107_12_gram15_run0 := by decide +kernel

private theorem box11107_12_gram15_run : box11107_12_gram13_right.bind (run row11107Orientation.signs 14 0x987397b193b1b97171b9b397b19791b6b961b197b183b87381939783) = box11107_12_gram15_run0 :=
  box11107_12_gram15_run0_eq

def box11107_12_gram15 : Tree 12 := .close 14 0x987397b193b1b97171b9b397b19791b6b961b197b183b87381939783
private theorem box11107_12_gram15_checked : box11107_12_gram15.checkToFrom row11107Orientation.signs (fun _ => false) box11107_12_gram13_right = true :=
  Tree.checkToFrom_close_eq box11107_12_gram15_run (by decide +kernel)

def box11107_12_gram13 : Tree 12 := .split 3 0xb19661949341 3 9 (77313014733820) box11107_12_gram14 box11107_12_gram15
private theorem box11107_12_gram13_checked : box11107_12_gram13.checkToFrom row11107Orientation.signs (fun _ => false) box11107_12_gram9_right = true :=
  Tree.checkToFrom_split_eq box11107_12_gram13_run box11107_12_gram13_left_eq box11107_12_gram13_right_eq box11107_12_gram14_checked box11107_12_gram15_checked

def box11107_12_gram9 : Tree 12 := .split 2 0xb173b397 1 9 (164640929912196) box11107_12_gram10 box11107_12_gram13
private theorem box11107_12_gram9_checked : box11107_12_gram9.checkToFrom row11107Orientation.signs (fun _ => false) box11107_12_gram8_left = true :=
  Tree.checkToFrom_split_eq box11107_12_gram9_run box11107_12_gram9_left_eq box11107_12_gram9_right_eq box11107_12_gram10_checked box11107_12_gram13_checked

private theorem box11107_12_gram16_run : box11107_12_gram8_right.bind (run row11107Orientation.signs 0 0x0) = box11107_12_gram8_right :=
  run_from_zero row11107Orientation.signs 0 box11107_12_gram8_right

private def box11107_12_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_12_gram8_right 0 0 1 9 (164640929912196) false).map Grid.toRows)
private def box11107_12_gram16_left : Option (Grid 12) := box11107_12_gram16_leftRows.map Grid.ofRows
private theorem box11107_12_gram16_left_eq : splitChild? row11107Orientation.signs box11107_12_gram8_right 0 0 1 9 (164640929912196) false = box11107_12_gram16_left := by decide +kernel

private def box11107_12_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_12_gram8_right 0 0 1 9 (164640929912196) true).map Grid.toRows)
private def box11107_12_gram16_right : Option (Grid 12) := box11107_12_gram16_rightRows.map Grid.ofRows
private theorem box11107_12_gram16_right_eq : splitChild? row11107Orientation.signs box11107_12_gram8_right 0 0 1 9 (164640929912196) true = box11107_12_gram16_right := by decide +kernel

private theorem box11107_12_gram17_run : box11107_12_gram16_left.bind (run row11107Orientation.signs 0 0x0) = box11107_12_gram16_left :=
  run_from_zero row11107Orientation.signs 0 box11107_12_gram16_left

private def box11107_12_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_12_gram16_left 0 0 3 9 (164640929912196) false).map Grid.toRows)
private def box11107_12_gram17_left : Option (Grid 12) := box11107_12_gram17_leftRows.map Grid.ofRows
private theorem box11107_12_gram17_left_eq : splitChild? row11107Orientation.signs box11107_12_gram16_left 0 0 3 9 (164640929912196) false = box11107_12_gram17_left := by decide +kernel

private def box11107_12_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_12_gram16_left 0 0 3 9 (164640929912196) true).map Grid.toRows)
private def box11107_12_gram17_right : Option (Grid 12) := box11107_12_gram17_rightRows.map Grid.ofRows
private theorem box11107_12_gram17_right_eq : splitChild? row11107Orientation.signs box11107_12_gram16_left 0 0 3 9 (164640929912196) true = box11107_12_gram17_right := by decide +kernel

private def box11107_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_12_gram17_left.bind (run row11107Orientation.signs 13 0xa9719741973174baa7b9b4a971a991a7a197a791a971a7b99783))).map Grid.toRows)
private def box11107_12_gram18_run0 : Option (Grid 12) := box11107_12_gram18_run0Rows.map Grid.ofRows
private theorem box11107_12_gram18_run0_eq : (box11107_12_gram17_left.bind (run row11107Orientation.signs 13 0xa9719741973174baa7b9b4a971a991a7a197a791a971a7b99783)) = box11107_12_gram18_run0 := by decide +kernel

private theorem box11107_12_gram18_run : box11107_12_gram17_left.bind (run row11107Orientation.signs 13 0xa9719741973174baa7b9b4a971a991a7a197a791a971a7b99783) = box11107_12_gram18_run0 :=
  box11107_12_gram18_run0_eq

def box11107_12_gram18 : Tree 12 := .close 13 0xa9719741973174baa7b9b4a971a991a7a197a791a971a7b99783
private theorem box11107_12_gram18_checked : box11107_12_gram18.checkToFrom row11107Orientation.signs (fun _ => false) box11107_12_gram17_left = true :=
  Tree.checkToFrom_close_eq box11107_12_gram18_run (by decide +kernel)

private def box11107_12_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_12_gram17_right.bind (run row11107Orientation.signs 3 0x408184918193))).map Grid.toRows)
private def box11107_12_gram19_run0 : Option (Grid 12) := box11107_12_gram19_run0Rows.map Grid.ofRows
private theorem box11107_12_gram19_run0_eq : (box11107_12_gram17_right.bind (run row11107Orientation.signs 3 0x408184918193)) = box11107_12_gram19_run0 := by decide +kernel

private theorem box11107_12_gram19_run : box11107_12_gram17_right.bind (run row11107Orientation.signs 3 0x408184918193) = box11107_12_gram19_run0 :=
  box11107_12_gram19_run0_eq

private def box11107_12_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_12_gram19_run0 0 0 3 9 (186800457873884) false).map Grid.toRows)
private def box11107_12_gram19_left : Option (Grid 12) := box11107_12_gram19_leftRows.map Grid.ofRows
private theorem box11107_12_gram19_left_eq : splitChild? row11107Orientation.signs box11107_12_gram19_run0 0 0 3 9 (186800457873884) false = box11107_12_gram19_left := by decide +kernel

private def box11107_12_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_12_gram19_run0 0 0 3 9 (186800457873884) true).map Grid.toRows)
private def box11107_12_gram19_right : Option (Grid 12) := box11107_12_gram19_rightRows.map Grid.ofRows
private theorem box11107_12_gram19_right_eq : splitChild? row11107Orientation.signs box11107_12_gram19_run0 0 0 3 9 (186800457873884) true = box11107_12_gram19_right := by decide +kernel

private def box11107_12_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_12_gram19_left.bind (run row11107Orientation.signs 14 0xa74174baa7b9b4a971a9a197a7917491a971a7b9a197978374834310))).map Grid.toRows)
private def box11107_12_gram20_run0 : Option (Grid 12) := box11107_12_gram20_run0Rows.map Grid.ofRows
private theorem box11107_12_gram20_run0_eq : (box11107_12_gram19_left.bind (run row11107Orientation.signs 14 0xa74174baa7b9b4a971a9a197a7917491a971a7b9a197978374834310)) = box11107_12_gram20_run0 := by decide +kernel

private theorem box11107_12_gram20_run : box11107_12_gram19_left.bind (run row11107Orientation.signs 14 0xa74174baa7b9b4a971a9a197a7917491a971a7b9a197978374834310) = box11107_12_gram20_run0 :=
  box11107_12_gram20_run0_eq

def box11107_12_gram20 : Tree 12 := .close 14 0xa74174baa7b9b4a971a9a197a7917491a971a7b9a197978374834310
private theorem box11107_12_gram20_checked : box11107_12_gram20.checkToFrom row11107Orientation.signs (fun _ => false) box11107_12_gram19_left = true :=
  Tree.checkToFrom_close_eq box11107_12_gram20_run (by decide +kernel)

private def box11107_12_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_12_gram19_right.bind (run row11107Orientation.signs 8 0x40818490408184908193978390313210))).map Grid.toRows)
private def box11107_12_gram21_run0 : Option (Grid 12) := box11107_12_gram21_run0Rows.map Grid.ofRows
private theorem box11107_12_gram21_run0_eq : (box11107_12_gram19_right.bind (run row11107Orientation.signs 8 0x40818490408184908193978390313210)) = box11107_12_gram21_run0 := by decide +kernel

private theorem box11107_12_gram21_run : box11107_12_gram19_right.bind (run row11107Orientation.signs 8 0x40818490408184908193978390313210) = box11107_12_gram21_run0 :=
  box11107_12_gram21_run0_eq

private def box11107_12_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_12_gram21_run0 0 0 1 9 (142481401950508) false).map Grid.toRows)
private def box11107_12_gram21_left : Option (Grid 12) := box11107_12_gram21_leftRows.map Grid.ofRows
private theorem box11107_12_gram21_left_eq : splitChild? row11107Orientation.signs box11107_12_gram21_run0 0 0 1 9 (142481401950508) false = box11107_12_gram21_left := by decide +kernel

private def box11107_12_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_12_gram21_run0 0 0 1 9 (142481401950508) true).map Grid.toRows)
private def box11107_12_gram21_right : Option (Grid 12) := box11107_12_gram21_rightRows.map Grid.ofRows
private theorem box11107_12_gram21_right_eq : splitChild? row11107Orientation.signs box11107_12_gram21_run0 0 0 1 9 (142481401950508) true = box11107_12_gram21_right := by decide +kernel

private def box11107_12_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_12_gram21_left.bind (run row11107Orientation.signs 8 0x30414390904140314310439140818490))).map Grid.toRows)
private def box11107_12_gram22_run0 : Option (Grid 12) := box11107_12_gram22_run0Rows.map Grid.ofRows
private theorem box11107_12_gram22_run0_eq : (box11107_12_gram21_left.bind (run row11107Orientation.signs 8 0x30414390904140314310439140818490)) = box11107_12_gram22_run0 := by decide +kernel

private theorem box11107_12_gram22_run : box11107_12_gram21_left.bind (run row11107Orientation.signs 8 0x30414390904140314310439140818490) = box11107_12_gram22_run0 :=
  box11107_12_gram22_run0_eq

def box11107_12_gram22 : Tree 12 := .close 8 0x30414390904140314310439140818490
private theorem box11107_12_gram22_checked : box11107_12_gram22.checkToFrom row11107Orientation.signs (fun _ => false) box11107_12_gram21_left = true :=
  Tree.checkToFrom_close_eq box11107_12_gram22_run (by decide +kernel)

private def box11107_12_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_12_gram21_right.bind (run row11107Orientation.signs 32 0x91b7b197b163b132632121303210b387b396b873b2632163632121303210b387b873216321303210b3966394b1946321b490213043103210b0962163408163218490324021306320431063946094216340818490324063204310b19663946194609481934391408190318490))).map Grid.toRows)
private def box11107_12_gram23_run0 : Option (Grid 12) := box11107_12_gram23_run0Rows.map Grid.ofRows
private theorem box11107_12_gram23_run0_eq : (box11107_12_gram21_right.bind (run row11107Orientation.signs 32 0x91b7b197b163b132632121303210b387b396b873b2632163632121303210b387b873216321303210b3966394b1946321b490213043103210b0962163408163218490324021306320431063946094216340818490324063204310b19663946194609481934391408190318490)) = box11107_12_gram23_run0 := by decide +kernel

private def box11107_12_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_12_gram23_run0.bind (run row11107Orientation.signs 22 0x91b7b197b163b132632121303210b387b396b873b2632163632121303210b387b873216321303210b3966394))).map Grid.toRows)
private def box11107_12_gram23_run32 : Option (Grid 12) := box11107_12_gram23_run32Rows.map Grid.ofRows
private theorem box11107_12_gram23_run32_eq : (box11107_12_gram23_run0.bind (run row11107Orientation.signs 22 0x91b7b197b163b132632121303210b387b396b873b2632163632121303210b387b873216321303210b3966394)) = box11107_12_gram23_run32 := by decide +kernel

private theorem box11107_12_gram23_run : box11107_12_gram21_right.bind (run row11107Orientation.signs 54 0x91b7b197b163b132632121303210b387b396b873b2632163632121303210b387b873216321303210b3966394b1946321b490213043103210b0962163408163218490324021306320431063946094216340818490324063204310b19663946194609481934391408190318490) = box11107_12_gram23_run32 :=
  run_from_eq row11107Orientation.signs 32 22 0x91b7b197b163b132632121303210b387b396b873b2632163632121303210b387b873216321303210b3966394b1946321b490213043103210b0962163408163218490324021306320431063946094216340818490324063204310b19663946194609481934391408190318490 box11107_12_gram23_run0_eq (box11107_12_gram23_run32_eq)

def box11107_12_gram23 : Tree 12 := .close 54 0x91b7b197b163b132632121303210b387b396b873b2632163632121303210b387b873216321303210b3966394b1946321b490213043103210b0962163408163218490324021306320431063946094216340818490324063204310b19663946194609481934391408190318490
private theorem box11107_12_gram23_checked : box11107_12_gram23.checkToFrom row11107Orientation.signs (fun _ => false) box11107_12_gram21_right = true :=
  Tree.checkToFrom_close_eq box11107_12_gram23_run (by decide +kernel)

def box11107_12_gram21 : Tree 12 := .split 8 0x40818490408184908193978390313210 1 9 (142481401950508) box11107_12_gram22 box11107_12_gram23
private theorem box11107_12_gram21_checked : box11107_12_gram21.checkToFrom row11107Orientation.signs (fun _ => false) box11107_12_gram19_right = true :=
  Tree.checkToFrom_split_eq box11107_12_gram21_run box11107_12_gram21_left_eq box11107_12_gram21_right_eq box11107_12_gram22_checked box11107_12_gram23_checked

def box11107_12_gram19 : Tree 12 := .split 3 0x408184918193 3 9 (186800457873884) box11107_12_gram20 box11107_12_gram21
private theorem box11107_12_gram19_checked : box11107_12_gram19.checkToFrom row11107Orientation.signs (fun _ => false) box11107_12_gram17_right = true :=
  Tree.checkToFrom_split_eq box11107_12_gram19_run box11107_12_gram19_left_eq box11107_12_gram19_right_eq box11107_12_gram20_checked box11107_12_gram21_checked

def box11107_12_gram17 : Tree 12 := .split 0 0x0 3 9 (164640929912196) box11107_12_gram18 box11107_12_gram19
private theorem box11107_12_gram17_checked : box11107_12_gram17.checkToFrom row11107Orientation.signs (fun _ => false) box11107_12_gram16_left = true :=
  Tree.checkToFrom_split_eq box11107_12_gram17_run box11107_12_gram17_left_eq box11107_12_gram17_right_eq box11107_12_gram18_checked box11107_12_gram19_checked

private theorem box11107_12_gram24_run : box11107_12_gram16_right.bind (run row11107Orientation.signs 0 0x0) = box11107_12_gram16_right :=
  run_from_zero row11107Orientation.signs 0 box11107_12_gram16_right

private def box11107_12_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_12_gram16_right 0 0 3 9 (164640929912196) false).map Grid.toRows)
private def box11107_12_gram24_left : Option (Grid 12) := box11107_12_gram24_leftRows.map Grid.ofRows
private theorem box11107_12_gram24_left_eq : splitChild? row11107Orientation.signs box11107_12_gram16_right 0 0 3 9 (164640929912196) false = box11107_12_gram24_left := by decide +kernel

private def box11107_12_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_12_gram16_right 0 0 3 9 (164640929912196) true).map Grid.toRows)
private def box11107_12_gram24_right : Option (Grid 12) := box11107_12_gram24_rightRows.map Grid.ofRows
private theorem box11107_12_gram24_right_eq : splitChild? row11107Orientation.signs box11107_12_gram16_right 0 0 3 9 (164640929912196) true = box11107_12_gram24_right := by decide +kernel

private def box11107_12_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_12_gram24_left.bind (run row11107Orientation.signs 6 0xb173b397b387b8a7a7b99783))).map Grid.toRows)
private def box11107_12_gram25_run0 : Option (Grid 12) := box11107_12_gram25_run0Rows.map Grid.ofRows
private theorem box11107_12_gram25_run0_eq : (box11107_12_gram24_left.bind (run row11107Orientation.signs 6 0xb173b397b387b8a7a7b99783)) = box11107_12_gram25_run0 := by decide +kernel

private theorem box11107_12_gram25_run : box11107_12_gram24_left.bind (run row11107Orientation.signs 6 0xb173b397b387b8a7a7b99783) = box11107_12_gram25_run0 :=
  box11107_12_gram25_run0_eq

private def box11107_12_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_12_gram25_run0 0 0 1 9 (186800457873884) false).map Grid.toRows)
private def box11107_12_gram25_left : Option (Grid 12) := box11107_12_gram25_leftRows.map Grid.ofRows
private theorem box11107_12_gram25_left_eq : splitChild? row11107Orientation.signs box11107_12_gram25_run0 0 0 1 9 (186800457873884) false = box11107_12_gram25_left := by decide +kernel

private def box11107_12_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_12_gram25_run0 0 0 1 9 (186800457873884) true).map Grid.toRows)
private def box11107_12_gram25_right : Option (Grid 12) := box11107_12_gram25_rightRows.map Grid.ofRows
private theorem box11107_12_gram25_right_eq : splitChild? row11107Orientation.signs box11107_12_gram25_run0 0 0 1 9 (186800457873884) true = box11107_12_gram25_right := by decide +kernel

private def box11107_12_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_12_gram25_left.bind (run row11107Orientation.signs 5 0x973171b9b1966194b193))).map Grid.toRows)
private def box11107_12_gram26_run0 : Option (Grid 12) := box11107_12_gram26_run0Rows.map Grid.ofRows
private theorem box11107_12_gram26_run0_eq : (box11107_12_gram25_left.bind (run row11107Orientation.signs 5 0x973171b9b1966194b193)) = box11107_12_gram26_run0 := by decide +kernel

private theorem box11107_12_gram26_run : box11107_12_gram25_left.bind (run row11107Orientation.signs 5 0x973171b9b1966194b193) = box11107_12_gram26_run0 :=
  box11107_12_gram26_run0_eq

def box11107_12_gram26 : Tree 12 := .close 5 0x973171b9b1966194b193
private theorem box11107_12_gram26_checked : box11107_12_gram26.checkToFrom row11107Orientation.signs (fun _ => false) box11107_12_gram25_left = true :=
  Tree.checkToFrom_close_eq box11107_12_gram26_run (by decide +kernel)

private def box11107_12_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_12_gram25_right.bind (run row11107Orientation.signs 7 0xb983b87393b1b391b1a9a197b196))).map Grid.toRows)
private def box11107_12_gram27_run0 : Option (Grid 12) := box11107_12_gram27_run0Rows.map Grid.ofRows
private theorem box11107_12_gram27_run0_eq : (box11107_12_gram25_right.bind (run row11107Orientation.signs 7 0xb983b87393b1b391b1a9a197b196)) = box11107_12_gram27_run0 := by decide +kernel

private theorem box11107_12_gram27_run : box11107_12_gram25_right.bind (run row11107Orientation.signs 7 0xb983b87393b1b391b1a9a197b196) = box11107_12_gram27_run0 :=
  box11107_12_gram27_run0_eq

def box11107_12_gram27 : Tree 12 := .close 7 0xb983b87393b1b391b1a9a197b196
private theorem box11107_12_gram27_checked : box11107_12_gram27.checkToFrom row11107Orientation.signs (fun _ => false) box11107_12_gram25_right = true :=
  Tree.checkToFrom_close_eq box11107_12_gram27_run (by decide +kernel)

def box11107_12_gram25 : Tree 12 := .split 6 0xb173b397b387b8a7a7b99783 1 9 (186800457873884) box11107_12_gram26 box11107_12_gram27
private theorem box11107_12_gram25_checked : box11107_12_gram25.checkToFrom row11107Orientation.signs (fun _ => false) box11107_12_gram24_left = true :=
  Tree.checkToFrom_split_eq box11107_12_gram25_run box11107_12_gram25_left_eq box11107_12_gram25_right_eq box11107_12_gram26_checked box11107_12_gram27_checked

private def box11107_12_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_12_gram24_right.bind (run row11107Orientation.signs 1 0x8193))).map Grid.toRows)
private def box11107_12_gram28_run0 : Option (Grid 12) := box11107_12_gram28_run0Rows.map Grid.ofRows
private theorem box11107_12_gram28_run0_eq : (box11107_12_gram24_right.bind (run row11107Orientation.signs 1 0x8193)) = box11107_12_gram28_run0 := by decide +kernel

private theorem box11107_12_gram28_run : box11107_12_gram24_right.bind (run row11107Orientation.signs 1 0x8193) = box11107_12_gram28_run0 :=
  box11107_12_gram28_run0_eq

private def box11107_12_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_12_gram28_run0 0 0 1 9 (186800457873884) false).map Grid.toRows)
private def box11107_12_gram28_left : Option (Grid 12) := box11107_12_gram28_leftRows.map Grid.ofRows
private theorem box11107_12_gram28_left_eq : splitChild? row11107Orientation.signs box11107_12_gram28_run0 0 0 1 9 (186800457873884) false = box11107_12_gram28_left := by decide +kernel

private def box11107_12_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_12_gram28_run0 0 0 1 9 (186800457873884) true).map Grid.toRows)
private def box11107_12_gram28_right : Option (Grid 12) := box11107_12_gram28_rightRows.map Grid.ofRows
private theorem box11107_12_gram28_right_eq : splitChild? row11107Orientation.signs box11107_12_gram28_run0 0 0 1 9 (186800457873884) true = box11107_12_gram28_right := by decide +kernel

private def box11107_12_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_12_gram28_left.bind (run row11107Orientation.signs 2 0xb1966194))).map Grid.toRows)
private def box11107_12_gram29_run0 : Option (Grid 12) := box11107_12_gram29_run0Rows.map Grid.ofRows
private theorem box11107_12_gram29_run0_eq : (box11107_12_gram28_left.bind (run row11107Orientation.signs 2 0xb1966194)) = box11107_12_gram29_run0 := by decide +kernel

private theorem box11107_12_gram29_run : box11107_12_gram28_left.bind (run row11107Orientation.signs 2 0xb1966194) = box11107_12_gram29_run0 :=
  box11107_12_gram29_run0_eq

private def box11107_12_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_12_gram29_run0 0 0 3 9 (186800457873884) false).map Grid.toRows)
private def box11107_12_gram29_left : Option (Grid 12) := box11107_12_gram29_leftRows.map Grid.ofRows
private theorem box11107_12_gram29_left_eq : splitChild? row11107Orientation.signs box11107_12_gram29_run0 0 0 3 9 (186800457873884) false = box11107_12_gram29_left := by decide +kernel

private def box11107_12_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_12_gram29_run0 0 0 3 9 (186800457873884) true).map Grid.toRows)
private def box11107_12_gram29_right : Option (Grid 12) := box11107_12_gram29_rightRows.map Grid.ofRows
private theorem box11107_12_gram29_right_eq : splitChild? row11107Orientation.signs box11107_12_gram29_run0 0 0 3 9 (186800457873884) true = box11107_12_gram29_right := by decide +kernel

private def box11107_12_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_12_gram29_left.bind (run row11107Orientation.signs 6 0x917371b9b1a9a197a7b99783))).map Grid.toRows)
private def box11107_12_gram30_run0 : Option (Grid 12) := box11107_12_gram30_run0Rows.map Grid.ofRows
private theorem box11107_12_gram30_run0_eq : (box11107_12_gram29_left.bind (run row11107Orientation.signs 6 0x917371b9b1a9a197a7b99783)) = box11107_12_gram30_run0 := by decide +kernel

private theorem box11107_12_gram30_run : box11107_12_gram29_left.bind (run row11107Orientation.signs 6 0x917371b9b1a9a197a7b99783) = box11107_12_gram30_run0 :=
  box11107_12_gram30_run0_eq

def box11107_12_gram30 : Tree 12 := .close 6 0x917371b9b1a9a197a7b99783
private theorem box11107_12_gram30_checked : box11107_12_gram30.checkToFrom row11107Orientation.signs (fun _ => false) box11107_12_gram29_left = true :=
  Tree.checkToFrom_close_eq box11107_12_gram30_run (by decide +kernel)

private theorem box11107_12_gram31_run : box11107_12_gram29_right.bind (run row11107Orientation.signs 0 0x0) = box11107_12_gram29_right :=
  run_from_zero row11107Orientation.signs 0 box11107_12_gram29_right

private def box11107_12_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_12_gram29_right 0 0 3 9 (197880221854728) false).map Grid.toRows)
private def box11107_12_gram31_left : Option (Grid 12) := box11107_12_gram31_leftRows.map Grid.ofRows
private theorem box11107_12_gram31_left_eq : splitChild? row11107Orientation.signs box11107_12_gram29_right 0 0 3 9 (197880221854728) false = box11107_12_gram31_left := by decide +kernel

private def box11107_12_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_12_gram29_right 0 0 3 9 (197880221854728) true).map Grid.toRows)
private def box11107_12_gram31_right : Option (Grid 12) := box11107_12_gram31_rightRows.map Grid.ofRows
private theorem box11107_12_gram31_right_eq : splitChild? row11107Orientation.signs box11107_12_gram29_right 0 0 3 9 (197880221854728) true = box11107_12_gram31_right := by decide +kernel

private def box11107_12_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_12_gram31_left.bind (run row11107Orientation.signs 6 0xa9b7a791a1b9b19771939783))).map Grid.toRows)
private def box11107_12_gram32_run0 : Option (Grid 12) := box11107_12_gram32_run0Rows.map Grid.ofRows
private theorem box11107_12_gram32_run0_eq : (box11107_12_gram31_left.bind (run row11107Orientation.signs 6 0xa9b7a791a1b9b19771939783)) = box11107_12_gram32_run0 := by decide +kernel

private theorem box11107_12_gram32_run : box11107_12_gram31_left.bind (run row11107Orientation.signs 6 0xa9b7a791a1b9b19771939783) = box11107_12_gram32_run0 :=
  box11107_12_gram32_run0_eq

def box11107_12_gram32 : Tree 12 := .close 6 0xa9b7a791a1b9b19771939783
private theorem box11107_12_gram32_checked : box11107_12_gram32.checkToFrom row11107Orientation.signs (fun _ => false) box11107_12_gram31_left = true :=
  Tree.checkToFrom_close_eq box11107_12_gram32_run (by decide +kernel)

private def box11107_12_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_12_gram31_right.bind (run row11107Orientation.signs 6 0xa9b7a791a1b9b197a1979783))).map Grid.toRows)
private def box11107_12_gram33_run0 : Option (Grid 12) := box11107_12_gram33_run0Rows.map Grid.ofRows
private theorem box11107_12_gram33_run0_eq : (box11107_12_gram31_right.bind (run row11107Orientation.signs 6 0xa9b7a791a1b9b197a1979783)) = box11107_12_gram33_run0 := by decide +kernel

private theorem box11107_12_gram33_run : box11107_12_gram31_right.bind (run row11107Orientation.signs 6 0xa9b7a791a1b9b197a1979783) = box11107_12_gram33_run0 :=
  box11107_12_gram33_run0_eq

def box11107_12_gram33 : Tree 12 := .close 6 0xa9b7a791a1b9b197a1979783
private theorem box11107_12_gram33_checked : box11107_12_gram33.checkToFrom row11107Orientation.signs (fun _ => false) box11107_12_gram31_right = true :=
  Tree.checkToFrom_close_eq box11107_12_gram33_run (by decide +kernel)

def box11107_12_gram31 : Tree 12 := .split 0 0x0 3 9 (197880221854728) box11107_12_gram32 box11107_12_gram33
private theorem box11107_12_gram31_checked : box11107_12_gram31.checkToFrom row11107Orientation.signs (fun _ => false) box11107_12_gram29_right = true :=
  Tree.checkToFrom_split_eq box11107_12_gram31_run box11107_12_gram31_left_eq box11107_12_gram31_right_eq box11107_12_gram32_checked box11107_12_gram33_checked

def box11107_12_gram29 : Tree 12 := .split 2 0xb1966194 3 9 (186800457873884) box11107_12_gram30 box11107_12_gram31
private theorem box11107_12_gram29_checked : box11107_12_gram29.checkToFrom row11107Orientation.signs (fun _ => false) box11107_12_gram28_left = true :=
  Tree.checkToFrom_split_eq box11107_12_gram29_run box11107_12_gram29_left_eq box11107_12_gram29_right_eq box11107_12_gram30_checked box11107_12_gram31_checked

private def box11107_12_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_12_gram28_right.bind (run row11107Orientation.signs 7 0x40818490b1966194845343919031))).map Grid.toRows)
private def box11107_12_gram34_run0 : Option (Grid 12) := box11107_12_gram34_run0Rows.map Grid.ofRows
private theorem box11107_12_gram34_run0_eq : (box11107_12_gram28_right.bind (run row11107Orientation.signs 7 0x40818490b1966194845343919031)) = box11107_12_gram34_run0 := by decide +kernel

private theorem box11107_12_gram34_run : box11107_12_gram28_right.bind (run row11107Orientation.signs 7 0x40818490b1966194845343919031) = box11107_12_gram34_run0 :=
  box11107_12_gram34_run0_eq

private def box11107_12_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_12_gram34_run0 0 0 3 9 (186800457873884) false).map Grid.toRows)
private def box11107_12_gram34_left : Option (Grid 12) := box11107_12_gram34_leftRows.map Grid.ofRows
private theorem box11107_12_gram34_left_eq : splitChild? row11107Orientation.signs box11107_12_gram34_run0 0 0 3 9 (186800457873884) false = box11107_12_gram34_left := by decide +kernel

private def box11107_12_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_12_gram34_run0 0 0 3 9 (186800457873884) true).map Grid.toRows)
private def box11107_12_gram34_right : Option (Grid 12) := box11107_12_gram34_rightRows.map Grid.ofRows
private theorem box11107_12_gram34_right_eq : splitChild? row11107Orientation.signs box11107_12_gram34_run0 0 0 3 9 (186800457873884) true = box11107_12_gram34_right := by decide +kernel

private def box11107_12_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_12_gram34_left.bind (run row11107Orientation.signs 28 0xb19691b3b193b983b873b391b130b0a9b397a097b387b0966094709370838043849070a94398b8a740818490a7b9b8978193978343919031))).map Grid.toRows)
private def box11107_12_gram35_run0 : Option (Grid 12) := box11107_12_gram35_run0Rows.map Grid.ofRows
private theorem box11107_12_gram35_run0_eq : (box11107_12_gram34_left.bind (run row11107Orientation.signs 28 0xb19691b3b193b983b873b391b130b0a9b397a097b387b0966094709370838043849070a94398b8a740818490a7b9b8978193978343919031)) = box11107_12_gram35_run0 := by decide +kernel

private theorem box11107_12_gram35_run : box11107_12_gram34_left.bind (run row11107Orientation.signs 28 0xb19691b3b193b983b873b391b130b0a9b397a097b387b0966094709370838043849070a94398b8a740818490a7b9b8978193978343919031) = box11107_12_gram35_run0 :=
  box11107_12_gram35_run0_eq

def box11107_12_gram35 : Tree 12 := .close 28 0xb19691b3b193b983b873b391b130b0a9b397a097b387b0966094709370838043849070a94398b8a740818490a7b9b8978193978343919031
private theorem box11107_12_gram35_checked : box11107_12_gram35.checkToFrom row11107Orientation.signs (fun _ => false) box11107_12_gram34_left = true :=
  Tree.checkToFrom_close_eq box11107_12_gram35_run (by decide +kernel)

private def box11107_12_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_12_gram34_right.bind (run row11107Orientation.signs 32 0x74b6749676b17681869481b3b4837483b18371838490b398b897b197b387819481b371834081b871b3718490b180b197b38781b371838043b081b871b3714031b1804398b197b387819481b3b081b871b3718490b180b387b081b871b180b1a9a1977183b081b871b061b1a9b197a19781946094718380434031849043988194403184904398403184904398b897819397839031))).map Grid.toRows)
private def box11107_12_gram36_run0 : Option (Grid 12) := box11107_12_gram36_run0Rows.map Grid.ofRows
private theorem box11107_12_gram36_run0_eq : (box11107_12_gram34_right.bind (run row11107Orientation.signs 32 0x74b6749676b17681869481b3b4837483b18371838490b398b897b197b387819481b371834081b871b3718490b180b197b38781b371838043b081b871b3714031b1804398b197b387819481b3b081b871b3718490b180b387b081b871b180b1a9a1977183b081b871b061b1a9b197a19781946094718380434031849043988194403184904398403184904398b897819397839031)) = box11107_12_gram36_run0 := by decide +kernel

private def box11107_12_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_12_gram36_run0.bind (run row11107Orientation.signs 32 0x74b6749676b17681869481b3b4837483b18371838490b398b897b197b387819481b371834081b871b3718490b180b197b38781b371838043b081b871b3714031b1804398b197b387819481b3b081b871b3718490))).map Grid.toRows)
private def box11107_12_gram36_run32 : Option (Grid 12) := box11107_12_gram36_run32Rows.map Grid.ofRows
private theorem box11107_12_gram36_run32_eq : (box11107_12_gram36_run0.bind (run row11107Orientation.signs 32 0x74b6749676b17681869481b3b4837483b18371838490b398b897b197b387819481b371834081b871b3718490b180b197b38781b371838043b081b871b3714031b1804398b197b387819481b3b081b871b3718490)) = box11107_12_gram36_run32 := by decide +kernel

private def box11107_12_gram36_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_12_gram36_run32.bind (run row11107Orientation.signs 10 0x74b6749676b17681869481b3b4837483b1837183))).map Grid.toRows)
private def box11107_12_gram36_run64 : Option (Grid 12) := box11107_12_gram36_run64Rows.map Grid.ofRows
private theorem box11107_12_gram36_run64_eq : (box11107_12_gram36_run32.bind (run row11107Orientation.signs 10 0x74b6749676b17681869481b3b4837483b1837183)) = box11107_12_gram36_run64 := by decide +kernel

private theorem box11107_12_gram36_run : box11107_12_gram34_right.bind (run row11107Orientation.signs 74 0x74b6749676b17681869481b3b4837483b18371838490b398b897b197b387819481b371834081b871b3718490b180b197b38781b371838043b081b871b3714031b1804398b197b387819481b3b081b871b3718490b180b387b081b871b180b1a9a1977183b081b871b061b1a9b197a19781946094718380434031849043988194403184904398403184904398b897819397839031) = box11107_12_gram36_run64 :=
  run_from_eq row11107Orientation.signs 32 42 0x74b6749676b17681869481b3b4837483b18371838490b398b897b197b387819481b371834081b871b3718490b180b197b38781b371838043b081b871b3714031b1804398b197b387819481b3b081b871b3718490b180b387b081b871b180b1a9a1977183b081b871b061b1a9b197a19781946094718380434031849043988194403184904398403184904398b897819397839031 box11107_12_gram36_run0_eq (run_from_eq row11107Orientation.signs 32 10 0x74b6749676b17681869481b3b4837483b18371838490b398b897b197b387819481b371834081b871b3718490b180b197b38781b371838043b081b871b3714031b1804398b197b387819481b3b081b871b3718490 box11107_12_gram36_run32_eq (box11107_12_gram36_run64_eq))

def box11107_12_gram36 : Tree 12 := .close 74 0x74b6749676b17681869481b3b4837483b18371838490b398b897b197b387819481b371834081b871b3718490b180b197b38781b371838043b081b871b3714031b1804398b197b387819481b3b081b871b3718490b180b387b081b871b180b1a9a1977183b081b871b061b1a9b197a19781946094718380434031849043988194403184904398403184904398b897819397839031
private theorem box11107_12_gram36_checked : box11107_12_gram36.checkToFrom row11107Orientation.signs (fun _ => false) box11107_12_gram34_right = true :=
  Tree.checkToFrom_close_eq box11107_12_gram36_run (by decide +kernel)

def box11107_12_gram34 : Tree 12 := .split 7 0x40818490b1966194845343919031 3 9 (186800457873884) box11107_12_gram35 box11107_12_gram36
private theorem box11107_12_gram34_checked : box11107_12_gram34.checkToFrom row11107Orientation.signs (fun _ => false) box11107_12_gram28_right = true :=
  Tree.checkToFrom_split_eq box11107_12_gram34_run box11107_12_gram34_left_eq box11107_12_gram34_right_eq box11107_12_gram35_checked box11107_12_gram36_checked

def box11107_12_gram28 : Tree 12 := .split 1 0x8193 1 9 (186800457873884) box11107_12_gram29 box11107_12_gram34
private theorem box11107_12_gram28_checked : box11107_12_gram28.checkToFrom row11107Orientation.signs (fun _ => false) box11107_12_gram24_right = true :=
  Tree.checkToFrom_split_eq box11107_12_gram28_run box11107_12_gram28_left_eq box11107_12_gram28_right_eq box11107_12_gram29_checked box11107_12_gram34_checked

def box11107_12_gram24 : Tree 12 := .split 0 0x0 3 9 (164640929912196) box11107_12_gram25 box11107_12_gram28
private theorem box11107_12_gram24_checked : box11107_12_gram24.checkToFrom row11107Orientation.signs (fun _ => false) box11107_12_gram16_right = true :=
  Tree.checkToFrom_split_eq box11107_12_gram24_run box11107_12_gram24_left_eq box11107_12_gram24_right_eq box11107_12_gram25_checked box11107_12_gram28_checked

def box11107_12_gram16 : Tree 12 := .split 0 0x0 1 9 (164640929912196) box11107_12_gram17 box11107_12_gram24
private theorem box11107_12_gram16_checked : box11107_12_gram16.checkToFrom row11107Orientation.signs (fun _ => false) box11107_12_gram8_right = true :=
  Tree.checkToFrom_split_eq box11107_12_gram16_run box11107_12_gram16_left_eq box11107_12_gram16_right_eq box11107_12_gram17_checked box11107_12_gram24_checked

def box11107_12_gram8 : Tree 12 := .split 0 0x0 3 9 (120321873988820) box11107_12_gram9 box11107_12_gram16
private theorem box11107_12_gram8_checked : box11107_12_gram8.checkToFrom row11107Orientation.signs (fun _ => false) box11107_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box11107_12_gram8_run box11107_12_gram8_left_eq box11107_12_gram8_right_eq box11107_12_gram9_checked box11107_12_gram16_checked

def box11107_12_gram0 : Tree 12 := .split 7 0x40212140b3874021b897b4a2a042 1 9 (120321873988820) box11107_12_gram1 box11107_12_gram8
private theorem box11107_12_gram0_checked : box11107_12_gram0.checkToFrom row11107Orientation.signs (fun _ => false) box11107_12_start = true :=
  Tree.checkToFrom_split_eq box11107_12_gram0_run box11107_12_gram0_left_eq box11107_12_gram0_right_eq box11107_12_gram1_checked box11107_12_gram8_checked

def box11107_12 : CoherenceTree 12 := .box box11107_12_gram0

theorem box11107_12_checked : box11107_12.withAngles row11107Pattern row11107Orientation.signs row11107Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11107Pattern) (s := row11107Orientation.signs) (cuts := row11107Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box11107_12_gram0)
    box11107_12_start_eq box11107_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
