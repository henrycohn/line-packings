module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12132Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12132Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12132 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12132_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12132Pattern row12132Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box12132_4_start : Option (Grid 12) := box12132_4_startRows.map Grid.ofRows
private theorem box12132_4_start_eq : (some (angleStart row12132Pattern row12132Cuts (205265626766245, 205635062673177))) = box12132_4_start := by decide +kernel

private def box12132_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_4_start.bind (run row12132Orientation.signs 7 0x21303210a194213091a451a4a194))).map Grid.toRows)
private def box12132_4_gram0_run0 : Option (Grid 12) := box12132_4_gram0_run0Rows.map Grid.ofRows
private theorem box12132_4_gram0_run0_eq : (box12132_4_start.bind (run row12132Orientation.signs 7 0x21303210a194213091a451a4a194)) = box12132_4_gram0_run0 := by decide +kernel

private theorem box12132_4_gram0_run : box12132_4_start.bind (run row12132Orientation.signs 7 0x21303210a194213091a451a4a194) = box12132_4_gram0_run0 :=
  box12132_4_gram0_run0_eq

private def box12132_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_4_gram0_run0 0 0 1 5 (15629082543571) false).map Grid.toRows)
private def box12132_4_gram0_left : Option (Grid 12) := box12132_4_gram0_leftRows.map Grid.ofRows
private theorem box12132_4_gram0_left_eq : splitChild? row12132Orientation.signs box12132_4_gram0_run0 0 0 1 5 (15629082543571) false = box12132_4_gram0_left := by decide +kernel

private def box12132_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_4_gram0_run0 0 0 1 5 (15629082543571) true).map Grid.toRows)
private def box12132_4_gram0_right : Option (Grid 12) := box12132_4_gram0_rightRows.map Grid.ofRows
private theorem box12132_4_gram0_right_eq : splitChild? row12132Orientation.signs box12132_4_gram0_run0 0 0 1 5 (15629082543571) true = box12132_4_gram0_right := by decide +kernel

private theorem box12132_4_gram1_run : box12132_4_gram0_left.bind (run row12132Orientation.signs 0 0x0) = box12132_4_gram0_left :=
  run_from_zero row12132Orientation.signs 0 box12132_4_gram0_left

private def box12132_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_4_gram0_left 0 0 1 5 (-79373907521232) false).map Grid.toRows)
private def box12132_4_gram1_left : Option (Grid 12) := box12132_4_gram1_leftRows.map Grid.ofRows
private theorem box12132_4_gram1_left_eq : splitChild? row12132Orientation.signs box12132_4_gram0_left 0 0 1 5 (-79373907521232) false = box12132_4_gram1_left := by decide +kernel

private def box12132_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_4_gram0_left 0 0 1 5 (-79373907521232) true).map Grid.toRows)
private def box12132_4_gram1_right : Option (Grid 12) := box12132_4_gram1_rightRows.map Grid.ofRows
private theorem box12132_4_gram1_right_eq : splitChild? row12132Orientation.signs box12132_4_gram0_left 0 0 1 5 (-79373907521232) true = box12132_4_gram1_right := by decide +kernel

private def box12132_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_4_gram1_left.bind (run row12132Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box12132_4_gram2_run0 : Option (Grid 12) := box12132_4_gram2_run0Rows.map Grid.ofRows
private theorem box12132_4_gram2_run0_eq : (box12132_4_gram1_left.bind (run row12132Orientation.signs 1 0x75a1)) = box12132_4_gram2_run0 := by decide +kernel

private theorem box12132_4_gram2_run : box12132_4_gram1_left.bind (run row12132Orientation.signs 1 0x75a1) = box12132_4_gram2_run0 :=
  box12132_4_gram2_run0_eq

private def box12132_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_4_gram2_run0 0 0 3 10 (-111770001300544) false).map Grid.toRows)
private def box12132_4_gram2_left : Option (Grid 12) := box12132_4_gram2_leftRows.map Grid.ofRows
private theorem box12132_4_gram2_left_eq : splitChild? row12132Orientation.signs box12132_4_gram2_run0 0 0 3 10 (-111770001300544) false = box12132_4_gram2_left := by decide +kernel

private def box12132_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_4_gram2_run0 0 0 3 10 (-111770001300544) true).map Grid.toRows)
private def box12132_4_gram2_right : Option (Grid 12) := box12132_4_gram2_rightRows.map Grid.ofRows
private theorem box12132_4_gram2_right_eq : splitChild? row12132Orientation.signs box12132_4_gram2_run0 0 0 3 10 (-111770001300544) true = box12132_4_gram2_right := by decide +kernel

private theorem box12132_4_gram3_run : box12132_4_gram2_left.bind (run row12132Orientation.signs 0 0x0) = box12132_4_gram2_left :=
  run_from_zero row12132Orientation.signs 0 box12132_4_gram2_left

private def box12132_4_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_4_gram2_left 0 0 1 10 (68707693057546) false).map Grid.toRows)
private def box12132_4_gram3_left : Option (Grid 12) := box12132_4_gram3_leftRows.map Grid.ofRows
private theorem box12132_4_gram3_left_eq : splitChild? row12132Orientation.signs box12132_4_gram2_left 0 0 1 10 (68707693057546) false = box12132_4_gram3_left := by decide +kernel

private def box12132_4_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_4_gram2_left 0 0 1 10 (68707693057546) true).map Grid.toRows)
private def box12132_4_gram3_right : Option (Grid 12) := box12132_4_gram3_rightRows.map Grid.ofRows
private theorem box12132_4_gram3_right_eq : splitChild? row12132Orientation.signs box12132_4_gram2_left 0 0 1 10 (68707693057546) true = box12132_4_gram3_right := by decide +kernel

private def box12132_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_4_gram3_left.bind (run row12132Orientation.signs 4 0x5041403191a443a1))).map Grid.toRows)
private def box12132_4_gram4_run0 : Option (Grid 12) := box12132_4_gram4_run0Rows.map Grid.ofRows
private theorem box12132_4_gram4_run0_eq : (box12132_4_gram3_left.bind (run row12132Orientation.signs 4 0x5041403191a443a1)) = box12132_4_gram4_run0 := by decide +kernel

private theorem box12132_4_gram4_run : box12132_4_gram3_left.bind (run row12132Orientation.signs 4 0x5041403191a443a1) = box12132_4_gram4_run0 :=
  box12132_4_gram4_run0_eq

private def box12132_4_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_4_gram4_run0 0 0 1 5 (-126875402553633) false).map Grid.toRows)
private def box12132_4_gram4_left : Option (Grid 12) := box12132_4_gram4_leftRows.map Grid.ofRows
private theorem box12132_4_gram4_left_eq : splitChild? row12132Orientation.signs box12132_4_gram4_run0 0 0 1 5 (-126875402553633) false = box12132_4_gram4_left := by decide +kernel

private def box12132_4_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_4_gram4_run0 0 0 1 5 (-126875402553633) true).map Grid.toRows)
private def box12132_4_gram4_right : Option (Grid 12) := box12132_4_gram4_rightRows.map Grid.ofRows
private theorem box12132_4_gram4_right_eq : splitChild? row12132Orientation.signs box12132_4_gram4_run0 0 0 1 5 (-126875402553633) true = box12132_4_gram4_right := by decide +kernel

private def box12132_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_4_gram4_left.bind (run row12132Orientation.signs 11 0x7430431070a5705475a1a05140515041752121505410))).map Grid.toRows)
private def box12132_4_gram5_run0 : Option (Grid 12) := box12132_4_gram5_run0Rows.map Grid.ofRows
private theorem box12132_4_gram5_run0_eq : (box12132_4_gram4_left.bind (run row12132Orientation.signs 11 0x7430431070a5705475a1a05140515041752121505410)) = box12132_4_gram5_run0 := by decide +kernel

private theorem box12132_4_gram5_run : box12132_4_gram4_left.bind (run row12132Orientation.signs 11 0x7430431070a5705475a1a05140515041752121505410) = box12132_4_gram5_run0 :=
  box12132_4_gram5_run0_eq

def box12132_4_gram5 : Tree 12 := .close 11 0x7430431070a5705475a1a05140515041752121505410
private theorem box12132_4_gram5_checked : box12132_4_gram5.checkToFrom row12132Orientation.signs (fun _ => false) box12132_4_gram4_left = true :=
  Tree.checkToFrom_close_eq box12132_4_gram5_run (by decide +kernel)

private def box12132_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_4_gram4_right.bind (run row12132Orientation.signs 5 0xa94191a7a19797a19751))).map Grid.toRows)
private def box12132_4_gram6_run0 : Option (Grid 12) := box12132_4_gram6_run0Rows.map Grid.ofRows
private theorem box12132_4_gram6_run0_eq : (box12132_4_gram4_right.bind (run row12132Orientation.signs 5 0xa94191a7a19797a19751)) = box12132_4_gram6_run0 := by decide +kernel

private theorem box12132_4_gram6_run : box12132_4_gram4_right.bind (run row12132Orientation.signs 5 0xa94191a7a19797a19751) = box12132_4_gram6_run0 :=
  box12132_4_gram6_run0_eq

def box12132_4_gram6 : Tree 12 := .close 5 0xa94191a7a19797a19751
private theorem box12132_4_gram6_checked : box12132_4_gram6.checkToFrom row12132Orientation.signs (fun _ => false) box12132_4_gram4_right = true :=
  Tree.checkToFrom_close_eq box12132_4_gram6_run (by decide +kernel)

def box12132_4_gram4 : Tree 12 := .split 4 0x5041403191a443a1 1 5 (-126875402553633) box12132_4_gram5 box12132_4_gram6
private theorem box12132_4_gram4_checked : box12132_4_gram4.checkToFrom row12132Orientation.signs (fun _ => false) box12132_4_gram3_left = true :=
  Tree.checkToFrom_split_eq box12132_4_gram4_run box12132_4_gram4_left_eq box12132_4_gram4_right_eq box12132_4_gram5_checked box12132_4_gram6_checked

private def box12132_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_4_gram3_right.bind (run row12132Orientation.signs 1 0x51a4))).map Grid.toRows)
private def box12132_4_gram7_run0 : Option (Grid 12) := box12132_4_gram7_run0Rows.map Grid.ofRows
private theorem box12132_4_gram7_run0_eq : (box12132_4_gram3_right.bind (run row12132Orientation.signs 1 0x51a4)) = box12132_4_gram7_run0 := by decide +kernel

private theorem box12132_4_gram7_run : box12132_4_gram3_right.bind (run row12132Orientation.signs 1 0x51a4) = box12132_4_gram7_run0 :=
  box12132_4_gram7_run0_eq

def box12132_4_gram7 : Tree 12 := .close 1 0x51a4
private theorem box12132_4_gram7_checked : box12132_4_gram7.checkToFrom row12132Orientation.signs (fun _ => false) box12132_4_gram3_right = true :=
  Tree.checkToFrom_close_eq box12132_4_gram7_run (by decide +kernel)

def box12132_4_gram3 : Tree 12 := .split 0 0x0 1 10 (68707693057546) box12132_4_gram4 box12132_4_gram7
private theorem box12132_4_gram3_checked : box12132_4_gram3.checkToFrom row12132Orientation.signs (fun _ => false) box12132_4_gram2_left = true :=
  Tree.checkToFrom_split_eq box12132_4_gram3_run box12132_4_gram3_left_eq box12132_4_gram3_right_eq box12132_4_gram4_checked box12132_4_gram7_checked

private def box12132_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_4_gram2_right.bind (run row12132Orientation.signs 1 0x4031))).map Grid.toRows)
private def box12132_4_gram8_run0 : Option (Grid 12) := box12132_4_gram8_run0Rows.map Grid.ofRows
private theorem box12132_4_gram8_run0_eq : (box12132_4_gram2_right.bind (run row12132Orientation.signs 1 0x4031)) = box12132_4_gram8_run0 := by decide +kernel

private theorem box12132_4_gram8_run : box12132_4_gram2_right.bind (run row12132Orientation.signs 1 0x4031) = box12132_4_gram8_run0 :=
  box12132_4_gram8_run0_eq

private def box12132_4_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_4_gram8_run0 0 0 1 10 (70886684707793) false).map Grid.toRows)
private def box12132_4_gram8_left : Option (Grid 12) := box12132_4_gram8_leftRows.map Grid.ofRows
private theorem box12132_4_gram8_left_eq : splitChild? row12132Orientation.signs box12132_4_gram8_run0 0 0 1 10 (70886684707793) false = box12132_4_gram8_left := by decide +kernel

private def box12132_4_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_4_gram8_run0 0 0 1 10 (70886684707793) true).map Grid.toRows)
private def box12132_4_gram8_right : Option (Grid 12) := box12132_4_gram8_rightRows.map Grid.ofRows
private theorem box12132_4_gram8_right_eq : splitChild? row12132Orientation.signs box12132_4_gram8_run0 0 0 1 10 (70886684707793) true = box12132_4_gram8_right := by decide +kernel

private def box12132_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_4_gram8_left.bind (run row12132Orientation.signs 1 0x91a4))).map Grid.toRows)
private def box12132_4_gram9_run0 : Option (Grid 12) := box12132_4_gram9_run0Rows.map Grid.ofRows
private theorem box12132_4_gram9_run0_eq : (box12132_4_gram8_left.bind (run row12132Orientation.signs 1 0x91a4)) = box12132_4_gram9_run0 := by decide +kernel

private theorem box12132_4_gram9_run : box12132_4_gram8_left.bind (run row12132Orientation.signs 1 0x91a4) = box12132_4_gram9_run0 :=
  box12132_4_gram9_run0_eq

private def box12132_4_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_4_gram9_run0 0 0 1 5 (-126875402553633) false).map Grid.toRows)
private def box12132_4_gram9_left : Option (Grid 12) := box12132_4_gram9_leftRows.map Grid.ofRows
private theorem box12132_4_gram9_left_eq : splitChild? row12132Orientation.signs box12132_4_gram9_run0 0 0 1 5 (-126875402553633) false = box12132_4_gram9_left := by decide +kernel

private def box12132_4_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_4_gram9_run0 0 0 1 5 (-126875402553633) true).map Grid.toRows)
private def box12132_4_gram9_right : Option (Grid 12) := box12132_4_gram9_rightRows.map Grid.ofRows
private theorem box12132_4_gram9_right_eq : splitChild? row12132Orientation.signs box12132_4_gram9_run0 0 0 1 5 (-126875402553633) true = box12132_4_gram9_right := by decide +kernel

private def box12132_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_4_gram9_left.bind (run row12132Orientation.signs 3 0x403143104051))).map Grid.toRows)
private def box12132_4_gram10_run0 : Option (Grid 12) := box12132_4_gram10_run0Rows.map Grid.ofRows
private theorem box12132_4_gram10_run0_eq : (box12132_4_gram9_left.bind (run row12132Orientation.signs 3 0x403143104051)) = box12132_4_gram10_run0 := by decide +kernel

private theorem box12132_4_gram10_run : box12132_4_gram9_left.bind (run row12132Orientation.signs 3 0x403143104051) = box12132_4_gram10_run0 :=
  box12132_4_gram10_run0_eq

def box12132_4_gram10 : Tree 12 := .close 3 0x403143104051
private theorem box12132_4_gram10_checked : box12132_4_gram10.checkToFrom row12132Orientation.signs (fun _ => false) box12132_4_gram9_left = true :=
  Tree.checkToFrom_close_eq box12132_4_gram10_run (by decide +kernel)

private def box12132_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_4_gram9_right.bind (run row12132Orientation.signs 5 0xa97171a991a797a19751))).map Grid.toRows)
private def box12132_4_gram11_run0 : Option (Grid 12) := box12132_4_gram11_run0Rows.map Grid.ofRows
private theorem box12132_4_gram11_run0_eq : (box12132_4_gram9_right.bind (run row12132Orientation.signs 5 0xa97171a991a797a19751)) = box12132_4_gram11_run0 := by decide +kernel

private theorem box12132_4_gram11_run : box12132_4_gram9_right.bind (run row12132Orientation.signs 5 0xa97171a991a797a19751) = box12132_4_gram11_run0 :=
  box12132_4_gram11_run0_eq

def box12132_4_gram11 : Tree 12 := .close 5 0xa97171a991a797a19751
private theorem box12132_4_gram11_checked : box12132_4_gram11.checkToFrom row12132Orientation.signs (fun _ => false) box12132_4_gram9_right = true :=
  Tree.checkToFrom_close_eq box12132_4_gram11_run (by decide +kernel)

def box12132_4_gram9 : Tree 12 := .split 1 0x91a4 1 5 (-126875402553633) box12132_4_gram10 box12132_4_gram11
private theorem box12132_4_gram9_checked : box12132_4_gram9.checkToFrom row12132Orientation.signs (fun _ => false) box12132_4_gram8_left = true :=
  Tree.checkToFrom_split_eq box12132_4_gram9_run box12132_4_gram9_left_eq box12132_4_gram9_right_eq box12132_4_gram10_checked box12132_4_gram11_checked

private def box12132_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_4_gram8_right.bind (run row12132Orientation.signs 1 0x51a4))).map Grid.toRows)
private def box12132_4_gram12_run0 : Option (Grid 12) := box12132_4_gram12_run0Rows.map Grid.ofRows
private theorem box12132_4_gram12_run0_eq : (box12132_4_gram8_right.bind (run row12132Orientation.signs 1 0x51a4)) = box12132_4_gram12_run0 := by decide +kernel

private theorem box12132_4_gram12_run : box12132_4_gram8_right.bind (run row12132Orientation.signs 1 0x51a4) = box12132_4_gram12_run0 :=
  box12132_4_gram12_run0_eq

def box12132_4_gram12 : Tree 12 := .close 1 0x51a4
private theorem box12132_4_gram12_checked : box12132_4_gram12.checkToFrom row12132Orientation.signs (fun _ => false) box12132_4_gram8_right = true :=
  Tree.checkToFrom_close_eq box12132_4_gram12_run (by decide +kernel)

def box12132_4_gram8 : Tree 12 := .split 1 0x4031 1 10 (70886684707793) box12132_4_gram9 box12132_4_gram12
private theorem box12132_4_gram8_checked : box12132_4_gram8.checkToFrom row12132Orientation.signs (fun _ => false) box12132_4_gram2_right = true :=
  Tree.checkToFrom_split_eq box12132_4_gram8_run box12132_4_gram8_left_eq box12132_4_gram8_right_eq box12132_4_gram9_checked box12132_4_gram12_checked

def box12132_4_gram2 : Tree 12 := .split 1 0x75a1 3 10 (-111770001300544) box12132_4_gram3 box12132_4_gram8
private theorem box12132_4_gram2_checked : box12132_4_gram2.checkToFrom row12132Orientation.signs (fun _ => false) box12132_4_gram1_left = true :=
  Tree.checkToFrom_split_eq box12132_4_gram2_run box12132_4_gram2_left_eq box12132_4_gram2_right_eq box12132_4_gram3_checked box12132_4_gram8_checked

private def box12132_4_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_4_gram1_right.bind (run row12132Orientation.signs 1 0x5471))).map Grid.toRows)
private def box12132_4_gram13_run0 : Option (Grid 12) := box12132_4_gram13_run0Rows.map Grid.ofRows
private theorem box12132_4_gram13_run0_eq : (box12132_4_gram1_right.bind (run row12132Orientation.signs 1 0x5471)) = box12132_4_gram13_run0 := by decide +kernel

private theorem box12132_4_gram13_run : box12132_4_gram1_right.bind (run row12132Orientation.signs 1 0x5471) = box12132_4_gram13_run0 :=
  box12132_4_gram13_run0_eq

private def box12132_4_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_4_gram13_run0 0 0 3 10 (-111770001300544) false).map Grid.toRows)
private def box12132_4_gram13_left : Option (Grid 12) := box12132_4_gram13_leftRows.map Grid.ofRows
private theorem box12132_4_gram13_left_eq : splitChild? row12132Orientation.signs box12132_4_gram13_run0 0 0 3 10 (-111770001300544) false = box12132_4_gram13_left := by decide +kernel

private def box12132_4_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_4_gram13_run0 0 0 3 10 (-111770001300544) true).map Grid.toRows)
private def box12132_4_gram13_right : Option (Grid 12) := box12132_4_gram13_rightRows.map Grid.ofRows
private theorem box12132_4_gram13_right_eq : splitChild? row12132Orientation.signs box12132_4_gram13_run0 0 0 3 10 (-111770001300544) true = box12132_4_gram13_right := by decide +kernel

private def box12132_4_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_4_gram13_left.bind (run row12132Orientation.signs 3 0x975191a4a173))).map Grid.toRows)
private def box12132_4_gram14_run0 : Option (Grid 12) := box12132_4_gram14_run0Rows.map Grid.ofRows
private theorem box12132_4_gram14_run0_eq : (box12132_4_gram13_left.bind (run row12132Orientation.signs 3 0x975191a4a173)) = box12132_4_gram14_run0 := by decide +kernel

private theorem box12132_4_gram14_run : box12132_4_gram13_left.bind (run row12132Orientation.signs 3 0x975191a4a173) = box12132_4_gram14_run0 :=
  box12132_4_gram14_run0_eq

private def box12132_4_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_4_gram14_run0 0 0 1 10 (81782999132096) false).map Grid.toRows)
private def box12132_4_gram14_left : Option (Grid 12) := box12132_4_gram14_leftRows.map Grid.ofRows
private theorem box12132_4_gram14_left_eq : splitChild? row12132Orientation.signs box12132_4_gram14_run0 0 0 1 10 (81782999132096) false = box12132_4_gram14_left := by decide +kernel

private def box12132_4_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_4_gram14_run0 0 0 1 10 (81782999132096) true).map Grid.toRows)
private def box12132_4_gram14_right : Option (Grid 12) := box12132_4_gram14_rightRows.map Grid.ofRows
private theorem box12132_4_gram14_right_eq : splitChild? row12132Orientation.signs box12132_4_gram14_run0 0 0 1 10 (81782999132096) true = box12132_4_gram14_right := by decide +kernel

private def box12132_4_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_4_gram14_left.bind (run row12132Orientation.signs 7 0xa19791a4a19491a797a1975191a4))).map Grid.toRows)
private def box12132_4_gram15_run0 : Option (Grid 12) := box12132_4_gram15_run0Rows.map Grid.ofRows
private theorem box12132_4_gram15_run0_eq : (box12132_4_gram14_left.bind (run row12132Orientation.signs 7 0xa19791a4a19491a797a1975191a4)) = box12132_4_gram15_run0 := by decide +kernel

private theorem box12132_4_gram15_run : box12132_4_gram14_left.bind (run row12132Orientation.signs 7 0xa19791a4a19491a797a1975191a4) = box12132_4_gram15_run0 :=
  box12132_4_gram15_run0_eq

def box12132_4_gram15 : Tree 12 := .close 7 0xa19791a4a19491a797a1975191a4
private theorem box12132_4_gram15_checked : box12132_4_gram15.checkToFrom row12132Orientation.signs (fun _ => false) box12132_4_gram14_left = true :=
  Tree.checkToFrom_close_eq box12132_4_gram15_run (by decide +kernel)

private def box12132_4_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_4_gram14_right.bind (run row12132Orientation.signs 16 0x715475a354a17591a3915391547193719751a1b993a791a451a4b1a375a1a371))).map Grid.toRows)
private def box12132_4_gram16_run0 : Option (Grid 12) := box12132_4_gram16_run0Rows.map Grid.ofRows
private theorem box12132_4_gram16_run0_eq : (box12132_4_gram14_right.bind (run row12132Orientation.signs 16 0x715475a354a17591a3915391547193719751a1b993a791a451a4b1a375a1a371)) = box12132_4_gram16_run0 := by decide +kernel

private theorem box12132_4_gram16_run : box12132_4_gram14_right.bind (run row12132Orientation.signs 16 0x715475a354a17591a3915391547193719751a1b993a791a451a4b1a375a1a371) = box12132_4_gram16_run0 :=
  box12132_4_gram16_run0_eq

def box12132_4_gram16 : Tree 12 := .close 16 0x715475a354a17591a3915391547193719751a1b993a791a451a4b1a375a1a371
private theorem box12132_4_gram16_checked : box12132_4_gram16.checkToFrom row12132Orientation.signs (fun _ => false) box12132_4_gram14_right = true :=
  Tree.checkToFrom_close_eq box12132_4_gram16_run (by decide +kernel)

def box12132_4_gram14 : Tree 12 := .split 3 0x975191a4a173 1 10 (81782999132096) box12132_4_gram15 box12132_4_gram16
private theorem box12132_4_gram14_checked : box12132_4_gram14.checkToFrom row12132Orientation.signs (fun _ => false) box12132_4_gram13_left = true :=
  Tree.checkToFrom_split_eq box12132_4_gram14_run box12132_4_gram14_left_eq box12132_4_gram14_right_eq box12132_4_gram15_checked box12132_4_gram16_checked

private theorem box12132_4_gram17_run : box12132_4_gram13_right.bind (run row12132Orientation.signs 0 0x0) = box12132_4_gram13_right :=
  run_from_zero row12132Orientation.signs 0 box12132_4_gram13_right

private def box12132_4_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_4_gram13_right 0 0 1 10 (83284485730175) false).map Grid.toRows)
private def box12132_4_gram17_left : Option (Grid 12) := box12132_4_gram17_leftRows.map Grid.ofRows
private theorem box12132_4_gram17_left_eq : splitChild? row12132Orientation.signs box12132_4_gram13_right 0 0 1 10 (83284485730175) false = box12132_4_gram17_left := by decide +kernel

private def box12132_4_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_4_gram13_right 0 0 1 10 (83284485730175) true).map Grid.toRows)
private def box12132_4_gram17_right : Option (Grid 12) := box12132_4_gram17_rightRows.map Grid.ofRows
private theorem box12132_4_gram17_right_eq : splitChild? row12132Orientation.signs box12132_4_gram13_right 0 0 1 10 (83284485730175) true = box12132_4_gram17_right := by decide +kernel

private def box12132_4_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_4_gram17_left.bind (run row12132Orientation.signs 7 0xa19791a4a19491a797a1975191a4))).map Grid.toRows)
private def box12132_4_gram18_run0 : Option (Grid 12) := box12132_4_gram18_run0Rows.map Grid.ofRows
private theorem box12132_4_gram18_run0_eq : (box12132_4_gram17_left.bind (run row12132Orientation.signs 7 0xa19791a4a19491a797a1975191a4)) = box12132_4_gram18_run0 := by decide +kernel

private theorem box12132_4_gram18_run : box12132_4_gram17_left.bind (run row12132Orientation.signs 7 0xa19791a4a19491a797a1975191a4) = box12132_4_gram18_run0 :=
  box12132_4_gram18_run0_eq

def box12132_4_gram18 : Tree 12 := .close 7 0xa19791a4a19491a797a1975191a4
private theorem box12132_4_gram18_checked : box12132_4_gram18.checkToFrom row12132Orientation.signs (fun _ => false) box12132_4_gram17_left = true :=
  Tree.checkToFrom_close_eq box12132_4_gram18_run (by decide +kernel)

private def box12132_4_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_4_gram17_right.bind (run row12132Orientation.signs 3 0x51a4547151a4))).map Grid.toRows)
private def box12132_4_gram19_run0 : Option (Grid 12) := box12132_4_gram19_run0Rows.map Grid.ofRows
private theorem box12132_4_gram19_run0_eq : (box12132_4_gram17_right.bind (run row12132Orientation.signs 3 0x51a4547151a4)) = box12132_4_gram19_run0 := by decide +kernel

private theorem box12132_4_gram19_run : box12132_4_gram17_right.bind (run row12132Orientation.signs 3 0x51a4547151a4) = box12132_4_gram19_run0 :=
  box12132_4_gram19_run0_eq

def box12132_4_gram19 : Tree 12 := .close 3 0x51a4547151a4
private theorem box12132_4_gram19_checked : box12132_4_gram19.checkToFrom row12132Orientation.signs (fun _ => false) box12132_4_gram17_right = true :=
  Tree.checkToFrom_close_eq box12132_4_gram19_run (by decide +kernel)

def box12132_4_gram17 : Tree 12 := .split 0 0x0 1 10 (83284485730175) box12132_4_gram18 box12132_4_gram19
private theorem box12132_4_gram17_checked : box12132_4_gram17.checkToFrom row12132Orientation.signs (fun _ => false) box12132_4_gram13_right = true :=
  Tree.checkToFrom_split_eq box12132_4_gram17_run box12132_4_gram17_left_eq box12132_4_gram17_right_eq box12132_4_gram18_checked box12132_4_gram19_checked

def box12132_4_gram13 : Tree 12 := .split 1 0x5471 3 10 (-111770001300544) box12132_4_gram14 box12132_4_gram17
private theorem box12132_4_gram13_checked : box12132_4_gram13.checkToFrom row12132Orientation.signs (fun _ => false) box12132_4_gram1_right = true :=
  Tree.checkToFrom_split_eq box12132_4_gram13_run box12132_4_gram13_left_eq box12132_4_gram13_right_eq box12132_4_gram14_checked box12132_4_gram17_checked

def box12132_4_gram1 : Tree 12 := .split 0 0x0 1 5 (-79373907521232) box12132_4_gram2 box12132_4_gram13
private theorem box12132_4_gram1_checked : box12132_4_gram1.checkToFrom row12132Orientation.signs (fun _ => false) box12132_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box12132_4_gram1_run box12132_4_gram1_left_eq box12132_4_gram1_right_eq box12132_4_gram2_checked box12132_4_gram13_checked

private theorem box12132_4_gram20_run : box12132_4_gram0_right.bind (run row12132Orientation.signs 0 0x0) = box12132_4_gram0_right :=
  run_from_zero row12132Orientation.signs 0 box12132_4_gram0_right

private def box12132_4_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_4_gram0_right 0 0 1 5 (110632072608374) false).map Grid.toRows)
private def box12132_4_gram20_left : Option (Grid 12) := box12132_4_gram20_leftRows.map Grid.ofRows
private theorem box12132_4_gram20_left_eq : splitChild? row12132Orientation.signs box12132_4_gram0_right 0 0 1 5 (110632072608374) false = box12132_4_gram20_left := by decide +kernel

private def box12132_4_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_4_gram0_right 0 0 1 5 (110632072608374) true).map Grid.toRows)
private def box12132_4_gram20_right : Option (Grid 12) := box12132_4_gram20_rightRows.map Grid.ofRows
private theorem box12132_4_gram20_right_eq : splitChild? row12132Orientation.signs box12132_4_gram0_right 0 0 1 5 (110632072608374) true = box12132_4_gram20_right := by decide +kernel

private theorem box12132_4_gram21_run : box12132_4_gram20_left.bind (run row12132Orientation.signs 0 0x0) = box12132_4_gram20_left :=
  run_from_zero row12132Orientation.signs 0 box12132_4_gram20_left

private def box12132_4_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_4_gram20_left 0 0 3 10 (-111770001300544) false).map Grid.toRows)
private def box12132_4_gram21_left : Option (Grid 12) := box12132_4_gram21_leftRows.map Grid.ofRows
private theorem box12132_4_gram21_left_eq : splitChild? row12132Orientation.signs box12132_4_gram20_left 0 0 3 10 (-111770001300544) false = box12132_4_gram21_left := by decide +kernel

private def box12132_4_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_4_gram20_left 0 0 3 10 (-111770001300544) true).map Grid.toRows)
private def box12132_4_gram21_right : Option (Grid 12) := box12132_4_gram21_rightRows.map Grid.ofRows
private theorem box12132_4_gram21_right_eq : splitChild? row12132Orientation.signs box12132_4_gram20_left 0 0 3 10 (-111770001300544) true = box12132_4_gram21_right := by decide +kernel

private def box12132_4_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_4_gram21_left.bind (run row12132Orientation.signs 1 0xa173))).map Grid.toRows)
private def box12132_4_gram22_run0 : Option (Grid 12) := box12132_4_gram22_run0Rows.map Grid.ofRows
private theorem box12132_4_gram22_run0_eq : (box12132_4_gram21_left.bind (run row12132Orientation.signs 1 0xa173)) = box12132_4_gram22_run0 := by decide +kernel

private theorem box12132_4_gram22_run : box12132_4_gram21_left.bind (run row12132Orientation.signs 1 0xa173) = box12132_4_gram22_run0 :=
  box12132_4_gram22_run0_eq

private def box12132_4_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_4_gram22_run0 0 0 1 10 (81782999132096) false).map Grid.toRows)
private def box12132_4_gram22_left : Option (Grid 12) := box12132_4_gram22_leftRows.map Grid.ofRows
private theorem box12132_4_gram22_left_eq : splitChild? row12132Orientation.signs box12132_4_gram22_run0 0 0 1 10 (81782999132096) false = box12132_4_gram22_left := by decide +kernel

private def box12132_4_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_4_gram22_run0 0 0 1 10 (81782999132096) true).map Grid.toRows)
private def box12132_4_gram22_right : Option (Grid 12) := box12132_4_gram22_rightRows.map Grid.ofRows
private theorem box12132_4_gram22_right_eq : splitChild? row12132Orientation.signs box12132_4_gram22_run0 0 0 1 10 (81782999132096) true = box12132_4_gram22_right := by decide +kernel

private def box12132_4_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_4_gram22_left.bind (run row12132Orientation.signs 1 0x91a4))).map Grid.toRows)
private def box12132_4_gram23_run0 : Option (Grid 12) := box12132_4_gram23_run0Rows.map Grid.ofRows
private theorem box12132_4_gram23_run0_eq : (box12132_4_gram22_left.bind (run row12132Orientation.signs 1 0x91a4)) = box12132_4_gram23_run0 := by decide +kernel

private theorem box12132_4_gram23_run : box12132_4_gram22_left.bind (run row12132Orientation.signs 1 0x91a4) = box12132_4_gram23_run0 :=
  box12132_4_gram23_run0_eq

private def box12132_4_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_4_gram23_run0 0 0 1 5 (63130577575972) false).map Grid.toRows)
private def box12132_4_gram23_left : Option (Grid 12) := box12132_4_gram23_leftRows.map Grid.ofRows
private theorem box12132_4_gram23_left_eq : splitChild? row12132Orientation.signs box12132_4_gram23_run0 0 0 1 5 (63130577575972) false = box12132_4_gram23_left := by decide +kernel

private def box12132_4_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_4_gram23_run0 0 0 1 5 (63130577575972) true).map Grid.toRows)
private def box12132_4_gram23_right : Option (Grid 12) := box12132_4_gram23_rightRows.map Grid.ofRows
private theorem box12132_4_gram23_right_eq : splitChild? row12132Orientation.signs box12132_4_gram23_run0 0 0 1 5 (63130577575972) true = box12132_4_gram23_right := by decide +kernel

private def box12132_4_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_4_gram23_left.bind (run row12132Orientation.signs 8 0x91a4a1949175517475a154a175919751))).map Grid.toRows)
private def box12132_4_gram24_run0 : Option (Grid 12) := box12132_4_gram24_run0Rows.map Grid.ofRows
private theorem box12132_4_gram24_run0_eq : (box12132_4_gram23_left.bind (run row12132Orientation.signs 8 0x91a4a1949175517475a154a175919751)) = box12132_4_gram24_run0 := by decide +kernel

private theorem box12132_4_gram24_run : box12132_4_gram23_left.bind (run row12132Orientation.signs 8 0x91a4a1949175517475a154a175919751) = box12132_4_gram24_run0 :=
  box12132_4_gram24_run0_eq

def box12132_4_gram24 : Tree 12 := .close 8 0x91a4a1949175517475a154a175919751
private theorem box12132_4_gram24_checked : box12132_4_gram24.checkToFrom row12132Orientation.signs (fun _ => false) box12132_4_gram23_left = true :=
  Tree.checkToFrom_close_eq box12132_4_gram24_run (by decide +kernel)

private theorem box12132_4_gram25_run : box12132_4_gram23_right.bind (run row12132Orientation.signs 0 0x0) = box12132_4_gram23_right :=
  run_from_zero row12132Orientation.signs 0 box12132_4_gram23_right

private def box12132_4_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_4_gram23_right 0 0 3 10 (-158702531986861) false).map Grid.toRows)
private def box12132_4_gram25_left : Option (Grid 12) := box12132_4_gram25_leftRows.map Grid.ofRows
private theorem box12132_4_gram25_left_eq : splitChild? row12132Orientation.signs box12132_4_gram23_right 0 0 3 10 (-158702531986861) false = box12132_4_gram25_left := by decide +kernel

private def box12132_4_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_4_gram23_right 0 0 3 10 (-158702531986861) true).map Grid.toRows)
private def box12132_4_gram25_right : Option (Grid 12) := box12132_4_gram25_rightRows.map Grid.ofRows
private theorem box12132_4_gram25_right_eq : splitChild? row12132Orientation.signs box12132_4_gram23_right 0 0 3 10 (-158702531986861) true = box12132_4_gram25_right := by decide +kernel

private def box12132_4_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_4_gram25_left.bind (run row12132Orientation.signs 4 0x75a35310503153a7))).map Grid.toRows)
private def box12132_4_gram26_run0 : Option (Grid 12) := box12132_4_gram26_run0Rows.map Grid.ofRows
private theorem box12132_4_gram26_run0_eq : (box12132_4_gram25_left.bind (run row12132Orientation.signs 4 0x75a35310503153a7)) = box12132_4_gram26_run0 := by decide +kernel

private theorem box12132_4_gram26_run : box12132_4_gram25_left.bind (run row12132Orientation.signs 4 0x75a35310503153a7) = box12132_4_gram26_run0 :=
  box12132_4_gram26_run0_eq

private def box12132_4_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_4_gram26_run0 0 0 1 10 (47311264337523) false).map Grid.toRows)
private def box12132_4_gram26_left : Option (Grid 12) := box12132_4_gram26_leftRows.map Grid.ofRows
private theorem box12132_4_gram26_left_eq : splitChild? row12132Orientation.signs box12132_4_gram26_run0 0 0 1 10 (47311264337523) false = box12132_4_gram26_left := by decide +kernel

private def box12132_4_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_4_gram26_run0 0 0 1 10 (47311264337523) true).map Grid.toRows)
private def box12132_4_gram26_right : Option (Grid 12) := box12132_4_gram26_rightRows.map Grid.ofRows
private theorem box12132_4_gram26_right_eq : splitChild? row12132Orientation.signs box12132_4_gram26_run0 0 0 1 10 (47311264337523) true = box12132_4_gram26_right := by decide +kernel

private def box12132_4_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_4_gram26_left.bind (run row12132Orientation.signs 6 0x7195917591a4517475a154a1))).map Grid.toRows)
private def box12132_4_gram27_run0 : Option (Grid 12) := box12132_4_gram27_run0Rows.map Grid.ofRows
private theorem box12132_4_gram27_run0_eq : (box12132_4_gram26_left.bind (run row12132Orientation.signs 6 0x7195917591a4517475a154a1)) = box12132_4_gram27_run0 := by decide +kernel

private theorem box12132_4_gram27_run : box12132_4_gram26_left.bind (run row12132Orientation.signs 6 0x7195917591a4517475a154a1) = box12132_4_gram27_run0 :=
  box12132_4_gram27_run0_eq

def box12132_4_gram27 : Tree 12 := .close 6 0x7195917591a4517475a154a1
private theorem box12132_4_gram27_checked : box12132_4_gram27.checkToFrom row12132Orientation.signs (fun _ => false) box12132_4_gram26_left = true :=
  Tree.checkToFrom_close_eq box12132_4_gram27_run (by decide +kernel)

private def box12132_4_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_4_gram26_right.bind (run row12132Orientation.signs 1 0xa031))).map Grid.toRows)
private def box12132_4_gram28_run0 : Option (Grid 12) := box12132_4_gram28_run0Rows.map Grid.ofRows
private theorem box12132_4_gram28_run0_eq : (box12132_4_gram26_right.bind (run row12132Orientation.signs 1 0xa031)) = box12132_4_gram28_run0 := by decide +kernel

private theorem box12132_4_gram28_run : box12132_4_gram26_right.bind (run row12132Orientation.signs 1 0xa031) = box12132_4_gram28_run0 :=
  box12132_4_gram28_run0_eq

def box12132_4_gram28 : Tree 12 := .close 1 0xa031
private theorem box12132_4_gram28_checked : box12132_4_gram28.checkToFrom row12132Orientation.signs (fun _ => false) box12132_4_gram26_right = true :=
  Tree.checkToFrom_close_eq box12132_4_gram28_run (by decide +kernel)

def box12132_4_gram26 : Tree 12 := .split 4 0x75a35310503153a7 1 10 (47311264337523) box12132_4_gram27 box12132_4_gram28
private theorem box12132_4_gram26_checked : box12132_4_gram26.checkToFrom row12132Orientation.signs (fun _ => false) box12132_4_gram25_left = true :=
  Tree.checkToFrom_split_eq box12132_4_gram26_run box12132_4_gram26_left_eq box12132_4_gram26_right_eq box12132_4_gram27_checked box12132_4_gram28_checked

private theorem box12132_4_gram29_run : box12132_4_gram25_right.bind (run row12132Orientation.signs 0 0x0) = box12132_4_gram25_right :=
  run_from_zero row12132Orientation.signs 0 box12132_4_gram25_right

private def box12132_4_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_4_gram25_right 0 0 1 10 (49843969530003) false).map Grid.toRows)
private def box12132_4_gram29_left : Option (Grid 12) := box12132_4_gram29_leftRows.map Grid.ofRows
private theorem box12132_4_gram29_left_eq : splitChild? row12132Orientation.signs box12132_4_gram25_right 0 0 1 10 (49843969530003) false = box12132_4_gram29_left := by decide +kernel

private def box12132_4_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_4_gram25_right 0 0 1 10 (49843969530003) true).map Grid.toRows)
private def box12132_4_gram29_right : Option (Grid 12) := box12132_4_gram29_rightRows.map Grid.ofRows
private theorem box12132_4_gram29_right_eq : splitChild? row12132Orientation.signs box12132_4_gram25_right 0 0 1 10 (49843969530003) true = box12132_4_gram29_right := by decide +kernel

private def box12132_4_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_4_gram29_left.bind (run row12132Orientation.signs 13 0x75a1754175212130321072a175912130321021a591a454a1a251))).map Grid.toRows)
private def box12132_4_gram30_run0 : Option (Grid 12) := box12132_4_gram30_run0Rows.map Grid.ofRows
private theorem box12132_4_gram30_run0_eq : (box12132_4_gram29_left.bind (run row12132Orientation.signs 13 0x75a1754175212130321072a175912130321021a591a454a1a251)) = box12132_4_gram30_run0 := by decide +kernel

private theorem box12132_4_gram30_run : box12132_4_gram29_left.bind (run row12132Orientation.signs 13 0x75a1754175212130321072a175912130321021a591a454a1a251) = box12132_4_gram30_run0 :=
  box12132_4_gram30_run0_eq

def box12132_4_gram30 : Tree 12 := .close 13 0x75a1754175212130321072a175912130321021a591a454a1a251
private theorem box12132_4_gram30_checked : box12132_4_gram30.checkToFrom row12132Orientation.signs (fun _ => false) box12132_4_gram29_left = true :=
  Tree.checkToFrom_close_eq box12132_4_gram30_run (by decide +kernel)

private def box12132_4_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_4_gram29_right.bind (run row12132Orientation.signs 4 0x705275a1759191a4))).map Grid.toRows)
private def box12132_4_gram31_run0 : Option (Grid 12) := box12132_4_gram31_run0Rows.map Grid.ofRows
private theorem box12132_4_gram31_run0_eq : (box12132_4_gram29_right.bind (run row12132Orientation.signs 4 0x705275a1759191a4)) = box12132_4_gram31_run0 := by decide +kernel

private theorem box12132_4_gram31_run : box12132_4_gram29_right.bind (run row12132Orientation.signs 4 0x705275a1759191a4) = box12132_4_gram31_run0 :=
  box12132_4_gram31_run0_eq

def box12132_4_gram31 : Tree 12 := .close 4 0x705275a1759191a4
private theorem box12132_4_gram31_checked : box12132_4_gram31.checkToFrom row12132Orientation.signs (fun _ => false) box12132_4_gram29_right = true :=
  Tree.checkToFrom_close_eq box12132_4_gram31_run (by decide +kernel)

def box12132_4_gram29 : Tree 12 := .split 0 0x0 1 10 (49843969530003) box12132_4_gram30 box12132_4_gram31
private theorem box12132_4_gram29_checked : box12132_4_gram29.checkToFrom row12132Orientation.signs (fun _ => false) box12132_4_gram25_right = true :=
  Tree.checkToFrom_split_eq box12132_4_gram29_run box12132_4_gram29_left_eq box12132_4_gram29_right_eq box12132_4_gram30_checked box12132_4_gram31_checked

def box12132_4_gram25 : Tree 12 := .split 0 0x0 3 10 (-158702531986861) box12132_4_gram26 box12132_4_gram29
private theorem box12132_4_gram25_checked : box12132_4_gram25.checkToFrom row12132Orientation.signs (fun _ => false) box12132_4_gram23_right = true :=
  Tree.checkToFrom_split_eq box12132_4_gram25_run box12132_4_gram25_left_eq box12132_4_gram25_right_eq box12132_4_gram26_checked box12132_4_gram29_checked

def box12132_4_gram23 : Tree 12 := .split 1 0x91a4 1 5 (63130577575972) box12132_4_gram24 box12132_4_gram25
private theorem box12132_4_gram23_checked : box12132_4_gram23.checkToFrom row12132Orientation.signs (fun _ => false) box12132_4_gram22_left = true :=
  Tree.checkToFrom_split_eq box12132_4_gram23_run box12132_4_gram23_left_eq box12132_4_gram23_right_eq box12132_4_gram24_checked box12132_4_gram25_checked

private def box12132_4_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_4_gram22_right.bind (run row12132Orientation.signs 8 0x735275a1759153a791a4a194759191a4))).map Grid.toRows)
private def box12132_4_gram32_run0 : Option (Grid 12) := box12132_4_gram32_run0Rows.map Grid.ofRows
private theorem box12132_4_gram32_run0_eq : (box12132_4_gram22_right.bind (run row12132Orientation.signs 8 0x735275a1759153a791a4a194759191a4)) = box12132_4_gram32_run0 := by decide +kernel

private theorem box12132_4_gram32_run : box12132_4_gram22_right.bind (run row12132Orientation.signs 8 0x735275a1759153a791a4a194759191a4) = box12132_4_gram32_run0 :=
  box12132_4_gram32_run0_eq

def box12132_4_gram32 : Tree 12 := .close 8 0x735275a1759153a791a4a194759191a4
private theorem box12132_4_gram32_checked : box12132_4_gram32.checkToFrom row12132Orientation.signs (fun _ => false) box12132_4_gram22_right = true :=
  Tree.checkToFrom_close_eq box12132_4_gram32_run (by decide +kernel)

def box12132_4_gram22 : Tree 12 := .split 1 0xa173 1 10 (81782999132096) box12132_4_gram23 box12132_4_gram32
private theorem box12132_4_gram22_checked : box12132_4_gram22.checkToFrom row12132Orientation.signs (fun _ => false) box12132_4_gram21_left = true :=
  Tree.checkToFrom_split_eq box12132_4_gram22_run box12132_4_gram22_left_eq box12132_4_gram22_right_eq box12132_4_gram23_checked box12132_4_gram32_checked

private theorem box12132_4_gram33_run : box12132_4_gram21_right.bind (run row12132Orientation.signs 0 0x0) = box12132_4_gram21_right :=
  run_from_zero row12132Orientation.signs 0 box12132_4_gram21_right

private def box12132_4_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_4_gram21_right 0 0 1 10 (84267444142883) false).map Grid.toRows)
private def box12132_4_gram33_left : Option (Grid 12) := box12132_4_gram33_leftRows.map Grid.ofRows
private theorem box12132_4_gram33_left_eq : splitChild? row12132Orientation.signs box12132_4_gram21_right 0 0 1 10 (84267444142883) false = box12132_4_gram33_left := by decide +kernel

private def box12132_4_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_4_gram21_right 0 0 1 10 (84267444142883) true).map Grid.toRows)
private def box12132_4_gram33_right : Option (Grid 12) := box12132_4_gram33_rightRows.map Grid.ofRows
private theorem box12132_4_gram33_right_eq : splitChild? row12132Orientation.signs box12132_4_gram21_right 0 0 1 10 (84267444142883) true = box12132_4_gram33_right := by decide +kernel

private def box12132_4_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_4_gram33_left.bind (run row12132Orientation.signs 1 0x91a4))).map Grid.toRows)
private def box12132_4_gram34_run0 : Option (Grid 12) := box12132_4_gram34_run0Rows.map Grid.ofRows
private theorem box12132_4_gram34_run0_eq : (box12132_4_gram33_left.bind (run row12132Orientation.signs 1 0x91a4)) = box12132_4_gram34_run0 := by decide +kernel

private theorem box12132_4_gram34_run : box12132_4_gram33_left.bind (run row12132Orientation.signs 1 0x91a4) = box12132_4_gram34_run0 :=
  box12132_4_gram34_run0_eq

private def box12132_4_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_4_gram34_run0 0 0 1 5 (63130577575972) false).map Grid.toRows)
private def box12132_4_gram34_left : Option (Grid 12) := box12132_4_gram34_leftRows.map Grid.ofRows
private theorem box12132_4_gram34_left_eq : splitChild? row12132Orientation.signs box12132_4_gram34_run0 0 0 1 5 (63130577575972) false = box12132_4_gram34_left := by decide +kernel

private def box12132_4_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_4_gram34_run0 0 0 1 5 (63130577575972) true).map Grid.toRows)
private def box12132_4_gram34_right : Option (Grid 12) := box12132_4_gram34_rightRows.map Grid.ofRows
private theorem box12132_4_gram34_right_eq : splitChild? row12132Orientation.signs box12132_4_gram34_run0 0 0 1 5 (63130577575972) true = box12132_4_gram34_right := by decide +kernel

private def box12132_4_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_4_gram34_left.bind (run row12132Orientation.signs 7 0xa19791a4a19497a1974191a79751))).map Grid.toRows)
private def box12132_4_gram35_run0 : Option (Grid 12) := box12132_4_gram35_run0Rows.map Grid.ofRows
private theorem box12132_4_gram35_run0_eq : (box12132_4_gram34_left.bind (run row12132Orientation.signs 7 0xa19791a4a19497a1974191a79751)) = box12132_4_gram35_run0 := by decide +kernel

private theorem box12132_4_gram35_run : box12132_4_gram34_left.bind (run row12132Orientation.signs 7 0xa19791a4a19497a1974191a79751) = box12132_4_gram35_run0 :=
  box12132_4_gram35_run0_eq

def box12132_4_gram35 : Tree 12 := .close 7 0xa19791a4a19497a1974191a79751
private theorem box12132_4_gram35_checked : box12132_4_gram35.checkToFrom row12132Orientation.signs (fun _ => false) box12132_4_gram34_left = true :=
  Tree.checkToFrom_close_eq box12132_4_gram35_run (by decide +kernel)

private theorem box12132_4_gram36_run : box12132_4_gram34_right.bind (run row12132Orientation.signs 0 0x0) = box12132_4_gram34_right :=
  run_from_zero row12132Orientation.signs 0 box12132_4_gram34_right

private def box12132_4_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_4_gram34_right 0 0 3 10 (-64837470614227) false).map Grid.toRows)
private def box12132_4_gram36_left : Option (Grid 12) := box12132_4_gram36_leftRows.map Grid.ofRows
private theorem box12132_4_gram36_left_eq : splitChild? row12132Orientation.signs box12132_4_gram34_right 0 0 3 10 (-64837470614227) false = box12132_4_gram36_left := by decide +kernel

private def box12132_4_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_4_gram34_right 0 0 3 10 (-64837470614227) true).map Grid.toRows)
private def box12132_4_gram36_right : Option (Grid 12) := box12132_4_gram36_rightRows.map Grid.ofRows
private theorem box12132_4_gram36_right_eq : splitChild? row12132Orientation.signs box12132_4_gram34_right 0 0 3 10 (-64837470614227) true = box12132_4_gram36_right := by decide +kernel

private theorem box12132_4_gram37_run : box12132_4_gram36_left.bind (run row12132Orientation.signs 0 0x0) = box12132_4_gram36_left :=
  run_from_zero row12132Orientation.signs 0 box12132_4_gram36_left

private def box12132_4_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_4_gram36_left 0 0 1 10 (51086192035396) false).map Grid.toRows)
private def box12132_4_gram37_left : Option (Grid 12) := box12132_4_gram37_leftRows.map Grid.ofRows
private theorem box12132_4_gram37_left_eq : splitChild? row12132Orientation.signs box12132_4_gram36_left 0 0 1 10 (51086192035396) false = box12132_4_gram37_left := by decide +kernel

private def box12132_4_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_4_gram36_left 0 0 1 10 (51086192035396) true).map Grid.toRows)
private def box12132_4_gram37_right : Option (Grid 12) := box12132_4_gram37_rightRows.map Grid.ofRows
private theorem box12132_4_gram37_right_eq : splitChild? row12132Orientation.signs box12132_4_gram36_left 0 0 1 10 (51086192035396) true = box12132_4_gram37_right := by decide +kernel

private def box12132_4_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_4_gram37_left.bind (run row12132Orientation.signs 6 0x32a1a2512130321021a5a251))).map Grid.toRows)
private def box12132_4_gram38_run0 : Option (Grid 12) := box12132_4_gram38_run0Rows.map Grid.ofRows
private theorem box12132_4_gram38_run0_eq : (box12132_4_gram37_left.bind (run row12132Orientation.signs 6 0x32a1a2512130321021a5a251)) = box12132_4_gram38_run0 := by decide +kernel

private theorem box12132_4_gram38_run : box12132_4_gram37_left.bind (run row12132Orientation.signs 6 0x32a1a2512130321021a5a251) = box12132_4_gram38_run0 :=
  box12132_4_gram38_run0_eq

def box12132_4_gram38 : Tree 12 := .close 6 0x32a1a2512130321021a5a251
private theorem box12132_4_gram38_checked : box12132_4_gram38.checkToFrom row12132Orientation.signs (fun _ => false) box12132_4_gram37_left = true :=
  Tree.checkToFrom_close_eq box12132_4_gram38_run (by decide +kernel)

private def box12132_4_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_4_gram37_right.bind (run row12132Orientation.signs 4 0x705275a1759191a4))).map Grid.toRows)
private def box12132_4_gram39_run0 : Option (Grid 12) := box12132_4_gram39_run0Rows.map Grid.ofRows
private theorem box12132_4_gram39_run0_eq : (box12132_4_gram37_right.bind (run row12132Orientation.signs 4 0x705275a1759191a4)) = box12132_4_gram39_run0 := by decide +kernel

private theorem box12132_4_gram39_run : box12132_4_gram37_right.bind (run row12132Orientation.signs 4 0x705275a1759191a4) = box12132_4_gram39_run0 :=
  box12132_4_gram39_run0_eq

def box12132_4_gram39 : Tree 12 := .close 4 0x705275a1759191a4
private theorem box12132_4_gram39_checked : box12132_4_gram39.checkToFrom row12132Orientation.signs (fun _ => false) box12132_4_gram37_right = true :=
  Tree.checkToFrom_close_eq box12132_4_gram39_run (by decide +kernel)

def box12132_4_gram37 : Tree 12 := .split 0 0x0 1 10 (51086192035396) box12132_4_gram38 box12132_4_gram39
private theorem box12132_4_gram37_checked : box12132_4_gram37.checkToFrom row12132Orientation.signs (fun _ => false) box12132_4_gram36_left = true :=
  Tree.checkToFrom_split_eq box12132_4_gram37_run box12132_4_gram37_left_eq box12132_4_gram37_right_eq box12132_4_gram38_checked box12132_4_gram39_checked

private theorem box12132_4_gram40_run : box12132_4_gram36_right.bind (run row12132Orientation.signs 0 0x0) = box12132_4_gram36_right :=
  run_from_zero row12132Orientation.signs 0 box12132_4_gram36_right

private def box12132_4_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_4_gram36_right 0 0 1 10 (51086192035396) false).map Grid.toRows)
private def box12132_4_gram40_left : Option (Grid 12) := box12132_4_gram40_leftRows.map Grid.ofRows
private theorem box12132_4_gram40_left_eq : splitChild? row12132Orientation.signs box12132_4_gram36_right 0 0 1 10 (51086192035396) false = box12132_4_gram40_left := by decide +kernel

private def box12132_4_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_4_gram36_right 0 0 1 10 (51086192035396) true).map Grid.toRows)
private def box12132_4_gram40_right : Option (Grid 12) := box12132_4_gram40_rightRows.map Grid.ofRows
private theorem box12132_4_gram40_right_eq : splitChild? row12132Orientation.signs box12132_4_gram36_right 0 0 1 10 (51086192035396) true = box12132_4_gram40_right := by decide +kernel

private def box12132_4_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_4_gram40_left.bind (run row12132Orientation.signs 4 0x321021a532a1a251))).map Grid.toRows)
private def box12132_4_gram41_run0 : Option (Grid 12) := box12132_4_gram41_run0Rows.map Grid.ofRows
private theorem box12132_4_gram41_run0_eq : (box12132_4_gram40_left.bind (run row12132Orientation.signs 4 0x321021a532a1a251)) = box12132_4_gram41_run0 := by decide +kernel

private theorem box12132_4_gram41_run : box12132_4_gram40_left.bind (run row12132Orientation.signs 4 0x321021a532a1a251) = box12132_4_gram41_run0 :=
  box12132_4_gram41_run0_eq

def box12132_4_gram41 : Tree 12 := .close 4 0x321021a532a1a251
private theorem box12132_4_gram41_checked : box12132_4_gram41.checkToFrom row12132Orientation.signs (fun _ => false) box12132_4_gram40_left = true :=
  Tree.checkToFrom_close_eq box12132_4_gram41_run (by decide +kernel)

private def box12132_4_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_4_gram40_right.bind (run row12132Orientation.signs 4 0x705275a1759191a4))).map Grid.toRows)
private def box12132_4_gram42_run0 : Option (Grid 12) := box12132_4_gram42_run0Rows.map Grid.ofRows
private theorem box12132_4_gram42_run0_eq : (box12132_4_gram40_right.bind (run row12132Orientation.signs 4 0x705275a1759191a4)) = box12132_4_gram42_run0 := by decide +kernel

private theorem box12132_4_gram42_run : box12132_4_gram40_right.bind (run row12132Orientation.signs 4 0x705275a1759191a4) = box12132_4_gram42_run0 :=
  box12132_4_gram42_run0_eq

def box12132_4_gram42 : Tree 12 := .close 4 0x705275a1759191a4
private theorem box12132_4_gram42_checked : box12132_4_gram42.checkToFrom row12132Orientation.signs (fun _ => false) box12132_4_gram40_right = true :=
  Tree.checkToFrom_close_eq box12132_4_gram42_run (by decide +kernel)

def box12132_4_gram40 : Tree 12 := .split 0 0x0 1 10 (51086192035396) box12132_4_gram41 box12132_4_gram42
private theorem box12132_4_gram40_checked : box12132_4_gram40.checkToFrom row12132Orientation.signs (fun _ => false) box12132_4_gram36_right = true :=
  Tree.checkToFrom_split_eq box12132_4_gram40_run box12132_4_gram40_left_eq box12132_4_gram40_right_eq box12132_4_gram41_checked box12132_4_gram42_checked

def box12132_4_gram36 : Tree 12 := .split 0 0x0 3 10 (-64837470614227) box12132_4_gram37 box12132_4_gram40
private theorem box12132_4_gram36_checked : box12132_4_gram36.checkToFrom row12132Orientation.signs (fun _ => false) box12132_4_gram34_right = true :=
  Tree.checkToFrom_split_eq box12132_4_gram36_run box12132_4_gram36_left_eq box12132_4_gram36_right_eq box12132_4_gram37_checked box12132_4_gram40_checked

def box12132_4_gram34 : Tree 12 := .split 1 0x91a4 1 5 (63130577575972) box12132_4_gram35 box12132_4_gram36
private theorem box12132_4_gram34_checked : box12132_4_gram34.checkToFrom row12132Orientation.signs (fun _ => false) box12132_4_gram33_left = true :=
  Tree.checkToFrom_split_eq box12132_4_gram34_run box12132_4_gram34_left_eq box12132_4_gram34_right_eq box12132_4_gram35_checked box12132_4_gram36_checked

private def box12132_4_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_4_gram33_right.bind (run row12132Orientation.signs 18 0x97212130321092a7219772a57195a275927591a4a19497a175a17591975191a4a19491a4))).map Grid.toRows)
private def box12132_4_gram43_run0 : Option (Grid 12) := box12132_4_gram43_run0Rows.map Grid.ofRows
private theorem box12132_4_gram43_run0_eq : (box12132_4_gram33_right.bind (run row12132Orientation.signs 18 0x97212130321092a7219772a57195a275927591a4a19497a175a17591975191a4a19491a4)) = box12132_4_gram43_run0 := by decide +kernel

private theorem box12132_4_gram43_run : box12132_4_gram33_right.bind (run row12132Orientation.signs 18 0x97212130321092a7219772a57195a275927591a4a19497a175a17591975191a4a19491a4) = box12132_4_gram43_run0 :=
  box12132_4_gram43_run0_eq

def box12132_4_gram43 : Tree 12 := .close 18 0x97212130321092a7219772a57195a275927591a4a19497a175a17591975191a4a19491a4
private theorem box12132_4_gram43_checked : box12132_4_gram43.checkToFrom row12132Orientation.signs (fun _ => false) box12132_4_gram33_right = true :=
  Tree.checkToFrom_close_eq box12132_4_gram43_run (by decide +kernel)

def box12132_4_gram33 : Tree 12 := .split 0 0x0 1 10 (84267444142883) box12132_4_gram34 box12132_4_gram43
private theorem box12132_4_gram33_checked : box12132_4_gram33.checkToFrom row12132Orientation.signs (fun _ => false) box12132_4_gram21_right = true :=
  Tree.checkToFrom_split_eq box12132_4_gram33_run box12132_4_gram33_left_eq box12132_4_gram33_right_eq box12132_4_gram34_checked box12132_4_gram43_checked

def box12132_4_gram21 : Tree 12 := .split 0 0x0 3 10 (-111770001300544) box12132_4_gram22 box12132_4_gram33
private theorem box12132_4_gram21_checked : box12132_4_gram21.checkToFrom row12132Orientation.signs (fun _ => false) box12132_4_gram20_left = true :=
  Tree.checkToFrom_split_eq box12132_4_gram21_run box12132_4_gram21_left_eq box12132_4_gram21_right_eq box12132_4_gram22_checked box12132_4_gram33_checked

private theorem box12132_4_gram44_run : box12132_4_gram20_right.bind (run row12132Orientation.signs 0 0x0) = box12132_4_gram20_right :=
  run_from_zero row12132Orientation.signs 0 box12132_4_gram20_right

private def box12132_4_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_4_gram20_right 0 0 3 10 (-111770001300544) false).map Grid.toRows)
private def box12132_4_gram44_left : Option (Grid 12) := box12132_4_gram44_leftRows.map Grid.ofRows
private theorem box12132_4_gram44_left_eq : splitChild? row12132Orientation.signs box12132_4_gram20_right 0 0 3 10 (-111770001300544) false = box12132_4_gram44_left := by decide +kernel

private def box12132_4_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_4_gram20_right 0 0 3 10 (-111770001300544) true).map Grid.toRows)
private def box12132_4_gram44_right : Option (Grid 12) := box12132_4_gram44_rightRows.map Grid.ofRows
private theorem box12132_4_gram44_right_eq : splitChild? row12132Orientation.signs box12132_4_gram20_right 0 0 3 10 (-111770001300544) true = box12132_4_gram44_right := by decide +kernel

private theorem box12132_4_gram45_run : box12132_4_gram44_left.bind (run row12132Orientation.signs 0 0x0) = box12132_4_gram44_left :=
  run_from_zero row12132Orientation.signs 0 box12132_4_gram44_left

private def box12132_4_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_4_gram44_left 0 0 1 10 (81782999132096) false).map Grid.toRows)
private def box12132_4_gram45_left : Option (Grid 12) := box12132_4_gram45_leftRows.map Grid.ofRows
private theorem box12132_4_gram45_left_eq : splitChild? row12132Orientation.signs box12132_4_gram44_left 0 0 1 10 (81782999132096) false = box12132_4_gram45_left := by decide +kernel

private def box12132_4_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_4_gram44_left 0 0 1 10 (81782999132096) true).map Grid.toRows)
private def box12132_4_gram45_right : Option (Grid 12) := box12132_4_gram45_rightRows.map Grid.ofRows
private theorem box12132_4_gram45_right_eq : splitChild? row12132Orientation.signs box12132_4_gram44_left 0 0 1 10 (81782999132096) true = box12132_4_gram45_right := by decide +kernel

private def box12132_4_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_4_gram45_left.bind (run row12132Orientation.signs 7 0x21303210213032102130321021a5))).map Grid.toRows)
private def box12132_4_gram46_run0 : Option (Grid 12) := box12132_4_gram46_run0Rows.map Grid.ofRows
private theorem box12132_4_gram46_run0_eq : (box12132_4_gram45_left.bind (run row12132Orientation.signs 7 0x21303210213032102130321021a5)) = box12132_4_gram46_run0 := by decide +kernel

private theorem box12132_4_gram46_run : box12132_4_gram45_left.bind (run row12132Orientation.signs 7 0x21303210213032102130321021a5) = box12132_4_gram46_run0 :=
  box12132_4_gram46_run0_eq

private def box12132_4_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_4_gram46_run0 0 0 1 5 (158133567640775) false).map Grid.toRows)
private def box12132_4_gram46_left : Option (Grid 12) := box12132_4_gram46_leftRows.map Grid.ofRows
private theorem box12132_4_gram46_left_eq : splitChild? row12132Orientation.signs box12132_4_gram46_run0 0 0 1 5 (158133567640775) false = box12132_4_gram46_left := by decide +kernel

private def box12132_4_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_4_gram46_run0 0 0 1 5 (158133567640775) true).map Grid.toRows)
private def box12132_4_gram46_right : Option (Grid 12) := box12132_4_gram46_rightRows.map Grid.ofRows
private theorem box12132_4_gram46_right_eq : splitChild? row12132Orientation.signs box12132_4_gram46_run0 0 0 1 5 (158133567640775) true = box12132_4_gram46_right := by decide +kernel

private def box12132_4_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_4_gram46_left.bind (run row12132Orientation.signs 27 0x714374a243a27192437297a192a172a142a192714271a2519251425172312130321092a521a591a4a15272a1a2512130321021a5a251))).map Grid.toRows)
private def box12132_4_gram47_run0 : Option (Grid 12) := box12132_4_gram47_run0Rows.map Grid.ofRows
private theorem box12132_4_gram47_run0_eq : (box12132_4_gram46_left.bind (run row12132Orientation.signs 27 0x714374a243a27192437297a192a172a142a192714271a2519251425172312130321092a521a591a4a15272a1a2512130321021a5a251)) = box12132_4_gram47_run0 := by decide +kernel

private theorem box12132_4_gram47_run : box12132_4_gram46_left.bind (run row12132Orientation.signs 27 0x714374a243a27192437297a192a172a142a192714271a2519251425172312130321092a521a591a4a15272a1a2512130321021a5a251) = box12132_4_gram47_run0 :=
  box12132_4_gram47_run0_eq

def box12132_4_gram47 : Tree 12 := .close 27 0x714374a243a27192437297a192a172a142a192714271a2519251425172312130321092a521a591a4a15272a1a2512130321021a5a251
private theorem box12132_4_gram47_checked : box12132_4_gram47.checkToFrom row12132Orientation.signs (fun _ => false) box12132_4_gram46_left = true :=
  Tree.checkToFrom_close_eq box12132_4_gram47_run (by decide +kernel)

private def box12132_4_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_4_gram46_right.bind (run row12132Orientation.signs 3 0x503153a77531))).map Grid.toRows)
private def box12132_4_gram48_run0 : Option (Grid 12) := box12132_4_gram48_run0Rows.map Grid.ofRows
private theorem box12132_4_gram48_run0_eq : (box12132_4_gram46_right.bind (run row12132Orientation.signs 3 0x503153a77531)) = box12132_4_gram48_run0 := by decide +kernel

private theorem box12132_4_gram48_run : box12132_4_gram46_right.bind (run row12132Orientation.signs 3 0x503153a77531) = box12132_4_gram48_run0 :=
  box12132_4_gram48_run0_eq

def box12132_4_gram48 : Tree 12 := .close 3 0x503153a77531
private theorem box12132_4_gram48_checked : box12132_4_gram48.checkToFrom row12132Orientation.signs (fun _ => false) box12132_4_gram46_right = true :=
  Tree.checkToFrom_close_eq box12132_4_gram48_run (by decide +kernel)

def box12132_4_gram46 : Tree 12 := .split 7 0x21303210213032102130321021a5 1 5 (158133567640775) box12132_4_gram47 box12132_4_gram48
private theorem box12132_4_gram46_checked : box12132_4_gram46.checkToFrom row12132Orientation.signs (fun _ => false) box12132_4_gram45_left = true :=
  Tree.checkToFrom_split_eq box12132_4_gram46_run box12132_4_gram46_left_eq box12132_4_gram46_right_eq box12132_4_gram47_checked box12132_4_gram48_checked

private def box12132_4_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_4_gram45_right.bind (run row12132Orientation.signs 15 0x53a7759397a153212130321093a753a721a591a4a19493a17591a37191a4))).map Grid.toRows)
private def box12132_4_gram49_run0 : Option (Grid 12) := box12132_4_gram49_run0Rows.map Grid.ofRows
private theorem box12132_4_gram49_run0_eq : (box12132_4_gram45_right.bind (run row12132Orientation.signs 15 0x53a7759397a153212130321093a753a721a591a4a19493a17591a37191a4)) = box12132_4_gram49_run0 := by decide +kernel

private theorem box12132_4_gram49_run : box12132_4_gram45_right.bind (run row12132Orientation.signs 15 0x53a7759397a153212130321093a753a721a591a4a19493a17591a37191a4) = box12132_4_gram49_run0 :=
  box12132_4_gram49_run0_eq

def box12132_4_gram49 : Tree 12 := .close 15 0x53a7759397a153212130321093a753a721a591a4a19493a17591a37191a4
private theorem box12132_4_gram49_checked : box12132_4_gram49.checkToFrom row12132Orientation.signs (fun _ => false) box12132_4_gram45_right = true :=
  Tree.checkToFrom_close_eq box12132_4_gram49_run (by decide +kernel)

def box12132_4_gram45 : Tree 12 := .split 0 0x0 1 10 (81782999132096) box12132_4_gram46 box12132_4_gram49
private theorem box12132_4_gram45_checked : box12132_4_gram45.checkToFrom row12132Orientation.signs (fun _ => false) box12132_4_gram44_left = true :=
  Tree.checkToFrom_split_eq box12132_4_gram45_run box12132_4_gram45_left_eq box12132_4_gram45_right_eq box12132_4_gram46_checked box12132_4_gram49_checked

private def box12132_4_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_4_gram44_right.bind (run row12132Orientation.signs 1 0x93a7))).map Grid.toRows)
private def box12132_4_gram50_run0 : Option (Grid 12) := box12132_4_gram50_run0Rows.map Grid.ofRows
private theorem box12132_4_gram50_run0_eq : (box12132_4_gram44_right.bind (run row12132Orientation.signs 1 0x93a7)) = box12132_4_gram50_run0 := by decide +kernel

private theorem box12132_4_gram50_run : box12132_4_gram44_right.bind (run row12132Orientation.signs 1 0x93a7) = box12132_4_gram50_run0 :=
  box12132_4_gram50_run0_eq

private def box12132_4_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_4_gram50_run0 0 0 1 10 (84267444142883) false).map Grid.toRows)
private def box12132_4_gram50_left : Option (Grid 12) := box12132_4_gram50_leftRows.map Grid.ofRows
private theorem box12132_4_gram50_left_eq : splitChild? row12132Orientation.signs box12132_4_gram50_run0 0 0 1 10 (84267444142883) false = box12132_4_gram50_left := by decide +kernel

private def box12132_4_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_4_gram50_run0 0 0 1 10 (84267444142883) true).map Grid.toRows)
private def box12132_4_gram50_right : Option (Grid 12) := box12132_4_gram50_rightRows.map Grid.ofRows
private theorem box12132_4_gram50_right_eq : splitChild? row12132Orientation.signs box12132_4_gram50_run0 0 0 1 10 (84267444142883) true = box12132_4_gram50_right := by decide +kernel

private def box12132_4_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_4_gram50_left.bind (run row12132Orientation.signs 5 0x213032102130321021a5))).map Grid.toRows)
private def box12132_4_gram51_run0 : Option (Grid 12) := box12132_4_gram51_run0Rows.map Grid.ofRows
private theorem box12132_4_gram51_run0_eq : (box12132_4_gram50_left.bind (run row12132Orientation.signs 5 0x213032102130321021a5)) = box12132_4_gram51_run0 := by decide +kernel

private theorem box12132_4_gram51_run : box12132_4_gram50_left.bind (run row12132Orientation.signs 5 0x213032102130321021a5) = box12132_4_gram51_run0 :=
  box12132_4_gram51_run0_eq

private def box12132_4_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_4_gram51_run0 0 0 1 5 (158133567640775) false).map Grid.toRows)
private def box12132_4_gram51_left : Option (Grid 12) := box12132_4_gram51_leftRows.map Grid.ofRows
private theorem box12132_4_gram51_left_eq : splitChild? row12132Orientation.signs box12132_4_gram51_run0 0 0 1 5 (158133567640775) false = box12132_4_gram51_left := by decide +kernel

private def box12132_4_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_4_gram51_run0 0 0 1 5 (158133567640775) true).map Grid.toRows)
private def box12132_4_gram51_right : Option (Grid 12) := box12132_4_gram51_rightRows.map Grid.ofRows
private theorem box12132_4_gram51_right_eq : splitChild? row12132Orientation.signs box12132_4_gram51_run0 0 0 1 5 (158133567640775) true = box12132_4_gram51_right := by decide +kernel

private def box12132_4_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_4_gram51_left.bind (run row12132Orientation.signs 22 0x9172975297a192a172a17591a2317231a3212130321092a591a4a253a132a251a32153212130321021a5a251))).map Grid.toRows)
private def box12132_4_gram52_run0 : Option (Grid 12) := box12132_4_gram52_run0Rows.map Grid.ofRows
private theorem box12132_4_gram52_run0_eq : (box12132_4_gram51_left.bind (run row12132Orientation.signs 22 0x9172975297a192a172a17591a2317231a3212130321092a591a4a253a132a251a32153212130321021a5a251)) = box12132_4_gram52_run0 := by decide +kernel

private theorem box12132_4_gram52_run : box12132_4_gram51_left.bind (run row12132Orientation.signs 22 0x9172975297a192a172a17591a2317231a3212130321092a591a4a253a132a251a32153212130321021a5a251) = box12132_4_gram52_run0 :=
  box12132_4_gram52_run0_eq

def box12132_4_gram52 : Tree 12 := .close 22 0x9172975297a192a172a17591a2317231a3212130321092a591a4a253a132a251a32153212130321021a5a251
private theorem box12132_4_gram52_checked : box12132_4_gram52.checkToFrom row12132Orientation.signs (fun _ => false) box12132_4_gram51_left = true :=
  Tree.checkToFrom_close_eq box12132_4_gram52_run (by decide +kernel)

private def box12132_4_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_4_gram51_right.bind (run row12132Orientation.signs 6 0x21a5a2535321213032102153))).map Grid.toRows)
private def box12132_4_gram53_run0 : Option (Grid 12) := box12132_4_gram53_run0Rows.map Grid.ofRows
private theorem box12132_4_gram53_run0_eq : (box12132_4_gram51_right.bind (run row12132Orientation.signs 6 0x21a5a2535321213032102153)) = box12132_4_gram53_run0 := by decide +kernel

private theorem box12132_4_gram53_run : box12132_4_gram51_right.bind (run row12132Orientation.signs 6 0x21a5a2535321213032102153) = box12132_4_gram53_run0 :=
  box12132_4_gram53_run0_eq

def box12132_4_gram53 : Tree 12 := .close 6 0x21a5a2535321213032102153
private theorem box12132_4_gram53_checked : box12132_4_gram53.checkToFrom row12132Orientation.signs (fun _ => false) box12132_4_gram51_right = true :=
  Tree.checkToFrom_close_eq box12132_4_gram53_run (by decide +kernel)

def box12132_4_gram51 : Tree 12 := .split 5 0x213032102130321021a5 1 5 (158133567640775) box12132_4_gram52 box12132_4_gram53
private theorem box12132_4_gram51_checked : box12132_4_gram51.checkToFrom row12132Orientation.signs (fun _ => false) box12132_4_gram50_left = true :=
  Tree.checkToFrom_split_eq box12132_4_gram51_run box12132_4_gram51_left_eq box12132_4_gram51_right_eq box12132_4_gram52_checked box12132_4_gram53_checked

private def box12132_4_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_4_gram50_right.bind (run row12132Orientation.signs 16 0x705275917291923192302130321093a721a597a193a1903191a4a19493a191a4))).map Grid.toRows)
private def box12132_4_gram54_run0 : Option (Grid 12) := box12132_4_gram54_run0Rows.map Grid.ofRows
private theorem box12132_4_gram54_run0_eq : (box12132_4_gram50_right.bind (run row12132Orientation.signs 16 0x705275917291923192302130321093a721a597a193a1903191a4a19493a191a4)) = box12132_4_gram54_run0 := by decide +kernel

private theorem box12132_4_gram54_run : box12132_4_gram50_right.bind (run row12132Orientation.signs 16 0x705275917291923192302130321093a721a597a193a1903191a4a19493a191a4) = box12132_4_gram54_run0 :=
  box12132_4_gram54_run0_eq

def box12132_4_gram54 : Tree 12 := .close 16 0x705275917291923192302130321093a721a597a193a1903191a4a19493a191a4
private theorem box12132_4_gram54_checked : box12132_4_gram54.checkToFrom row12132Orientation.signs (fun _ => false) box12132_4_gram50_right = true :=
  Tree.checkToFrom_close_eq box12132_4_gram54_run (by decide +kernel)

def box12132_4_gram50 : Tree 12 := .split 1 0x93a7 1 10 (84267444142883) box12132_4_gram51 box12132_4_gram54
private theorem box12132_4_gram50_checked : box12132_4_gram50.checkToFrom row12132Orientation.signs (fun _ => false) box12132_4_gram44_right = true :=
  Tree.checkToFrom_split_eq box12132_4_gram50_run box12132_4_gram50_left_eq box12132_4_gram50_right_eq box12132_4_gram51_checked box12132_4_gram54_checked

def box12132_4_gram44 : Tree 12 := .split 0 0x0 3 10 (-111770001300544) box12132_4_gram45 box12132_4_gram50
private theorem box12132_4_gram44_checked : box12132_4_gram44.checkToFrom row12132Orientation.signs (fun _ => false) box12132_4_gram20_right = true :=
  Tree.checkToFrom_split_eq box12132_4_gram44_run box12132_4_gram44_left_eq box12132_4_gram44_right_eq box12132_4_gram45_checked box12132_4_gram50_checked

def box12132_4_gram20 : Tree 12 := .split 0 0x0 1 5 (110632072608374) box12132_4_gram21 box12132_4_gram44
private theorem box12132_4_gram20_checked : box12132_4_gram20.checkToFrom row12132Orientation.signs (fun _ => false) box12132_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box12132_4_gram20_run box12132_4_gram20_left_eq box12132_4_gram20_right_eq box12132_4_gram21_checked box12132_4_gram44_checked

def box12132_4_gram0 : Tree 12 := .split 7 0x21303210a194213091a451a4a194 1 5 (15629082543571) box12132_4_gram1 box12132_4_gram20
private theorem box12132_4_gram0_checked : box12132_4_gram0.checkToFrom row12132Orientation.signs (fun _ => false) box12132_4_start = true :=
  Tree.checkToFrom_split_eq box12132_4_gram0_run box12132_4_gram0_left_eq box12132_4_gram0_right_eq box12132_4_gram1_checked box12132_4_gram20_checked

def box12132_4 : CoherenceTree 12 := .box box12132_4_gram0

theorem box12132_4_checked : box12132_4.withAngles row12132Pattern row12132Orientation.signs row12132Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12132Pattern) (s := row12132Orientation.signs) (cuts := row12132Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box12132_4_gram0)
    box12132_4_start_eq box12132_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
