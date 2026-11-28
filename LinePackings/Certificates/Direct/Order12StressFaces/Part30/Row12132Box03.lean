module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12132Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12132Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12132 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12132_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12132Pattern row12132Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box12132_3_start : Option (Grid 12) := box12132_3_startRows.map Grid.ofRows
private theorem box12132_3_start_eq : (some (angleStart row12132Pattern row12132Cuts (204896190859312, 205265626766245))) = box12132_3_start := by decide +kernel

private def box12132_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_3_start.bind (run row12132Orientation.signs 5 0xa1942130321091a4a194))).map Grid.toRows)
private def box12132_3_gram0_run0 : Option (Grid 12) := box12132_3_gram0_run0Rows.map Grid.ofRows
private theorem box12132_3_gram0_run0_eq : (box12132_3_start.bind (run row12132Orientation.signs 5 0xa1942130321091a4a194)) = box12132_3_gram0_run0 := by decide +kernel

private theorem box12132_3_gram0_run : box12132_3_start.bind (run row12132Orientation.signs 5 0xa1942130321091a4a194) = box12132_3_gram0_run0 :=
  box12132_3_gram0_run0_eq

private def box12132_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_3_gram0_run0 0 0 1 5 (14869156684524) false).map Grid.toRows)
private def box12132_3_gram0_left : Option (Grid 12) := box12132_3_gram0_leftRows.map Grid.ofRows
private theorem box12132_3_gram0_left_eq : splitChild? row12132Orientation.signs box12132_3_gram0_run0 0 0 1 5 (14869156684524) false = box12132_3_gram0_left := by decide +kernel

private def box12132_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_3_gram0_run0 0 0 1 5 (14869156684524) true).map Grid.toRows)
private def box12132_3_gram0_right : Option (Grid 12) := box12132_3_gram0_rightRows.map Grid.ofRows
private theorem box12132_3_gram0_right_eq : splitChild? row12132Orientation.signs box12132_3_gram0_run0 0 0 1 5 (14869156684524) true = box12132_3_gram0_right := by decide +kernel

private theorem box12132_3_gram1_run : box12132_3_gram0_left.bind (run row12132Orientation.signs 0 0x0) = box12132_3_gram0_left :=
  run_from_zero row12132Orientation.signs 0 box12132_3_gram0_left

private def box12132_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_3_gram0_left 0 0 1 5 (-80329078356337) false).map Grid.toRows)
private def box12132_3_gram1_left : Option (Grid 12) := box12132_3_gram1_leftRows.map Grid.ofRows
private theorem box12132_3_gram1_left_eq : splitChild? row12132Orientation.signs box12132_3_gram0_left 0 0 1 5 (-80329078356337) false = box12132_3_gram1_left := by decide +kernel

private def box12132_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_3_gram0_left 0 0 1 5 (-80329078356337) true).map Grid.toRows)
private def box12132_3_gram1_right : Option (Grid 12) := box12132_3_gram1_rightRows.map Grid.ofRows
private theorem box12132_3_gram1_right_eq : splitChild? row12132Orientation.signs box12132_3_gram0_left 0 0 1 5 (-80329078356337) true = box12132_3_gram1_right := by decide +kernel

private def box12132_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_3_gram1_left.bind (run row12132Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box12132_3_gram2_run0 : Option (Grid 12) := box12132_3_gram2_run0Rows.map Grid.ofRows
private theorem box12132_3_gram2_run0_eq : (box12132_3_gram1_left.bind (run row12132Orientation.signs 1 0x75a1)) = box12132_3_gram2_run0 := by decide +kernel

private theorem box12132_3_gram2_run : box12132_3_gram1_left.bind (run row12132Orientation.signs 1 0x75a1) = box12132_3_gram2_run0 :=
  box12132_3_gram2_run0_eq

private def box12132_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_3_gram2_run0 0 0 3 10 (-111046945961444) false).map Grid.toRows)
private def box12132_3_gram2_left : Option (Grid 12) := box12132_3_gram2_leftRows.map Grid.ofRows
private theorem box12132_3_gram2_left_eq : splitChild? row12132Orientation.signs box12132_3_gram2_run0 0 0 3 10 (-111046945961444) false = box12132_3_gram2_left := by decide +kernel

private def box12132_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_3_gram2_run0 0 0 3 10 (-111046945961444) true).map Grid.toRows)
private def box12132_3_gram2_right : Option (Grid 12) := box12132_3_gram2_rightRows.map Grid.ofRows
private theorem box12132_3_gram2_right_eq : splitChild? row12132Orientation.signs box12132_3_gram2_run0 0 0 3 10 (-111046945961444) true = box12132_3_gram2_right := by decide +kernel

private theorem box12132_3_gram3_run : box12132_3_gram2_left.bind (run row12132Orientation.signs 0 0x0) = box12132_3_gram2_left :=
  run_from_zero row12132Orientation.signs 0 box12132_3_gram2_left

private def box12132_3_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_3_gram2_left 0 0 1 10 (68039758926577) false).map Grid.toRows)
private def box12132_3_gram3_left : Option (Grid 12) := box12132_3_gram3_leftRows.map Grid.ofRows
private theorem box12132_3_gram3_left_eq : splitChild? row12132Orientation.signs box12132_3_gram2_left 0 0 1 10 (68039758926577) false = box12132_3_gram3_left := by decide +kernel

private def box12132_3_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_3_gram2_left 0 0 1 10 (68039758926577) true).map Grid.toRows)
private def box12132_3_gram3_right : Option (Grid 12) := box12132_3_gram3_rightRows.map Grid.ofRows
private theorem box12132_3_gram3_right_eq : splitChild? row12132Orientation.signs box12132_3_gram2_left 0 0 1 10 (68039758926577) true = box12132_3_gram3_right := by decide +kernel

private def box12132_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_3_gram3_left.bind (run row12132Orientation.signs 4 0x5041403191a443a1))).map Grid.toRows)
private def box12132_3_gram4_run0 : Option (Grid 12) := box12132_3_gram4_run0Rows.map Grid.ofRows
private theorem box12132_3_gram4_run0_eq : (box12132_3_gram3_left.bind (run row12132Orientation.signs 4 0x5041403191a443a1)) = box12132_3_gram4_run0 := by decide +kernel

private theorem box12132_3_gram4_run : box12132_3_gram3_left.bind (run row12132Orientation.signs 4 0x5041403191a443a1) = box12132_3_gram4_run0 :=
  box12132_3_gram4_run0_eq

private def box12132_3_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_3_gram4_run0 0 0 1 5 (-127928195876767) false).map Grid.toRows)
private def box12132_3_gram4_left : Option (Grid 12) := box12132_3_gram4_leftRows.map Grid.ofRows
private theorem box12132_3_gram4_left_eq : splitChild? row12132Orientation.signs box12132_3_gram4_run0 0 0 1 5 (-127928195876767) false = box12132_3_gram4_left := by decide +kernel

private def box12132_3_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_3_gram4_run0 0 0 1 5 (-127928195876767) true).map Grid.toRows)
private def box12132_3_gram4_right : Option (Grid 12) := box12132_3_gram4_rightRows.map Grid.ofRows
private theorem box12132_3_gram4_right_eq : splitChild? row12132Orientation.signs box12132_3_gram4_run0 0 0 1 5 (-127928195876767) true = box12132_3_gram4_right := by decide +kernel

private def box12132_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_3_gram4_left.bind (run row12132Orientation.signs 9 0x951091a79754905440515041752121505410))).map Grid.toRows)
private def box12132_3_gram5_run0 : Option (Grid 12) := box12132_3_gram5_run0Rows.map Grid.ofRows
private theorem box12132_3_gram5_run0_eq : (box12132_3_gram4_left.bind (run row12132Orientation.signs 9 0x951091a79754905440515041752121505410)) = box12132_3_gram5_run0 := by decide +kernel

private theorem box12132_3_gram5_run : box12132_3_gram4_left.bind (run row12132Orientation.signs 9 0x951091a79754905440515041752121505410) = box12132_3_gram5_run0 :=
  box12132_3_gram5_run0_eq

def box12132_3_gram5 : Tree 12 := .close 9 0x951091a79754905440515041752121505410
private theorem box12132_3_gram5_checked : box12132_3_gram5.checkToFrom row12132Orientation.signs (fun _ => false) box12132_3_gram4_left = true :=
  Tree.checkToFrom_close_eq box12132_3_gram5_run (by decide +kernel)

private def box12132_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_3_gram4_right.bind (run row12132Orientation.signs 5 0x71a991a7a19797a19751))).map Grid.toRows)
private def box12132_3_gram6_run0 : Option (Grid 12) := box12132_3_gram6_run0Rows.map Grid.ofRows
private theorem box12132_3_gram6_run0_eq : (box12132_3_gram4_right.bind (run row12132Orientation.signs 5 0x71a991a7a19797a19751)) = box12132_3_gram6_run0 := by decide +kernel

private theorem box12132_3_gram6_run : box12132_3_gram4_right.bind (run row12132Orientation.signs 5 0x71a991a7a19797a19751) = box12132_3_gram6_run0 :=
  box12132_3_gram6_run0_eq

def box12132_3_gram6 : Tree 12 := .close 5 0x71a991a7a19797a19751
private theorem box12132_3_gram6_checked : box12132_3_gram6.checkToFrom row12132Orientation.signs (fun _ => false) box12132_3_gram4_right = true :=
  Tree.checkToFrom_close_eq box12132_3_gram6_run (by decide +kernel)

def box12132_3_gram4 : Tree 12 := .split 4 0x5041403191a443a1 1 5 (-127928195876767) box12132_3_gram5 box12132_3_gram6
private theorem box12132_3_gram4_checked : box12132_3_gram4.checkToFrom row12132Orientation.signs (fun _ => false) box12132_3_gram3_left = true :=
  Tree.checkToFrom_split_eq box12132_3_gram4_run box12132_3_gram4_left_eq box12132_3_gram4_right_eq box12132_3_gram5_checked box12132_3_gram6_checked

private def box12132_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_3_gram3_right.bind (run row12132Orientation.signs 1 0x51a4))).map Grid.toRows)
private def box12132_3_gram7_run0 : Option (Grid 12) := box12132_3_gram7_run0Rows.map Grid.ofRows
private theorem box12132_3_gram7_run0_eq : (box12132_3_gram3_right.bind (run row12132Orientation.signs 1 0x51a4)) = box12132_3_gram7_run0 := by decide +kernel

private theorem box12132_3_gram7_run : box12132_3_gram3_right.bind (run row12132Orientation.signs 1 0x51a4) = box12132_3_gram7_run0 :=
  box12132_3_gram7_run0_eq

def box12132_3_gram7 : Tree 12 := .close 1 0x51a4
private theorem box12132_3_gram7_checked : box12132_3_gram7.checkToFrom row12132Orientation.signs (fun _ => false) box12132_3_gram3_right = true :=
  Tree.checkToFrom_close_eq box12132_3_gram7_run (by decide +kernel)

def box12132_3_gram3 : Tree 12 := .split 0 0x0 1 10 (68039758926577) box12132_3_gram4 box12132_3_gram7
private theorem box12132_3_gram3_checked : box12132_3_gram3.checkToFrom row12132Orientation.signs (fun _ => false) box12132_3_gram2_left = true :=
  Tree.checkToFrom_split_eq box12132_3_gram3_run box12132_3_gram3_left_eq box12132_3_gram3_right_eq box12132_3_gram4_checked box12132_3_gram7_checked

private def box12132_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_3_gram2_right.bind (run row12132Orientation.signs 1 0x4031))).map Grid.toRows)
private def box12132_3_gram8_run0 : Option (Grid 12) := box12132_3_gram8_run0Rows.map Grid.ofRows
private theorem box12132_3_gram8_run0_eq : (box12132_3_gram2_right.bind (run row12132Orientation.signs 1 0x4031)) = box12132_3_gram8_run0 := by decide +kernel

private theorem box12132_3_gram8_run : box12132_3_gram2_right.bind (run row12132Orientation.signs 1 0x4031) = box12132_3_gram8_run0 :=
  box12132_3_gram8_run0_eq

private def box12132_3_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_3_gram8_run0 0 0 1 10 (71152053205138) false).map Grid.toRows)
private def box12132_3_gram8_left : Option (Grid 12) := box12132_3_gram8_leftRows.map Grid.ofRows
private theorem box12132_3_gram8_left_eq : splitChild? row12132Orientation.signs box12132_3_gram8_run0 0 0 1 10 (71152053205138) false = box12132_3_gram8_left := by decide +kernel

private def box12132_3_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_3_gram8_run0 0 0 1 10 (71152053205138) true).map Grid.toRows)
private def box12132_3_gram8_right : Option (Grid 12) := box12132_3_gram8_rightRows.map Grid.ofRows
private theorem box12132_3_gram8_right_eq : splitChild? row12132Orientation.signs box12132_3_gram8_run0 0 0 1 10 (71152053205138) true = box12132_3_gram8_right := by decide +kernel

private def box12132_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_3_gram8_left.bind (run row12132Orientation.signs 1 0x91a4))).map Grid.toRows)
private def box12132_3_gram9_run0 : Option (Grid 12) := box12132_3_gram9_run0Rows.map Grid.ofRows
private theorem box12132_3_gram9_run0_eq : (box12132_3_gram8_left.bind (run row12132Orientation.signs 1 0x91a4)) = box12132_3_gram9_run0 := by decide +kernel

private theorem box12132_3_gram9_run : box12132_3_gram8_left.bind (run row12132Orientation.signs 1 0x91a4) = box12132_3_gram9_run0 :=
  box12132_3_gram9_run0_eq

private def box12132_3_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_3_gram9_run0 0 0 1 5 (-127928195876767) false).map Grid.toRows)
private def box12132_3_gram9_left : Option (Grid 12) := box12132_3_gram9_leftRows.map Grid.ofRows
private theorem box12132_3_gram9_left_eq : splitChild? row12132Orientation.signs box12132_3_gram9_run0 0 0 1 5 (-127928195876767) false = box12132_3_gram9_left := by decide +kernel

private def box12132_3_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_3_gram9_run0 0 0 1 5 (-127928195876767) true).map Grid.toRows)
private def box12132_3_gram9_right : Option (Grid 12) := box12132_3_gram9_rightRows.map Grid.ofRows
private theorem box12132_3_gram9_right_eq : splitChild? row12132Orientation.signs box12132_3_gram9_run0 0 0 1 5 (-127928195876767) true = box12132_3_gram9_right := by decide +kernel

private def box12132_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_3_gram9_left.bind (run row12132Orientation.signs 3 0x403143104051))).map Grid.toRows)
private def box12132_3_gram10_run0 : Option (Grid 12) := box12132_3_gram10_run0Rows.map Grid.ofRows
private theorem box12132_3_gram10_run0_eq : (box12132_3_gram9_left.bind (run row12132Orientation.signs 3 0x403143104051)) = box12132_3_gram10_run0 := by decide +kernel

private theorem box12132_3_gram10_run : box12132_3_gram9_left.bind (run row12132Orientation.signs 3 0x403143104051) = box12132_3_gram10_run0 :=
  box12132_3_gram10_run0_eq

def box12132_3_gram10 : Tree 12 := .close 3 0x403143104051
private theorem box12132_3_gram10_checked : box12132_3_gram10.checkToFrom row12132Orientation.signs (fun _ => false) box12132_3_gram9_left = true :=
  Tree.checkToFrom_close_eq box12132_3_gram10_run (by decide +kernel)

private def box12132_3_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_3_gram9_right.bind (run row12132Orientation.signs 5 0xa94191a7a19797a19751))).map Grid.toRows)
private def box12132_3_gram11_run0 : Option (Grid 12) := box12132_3_gram11_run0Rows.map Grid.ofRows
private theorem box12132_3_gram11_run0_eq : (box12132_3_gram9_right.bind (run row12132Orientation.signs 5 0xa94191a7a19797a19751)) = box12132_3_gram11_run0 := by decide +kernel

private theorem box12132_3_gram11_run : box12132_3_gram9_right.bind (run row12132Orientation.signs 5 0xa94191a7a19797a19751) = box12132_3_gram11_run0 :=
  box12132_3_gram11_run0_eq

def box12132_3_gram11 : Tree 12 := .close 5 0xa94191a7a19797a19751
private theorem box12132_3_gram11_checked : box12132_3_gram11.checkToFrom row12132Orientation.signs (fun _ => false) box12132_3_gram9_right = true :=
  Tree.checkToFrom_close_eq box12132_3_gram11_run (by decide +kernel)

def box12132_3_gram9 : Tree 12 := .split 1 0x91a4 1 5 (-127928195876767) box12132_3_gram10 box12132_3_gram11
private theorem box12132_3_gram9_checked : box12132_3_gram9.checkToFrom row12132Orientation.signs (fun _ => false) box12132_3_gram8_left = true :=
  Tree.checkToFrom_split_eq box12132_3_gram9_run box12132_3_gram9_left_eq box12132_3_gram9_right_eq box12132_3_gram10_checked box12132_3_gram11_checked

private def box12132_3_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_3_gram8_right.bind (run row12132Orientation.signs 1 0x51a4))).map Grid.toRows)
private def box12132_3_gram12_run0 : Option (Grid 12) := box12132_3_gram12_run0Rows.map Grid.ofRows
private theorem box12132_3_gram12_run0_eq : (box12132_3_gram8_right.bind (run row12132Orientation.signs 1 0x51a4)) = box12132_3_gram12_run0 := by decide +kernel

private theorem box12132_3_gram12_run : box12132_3_gram8_right.bind (run row12132Orientation.signs 1 0x51a4) = box12132_3_gram12_run0 :=
  box12132_3_gram12_run0_eq

def box12132_3_gram12 : Tree 12 := .close 1 0x51a4
private theorem box12132_3_gram12_checked : box12132_3_gram12.checkToFrom row12132Orientation.signs (fun _ => false) box12132_3_gram8_right = true :=
  Tree.checkToFrom_close_eq box12132_3_gram12_run (by decide +kernel)

def box12132_3_gram8 : Tree 12 := .split 1 0x4031 1 10 (71152053205138) box12132_3_gram9 box12132_3_gram12
private theorem box12132_3_gram8_checked : box12132_3_gram8.checkToFrom row12132Orientation.signs (fun _ => false) box12132_3_gram2_right = true :=
  Tree.checkToFrom_split_eq box12132_3_gram8_run box12132_3_gram8_left_eq box12132_3_gram8_right_eq box12132_3_gram9_checked box12132_3_gram12_checked

def box12132_3_gram2 : Tree 12 := .split 1 0x75a1 3 10 (-111046945961444) box12132_3_gram3 box12132_3_gram8
private theorem box12132_3_gram2_checked : box12132_3_gram2.checkToFrom row12132Orientation.signs (fun _ => false) box12132_3_gram1_left = true :=
  Tree.checkToFrom_split_eq box12132_3_gram2_run box12132_3_gram2_left_eq box12132_3_gram2_right_eq box12132_3_gram3_checked box12132_3_gram8_checked

private def box12132_3_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_3_gram1_right.bind (run row12132Orientation.signs 4 0x975191a4a1545471))).map Grid.toRows)
private def box12132_3_gram13_run0 : Option (Grid 12) := box12132_3_gram13_run0Rows.map Grid.ofRows
private theorem box12132_3_gram13_run0_eq : (box12132_3_gram1_right.bind (run row12132Orientation.signs 4 0x975191a4a1545471)) = box12132_3_gram13_run0 := by decide +kernel

private theorem box12132_3_gram13_run : box12132_3_gram1_right.bind (run row12132Orientation.signs 4 0x975191a4a1545471) = box12132_3_gram13_run0 :=
  box12132_3_gram13_run0_eq

private def box12132_3_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_3_gram13_run0 0 0 3 10 (-111046945961444) false).map Grid.toRows)
private def box12132_3_gram13_left : Option (Grid 12) := box12132_3_gram13_leftRows.map Grid.ofRows
private theorem box12132_3_gram13_left_eq : splitChild? row12132Orientation.signs box12132_3_gram13_run0 0 0 3 10 (-111046945961444) false = box12132_3_gram13_left := by decide +kernel

private def box12132_3_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_3_gram13_run0 0 0 3 10 (-111046945961444) true).map Grid.toRows)
private def box12132_3_gram13_right : Option (Grid 12) := box12132_3_gram13_rightRows.map Grid.ofRows
private theorem box12132_3_gram13_right_eq : splitChild? row12132Orientation.signs box12132_3_gram13_run0 0 0 3 10 (-111046945961444) true = box12132_3_gram13_right := by decide +kernel

private theorem box12132_3_gram14_run : box12132_3_gram13_left.bind (run row12132Orientation.signs 0 0x0) = box12132_3_gram13_left :=
  run_from_zero row12132Orientation.signs 0 box12132_3_gram13_left

private def box12132_3_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_3_gram13_left 0 0 1 10 (81895707081688) false).map Grid.toRows)
private def box12132_3_gram14_left : Option (Grid 12) := box12132_3_gram14_leftRows.map Grid.ofRows
private theorem box12132_3_gram14_left_eq : splitChild? row12132Orientation.signs box12132_3_gram13_left 0 0 1 10 (81895707081688) false = box12132_3_gram14_left := by decide +kernel

private def box12132_3_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_3_gram13_left 0 0 1 10 (81895707081688) true).map Grid.toRows)
private def box12132_3_gram14_right : Option (Grid 12) := box12132_3_gram14_rightRows.map Grid.ofRows
private theorem box12132_3_gram14_right_eq : splitChild? row12132Orientation.signs box12132_3_gram13_left 0 0 1 10 (81895707081688) true = box12132_3_gram14_right := by decide +kernel

private def box12132_3_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_3_gram14_left.bind (run row12132Orientation.signs 7 0xa19791a4a19497a1974191a791a4))).map Grid.toRows)
private def box12132_3_gram15_run0 : Option (Grid 12) := box12132_3_gram15_run0Rows.map Grid.ofRows
private theorem box12132_3_gram15_run0_eq : (box12132_3_gram14_left.bind (run row12132Orientation.signs 7 0xa19791a4a19497a1974191a791a4)) = box12132_3_gram15_run0 := by decide +kernel

private theorem box12132_3_gram15_run : box12132_3_gram14_left.bind (run row12132Orientation.signs 7 0xa19791a4a19497a1974191a791a4) = box12132_3_gram15_run0 :=
  box12132_3_gram15_run0_eq

def box12132_3_gram15 : Tree 12 := .close 7 0xa19791a4a19497a1974191a791a4
private theorem box12132_3_gram15_checked : box12132_3_gram15.checkToFrom row12132Orientation.signs (fun _ => false) box12132_3_gram14_left = true :=
  Tree.checkToFrom_close_eq box12132_3_gram15_run (by decide +kernel)

private def box12132_3_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_3_gram14_right.bind (run row12132Orientation.signs 13 0x715475a354a17591a391539154719371975193a791a451a4a371))).map Grid.toRows)
private def box12132_3_gram16_run0 : Option (Grid 12) := box12132_3_gram16_run0Rows.map Grid.ofRows
private theorem box12132_3_gram16_run0_eq : (box12132_3_gram14_right.bind (run row12132Orientation.signs 13 0x715475a354a17591a391539154719371975193a791a451a4a371)) = box12132_3_gram16_run0 := by decide +kernel

private theorem box12132_3_gram16_run : box12132_3_gram14_right.bind (run row12132Orientation.signs 13 0x715475a354a17591a391539154719371975193a791a451a4a371) = box12132_3_gram16_run0 :=
  box12132_3_gram16_run0_eq

def box12132_3_gram16 : Tree 12 := .close 13 0x715475a354a17591a391539154719371975193a791a451a4a371
private theorem box12132_3_gram16_checked : box12132_3_gram16.checkToFrom row12132Orientation.signs (fun _ => false) box12132_3_gram14_right = true :=
  Tree.checkToFrom_close_eq box12132_3_gram16_run (by decide +kernel)

def box12132_3_gram14 : Tree 12 := .split 0 0x0 1 10 (81895707081688) box12132_3_gram15 box12132_3_gram16
private theorem box12132_3_gram14_checked : box12132_3_gram14.checkToFrom row12132Orientation.signs (fun _ => false) box12132_3_gram13_left = true :=
  Tree.checkToFrom_split_eq box12132_3_gram14_run box12132_3_gram14_left_eq box12132_3_gram14_right_eq box12132_3_gram15_checked box12132_3_gram16_checked

private theorem box12132_3_gram17_run : box12132_3_gram13_right.bind (run row12132Orientation.signs 0 0x0) = box12132_3_gram13_right :=
  run_from_zero row12132Orientation.signs 0 box12132_3_gram13_right

private def box12132_3_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_3_gram13_right 0 0 1 10 (82364728853502) false).map Grid.toRows)
private def box12132_3_gram17_left : Option (Grid 12) := box12132_3_gram17_leftRows.map Grid.ofRows
private theorem box12132_3_gram17_left_eq : splitChild? row12132Orientation.signs box12132_3_gram13_right 0 0 1 10 (82364728853502) false = box12132_3_gram17_left := by decide +kernel

private def box12132_3_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_3_gram13_right 0 0 1 10 (82364728853502) true).map Grid.toRows)
private def box12132_3_gram17_right : Option (Grid 12) := box12132_3_gram17_rightRows.map Grid.ofRows
private theorem box12132_3_gram17_right_eq : splitChild? row12132Orientation.signs box12132_3_gram13_right 0 0 1 10 (82364728853502) true = box12132_3_gram17_right := by decide +kernel

private def box12132_3_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_3_gram17_left.bind (run row12132Orientation.signs 7 0xa19791a4a19497a1974191a791a4))).map Grid.toRows)
private def box12132_3_gram18_run0 : Option (Grid 12) := box12132_3_gram18_run0Rows.map Grid.ofRows
private theorem box12132_3_gram18_run0_eq : (box12132_3_gram17_left.bind (run row12132Orientation.signs 7 0xa19791a4a19497a1974191a791a4)) = box12132_3_gram18_run0 := by decide +kernel

private theorem box12132_3_gram18_run : box12132_3_gram17_left.bind (run row12132Orientation.signs 7 0xa19791a4a19497a1974191a791a4) = box12132_3_gram18_run0 :=
  box12132_3_gram18_run0_eq

def box12132_3_gram18 : Tree 12 := .close 7 0xa19791a4a19497a1974191a791a4
private theorem box12132_3_gram18_checked : box12132_3_gram18.checkToFrom row12132Orientation.signs (fun _ => false) box12132_3_gram17_left = true :=
  Tree.checkToFrom_close_eq box12132_3_gram18_run (by decide +kernel)

private def box12132_3_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_3_gram17_right.bind (run row12132Orientation.signs 4 0xa15454a1547151a4))).map Grid.toRows)
private def box12132_3_gram19_run0 : Option (Grid 12) := box12132_3_gram19_run0Rows.map Grid.ofRows
private theorem box12132_3_gram19_run0_eq : (box12132_3_gram17_right.bind (run row12132Orientation.signs 4 0xa15454a1547151a4)) = box12132_3_gram19_run0 := by decide +kernel

private theorem box12132_3_gram19_run : box12132_3_gram17_right.bind (run row12132Orientation.signs 4 0xa15454a1547151a4) = box12132_3_gram19_run0 :=
  box12132_3_gram19_run0_eq

def box12132_3_gram19 : Tree 12 := .close 4 0xa15454a1547151a4
private theorem box12132_3_gram19_checked : box12132_3_gram19.checkToFrom row12132Orientation.signs (fun _ => false) box12132_3_gram17_right = true :=
  Tree.checkToFrom_close_eq box12132_3_gram19_run (by decide +kernel)

def box12132_3_gram17 : Tree 12 := .split 0 0x0 1 10 (82364728853502) box12132_3_gram18 box12132_3_gram19
private theorem box12132_3_gram17_checked : box12132_3_gram17.checkToFrom row12132Orientation.signs (fun _ => false) box12132_3_gram13_right = true :=
  Tree.checkToFrom_split_eq box12132_3_gram17_run box12132_3_gram17_left_eq box12132_3_gram17_right_eq box12132_3_gram18_checked box12132_3_gram19_checked

def box12132_3_gram13 : Tree 12 := .split 4 0x975191a4a1545471 3 10 (-111046945961444) box12132_3_gram14 box12132_3_gram17
private theorem box12132_3_gram13_checked : box12132_3_gram13.checkToFrom row12132Orientation.signs (fun _ => false) box12132_3_gram1_right = true :=
  Tree.checkToFrom_split_eq box12132_3_gram13_run box12132_3_gram13_left_eq box12132_3_gram13_right_eq box12132_3_gram14_checked box12132_3_gram17_checked

def box12132_3_gram1 : Tree 12 := .split 0 0x0 1 5 (-80329078356337) box12132_3_gram2 box12132_3_gram13
private theorem box12132_3_gram1_checked : box12132_3_gram1.checkToFrom row12132Orientation.signs (fun _ => false) box12132_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box12132_3_gram1_run box12132_3_gram1_left_eq box12132_3_gram1_right_eq box12132_3_gram2_checked box12132_3_gram13_checked

private theorem box12132_3_gram20_run : box12132_3_gram0_right.bind (run row12132Orientation.signs 0 0x0) = box12132_3_gram0_right :=
  run_from_zero row12132Orientation.signs 0 box12132_3_gram0_right

private def box12132_3_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_3_gram0_right 0 0 1 5 (110067391725384) false).map Grid.toRows)
private def box12132_3_gram20_left : Option (Grid 12) := box12132_3_gram20_leftRows.map Grid.ofRows
private theorem box12132_3_gram20_left_eq : splitChild? row12132Orientation.signs box12132_3_gram0_right 0 0 1 5 (110067391725384) false = box12132_3_gram20_left := by decide +kernel

private def box12132_3_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_3_gram0_right 0 0 1 5 (110067391725384) true).map Grid.toRows)
private def box12132_3_gram20_right : Option (Grid 12) := box12132_3_gram20_rightRows.map Grid.ofRows
private theorem box12132_3_gram20_right_eq : splitChild? row12132Orientation.signs box12132_3_gram0_right 0 0 1 5 (110067391725384) true = box12132_3_gram20_right := by decide +kernel

private theorem box12132_3_gram21_run : box12132_3_gram20_left.bind (run row12132Orientation.signs 0 0x0) = box12132_3_gram20_left :=
  run_from_zero row12132Orientation.signs 0 box12132_3_gram20_left

private def box12132_3_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_3_gram20_left 0 0 3 10 (-111046945961444) false).map Grid.toRows)
private def box12132_3_gram21_left : Option (Grid 12) := box12132_3_gram21_leftRows.map Grid.ofRows
private theorem box12132_3_gram21_left_eq : splitChild? row12132Orientation.signs box12132_3_gram20_left 0 0 3 10 (-111046945961444) false = box12132_3_gram21_left := by decide +kernel

private def box12132_3_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_3_gram20_left 0 0 3 10 (-111046945961444) true).map Grid.toRows)
private def box12132_3_gram21_right : Option (Grid 12) := box12132_3_gram21_rightRows.map Grid.ofRows
private theorem box12132_3_gram21_right_eq : splitChild? row12132Orientation.signs box12132_3_gram20_left 0 0 3 10 (-111046945961444) true = box12132_3_gram21_right := by decide +kernel

private theorem box12132_3_gram22_run : box12132_3_gram21_left.bind (run row12132Orientation.signs 0 0x0) = box12132_3_gram21_left :=
  run_from_zero row12132Orientation.signs 0 box12132_3_gram21_left

private def box12132_3_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_3_gram21_left 0 0 1 10 (81895707081688) false).map Grid.toRows)
private def box12132_3_gram22_left : Option (Grid 12) := box12132_3_gram22_leftRows.map Grid.ofRows
private theorem box12132_3_gram22_left_eq : splitChild? row12132Orientation.signs box12132_3_gram21_left 0 0 1 10 (81895707081688) false = box12132_3_gram22_left := by decide +kernel

private def box12132_3_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_3_gram21_left 0 0 1 10 (81895707081688) true).map Grid.toRows)
private def box12132_3_gram22_right : Option (Grid 12) := box12132_3_gram22_rightRows.map Grid.ofRows
private theorem box12132_3_gram22_right_eq : splitChild? row12132Orientation.signs box12132_3_gram21_left 0 0 1 10 (81895707081688) true = box12132_3_gram22_right := by decide +kernel

private def box12132_3_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_3_gram22_left.bind (run row12132Orientation.signs 1 0x91a4))).map Grid.toRows)
private def box12132_3_gram23_run0 : Option (Grid 12) := box12132_3_gram23_run0Rows.map Grid.ofRows
private theorem box12132_3_gram23_run0_eq : (box12132_3_gram22_left.bind (run row12132Orientation.signs 1 0x91a4)) = box12132_3_gram23_run0 := by decide +kernel

private theorem box12132_3_gram23_run : box12132_3_gram22_left.bind (run row12132Orientation.signs 1 0x91a4) = box12132_3_gram23_run0 :=
  box12132_3_gram23_run0_eq

private def box12132_3_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_3_gram23_run0 0 0 1 5 (62468274204954) false).map Grid.toRows)
private def box12132_3_gram23_left : Option (Grid 12) := box12132_3_gram23_leftRows.map Grid.ofRows
private theorem box12132_3_gram23_left_eq : splitChild? row12132Orientation.signs box12132_3_gram23_run0 0 0 1 5 (62468274204954) false = box12132_3_gram23_left := by decide +kernel

private def box12132_3_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_3_gram23_run0 0 0 1 5 (62468274204954) true).map Grid.toRows)
private def box12132_3_gram23_right : Option (Grid 12) := box12132_3_gram23_rightRows.map Grid.ofRows
private theorem box12132_3_gram23_right_eq : splitChild? row12132Orientation.signs box12132_3_gram23_run0 0 0 1 5 (62468274204954) true = box12132_3_gram23_right := by decide +kernel

private def box12132_3_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_3_gram23_left.bind (run row12132Orientation.signs 7 0xa941a1759175517475a154a17591))).map Grid.toRows)
private def box12132_3_gram24_run0 : Option (Grid 12) := box12132_3_gram24_run0Rows.map Grid.ofRows
private theorem box12132_3_gram24_run0_eq : (box12132_3_gram23_left.bind (run row12132Orientation.signs 7 0xa941a1759175517475a154a17591)) = box12132_3_gram24_run0 := by decide +kernel

private theorem box12132_3_gram24_run : box12132_3_gram23_left.bind (run row12132Orientation.signs 7 0xa941a1759175517475a154a17591) = box12132_3_gram24_run0 :=
  box12132_3_gram24_run0_eq

def box12132_3_gram24 : Tree 12 := .close 7 0xa941a1759175517475a154a17591
private theorem box12132_3_gram24_checked : box12132_3_gram24.checkToFrom row12132Orientation.signs (fun _ => false) box12132_3_gram23_left = true :=
  Tree.checkToFrom_close_eq box12132_3_gram24_run (by decide +kernel)

private def box12132_3_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_3_gram23_right.bind (run row12132Orientation.signs 32 0x523153212130321053a751a771a52153753175212130321053a751a7215372a1a25175412130321053a751a7215354a175412130321053a751a7215354a1754153a751a754a1754151a754a1754151a7754154a1))).map Grid.toRows)
private def box12132_3_gram25_run0 : Option (Grid 12) := box12132_3_gram25_run0Rows.map Grid.ofRows
private theorem box12132_3_gram25_run0_eq : (box12132_3_gram23_right.bind (run row12132Orientation.signs 32 0x523153212130321053a751a771a52153753175212130321053a751a7215372a1a25175412130321053a751a7215354a175412130321053a751a7215354a1754153a751a754a1754151a754a1754151a7754154a1)) = box12132_3_gram25_run0 := by decide +kernel

private def box12132_3_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_3_gram25_run0.bind (run row12132Orientation.signs 10 0x523153212130321053a751a771a5215375317521))).map Grid.toRows)
private def box12132_3_gram25_run32 : Option (Grid 12) := box12132_3_gram25_run32Rows.map Grid.ofRows
private theorem box12132_3_gram25_run32_eq : (box12132_3_gram25_run0.bind (run row12132Orientation.signs 10 0x523153212130321053a751a771a5215375317521)) = box12132_3_gram25_run32 := by decide +kernel

private theorem box12132_3_gram25_run : box12132_3_gram23_right.bind (run row12132Orientation.signs 42 0x523153212130321053a751a771a52153753175212130321053a751a7215372a1a25175412130321053a751a7215354a175412130321053a751a7215354a1754153a751a754a1754151a754a1754151a7754154a1) = box12132_3_gram25_run32 :=
  run_from_eq row12132Orientation.signs 32 10 0x523153212130321053a751a771a52153753175212130321053a751a7215372a1a25175412130321053a751a7215354a175412130321053a751a7215354a1754153a751a754a1754151a754a1754151a7754154a1 box12132_3_gram25_run0_eq (box12132_3_gram25_run32_eq)

def box12132_3_gram25 : Tree 12 := .close 42 0x523153212130321053a751a771a52153753175212130321053a751a7215372a1a25175412130321053a751a7215354a175412130321053a751a7215354a1754153a751a754a1754151a754a1754151a7754154a1
private theorem box12132_3_gram25_checked : box12132_3_gram25.checkToFrom row12132Orientation.signs (fun _ => false) box12132_3_gram23_right = true :=
  Tree.checkToFrom_close_eq box12132_3_gram25_run (by decide +kernel)

def box12132_3_gram23 : Tree 12 := .split 1 0x91a4 1 5 (62468274204954) box12132_3_gram24 box12132_3_gram25
private theorem box12132_3_gram23_checked : box12132_3_gram23.checkToFrom row12132Orientation.signs (fun _ => false) box12132_3_gram22_left = true :=
  Tree.checkToFrom_split_eq box12132_3_gram23_run box12132_3_gram23_left_eq box12132_3_gram23_right_eq box12132_3_gram24_checked box12132_3_gram25_checked

private def box12132_3_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_3_gram22_right.bind (run row12132Orientation.signs 9 0x735275a1759153a791a4a1947591a37191a4))).map Grid.toRows)
private def box12132_3_gram26_run0 : Option (Grid 12) := box12132_3_gram26_run0Rows.map Grid.ofRows
private theorem box12132_3_gram26_run0_eq : (box12132_3_gram22_right.bind (run row12132Orientation.signs 9 0x735275a1759153a791a4a1947591a37191a4)) = box12132_3_gram26_run0 := by decide +kernel

private theorem box12132_3_gram26_run : box12132_3_gram22_right.bind (run row12132Orientation.signs 9 0x735275a1759153a791a4a1947591a37191a4) = box12132_3_gram26_run0 :=
  box12132_3_gram26_run0_eq

def box12132_3_gram26 : Tree 12 := .close 9 0x735275a1759153a791a4a1947591a37191a4
private theorem box12132_3_gram26_checked : box12132_3_gram26.checkToFrom row12132Orientation.signs (fun _ => false) box12132_3_gram22_right = true :=
  Tree.checkToFrom_close_eq box12132_3_gram26_run (by decide +kernel)

def box12132_3_gram22 : Tree 12 := .split 0 0x0 1 10 (81895707081688) box12132_3_gram23 box12132_3_gram26
private theorem box12132_3_gram22_checked : box12132_3_gram22.checkToFrom row12132Orientation.signs (fun _ => false) box12132_3_gram21_left = true :=
  Tree.checkToFrom_split_eq box12132_3_gram22_run box12132_3_gram22_left_eq box12132_3_gram22_right_eq box12132_3_gram23_checked box12132_3_gram26_checked

private theorem box12132_3_gram27_run : box12132_3_gram21_right.bind (run row12132Orientation.signs 0 0x0) = box12132_3_gram21_right :=
  run_from_zero row12132Orientation.signs 0 box12132_3_gram21_right

private def box12132_3_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_3_gram21_right 0 0 1 10 (83458714825123) false).map Grid.toRows)
private def box12132_3_gram27_left : Option (Grid 12) := box12132_3_gram27_leftRows.map Grid.ofRows
private theorem box12132_3_gram27_left_eq : splitChild? row12132Orientation.signs box12132_3_gram21_right 0 0 1 10 (83458714825123) false = box12132_3_gram27_left := by decide +kernel

private def box12132_3_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_3_gram21_right 0 0 1 10 (83458714825123) true).map Grid.toRows)
private def box12132_3_gram27_right : Option (Grid 12) := box12132_3_gram27_rightRows.map Grid.ofRows
private theorem box12132_3_gram27_right_eq : splitChild? row12132Orientation.signs box12132_3_gram21_right 0 0 1 10 (83458714825123) true = box12132_3_gram27_right := by decide +kernel

private def box12132_3_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_3_gram27_left.bind (run row12132Orientation.signs 1 0x91a4))).map Grid.toRows)
private def box12132_3_gram28_run0 : Option (Grid 12) := box12132_3_gram28_run0Rows.map Grid.ofRows
private theorem box12132_3_gram28_run0_eq : (box12132_3_gram27_left.bind (run row12132Orientation.signs 1 0x91a4)) = box12132_3_gram28_run0 := by decide +kernel

private theorem box12132_3_gram28_run : box12132_3_gram27_left.bind (run row12132Orientation.signs 1 0x91a4) = box12132_3_gram28_run0 :=
  box12132_3_gram28_run0_eq

private def box12132_3_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_3_gram28_run0 0 0 1 5 (62468274204954) false).map Grid.toRows)
private def box12132_3_gram28_left : Option (Grid 12) := box12132_3_gram28_leftRows.map Grid.ofRows
private theorem box12132_3_gram28_left_eq : splitChild? row12132Orientation.signs box12132_3_gram28_run0 0 0 1 5 (62468274204954) false = box12132_3_gram28_left := by decide +kernel

private def box12132_3_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_3_gram28_run0 0 0 1 5 (62468274204954) true).map Grid.toRows)
private def box12132_3_gram28_right : Option (Grid 12) := box12132_3_gram28_rightRows.map Grid.ofRows
private theorem box12132_3_gram28_right_eq : splitChild? row12132Orientation.signs box12132_3_gram28_run0 0 0 1 5 (62468274204954) true = box12132_3_gram28_right := by decide +kernel

private def box12132_3_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_3_gram28_left.bind (run row12132Orientation.signs 12 0x71a4a1947491975171a9a1759175517475a154a175919751))).map Grid.toRows)
private def box12132_3_gram29_run0 : Option (Grid 12) := box12132_3_gram29_run0Rows.map Grid.ofRows
private theorem box12132_3_gram29_run0_eq : (box12132_3_gram28_left.bind (run row12132Orientation.signs 12 0x71a4a1947491975171a9a1759175517475a154a175919751)) = box12132_3_gram29_run0 := by decide +kernel

private theorem box12132_3_gram29_run : box12132_3_gram28_left.bind (run row12132Orientation.signs 12 0x71a4a1947491975171a9a1759175517475a154a175919751) = box12132_3_gram29_run0 :=
  box12132_3_gram29_run0_eq

def box12132_3_gram29 : Tree 12 := .close 12 0x71a4a1947491975171a9a1759175517475a154a175919751
private theorem box12132_3_gram29_checked : box12132_3_gram29.checkToFrom row12132Orientation.signs (fun _ => false) box12132_3_gram28_left = true :=
  Tree.checkToFrom_close_eq box12132_3_gram29_run (by decide +kernel)

private theorem box12132_3_gram30_run : box12132_3_gram28_right.bind (run row12132Orientation.signs 0 0x0) = box12132_3_gram28_right :=
  run_from_zero row12132Orientation.signs 0 box12132_3_gram28_right

private def box12132_3_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_3_gram28_right 0 0 3 10 (-63937605559043) false).map Grid.toRows)
private def box12132_3_gram30_left : Option (Grid 12) := box12132_3_gram30_leftRows.map Grid.ofRows
private theorem box12132_3_gram30_left_eq : splitChild? row12132Orientation.signs box12132_3_gram28_right 0 0 3 10 (-63937605559043) false = box12132_3_gram30_left := by decide +kernel

private def box12132_3_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_3_gram28_right 0 0 3 10 (-63937605559043) true).map Grid.toRows)
private def box12132_3_gram30_right : Option (Grid 12) := box12132_3_gram30_rightRows.map Grid.ofRows
private theorem box12132_3_gram30_right_eq : splitChild? row12132Orientation.signs box12132_3_gram28_right 0 0 3 10 (-63937605559043) true = box12132_3_gram30_right := by decide +kernel

private theorem box12132_3_gram31_run : box12132_3_gram30_left.bind (run row12132Orientation.signs 0 0x0) = box12132_3_gram30_left :=
  run_from_zero row12132Orientation.signs 0 box12132_3_gram30_left

private def box12132_3_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_3_gram30_left 0 0 1 10 (50143489990882) false).map Grid.toRows)
private def box12132_3_gram31_left : Option (Grid 12) := box12132_3_gram31_leftRows.map Grid.ofRows
private theorem box12132_3_gram31_left_eq : splitChild? row12132Orientation.signs box12132_3_gram30_left 0 0 1 10 (50143489990882) false = box12132_3_gram31_left := by decide +kernel

private def box12132_3_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_3_gram30_left 0 0 1 10 (50143489990882) true).map Grid.toRows)
private def box12132_3_gram31_right : Option (Grid 12) := box12132_3_gram31_rightRows.map Grid.ofRows
private theorem box12132_3_gram31_right_eq : splitChild? row12132Orientation.signs box12132_3_gram30_left 0 0 1 10 (50143489990882) true = box12132_3_gram31_right := by decide +kernel

private def box12132_3_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_3_gram31_left.bind (run row12132Orientation.signs 6 0xa251a2312130321021a5a251))).map Grid.toRows)
private def box12132_3_gram32_run0 : Option (Grid 12) := box12132_3_gram32_run0Rows.map Grid.ofRows
private theorem box12132_3_gram32_run0_eq : (box12132_3_gram31_left.bind (run row12132Orientation.signs 6 0xa251a2312130321021a5a251)) = box12132_3_gram32_run0 := by decide +kernel

private theorem box12132_3_gram32_run : box12132_3_gram31_left.bind (run row12132Orientation.signs 6 0xa251a2312130321021a5a251) = box12132_3_gram32_run0 :=
  box12132_3_gram32_run0_eq

def box12132_3_gram32 : Tree 12 := .close 6 0xa251a2312130321021a5a251
private theorem box12132_3_gram32_checked : box12132_3_gram32.checkToFrom row12132Orientation.signs (fun _ => false) box12132_3_gram31_left = true :=
  Tree.checkToFrom_close_eq box12132_3_gram32_run (by decide +kernel)

private def box12132_3_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_3_gram31_right.bind (run row12132Orientation.signs 3 0x97a1975191a4))).map Grid.toRows)
private def box12132_3_gram33_run0 : Option (Grid 12) := box12132_3_gram33_run0Rows.map Grid.ofRows
private theorem box12132_3_gram33_run0_eq : (box12132_3_gram31_right.bind (run row12132Orientation.signs 3 0x97a1975191a4)) = box12132_3_gram33_run0 := by decide +kernel

private theorem box12132_3_gram33_run : box12132_3_gram31_right.bind (run row12132Orientation.signs 3 0x97a1975191a4) = box12132_3_gram33_run0 :=
  box12132_3_gram33_run0_eq

def box12132_3_gram33 : Tree 12 := .close 3 0x97a1975191a4
private theorem box12132_3_gram33_checked : box12132_3_gram33.checkToFrom row12132Orientation.signs (fun _ => false) box12132_3_gram31_right = true :=
  Tree.checkToFrom_close_eq box12132_3_gram33_run (by decide +kernel)

def box12132_3_gram31 : Tree 12 := .split 0 0x0 1 10 (50143489990882) box12132_3_gram32 box12132_3_gram33
private theorem box12132_3_gram31_checked : box12132_3_gram31.checkToFrom row12132Orientation.signs (fun _ => false) box12132_3_gram30_left = true :=
  Tree.checkToFrom_split_eq box12132_3_gram31_run box12132_3_gram31_left_eq box12132_3_gram31_right_eq box12132_3_gram32_checked box12132_3_gram33_checked

private theorem box12132_3_gram34_run : box12132_3_gram30_right.bind (run row12132Orientation.signs 0 0x0) = box12132_3_gram30_right :=
  run_from_zero row12132Orientation.signs 0 box12132_3_gram30_right

private def box12132_3_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_3_gram30_right 0 0 1 10 (50143489990882) false).map Grid.toRows)
private def box12132_3_gram34_left : Option (Grid 12) := box12132_3_gram34_leftRows.map Grid.ofRows
private theorem box12132_3_gram34_left_eq : splitChild? row12132Orientation.signs box12132_3_gram30_right 0 0 1 10 (50143489990882) false = box12132_3_gram34_left := by decide +kernel

private def box12132_3_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_3_gram30_right 0 0 1 10 (50143489990882) true).map Grid.toRows)
private def box12132_3_gram34_right : Option (Grid 12) := box12132_3_gram34_rightRows.map Grid.ofRows
private theorem box12132_3_gram34_right_eq : splitChild? row12132Orientation.signs box12132_3_gram30_right 0 0 1 10 (50143489990882) true = box12132_3_gram34_right := by decide +kernel

private def box12132_3_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_3_gram34_left.bind (run row12132Orientation.signs 4 0x321021a532a1a251))).map Grid.toRows)
private def box12132_3_gram35_run0 : Option (Grid 12) := box12132_3_gram35_run0Rows.map Grid.ofRows
private theorem box12132_3_gram35_run0_eq : (box12132_3_gram34_left.bind (run row12132Orientation.signs 4 0x321021a532a1a251)) = box12132_3_gram35_run0 := by decide +kernel

private theorem box12132_3_gram35_run : box12132_3_gram34_left.bind (run row12132Orientation.signs 4 0x321021a532a1a251) = box12132_3_gram35_run0 :=
  box12132_3_gram35_run0_eq

def box12132_3_gram35 : Tree 12 := .close 4 0x321021a532a1a251
private theorem box12132_3_gram35_checked : box12132_3_gram35.checkToFrom row12132Orientation.signs (fun _ => false) box12132_3_gram34_left = true :=
  Tree.checkToFrom_close_eq box12132_3_gram35_run (by decide +kernel)

private def box12132_3_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_3_gram34_right.bind (run row12132Orientation.signs 3 0x97a1975191a4))).map Grid.toRows)
private def box12132_3_gram36_run0 : Option (Grid 12) := box12132_3_gram36_run0Rows.map Grid.ofRows
private theorem box12132_3_gram36_run0_eq : (box12132_3_gram34_right.bind (run row12132Orientation.signs 3 0x97a1975191a4)) = box12132_3_gram36_run0 := by decide +kernel

private theorem box12132_3_gram36_run : box12132_3_gram34_right.bind (run row12132Orientation.signs 3 0x97a1975191a4) = box12132_3_gram36_run0 :=
  box12132_3_gram36_run0_eq

def box12132_3_gram36 : Tree 12 := .close 3 0x97a1975191a4
private theorem box12132_3_gram36_checked : box12132_3_gram36.checkToFrom row12132Orientation.signs (fun _ => false) box12132_3_gram34_right = true :=
  Tree.checkToFrom_close_eq box12132_3_gram36_run (by decide +kernel)

def box12132_3_gram34 : Tree 12 := .split 0 0x0 1 10 (50143489990882) box12132_3_gram35 box12132_3_gram36
private theorem box12132_3_gram34_checked : box12132_3_gram34.checkToFrom row12132Orientation.signs (fun _ => false) box12132_3_gram30_right = true :=
  Tree.checkToFrom_split_eq box12132_3_gram34_run box12132_3_gram34_left_eq box12132_3_gram34_right_eq box12132_3_gram35_checked box12132_3_gram36_checked

def box12132_3_gram30 : Tree 12 := .split 0 0x0 3 10 (-63937605559043) box12132_3_gram31 box12132_3_gram34
private theorem box12132_3_gram30_checked : box12132_3_gram30.checkToFrom row12132Orientation.signs (fun _ => false) box12132_3_gram28_right = true :=
  Tree.checkToFrom_split_eq box12132_3_gram30_run box12132_3_gram30_left_eq box12132_3_gram30_right_eq box12132_3_gram31_checked box12132_3_gram34_checked

def box12132_3_gram28 : Tree 12 := .split 1 0x91a4 1 5 (62468274204954) box12132_3_gram29 box12132_3_gram30
private theorem box12132_3_gram28_checked : box12132_3_gram28.checkToFrom row12132Orientation.signs (fun _ => false) box12132_3_gram27_left = true :=
  Tree.checkToFrom_split_eq box12132_3_gram28_run box12132_3_gram28_left_eq box12132_3_gram28_right_eq box12132_3_gram29_checked box12132_3_gram30_checked

private def box12132_3_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_3_gram27_right.bind (run row12132Orientation.signs 15 0x3120219772a57195927591a4a19497a175a17591975191a4a194759191a4))).map Grid.toRows)
private def box12132_3_gram37_run0 : Option (Grid 12) := box12132_3_gram37_run0Rows.map Grid.ofRows
private theorem box12132_3_gram37_run0_eq : (box12132_3_gram27_right.bind (run row12132Orientation.signs 15 0x3120219772a57195927591a4a19497a175a17591975191a4a194759191a4)) = box12132_3_gram37_run0 := by decide +kernel

private theorem box12132_3_gram37_run : box12132_3_gram27_right.bind (run row12132Orientation.signs 15 0x3120219772a57195927591a4a19497a175a17591975191a4a194759191a4) = box12132_3_gram37_run0 :=
  box12132_3_gram37_run0_eq

def box12132_3_gram37 : Tree 12 := .close 15 0x3120219772a57195927591a4a19497a175a17591975191a4a194759191a4
private theorem box12132_3_gram37_checked : box12132_3_gram37.checkToFrom row12132Orientation.signs (fun _ => false) box12132_3_gram27_right = true :=
  Tree.checkToFrom_close_eq box12132_3_gram37_run (by decide +kernel)

def box12132_3_gram27 : Tree 12 := .split 0 0x0 1 10 (83458714825123) box12132_3_gram28 box12132_3_gram37
private theorem box12132_3_gram27_checked : box12132_3_gram27.checkToFrom row12132Orientation.signs (fun _ => false) box12132_3_gram21_right = true :=
  Tree.checkToFrom_split_eq box12132_3_gram27_run box12132_3_gram27_left_eq box12132_3_gram27_right_eq box12132_3_gram28_checked box12132_3_gram37_checked

def box12132_3_gram21 : Tree 12 := .split 0 0x0 3 10 (-111046945961444) box12132_3_gram22 box12132_3_gram27
private theorem box12132_3_gram21_checked : box12132_3_gram21.checkToFrom row12132Orientation.signs (fun _ => false) box12132_3_gram20_left = true :=
  Tree.checkToFrom_split_eq box12132_3_gram21_run box12132_3_gram21_left_eq box12132_3_gram21_right_eq box12132_3_gram22_checked box12132_3_gram27_checked

private theorem box12132_3_gram38_run : box12132_3_gram20_right.bind (run row12132Orientation.signs 0 0x0) = box12132_3_gram20_right :=
  run_from_zero row12132Orientation.signs 0 box12132_3_gram20_right

private def box12132_3_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_3_gram20_right 0 0 3 10 (-111046945961444) false).map Grid.toRows)
private def box12132_3_gram38_left : Option (Grid 12) := box12132_3_gram38_leftRows.map Grid.ofRows
private theorem box12132_3_gram38_left_eq : splitChild? row12132Orientation.signs box12132_3_gram20_right 0 0 3 10 (-111046945961444) false = box12132_3_gram38_left := by decide +kernel

private def box12132_3_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_3_gram20_right 0 0 3 10 (-111046945961444) true).map Grid.toRows)
private def box12132_3_gram38_right : Option (Grid 12) := box12132_3_gram38_rightRows.map Grid.ofRows
private theorem box12132_3_gram38_right_eq : splitChild? row12132Orientation.signs box12132_3_gram20_right 0 0 3 10 (-111046945961444) true = box12132_3_gram38_right := by decide +kernel

private theorem box12132_3_gram39_run : box12132_3_gram38_left.bind (run row12132Orientation.signs 0 0x0) = box12132_3_gram38_left :=
  run_from_zero row12132Orientation.signs 0 box12132_3_gram38_left

private def box12132_3_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_3_gram38_left 0 0 1 10 (81895707081688) false).map Grid.toRows)
private def box12132_3_gram39_left : Option (Grid 12) := box12132_3_gram39_leftRows.map Grid.ofRows
private theorem box12132_3_gram39_left_eq : splitChild? row12132Orientation.signs box12132_3_gram38_left 0 0 1 10 (81895707081688) false = box12132_3_gram39_left := by decide +kernel

private def box12132_3_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_3_gram38_left 0 0 1 10 (81895707081688) true).map Grid.toRows)
private def box12132_3_gram39_right : Option (Grid 12) := box12132_3_gram39_rightRows.map Grid.ofRows
private theorem box12132_3_gram39_right_eq : splitChild? row12132Orientation.signs box12132_3_gram38_left 0 0 1 10 (81895707081688) true = box12132_3_gram39_right := by decide +kernel

private def box12132_3_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_3_gram39_left.bind (run row12132Orientation.signs 5 0x213032102130321021a5))).map Grid.toRows)
private def box12132_3_gram40_run0 : Option (Grid 12) := box12132_3_gram40_run0Rows.map Grid.ofRows
private theorem box12132_3_gram40_run0_eq : (box12132_3_gram39_left.bind (run row12132Orientation.signs 5 0x213032102130321021a5)) = box12132_3_gram40_run0 := by decide +kernel

private theorem box12132_3_gram40_run : box12132_3_gram39_left.bind (run row12132Orientation.signs 5 0x213032102130321021a5) = box12132_3_gram40_run0 :=
  box12132_3_gram40_run0_eq

private def box12132_3_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_3_gram40_run0 0 0 1 5 (157666509245814) false).map Grid.toRows)
private def box12132_3_gram40_left : Option (Grid 12) := box12132_3_gram40_leftRows.map Grid.ofRows
private theorem box12132_3_gram40_left_eq : splitChild? row12132Orientation.signs box12132_3_gram40_run0 0 0 1 5 (157666509245814) false = box12132_3_gram40_left := by decide +kernel

private def box12132_3_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_3_gram40_run0 0 0 1 5 (157666509245814) true).map Grid.toRows)
private def box12132_3_gram40_right : Option (Grid 12) := box12132_3_gram40_rightRows.map Grid.ofRows
private theorem box12132_3_gram40_right_eq : splitChild? row12132Orientation.signs box12132_3_gram40_run0 0 0 1 5 (157666509245814) true = box12132_3_gram40_right := by decide +kernel

private def box12132_3_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_3_gram40_left.bind (run row12132Orientation.signs 27 0x714374a243a271924372713297a172a142a192714271a2519251425172312130321092a521a591a4a15272a1a2512130321021a5a251))).map Grid.toRows)
private def box12132_3_gram41_run0 : Option (Grid 12) := box12132_3_gram41_run0Rows.map Grid.ofRows
private theorem box12132_3_gram41_run0_eq : (box12132_3_gram40_left.bind (run row12132Orientation.signs 27 0x714374a243a271924372713297a172a142a192714271a2519251425172312130321092a521a591a4a15272a1a2512130321021a5a251)) = box12132_3_gram41_run0 := by decide +kernel

private theorem box12132_3_gram41_run : box12132_3_gram40_left.bind (run row12132Orientation.signs 27 0x714374a243a271924372713297a172a142a192714271a2519251425172312130321092a521a591a4a15272a1a2512130321021a5a251) = box12132_3_gram41_run0 :=
  box12132_3_gram41_run0_eq

def box12132_3_gram41 : Tree 12 := .close 27 0x714374a243a271924372713297a172a142a192714271a2519251425172312130321092a521a591a4a15272a1a2512130321021a5a251
private theorem box12132_3_gram41_checked : box12132_3_gram41.checkToFrom row12132Orientation.signs (fun _ => false) box12132_3_gram40_left = true :=
  Tree.checkToFrom_close_eq box12132_3_gram41_run (by decide +kernel)

private def box12132_3_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_3_gram40_right.bind (run row12132Orientation.signs 6 0x32512130321053a721537531))).map Grid.toRows)
private def box12132_3_gram42_run0 : Option (Grid 12) := box12132_3_gram42_run0Rows.map Grid.ofRows
private theorem box12132_3_gram42_run0_eq : (box12132_3_gram40_right.bind (run row12132Orientation.signs 6 0x32512130321053a721537531)) = box12132_3_gram42_run0 := by decide +kernel

private theorem box12132_3_gram42_run : box12132_3_gram40_right.bind (run row12132Orientation.signs 6 0x32512130321053a721537531) = box12132_3_gram42_run0 :=
  box12132_3_gram42_run0_eq

def box12132_3_gram42 : Tree 12 := .close 6 0x32512130321053a721537531
private theorem box12132_3_gram42_checked : box12132_3_gram42.checkToFrom row12132Orientation.signs (fun _ => false) box12132_3_gram40_right = true :=
  Tree.checkToFrom_close_eq box12132_3_gram42_run (by decide +kernel)

def box12132_3_gram40 : Tree 12 := .split 5 0x213032102130321021a5 1 5 (157666509245814) box12132_3_gram41 box12132_3_gram42
private theorem box12132_3_gram40_checked : box12132_3_gram40.checkToFrom row12132Orientation.signs (fun _ => false) box12132_3_gram39_left = true :=
  Tree.checkToFrom_split_eq box12132_3_gram40_run box12132_3_gram40_left_eq box12132_3_gram40_right_eq box12132_3_gram41_checked box12132_3_gram42_checked

private def box12132_3_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_3_gram39_right.bind (run row12132Orientation.signs 15 0x53a7759397a153212130321093a753a721a591a4a19493a17591a37191a4))).map Grid.toRows)
private def box12132_3_gram43_run0 : Option (Grid 12) := box12132_3_gram43_run0Rows.map Grid.ofRows
private theorem box12132_3_gram43_run0_eq : (box12132_3_gram39_right.bind (run row12132Orientation.signs 15 0x53a7759397a153212130321093a753a721a591a4a19493a17591a37191a4)) = box12132_3_gram43_run0 := by decide +kernel

private theorem box12132_3_gram43_run : box12132_3_gram39_right.bind (run row12132Orientation.signs 15 0x53a7759397a153212130321093a753a721a591a4a19493a17591a37191a4) = box12132_3_gram43_run0 :=
  box12132_3_gram43_run0_eq

def box12132_3_gram43 : Tree 12 := .close 15 0x53a7759397a153212130321093a753a721a591a4a19493a17591a37191a4
private theorem box12132_3_gram43_checked : box12132_3_gram43.checkToFrom row12132Orientation.signs (fun _ => false) box12132_3_gram39_right = true :=
  Tree.checkToFrom_close_eq box12132_3_gram43_run (by decide +kernel)

def box12132_3_gram39 : Tree 12 := .split 0 0x0 1 10 (81895707081688) box12132_3_gram40 box12132_3_gram43
private theorem box12132_3_gram39_checked : box12132_3_gram39.checkToFrom row12132Orientation.signs (fun _ => false) box12132_3_gram38_left = true :=
  Tree.checkToFrom_split_eq box12132_3_gram39_run box12132_3_gram39_left_eq box12132_3_gram39_right_eq box12132_3_gram40_checked box12132_3_gram43_checked

private def box12132_3_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_3_gram38_right.bind (run row12132Orientation.signs 1 0x93a7))).map Grid.toRows)
private def box12132_3_gram44_run0 : Option (Grid 12) := box12132_3_gram44_run0Rows.map Grid.ofRows
private theorem box12132_3_gram44_run0_eq : (box12132_3_gram38_right.bind (run row12132Orientation.signs 1 0x93a7)) = box12132_3_gram44_run0 := by decide +kernel

private theorem box12132_3_gram44_run : box12132_3_gram38_right.bind (run row12132Orientation.signs 1 0x93a7) = box12132_3_gram44_run0 :=
  box12132_3_gram44_run0_eq

private def box12132_3_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_3_gram44_run0 0 0 1 10 (83458714825123) false).map Grid.toRows)
private def box12132_3_gram44_left : Option (Grid 12) := box12132_3_gram44_leftRows.map Grid.ofRows
private theorem box12132_3_gram44_left_eq : splitChild? row12132Orientation.signs box12132_3_gram44_run0 0 0 1 10 (83458714825123) false = box12132_3_gram44_left := by decide +kernel

private def box12132_3_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_3_gram44_run0 0 0 1 10 (83458714825123) true).map Grid.toRows)
private def box12132_3_gram44_right : Option (Grid 12) := box12132_3_gram44_rightRows.map Grid.ofRows
private theorem box12132_3_gram44_right_eq : splitChild? row12132Orientation.signs box12132_3_gram44_run0 0 0 1 10 (83458714825123) true = box12132_3_gram44_right := by decide +kernel

private def box12132_3_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_3_gram44_left.bind (run row12132Orientation.signs 5 0x213032102130321021a5))).map Grid.toRows)
private def box12132_3_gram45_run0 : Option (Grid 12) := box12132_3_gram45_run0Rows.map Grid.ofRows
private theorem box12132_3_gram45_run0_eq : (box12132_3_gram44_left.bind (run row12132Orientation.signs 5 0x213032102130321021a5)) = box12132_3_gram45_run0 := by decide +kernel

private theorem box12132_3_gram45_run : box12132_3_gram44_left.bind (run row12132Orientation.signs 5 0x213032102130321021a5) = box12132_3_gram45_run0 :=
  box12132_3_gram45_run0_eq

private def box12132_3_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_3_gram45_run0 0 0 1 5 (157666509245814) false).map Grid.toRows)
private def box12132_3_gram45_left : Option (Grid 12) := box12132_3_gram45_leftRows.map Grid.ofRows
private theorem box12132_3_gram45_left_eq : splitChild? row12132Orientation.signs box12132_3_gram45_run0 0 0 1 5 (157666509245814) false = box12132_3_gram45_left := by decide +kernel

private def box12132_3_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_3_gram45_run0 0 0 1 5 (157666509245814) true).map Grid.toRows)
private def box12132_3_gram45_right : Option (Grid 12) := box12132_3_gram45_rightRows.map Grid.ofRows
private theorem box12132_3_gram45_right_eq : splitChild? row12132Orientation.signs box12132_3_gram45_run0 0 0 1 5 (157666509245814) true = box12132_3_gram45_right := by decide +kernel

private def box12132_3_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_3_gram45_left.bind (run row12132Orientation.signs 12 0x97a1975191a475a3a132a251a32153212130321021a5a251))).map Grid.toRows)
private def box12132_3_gram46_run0 : Option (Grid 12) := box12132_3_gram46_run0Rows.map Grid.ofRows
private theorem box12132_3_gram46_run0_eq : (box12132_3_gram45_left.bind (run row12132Orientation.signs 12 0x97a1975191a475a3a132a251a32153212130321021a5a251)) = box12132_3_gram46_run0 := by decide +kernel

private theorem box12132_3_gram46_run : box12132_3_gram45_left.bind (run row12132Orientation.signs 12 0x97a1975191a475a3a132a251a32153212130321021a5a251) = box12132_3_gram46_run0 :=
  box12132_3_gram46_run0_eq

def box12132_3_gram46 : Tree 12 := .close 12 0x97a1975191a475a3a132a251a32153212130321021a5a251
private theorem box12132_3_gram46_checked : box12132_3_gram46.checkToFrom row12132Orientation.signs (fun _ => false) box12132_3_gram45_left = true :=
  Tree.checkToFrom_close_eq box12132_3_gram46_run (by decide +kernel)

private def box12132_3_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_3_gram45_right.bind (run row12132Orientation.signs 6 0x21a5a2535321213032102153))).map Grid.toRows)
private def box12132_3_gram47_run0 : Option (Grid 12) := box12132_3_gram47_run0Rows.map Grid.ofRows
private theorem box12132_3_gram47_run0_eq : (box12132_3_gram45_right.bind (run row12132Orientation.signs 6 0x21a5a2535321213032102153)) = box12132_3_gram47_run0 := by decide +kernel

private theorem box12132_3_gram47_run : box12132_3_gram45_right.bind (run row12132Orientation.signs 6 0x21a5a2535321213032102153) = box12132_3_gram47_run0 :=
  box12132_3_gram47_run0_eq

def box12132_3_gram47 : Tree 12 := .close 6 0x21a5a2535321213032102153
private theorem box12132_3_gram47_checked : box12132_3_gram47.checkToFrom row12132Orientation.signs (fun _ => false) box12132_3_gram45_right = true :=
  Tree.checkToFrom_close_eq box12132_3_gram47_run (by decide +kernel)

def box12132_3_gram45 : Tree 12 := .split 5 0x213032102130321021a5 1 5 (157666509245814) box12132_3_gram46 box12132_3_gram47
private theorem box12132_3_gram45_checked : box12132_3_gram45.checkToFrom row12132Orientation.signs (fun _ => false) box12132_3_gram44_left = true :=
  Tree.checkToFrom_split_eq box12132_3_gram45_run box12132_3_gram45_left_eq box12132_3_gram45_right_eq box12132_3_gram46_checked box12132_3_gram47_checked

private def box12132_3_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_3_gram44_right.bind (run row12132Orientation.signs 22 0x75327591539172913291923121309210321093a791a4a19497a193a190312130321021a591a4a19493a191a4))).map Grid.toRows)
private def box12132_3_gram48_run0 : Option (Grid 12) := box12132_3_gram48_run0Rows.map Grid.ofRows
private theorem box12132_3_gram48_run0_eq : (box12132_3_gram44_right.bind (run row12132Orientation.signs 22 0x75327591539172913291923121309210321093a791a4a19497a193a190312130321021a591a4a19493a191a4)) = box12132_3_gram48_run0 := by decide +kernel

private theorem box12132_3_gram48_run : box12132_3_gram44_right.bind (run row12132Orientation.signs 22 0x75327591539172913291923121309210321093a791a4a19497a193a190312130321021a591a4a19493a191a4) = box12132_3_gram48_run0 :=
  box12132_3_gram48_run0_eq

def box12132_3_gram48 : Tree 12 := .close 22 0x75327591539172913291923121309210321093a791a4a19497a193a190312130321021a591a4a19493a191a4
private theorem box12132_3_gram48_checked : box12132_3_gram48.checkToFrom row12132Orientation.signs (fun _ => false) box12132_3_gram44_right = true :=
  Tree.checkToFrom_close_eq box12132_3_gram48_run (by decide +kernel)

def box12132_3_gram44 : Tree 12 := .split 1 0x93a7 1 10 (83458714825123) box12132_3_gram45 box12132_3_gram48
private theorem box12132_3_gram44_checked : box12132_3_gram44.checkToFrom row12132Orientation.signs (fun _ => false) box12132_3_gram38_right = true :=
  Tree.checkToFrom_split_eq box12132_3_gram44_run box12132_3_gram44_left_eq box12132_3_gram44_right_eq box12132_3_gram45_checked box12132_3_gram48_checked

def box12132_3_gram38 : Tree 12 := .split 0 0x0 3 10 (-111046945961444) box12132_3_gram39 box12132_3_gram44
private theorem box12132_3_gram38_checked : box12132_3_gram38.checkToFrom row12132Orientation.signs (fun _ => false) box12132_3_gram20_right = true :=
  Tree.checkToFrom_split_eq box12132_3_gram38_run box12132_3_gram38_left_eq box12132_3_gram38_right_eq box12132_3_gram39_checked box12132_3_gram44_checked

def box12132_3_gram20 : Tree 12 := .split 0 0x0 1 5 (110067391725384) box12132_3_gram21 box12132_3_gram38
private theorem box12132_3_gram20_checked : box12132_3_gram20.checkToFrom row12132Orientation.signs (fun _ => false) box12132_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box12132_3_gram20_run box12132_3_gram20_left_eq box12132_3_gram20_right_eq box12132_3_gram21_checked box12132_3_gram38_checked

def box12132_3_gram0 : Tree 12 := .split 5 0xa1942130321091a4a194 1 5 (14869156684524) box12132_3_gram1 box12132_3_gram20
private theorem box12132_3_gram0_checked : box12132_3_gram0.checkToFrom row12132Orientation.signs (fun _ => false) box12132_3_start = true :=
  Tree.checkToFrom_split_eq box12132_3_gram0_run box12132_3_gram0_left_eq box12132_3_gram0_right_eq box12132_3_gram1_checked box12132_3_gram20_checked

def box12132_3 : CoherenceTree 12 := .box box12132_3_gram0

theorem box12132_3_checked : box12132_3.withAngles row12132Pattern row12132Orientation.signs row12132Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12132Pattern) (s := row12132Orientation.signs) (cuts := row12132Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box12132_3_gram0)
    box12132_3_start_eq box12132_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
