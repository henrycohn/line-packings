module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11133Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11133Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11133 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11133_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11133Pattern row11133Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box11133_5_start : Option (Grid 12) := box11133_5_startRows.map Grid.ofRows
private theorem box11133_5_start_eq : (some (angleStart row11133Pattern row11133Cuts (205635062673177, 206004498580110))) = box11133_5_start := by decide +kernel

private def box11133_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_5_start.bind (run row11133Orientation.signs 11 0xb2a5a2b5b2a5a2b5b2a5a2b5b2a5a2b5b2a595a7a2b5))).map Grid.toRows)
private def box11133_5_gram0_run0 : Option (Grid 12) := box11133_5_gram0_run0Rows.map Grid.ofRows
private theorem box11133_5_gram0_run0_eq : (box11133_5_start.bind (run row11133Orientation.signs 11 0xb2a5a2b5b2a5a2b5b2a5a2b5b2a5a2b5b2a595a7a2b5)) = box11133_5_gram0_run0 := by decide +kernel

private theorem box11133_5_gram0_run : box11133_5_start.bind (run row11133Orientation.signs 11 0xb2a5a2b5b2a5a2b5b2a5a2b5b2a5a2b5b2a595a7a2b5) = box11133_5_gram0_run0 :=
  box11133_5_gram0_run0_eq

private def box11133_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_5_gram0_run0 0 0 3 6 (112494026408898) false).map Grid.toRows)
private def box11133_5_gram0_left : Option (Grid 12) := box11133_5_gram0_leftRows.map Grid.ofRows
private theorem box11133_5_gram0_left_eq : splitChild? row11133Orientation.signs box11133_5_gram0_run0 0 0 3 6 (112494026408898) false = box11133_5_gram0_left := by decide +kernel

private def box11133_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_5_gram0_run0 0 0 3 6 (112494026408898) true).map Grid.toRows)
private def box11133_5_gram0_right : Option (Grid 12) := box11133_5_gram0_rightRows.map Grid.ofRows
private theorem box11133_5_gram0_right_eq : splitChild? row11133Orientation.signs box11133_5_gram0_run0 0 0 3 6 (112494026408898) true = box11133_5_gram0_right := by decide +kernel

private theorem box11133_5_gram1_run : box11133_5_gram0_left.bind (run row11133Orientation.signs 0 0x0) = box11133_5_gram0_left :=
  run_from_zero row11133Orientation.signs 0 box11133_5_gram0_left

private def box11133_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_5_gram0_left 0 0 3 4 (101186307127954) false).map Grid.toRows)
private def box11133_5_gram1_left : Option (Grid 12) := box11133_5_gram1_leftRows.map Grid.ofRows
private theorem box11133_5_gram1_left_eq : splitChild? row11133Orientation.signs box11133_5_gram0_left 0 0 3 4 (101186307127954) false = box11133_5_gram1_left := by decide +kernel

private def box11133_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_5_gram0_left 0 0 3 4 (101186307127954) true).map Grid.toRows)
private def box11133_5_gram1_right : Option (Grid 12) := box11133_5_gram1_rightRows.map Grid.ofRows
private theorem box11133_5_gram1_right_eq : splitChild? row11133Orientation.signs box11133_5_gram0_left 0 0 3 4 (101186307127954) true = box11133_5_gram1_right := by decide +kernel

private def box11133_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_5_gram1_left.bind (run row11133Orientation.signs 1 0x3210))).map Grid.toRows)
private def box11133_5_gram2_run0 : Option (Grid 12) := box11133_5_gram2_run0Rows.map Grid.ofRows
private theorem box11133_5_gram2_run0_eq : (box11133_5_gram1_left.bind (run row11133Orientation.signs 1 0x3210)) = box11133_5_gram2_run0 := by decide +kernel

private theorem box11133_5_gram2_run : box11133_5_gram1_left.bind (run row11133Orientation.signs 1 0x3210) = box11133_5_gram2_run0 :=
  box11133_5_gram2_run0_eq

private def box11133_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_5_gram2_run0 0 0 3 6 (65738790323292) false).map Grid.toRows)
private def box11133_5_gram2_left : Option (Grid 12) := box11133_5_gram2_leftRows.map Grid.ofRows
private theorem box11133_5_gram2_left_eq : splitChild? row11133Orientation.signs box11133_5_gram2_run0 0 0 3 6 (65738790323292) false = box11133_5_gram2_left := by decide +kernel

private def box11133_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_5_gram2_run0 0 0 3 6 (65738790323292) true).map Grid.toRows)
private def box11133_5_gram2_right : Option (Grid 12) := box11133_5_gram2_rightRows.map Grid.ofRows
private theorem box11133_5_gram2_right_eq : splitChild? row11133Orientation.signs box11133_5_gram2_run0 0 0 3 6 (65738790323292) true = box11133_5_gram2_right := by decide +kernel

private theorem box11133_5_gram3_run : box11133_5_gram2_left.bind (run row11133Orientation.signs 0 0x0) = box11133_5_gram2_left :=
  run_from_zero row11133Orientation.signs 0 box11133_5_gram2_left

private def box11133_5_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_5_gram2_left 0 0 3 4 (60084930682820) false).map Grid.toRows)
private def box11133_5_gram3_left : Option (Grid 12) := box11133_5_gram3_leftRows.map Grid.ofRows
private theorem box11133_5_gram3_left_eq : splitChild? row11133Orientation.signs box11133_5_gram2_left 0 0 3 4 (60084930682820) false = box11133_5_gram3_left := by decide +kernel

private def box11133_5_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_5_gram2_left 0 0 3 4 (60084930682820) true).map Grid.toRows)
private def box11133_5_gram3_right : Option (Grid 12) := box11133_5_gram3_rightRows.map Grid.ofRows
private theorem box11133_5_gram3_right_eq : splitChild? row11133Orientation.signs box11133_5_gram2_left 0 0 3 4 (60084930682820) true = box11133_5_gram3_right := by decide +kernel

private def box11133_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_5_gram3_left.bind (run row11133Orientation.signs 2 0x32404031))).map Grid.toRows)
private def box11133_5_gram4_run0 : Option (Grid 12) := box11133_5_gram4_run0Rows.map Grid.ofRows
private theorem box11133_5_gram4_run0_eq : (box11133_5_gram3_left.bind (run row11133Orientation.signs 2 0x32404031)) = box11133_5_gram4_run0 := by decide +kernel

private theorem box11133_5_gram4_run : box11133_5_gram3_left.bind (run row11133Orientation.signs 2 0x32404031) = box11133_5_gram4_run0 :=
  box11133_5_gram4_run0_eq

private def box11133_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_5_gram4_run0 0 0 3 6 (42361172280489) false).map Grid.toRows)
private def box11133_5_gram4_left : Option (Grid 12) := box11133_5_gram4_leftRows.map Grid.ofRows
private theorem box11133_5_gram4_left_eq : splitChild? row11133Orientation.signs box11133_5_gram4_run0 0 0 3 6 (42361172280489) false = box11133_5_gram4_left := by decide +kernel

private def box11133_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_5_gram4_run0 0 0 3 6 (42361172280489) true).map Grid.toRows)
private def box11133_5_gram4_right : Option (Grid 12) := box11133_5_gram4_rightRows.map Grid.ofRows
private theorem box11133_5_gram4_right_eq : splitChild? row11133Orientation.signs box11133_5_gram4_run0 0 0 3 6 (42361172280489) true = box11133_5_gram4_right := by decide +kernel

private def box11133_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_5_gram4_left.bind (run row11133Orientation.signs 21 0x92ba92b6a2b5b2a5b694b983b643b243b652b3423210a2b542632163b24332602130b398936460326031))).map Grid.toRows)
private def box11133_5_gram5_run0 : Option (Grid 12) := box11133_5_gram5_run0Rows.map Grid.ofRows
private theorem box11133_5_gram5_run0_eq : (box11133_5_gram4_left.bind (run row11133Orientation.signs 21 0x92ba92b6a2b5b2a5b694b983b643b243b652b3423210a2b542632163b24332602130b398936460326031)) = box11133_5_gram5_run0 := by decide +kernel

private theorem box11133_5_gram5_run : box11133_5_gram4_left.bind (run row11133Orientation.signs 21 0x92ba92b6a2b5b2a5b694b983b643b243b652b3423210a2b542632163b24332602130b398936460326031) = box11133_5_gram5_run0 :=
  box11133_5_gram5_run0_eq

def box11133_5_gram5 : Tree 12 := .close 21 0x92ba92b6a2b5b2a5b694b983b643b243b652b3423210a2b542632163b24332602130b398936460326031
private theorem box11133_5_gram5_checked : box11133_5_gram5.checkToFrom row11133Orientation.signs (fun _ => false) box11133_5_gram4_left = true :=
  Tree.checkToFrom_close_eq box11133_5_gram5_run (by decide +kernel)

private theorem box11133_5_gram6_run : box11133_5_gram4_right.bind (run row11133Orientation.signs 0 0x0) = box11133_5_gram4_right :=
  run_from_zero row11133Orientation.signs 0 box11133_5_gram4_right

private def box11133_5_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_5_gram4_right 0 0 3 4 (39534242460253) false).map Grid.toRows)
private def box11133_5_gram6_left : Option (Grid 12) := box11133_5_gram6_leftRows.map Grid.ofRows
private theorem box11133_5_gram6_left_eq : splitChild? row11133Orientation.signs box11133_5_gram4_right 0 0 3 4 (39534242460253) false = box11133_5_gram6_left := by decide +kernel

private def box11133_5_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_5_gram4_right 0 0 3 4 (39534242460253) true).map Grid.toRows)
private def box11133_5_gram6_right : Option (Grid 12) := box11133_5_gram6_rightRows.map Grid.ofRows
private theorem box11133_5_gram6_right_eq : splitChild? row11133Orientation.signs box11133_5_gram4_right 0 0 3 4 (39534242460253) true = box11133_5_gram6_right := by decide +kernel

private def box11133_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_5_gram6_left.bind (run row11133Orientation.signs 9 0x312032b4b384849342633240b39893644031))).map Grid.toRows)
private def box11133_5_gram7_run0 : Option (Grid 12) := box11133_5_gram7_run0Rows.map Grid.ofRows
private theorem box11133_5_gram7_run0_eq : (box11133_5_gram6_left.bind (run row11133Orientation.signs 9 0x312032b4b384849342633240b39893644031)) = box11133_5_gram7_run0 := by decide +kernel

private theorem box11133_5_gram7_run : box11133_5_gram6_left.bind (run row11133Orientation.signs 9 0x312032b4b384849342633240b39893644031) = box11133_5_gram7_run0 :=
  box11133_5_gram7_run0_eq

def box11133_5_gram7 : Tree 12 := .close 9 0x312032b4b384849342633240b39893644031
private theorem box11133_5_gram7_checked : box11133_5_gram7.checkToFrom row11133Orientation.signs (fun _ => false) box11133_5_gram6_left = true :=
  Tree.checkToFrom_close_eq box11133_5_gram7_run (by decide +kernel)

private def box11133_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_5_gram6_right.bind (run row11133Orientation.signs 8 0xb38484b38493b3423240b39893644031))).map Grid.toRows)
private def box11133_5_gram8_run0 : Option (Grid 12) := box11133_5_gram8_run0Rows.map Grid.ofRows
private theorem box11133_5_gram8_run0_eq : (box11133_5_gram6_right.bind (run row11133Orientation.signs 8 0xb38484b38493b3423240b39893644031)) = box11133_5_gram8_run0 := by decide +kernel

private theorem box11133_5_gram8_run : box11133_5_gram6_right.bind (run row11133Orientation.signs 8 0xb38484b38493b3423240b39893644031) = box11133_5_gram8_run0 :=
  box11133_5_gram8_run0_eq

def box11133_5_gram8 : Tree 12 := .close 8 0xb38484b38493b3423240b39893644031
private theorem box11133_5_gram8_checked : box11133_5_gram8.checkToFrom row11133Orientation.signs (fun _ => false) box11133_5_gram6_right = true :=
  Tree.checkToFrom_close_eq box11133_5_gram8_run (by decide +kernel)

def box11133_5_gram6 : Tree 12 := .split 0 0x0 3 4 (39534242460253) box11133_5_gram7 box11133_5_gram8
private theorem box11133_5_gram6_checked : box11133_5_gram6.checkToFrom row11133Orientation.signs (fun _ => false) box11133_5_gram4_right = true :=
  Tree.checkToFrom_split_eq box11133_5_gram6_run box11133_5_gram6_left_eq box11133_5_gram6_right_eq box11133_5_gram7_checked box11133_5_gram8_checked

def box11133_5_gram4 : Tree 12 := .split 2 0x32404031 3 6 (42361172280489) box11133_5_gram5 box11133_5_gram6
private theorem box11133_5_gram4_checked : box11133_5_gram4.checkToFrom row11133Orientation.signs (fun _ => false) box11133_5_gram3_left = true :=
  Tree.checkToFrom_split_eq box11133_5_gram4_run box11133_5_gram4_left_eq box11133_5_gram4_right_eq box11133_5_gram5_checked box11133_5_gram6_checked

private def box11133_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_5_gram3_right.bind (run row11133Orientation.signs 10 0x9243b04293b8b043b34260323240936490414031))).map Grid.toRows)
private def box11133_5_gram9_run0 : Option (Grid 12) := box11133_5_gram9_run0Rows.map Grid.ofRows
private theorem box11133_5_gram9_run0_eq : (box11133_5_gram3_right.bind (run row11133Orientation.signs 10 0x9243b04293b8b043b34260323240936490414031)) = box11133_5_gram9_run0 := by decide +kernel

private theorem box11133_5_gram9_run : box11133_5_gram3_right.bind (run row11133Orientation.signs 10 0x9243b04293b8b043b34260323240936490414031) = box11133_5_gram9_run0 :=
  box11133_5_gram9_run0_eq

private def box11133_5_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_5_gram9_run0 0 0 3 6 (42361172280489) false).map Grid.toRows)
private def box11133_5_gram9_left : Option (Grid 12) := box11133_5_gram9_leftRows.map Grid.ofRows
private theorem box11133_5_gram9_left_eq : splitChild? row11133Orientation.signs box11133_5_gram9_run0 0 0 3 6 (42361172280489) false = box11133_5_gram9_left := by decide +kernel

private def box11133_5_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_5_gram9_run0 0 0 3 6 (42361172280489) true).map Grid.toRows)
private def box11133_5_gram9_right : Option (Grid 12) := box11133_5_gram9_rightRows.map Grid.ofRows
private theorem box11133_5_gram9_right_eq : splitChild? row11133Orientation.signs box11133_5_gram9_run0 0 0 3 6 (42361172280489) true = box11133_5_gram9_right := by decide +kernel

private def box11133_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_5_gram9_left.bind (run row11133Orientation.signs 14 0x80b4b043804384b084908493b073706390439062b398936460326031))).map Grid.toRows)
private def box11133_5_gram10_run0 : Option (Grid 12) := box11133_5_gram10_run0Rows.map Grid.ofRows
private theorem box11133_5_gram10_run0_eq : (box11133_5_gram9_left.bind (run row11133Orientation.signs 14 0x80b4b043804384b084908493b073706390439062b398936460326031)) = box11133_5_gram10_run0 := by decide +kernel

private theorem box11133_5_gram10_run : box11133_5_gram9_left.bind (run row11133Orientation.signs 14 0x80b4b043804384b084908493b073706390439062b398936460326031) = box11133_5_gram10_run0 :=
  box11133_5_gram10_run0_eq

def box11133_5_gram10 : Tree 12 := .close 14 0x80b4b043804384b084908493b073706390439062b398936460326031
private theorem box11133_5_gram10_checked : box11133_5_gram10.checkToFrom row11133Orientation.signs (fun _ => false) box11133_5_gram9_left = true :=
  Tree.checkToFrom_close_eq box11133_5_gram10_run (by decide +kernel)

private def box11133_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_5_gram9_right.bind (run row11133Orientation.signs 27 0x9864864384b084908694b0438043906284b08490b07392439043906293b8b398b9a792439362b7427432743072637063924393626031))).map Grid.toRows)
private def box11133_5_gram11_run0 : Option (Grid 12) := box11133_5_gram11_run0Rows.map Grid.ofRows
private theorem box11133_5_gram11_run0_eq : (box11133_5_gram9_right.bind (run row11133Orientation.signs 27 0x9864864384b084908694b0438043906284b08490b07392439043906293b8b398b9a792439362b7427432743072637063924393626031)) = box11133_5_gram11_run0 := by decide +kernel

private theorem box11133_5_gram11_run : box11133_5_gram9_right.bind (run row11133Orientation.signs 27 0x9864864384b084908694b0438043906284b08490b07392439043906293b8b398b9a792439362b7427432743072637063924393626031) = box11133_5_gram11_run0 :=
  box11133_5_gram11_run0_eq

def box11133_5_gram11 : Tree 12 := .close 27 0x9864864384b084908694b0438043906284b08490b07392439043906293b8b398b9a792439362b7427432743072637063924393626031
private theorem box11133_5_gram11_checked : box11133_5_gram11.checkToFrom row11133Orientation.signs (fun _ => false) box11133_5_gram9_right = true :=
  Tree.checkToFrom_close_eq box11133_5_gram11_run (by decide +kernel)

def box11133_5_gram9 : Tree 12 := .split 10 0x9243b04293b8b043b34260323240936490414031 3 6 (42361172280489) box11133_5_gram10 box11133_5_gram11
private theorem box11133_5_gram9_checked : box11133_5_gram9.checkToFrom row11133Orientation.signs (fun _ => false) box11133_5_gram3_right = true :=
  Tree.checkToFrom_split_eq box11133_5_gram9_run box11133_5_gram9_left_eq box11133_5_gram9_right_eq box11133_5_gram10_checked box11133_5_gram11_checked

def box11133_5_gram3 : Tree 12 := .split 0 0x0 3 4 (60084930682820) box11133_5_gram4 box11133_5_gram9
private theorem box11133_5_gram3_checked : box11133_5_gram3.checkToFrom row11133Orientation.signs (fun _ => false) box11133_5_gram2_left = true :=
  Tree.checkToFrom_split_eq box11133_5_gram3_run box11133_5_gram3_left_eq box11133_5_gram3_right_eq box11133_5_gram4_checked box11133_5_gram9_checked

private theorem box11133_5_gram12_run : box11133_5_gram2_right.bind (run row11133Orientation.signs 0 0x0) = box11133_5_gram2_right :=
  run_from_zero row11133Orientation.signs 0 box11133_5_gram2_right

private def box11133_5_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_5_gram2_right 0 0 3 4 (60084930682820) false).map Grid.toRows)
private def box11133_5_gram12_left : Option (Grid 12) := box11133_5_gram12_leftRows.map Grid.ofRows
private theorem box11133_5_gram12_left_eq : splitChild? row11133Orientation.signs box11133_5_gram2_right 0 0 3 4 (60084930682820) false = box11133_5_gram12_left := by decide +kernel

private def box11133_5_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_5_gram2_right 0 0 3 4 (60084930682820) true).map Grid.toRows)
private def box11133_5_gram12_right : Option (Grid 12) := box11133_5_gram12_rightRows.map Grid.ofRows
private theorem box11133_5_gram12_right_eq : splitChild? row11133Orientation.signs box11133_5_gram2_right 0 0 3 4 (60084930682820) true = box11133_5_gram12_right := by decide +kernel

private theorem box11133_5_gram13_run : box11133_5_gram12_left.bind (run row11133Orientation.signs 0 0x0) = box11133_5_gram12_left :=
  run_from_zero row11133Orientation.signs 0 box11133_5_gram12_left

private def box11133_5_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_5_gram12_left 0 0 3 6 (89116408366095) false).map Grid.toRows)
private def box11133_5_gram13_left : Option (Grid 12) := box11133_5_gram13_leftRows.map Grid.ofRows
private theorem box11133_5_gram13_left_eq : splitChild? row11133Orientation.signs box11133_5_gram12_left 0 0 3 6 (89116408366095) false = box11133_5_gram13_left := by decide +kernel

private def box11133_5_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_5_gram12_left 0 0 3 6 (89116408366095) true).map Grid.toRows)
private def box11133_5_gram13_right : Option (Grid 12) := box11133_5_gram13_rightRows.map Grid.ofRows
private theorem box11133_5_gram13_right_eq : splitChild? row11133Orientation.signs box11133_5_gram12_left 0 0 3 6 (89116408366095) true = box11133_5_gram13_right := by decide +kernel

private theorem box11133_5_gram14_run : box11133_5_gram13_left.bind (run row11133Orientation.signs 0 0x0) = box11133_5_gram13_left :=
  run_from_zero row11133Orientation.signs 0 box11133_5_gram13_left

private def box11133_5_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_5_gram13_left 0 0 3 4 (39534242460253) false).map Grid.toRows)
private def box11133_5_gram14_left : Option (Grid 12) := box11133_5_gram14_leftRows.map Grid.ofRows
private theorem box11133_5_gram14_left_eq : splitChild? row11133Orientation.signs box11133_5_gram13_left 0 0 3 4 (39534242460253) false = box11133_5_gram14_left := by decide +kernel

private def box11133_5_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_5_gram13_left 0 0 3 4 (39534242460253) true).map Grid.toRows)
private def box11133_5_gram14_right : Option (Grid 12) := box11133_5_gram14_rightRows.map Grid.ofRows
private theorem box11133_5_gram14_right_eq : splitChild? row11133Orientation.signs box11133_5_gram13_left 0 0 3 4 (39534242460253) true = box11133_5_gram14_right := by decide +kernel

private def box11133_5_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_5_gram14_left.bind (run row11133Orientation.signs 13 0xb398b943b34243b8b342b2a5a2b58493b2433240b39893644031))).map Grid.toRows)
private def box11133_5_gram15_run0 : Option (Grid 12) := box11133_5_gram15_run0Rows.map Grid.ofRows
private theorem box11133_5_gram15_run0_eq : (box11133_5_gram14_left.bind (run row11133Orientation.signs 13 0xb398b943b34243b8b342b2a5a2b58493b2433240b39893644031)) = box11133_5_gram15_run0 := by decide +kernel

private theorem box11133_5_gram15_run : box11133_5_gram14_left.bind (run row11133Orientation.signs 13 0xb398b943b34243b8b342b2a5a2b58493b2433240b39893644031) = box11133_5_gram15_run0 :=
  box11133_5_gram15_run0_eq

def box11133_5_gram15 : Tree 12 := .close 13 0xb398b943b34243b8b342b2a5a2b58493b2433240b39893644031
private theorem box11133_5_gram15_checked : box11133_5_gram15.checkToFrom row11133Orientation.signs (fun _ => false) box11133_5_gram14_left = true :=
  Tree.checkToFrom_close_eq box11133_5_gram15_run (by decide +kernel)

private def box11133_5_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_5_gram14_right.bind (run row11133Orientation.signs 6 0xb398b943b342324093644031))).map Grid.toRows)
private def box11133_5_gram16_run0 : Option (Grid 12) := box11133_5_gram16_run0Rows.map Grid.ofRows
private theorem box11133_5_gram16_run0_eq : (box11133_5_gram14_right.bind (run row11133Orientation.signs 6 0xb398b943b342324093644031)) = box11133_5_gram16_run0 := by decide +kernel

private theorem box11133_5_gram16_run : box11133_5_gram14_right.bind (run row11133Orientation.signs 6 0xb398b943b342324093644031) = box11133_5_gram16_run0 :=
  box11133_5_gram16_run0_eq

def box11133_5_gram16 : Tree 12 := .close 6 0xb398b943b342324093644031
private theorem box11133_5_gram16_checked : box11133_5_gram16.checkToFrom row11133Orientation.signs (fun _ => false) box11133_5_gram14_right = true :=
  Tree.checkToFrom_close_eq box11133_5_gram16_run (by decide +kernel)

def box11133_5_gram14 : Tree 12 := .split 0 0x0 3 4 (39534242460253) box11133_5_gram15 box11133_5_gram16
private theorem box11133_5_gram14_checked : box11133_5_gram14.checkToFrom row11133Orientation.signs (fun _ => false) box11133_5_gram13_left = true :=
  Tree.checkToFrom_split_eq box11133_5_gram14_run box11133_5_gram14_left_eq box11133_5_gram14_right_eq box11133_5_gram15_checked box11133_5_gram16_checked

private theorem box11133_5_gram17_run : box11133_5_gram13_right.bind (run row11133Orientation.signs 0 0x0) = box11133_5_gram13_right :=
  run_from_zero row11133Orientation.signs 0 box11133_5_gram13_right

private def box11133_5_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_5_gram13_right 0 0 3 4 (39534242460253) false).map Grid.toRows)
private def box11133_5_gram17_left : Option (Grid 12) := box11133_5_gram17_leftRows.map Grid.ofRows
private theorem box11133_5_gram17_left_eq : splitChild? row11133Orientation.signs box11133_5_gram13_right 0 0 3 4 (39534242460253) false = box11133_5_gram17_left := by decide +kernel

private def box11133_5_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_5_gram13_right 0 0 3 4 (39534242460253) true).map Grid.toRows)
private def box11133_5_gram17_right : Option (Grid 12) := box11133_5_gram17_rightRows.map Grid.ofRows
private theorem box11133_5_gram17_right_eq : splitChild? row11133Orientation.signs box11133_5_gram13_right 0 0 3 4 (39534242460253) true = box11133_5_gram17_right := by decide +kernel

private def box11133_5_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_5_gram17_left.bind (run row11133Orientation.signs 27 0xb964b493b983b643b652b342b632b621213093b8b398b2a532b4b183b943b243b143b398a2b5b943b643b243b3423240936481434031))).map Grid.toRows)
private def box11133_5_gram18_run0 : Option (Grid 12) := box11133_5_gram18_run0Rows.map Grid.ofRows
private theorem box11133_5_gram18_run0_eq : (box11133_5_gram17_left.bind (run row11133Orientation.signs 27 0xb964b493b983b643b652b342b632b621213093b8b398b2a532b4b183b943b243b143b398a2b5b943b643b243b3423240936481434031)) = box11133_5_gram18_run0 := by decide +kernel

private theorem box11133_5_gram18_run : box11133_5_gram17_left.bind (run row11133Orientation.signs 27 0xb964b493b983b643b652b342b632b621213093b8b398b2a532b4b183b943b243b143b398a2b5b943b643b243b3423240936481434031) = box11133_5_gram18_run0 :=
  box11133_5_gram18_run0_eq

def box11133_5_gram18 : Tree 12 := .close 27 0xb964b493b983b643b652b342b632b621213093b8b398b2a532b4b183b943b243b143b398a2b5b943b643b243b3423240936481434031
private theorem box11133_5_gram18_checked : box11133_5_gram18.checkToFrom row11133Orientation.signs (fun _ => false) box11133_5_gram17_left = true :=
  Tree.checkToFrom_close_eq box11133_5_gram18_run (by decide +kernel)

private def box11133_5_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_5_gram17_right.bind (run row11133Orientation.signs 7 0xa372a342a2b57263b24332404031))).map Grid.toRows)
private def box11133_5_gram19_run0 : Option (Grid 12) := box11133_5_gram19_run0Rows.map Grid.ofRows
private theorem box11133_5_gram19_run0_eq : (box11133_5_gram17_right.bind (run row11133Orientation.signs 7 0xa372a342a2b57263b24332404031)) = box11133_5_gram19_run0 := by decide +kernel

private theorem box11133_5_gram19_run : box11133_5_gram17_right.bind (run row11133Orientation.signs 7 0xa372a342a2b57263b24332404031) = box11133_5_gram19_run0 :=
  box11133_5_gram19_run0_eq

def box11133_5_gram19 : Tree 12 := .close 7 0xa372a342a2b57263b24332404031
private theorem box11133_5_gram19_checked : box11133_5_gram19.checkToFrom row11133Orientation.signs (fun _ => false) box11133_5_gram17_right = true :=
  Tree.checkToFrom_close_eq box11133_5_gram19_run (by decide +kernel)

def box11133_5_gram17 : Tree 12 := .split 0 0x0 3 4 (39534242460253) box11133_5_gram18 box11133_5_gram19
private theorem box11133_5_gram17_checked : box11133_5_gram17.checkToFrom row11133Orientation.signs (fun _ => false) box11133_5_gram13_right = true :=
  Tree.checkToFrom_split_eq box11133_5_gram17_run box11133_5_gram17_left_eq box11133_5_gram17_right_eq box11133_5_gram18_checked box11133_5_gram19_checked

def box11133_5_gram13 : Tree 12 := .split 0 0x0 3 6 (89116408366095) box11133_5_gram14 box11133_5_gram17
private theorem box11133_5_gram13_checked : box11133_5_gram13.checkToFrom row11133Orientation.signs (fun _ => false) box11133_5_gram12_left = true :=
  Tree.checkToFrom_split_eq box11133_5_gram13_run box11133_5_gram13_left_eq box11133_5_gram13_right_eq box11133_5_gram14_checked box11133_5_gram17_checked

private def box11133_5_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_5_gram12_right.bind (run row11133Orientation.signs 32 0x804384908043849080439062849092439043906293b8b9a79243b7426042743093b8b9a772634263b742b342743270326032726132407430726342632143b043b342703232404031))).map Grid.toRows)
private def box11133_5_gram20_run0 : Option (Grid 12) := box11133_5_gram20_run0Rows.map Grid.ofRows
private theorem box11133_5_gram20_run0_eq : (box11133_5_gram12_right.bind (run row11133Orientation.signs 32 0x804384908043849080439062849092439043906293b8b9a79243b7426042743093b8b9a772634263b742b342743270326032726132407430726342632143b043b342703232404031)) = box11133_5_gram20_run0 := by decide +kernel

private def box11133_5_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_5_gram20_run0.bind (run row11133Orientation.signs 4 0x8043849080438490))).map Grid.toRows)
private def box11133_5_gram20_run32 : Option (Grid 12) := box11133_5_gram20_run32Rows.map Grid.ofRows
private theorem box11133_5_gram20_run32_eq : (box11133_5_gram20_run0.bind (run row11133Orientation.signs 4 0x8043849080438490)) = box11133_5_gram20_run32 := by decide +kernel

private theorem box11133_5_gram20_run : box11133_5_gram12_right.bind (run row11133Orientation.signs 36 0x804384908043849080439062849092439043906293b8b9a79243b7426042743093b8b9a772634263b742b342743270326032726132407430726342632143b043b342703232404031) = box11133_5_gram20_run32 :=
  run_from_eq row11133Orientation.signs 32 4 0x804384908043849080439062849092439043906293b8b9a79243b7426042743093b8b9a772634263b742b342743270326032726132407430726342632143b043b342703232404031 box11133_5_gram20_run0_eq (box11133_5_gram20_run32_eq)

private def box11133_5_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_5_gram20_run32 0 0 3 6 (89116408366095) false).map Grid.toRows)
private def box11133_5_gram20_left : Option (Grid 12) := box11133_5_gram20_leftRows.map Grid.ofRows
private theorem box11133_5_gram20_left_eq : splitChild? row11133Orientation.signs box11133_5_gram20_run32 0 0 3 6 (89116408366095) false = box11133_5_gram20_left := by decide +kernel

private def box11133_5_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_5_gram20_run32 0 0 3 6 (89116408366095) true).map Grid.toRows)
private def box11133_5_gram20_right : Option (Grid 12) := box11133_5_gram20_rightRows.map Grid.ofRows
private theorem box11133_5_gram20_right_eq : splitChild? row11133Orientation.signs box11133_5_gram20_run32 0 0 3 6 (89116408366095) true = box11133_5_gram20_right := by decide +kernel

private def box11133_5_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_5_gram20_left.bind (run row11133Orientation.signs 23 0x84b0849040b8b098b9a7b983b04380439062b742b042604274328490b398b0737263426380439362906260328490))).map Grid.toRows)
private def box11133_5_gram21_run0 : Option (Grid 12) := box11133_5_gram21_run0Rows.map Grid.ofRows
private theorem box11133_5_gram21_run0_eq : (box11133_5_gram20_left.bind (run row11133Orientation.signs 23 0x84b0849040b8b098b9a7b983b04380439062b742b042604274328490b398b0737263426380439362906260328490)) = box11133_5_gram21_run0 := by decide +kernel

private theorem box11133_5_gram21_run : box11133_5_gram20_left.bind (run row11133Orientation.signs 23 0x84b0849040b8b098b9a7b983b04380439062b742b042604274328490b398b0737263426380439362906260328490) = box11133_5_gram21_run0 :=
  box11133_5_gram21_run0_eq

def box11133_5_gram21 : Tree 12 := .close 23 0x84b0849040b8b098b9a7b983b04380439062b742b042604274328490b398b0737263426380439362906260328490
private theorem box11133_5_gram21_checked : box11133_5_gram21.checkToFrom row11133Orientation.signs (fun _ => false) box11133_5_gram20_left = true :=
  Tree.checkToFrom_close_eq box11133_5_gram21_run (by decide +kernel)

private def box11133_5_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_5_gram20_right.bind (run row11133Orientation.signs 4 0x3120326421434362))).map Grid.toRows)
private def box11133_5_gram22_run0 : Option (Grid 12) := box11133_5_gram22_run0Rows.map Grid.ofRows
private theorem box11133_5_gram22_run0_eq : (box11133_5_gram20_right.bind (run row11133Orientation.signs 4 0x3120326421434362)) = box11133_5_gram22_run0 := by decide +kernel

private theorem box11133_5_gram22_run : box11133_5_gram20_right.bind (run row11133Orientation.signs 4 0x3120326421434362) = box11133_5_gram22_run0 :=
  box11133_5_gram22_run0_eq

def box11133_5_gram22 : Tree 12 := .close 4 0x3120326421434362
private theorem box11133_5_gram22_checked : box11133_5_gram22.checkToFrom row11133Orientation.signs (fun _ => false) box11133_5_gram20_right = true :=
  Tree.checkToFrom_close_eq box11133_5_gram22_run (by decide +kernel)

def box11133_5_gram20 : Tree 12 := .split 36 0x804384908043849080439062849092439043906293b8b9a79243b7426042743093b8b9a772634263b742b342743270326032726132407430726342632143b043b342703232404031 3 6 (89116408366095) box11133_5_gram21 box11133_5_gram22
private theorem box11133_5_gram20_checked : box11133_5_gram20.checkToFrom row11133Orientation.signs (fun _ => false) box11133_5_gram12_right = true :=
  Tree.checkToFrom_split_eq box11133_5_gram20_run box11133_5_gram20_left_eq box11133_5_gram20_right_eq box11133_5_gram21_checked box11133_5_gram22_checked

def box11133_5_gram12 : Tree 12 := .split 0 0x0 3 4 (60084930682820) box11133_5_gram13 box11133_5_gram20
private theorem box11133_5_gram12_checked : box11133_5_gram12.checkToFrom row11133Orientation.signs (fun _ => false) box11133_5_gram2_right = true :=
  Tree.checkToFrom_split_eq box11133_5_gram12_run box11133_5_gram12_left_eq box11133_5_gram12_right_eq box11133_5_gram13_checked box11133_5_gram20_checked

def box11133_5_gram2 : Tree 12 := .split 1 0x3210 3 6 (65738790323292) box11133_5_gram3 box11133_5_gram12
private theorem box11133_5_gram2_checked : box11133_5_gram2.checkToFrom row11133Orientation.signs (fun _ => false) box11133_5_gram1_left = true :=
  Tree.checkToFrom_split_eq box11133_5_gram2_run box11133_5_gram2_left_eq box11133_5_gram2_right_eq box11133_5_gram3_checked box11133_5_gram12_checked

private def box11133_5_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_5_gram1_right.bind (run row11133Orientation.signs 1 0x3041))).map Grid.toRows)
private def box11133_5_gram23_run0 : Option (Grid 12) := box11133_5_gram23_run0Rows.map Grid.ofRows
private theorem box11133_5_gram23_run0_eq : (box11133_5_gram1_right.bind (run row11133Orientation.signs 1 0x3041)) = box11133_5_gram23_run0 := by decide +kernel

private theorem box11133_5_gram23_run : box11133_5_gram1_right.bind (run row11133Orientation.signs 1 0x3041) = box11133_5_gram23_run0 :=
  box11133_5_gram23_run0_eq

def box11133_5_gram23 : Tree 12 := .close 1 0x3041
private theorem box11133_5_gram23_checked : box11133_5_gram23.checkToFrom row11133Orientation.signs (fun _ => false) box11133_5_gram1_right = true :=
  Tree.checkToFrom_close_eq box11133_5_gram23_run (by decide +kernel)

def box11133_5_gram1 : Tree 12 := .split 0 0x0 3 4 (101186307127954) box11133_5_gram2 box11133_5_gram23
private theorem box11133_5_gram1_checked : box11133_5_gram1.checkToFrom row11133Orientation.signs (fun _ => false) box11133_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box11133_5_gram1_run box11133_5_gram1_left_eq box11133_5_gram1_right_eq box11133_5_gram2_checked box11133_5_gram23_checked

private def box11133_5_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_5_gram0_right.bind (run row11133Orientation.signs 2 0xa6434361))).map Grid.toRows)
private def box11133_5_gram24_run0 : Option (Grid 12) := box11133_5_gram24_run0Rows.map Grid.ofRows
private theorem box11133_5_gram24_run0_eq : (box11133_5_gram0_right.bind (run row11133Orientation.signs 2 0xa6434361)) = box11133_5_gram24_run0 := by decide +kernel

private theorem box11133_5_gram24_run : box11133_5_gram0_right.bind (run row11133Orientation.signs 2 0xa6434361) = box11133_5_gram24_run0 :=
  box11133_5_gram24_run0_eq

private def box11133_5_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_5_gram24_run0 0 0 3 4 (73675383744862) false).map Grid.toRows)
private def box11133_5_gram24_left : Option (Grid 12) := box11133_5_gram24_leftRows.map Grid.ofRows
private theorem box11133_5_gram24_left_eq : splitChild? row11133Orientation.signs box11133_5_gram24_run0 0 0 3 4 (73675383744862) false = box11133_5_gram24_left := by decide +kernel

private def box11133_5_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_5_gram24_run0 0 0 3 4 (73675383744862) true).map Grid.toRows)
private def box11133_5_gram24_right : Option (Grid 12) := box11133_5_gram24_rightRows.map Grid.ofRows
private theorem box11133_5_gram24_right_eq : splitChild? row11133Orientation.signs box11133_5_gram24_run0 0 0 3 4 (73675383744862) true = box11133_5_gram24_right := by decide +kernel

private def box11133_5_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_5_gram24_left.bind (run row11133Orientation.signs 5 0x21303210213063943264))).map Grid.toRows)
private def box11133_5_gram25_run0 : Option (Grid 12) := box11133_5_gram25_run0Rows.map Grid.ofRows
private theorem box11133_5_gram25_run0_eq : (box11133_5_gram24_left.bind (run row11133Orientation.signs 5 0x21303210213063943264)) = box11133_5_gram25_run0 := by decide +kernel

private theorem box11133_5_gram25_run : box11133_5_gram24_left.bind (run row11133Orientation.signs 5 0x21303210213063943264) = box11133_5_gram25_run0 :=
  box11133_5_gram25_run0_eq

private def box11133_5_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_5_gram25_run0 0 0 3 6 (144230278712650) false).map Grid.toRows)
private def box11133_5_gram25_left : Option (Grid 12) := box11133_5_gram25_leftRows.map Grid.ofRows
private theorem box11133_5_gram25_left_eq : splitChild? row11133Orientation.signs box11133_5_gram25_run0 0 0 3 6 (144230278712650) false = box11133_5_gram25_left := by decide +kernel

private def box11133_5_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_5_gram25_run0 0 0 3 6 (144230278712650) true).map Grid.toRows)
private def box11133_5_gram25_right : Option (Grid 12) := box11133_5_gram25_rightRows.map Grid.ofRows
private theorem box11133_5_gram25_right_eq : splitChild? row11133Orientation.signs box11133_5_gram25_run0 0 0 3 6 (144230278712650) true = box11133_5_gram25_right := by decide +kernel

private def box11133_5_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_5_gram25_left.bind (run row11133Orientation.signs 2 0xa3768163))).map Grid.toRows)
private def box11133_5_gram26_run0 : Option (Grid 12) := box11133_5_gram26_run0Rows.map Grid.ofRows
private theorem box11133_5_gram26_run0_eq : (box11133_5_gram25_left.bind (run row11133Orientation.signs 2 0xa3768163)) = box11133_5_gram26_run0 := by decide +kernel

private theorem box11133_5_gram26_run : box11133_5_gram25_left.bind (run row11133Orientation.signs 2 0xa3768163) = box11133_5_gram26_run0 :=
  box11133_5_gram26_run0_eq

private def box11133_5_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_5_gram26_run0 0 0 3 4 (46329468991274) false).map Grid.toRows)
private def box11133_5_gram26_left : Option (Grid 12) := box11133_5_gram26_leftRows.map Grid.ofRows
private theorem box11133_5_gram26_left_eq : splitChild? row11133Orientation.signs box11133_5_gram26_run0 0 0 3 4 (46329468991274) false = box11133_5_gram26_left := by decide +kernel

private def box11133_5_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_5_gram26_run0 0 0 3 4 (46329468991274) true).map Grid.toRows)
private def box11133_5_gram26_right : Option (Grid 12) := box11133_5_gram26_rightRows.map Grid.ofRows
private theorem box11133_5_gram26_right_eq : splitChild? row11133Orientation.signs box11133_5_gram26_run0 0 0 3 4 (46329468991274) true = box11133_5_gram26_right := by decide +kernel

private def box11133_5_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_5_gram26_left.bind (run row11133Orientation.signs 8 0xb1422130b183b143b342324032644031))).map Grid.toRows)
private def box11133_5_gram27_run0 : Option (Grid 12) := box11133_5_gram27_run0Rows.map Grid.ofRows
private theorem box11133_5_gram27_run0_eq : (box11133_5_gram26_left.bind (run row11133Orientation.signs 8 0xb1422130b183b143b342324032644031)) = box11133_5_gram27_run0 := by decide +kernel

private theorem box11133_5_gram27_run : box11133_5_gram26_left.bind (run row11133Orientation.signs 8 0xb1422130b183b143b342324032644031) = box11133_5_gram27_run0 :=
  box11133_5_gram27_run0_eq

private def box11133_5_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_5_gram27_run0 0 0 3 6 (128362152560774) false).map Grid.toRows)
private def box11133_5_gram27_left : Option (Grid 12) := box11133_5_gram27_leftRows.map Grid.ofRows
private theorem box11133_5_gram27_left_eq : splitChild? row11133Orientation.signs box11133_5_gram27_run0 0 0 3 6 (128362152560774) false = box11133_5_gram27_left := by decide +kernel

private def box11133_5_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_5_gram27_run0 0 0 3 6 (128362152560774) true).map Grid.toRows)
private def box11133_5_gram27_right : Option (Grid 12) := box11133_5_gram27_rightRows.map Grid.ofRows
private theorem box11133_5_gram27_right_eq : splitChild? row11133Orientation.signs box11133_5_gram27_run0 0 0 3 6 (128362152560774) true = box11133_5_gram27_right := by decide +kernel

private def box11133_5_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_5_gram27_left.bind (run row11133Orientation.signs 1 0x9364))).map Grid.toRows)
private def box11133_5_gram28_run0 : Option (Grid 12) := box11133_5_gram28_run0Rows.map Grid.ofRows
private theorem box11133_5_gram28_run0_eq : (box11133_5_gram27_left.bind (run row11133Orientation.signs 1 0x9364)) = box11133_5_gram28_run0 := by decide +kernel

private theorem box11133_5_gram28_run : box11133_5_gram27_left.bind (run row11133Orientation.signs 1 0x9364) = box11133_5_gram28_run0 :=
  box11133_5_gram28_run0_eq

private def box11133_5_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_5_gram28_run0 0 0 3 4 (32656511614480) false).map Grid.toRows)
private def box11133_5_gram28_left : Option (Grid 12) := box11133_5_gram28_leftRows.map Grid.ofRows
private theorem box11133_5_gram28_left_eq : splitChild? row11133Orientation.signs box11133_5_gram28_run0 0 0 3 4 (32656511614480) false = box11133_5_gram28_left := by decide +kernel

private def box11133_5_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_5_gram28_run0 0 0 3 4 (32656511614480) true).map Grid.toRows)
private def box11133_5_gram28_right : Option (Grid 12) := box11133_5_gram28_rightRows.map Grid.ofRows
private theorem box11133_5_gram28_right_eq : splitChild? row11133Orientation.signs box11133_5_gram28_run0 0 0 3 4 (32656511614480) true = box11133_5_gram28_right := by decide +kernel

private def box11133_5_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_5_gram28_left.bind (run row11133Orientation.signs 17 0x312032bab398a2b5b2a5b943b243a243b3423240b398a397a2b59364b943b2434031))).map Grid.toRows)
private def box11133_5_gram29_run0 : Option (Grid 12) := box11133_5_gram29_run0Rows.map Grid.ofRows
private theorem box11133_5_gram29_run0_eq : (box11133_5_gram28_left.bind (run row11133Orientation.signs 17 0x312032bab398a2b5b2a5b943b243a243b3423240b398a397a2b59364b943b2434031)) = box11133_5_gram29_run0 := by decide +kernel

private theorem box11133_5_gram29_run : box11133_5_gram28_left.bind (run row11133Orientation.signs 17 0x312032bab398a2b5b2a5b943b243a243b3423240b398a397a2b59364b943b2434031) = box11133_5_gram29_run0 :=
  box11133_5_gram29_run0_eq

def box11133_5_gram29 : Tree 12 := .close 17 0x312032bab398a2b5b2a5b943b243a243b3423240b398a397a2b59364b943b2434031
private theorem box11133_5_gram29_checked : box11133_5_gram29.checkToFrom row11133Orientation.signs (fun _ => false) box11133_5_gram28_left = true :=
  Tree.checkToFrom_close_eq box11133_5_gram29_run (by decide +kernel)

private def box11133_5_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_5_gram28_right.bind (run row11133Orientation.signs 3 0x432032644031))).map Grid.toRows)
private def box11133_5_gram30_run0 : Option (Grid 12) := box11133_5_gram30_run0Rows.map Grid.ofRows
private theorem box11133_5_gram30_run0_eq : (box11133_5_gram28_right.bind (run row11133Orientation.signs 3 0x432032644031)) = box11133_5_gram30_run0 := by decide +kernel

private theorem box11133_5_gram30_run : box11133_5_gram28_right.bind (run row11133Orientation.signs 3 0x432032644031) = box11133_5_gram30_run0 :=
  box11133_5_gram30_run0_eq

def box11133_5_gram30 : Tree 12 := .close 3 0x432032644031
private theorem box11133_5_gram30_checked : box11133_5_gram30.checkToFrom row11133Orientation.signs (fun _ => false) box11133_5_gram28_right = true :=
  Tree.checkToFrom_close_eq box11133_5_gram30_run (by decide +kernel)

def box11133_5_gram28 : Tree 12 := .split 1 0x9364 3 4 (32656511614480) box11133_5_gram29 box11133_5_gram30
private theorem box11133_5_gram28_checked : box11133_5_gram28.checkToFrom row11133Orientation.signs (fun _ => false) box11133_5_gram27_left = true :=
  Tree.checkToFrom_split_eq box11133_5_gram28_run box11133_5_gram28_left_eq box11133_5_gram28_right_eq box11133_5_gram29_checked box11133_5_gram30_checked

private def box11133_5_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_5_gram27_right.bind (run row11133Orientation.signs 21 0x6372321072baa2b5b2a57263a243b271b72121303210a2b57263b142b271b7212130a397936432647263))).map Grid.toRows)
private def box11133_5_gram31_run0 : Option (Grid 12) := box11133_5_gram31_run0Rows.map Grid.ofRows
private theorem box11133_5_gram31_run0_eq : (box11133_5_gram27_right.bind (run row11133Orientation.signs 21 0x6372321072baa2b5b2a57263a243b271b72121303210a2b57263b142b271b7212130a397936432647263)) = box11133_5_gram31_run0 := by decide +kernel

private theorem box11133_5_gram31_run : box11133_5_gram27_right.bind (run row11133Orientation.signs 21 0x6372321072baa2b5b2a57263a243b271b72121303210a2b57263b142b271b7212130a397936432647263) = box11133_5_gram31_run0 :=
  box11133_5_gram31_run0_eq

def box11133_5_gram31 : Tree 12 := .close 21 0x6372321072baa2b5b2a57263a243b271b72121303210a2b57263b142b271b7212130a397936432647263
private theorem box11133_5_gram31_checked : box11133_5_gram31.checkToFrom row11133Orientation.signs (fun _ => false) box11133_5_gram27_right = true :=
  Tree.checkToFrom_close_eq box11133_5_gram31_run (by decide +kernel)

def box11133_5_gram27 : Tree 12 := .split 8 0xb1422130b183b143b342324032644031 3 6 (128362152560774) box11133_5_gram28 box11133_5_gram31
private theorem box11133_5_gram27_checked : box11133_5_gram27.checkToFrom row11133Orientation.signs (fun _ => false) box11133_5_gram26_left = true :=
  Tree.checkToFrom_split_eq box11133_5_gram27_run box11133_5_gram27_left_eq box11133_5_gram27_right_eq box11133_5_gram28_checked box11133_5_gram31_checked

private def box11133_5_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_5_gram26_right.bind (run row11133Orientation.signs 3 0x432032644031))).map Grid.toRows)
private def box11133_5_gram32_run0 : Option (Grid 12) := box11133_5_gram32_run0Rows.map Grid.ofRows
private theorem box11133_5_gram32_run0_eq : (box11133_5_gram26_right.bind (run row11133Orientation.signs 3 0x432032644031)) = box11133_5_gram32_run0 := by decide +kernel

private theorem box11133_5_gram32_run : box11133_5_gram26_right.bind (run row11133Orientation.signs 3 0x432032644031) = box11133_5_gram32_run0 :=
  box11133_5_gram32_run0_eq

def box11133_5_gram32 : Tree 12 := .close 3 0x432032644031
private theorem box11133_5_gram32_checked : box11133_5_gram32.checkToFrom row11133Orientation.signs (fun _ => false) box11133_5_gram26_right = true :=
  Tree.checkToFrom_close_eq box11133_5_gram32_run (by decide +kernel)

def box11133_5_gram26 : Tree 12 := .split 2 0xa3768163 3 4 (46329468991274) box11133_5_gram27 box11133_5_gram32
private theorem box11133_5_gram26_checked : box11133_5_gram26.checkToFrom row11133Orientation.signs (fun _ => false) box11133_5_gram25_left = true :=
  Tree.checkToFrom_split_eq box11133_5_gram26_run box11133_5_gram26_left_eq box11133_5_gram26_right_eq box11133_5_gram27_checked box11133_5_gram32_checked

private def box11133_5_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_5_gram25_right.bind (run row11133Orientation.signs 25 0x2153537251727261213053203210509732647063904390625062514260329241324140314321213032109364326460839163))).map Grid.toRows)
private def box11133_5_gram33_run0 : Option (Grid 12) := box11133_5_gram33_run0Rows.map Grid.ofRows
private theorem box11133_5_gram33_run0_eq : (box11133_5_gram25_right.bind (run row11133Orientation.signs 25 0x2153537251727261213053203210509732647063904390625062514260329241324140314321213032109364326460839163)) = box11133_5_gram33_run0 := by decide +kernel

private theorem box11133_5_gram33_run : box11133_5_gram25_right.bind (run row11133Orientation.signs 25 0x2153537251727261213053203210509732647063904390625062514260329241324140314321213032109364326460839163) = box11133_5_gram33_run0 :=
  box11133_5_gram33_run0_eq

def box11133_5_gram33 : Tree 12 := .close 25 0x2153537251727261213053203210509732647063904390625062514260329241324140314321213032109364326460839163
private theorem box11133_5_gram33_checked : box11133_5_gram33.checkToFrom row11133Orientation.signs (fun _ => false) box11133_5_gram25_right = true :=
  Tree.checkToFrom_close_eq box11133_5_gram33_run (by decide +kernel)

def box11133_5_gram25 : Tree 12 := .split 5 0x21303210213063943264 3 6 (144230278712650) box11133_5_gram26 box11133_5_gram33
private theorem box11133_5_gram25_checked : box11133_5_gram25.checkToFrom row11133Orientation.signs (fun _ => false) box11133_5_gram24_left = true :=
  Tree.checkToFrom_split_eq box11133_5_gram25_run box11133_5_gram25_left_eq box11133_5_gram25_right_eq box11133_5_gram26_checked box11133_5_gram33_checked

private def box11133_5_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_5_gram24_right.bind (run row11133Orientation.signs 2 0x31203264))).map Grid.toRows)
private def box11133_5_gram34_run0 : Option (Grid 12) := box11133_5_gram34_run0Rows.map Grid.ofRows
private theorem box11133_5_gram34_run0_eq : (box11133_5_gram24_right.bind (run row11133Orientation.signs 2 0x31203264)) = box11133_5_gram34_run0 := by decide +kernel

private theorem box11133_5_gram34_run : box11133_5_gram24_right.bind (run row11133Orientation.signs 2 0x31203264) = box11133_5_gram34_run0 :=
  box11133_5_gram34_run0_eq

def box11133_5_gram34 : Tree 12 := .close 2 0x31203264
private theorem box11133_5_gram34_checked : box11133_5_gram34.checkToFrom row11133Orientation.signs (fun _ => false) box11133_5_gram24_right = true :=
  Tree.checkToFrom_close_eq box11133_5_gram34_run (by decide +kernel)

def box11133_5_gram24 : Tree 12 := .split 2 0xa6434361 3 4 (73675383744862) box11133_5_gram25 box11133_5_gram34
private theorem box11133_5_gram24_checked : box11133_5_gram24.checkToFrom row11133Orientation.signs (fun _ => false) box11133_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box11133_5_gram24_run box11133_5_gram24_left_eq box11133_5_gram24_right_eq box11133_5_gram25_checked box11133_5_gram34_checked

def box11133_5_gram0 : Tree 12 := .split 11 0xb2a5a2b5b2a5a2b5b2a5a2b5b2a5a2b5b2a595a7a2b5 3 6 (112494026408898) box11133_5_gram1 box11133_5_gram24
private theorem box11133_5_gram0_checked : box11133_5_gram0.checkToFrom row11133Orientation.signs (fun _ => false) box11133_5_start = true :=
  Tree.checkToFrom_split_eq box11133_5_gram0_run box11133_5_gram0_left_eq box11133_5_gram0_right_eq box11133_5_gram1_checked box11133_5_gram24_checked

def box11133_5 : CoherenceTree 12 := .box box11133_5_gram0

theorem box11133_5_checked : box11133_5.withAngles row11133Pattern row11133Orientation.signs row11133Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11133Pattern) (s := row11133Orientation.signs) (cuts := row11133Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box11133_5_gram0)
    box11133_5_start_eq box11133_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
