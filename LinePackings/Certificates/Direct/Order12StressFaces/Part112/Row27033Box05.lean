module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27033Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27033Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27033 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27033_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27033Pattern row27033Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box27033_5_start : Option (Grid 12) := box27033_5_startRows.map Grid.ofRows
private theorem box27033_5_start_eq : (some (angleStart row27033Pattern row27033Cuts (205635062673177, 206004498580110))) = box27033_5_start := by decide +kernel

private def box27033_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_5_start.bind (run row27033Orientation.signs 11 0x21303210549193419041213092b77195915476b25491))).map Grid.toRows)
private def box27033_5_gram0_run0 : Option (Grid 12) := box27033_5_gram0_run0Rows.map Grid.ofRows
private theorem box27033_5_gram0_run0_eq : (box27033_5_start.bind (run row27033Orientation.signs 11 0x21303210549193419041213092b77195915476b25491)) = box27033_5_gram0_run0 := by decide +kernel

private theorem box27033_5_gram0_run : box27033_5_start.bind (run row27033Orientation.signs 11 0x21303210549193419041213092b77195915476b25491) = box27033_5_gram0_run0 :=
  box27033_5_gram0_run0_eq

private def box27033_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_5_gram0_run0 0 0 0 7 (112494026408898) false).map Grid.toRows)
private def box27033_5_gram0_left : Option (Grid 12) := box27033_5_gram0_leftRows.map Grid.ofRows
private theorem box27033_5_gram0_left_eq : splitChild? row27033Orientation.signs box27033_5_gram0_run0 0 0 0 7 (112494026408898) false = box27033_5_gram0_left := by decide +kernel

private def box27033_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_5_gram0_run0 0 0 0 7 (112494026408898) true).map Grid.toRows)
private def box27033_5_gram0_right : Option (Grid 12) := box27033_5_gram0_rightRows.map Grid.ofRows
private theorem box27033_5_gram0_right_eq : splitChild? row27033Orientation.signs box27033_5_gram0_run0 0 0 0 7 (112494026408898) true = box27033_5_gram0_right := by decide +kernel

private theorem box27033_5_gram1_run : box27033_5_gram0_left.bind (run row27033Orientation.signs 0 0x0) = box27033_5_gram0_left :=
  run_from_zero row27033Orientation.signs 0 box27033_5_gram0_left

private def box27033_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_5_gram0_left 0 0 4 7 (-116895269938491) false).map Grid.toRows)
private def box27033_5_gram1_left : Option (Grid 12) := box27033_5_gram1_leftRows.map Grid.ofRows
private theorem box27033_5_gram1_left_eq : splitChild? row27033Orientation.signs box27033_5_gram0_left 0 0 4 7 (-116895269938491) false = box27033_5_gram1_left := by decide +kernel

private def box27033_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_5_gram0_left 0 0 4 7 (-116895269938491) true).map Grid.toRows)
private def box27033_5_gram1_right : Option (Grid 12) := box27033_5_gram1_rightRows.map Grid.ofRows
private theorem box27033_5_gram1_right_eq : splitChild? row27033Orientation.signs box27033_5_gram0_left 0 0 4 7 (-116895269938491) true = box27033_5_gram1_right := by decide +kernel

private theorem box27033_5_gram2_run : box27033_5_gram1_left.bind (run row27033Orientation.signs 0 0x0) = box27033_5_gram1_left :=
  run_from_zero row27033Orientation.signs 0 box27033_5_gram1_left

private def box27033_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_5_gram1_left 0 0 0 7 (65738790323292) false).map Grid.toRows)
private def box27033_5_gram2_left : Option (Grid 12) := box27033_5_gram2_leftRows.map Grid.ofRows
private theorem box27033_5_gram2_left_eq : splitChild? row27033Orientation.signs box27033_5_gram1_left 0 0 0 7 (65738790323292) false = box27033_5_gram2_left := by decide +kernel

private def box27033_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_5_gram1_left 0 0 0 7 (65738790323292) true).map Grid.toRows)
private def box27033_5_gram2_right : Option (Grid 12) := box27033_5_gram2_rightRows.map Grid.ofRows
private theorem box27033_5_gram2_right_eq : splitChild? row27033Orientation.signs box27033_5_gram1_left 0 0 0 7 (65738790323292) true = box27033_5_gram2_right := by decide +kernel

private def box27033_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_5_gram2_left.bind (run row27033Orientation.signs 1 0x4270))).map Grid.toRows)
private def box27033_5_gram3_run0 : Option (Grid 12) := box27033_5_gram3_run0Rows.map Grid.ofRows
private theorem box27033_5_gram3_run0_eq : (box27033_5_gram2_left.bind (run row27033Orientation.signs 1 0x4270)) = box27033_5_gram3_run0 := by decide +kernel

private theorem box27033_5_gram3_run : box27033_5_gram2_left.bind (run row27033Orientation.signs 1 0x4270) = box27033_5_gram3_run0 :=
  box27033_5_gram3_run0_eq

private def box27033_5_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_5_gram3_run0 0 0 4 7 (-161449884259301) false).map Grid.toRows)
private def box27033_5_gram3_left : Option (Grid 12) := box27033_5_gram3_leftRows.map Grid.ofRows
private theorem box27033_5_gram3_left_eq : splitChild? row27033Orientation.signs box27033_5_gram3_run0 0 0 4 7 (-161449884259301) false = box27033_5_gram3_left := by decide +kernel

private def box27033_5_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_5_gram3_run0 0 0 4 7 (-161449884259301) true).map Grid.toRows)
private def box27033_5_gram3_right : Option (Grid 12) := box27033_5_gram3_rightRows.map Grid.ofRows
private theorem box27033_5_gram3_right_eq : splitChild? row27033Orientation.signs box27033_5_gram3_run0 0 0 4 7 (-161449884259301) true = box27033_5_gram3_right := by decide +kernel

private def box27033_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_5_gram3_left.bind (run row27033Orientation.signs 1 0x7394))).map Grid.toRows)
private def box27033_5_gram4_run0 : Option (Grid 12) := box27033_5_gram4_run0Rows.map Grid.ofRows
private theorem box27033_5_gram4_run0_eq : (box27033_5_gram3_left.bind (run row27033Orientation.signs 1 0x7394)) = box27033_5_gram4_run0 := by decide +kernel

private theorem box27033_5_gram4_run : box27033_5_gram3_left.bind (run row27033Orientation.signs 1 0x7394) = box27033_5_gram4_run0 :=
  box27033_5_gram4_run0_eq

private def box27033_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_5_gram4_run0 0 0 0 7 (42361172280489) false).map Grid.toRows)
private def box27033_5_gram4_left : Option (Grid 12) := box27033_5_gram4_leftRows.map Grid.ofRows
private theorem box27033_5_gram4_left_eq : splitChild? row27033Orientation.signs box27033_5_gram4_run0 0 0 0 7 (42361172280489) false = box27033_5_gram4_left := by decide +kernel

private def box27033_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_5_gram4_run0 0 0 0 7 (42361172280489) true).map Grid.toRows)
private def box27033_5_gram4_right : Option (Grid 12) := box27033_5_gram4_rightRows.map Grid.ofRows
private theorem box27033_5_gram4_right_eq : splitChild? row27033Orientation.signs box27033_5_gram4_run0 0 0 0 7 (42361172280489) true = box27033_5_gram4_right := by decide +kernel

private def box27033_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_5_gram4_left.bind (run row27033Orientation.signs 19 0x4297759676406072764060727640607276406072764060727640607276406072764060727640))).map Grid.toRows)
private def box27033_5_gram5_run0 : Option (Grid 12) := box27033_5_gram5_run0Rows.map Grid.ofRows
private theorem box27033_5_gram5_run0_eq : (box27033_5_gram4_left.bind (run row27033Orientation.signs 19 0x4297759676406072764060727640607276406072764060727640607276406072764060727640)) = box27033_5_gram5_run0 := by decide +kernel

private theorem box27033_5_gram5_run : box27033_5_gram4_left.bind (run row27033Orientation.signs 19 0x4297759676406072764060727640607276406072764060727640607276406072764060727640) = box27033_5_gram5_run0 :=
  box27033_5_gram5_run0_eq

private def box27033_5_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_5_gram5_run0 0 0 4 7 (-183727191419706) false).map Grid.toRows)
private def box27033_5_gram5_left : Option (Grid 12) := box27033_5_gram5_leftRows.map Grid.ofRows
private theorem box27033_5_gram5_left_eq : splitChild? row27033Orientation.signs box27033_5_gram5_run0 0 0 4 7 (-183727191419706) false = box27033_5_gram5_left := by decide +kernel

private def box27033_5_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_5_gram5_run0 0 0 4 7 (-183727191419706) true).map Grid.toRows)
private def box27033_5_gram5_right : Option (Grid 12) := box27033_5_gram5_rightRows.map Grid.ofRows
private theorem box27033_5_gram5_right_eq : splitChild? row27033Orientation.signs box27033_5_gram5_run0 0 0 4 7 (-183727191419706) true = box27033_5_gram5_right := by decide +kernel

private def box27033_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_5_gram5_left.bind (run row27033Orientation.signs 14 0x71959174756363726371327076407340714061407194735460424270))).map Grid.toRows)
private def box27033_5_gram6_run0 : Option (Grid 12) := box27033_5_gram6_run0Rows.map Grid.ofRows
private theorem box27033_5_gram6_run0_eq : (box27033_5_gram5_left.bind (run row27033Orientation.signs 14 0x71959174756363726371327076407340714061407194735460424270)) = box27033_5_gram6_run0 := by decide +kernel

private theorem box27033_5_gram6_run : box27033_5_gram5_left.bind (run row27033Orientation.signs 14 0x71959174756363726371327076407340714061407194735460424270) = box27033_5_gram6_run0 :=
  box27033_5_gram6_run0_eq

def box27033_5_gram6 : Tree 12 := .close 14 0x71959174756363726371327076407340714061407194735460424270
private theorem box27033_5_gram6_checked : box27033_5_gram6.checkToFrom row27033Orientation.signs (fun _ => false) box27033_5_gram5_left = true :=
  Tree.checkToFrom_close_eq box27033_5_gram6_run (by decide +kernel)

private def box27033_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_5_gram5_right.bind (run row27033Orientation.signs 5 0x64204297927660747640))).map Grid.toRows)
private def box27033_5_gram7_run0 : Option (Grid 12) := box27033_5_gram7_run0Rows.map Grid.ofRows
private theorem box27033_5_gram7_run0_eq : (box27033_5_gram5_right.bind (run row27033Orientation.signs 5 0x64204297927660747640)) = box27033_5_gram7_run0 := by decide +kernel

private theorem box27033_5_gram7_run : box27033_5_gram5_right.bind (run row27033Orientation.signs 5 0x64204297927660747640) = box27033_5_gram7_run0 :=
  box27033_5_gram7_run0_eq

def box27033_5_gram7 : Tree 12 := .close 5 0x64204297927660747640
private theorem box27033_5_gram7_checked : box27033_5_gram7.checkToFrom row27033Orientation.signs (fun _ => false) box27033_5_gram5_right = true :=
  Tree.checkToFrom_close_eq box27033_5_gram7_run (by decide +kernel)

def box27033_5_gram5 : Tree 12 := .split 19 0x4297759676406072764060727640607276406072764060727640607276406072764060727640 4 7 (-183727191419706) box27033_5_gram6 box27033_5_gram7
private theorem box27033_5_gram5_checked : box27033_5_gram5.checkToFrom row27033Orientation.signs (fun _ => false) box27033_5_gram4_left = true :=
  Tree.checkToFrom_split_eq box27033_5_gram5_run box27033_5_gram5_left_eq box27033_5_gram5_right_eq box27033_5_gram6_checked box27033_5_gram7_checked

private def box27033_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_5_gram4_right.bind (run row27033Orientation.signs 11 0x91409130931090749076607276406072764090726072))).map Grid.toRows)
private def box27033_5_gram8_run0 : Option (Grid 12) := box27033_5_gram8_run0Rows.map Grid.ofRows
private theorem box27033_5_gram8_run0_eq : (box27033_5_gram4_right.bind (run row27033Orientation.signs 11 0x91409130931090749076607276406072764090726072)) = box27033_5_gram8_run0 := by decide +kernel

private theorem box27033_5_gram8_run : box27033_5_gram4_right.bind (run row27033Orientation.signs 11 0x91409130931090749076607276406072764090726072) = box27033_5_gram8_run0 :=
  box27033_5_gram8_run0_eq

def box27033_5_gram8 : Tree 12 := .close 11 0x91409130931090749076607276406072764090726072
private theorem box27033_5_gram8_checked : box27033_5_gram8.checkToFrom row27033Orientation.signs (fun _ => false) box27033_5_gram4_right = true :=
  Tree.checkToFrom_close_eq box27033_5_gram8_run (by decide +kernel)

def box27033_5_gram4 : Tree 12 := .split 1 0x7394 0 7 (42361172280489) box27033_5_gram5 box27033_5_gram8
private theorem box27033_5_gram4_checked : box27033_5_gram4.checkToFrom row27033Orientation.signs (fun _ => false) box27033_5_gram3_left = true :=
  Tree.checkToFrom_split_eq box27033_5_gram4_run box27033_5_gram4_left_eq box27033_5_gram4_right_eq box27033_5_gram5_checked box27033_5_gram8_checked

private def box27033_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_5_gram3_right.bind (run row27033Orientation.signs 8 0x60726042764064204297607460727640))).map Grid.toRows)
private def box27033_5_gram9_run0 : Option (Grid 12) := box27033_5_gram9_run0Rows.map Grid.ofRows
private theorem box27033_5_gram9_run0_eq : (box27033_5_gram3_right.bind (run row27033Orientation.signs 8 0x60726042764064204297607460727640)) = box27033_5_gram9_run0 := by decide +kernel

private theorem box27033_5_gram9_run : box27033_5_gram3_right.bind (run row27033Orientation.signs 8 0x60726042764064204297607460727640) = box27033_5_gram9_run0 :=
  box27033_5_gram9_run0_eq

def box27033_5_gram9 : Tree 12 := .close 8 0x60726042764064204297607460727640
private theorem box27033_5_gram9_checked : box27033_5_gram9.checkToFrom row27033Orientation.signs (fun _ => false) box27033_5_gram3_right = true :=
  Tree.checkToFrom_close_eq box27033_5_gram9_run (by decide +kernel)

def box27033_5_gram3 : Tree 12 := .split 1 0x4270 4 7 (-161449884259301) box27033_5_gram4 box27033_5_gram9
private theorem box27033_5_gram3_checked : box27033_5_gram3.checkToFrom row27033Orientation.signs (fun _ => false) box27033_5_gram2_left = true :=
  Tree.checkToFrom_split_eq box27033_5_gram3_run box27033_5_gram3_left_eq box27033_5_gram3_right_eq box27033_5_gram4_checked box27033_5_gram9_checked

private def box27033_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_5_gram2_right.bind (run row27033Orientation.signs 2 0x60727320))).map Grid.toRows)
private def box27033_5_gram10_run0 : Option (Grid 12) := box27033_5_gram10_run0Rows.map Grid.ofRows
private theorem box27033_5_gram10_run0_eq : (box27033_5_gram2_right.bind (run row27033Orientation.signs 2 0x60727320)) = box27033_5_gram10_run0 := by decide +kernel

private theorem box27033_5_gram10_run : box27033_5_gram2_right.bind (run row27033Orientation.signs 2 0x60727320) = box27033_5_gram10_run0 :=
  box27033_5_gram10_run0_eq

private def box27033_5_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_5_gram10_run0 0 0 4 7 (-161449884259301) false).map Grid.toRows)
private def box27033_5_gram10_left : Option (Grid 12) := box27033_5_gram10_leftRows.map Grid.ofRows
private theorem box27033_5_gram10_left_eq : splitChild? row27033Orientation.signs box27033_5_gram10_run0 0 0 4 7 (-161449884259301) false = box27033_5_gram10_left := by decide +kernel

private def box27033_5_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_5_gram10_run0 0 0 4 7 (-161449884259301) true).map Grid.toRows)
private def box27033_5_gram10_right : Option (Grid 12) := box27033_5_gram10_rightRows.map Grid.ofRows
private theorem box27033_5_gram10_right_eq : splitChild? row27033Orientation.signs box27033_5_gram10_run0 0 0 4 7 (-161449884259301) true = box27033_5_gram10_right := by decide +kernel

private def box27033_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_5_gram10_left.bind (run row27033Orientation.signs 1 0x7194))).map Grid.toRows)
private def box27033_5_gram11_run0 : Option (Grid 12) := box27033_5_gram11_run0Rows.map Grid.ofRows
private theorem box27033_5_gram11_run0_eq : (box27033_5_gram10_left.bind (run row27033Orientation.signs 1 0x7194)) = box27033_5_gram11_run0 := by decide +kernel

private theorem box27033_5_gram11_run : box27033_5_gram10_left.bind (run row27033Orientation.signs 1 0x7194) = box27033_5_gram11_run0 :=
  box27033_5_gram11_run0_eq

private def box27033_5_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_5_gram11_run0 0 0 0 7 (89116408366095) false).map Grid.toRows)
private def box27033_5_gram11_left : Option (Grid 12) := box27033_5_gram11_leftRows.map Grid.ofRows
private theorem box27033_5_gram11_left_eq : splitChild? row27033Orientation.signs box27033_5_gram11_run0 0 0 0 7 (89116408366095) false = box27033_5_gram11_left := by decide +kernel

private def box27033_5_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_5_gram11_run0 0 0 0 7 (89116408366095) true).map Grid.toRows)
private def box27033_5_gram11_right : Option (Grid 12) := box27033_5_gram11_rightRows.map Grid.ofRows
private theorem box27033_5_gram11_right_eq : splitChild? row27033Orientation.signs box27033_5_gram11_run0 0 0 0 7 (89116408366095) true = box27033_5_gram11_right := by decide +kernel

private def box27033_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_5_gram11_left.bind (run row27033Orientation.signs 17 0xb07373b2b372b0727340321073949364b06221606340614063206072327076407340))).map Grid.toRows)
private def box27033_5_gram12_run0 : Option (Grid 12) := box27033_5_gram12_run0Rows.map Grid.ofRows
private theorem box27033_5_gram12_run0_eq : (box27033_5_gram11_left.bind (run row27033Orientation.signs 17 0xb07373b2b372b0727340321073949364b06221606340614063206072327076407340)) = box27033_5_gram12_run0 := by decide +kernel

private theorem box27033_5_gram12_run : box27033_5_gram11_left.bind (run row27033Orientation.signs 17 0xb07373b2b372b0727340321073949364b06221606340614063206072327076407340) = box27033_5_gram12_run0 :=
  box27033_5_gram12_run0_eq

def box27033_5_gram12 : Tree 12 := .close 17 0xb07373b2b372b0727340321073949364b06221606340614063206072327076407340
private theorem box27033_5_gram12_checked : box27033_5_gram12.checkToFrom row27033Orientation.signs (fun _ => false) box27033_5_gram11_left = true :=
  Tree.checkToFrom_close_eq box27033_5_gram12_run (by decide +kernel)

private def box27033_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_5_gram11_right.bind (run row27033Orientation.signs 2 0xb0629072))).map Grid.toRows)
private def box27033_5_gram13_run0 : Option (Grid 12) := box27033_5_gram13_run0Rows.map Grid.ofRows
private theorem box27033_5_gram13_run0_eq : (box27033_5_gram11_right.bind (run row27033Orientation.signs 2 0xb0629072)) = box27033_5_gram13_run0 := by decide +kernel

private theorem box27033_5_gram13_run : box27033_5_gram11_right.bind (run row27033Orientation.signs 2 0xb0629072) = box27033_5_gram13_run0 :=
  box27033_5_gram13_run0_eq

private def box27033_5_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_5_gram13_run0 0 0 4 7 (-183727191419706) false).map Grid.toRows)
private def box27033_5_gram13_left : Option (Grid 12) := box27033_5_gram13_leftRows.map Grid.ofRows
private theorem box27033_5_gram13_left_eq : splitChild? row27033Orientation.signs box27033_5_gram13_run0 0 0 4 7 (-183727191419706) false = box27033_5_gram13_left := by decide +kernel

private def box27033_5_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_5_gram13_run0 0 0 4 7 (-183727191419706) true).map Grid.toRows)
private def box27033_5_gram13_right : Option (Grid 12) := box27033_5_gram13_rightRows.map Grid.ofRows
private theorem box27033_5_gram13_right_eq : splitChild? row27033Orientation.signs box27033_5_gram13_run0 0 0 4 7 (-183727191419706) true = box27033_5_gram13_right := by decide +kernel

private def box27033_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_5_gram13_left.bind (run row27033Orientation.signs 10 0xb07373b2b372b072b73232707340734171407194))).map Grid.toRows)
private def box27033_5_gram14_run0 : Option (Grid 12) := box27033_5_gram14_run0Rows.map Grid.ofRows
private theorem box27033_5_gram14_run0_eq : (box27033_5_gram13_left.bind (run row27033Orientation.signs 10 0xb07373b2b372b072b73232707340734171407194)) = box27033_5_gram14_run0 := by decide +kernel

private theorem box27033_5_gram14_run : box27033_5_gram13_left.bind (run row27033Orientation.signs 10 0xb07373b2b372b072b73232707340734171407194) = box27033_5_gram14_run0 :=
  box27033_5_gram14_run0_eq

def box27033_5_gram14 : Tree 12 := .close 10 0xb07373b2b372b072b73232707340734171407194
private theorem box27033_5_gram14_checked : box27033_5_gram14.checkToFrom row27033Orientation.signs (fun _ => false) box27033_5_gram13_left = true :=
  Tree.checkToFrom_close_eq box27033_5_gram14_run (by decide +kernel)

private def box27033_5_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_5_gram13_right.bind (run row27033Orientation.signs 4 0x1094917490747140))).map Grid.toRows)
private def box27033_5_gram15_run0 : Option (Grid 12) := box27033_5_gram15_run0Rows.map Grid.ofRows
private theorem box27033_5_gram15_run0_eq : (box27033_5_gram13_right.bind (run row27033Orientation.signs 4 0x1094917490747140)) = box27033_5_gram15_run0 := by decide +kernel

private theorem box27033_5_gram15_run : box27033_5_gram13_right.bind (run row27033Orientation.signs 4 0x1094917490747140) = box27033_5_gram15_run0 :=
  box27033_5_gram15_run0_eq

def box27033_5_gram15 : Tree 12 := .close 4 0x1094917490747140
private theorem box27033_5_gram15_checked : box27033_5_gram15.checkToFrom row27033Orientation.signs (fun _ => false) box27033_5_gram13_right = true :=
  Tree.checkToFrom_close_eq box27033_5_gram15_run (by decide +kernel)

def box27033_5_gram13 : Tree 12 := .split 2 0xb0629072 4 7 (-183727191419706) box27033_5_gram14 box27033_5_gram15
private theorem box27033_5_gram13_checked : box27033_5_gram13.checkToFrom row27033Orientation.signs (fun _ => false) box27033_5_gram11_right = true :=
  Tree.checkToFrom_split_eq box27033_5_gram13_run box27033_5_gram13_left_eq box27033_5_gram13_right_eq box27033_5_gram14_checked box27033_5_gram15_checked

def box27033_5_gram11 : Tree 12 := .split 1 0x7194 0 7 (89116408366095) box27033_5_gram12 box27033_5_gram13
private theorem box27033_5_gram11_checked : box27033_5_gram11.checkToFrom row27033Orientation.signs (fun _ => false) box27033_5_gram10_left = true :=
  Tree.checkToFrom_split_eq box27033_5_gram11_run box27033_5_gram11_left_eq box27033_5_gram11_right_eq box27033_5_gram12_checked box27033_5_gram13_checked

private def box27033_5_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_5_gram10_right.bind (run row27033Orientation.signs 17 0x10323241423142703270746021607340614042979276607470647354607275627640))).map Grid.toRows)
private def box27033_5_gram16_run0 : Option (Grid 12) := box27033_5_gram16_run0Rows.map Grid.ofRows
private theorem box27033_5_gram16_run0_eq : (box27033_5_gram10_right.bind (run row27033Orientation.signs 17 0x10323241423142703270746021607340614042979276607470647354607275627640)) = box27033_5_gram16_run0 := by decide +kernel

private theorem box27033_5_gram16_run : box27033_5_gram10_right.bind (run row27033Orientation.signs 17 0x10323241423142703270746021607340614042979276607470647354607275627640) = box27033_5_gram16_run0 :=
  box27033_5_gram16_run0_eq

def box27033_5_gram16 : Tree 12 := .close 17 0x10323241423142703270746021607340614042979276607470647354607275627640
private theorem box27033_5_gram16_checked : box27033_5_gram16.checkToFrom row27033Orientation.signs (fun _ => false) box27033_5_gram10_right = true :=
  Tree.checkToFrom_close_eq box27033_5_gram16_run (by decide +kernel)

def box27033_5_gram10 : Tree 12 := .split 2 0x60727320 4 7 (-161449884259301) box27033_5_gram11 box27033_5_gram16
private theorem box27033_5_gram10_checked : box27033_5_gram10.checkToFrom row27033Orientation.signs (fun _ => false) box27033_5_gram2_right = true :=
  Tree.checkToFrom_split_eq box27033_5_gram10_run box27033_5_gram10_left_eq box27033_5_gram10_right_eq box27033_5_gram11_checked box27033_5_gram16_checked

def box27033_5_gram2 : Tree 12 := .split 0 0x0 0 7 (65738790323292) box27033_5_gram3 box27033_5_gram10
private theorem box27033_5_gram2_checked : box27033_5_gram2.checkToFrom row27033Orientation.signs (fun _ => false) box27033_5_gram1_left = true :=
  Tree.checkToFrom_split_eq box27033_5_gram2_run box27033_5_gram2_left_eq box27033_5_gram2_right_eq box27033_5_gram3_checked box27033_5_gram10_checked

private def box27033_5_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_5_gram1_right.bind (run row27033Orientation.signs 6 0x706460727640607460727640))).map Grid.toRows)
private def box27033_5_gram17_run0 : Option (Grid 12) := box27033_5_gram17_run0Rows.map Grid.ofRows
private theorem box27033_5_gram17_run0_eq : (box27033_5_gram1_right.bind (run row27033Orientation.signs 6 0x706460727640607460727640)) = box27033_5_gram17_run0 := by decide +kernel

private theorem box27033_5_gram17_run : box27033_5_gram1_right.bind (run row27033Orientation.signs 6 0x706460727640607460727640) = box27033_5_gram17_run0 :=
  box27033_5_gram17_run0_eq

def box27033_5_gram17 : Tree 12 := .close 6 0x706460727640607460727640
private theorem box27033_5_gram17_checked : box27033_5_gram17.checkToFrom row27033Orientation.signs (fun _ => false) box27033_5_gram1_right = true :=
  Tree.checkToFrom_close_eq box27033_5_gram17_run (by decide +kernel)

def box27033_5_gram1 : Tree 12 := .split 0 0x0 4 7 (-116895269938491) box27033_5_gram2 box27033_5_gram17
private theorem box27033_5_gram1_checked : box27033_5_gram1.checkToFrom row27033Orientation.signs (fun _ => false) box27033_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box27033_5_gram1_run box27033_5_gram1_left_eq box27033_5_gram1_right_eq box27033_5_gram2_checked box27033_5_gram17_checked

private def box27033_5_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_5_gram0_right.bind (run row27033Orientation.signs 9 0x93646340b1406310b072b062614060727320))).map Grid.toRows)
private def box27033_5_gram18_run0 : Option (Grid 12) := box27033_5_gram18_run0Rows.map Grid.ofRows
private theorem box27033_5_gram18_run0_eq : (box27033_5_gram0_right.bind (run row27033Orientation.signs 9 0x93646340b1406310b072b062614060727320)) = box27033_5_gram18_run0 := by decide +kernel

private theorem box27033_5_gram18_run : box27033_5_gram0_right.bind (run row27033Orientation.signs 9 0x93646340b1406310b072b062614060727320) = box27033_5_gram18_run0 :=
  box27033_5_gram18_run0_eq

private def box27033_5_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_5_gram18_run0 0 0 4 7 (-116895269938491) false).map Grid.toRows)
private def box27033_5_gram18_left : Option (Grid 12) := box27033_5_gram18_leftRows.map Grid.ofRows
private theorem box27033_5_gram18_left_eq : splitChild? row27033Orientation.signs box27033_5_gram18_run0 0 0 4 7 (-116895269938491) false = box27033_5_gram18_left := by decide +kernel

private def box27033_5_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_5_gram18_run0 0 0 4 7 (-116895269938491) true).map Grid.toRows)
private def box27033_5_gram18_right : Option (Grid 12) := box27033_5_gram18_rightRows.map Grid.ofRows
private theorem box27033_5_gram18_right_eq : splitChild? row27033Orientation.signs box27033_5_gram18_run0 0 0 4 7 (-116895269938491) true = box27033_5_gram18_right := by decide +kernel

private def box27033_5_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_5_gram18_left.bind (run row27033Orientation.signs 1 0x7194))).map Grid.toRows)
private def box27033_5_gram19_run0 : Option (Grid 12) := box27033_5_gram19_run0Rows.map Grid.ofRows
private theorem box27033_5_gram19_run0_eq : (box27033_5_gram18_left.bind (run row27033Orientation.signs 1 0x7194)) = box27033_5_gram19_run0 := by decide +kernel

private theorem box27033_5_gram19_run : box27033_5_gram18_left.bind (run row27033Orientation.signs 1 0x7194) = box27033_5_gram19_run0 :=
  box27033_5_gram19_run0_eq

private def box27033_5_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_5_gram19_run0 0 0 0 7 (159249262494504) false).map Grid.toRows)
private def box27033_5_gram19_left : Option (Grid 12) := box27033_5_gram19_leftRows.map Grid.ofRows
private theorem box27033_5_gram19_left_eq : splitChild? row27033Orientation.signs box27033_5_gram19_run0 0 0 0 7 (159249262494504) false = box27033_5_gram19_left := by decide +kernel

private def box27033_5_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_5_gram19_run0 0 0 0 7 (159249262494504) true).map Grid.toRows)
private def box27033_5_gram19_right : Option (Grid 12) := box27033_5_gram19_rightRows.map Grid.ofRows
private theorem box27033_5_gram19_right_eq : splitChild? row27033Orientation.signs box27033_5_gram19_run0 0 0 0 7 (159249262494504) true = box27033_5_gram19_right := by decide +kernel

private def box27033_5_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_5_gram19_left.bind (run row27033Orientation.signs 3 0x634091436072))).map Grid.toRows)
private def box27033_5_gram20_run0 : Option (Grid 12) := box27033_5_gram20_run0Rows.map Grid.ofRows
private theorem box27033_5_gram20_run0_eq : (box27033_5_gram19_left.bind (run row27033Orientation.signs 3 0x634091436072)) = box27033_5_gram20_run0 := by decide +kernel

private theorem box27033_5_gram20_run : box27033_5_gram19_left.bind (run row27033Orientation.signs 3 0x634091436072) = box27033_5_gram20_run0 :=
  box27033_5_gram20_run0_eq

private def box27033_5_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_5_gram20_run0 0 0 4 7 (-161449884259301) false).map Grid.toRows)
private def box27033_5_gram20_left : Option (Grid 12) := box27033_5_gram20_leftRows.map Grid.ofRows
private theorem box27033_5_gram20_left_eq : splitChild? row27033Orientation.signs box27033_5_gram20_run0 0 0 4 7 (-161449884259301) false = box27033_5_gram20_left := by decide +kernel

private def box27033_5_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_5_gram20_run0 0 0 4 7 (-161449884259301) true).map Grid.toRows)
private def box27033_5_gram20_right : Option (Grid 12) := box27033_5_gram20_rightRows.map Grid.ofRows
private theorem box27033_5_gram20_right_eq : splitChild? row27033Orientation.signs box27033_5_gram20_run0 0 0 4 7 (-161449884259301) true = box27033_5_gram20_right := by decide +kernel

private def box27033_5_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_5_gram20_left.bind (run row27033Orientation.signs 9 0xb7323270732032b773647653732032b77364))).map Grid.toRows)
private def box27033_5_gram21_run0 : Option (Grid 12) := box27033_5_gram21_run0Rows.map Grid.ofRows
private theorem box27033_5_gram21_run0_eq : (box27033_5_gram20_left.bind (run row27033Orientation.signs 9 0xb7323270732032b773647653732032b77364)) = box27033_5_gram21_run0 := by decide +kernel

private theorem box27033_5_gram21_run : box27033_5_gram20_left.bind (run row27033Orientation.signs 9 0xb7323270732032b773647653732032b77364) = box27033_5_gram21_run0 :=
  box27033_5_gram21_run0_eq

def box27033_5_gram21 : Tree 12 := .close 9 0xb7323270732032b773647653732032b77364
private theorem box27033_5_gram21_checked : box27033_5_gram21.checkToFrom row27033Orientation.signs (fun _ => false) box27033_5_gram20_left = true :=
  Tree.checkToFrom_close_eq box27033_5_gram21_run (by decide +kernel)

private def box27033_5_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_5_gram20_right.bind (run row27033Orientation.signs 10 0x93b6b39693649341b36063409143607293417640))).map Grid.toRows)
private def box27033_5_gram22_run0 : Option (Grid 12) := box27033_5_gram22_run0Rows.map Grid.ofRows
private theorem box27033_5_gram22_run0_eq : (box27033_5_gram20_right.bind (run row27033Orientation.signs 10 0x93b6b39693649341b36063409143607293417640)) = box27033_5_gram22_run0 := by decide +kernel

private theorem box27033_5_gram22_run : box27033_5_gram20_right.bind (run row27033Orientation.signs 10 0x93b6b39693649341b36063409143607293417640) = box27033_5_gram22_run0 :=
  box27033_5_gram22_run0_eq

def box27033_5_gram22 : Tree 12 := .close 10 0x93b6b39693649341b36063409143607293417640
private theorem box27033_5_gram22_checked : box27033_5_gram22.checkToFrom row27033Orientation.signs (fun _ => false) box27033_5_gram20_right = true :=
  Tree.checkToFrom_close_eq box27033_5_gram22_run (by decide +kernel)

def box27033_5_gram20 : Tree 12 := .split 3 0x634091436072 4 7 (-161449884259301) box27033_5_gram21 box27033_5_gram22
private theorem box27033_5_gram20_checked : box27033_5_gram20.checkToFrom row27033Orientation.signs (fun _ => false) box27033_5_gram19_left = true :=
  Tree.checkToFrom_split_eq box27033_5_gram20_run box27033_5_gram20_left_eq box27033_5_gram20_right_eq box27033_5_gram21_checked box27033_5_gram22_checked

private def box27033_5_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_5_gram19_right.bind (run row27033Orientation.signs 20 0xb721b13021307120321021b7b083b143b472b372423142302130321021b7b1947364914371307320))).map Grid.toRows)
private def box27033_5_gram23_run0 : Option (Grid 12) := box27033_5_gram23_run0Rows.map Grid.ofRows
private theorem box27033_5_gram23_run0_eq : (box27033_5_gram19_right.bind (run row27033Orientation.signs 20 0xb721b13021307120321021b7b083b143b472b372423142302130321021b7b1947364914371307320)) = box27033_5_gram23_run0 := by decide +kernel

private theorem box27033_5_gram23_run : box27033_5_gram19_right.bind (run row27033Orientation.signs 20 0xb721b13021307120321021b7b083b143b472b372423142302130321021b7b1947364914371307320) = box27033_5_gram23_run0 :=
  box27033_5_gram23_run0_eq

def box27033_5_gram23 : Tree 12 := .close 20 0xb721b13021307120321021b7b083b143b472b372423142302130321021b7b1947364914371307320
private theorem box27033_5_gram23_checked : box27033_5_gram23.checkToFrom row27033Orientation.signs (fun _ => false) box27033_5_gram19_right = true :=
  Tree.checkToFrom_close_eq box27033_5_gram23_run (by decide +kernel)

def box27033_5_gram19 : Tree 12 := .split 1 0x7194 0 7 (159249262494504) box27033_5_gram20 box27033_5_gram23
private theorem box27033_5_gram19_checked : box27033_5_gram19.checkToFrom row27033Orientation.signs (fun _ => false) box27033_5_gram18_left = true :=
  Tree.checkToFrom_split_eq box27033_5_gram19_run box27033_5_gram19_left_eq box27033_5_gram19_right_eq box27033_5_gram20_checked box27033_5_gram23_checked

private def box27033_5_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_5_gram18_right.bind (run row27033Orientation.signs 1 0x4297))).map Grid.toRows)
private def box27033_5_gram24_run0 : Option (Grid 12) := box27033_5_gram24_run0Rows.map Grid.ofRows
private theorem box27033_5_gram24_run0_eq : (box27033_5_gram18_right.bind (run row27033Orientation.signs 1 0x4297)) = box27033_5_gram24_run0 := by decide +kernel

private theorem box27033_5_gram24_run : box27033_5_gram18_right.bind (run row27033Orientation.signs 1 0x4297) = box27033_5_gram24_run0 :=
  box27033_5_gram24_run0_eq

private def box27033_5_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_5_gram24_run0 0 0 0 7 (159249262494504) false).map Grid.toRows)
private def box27033_5_gram24_left : Option (Grid 12) := box27033_5_gram24_leftRows.map Grid.ofRows
private theorem box27033_5_gram24_left_eq : splitChild? row27033Orientation.signs box27033_5_gram24_run0 0 0 0 7 (159249262494504) false = box27033_5_gram24_left := by decide +kernel

private def box27033_5_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_5_gram24_run0 0 0 0 7 (159249262494504) true).map Grid.toRows)
private def box27033_5_gram24_right : Option (Grid 12) := box27033_5_gram24_rightRows.map Grid.ofRows
private theorem box27033_5_gram24_right_eq : splitChild? row27033Orientation.signs box27033_5_gram24_run0 0 0 0 7 (159249262494504) true = box27033_5_gram24_right := by decide +kernel

private def box27033_5_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_5_gram24_left.bind (run row27033Orientation.signs 5 0x70656074706250417640))).map Grid.toRows)
private def box27033_5_gram25_run0 : Option (Grid 12) := box27033_5_gram25_run0Rows.map Grid.ofRows
private theorem box27033_5_gram25_run0_eq : (box27033_5_gram24_left.bind (run row27033Orientation.signs 5 0x70656074706250417640)) = box27033_5_gram25_run0 := by decide +kernel

private theorem box27033_5_gram25_run : box27033_5_gram24_left.bind (run row27033Orientation.signs 5 0x70656074706250417640) = box27033_5_gram25_run0 :=
  box27033_5_gram25_run0_eq

def box27033_5_gram25 : Tree 12 := .close 5 0x70656074706250417640
private theorem box27033_5_gram25_checked : box27033_5_gram25.checkToFrom row27033Orientation.signs (fun _ => false) box27033_5_gram24_left = true :=
  Tree.checkToFrom_close_eq box27033_5_gram25_run (by decide +kernel)

private def box27033_5_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_5_gram24_right.bind (run row27033Orientation.signs 14 0x42b742977496b4727642423142302130321021b7b194765371407320))).map Grid.toRows)
private def box27033_5_gram26_run0 : Option (Grid 12) := box27033_5_gram26_run0Rows.map Grid.ofRows
private theorem box27033_5_gram26_run0_eq : (box27033_5_gram24_right.bind (run row27033Orientation.signs 14 0x42b742977496b4727642423142302130321021b7b194765371407320)) = box27033_5_gram26_run0 := by decide +kernel

private theorem box27033_5_gram26_run : box27033_5_gram24_right.bind (run row27033Orientation.signs 14 0x42b742977496b4727642423142302130321021b7b194765371407320) = box27033_5_gram26_run0 :=
  box27033_5_gram26_run0_eq

def box27033_5_gram26 : Tree 12 := .close 14 0x42b742977496b4727642423142302130321021b7b194765371407320
private theorem box27033_5_gram26_checked : box27033_5_gram26.checkToFrom row27033Orientation.signs (fun _ => false) box27033_5_gram24_right = true :=
  Tree.checkToFrom_close_eq box27033_5_gram26_run (by decide +kernel)

def box27033_5_gram24 : Tree 12 := .split 1 0x4297 0 7 (159249262494504) box27033_5_gram25 box27033_5_gram26
private theorem box27033_5_gram24_checked : box27033_5_gram24.checkToFrom row27033Orientation.signs (fun _ => false) box27033_5_gram18_right = true :=
  Tree.checkToFrom_split_eq box27033_5_gram24_run box27033_5_gram24_left_eq box27033_5_gram24_right_eq box27033_5_gram25_checked box27033_5_gram26_checked

def box27033_5_gram18 : Tree 12 := .split 9 0x93646340b1406310b072b062614060727320 4 7 (-116895269938491) box27033_5_gram19 box27033_5_gram24
private theorem box27033_5_gram18_checked : box27033_5_gram18.checkToFrom row27033Orientation.signs (fun _ => false) box27033_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box27033_5_gram18_run box27033_5_gram18_left_eq box27033_5_gram18_right_eq box27033_5_gram19_checked box27033_5_gram24_checked

def box27033_5_gram0 : Tree 12 := .split 11 0x21303210549193419041213092b77195915476b25491 0 7 (112494026408898) box27033_5_gram1 box27033_5_gram18
private theorem box27033_5_gram0_checked : box27033_5_gram0.checkToFrom row27033Orientation.signs (fun _ => false) box27033_5_start = true :=
  Tree.checkToFrom_split_eq box27033_5_gram0_run box27033_5_gram0_left_eq box27033_5_gram0_right_eq box27033_5_gram1_checked box27033_5_gram18_checked

def box27033_5 : CoherenceTree 12 := .box box27033_5_gram0

theorem box27033_5_checked : box27033_5.withAngles row27033Pattern row27033Orientation.signs row27033Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27033Pattern) (s := row27033Orientation.signs) (cuts := row27033Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box27033_5_gram0)
    box27033_5_start_eq box27033_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
