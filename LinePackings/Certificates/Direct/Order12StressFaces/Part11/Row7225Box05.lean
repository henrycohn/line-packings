module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part11.Row7225Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part11.Row7225Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 7225 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box7225_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row7225Pattern row7225Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box7225_5_start : Option (Grid 12) := box7225_5_startRows.map Grid.ofRows
private theorem box7225_5_start_eq : (some (angleStart row7225Pattern row7225Cuts (205635062673177, 206004498580110))) = box7225_5_start := by decide +kernel

private def box7225_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_5_start.bind (run row7225Orientation.signs 20 0x326121303210326121303210326121305062326121303210b586b083516365824031723021303210))).map Grid.toRows)
private def box7225_5_gram0_run0 : Option (Grid 12) := box7225_5_gram0_run0Rows.map Grid.ofRows
private theorem box7225_5_gram0_run0_eq : (box7225_5_start.bind (run row7225Orientation.signs 20 0x326121303210326121303210326121305062326121303210b586b083516365824031723021303210)) = box7225_5_gram0_run0 := by decide +kernel

private theorem box7225_5_gram0_run : box7225_5_start.bind (run row7225Orientation.signs 20 0x326121303210326121303210326121305062326121303210b586b083516365824031723021303210) = box7225_5_gram0_run0 :=
  box7225_5_gram0_run0_eq

private def box7225_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_5_gram0_run0 0 0 3 5 (-112494026408898) false).map Grid.toRows)
private def box7225_5_gram0_left : Option (Grid 12) := box7225_5_gram0_leftRows.map Grid.ofRows
private theorem box7225_5_gram0_left_eq : splitChild? row7225Orientation.signs box7225_5_gram0_run0 0 0 3 5 (-112494026408898) false = box7225_5_gram0_left := by decide +kernel

private def box7225_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_5_gram0_run0 0 0 3 5 (-112494026408898) true).map Grid.toRows)
private def box7225_5_gram0_right : Option (Grid 12) := box7225_5_gram0_rightRows.map Grid.ofRows
private theorem box7225_5_gram0_right_eq : splitChild? row7225Orientation.signs box7225_5_gram0_run0 0 0 3 5 (-112494026408898) true = box7225_5_gram0_right := by decide +kernel

private def box7225_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_5_gram0_left.bind (run row7225Orientation.signs 10 0x6531618586738753536165315183536151835163))).map Grid.toRows)
private def box7225_5_gram1_run0 : Option (Grid 12) := box7225_5_gram1_run0Rows.map Grid.ofRows
private theorem box7225_5_gram1_run0_eq : (box7225_5_gram0_left.bind (run row7225Orientation.signs 10 0x6531618586738753536165315183536151835163)) = box7225_5_gram1_run0 := by decide +kernel

private theorem box7225_5_gram1_run : box7225_5_gram0_left.bind (run row7225Orientation.signs 10 0x6531618586738753536165315183536151835163) = box7225_5_gram1_run0 :=
  box7225_5_gram1_run0_eq

def box7225_5_gram1 : Tree 12 := .close 10 0x6531618586738753536165315183536151835163
private theorem box7225_5_gram1_checked : box7225_5_gram1.checkToFrom row7225Orientation.signs (fun _ => false) box7225_5_gram0_left = true :=
  Tree.checkToFrom_close_eq box7225_5_gram1_run (by decide +kernel)

private def box7225_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_5_gram0_right.bind (run row7225Orientation.signs 18 0x21303210b286826582617261326121303210326121303210326121303210326121303210))).map Grid.toRows)
private def box7225_5_gram2_run0 : Option (Grid 12) := box7225_5_gram2_run0Rows.map Grid.ofRows
private theorem box7225_5_gram2_run0_eq : (box7225_5_gram0_right.bind (run row7225Orientation.signs 18 0x21303210b286826582617261326121303210326121303210326121303210326121303210)) = box7225_5_gram2_run0 := by decide +kernel

private theorem box7225_5_gram2_run : box7225_5_gram0_right.bind (run row7225Orientation.signs 18 0x21303210b286826582617261326121303210326121303210326121303210326121303210) = box7225_5_gram2_run0 :=
  box7225_5_gram2_run0_eq

private def box7225_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_5_gram2_run0 0 0 3 10 (-109729724809432) false).map Grid.toRows)
private def box7225_5_gram2_left : Option (Grid 12) := box7225_5_gram2_leftRows.map Grid.ofRows
private theorem box7225_5_gram2_left_eq : splitChild? row7225Orientation.signs box7225_5_gram2_run0 0 0 3 10 (-109729724809432) false = box7225_5_gram2_left := by decide +kernel

private def box7225_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_5_gram2_run0 0 0 3 10 (-109729724809432) true).map Grid.toRows)
private def box7225_5_gram2_right : Option (Grid 12) := box7225_5_gram2_rightRows.map Grid.ofRows
private theorem box7225_5_gram2_right_eq : splitChild? row7225Orientation.signs box7225_5_gram2_run0 0 0 3 10 (-109729724809432) true = box7225_5_gram2_right := by decide +kernel

private def box7225_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_5_gram2_left.bind (run row7225Orientation.signs 12 0x21a6a285a6738273a16372a1a361a261a285a183a873a673))).map Grid.toRows)
private def box7225_5_gram3_run0 : Option (Grid 12) := box7225_5_gram3_run0Rows.map Grid.ofRows
private theorem box7225_5_gram3_run0_eq : (box7225_5_gram2_left.bind (run row7225Orientation.signs 12 0x21a6a285a6738273a16372a1a361a261a285a183a873a673)) = box7225_5_gram3_run0 := by decide +kernel

private theorem box7225_5_gram3_run : box7225_5_gram2_left.bind (run row7225Orientation.signs 12 0x21a6a285a6738273a16372a1a361a261a285a183a873a673) = box7225_5_gram3_run0 :=
  box7225_5_gram3_run0_eq

def box7225_5_gram3 : Tree 12 := .close 12 0x21a6a285a6738273a16372a1a361a261a285a183a873a673
private theorem box7225_5_gram3_checked : box7225_5_gram3.checkToFrom row7225Orientation.signs (fun _ => false) box7225_5_gram2_left = true :=
  Tree.checkToFrom_close_eq box7225_5_gram3_run (by decide +kernel)

private theorem box7225_5_gram4_run : box7225_5_gram2_right.bind (run row7225Orientation.signs 0 0x0) = box7225_5_gram2_right :=
  run_from_zero row7225Orientation.signs 0 box7225_5_gram2_right

private def box7225_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_5_gram2_right 0 0 0 5 (96504662743532) false).map Grid.toRows)
private def box7225_5_gram4_left : Option (Grid 12) := box7225_5_gram4_leftRows.map Grid.ofRows
private theorem box7225_5_gram4_left_eq : splitChild? row7225Orientation.signs box7225_5_gram2_right 0 0 0 5 (96504662743532) false = box7225_5_gram4_left := by decide +kernel

private def box7225_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_5_gram2_right 0 0 0 5 (96504662743532) true).map Grid.toRows)
private def box7225_5_gram4_right : Option (Grid 12) := box7225_5_gram4_rightRows.map Grid.ofRows
private theorem box7225_5_gram4_right_eq : splitChild? row7225Orientation.signs box7225_5_gram2_right 0 0 0 5 (96504662743532) true = box7225_5_gram4_right := by decide +kernel

private def box7225_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_5_gram4_left.bind (run row7225Orientation.signs 1 0x6580))).map Grid.toRows)
private def box7225_5_gram5_run0 : Option (Grid 12) := box7225_5_gram5_run0Rows.map Grid.ofRows
private theorem box7225_5_gram5_run0_eq : (box7225_5_gram4_left.bind (run row7225Orientation.signs 1 0x6580)) = box7225_5_gram5_run0 := by decide +kernel

private theorem box7225_5_gram5_run : box7225_5_gram4_left.bind (run row7225Orientation.signs 1 0x6580) = box7225_5_gram5_run0 :=
  box7225_5_gram5_run0_eq

private def box7225_5_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_5_gram5_run0 0 0 3 5 (-65738790323292) false).map Grid.toRows)
private def box7225_5_gram5_left : Option (Grid 12) := box7225_5_gram5_leftRows.map Grid.ofRows
private theorem box7225_5_gram5_left_eq : splitChild? row7225Orientation.signs box7225_5_gram5_run0 0 0 3 5 (-65738790323292) false = box7225_5_gram5_left := by decide +kernel

private def box7225_5_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_5_gram5_run0 0 0 3 5 (-65738790323292) true).map Grid.toRows)
private def box7225_5_gram5_right : Option (Grid 12) := box7225_5_gram5_rightRows.map Grid.ofRows
private theorem box7225_5_gram5_right_eq : splitChild? row7225Orientation.signs box7225_5_gram5_run0 0 0 3 5 (-65738790323292) true = box7225_5_gram5_right := by decide +kernel

private def box7225_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_5_gram5_left.bind (run row7225Orientation.signs 10 0x6580508660858065605150316521517051835163))).map Grid.toRows)
private def box7225_5_gram6_run0 : Option (Grid 12) := box7225_5_gram6_run0Rows.map Grid.ofRows
private theorem box7225_5_gram6_run0_eq : (box7225_5_gram5_left.bind (run row7225Orientation.signs 10 0x6580508660858065605150316521517051835163)) = box7225_5_gram6_run0 := by decide +kernel

private theorem box7225_5_gram6_run : box7225_5_gram5_left.bind (run row7225Orientation.signs 10 0x6580508660858065605150316521517051835163) = box7225_5_gram6_run0 :=
  box7225_5_gram6_run0_eq

def box7225_5_gram6 : Tree 12 := .close 10 0x6580508660858065605150316521517051835163
private theorem box7225_5_gram6_checked : box7225_5_gram6.checkToFrom row7225Orientation.signs (fun _ => false) box7225_5_gram5_left = true :=
  Tree.checkToFrom_close_eq box7225_5_gram6_run (by decide +kernel)

private theorem box7225_5_gram7_run : box7225_5_gram5_right.bind (run row7225Orientation.signs 0 0x0) = box7225_5_gram5_right :=
  run_from_zero row7225Orientation.signs 0 box7225_5_gram5_right

private def box7225_5_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_5_gram5_right 0 0 3 10 (-64356639523559) false).map Grid.toRows)
private def box7225_5_gram7_left : Option (Grid 12) := box7225_5_gram7_leftRows.map Grid.ofRows
private theorem box7225_5_gram7_left_eq : splitChild? row7225Orientation.signs box7225_5_gram5_right 0 0 3 10 (-64356639523559) false = box7225_5_gram7_left := by decide +kernel

private def box7225_5_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_5_gram5_right 0 0 3 10 (-64356639523559) true).map Grid.toRows)
private def box7225_5_gram7_right : Option (Grid 12) := box7225_5_gram7_rightRows.map Grid.ofRows
private theorem box7225_5_gram7_right_eq : splitChild? row7225Orientation.signs box7225_5_gram5_right 0 0 3 10 (-64356639523559) true = box7225_5_gram7_right := by decide +kernel

private def box7225_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_5_gram7_left.bind (run row7225Orientation.signs 16 0x2063608286528261213082a532a56573a261a6317580a28575a3a183a873a673))).map Grid.toRows)
private def box7225_5_gram8_run0 : Option (Grid 12) := box7225_5_gram8_run0Rows.map Grid.ofRows
private theorem box7225_5_gram8_run0_eq : (box7225_5_gram7_left.bind (run row7225Orientation.signs 16 0x2063608286528261213082a532a56573a261a6317580a28575a3a183a873a673)) = box7225_5_gram8_run0 := by decide +kernel

private theorem box7225_5_gram8_run : box7225_5_gram7_left.bind (run row7225Orientation.signs 16 0x2063608286528261213082a532a56573a261a6317580a28575a3a183a873a673) = box7225_5_gram8_run0 :=
  box7225_5_gram8_run0_eq

def box7225_5_gram8 : Tree 12 := .close 16 0x2063608286528261213082a532a56573a261a6317580a28575a3a183a873a673
private theorem box7225_5_gram8_checked : box7225_5_gram8.checkToFrom row7225Orientation.signs (fun _ => false) box7225_5_gram7_left = true :=
  Tree.checkToFrom_close_eq box7225_5_gram8_run (by decide +kernel)

private theorem box7225_5_gram9_run : box7225_5_gram7_right.bind (run row7225Orientation.signs 0 0x0) = box7225_5_gram7_right :=
  run_from_zero row7225Orientation.signs 0 box7225_5_gram7_right

private def box7225_5_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_5_gram7_right 0 0 0 5 (57744108490609) false).map Grid.toRows)
private def box7225_5_gram9_left : Option (Grid 12) := box7225_5_gram9_leftRows.map Grid.ofRows
private theorem box7225_5_gram9_left_eq : splitChild? row7225Orientation.signs box7225_5_gram7_right 0 0 0 5 (57744108490609) false = box7225_5_gram9_left := by decide +kernel

private def box7225_5_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_5_gram7_right 0 0 0 5 (57744108490609) true).map Grid.toRows)
private def box7225_5_gram9_right : Option (Grid 12) := box7225_5_gram9_rightRows.map Grid.ofRows
private theorem box7225_5_gram9_right_eq : splitChild? row7225Orientation.signs box7225_5_gram7_right 0 0 0 5 (57744108490609) true = box7225_5_gram9_right := by decide +kernel

private def box7225_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_5_gram9_left.bind (run row7225Orientation.signs 5 0x708575a1753151305120))).map Grid.toRows)
private def box7225_5_gram10_run0 : Option (Grid 12) := box7225_5_gram10_run0Rows.map Grid.ofRows
private theorem box7225_5_gram10_run0_eq : (box7225_5_gram9_left.bind (run row7225Orientation.signs 5 0x708575a1753151305120)) = box7225_5_gram10_run0 := by decide +kernel

private theorem box7225_5_gram10_run : box7225_5_gram9_left.bind (run row7225Orientation.signs 5 0x708575a1753151305120) = box7225_5_gram10_run0 :=
  box7225_5_gram10_run0_eq

def box7225_5_gram10 : Tree 12 := .close 5 0x708575a1753151305120
private theorem box7225_5_gram10_checked : box7225_5_gram10.checkToFrom row7225Orientation.signs (fun _ => false) box7225_5_gram9_left = true :=
  Tree.checkToFrom_close_eq box7225_5_gram10_run (by decide +kernel)

private def box7225_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_5_gram9_right.bind (run row7225Orientation.signs 15 0x652165802170726076307230613051307610806370635062605265805120))).map Grid.toRows)
private def box7225_5_gram11_run0 : Option (Grid 12) := box7225_5_gram11_run0Rows.map Grid.ofRows
private theorem box7225_5_gram11_run0_eq : (box7225_5_gram9_right.bind (run row7225Orientation.signs 15 0x652165802170726076307230613051307610806370635062605265805120)) = box7225_5_gram11_run0 := by decide +kernel

private theorem box7225_5_gram11_run : box7225_5_gram9_right.bind (run row7225Orientation.signs 15 0x652165802170726076307230613051307610806370635062605265805120) = box7225_5_gram11_run0 :=
  box7225_5_gram11_run0_eq

def box7225_5_gram11 : Tree 12 := .close 15 0x652165802170726076307230613051307610806370635062605265805120
private theorem box7225_5_gram11_checked : box7225_5_gram11.checkToFrom row7225Orientation.signs (fun _ => false) box7225_5_gram9_right = true :=
  Tree.checkToFrom_close_eq box7225_5_gram11_run (by decide +kernel)

def box7225_5_gram9 : Tree 12 := .split 0 0x0 0 5 (57744108490609) box7225_5_gram10 box7225_5_gram11
private theorem box7225_5_gram9_checked : box7225_5_gram9.checkToFrom row7225Orientation.signs (fun _ => false) box7225_5_gram7_right = true :=
  Tree.checkToFrom_split_eq box7225_5_gram9_run box7225_5_gram9_left_eq box7225_5_gram9_right_eq box7225_5_gram10_checked box7225_5_gram11_checked

def box7225_5_gram7 : Tree 12 := .split 0 0x0 3 10 (-64356639523559) box7225_5_gram8 box7225_5_gram9
private theorem box7225_5_gram7_checked : box7225_5_gram7.checkToFrom row7225Orientation.signs (fun _ => false) box7225_5_gram5_right = true :=
  Tree.checkToFrom_split_eq box7225_5_gram7_run box7225_5_gram7_left_eq box7225_5_gram7_right_eq box7225_5_gram8_checked box7225_5_gram9_checked

def box7225_5_gram5 : Tree 12 := .split 1 0x6580 3 5 (-65738790323292) box7225_5_gram6 box7225_5_gram7
private theorem box7225_5_gram5_checked : box7225_5_gram5.checkToFrom row7225Orientation.signs (fun _ => false) box7225_5_gram4_left = true :=
  Tree.checkToFrom_split_eq box7225_5_gram5_run box7225_5_gram5_left_eq box7225_5_gram5_right_eq box7225_5_gram6_checked box7225_5_gram7_checked

private def box7225_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_5_gram4_right.bind (run row7225Orientation.signs 3 0x605265215120))).map Grid.toRows)
private def box7225_5_gram12_run0 : Option (Grid 12) := box7225_5_gram12_run0Rows.map Grid.ofRows
private theorem box7225_5_gram12_run0_eq : (box7225_5_gram4_right.bind (run row7225Orientation.signs 3 0x605265215120)) = box7225_5_gram12_run0 := by decide +kernel

private theorem box7225_5_gram12_run : box7225_5_gram4_right.bind (run row7225Orientation.signs 3 0x605265215120) = box7225_5_gram12_run0 :=
  box7225_5_gram12_run0_eq

private def box7225_5_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_5_gram12_run0 0 0 3 5 (-65738790323292) false).map Grid.toRows)
private def box7225_5_gram12_left : Option (Grid 12) := box7225_5_gram12_leftRows.map Grid.ofRows
private theorem box7225_5_gram12_left_eq : splitChild? row7225Orientation.signs box7225_5_gram12_run0 0 0 3 5 (-65738790323292) false = box7225_5_gram12_left := by decide +kernel

private def box7225_5_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_5_gram12_run0 0 0 3 5 (-65738790323292) true).map Grid.toRows)
private def box7225_5_gram12_right : Option (Grid 12) := box7225_5_gram12_rightRows.map Grid.ofRows
private theorem box7225_5_gram12_right_eq : splitChild? row7225Orientation.signs box7225_5_gram12_run0 0 0 3 5 (-65738790323292) true = box7225_5_gram12_right := by decide +kernel

private def box7225_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_5_gram12_left.bind (run row7225Orientation.signs 3 0x652151835163))).map Grid.toRows)
private def box7225_5_gram13_run0 : Option (Grid 12) := box7225_5_gram13_run0Rows.map Grid.ofRows
private theorem box7225_5_gram13_run0_eq : (box7225_5_gram12_left.bind (run row7225Orientation.signs 3 0x652151835163)) = box7225_5_gram13_run0 := by decide +kernel

private theorem box7225_5_gram13_run : box7225_5_gram12_left.bind (run row7225Orientation.signs 3 0x652151835163) = box7225_5_gram13_run0 :=
  box7225_5_gram13_run0_eq

private def box7225_5_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_5_gram13_run0 0 0 3 10 (-64356639523559) false).map Grid.toRows)
private def box7225_5_gram13_left : Option (Grid 12) := box7225_5_gram13_leftRows.map Grid.ofRows
private theorem box7225_5_gram13_left_eq : splitChild? row7225Orientation.signs box7225_5_gram13_run0 0 0 3 10 (-64356639523559) false = box7225_5_gram13_left := by decide +kernel

private def box7225_5_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_5_gram13_run0 0 0 3 10 (-64356639523559) true).map Grid.toRows)
private def box7225_5_gram13_right : Option (Grid 12) := box7225_5_gram13_rightRows.map Grid.ofRows
private theorem box7225_5_gram13_right_eq : splitChild? row7225Orientation.signs box7225_5_gram13_run0 0 0 3 10 (-64356639523559) true = box7225_5_gram13_right := by decide +kernel

private def box7225_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_5_gram13_left.bind (run row7225Orientation.signs 8 0xa38686a5a685a385a865a873a673a853))).map Grid.toRows)
private def box7225_5_gram14_run0 : Option (Grid 12) := box7225_5_gram14_run0Rows.map Grid.ofRows
private theorem box7225_5_gram14_run0_eq : (box7225_5_gram13_left.bind (run row7225Orientation.signs 8 0xa38686a5a685a385a865a873a673a853)) = box7225_5_gram14_run0 := by decide +kernel

private theorem box7225_5_gram14_run : box7225_5_gram13_left.bind (run row7225Orientation.signs 8 0xa38686a5a685a385a865a873a673a853) = box7225_5_gram14_run0 :=
  box7225_5_gram14_run0_eq

def box7225_5_gram14 : Tree 12 := .close 8 0xa38686a5a685a385a865a873a673a853
private theorem box7225_5_gram14_checked : box7225_5_gram14.checkToFrom row7225Orientation.signs (fun _ => false) box7225_5_gram13_left = true :=
  Tree.checkToFrom_close_eq box7225_5_gram14_run (by decide +kernel)

private def box7225_5_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_5_gram13_right.bind (run row7225Orientation.signs 1 0xa073))).map Grid.toRows)
private def box7225_5_gram15_run0 : Option (Grid 12) := box7225_5_gram15_run0Rows.map Grid.ofRows
private theorem box7225_5_gram15_run0_eq : (box7225_5_gram13_right.bind (run row7225Orientation.signs 1 0xa073)) = box7225_5_gram15_run0 := by decide +kernel

private theorem box7225_5_gram15_run : box7225_5_gram13_right.bind (run row7225Orientation.signs 1 0xa073) = box7225_5_gram15_run0 :=
  box7225_5_gram15_run0_eq

private def box7225_5_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_5_gram15_run0 0 0 0 5 (135265216996455) false).map Grid.toRows)
private def box7225_5_gram15_left : Option (Grid 12) := box7225_5_gram15_leftRows.map Grid.ofRows
private theorem box7225_5_gram15_left_eq : splitChild? row7225Orientation.signs box7225_5_gram15_run0 0 0 0 5 (135265216996455) false = box7225_5_gram15_left := by decide +kernel

private def box7225_5_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_5_gram15_run0 0 0 0 5 (135265216996455) true).map Grid.toRows)
private def box7225_5_gram15_right : Option (Grid 12) := box7225_5_gram15_rightRows.map Grid.ofRows
private theorem box7225_5_gram15_right_eq : splitChild? row7225Orientation.signs box7225_5_gram15_run0 0 0 0 5 (135265216996455) true = box7225_5_gram15_right := by decide +kernel

private theorem box7225_5_gram16_run : box7225_5_gram15_left.bind (run row7225Orientation.signs 0 0x0) = box7225_5_gram15_left :=
  run_from_zero row7225Orientation.signs 0 box7225_5_gram15_left

private def box7225_5_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_5_gram15_left 0 0 3 5 (-89116408366095) false).map Grid.toRows)
private def box7225_5_gram16_left : Option (Grid 12) := box7225_5_gram16_leftRows.map Grid.ofRows
private theorem box7225_5_gram16_left_eq : splitChild? row7225Orientation.signs box7225_5_gram15_left 0 0 3 5 (-89116408366095) false = box7225_5_gram16_left := by decide +kernel

private def box7225_5_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_5_gram15_left 0 0 3 5 (-89116408366095) true).map Grid.toRows)
private def box7225_5_gram16_right : Option (Grid 12) := box7225_5_gram16_rightRows.map Grid.ofRows
private theorem box7225_5_gram16_right_eq : splitChild? row7225Orientation.signs box7225_5_gram15_left 0 0 3 5 (-89116408366095) true = box7225_5_gram16_right := by decide +kernel

private def box7225_5_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_5_gram16_left.bind (run row7225Orientation.signs 32 0x96b895b8b165b57140316521b87021704310b086b165b571725140316521b87021704310b08672514031b87021704310b086b16540316521b8704310b08654a1b571b0717251403121704310b165a154725180314031652121704310b1878153615372514051b8a7b5a7b5867583a1837183518386735163a85387536053))).map Grid.toRows)
private def box7225_5_gram17_run0 : Option (Grid 12) := box7225_5_gram17_run0Rows.map Grid.ofRows
private theorem box7225_5_gram17_run0_eq : (box7225_5_gram16_left.bind (run row7225Orientation.signs 32 0x96b895b8b165b57140316521b87021704310b086b165b571725140316521b87021704310b08672514031b87021704310b086b16540316521b8704310b08654a1b571b0717251403121704310b165a154725180314031652121704310b1878153615372514051b8a7b5a7b5867583a1837183518386735163a85387536053)) = box7225_5_gram17_run0 := by decide +kernel

private def box7225_5_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_5_gram17_run0.bind (run row7225Orientation.signs 31 0x96b895b8b165b57140316521b87021704310b086b165b571725140316521b87021704310b08672514031b87021704310b086b16540316521b8704310b086))).map Grid.toRows)
private def box7225_5_gram17_run32 : Option (Grid 12) := box7225_5_gram17_run32Rows.map Grid.ofRows
private theorem box7225_5_gram17_run32_eq : (box7225_5_gram17_run0.bind (run row7225Orientation.signs 31 0x96b895b8b165b57140316521b87021704310b086b165b571725140316521b87021704310b08672514031b87021704310b086b16540316521b8704310b086)) = box7225_5_gram17_run32 := by decide +kernel

private theorem box7225_5_gram17_run : box7225_5_gram16_left.bind (run row7225Orientation.signs 63 0x96b895b8b165b57140316521b87021704310b086b165b571725140316521b87021704310b08672514031b87021704310b086b16540316521b8704310b08654a1b571b0717251403121704310b165a154725180314031652121704310b1878153615372514051b8a7b5a7b5867583a1837183518386735163a85387536053) = box7225_5_gram17_run32 :=
  run_from_eq row7225Orientation.signs 32 31 0x96b895b8b165b57140316521b87021704310b086b165b571725140316521b87021704310b08672514031b87021704310b086b16540316521b8704310b08654a1b571b0717251403121704310b165a154725180314031652121704310b1878153615372514051b8a7b5a7b5867583a1837183518386735163a85387536053 box7225_5_gram17_run0_eq (box7225_5_gram17_run32_eq)

private def box7225_5_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_5_gram17_run32 0 0 3 10 (-41670096880623) false).map Grid.toRows)
private def box7225_5_gram17_left : Option (Grid 12) := box7225_5_gram17_leftRows.map Grid.ofRows
private theorem box7225_5_gram17_left_eq : splitChild? row7225Orientation.signs box7225_5_gram17_run32 0 0 3 10 (-41670096880623) false = box7225_5_gram17_left := by decide +kernel

private def box7225_5_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_5_gram17_run32 0 0 3 10 (-41670096880623) true).map Grid.toRows)
private def box7225_5_gram17_right : Option (Grid 12) := box7225_5_gram17_rightRows.map Grid.ofRows
private theorem box7225_5_gram17_right_eq : splitChild? row7225Orientation.signs box7225_5_gram17_run32 0 0 3 10 (-41670096880623) true = box7225_5_gram17_right := by decide +kernel

private def box7225_5_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_5_gram17_left.bind (run row7225Orientation.signs 2 0xa385a873))).map Grid.toRows)
private def box7225_5_gram18_run0 : Option (Grid 12) := box7225_5_gram18_run0Rows.map Grid.ofRows
private theorem box7225_5_gram18_run0_eq : (box7225_5_gram17_left.bind (run row7225Orientation.signs 2 0xa385a873)) = box7225_5_gram18_run0 := by decide +kernel

private theorem box7225_5_gram18_run : box7225_5_gram17_left.bind (run row7225Orientation.signs 2 0xa385a873) = box7225_5_gram18_run0 :=
  box7225_5_gram18_run0_eq

def box7225_5_gram18 : Tree 12 := .close 2 0xa385a873
private theorem box7225_5_gram18_checked : box7225_5_gram18.checkToFrom row7225Orientation.signs (fun _ => false) box7225_5_gram17_left = true :=
  Tree.checkToFrom_close_eq box7225_5_gram18_run (by decide +kernel)

private def box7225_5_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_5_gram17_right.bind (run row7225Orientation.signs 29 0xb15454a3b162b5714351b251b541b5a7b465b265b19454a3ba71b57164514351b450b0869165b1a491a454a3a183a853ba71b571643140314310))).map Grid.toRows)
private def box7225_5_gram19_run0 : Option (Grid 12) := box7225_5_gram19_run0Rows.map Grid.ofRows
private theorem box7225_5_gram19_run0_eq : (box7225_5_gram17_right.bind (run row7225Orientation.signs 29 0xb15454a3b162b5714351b251b541b5a7b465b265b19454a3ba71b57164514351b450b0869165b1a491a454a3a183a853ba71b571643140314310)) = box7225_5_gram19_run0 := by decide +kernel

private theorem box7225_5_gram19_run : box7225_5_gram17_right.bind (run row7225Orientation.signs 29 0xb15454a3b162b5714351b251b541b5a7b465b265b19454a3ba71b57164514351b450b0869165b1a491a454a3a183a853ba71b571643140314310) = box7225_5_gram19_run0 :=
  box7225_5_gram19_run0_eq

def box7225_5_gram19 : Tree 12 := .close 29 0xb15454a3b162b5714351b251b541b5a7b465b265b19454a3ba71b57164514351b450b0869165b1a491a454a3a183a853ba71b571643140314310
private theorem box7225_5_gram19_checked : box7225_5_gram19.checkToFrom row7225Orientation.signs (fun _ => false) box7225_5_gram17_right = true :=
  Tree.checkToFrom_close_eq box7225_5_gram19_run (by decide +kernel)

def box7225_5_gram17 : Tree 12 := .split 63 0x96b895b8b165b57140316521b87021704310b086b165b571725140316521b87021704310b08672514031b87021704310b086b16540316521b8704310b08654a1b571b0717251403121704310b165a154725180314031652121704310b1878153615372514051b8a7b5a7b5867583a1837183518386735163a85387536053 3 10 (-41670096880623) box7225_5_gram18 box7225_5_gram19
private theorem box7225_5_gram17_checked : box7225_5_gram17.checkToFrom row7225Orientation.signs (fun _ => false) box7225_5_gram16_left = true :=
  Tree.checkToFrom_split_eq box7225_5_gram17_run box7225_5_gram17_left_eq box7225_5_gram17_right_eq box7225_5_gram18_checked box7225_5_gram19_checked

private def box7225_5_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_5_gram16_right.bind (run row7225Orientation.signs 2 0xa183a853))).map Grid.toRows)
private def box7225_5_gram20_run0 : Option (Grid 12) := box7225_5_gram20_run0Rows.map Grid.ofRows
private theorem box7225_5_gram20_run0_eq : (box7225_5_gram16_right.bind (run row7225Orientation.signs 2 0xa183a853)) = box7225_5_gram20_run0 := by decide +kernel

private theorem box7225_5_gram20_run : box7225_5_gram16_right.bind (run row7225Orientation.signs 2 0xa183a853) = box7225_5_gram20_run0 :=
  box7225_5_gram20_run0_eq

private def box7225_5_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_5_gram20_run0 0 0 3 10 (-41670096880623) false).map Grid.toRows)
private def box7225_5_gram20_left : Option (Grid 12) := box7225_5_gram20_leftRows.map Grid.ofRows
private theorem box7225_5_gram20_left_eq : splitChild? row7225Orientation.signs box7225_5_gram20_run0 0 0 3 10 (-41670096880623) false = box7225_5_gram20_left := by decide +kernel

private def box7225_5_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_5_gram20_run0 0 0 3 10 (-41670096880623) true).map Grid.toRows)
private def box7225_5_gram20_right : Option (Grid 12) := box7225_5_gram20_rightRows.map Grid.ofRows
private theorem box7225_5_gram20_right_eq : splitChild? row7225Orientation.signs box7225_5_gram20_run0 0 0 3 10 (-41670096880623) true = box7225_5_gram20_right := by decide +kernel

private def box7225_5_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_5_gram20_left.bind (run row7225Orientation.signs 7 0x8063605286a365a3a673a653a631))).map Grid.toRows)
private def box7225_5_gram21_run0 : Option (Grid 12) := box7225_5_gram21_run0Rows.map Grid.ofRows
private theorem box7225_5_gram21_run0_eq : (box7225_5_gram20_left.bind (run row7225Orientation.signs 7 0x8063605286a365a3a673a653a631)) = box7225_5_gram21_run0 := by decide +kernel

private theorem box7225_5_gram21_run : box7225_5_gram20_left.bind (run row7225Orientation.signs 7 0x8063605286a365a3a673a653a631) = box7225_5_gram21_run0 :=
  box7225_5_gram21_run0_eq

def box7225_5_gram21 : Tree 12 := .close 7 0x8063605286a365a3a673a653a631
private theorem box7225_5_gram21_checked : box7225_5_gram21.checkToFrom row7225Orientation.signs (fun _ => false) box7225_5_gram20_left = true :=
  Tree.checkToFrom_close_eq box7225_5_gram21_run (by decide +kernel)

private def box7225_5_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_5_gram20_right.bind (run row7225Orientation.signs 1 0xa631))).map Grid.toRows)
private def box7225_5_gram22_run0 : Option (Grid 12) := box7225_5_gram22_run0Rows.map Grid.ofRows
private theorem box7225_5_gram22_run0_eq : (box7225_5_gram20_right.bind (run row7225Orientation.signs 1 0xa631)) = box7225_5_gram22_run0 := by decide +kernel

private theorem box7225_5_gram22_run : box7225_5_gram20_right.bind (run row7225Orientation.signs 1 0xa631) = box7225_5_gram22_run0 :=
  box7225_5_gram22_run0_eq

private def box7225_5_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_5_gram22_run0 0 0 0 5 (115884939869993) false).map Grid.toRows)
private def box7225_5_gram22_left : Option (Grid 12) := box7225_5_gram22_leftRows.map Grid.ofRows
private theorem box7225_5_gram22_left_eq : splitChild? row7225Orientation.signs box7225_5_gram22_run0 0 0 0 5 (115884939869993) false = box7225_5_gram22_left := by decide +kernel

private def box7225_5_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_5_gram22_run0 0 0 0 5 (115884939869993) true).map Grid.toRows)
private def box7225_5_gram22_right : Option (Grid 12) := box7225_5_gram22_rightRows.map Grid.ofRows
private theorem box7225_5_gram22_right_eq : splitChild? row7225Orientation.signs box7225_5_gram22_run0 0 0 0 5 (115884939869993) true = box7225_5_gram22_right := by decide +kernel

private theorem box7225_5_gram23_run : box7225_5_gram22_left.bind (run row7225Orientation.signs 0 0x0) = box7225_5_gram22_left :=
  run_from_zero row7225Orientation.signs 0 box7225_5_gram22_left

private def box7225_5_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_5_gram22_left 0 0 3 5 (-77427599344694) false).map Grid.toRows)
private def box7225_5_gram23_left : Option (Grid 12) := box7225_5_gram23_leftRows.map Grid.ofRows
private theorem box7225_5_gram23_left_eq : splitChild? row7225Orientation.signs box7225_5_gram22_left 0 0 3 5 (-77427599344694) false = box7225_5_gram23_left := by decide +kernel

private def box7225_5_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_5_gram22_left 0 0 3 5 (-77427599344694) true).map Grid.toRows)
private def box7225_5_gram23_right : Option (Grid 12) := box7225_5_gram23_rightRows.map Grid.ofRows
private theorem box7225_5_gram23_right_eq : splitChild? row7225Orientation.signs box7225_5_gram22_left 0 0 3 5 (-77427599344694) true = box7225_5_gram23_right := by decide +kernel

private def box7225_5_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_5_gram23_left.bind (run row7225Orientation.signs 32 0xb15454a3b563b4514351b365b165b35454a3b5714351b450b1a454a37563432165804251217043103210b5a7b58654a1ba71b071b3517251403121704310b1658065a15454a1b5717251605140316580217086504310b187b586a1547583718386538153615354a17251605140516521a15487a375a3a18351835163a853))).map Grid.toRows)
private def box7225_5_gram24_run0 : Option (Grid 12) := box7225_5_gram24_run0Rows.map Grid.ofRows
private theorem box7225_5_gram24_run0_eq : (box7225_5_gram23_left.bind (run row7225Orientation.signs 32 0xb15454a3b563b4514351b365b165b35454a3b5714351b450b1a454a37563432165804251217043103210b5a7b58654a1ba71b071b3517251403121704310b1658065a15454a1b5717251605140316580217086504310b187b586a1547583718386538153615354a17251605140516521a15487a375a3a18351835163a853)) = box7225_5_gram24_run0 := by decide +kernel

private def box7225_5_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_5_gram24_run0.bind (run row7225Orientation.signs 31 0xb15454a3b563b4514351b365b165b35454a3b5714351b450b1a454a37563432165804251217043103210b5a7b58654a1ba71b071b3517251403121704310))).map Grid.toRows)
private def box7225_5_gram24_run32 : Option (Grid 12) := box7225_5_gram24_run32Rows.map Grid.ofRows
private theorem box7225_5_gram24_run32_eq : (box7225_5_gram24_run0.bind (run row7225Orientation.signs 31 0xb15454a3b563b4514351b365b165b35454a3b5714351b450b1a454a37563432165804251217043103210b5a7b58654a1ba71b071b3517251403121704310)) = box7225_5_gram24_run32 := by decide +kernel

private theorem box7225_5_gram24_run : box7225_5_gram23_left.bind (run row7225Orientation.signs 63 0xb15454a3b563b4514351b365b165b35454a3b5714351b450b1a454a37563432165804251217043103210b5a7b58654a1ba71b071b3517251403121704310b1658065a15454a1b5717251605140316580217086504310b187b586a1547583718386538153615354a17251605140516521a15487a375a3a18351835163a853) = box7225_5_gram24_run32 :=
  run_from_eq row7225Orientation.signs 32 31 0xb15454a3b563b4514351b365b165b35454a3b5714351b450b1a454a37563432165804251217043103210b5a7b58654a1ba71b071b3517251403121704310b1658065a15454a1b5717251605140316580217086504310b187b586a1547583718386538153615354a17251605140516521a15487a375a3a18351835163a853 box7225_5_gram24_run0_eq (box7225_5_gram24_run32_eq)

def box7225_5_gram24 : Tree 12 := .close 63 0xb15454a3b563b4514351b365b165b35454a3b5714351b450b1a454a37563432165804251217043103210b5a7b58654a1ba71b071b3517251403121704310b1658065a15454a1b5717251605140316580217086504310b187b586a1547583718386538153615354a17251605140516521a15487a375a3a18351835163a853
private theorem box7225_5_gram24_checked : box7225_5_gram24.checkToFrom row7225Orientation.signs (fun _ => false) box7225_5_gram23_left = true :=
  Tree.checkToFrom_close_eq box7225_5_gram24_run (by decide +kernel)

private def box7225_5_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_5_gram23_right.bind (run row7225Orientation.signs 4 0x1083815380535130))).map Grid.toRows)
private def box7225_5_gram25_run0 : Option (Grid 12) := box7225_5_gram25_run0Rows.map Grid.ofRows
private theorem box7225_5_gram25_run0_eq : (box7225_5_gram23_right.bind (run row7225Orientation.signs 4 0x1083815380535130)) = box7225_5_gram25_run0 := by decide +kernel

private theorem box7225_5_gram25_run : box7225_5_gram23_right.bind (run row7225Orientation.signs 4 0x1083815380535130) = box7225_5_gram25_run0 :=
  box7225_5_gram25_run0_eq

def box7225_5_gram25 : Tree 12 := .close 4 0x1083815380535130
private theorem box7225_5_gram25_checked : box7225_5_gram25.checkToFrom row7225Orientation.signs (fun _ => false) box7225_5_gram23_right = true :=
  Tree.checkToFrom_close_eq box7225_5_gram25_run (by decide +kernel)

def box7225_5_gram23 : Tree 12 := .split 0 0x0 3 5 (-77427599344694) box7225_5_gram24 box7225_5_gram25
private theorem box7225_5_gram23_checked : box7225_5_gram23.checkToFrom row7225Orientation.signs (fun _ => false) box7225_5_gram22_left = true :=
  Tree.checkToFrom_split_eq box7225_5_gram23_run box7225_5_gram23_left_eq box7225_5_gram23_right_eq box7225_5_gram24_checked box7225_5_gram25_checked

private def box7225_5_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_5_gram22_right.bind (run row7225Orientation.signs 18 0x72516521b8702170b06272617251b28675638261a2508730a0637063a653615360525120))).map Grid.toRows)
private def box7225_5_gram26_run0 : Option (Grid 12) := box7225_5_gram26_run0Rows.map Grid.ofRows
private theorem box7225_5_gram26_run0_eq : (box7225_5_gram22_right.bind (run row7225Orientation.signs 18 0x72516521b8702170b06272617251b28675638261a2508730a0637063a653615360525120)) = box7225_5_gram26_run0 := by decide +kernel

private theorem box7225_5_gram26_run : box7225_5_gram22_right.bind (run row7225Orientation.signs 18 0x72516521b8702170b06272617251b28675638261a2508730a0637063a653615360525120) = box7225_5_gram26_run0 :=
  box7225_5_gram26_run0_eq

private def box7225_5_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_5_gram26_run0 0 0 3 5 (-77427599344694) false).map Grid.toRows)
private def box7225_5_gram26_left : Option (Grid 12) := box7225_5_gram26_leftRows.map Grid.ofRows
private theorem box7225_5_gram26_left_eq : splitChild? row7225Orientation.signs box7225_5_gram26_run0 0 0 3 5 (-77427599344694) false = box7225_5_gram26_left := by decide +kernel

private def box7225_5_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_5_gram26_run0 0 0 3 5 (-77427599344694) true).map Grid.toRows)
private def box7225_5_gram26_right : Option (Grid 12) := box7225_5_gram26_rightRows.map Grid.ofRows
private theorem box7225_5_gram26_right_eq : splitChild? row7225Orientation.signs box7225_5_gram26_run0 0 0 3 5 (-77427599344694) true = box7225_5_gram26_right := by decide +kernel

private def box7225_5_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_5_gram26_left.bind (run row7225Orientation.signs 32 0xb15454a3b4514351b450b086b165b1a454a3865354a1ba71b5716521432142a0b8702170a250873043103210b086b165a15471835163a0638063a65386536153b06272617251425140516521b87021706130b5a7b187b286b08687a375a37583a183718351835163a85387538653815361536053))).map Grid.toRows)
private def box7225_5_gram27_run0 : Option (Grid 12) := box7225_5_gram27_run0Rows.map Grid.ofRows
private theorem box7225_5_gram27_run0_eq : (box7225_5_gram26_left.bind (run row7225Orientation.signs 32 0xb15454a3b4514351b450b086b165b1a454a3865354a1ba71b5716521432142a0b8702170a250873043103210b086b165a15471835163a0638063a65386536153b06272617251425140516521b87021706130b5a7b187b286b08687a375a37583a183718351835163a85387538653815361536053)) = box7225_5_gram27_run0 := by decide +kernel

private def box7225_5_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_5_gram27_run0.bind (run row7225Orientation.signs 26 0xb15454a3b4514351b450b086b165b1a454a3865354a1ba71b5716521432142a0b8702170a250873043103210b086b165a1547183))).map Grid.toRows)
private def box7225_5_gram27_run32 : Option (Grid 12) := box7225_5_gram27_run32Rows.map Grid.ofRows
private theorem box7225_5_gram27_run32_eq : (box7225_5_gram27_run0.bind (run row7225Orientation.signs 26 0xb15454a3b4514351b450b086b165b1a454a3865354a1ba71b5716521432142a0b8702170a250873043103210b086b165a1547183)) = box7225_5_gram27_run32 := by decide +kernel

private theorem box7225_5_gram27_run : box7225_5_gram26_left.bind (run row7225Orientation.signs 58 0xb15454a3b4514351b450b086b165b1a454a3865354a1ba71b5716521432142a0b8702170a250873043103210b086b165a15471835163a0638063a65386536153b06272617251425140516521b87021706130b5a7b187b286b08687a375a37583a183718351835163a85387538653815361536053) = box7225_5_gram27_run32 :=
  run_from_eq row7225Orientation.signs 32 26 0xb15454a3b4514351b450b086b165b1a454a3865354a1ba71b5716521432142a0b8702170a250873043103210b086b165a15471835163a0638063a65386536153b06272617251425140516521b87021706130b5a7b187b286b08687a375a37583a183718351835163a85387538653815361536053 box7225_5_gram27_run0_eq (box7225_5_gram27_run32_eq)

def box7225_5_gram27 : Tree 12 := .close 58 0xb15454a3b4514351b450b086b165b1a454a3865354a1ba71b5716521432142a0b8702170a250873043103210b086b165a15471835163a0638063a65386536153b06272617251425140516521b87021706130b5a7b187b286b08687a375a37583a183718351835163a85387538653815361536053
private theorem box7225_5_gram27_checked : box7225_5_gram27.checkToFrom row7225Orientation.signs (fun _ => false) box7225_5_gram26_left = true :=
  Tree.checkToFrom_close_eq box7225_5_gram27_run (by decide +kernel)

private def box7225_5_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_5_gram26_right.bind (run row7225Orientation.signs 32 0x3210a6b7a253ba71652121703210b165b573b17372613261725142512170b365b3767183a653765361537261725165212170725087a375a3a1835183b5737563a853))).map Grid.toRows)
private def box7225_5_gram28_run0 : Option (Grid 12) := box7225_5_gram28_run0Rows.map Grid.ofRows
private theorem box7225_5_gram28_run0_eq : (box7225_5_gram26_right.bind (run row7225Orientation.signs 32 0x3210a6b7a253ba71652121703210b165b573b17372613261725142512170b365b3767183a653765361537261725165212170725087a375a3a1835183b5737563a853)) = box7225_5_gram28_run0 := by decide +kernel

private def box7225_5_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_5_gram28_run0.bind (run row7225Orientation.signs 1 0x3210))).map Grid.toRows)
private def box7225_5_gram28_run32 : Option (Grid 12) := box7225_5_gram28_run32Rows.map Grid.ofRows
private theorem box7225_5_gram28_run32_eq : (box7225_5_gram28_run0.bind (run row7225Orientation.signs 1 0x3210)) = box7225_5_gram28_run32 := by decide +kernel

private theorem box7225_5_gram28_run : box7225_5_gram26_right.bind (run row7225Orientation.signs 33 0x3210a6b7a253ba71652121703210b165b573b17372613261725142512170b365b3767183a653765361537261725165212170725087a375a3a1835183b5737563a853) = box7225_5_gram28_run32 :=
  run_from_eq row7225Orientation.signs 32 1 0x3210a6b7a253ba71652121703210b165b573b17372613261725142512170b365b3767183a653765361537261725165212170725087a375a3a1835183b5737563a853 box7225_5_gram28_run0_eq (box7225_5_gram28_run32_eq)

private def box7225_5_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_5_gram28_run32 0 0 3 10 (-30326825559155) false).map Grid.toRows)
private def box7225_5_gram28_left : Option (Grid 12) := box7225_5_gram28_leftRows.map Grid.ofRows
private theorem box7225_5_gram28_left_eq : splitChild? row7225Orientation.signs box7225_5_gram28_run32 0 0 3 10 (-30326825559155) false = box7225_5_gram28_left := by decide +kernel

private def box7225_5_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_5_gram28_run32 0 0 3 10 (-30326825559155) true).map Grid.toRows)
private def box7225_5_gram28_right : Option (Grid 12) := box7225_5_gram28_rightRows.map Grid.ofRows
private theorem box7225_5_gram28_right_eq : splitChild? row7225Orientation.signs box7225_5_gram28_run32 0 0 3 10 (-30326825559155) true = box7225_5_gram28_right := by decide +kernel

private def box7225_5_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_5_gram28_left.bind (run row7225Orientation.signs 8 0xa285a865a265826586a365a3a673a253))).map Grid.toRows)
private def box7225_5_gram29_run0 : Option (Grid 12) := box7225_5_gram29_run0Rows.map Grid.ofRows
private theorem box7225_5_gram29_run0_eq : (box7225_5_gram28_left.bind (run row7225Orientation.signs 8 0xa285a865a265826586a365a3a673a253)) = box7225_5_gram29_run0 := by decide +kernel

private theorem box7225_5_gram29_run : box7225_5_gram28_left.bind (run row7225Orientation.signs 8 0xa285a865a265826586a365a3a673a253) = box7225_5_gram29_run0 :=
  box7225_5_gram29_run0_eq

def box7225_5_gram29 : Tree 12 := .close 8 0xa285a865a265826586a365a3a673a253
private theorem box7225_5_gram29_checked : box7225_5_gram29.checkToFrom row7225Orientation.signs (fun _ => false) box7225_5_gram28_left = true :=
  Tree.checkToFrom_close_eq box7225_5_gram29_run (by decide +kernel)

private def box7225_5_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_5_gram28_right.bind (run row7225Orientation.signs 27 0xb15454a3b563b453b1724351b16554a3432154a042a02170431040a3a063725140314310a6b7b5a7b3a7a285b36575a340a3ba73a063))).map Grid.toRows)
private def box7225_5_gram30_run0 : Option (Grid 12) := box7225_5_gram30_run0Rows.map Grid.ofRows
private theorem box7225_5_gram30_run0_eq : (box7225_5_gram28_right.bind (run row7225Orientation.signs 27 0xb15454a3b563b453b1724351b16554a3432154a042a02170431040a3a063725140314310a6b7b5a7b3a7a285b36575a340a3ba73a063)) = box7225_5_gram30_run0 := by decide +kernel

private theorem box7225_5_gram30_run : box7225_5_gram28_right.bind (run row7225Orientation.signs 27 0xb15454a3b563b453b1724351b16554a3432154a042a02170431040a3a063725140314310a6b7b5a7b3a7a285b36575a340a3ba73a063) = box7225_5_gram30_run0 :=
  box7225_5_gram30_run0_eq

def box7225_5_gram30 : Tree 12 := .close 27 0xb15454a3b563b453b1724351b16554a3432154a042a02170431040a3a063725140314310a6b7b5a7b3a7a285b36575a340a3ba73a063
private theorem box7225_5_gram30_checked : box7225_5_gram30.checkToFrom row7225Orientation.signs (fun _ => false) box7225_5_gram28_right = true :=
  Tree.checkToFrom_close_eq box7225_5_gram30_run (by decide +kernel)

def box7225_5_gram28 : Tree 12 := .split 33 0x3210a6b7a253ba71652121703210b165b573b17372613261725142512170b365b3767183a653765361537261725165212170725087a375a3a1835183b5737563a853 3 10 (-30326825559155) box7225_5_gram29 box7225_5_gram30
private theorem box7225_5_gram28_checked : box7225_5_gram28.checkToFrom row7225Orientation.signs (fun _ => false) box7225_5_gram26_right = true :=
  Tree.checkToFrom_split_eq box7225_5_gram28_run box7225_5_gram28_left_eq box7225_5_gram28_right_eq box7225_5_gram29_checked box7225_5_gram30_checked

def box7225_5_gram26 : Tree 12 := .split 18 0x72516521b8702170b06272617251b28675638261a2508730a0637063a653615360525120 3 5 (-77427599344694) box7225_5_gram27 box7225_5_gram28
private theorem box7225_5_gram26_checked : box7225_5_gram26.checkToFrom row7225Orientation.signs (fun _ => false) box7225_5_gram22_right = true :=
  Tree.checkToFrom_split_eq box7225_5_gram26_run box7225_5_gram26_left_eq box7225_5_gram26_right_eq box7225_5_gram27_checked box7225_5_gram28_checked

def box7225_5_gram22 : Tree 12 := .split 1 0xa631 0 5 (115884939869993) box7225_5_gram23 box7225_5_gram26
private theorem box7225_5_gram22_checked : box7225_5_gram22.checkToFrom row7225Orientation.signs (fun _ => false) box7225_5_gram20_right = true :=
  Tree.checkToFrom_split_eq box7225_5_gram22_run box7225_5_gram22_left_eq box7225_5_gram22_right_eq box7225_5_gram23_checked box7225_5_gram26_checked

def box7225_5_gram20 : Tree 12 := .split 2 0xa183a853 3 10 (-41670096880623) box7225_5_gram21 box7225_5_gram22
private theorem box7225_5_gram20_checked : box7225_5_gram20.checkToFrom row7225Orientation.signs (fun _ => false) box7225_5_gram16_right = true :=
  Tree.checkToFrom_split_eq box7225_5_gram20_run box7225_5_gram20_left_eq box7225_5_gram20_right_eq box7225_5_gram21_checked box7225_5_gram22_checked

def box7225_5_gram16 : Tree 12 := .split 0 0x0 3 5 (-89116408366095) box7225_5_gram17 box7225_5_gram20
private theorem box7225_5_gram16_checked : box7225_5_gram16.checkToFrom row7225Orientation.signs (fun _ => false) box7225_5_gram15_left = true :=
  Tree.checkToFrom_split_eq box7225_5_gram16_run box7225_5_gram16_left_eq box7225_5_gram16_right_eq box7225_5_gram17_checked box7225_5_gram20_checked

private def box7225_5_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_5_gram15_right.bind (run row7225Orientation.signs 2 0x60536052))).map Grid.toRows)
private def box7225_5_gram31_run0 : Option (Grid 12) := box7225_5_gram31_run0Rows.map Grid.ofRows
private theorem box7225_5_gram31_run0_eq : (box7225_5_gram15_right.bind (run row7225Orientation.signs 2 0x60536052)) = box7225_5_gram31_run0 := by decide +kernel

private theorem box7225_5_gram31_run : box7225_5_gram15_right.bind (run row7225Orientation.signs 2 0x60536052) = box7225_5_gram31_run0 :=
  box7225_5_gram31_run0_eq

def box7225_5_gram31 : Tree 12 := .close 2 0x60536052
private theorem box7225_5_gram31_checked : box7225_5_gram31.checkToFrom row7225Orientation.signs (fun _ => false) box7225_5_gram15_right = true :=
  Tree.checkToFrom_close_eq box7225_5_gram31_run (by decide +kernel)

def box7225_5_gram15 : Tree 12 := .split 1 0xa073 0 5 (135265216996455) box7225_5_gram16 box7225_5_gram31
private theorem box7225_5_gram15_checked : box7225_5_gram15.checkToFrom row7225Orientation.signs (fun _ => false) box7225_5_gram13_right = true :=
  Tree.checkToFrom_split_eq box7225_5_gram15_run box7225_5_gram15_left_eq box7225_5_gram15_right_eq box7225_5_gram16_checked box7225_5_gram31_checked

def box7225_5_gram13 : Tree 12 := .split 3 0x652151835163 3 10 (-64356639523559) box7225_5_gram14 box7225_5_gram15
private theorem box7225_5_gram13_checked : box7225_5_gram13.checkToFrom row7225Orientation.signs (fun _ => false) box7225_5_gram12_left = true :=
  Tree.checkToFrom_split_eq box7225_5_gram13_run box7225_5_gram13_left_eq box7225_5_gram13_right_eq box7225_5_gram14_checked box7225_5_gram15_checked

private theorem box7225_5_gram32_run : box7225_5_gram12_right.bind (run row7225Orientation.signs 0 0x0) = box7225_5_gram12_right :=
  run_from_zero row7225Orientation.signs 0 box7225_5_gram12_right

private def box7225_5_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_5_gram12_right 0 0 3 10 (-64356639523559) false).map Grid.toRows)
private def box7225_5_gram32_left : Option (Grid 12) := box7225_5_gram32_leftRows.map Grid.ofRows
private theorem box7225_5_gram32_left_eq : splitChild? row7225Orientation.signs box7225_5_gram12_right 0 0 3 10 (-64356639523559) false = box7225_5_gram32_left := by decide +kernel

private def box7225_5_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_5_gram12_right 0 0 3 10 (-64356639523559) true).map Grid.toRows)
private def box7225_5_gram32_right : Option (Grid 12) := box7225_5_gram32_rightRows.map Grid.ofRows
private theorem box7225_5_gram32_right_eq : splitChild? row7225Orientation.signs box7225_5_gram12_right 0 0 3 10 (-64356639523559) true = box7225_5_gram32_right := by decide +kernel

private def box7225_5_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_5_gram32_left.bind (run row7225Orientation.signs 15 0xa085a865a06350725062a05260526571725165215170a68575a3a873a673))).map Grid.toRows)
private def box7225_5_gram33_run0 : Option (Grid 12) := box7225_5_gram33_run0Rows.map Grid.ofRows
private theorem box7225_5_gram33_run0_eq : (box7225_5_gram32_left.bind (run row7225Orientation.signs 15 0xa085a865a06350725062a05260526571725165215170a68575a3a873a673)) = box7225_5_gram33_run0 := by decide +kernel

private theorem box7225_5_gram33_run : box7225_5_gram32_left.bind (run row7225Orientation.signs 15 0xa085a865a06350725062a05260526571725165215170a68575a3a873a673) = box7225_5_gram33_run0 :=
  box7225_5_gram33_run0_eq

def box7225_5_gram33 : Tree 12 := .close 15 0xa085a865a06350725062a05260526571725165215170a68575a3a873a673
private theorem box7225_5_gram33_checked : box7225_5_gram33.checkToFrom row7225Orientation.signs (fun _ => false) box7225_5_gram32_left = true :=
  Tree.checkToFrom_close_eq box7225_5_gram33_run (by decide +kernel)

private theorem box7225_5_gram34_run : box7225_5_gram32_right.bind (run row7225Orientation.signs 0 0x0) = box7225_5_gram32_right :=
  run_from_zero row7225Orientation.signs 0 box7225_5_gram32_right

private def box7225_5_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_5_gram32_right 0 0 0 5 (135265216996455) false).map Grid.toRows)
private def box7225_5_gram34_left : Option (Grid 12) := box7225_5_gram34_leftRows.map Grid.ofRows
private theorem box7225_5_gram34_left_eq : splitChild? row7225Orientation.signs box7225_5_gram32_right 0 0 0 5 (135265216996455) false = box7225_5_gram34_left := by decide +kernel

private def box7225_5_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_5_gram32_right 0 0 0 5 (135265216996455) true).map Grid.toRows)
private def box7225_5_gram34_right : Option (Grid 12) := box7225_5_gram34_rightRows.map Grid.ofRows
private theorem box7225_5_gram34_right_eq : splitChild? row7225Orientation.signs box7225_5_gram32_right 0 0 0 5 (135265216996455) true = box7225_5_gram34_right := by decide +kernel

private theorem box7225_5_gram35_run : box7225_5_gram34_left.bind (run row7225Orientation.signs 0 0x0) = box7225_5_gram34_left :=
  run_from_zero row7225Orientation.signs 0 box7225_5_gram34_left

private def box7225_5_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_5_gram34_left 0 0 3 5 (-42361172280489) false).map Grid.toRows)
private def box7225_5_gram35_left : Option (Grid 12) := box7225_5_gram35_leftRows.map Grid.ofRows
private theorem box7225_5_gram35_left_eq : splitChild? row7225Orientation.signs box7225_5_gram34_left 0 0 3 5 (-42361172280489) false = box7225_5_gram35_left := by decide +kernel

private def box7225_5_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_5_gram34_left 0 0 3 5 (-42361172280489) true).map Grid.toRows)
private def box7225_5_gram35_right : Option (Grid 12) := box7225_5_gram35_rightRows.map Grid.ofRows
private theorem box7225_5_gram35_right_eq : splitChild? row7225Orientation.signs box7225_5_gram34_left 0 0 3 5 (-42361172280489) true = box7225_5_gram35_right := by decide +kernel

private def box7225_5_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_5_gram35_left.bind (run row7225Orientation.signs 7 0xa6856521517075a351835163a853))).map Grid.toRows)
private def box7225_5_gram36_run0 : Option (Grid 12) := box7225_5_gram36_run0Rows.map Grid.ofRows
private theorem box7225_5_gram36_run0_eq : (box7225_5_gram35_left.bind (run row7225Orientation.signs 7 0xa6856521517075a351835163a853)) = box7225_5_gram36_run0 := by decide +kernel

private theorem box7225_5_gram36_run : box7225_5_gram35_left.bind (run row7225Orientation.signs 7 0xa6856521517075a351835163a853) = box7225_5_gram36_run0 :=
  box7225_5_gram36_run0_eq

private def box7225_5_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_5_gram36_run0 0 0 3 10 (-41670096880623) false).map Grid.toRows)
private def box7225_5_gram36_left : Option (Grid 12) := box7225_5_gram36_leftRows.map Grid.ofRows
private theorem box7225_5_gram36_left_eq : splitChild? row7225Orientation.signs box7225_5_gram36_run0 0 0 3 10 (-41670096880623) false = box7225_5_gram36_left := by decide +kernel

private def box7225_5_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_5_gram36_run0 0 0 3 10 (-41670096880623) true).map Grid.toRows)
private def box7225_5_gram36_right : Option (Grid 12) := box7225_5_gram36_rightRows.map Grid.ofRows
private theorem box7225_5_gram36_right_eq : splitChild? row7225Orientation.signs box7225_5_gram36_run0 0 0 3 10 (-41670096880623) true = box7225_5_gram36_right := by decide +kernel

private def box7225_5_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_5_gram36_left.bind (run row7225Orientation.signs 11 0x3120218632a5a285a865a265826586a365a3a673a653))).map Grid.toRows)
private def box7225_5_gram37_run0 : Option (Grid 12) := box7225_5_gram37_run0Rows.map Grid.ofRows
private theorem box7225_5_gram37_run0_eq : (box7225_5_gram36_left.bind (run row7225Orientation.signs 11 0x3120218632a5a285a865a265826586a365a3a673a653)) = box7225_5_gram37_run0 := by decide +kernel

private theorem box7225_5_gram37_run : box7225_5_gram36_left.bind (run row7225Orientation.signs 11 0x3120218632a5a285a865a265826586a365a3a673a653) = box7225_5_gram37_run0 :=
  box7225_5_gram37_run0_eq

def box7225_5_gram37 : Tree 12 := .close 11 0x3120218632a5a285a865a265826586a365a3a673a653
private theorem box7225_5_gram37_checked : box7225_5_gram37.checkToFrom row7225Orientation.signs (fun _ => false) box7225_5_gram36_left = true :=
  Tree.checkToFrom_close_eq box7225_5_gram37_run (by decide +kernel)

private def box7225_5_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_5_gram36_right.bind (run row7225Orientation.signs 4 0xb3a775a3a673a853))).map Grid.toRows)
private def box7225_5_gram38_run0 : Option (Grid 12) := box7225_5_gram38_run0Rows.map Grid.ofRows
private theorem box7225_5_gram38_run0_eq : (box7225_5_gram36_right.bind (run row7225Orientation.signs 4 0xb3a775a3a673a853)) = box7225_5_gram38_run0 := by decide +kernel

private theorem box7225_5_gram38_run : box7225_5_gram36_right.bind (run row7225Orientation.signs 4 0xb3a775a3a673a853) = box7225_5_gram38_run0 :=
  box7225_5_gram38_run0_eq

private def box7225_5_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_5_gram38_run0 0 0 0 5 (115884939869993) false).map Grid.toRows)
private def box7225_5_gram38_left : Option (Grid 12) := box7225_5_gram38_leftRows.map Grid.ofRows
private theorem box7225_5_gram38_left_eq : splitChild? row7225Orientation.signs box7225_5_gram38_run0 0 0 0 5 (115884939869993) false = box7225_5_gram38_left := by decide +kernel

private def box7225_5_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_5_gram38_run0 0 0 0 5 (115884939869993) true).map Grid.toRows)
private def box7225_5_gram38_right : Option (Grid 12) := box7225_5_gram38_rightRows.map Grid.ofRows
private theorem box7225_5_gram38_right_eq : splitChild? row7225Orientation.signs box7225_5_gram38_run0 0 0 0 5 (115884939869993) true = box7225_5_gram38_right := by decide +kernel

private def box7225_5_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_5_gram38_left.bind (run row7225Orientation.signs 2 0x31505130))).map Grid.toRows)
private def box7225_5_gram39_run0 : Option (Grid 12) := box7225_5_gram39_run0Rows.map Grid.ofRows
private theorem box7225_5_gram39_run0_eq : (box7225_5_gram38_left.bind (run row7225Orientation.signs 2 0x31505130)) = box7225_5_gram39_run0 := by decide +kernel

private theorem box7225_5_gram39_run : box7225_5_gram38_left.bind (run row7225Orientation.signs 2 0x31505130) = box7225_5_gram39_run0 :=
  box7225_5_gram39_run0_eq

def box7225_5_gram39 : Tree 12 := .close 2 0x31505130
private theorem box7225_5_gram39_checked : box7225_5_gram39.checkToFrom row7225Orientation.signs (fun _ => false) box7225_5_gram38_left = true :=
  Tree.checkToFrom_close_eq box7225_5_gram39_run (by decide +kernel)

private def box7225_5_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_5_gram38_right.bind (run row7225Orientation.signs 32 0xba43b4514351b541b450b365b165b1a4a154b5a354a3ba73b573b0737563b163a132513240316521432142a021703210a285b3658265a063a653a25351326032b571726172514251325140514031752165212170513043103210b3767653a05272617251405165215170217072507063605272515120))).map Grid.toRows)
private def box7225_5_gram40_run0 : Option (Grid 12) := box7225_5_gram40_run0Rows.map Grid.ofRows
private theorem box7225_5_gram40_run0_eq : (box7225_5_gram38_right.bind (run row7225Orientation.signs 32 0xba43b4514351b541b450b365b165b1a4a154b5a354a3ba73b573b0737563b163a132513240316521432142a021703210a285b3658265a063a653a25351326032b571726172514251325140514031752165212170513043103210b3767653a05272617251405165215170217072507063605272515120)) = box7225_5_gram40_run0 := by decide +kernel

private def box7225_5_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_5_gram40_run0.bind (run row7225Orientation.signs 27 0xba43b4514351b541b450b365b165b1a4a154b5a354a3ba73b573b0737563b163a132513240316521432142a021703210a285b3658265))).map Grid.toRows)
private def box7225_5_gram40_run32 : Option (Grid 12) := box7225_5_gram40_run32Rows.map Grid.ofRows
private theorem box7225_5_gram40_run32_eq : (box7225_5_gram40_run0.bind (run row7225Orientation.signs 27 0xba43b4514351b541b450b365b165b1a4a154b5a354a3ba73b573b0737563b163a132513240316521432142a021703210a285b3658265)) = box7225_5_gram40_run32 := by decide +kernel

private theorem box7225_5_gram40_run : box7225_5_gram38_right.bind (run row7225Orientation.signs 59 0xba43b4514351b541b450b365b165b1a4a154b5a354a3ba73b573b0737563b163a132513240316521432142a021703210a285b3658265a063a653a25351326032b571726172514251325140514031752165212170513043103210b3767653a05272617251405165215170217072507063605272515120) = box7225_5_gram40_run32 :=
  run_from_eq row7225Orientation.signs 32 27 0xba43b4514351b541b450b365b165b1a4a154b5a354a3ba73b573b0737563b163a132513240316521432142a021703210a285b3658265a063a653a25351326032b571726172514251325140514031752165212170513043103210b3767653a05272617251405165215170217072507063605272515120 box7225_5_gram40_run0_eq (box7225_5_gram40_run32_eq)

def box7225_5_gram40 : Tree 12 := .close 59 0xba43b4514351b541b450b365b165b1a4a154b5a354a3ba73b573b0737563b163a132513240316521432142a021703210a285b3658265a063a653a25351326032b571726172514251325140514031752165212170513043103210b3767653a05272617251405165215170217072507063605272515120
private theorem box7225_5_gram40_checked : box7225_5_gram40.checkToFrom row7225Orientation.signs (fun _ => false) box7225_5_gram38_right = true :=
  Tree.checkToFrom_close_eq box7225_5_gram40_run (by decide +kernel)

def box7225_5_gram38 : Tree 12 := .split 4 0xb3a775a3a673a853 0 5 (115884939869993) box7225_5_gram39 box7225_5_gram40
private theorem box7225_5_gram38_checked : box7225_5_gram38.checkToFrom row7225Orientation.signs (fun _ => false) box7225_5_gram36_right = true :=
  Tree.checkToFrom_split_eq box7225_5_gram38_run box7225_5_gram38_left_eq box7225_5_gram38_right_eq box7225_5_gram39_checked box7225_5_gram40_checked

def box7225_5_gram36 : Tree 12 := .split 7 0xa6856521517075a351835163a853 3 10 (-41670096880623) box7225_5_gram37 box7225_5_gram38
private theorem box7225_5_gram36_checked : box7225_5_gram36.checkToFrom row7225Orientation.signs (fun _ => false) box7225_5_gram35_left = true :=
  Tree.checkToFrom_split_eq box7225_5_gram36_run box7225_5_gram36_left_eq box7225_5_gram36_right_eq box7225_5_gram37_checked box7225_5_gram38_checked

private def box7225_5_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_5_gram35_right.bind (run row7225Orientation.signs 18 0x53212170725051305320512032107063506321536053725132516521517075a370636053))).map Grid.toRows)
private def box7225_5_gram41_run0 : Option (Grid 12) := box7225_5_gram41_run0Rows.map Grid.ofRows
private theorem box7225_5_gram41_run0_eq : (box7225_5_gram35_right.bind (run row7225Orientation.signs 18 0x53212170725051305320512032107063506321536053725132516521517075a370636053)) = box7225_5_gram41_run0 := by decide +kernel

private theorem box7225_5_gram41_run : box7225_5_gram35_right.bind (run row7225Orientation.signs 18 0x53212170725051305320512032107063506321536053725132516521517075a370636053) = box7225_5_gram41_run0 :=
  box7225_5_gram41_run0_eq

def box7225_5_gram41 : Tree 12 := .close 18 0x53212170725051305320512032107063506321536053725132516521517075a370636053
private theorem box7225_5_gram41_checked : box7225_5_gram41.checkToFrom row7225Orientation.signs (fun _ => false) box7225_5_gram35_right = true :=
  Tree.checkToFrom_close_eq box7225_5_gram41_run (by decide +kernel)

def box7225_5_gram35 : Tree 12 := .split 0 0x0 3 5 (-42361172280489) box7225_5_gram36 box7225_5_gram41
private theorem box7225_5_gram35_checked : box7225_5_gram35.checkToFrom row7225Orientation.signs (fun _ => false) box7225_5_gram34_left = true :=
  Tree.checkToFrom_split_eq box7225_5_gram35_run box7225_5_gram35_left_eq box7225_5_gram35_right_eq box7225_5_gram36_checked box7225_5_gram41_checked

private def box7225_5_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_5_gram34_right.bind (run row7225Orientation.signs 32 0x51a4a1545163536254b1b571b47175216521742151607230613021303210b198b165a16591a4b5a38163536250626032ba71b5717251425175216521b870326051607230613021303210a6b7ba86b086a865b365a365b165a165b5a375a3ba53a653536250626032b5717561725165217680b8703260516087307130613021303210a6b7b086b365b165b5a375a37063ba53506260326521213042103210b5865186b3656521b870b57021303210b187b086b37675638163b870217032605160873061306520761080637063b06260525120))).map Grid.toRows)
private def box7225_5_gram42_run0 : Option (Grid 12) := box7225_5_gram42_run0Rows.map Grid.ofRows
private theorem box7225_5_gram42_run0_eq : (box7225_5_gram34_right.bind (run row7225Orientation.signs 32 0x51a4a1545163536254b1b571b47175216521742151607230613021303210b198b165a16591a4b5a38163536250626032ba71b5717251425175216521b870326051607230613021303210a6b7ba86b086a865b365a365b165a165b5a375a3ba53a653536250626032b5717561725165217680b8703260516087307130613021303210a6b7b086b365b165b5a375a37063ba53506260326521213042103210b5865186b3656521b870b57021303210b187b086b37675638163b870217032605160873061306520761080637063b06260525120)) = box7225_5_gram42_run0 := by decide +kernel

private def box7225_5_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_5_gram42_run0.bind (run row7225Orientation.signs 32 0x51a4a1545163536254b1b571b47175216521742151607230613021303210b198b165a16591a4b5a38163536250626032ba71b5717251425175216521b870326051607230613021303210a6b7ba86b086a865b365a365b165a165b5a375a3ba53a653536250626032b5717561725165217680b8703260516087307130613021303210a6b7b086b365b165b5a375a37063ba53))).map Grid.toRows)
private def box7225_5_gram42_run32 : Option (Grid 12) := box7225_5_gram42_run32Rows.map Grid.ofRows
private theorem box7225_5_gram42_run32_eq : (box7225_5_gram42_run0.bind (run row7225Orientation.signs 32 0x51a4a1545163536254b1b571b47175216521742151607230613021303210b198b165a16591a4b5a38163536250626032ba71b5717251425175216521b870326051607230613021303210a6b7ba86b086a865b365a365b165a165b5a375a3ba53a653536250626032b5717561725165217680b8703260516087307130613021303210a6b7b086b365b165b5a375a37063ba53)) = box7225_5_gram42_run32 := by decide +kernel

private def box7225_5_gram42_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_5_gram42_run32.bind (run row7225Orientation.signs 32 0x51a4a1545163536254b1b571b47175216521742151607230613021303210b198b165a16591a4b5a38163536250626032ba71b5717251425175216521b870326051607230613021303210a6b7ba86b086a865))).map Grid.toRows)
private def box7225_5_gram42_run64 : Option (Grid 12) := box7225_5_gram42_run64Rows.map Grid.ofRows
private theorem box7225_5_gram42_run64_eq : (box7225_5_gram42_run32.bind (run row7225Orientation.signs 32 0x51a4a1545163536254b1b571b47175216521742151607230613021303210b198b165a16591a4b5a38163536250626032ba71b5717251425175216521b870326051607230613021303210a6b7ba86b086a865)) = box7225_5_gram42_run64 := by decide +kernel

private def box7225_5_gram42_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_5_gram42_run64.bind (run row7225Orientation.signs 9 0x51a4a1545163536254b1b571b47175216521))).map Grid.toRows)
private def box7225_5_gram42_run96 : Option (Grid 12) := box7225_5_gram42_run96Rows.map Grid.ofRows
private theorem box7225_5_gram42_run96_eq : (box7225_5_gram42_run64.bind (run row7225Orientation.signs 9 0x51a4a1545163536254b1b571b47175216521)) = box7225_5_gram42_run96 := by decide +kernel

private theorem box7225_5_gram42_run : box7225_5_gram34_right.bind (run row7225Orientation.signs 105 0x51a4a1545163536254b1b571b47175216521742151607230613021303210b198b165a16591a4b5a38163536250626032ba71b5717251425175216521b870326051607230613021303210a6b7ba86b086a865b365a365b165a165b5a375a3ba53a653536250626032b5717561725165217680b8703260516087307130613021303210a6b7b086b365b165b5a375a37063ba53506260326521213042103210b5865186b3656521b870b57021303210b187b086b37675638163b870217032605160873061306520761080637063b06260525120) = box7225_5_gram42_run96 :=
  run_from_eq row7225Orientation.signs 32 73 0x51a4a1545163536254b1b571b47175216521742151607230613021303210b198b165a16591a4b5a38163536250626032ba71b5717251425175216521b870326051607230613021303210a6b7ba86b086a865b365a365b165a165b5a375a3ba53a653536250626032b5717561725165217680b8703260516087307130613021303210a6b7b086b365b165b5a375a37063ba53506260326521213042103210b5865186b3656521b870b57021303210b187b086b37675638163b870217032605160873061306520761080637063b06260525120 box7225_5_gram42_run0_eq (run_from_eq row7225Orientation.signs 32 41 0x51a4a1545163536254b1b571b47175216521742151607230613021303210b198b165a16591a4b5a38163536250626032ba71b5717251425175216521b870326051607230613021303210a6b7ba86b086a865b365a365b165a165b5a375a3ba53a653536250626032b5717561725165217680b8703260516087307130613021303210a6b7b086b365b165b5a375a37063ba53 box7225_5_gram42_run32_eq (run_from_eq row7225Orientation.signs 32 9 0x51a4a1545163536254b1b571b47175216521742151607230613021303210b198b165a16591a4b5a38163536250626032ba71b5717251425175216521b870326051607230613021303210a6b7ba86b086a865 box7225_5_gram42_run64_eq (box7225_5_gram42_run96_eq)))

def box7225_5_gram42 : Tree 12 := .close 105 0x51a4a1545163536254b1b571b47175216521742151607230613021303210b198b165a16591a4b5a38163536250626032ba71b5717251425175216521b870326051607230613021303210a6b7ba86b086a865b365a365b165a165b5a375a3ba53a653536250626032b5717561725165217680b8703260516087307130613021303210a6b7b086b365b165b5a375a37063ba53506260326521213042103210b5865186b3656521b870b57021303210b187b086b37675638163b870217032605160873061306520761080637063b06260525120
private theorem box7225_5_gram42_checked : box7225_5_gram42.checkToFrom row7225Orientation.signs (fun _ => false) box7225_5_gram34_right = true :=
  Tree.checkToFrom_close_eq box7225_5_gram42_run (by decide +kernel)

def box7225_5_gram34 : Tree 12 := .split 0 0x0 0 5 (135265216996455) box7225_5_gram35 box7225_5_gram42
private theorem box7225_5_gram34_checked : box7225_5_gram34.checkToFrom row7225Orientation.signs (fun _ => false) box7225_5_gram32_right = true :=
  Tree.checkToFrom_split_eq box7225_5_gram34_run box7225_5_gram34_left_eq box7225_5_gram34_right_eq box7225_5_gram35_checked box7225_5_gram42_checked

def box7225_5_gram32 : Tree 12 := .split 0 0x0 3 10 (-64356639523559) box7225_5_gram33 box7225_5_gram34
private theorem box7225_5_gram32_checked : box7225_5_gram32.checkToFrom row7225Orientation.signs (fun _ => false) box7225_5_gram12_right = true :=
  Tree.checkToFrom_split_eq box7225_5_gram32_run box7225_5_gram32_left_eq box7225_5_gram32_right_eq box7225_5_gram33_checked box7225_5_gram34_checked

def box7225_5_gram12 : Tree 12 := .split 3 0x605265215120 3 5 (-65738790323292) box7225_5_gram13 box7225_5_gram32
private theorem box7225_5_gram12_checked : box7225_5_gram12.checkToFrom row7225Orientation.signs (fun _ => false) box7225_5_gram4_right = true :=
  Tree.checkToFrom_split_eq box7225_5_gram12_run box7225_5_gram12_left_eq box7225_5_gram12_right_eq box7225_5_gram13_checked box7225_5_gram32_checked

def box7225_5_gram4 : Tree 12 := .split 0 0x0 0 5 (96504662743532) box7225_5_gram5 box7225_5_gram12
private theorem box7225_5_gram4_checked : box7225_5_gram4.checkToFrom row7225Orientation.signs (fun _ => false) box7225_5_gram2_right = true :=
  Tree.checkToFrom_split_eq box7225_5_gram4_run box7225_5_gram4_left_eq box7225_5_gram4_right_eq box7225_5_gram5_checked box7225_5_gram12_checked

def box7225_5_gram2 : Tree 12 := .split 18 0x21303210b286826582617261326121303210326121303210326121303210326121303210 3 10 (-109729724809432) box7225_5_gram3 box7225_5_gram4
private theorem box7225_5_gram2_checked : box7225_5_gram2.checkToFrom row7225Orientation.signs (fun _ => false) box7225_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box7225_5_gram2_run box7225_5_gram2_left_eq box7225_5_gram2_right_eq box7225_5_gram3_checked box7225_5_gram4_checked

def box7225_5_gram0 : Tree 12 := .split 20 0x326121303210326121303210326121305062326121303210b586b083516365824031723021303210 3 5 (-112494026408898) box7225_5_gram1 box7225_5_gram2
private theorem box7225_5_gram0_checked : box7225_5_gram0.checkToFrom row7225Orientation.signs (fun _ => false) box7225_5_start = true :=
  Tree.checkToFrom_split_eq box7225_5_gram0_run box7225_5_gram0_left_eq box7225_5_gram0_right_eq box7225_5_gram1_checked box7225_5_gram2_checked

def box7225_5 : CoherenceTree 12 := .box box7225_5_gram0

theorem box7225_5_checked : box7225_5.withAngles row7225Pattern row7225Orientation.signs row7225Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row7225Pattern) (s := row7225Orientation.signs) (cuts := row7225Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box7225_5_gram0)
    box7225_5_start_eq box7225_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
