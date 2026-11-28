module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part71.Row19788Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part71.Row19788Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 19788 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box19788_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row19788Pattern row19788Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box19788_11_start : Option (Grid 12) := box19788_11_startRows.map Grid.ofRows
private theorem box19788_11_start_eq : (some (angleStart row19788Pattern row19788Cuts (207851678114774, 208221114021707))) = box19788_11_start := by decide +kernel

private def box19788_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19788_11_start.bind (run row19788Orientation.signs 12 0x213032102153321021533210213032106375215321303210))).map Grid.toRows)
private def box19788_11_gram0_run0 : Option (Grid 12) := box19788_11_gram0_run0Rows.map Grid.ofRows
private theorem box19788_11_gram0_run0_eq : (box19788_11_start.bind (run row19788Orientation.signs 12 0x213032102153321021533210213032106375215321303210)) = box19788_11_gram0_run0 := by decide +kernel

private theorem box19788_11_gram0_run : box19788_11_start.bind (run row19788Orientation.signs 12 0x213032102153321021533210213032106375215321303210) = box19788_11_gram0_run0 :=
  box19788_11_gram0_run0_eq

private def box19788_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19788Orientation.signs box19788_11_gram0_run0 0 0 3 10 (-108186531048664) false).map Grid.toRows)
private def box19788_11_gram0_left : Option (Grid 12) := box19788_11_gram0_leftRows.map Grid.ofRows
private theorem box19788_11_gram0_left_eq : splitChild? row19788Orientation.signs box19788_11_gram0_run0 0 0 3 10 (-108186531048664) false = box19788_11_gram0_left := by decide +kernel

private def box19788_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19788Orientation.signs box19788_11_gram0_run0 0 0 3 10 (-108186531048664) true).map Grid.toRows)
private def box19788_11_gram0_right : Option (Grid 12) := box19788_11_gram0_rightRows.map Grid.ofRows
private theorem box19788_11_gram0_right_eq : splitChild? row19788Orientation.signs box19788_11_gram0_run0 0 0 3 10 (-108186531048664) true = box19788_11_gram0_right := by decide +kernel

private def box19788_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19788_11_gram0_left.bind (run row19788Orientation.signs 22 0x10535362653250212130632032102153536260526571502121306120321021a56052a1326032502121303210))).map Grid.toRows)
private def box19788_11_gram1_run0 : Option (Grid 12) := box19788_11_gram1_run0Rows.map Grid.ofRows
private theorem box19788_11_gram1_run0_eq : (box19788_11_gram0_left.bind (run row19788Orientation.signs 22 0x10535362653250212130632032102153536260526571502121306120321021a56052a1326032502121303210)) = box19788_11_gram1_run0 := by decide +kernel

private theorem box19788_11_gram1_run : box19788_11_gram0_left.bind (run row19788Orientation.signs 22 0x10535362653250212130632032102153536260526571502121306120321021a56052a1326032502121303210) = box19788_11_gram1_run0 :=
  box19788_11_gram1_run0_eq

def box19788_11_gram1 : Tree 12 := .close 22 0x10535362653250212130632032102153536260526571502121306120321021a56052a1326032502121303210
private theorem box19788_11_gram1_checked : box19788_11_gram1.checkToFrom row19788Orientation.signs (fun _ => false) box19788_11_gram0_left = true :=
  Tree.checkToFrom_close_eq box19788_11_gram1_run (by decide +kernel)

private def box19788_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19788_11_gram0_right.bind (run row19788Orientation.signs 19 0x6120321021532130321021536052213032102153603250212130321021533210215321303210))).map Grid.toRows)
private def box19788_11_gram2_run0 : Option (Grid 12) := box19788_11_gram2_run0Rows.map Grid.ofRows
private theorem box19788_11_gram2_run0_eq : (box19788_11_gram0_right.bind (run row19788Orientation.signs 19 0x6120321021532130321021536052213032102153603250212130321021533210215321303210)) = box19788_11_gram2_run0 := by decide +kernel

private theorem box19788_11_gram2_run : box19788_11_gram0_right.bind (run row19788Orientation.signs 19 0x6120321021532130321021536052213032102153603250212130321021533210215321303210) = box19788_11_gram2_run0 :=
  box19788_11_gram2_run0_eq

private def box19788_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19788Orientation.signs box19788_11_gram2_run0 0 0 1 10 (129474129431759) false).map Grid.toRows)
private def box19788_11_gram2_left : Option (Grid 12) := box19788_11_gram2_leftRows.map Grid.ofRows
private theorem box19788_11_gram2_left_eq : splitChild? row19788Orientation.signs box19788_11_gram2_run0 0 0 1 10 (129474129431759) false = box19788_11_gram2_left := by decide +kernel

private def box19788_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19788Orientation.signs box19788_11_gram2_run0 0 0 1 10 (129474129431759) true).map Grid.toRows)
private def box19788_11_gram2_right : Option (Grid 12) := box19788_11_gram2_rightRows.map Grid.ofRows
private theorem box19788_11_gram2_right_eq : splitChild? row19788Orientation.signs box19788_11_gram2_run0 0 0 1 10 (129474129431759) true = box19788_11_gram2_right := by decide +kernel

private def box19788_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19788_11_gram2_left.bind (run row19788Orientation.signs 7 0x31202153536265326320321021a5))).map Grid.toRows)
private def box19788_11_gram3_run0 : Option (Grid 12) := box19788_11_gram3_run0Rows.map Grid.ofRows
private theorem box19788_11_gram3_run0_eq : (box19788_11_gram2_left.bind (run row19788Orientation.signs 7 0x31202153536265326320321021a5)) = box19788_11_gram3_run0 := by decide +kernel

private theorem box19788_11_gram3_run : box19788_11_gram2_left.bind (run row19788Orientation.signs 7 0x31202153536265326320321021a5) = box19788_11_gram3_run0 :=
  box19788_11_gram3_run0_eq

def box19788_11_gram3 : Tree 12 := .close 7 0x31202153536265326320321021a5
private theorem box19788_11_gram3_checked : box19788_11_gram3.checkToFrom row19788Orientation.signs (fun _ => false) box19788_11_gram2_left = true :=
  Tree.checkToFrom_close_eq box19788_11_gram3_run (by decide +kernel)

private theorem box19788_11_gram4_run : box19788_11_gram2_right.bind (run row19788Orientation.signs 0 0x0) = box19788_11_gram2_right :=
  run_from_zero row19788Orientation.signs 0 box19788_11_gram2_right

private def box19788_11_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19788Orientation.signs box19788_11_gram2_right 0 0 3 10 (-66841250726881) false).map Grid.toRows)
private def box19788_11_gram4_left : Option (Grid 12) := box19788_11_gram4_leftRows.map Grid.ofRows
private theorem box19788_11_gram4_left_eq : splitChild? row19788Orientation.signs box19788_11_gram2_right 0 0 3 10 (-66841250726881) false = box19788_11_gram4_left := by decide +kernel

private def box19788_11_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19788Orientation.signs box19788_11_gram2_right 0 0 3 10 (-66841250726881) true).map Grid.toRows)
private def box19788_11_gram4_right : Option (Grid 12) := box19788_11_gram4_rightRows.map Grid.ofRows
private theorem box19788_11_gram4_right_eq : splitChild? row19788Orientation.signs box19788_11_gram2_right 0 0 3 10 (-66841250726881) true = box19788_11_gram4_right := by decide +kernel

private theorem box19788_11_gram5_run : box19788_11_gram4_left.bind (run row19788Orientation.signs 0 0x0) = box19788_11_gram4_left :=
  run_from_zero row19788Orientation.signs 0 box19788_11_gram4_left

private def box19788_11_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19788Orientation.signs box19788_11_gram4_left 0 0 1 10 (155258586278991) false).map Grid.toRows)
private def box19788_11_gram5_left : Option (Grid 12) := box19788_11_gram5_leftRows.map Grid.ofRows
private theorem box19788_11_gram5_left_eq : splitChild? row19788Orientation.signs box19788_11_gram4_left 0 0 1 10 (155258586278991) false = box19788_11_gram5_left := by decide +kernel

private def box19788_11_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19788Orientation.signs box19788_11_gram4_left 0 0 1 10 (155258586278991) true).map Grid.toRows)
private def box19788_11_gram5_right : Option (Grid 12) := box19788_11_gram5_rightRows.map Grid.ofRows
private theorem box19788_11_gram5_right_eq : splitChild? row19788Orientation.signs box19788_11_gram4_left 0 0 1 10 (155258586278991) true = box19788_11_gram5_right := by decide +kernel

private def box19788_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19788_11_gram5_left.bind (run row19788Orientation.signs 21 0x10535362653250212130632032102153536221303210637521535362657153412130321021a554a143a1))).map Grid.toRows)
private def box19788_11_gram6_run0 : Option (Grid 12) := box19788_11_gram6_run0Rows.map Grid.ofRows
private theorem box19788_11_gram6_run0_eq : (box19788_11_gram5_left.bind (run row19788Orientation.signs 21 0x10535362653250212130632032102153536221303210637521535362657153412130321021a554a143a1)) = box19788_11_gram6_run0 := by decide +kernel

private theorem box19788_11_gram6_run : box19788_11_gram5_left.bind (run row19788Orientation.signs 21 0x10535362653250212130632032102153536221303210637521535362657153412130321021a554a143a1) = box19788_11_gram6_run0 :=
  box19788_11_gram6_run0_eq

def box19788_11_gram6 : Tree 12 := .close 21 0x10535362653250212130632032102153536221303210637521535362657153412130321021a554a143a1
private theorem box19788_11_gram6_checked : box19788_11_gram6.checkToFrom row19788Orientation.signs (fun _ => false) box19788_11_gram5_left = true :=
  Tree.checkToFrom_close_eq box19788_11_gram6_run (by decide +kernel)

private def box19788_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19788_11_gram5_right.bind (run row19788Orientation.signs 1 0xa031))).map Grid.toRows)
private def box19788_11_gram7_run0 : Option (Grid 12) := box19788_11_gram7_run0Rows.map Grid.ofRows
private theorem box19788_11_gram7_run0_eq : (box19788_11_gram5_right.bind (run row19788Orientation.signs 1 0xa031)) = box19788_11_gram7_run0 := by decide +kernel

private theorem box19788_11_gram7_run : box19788_11_gram5_right.bind (run row19788Orientation.signs 1 0xa031) = box19788_11_gram7_run0 :=
  box19788_11_gram7_run0_eq

def box19788_11_gram7 : Tree 12 := .close 1 0xa031
private theorem box19788_11_gram7_checked : box19788_11_gram7.checkToFrom row19788Orientation.signs (fun _ => false) box19788_11_gram5_right = true :=
  Tree.checkToFrom_close_eq box19788_11_gram7_run (by decide +kernel)

def box19788_11_gram5 : Tree 12 := .split 0 0x0 1 10 (155258586278991) box19788_11_gram6 box19788_11_gram7
private theorem box19788_11_gram5_checked : box19788_11_gram5.checkToFrom row19788Orientation.signs (fun _ => false) box19788_11_gram4_left = true :=
  Tree.checkToFrom_split_eq box19788_11_gram5_run box19788_11_gram5_left_eq box19788_11_gram5_right_eq box19788_11_gram6_checked box19788_11_gram7_checked

private theorem box19788_11_gram8_run : box19788_11_gram4_right.bind (run row19788Orientation.signs 0 0x0) = box19788_11_gram4_right :=
  run_from_zero row19788Orientation.signs 0 box19788_11_gram4_right

private def box19788_11_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19788Orientation.signs box19788_11_gram4_right 0 0 1 10 (167041603046975) false).map Grid.toRows)
private def box19788_11_gram8_left : Option (Grid 12) := box19788_11_gram8_leftRows.map Grid.ofRows
private theorem box19788_11_gram8_left_eq : splitChild? row19788Orientation.signs box19788_11_gram4_right 0 0 1 10 (167041603046975) false = box19788_11_gram8_left := by decide +kernel

private def box19788_11_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19788Orientation.signs box19788_11_gram4_right 0 0 1 10 (167041603046975) true).map Grid.toRows)
private def box19788_11_gram8_right : Option (Grid 12) := box19788_11_gram8_rightRows.map Grid.ofRows
private theorem box19788_11_gram8_right_eq : splitChild? row19788Orientation.signs box19788_11_gram4_right 0 0 1 10 (167041603046975) true = box19788_11_gram8_right := by decide +kernel

private theorem box19788_11_gram9_run : box19788_11_gram8_left.bind (run row19788Orientation.signs 0 0x0) = box19788_11_gram8_left :=
  run_from_zero row19788Orientation.signs 0 box19788_11_gram8_left

private def box19788_11_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19788Orientation.signs box19788_11_gram8_left 0 0 3 10 (-46168610565990) false).map Grid.toRows)
private def box19788_11_gram9_left : Option (Grid 12) := box19788_11_gram9_leftRows.map Grid.ofRows
private theorem box19788_11_gram9_left_eq : splitChild? row19788Orientation.signs box19788_11_gram8_left 0 0 3 10 (-46168610565990) false = box19788_11_gram9_left := by decide +kernel

private def box19788_11_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19788Orientation.signs box19788_11_gram8_left 0 0 3 10 (-46168610565990) true).map Grid.toRows)
private def box19788_11_gram9_right : Option (Grid 12) := box19788_11_gram9_rightRows.map Grid.ofRows
private theorem box19788_11_gram9_right_eq : splitChild? row19788Orientation.signs box19788_11_gram8_left 0 0 3 10 (-46168610565990) true = box19788_11_gram9_right := by decide +kernel

private theorem box19788_11_gram10_run : box19788_11_gram9_left.bind (run row19788Orientation.signs 0 0x0) = box19788_11_gram9_left :=
  run_from_zero row19788Orientation.signs 0 box19788_11_gram9_left

private def box19788_11_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19788Orientation.signs box19788_11_gram9_left 0 0 1 10 (148257866239367) false).map Grid.toRows)
private def box19788_11_gram10_left : Option (Grid 12) := box19788_11_gram10_leftRows.map Grid.ofRows
private theorem box19788_11_gram10_left_eq : splitChild? row19788Orientation.signs box19788_11_gram9_left 0 0 1 10 (148257866239367) false = box19788_11_gram10_left := by decide +kernel

private def box19788_11_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19788Orientation.signs box19788_11_gram9_left 0 0 1 10 (148257866239367) true).map Grid.toRows)
private def box19788_11_gram10_right : Option (Grid 12) := box19788_11_gram10_rightRows.map Grid.ofRows
private theorem box19788_11_gram10_right_eq : splitChild? row19788Orientation.signs box19788_11_gram9_left 0 0 1 10 (148257866239367) true = box19788_11_gram10_right := by decide +kernel

private def box19788_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19788_11_gram10_left.bind (run row19788Orientation.signs 11 0x312021535362657161203210215353626571321021a5))).map Grid.toRows)
private def box19788_11_gram11_run0 : Option (Grid 12) := box19788_11_gram11_run0Rows.map Grid.ofRows
private theorem box19788_11_gram11_run0_eq : (box19788_11_gram10_left.bind (run row19788Orientation.signs 11 0x312021535362657161203210215353626571321021a5)) = box19788_11_gram11_run0 := by decide +kernel

private theorem box19788_11_gram11_run : box19788_11_gram10_left.bind (run row19788Orientation.signs 11 0x312021535362657161203210215353626571321021a5) = box19788_11_gram11_run0 :=
  box19788_11_gram11_run0_eq

def box19788_11_gram11 : Tree 12 := .close 11 0x312021535362657161203210215353626571321021a5
private theorem box19788_11_gram11_checked : box19788_11_gram11.checkToFrom row19788Orientation.signs (fun _ => false) box19788_11_gram10_left = true :=
  Tree.checkToFrom_close_eq box19788_11_gram11_run (by decide +kernel)

private def box19788_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19788_11_gram10_right.bind (run row19788Orientation.signs 17 0xa1535362653232106375215353626571534132a06320605254a143a150a1a051a031))).map Grid.toRows)
private def box19788_11_gram12_run0 : Option (Grid 12) := box19788_11_gram12_run0Rows.map Grid.ofRows
private theorem box19788_11_gram12_run0_eq : (box19788_11_gram10_right.bind (run row19788Orientation.signs 17 0xa1535362653232106375215353626571534132a06320605254a143a150a1a051a031)) = box19788_11_gram12_run0 := by decide +kernel

private theorem box19788_11_gram12_run : box19788_11_gram10_right.bind (run row19788Orientation.signs 17 0xa1535362653232106375215353626571534132a06320605254a143a150a1a051a031) = box19788_11_gram12_run0 :=
  box19788_11_gram12_run0_eq

def box19788_11_gram12 : Tree 12 := .close 17 0xa1535362653232106375215353626571534132a06320605254a143a150a1a051a031
private theorem box19788_11_gram12_checked : box19788_11_gram12.checkToFrom row19788Orientation.signs (fun _ => false) box19788_11_gram10_right = true :=
  Tree.checkToFrom_close_eq box19788_11_gram12_run (by decide +kernel)

def box19788_11_gram10 : Tree 12 := .split 0 0x0 1 10 (148257866239367) box19788_11_gram11 box19788_11_gram12
private theorem box19788_11_gram10_checked : box19788_11_gram10.checkToFrom row19788Orientation.signs (fun _ => false) box19788_11_gram9_left = true :=
  Tree.checkToFrom_split_eq box19788_11_gram10_run box19788_11_gram10_left_eq box19788_11_gram10_right_eq box19788_11_gram11_checked box19788_11_gram12_checked

private def box19788_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19788_11_gram9_right.bind (run row19788Orientation.signs 32 0x5362653263203210637575a3215353626052502121303210637575a321535362213032106375215353622130321075ba6375b7a375a3215353626571b3a7b3a5637575a3))).map Grid.toRows)
private def box19788_11_gram13_run0 : Option (Grid 12) := box19788_11_gram13_run0Rows.map Grid.ofRows
private theorem box19788_11_gram13_run0_eq : (box19788_11_gram9_right.bind (run row19788Orientation.signs 32 0x5362653263203210637575a3215353626052502121303210637575a321535362213032106375215353622130321075ba6375b7a375a3215353626571b3a7b3a5637575a3)) = box19788_11_gram13_run0 := by decide +kernel

private def box19788_11_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19788_11_gram13_run0.bind (run row19788Orientation.signs 2 0x53626532))).map Grid.toRows)
private def box19788_11_gram13_run32 : Option (Grid 12) := box19788_11_gram13_run32Rows.map Grid.ofRows
private theorem box19788_11_gram13_run32_eq : (box19788_11_gram13_run0.bind (run row19788Orientation.signs 2 0x53626532)) = box19788_11_gram13_run32 := by decide +kernel

private theorem box19788_11_gram13_run : box19788_11_gram9_right.bind (run row19788Orientation.signs 34 0x5362653263203210637575a3215353626052502121303210637575a321535362213032106375215353622130321075ba6375b7a375a3215353626571b3a7b3a5637575a3) = box19788_11_gram13_run32 :=
  run_from_eq row19788Orientation.signs 32 2 0x5362653263203210637575a3215353626052502121303210637575a321535362213032106375215353622130321075ba6375b7a375a3215353626571b3a7b3a5637575a3 box19788_11_gram13_run0_eq (box19788_11_gram13_run32_eq)

def box19788_11_gram13 : Tree 12 := .close 34 0x5362653263203210637575a3215353626052502121303210637575a321535362213032106375215353622130321075ba6375b7a375a3215353626571b3a7b3a5637575a3
private theorem box19788_11_gram13_checked : box19788_11_gram13.checkToFrom row19788Orientation.signs (fun _ => false) box19788_11_gram9_right = true :=
  Tree.checkToFrom_close_eq box19788_11_gram13_run (by decide +kernel)

def box19788_11_gram9 : Tree 12 := .split 0 0x0 3 10 (-46168610565990) box19788_11_gram10 box19788_11_gram13
private theorem box19788_11_gram9_checked : box19788_11_gram9.checkToFrom row19788Orientation.signs (fun _ => false) box19788_11_gram8_left = true :=
  Tree.checkToFrom_split_eq box19788_11_gram9_run box19788_11_gram9_left_eq box19788_11_gram9_right_eq box19788_11_gram10_checked box19788_11_gram13_checked

private def box19788_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19788_11_gram8_right.bind (run row19788Orientation.signs 14 0xa53153623210215353623210637521536571534175bab7a154a143a1))).map Grid.toRows)
private def box19788_11_gram14_run0 : Option (Grid 12) := box19788_11_gram14_run0Rows.map Grid.ofRows
private theorem box19788_11_gram14_run0_eq : (box19788_11_gram8_right.bind (run row19788Orientation.signs 14 0xa53153623210215353623210637521536571534175bab7a154a143a1)) = box19788_11_gram14_run0 := by decide +kernel

private theorem box19788_11_gram14_run : box19788_11_gram8_right.bind (run row19788Orientation.signs 14 0xa53153623210215353623210637521536571534175bab7a154a143a1) = box19788_11_gram14_run0 :=
  box19788_11_gram14_run0_eq

def box19788_11_gram14 : Tree 12 := .close 14 0xa53153623210215353623210637521536571534175bab7a154a143a1
private theorem box19788_11_gram14_checked : box19788_11_gram14.checkToFrom row19788Orientation.signs (fun _ => false) box19788_11_gram8_right = true :=
  Tree.checkToFrom_close_eq box19788_11_gram14_run (by decide +kernel)

def box19788_11_gram8 : Tree 12 := .split 0 0x0 1 10 (167041603046975) box19788_11_gram9 box19788_11_gram14
private theorem box19788_11_gram8_checked : box19788_11_gram8.checkToFrom row19788Orientation.signs (fun _ => false) box19788_11_gram4_right = true :=
  Tree.checkToFrom_split_eq box19788_11_gram8_run box19788_11_gram8_left_eq box19788_11_gram8_right_eq box19788_11_gram9_checked box19788_11_gram14_checked

def box19788_11_gram4 : Tree 12 := .split 0 0x0 3 10 (-66841250726881) box19788_11_gram5 box19788_11_gram8
private theorem box19788_11_gram4_checked : box19788_11_gram4.checkToFrom row19788Orientation.signs (fun _ => false) box19788_11_gram2_right = true :=
  Tree.checkToFrom_split_eq box19788_11_gram4_run box19788_11_gram4_left_eq box19788_11_gram4_right_eq box19788_11_gram5_checked box19788_11_gram8_checked

def box19788_11_gram2 : Tree 12 := .split 19 0x6120321021532130321021536052213032102153603250212130321021533210215321303210 1 10 (129474129431759) box19788_11_gram3 box19788_11_gram4
private theorem box19788_11_gram2_checked : box19788_11_gram2.checkToFrom row19788Orientation.signs (fun _ => false) box19788_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box19788_11_gram2_run box19788_11_gram2_left_eq box19788_11_gram2_right_eq box19788_11_gram3_checked box19788_11_gram4_checked

def box19788_11_gram0 : Tree 12 := .split 12 0x213032102153321021533210213032106375215321303210 3 10 (-108186531048664) box19788_11_gram1 box19788_11_gram2
private theorem box19788_11_gram0_checked : box19788_11_gram0.checkToFrom row19788Orientation.signs (fun _ => false) box19788_11_start = true :=
  Tree.checkToFrom_split_eq box19788_11_gram0_run box19788_11_gram0_left_eq box19788_11_gram0_right_eq box19788_11_gram1_checked box19788_11_gram2_checked

def box19788_11 : CoherenceTree 12 := .box box19788_11_gram0

theorem box19788_11_checked : box19788_11.withAngles row19788Pattern row19788Orientation.signs row19788Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row19788Pattern) (s := row19788Orientation.signs) (cuts := row19788Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box19788_11_gram0)
    box19788_11_start_eq box19788_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
