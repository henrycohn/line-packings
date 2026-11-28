module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part71.Row19788Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part71.Row19788Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 19788 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box19788_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row19788Pattern row19788Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box19788_9_start : Option (Grid 12) := box19788_9_startRows.map Grid.ofRows
private theorem box19788_9_start_eq : (some (angleStart row19788Pattern row19788Cuts (207112806300908, 207482242207841))) = box19788_9_start := by decide +kernel

private def box19788_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19788_9_start.bind (run row19788Orientation.signs 15 0x21303210215321303210215332102153213032106375a175215321303210))).map Grid.toRows)
private def box19788_9_gram0_run0 : Option (Grid 12) := box19788_9_gram0_run0Rows.map Grid.ofRows
private theorem box19788_9_gram0_run0_eq : (box19788_9_start.bind (run row19788Orientation.signs 15 0x21303210215321303210215332102153213032106375a175215321303210)) = box19788_9_gram0_run0 := by decide +kernel

private theorem box19788_9_gram0_run : box19788_9_start.bind (run row19788Orientation.signs 15 0x21303210215321303210215332102153213032106375a175215321303210) = box19788_9_gram0_run0 :=
  box19788_9_gram0_run0_eq

private def box19788_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19788Orientation.signs box19788_9_gram0_run0 0 0 3 10 (-107463826868208) false).map Grid.toRows)
private def box19788_9_gram0_left : Option (Grid 12) := box19788_9_gram0_leftRows.map Grid.ofRows
private theorem box19788_9_gram0_left_eq : splitChild? row19788Orientation.signs box19788_9_gram0_run0 0 0 3 10 (-107463826868208) false = box19788_9_gram0_left := by decide +kernel

private def box19788_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19788Orientation.signs box19788_9_gram0_run0 0 0 3 10 (-107463826868208) true).map Grid.toRows)
private def box19788_9_gram0_right : Option (Grid 12) := box19788_9_gram0_rightRows.map Grid.ofRows
private theorem box19788_9_gram0_right_eq : splitChild? row19788Orientation.signs box19788_9_gram0_run0 0 0 3 10 (-107463826868208) true = box19788_9_gram0_right := by decide +kernel

private def box19788_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19788_9_gram0_left.bind (run row19788Orientation.signs 16 0x312021535362321021535362657121306120321021a56052a132603250213210))).map Grid.toRows)
private def box19788_9_gram1_run0 : Option (Grid 12) := box19788_9_gram1_run0Rows.map Grid.ofRows
private theorem box19788_9_gram1_run0_eq : (box19788_9_gram0_left.bind (run row19788Orientation.signs 16 0x312021535362321021535362657121306120321021a56052a132603250213210)) = box19788_9_gram1_run0 := by decide +kernel

private theorem box19788_9_gram1_run : box19788_9_gram0_left.bind (run row19788Orientation.signs 16 0x312021535362321021535362657121306120321021a56052a132603250213210) = box19788_9_gram1_run0 :=
  box19788_9_gram1_run0_eq

def box19788_9_gram1 : Tree 12 := .close 16 0x312021535362321021535362657121306120321021a56052a132603250213210
private theorem box19788_9_gram1_checked : box19788_9_gram1.checkToFrom row19788Orientation.signs (fun _ => false) box19788_9_gram0_left = true :=
  Tree.checkToFrom_close_eq box19788_9_gram1_run (by decide +kernel)

private def box19788_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19788_9_gram0_right.bind (run row19788Orientation.signs 17 0x61203210213032102153213032102153605260322130321021535021213032102153))).map Grid.toRows)
private def box19788_9_gram2_run0 : Option (Grid 12) := box19788_9_gram2_run0Rows.map Grid.ofRows
private theorem box19788_9_gram2_run0_eq : (box19788_9_gram0_right.bind (run row19788Orientation.signs 17 0x61203210213032102153213032102153605260322130321021535021213032102153)) = box19788_9_gram2_run0 := by decide +kernel

private theorem box19788_9_gram2_run : box19788_9_gram0_right.bind (run row19788Orientation.signs 17 0x61203210213032102153213032102153605260322130321021535021213032102153) = box19788_9_gram2_run0 :=
  box19788_9_gram2_run0_eq

private def box19788_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19788Orientation.signs box19788_9_gram2_run0 0 0 1 10 (129475738619135) false).map Grid.toRows)
private def box19788_9_gram2_left : Option (Grid 12) := box19788_9_gram2_leftRows.map Grid.ofRows
private theorem box19788_9_gram2_left_eq : splitChild? row19788Orientation.signs box19788_9_gram2_run0 0 0 1 10 (129475738619135) false = box19788_9_gram2_left := by decide +kernel

private def box19788_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19788Orientation.signs box19788_9_gram2_run0 0 0 1 10 (129475738619135) true).map Grid.toRows)
private def box19788_9_gram2_right : Option (Grid 12) := box19788_9_gram2_rightRows.map Grid.ofRows
private theorem box19788_9_gram2_right_eq : splitChild? row19788Orientation.signs box19788_9_gram2_run0 0 0 1 10 (129475738619135) true = box19788_9_gram2_right := by decide +kernel

private def box19788_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19788_9_gram2_left.bind (run row19788Orientation.signs 17 0x605265326032635132515021213061203210215353626532603221306320321021a5))).map Grid.toRows)
private def box19788_9_gram3_run0 : Option (Grid 12) := box19788_9_gram3_run0Rows.map Grid.ofRows
private theorem box19788_9_gram3_run0_eq : (box19788_9_gram2_left.bind (run row19788Orientation.signs 17 0x605265326032635132515021213061203210215353626532603221306320321021a5)) = box19788_9_gram3_run0 := by decide +kernel

private theorem box19788_9_gram3_run : box19788_9_gram2_left.bind (run row19788Orientation.signs 17 0x605265326032635132515021213061203210215353626532603221306320321021a5) = box19788_9_gram3_run0 :=
  box19788_9_gram3_run0_eq

def box19788_9_gram3 : Tree 12 := .close 17 0x605265326032635132515021213061203210215353626532603221306320321021a5
private theorem box19788_9_gram3_checked : box19788_9_gram3.checkToFrom row19788Orientation.signs (fun _ => false) box19788_9_gram2_left = true :=
  Tree.checkToFrom_close_eq box19788_9_gram3_run (by decide +kernel)

private theorem box19788_9_gram4_run : box19788_9_gram2_right.bind (run row19788Orientation.signs 0 0x0) = box19788_9_gram2_right :=
  run_from_zero row19788Orientation.signs 0 box19788_9_gram2_right

private def box19788_9_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19788Orientation.signs box19788_9_gram2_right 0 0 3 10 (-65390616865061) false).map Grid.toRows)
private def box19788_9_gram4_left : Option (Grid 12) := box19788_9_gram4_leftRows.map Grid.ofRows
private theorem box19788_9_gram4_left_eq : splitChild? row19788Orientation.signs box19788_9_gram2_right 0 0 3 10 (-65390616865061) false = box19788_9_gram4_left := by decide +kernel

private def box19788_9_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19788Orientation.signs box19788_9_gram2_right 0 0 3 10 (-65390616865061) true).map Grid.toRows)
private def box19788_9_gram4_right : Option (Grid 12) := box19788_9_gram4_rightRows.map Grid.ofRows
private theorem box19788_9_gram4_right_eq : splitChild? row19788Orientation.signs box19788_9_gram2_right 0 0 3 10 (-65390616865061) true = box19788_9_gram4_right := by decide +kernel

private theorem box19788_9_gram5_run : box19788_9_gram4_left.bind (run row19788Orientation.signs 0 0x0) = box19788_9_gram4_left :=
  run_from_zero row19788Orientation.signs 0 box19788_9_gram4_left

private def box19788_9_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19788Orientation.signs box19788_9_gram4_left 0 0 1 10 (155509842813905) false).map Grid.toRows)
private def box19788_9_gram5_left : Option (Grid 12) := box19788_9_gram5_leftRows.map Grid.ofRows
private theorem box19788_9_gram5_left_eq : splitChild? row19788Orientation.signs box19788_9_gram4_left 0 0 1 10 (155509842813905) false = box19788_9_gram5_left := by decide +kernel

private def box19788_9_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19788Orientation.signs box19788_9_gram4_left 0 0 1 10 (155509842813905) true).map Grid.toRows)
private def box19788_9_gram5_right : Option (Grid 12) := box19788_9_gram5_rightRows.map Grid.ofRows
private theorem box19788_9_gram5_right_eq : splitChild? row19788Orientation.signs box19788_9_gram4_left 0 0 1 10 (155509842813905) true = box19788_9_gram5_right := by decide +kernel

private def box19788_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19788_9_gram5_left.bind (run row19788Orientation.signs 25 0x536265326320321021535362213032102153536232102153536232102153536232106375657153412130321021a554a143a1))).map Grid.toRows)
private def box19788_9_gram6_run0 : Option (Grid 12) := box19788_9_gram6_run0Rows.map Grid.ofRows
private theorem box19788_9_gram6_run0_eq : (box19788_9_gram5_left.bind (run row19788Orientation.signs 25 0x536265326320321021535362213032102153536232102153536232102153536232106375657153412130321021a554a143a1)) = box19788_9_gram6_run0 := by decide +kernel

private theorem box19788_9_gram6_run : box19788_9_gram5_left.bind (run row19788Orientation.signs 25 0x536265326320321021535362213032102153536232102153536232102153536232106375657153412130321021a554a143a1) = box19788_9_gram6_run0 :=
  box19788_9_gram6_run0_eq

def box19788_9_gram6 : Tree 12 := .close 25 0x536265326320321021535362213032102153536232102153536232102153536232106375657153412130321021a554a143a1
private theorem box19788_9_gram6_checked : box19788_9_gram6.checkToFrom row19788Orientation.signs (fun _ => false) box19788_9_gram5_left = true :=
  Tree.checkToFrom_close_eq box19788_9_gram6_run (by decide +kernel)

private def box19788_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19788_9_gram5_right.bind (run row19788Orientation.signs 1 0xa031))).map Grid.toRows)
private def box19788_9_gram7_run0 : Option (Grid 12) := box19788_9_gram7_run0Rows.map Grid.ofRows
private theorem box19788_9_gram7_run0_eq : (box19788_9_gram5_right.bind (run row19788Orientation.signs 1 0xa031)) = box19788_9_gram7_run0 := by decide +kernel

private theorem box19788_9_gram7_run : box19788_9_gram5_right.bind (run row19788Orientation.signs 1 0xa031) = box19788_9_gram7_run0 :=
  box19788_9_gram7_run0_eq

def box19788_9_gram7 : Tree 12 := .close 1 0xa031
private theorem box19788_9_gram7_checked : box19788_9_gram7.checkToFrom row19788Orientation.signs (fun _ => false) box19788_9_gram5_right = true :=
  Tree.checkToFrom_close_eq box19788_9_gram7_run (by decide +kernel)

def box19788_9_gram5 : Tree 12 := .split 0 0x0 1 10 (155509842813905) box19788_9_gram6 box19788_9_gram7
private theorem box19788_9_gram5_checked : box19788_9_gram5.checkToFrom row19788Orientation.signs (fun _ => false) box19788_9_gram4_left = true :=
  Tree.checkToFrom_split_eq box19788_9_gram5_run box19788_9_gram5_left_eq box19788_9_gram5_right_eq box19788_9_gram6_checked box19788_9_gram7_checked

private theorem box19788_9_gram8_run : box19788_9_gram4_right.bind (run row19788Orientation.signs 0 0x0) = box19788_9_gram4_right :=
  run_from_zero row19788Orientation.signs 0 box19788_9_gram4_right

private def box19788_9_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19788Orientation.signs box19788_9_gram4_right 0 0 1 10 (167951523250564) false).map Grid.toRows)
private def box19788_9_gram8_left : Option (Grid 12) := box19788_9_gram8_leftRows.map Grid.ofRows
private theorem box19788_9_gram8_left_eq : splitChild? row19788Orientation.signs box19788_9_gram4_right 0 0 1 10 (167951523250564) false = box19788_9_gram8_left := by decide +kernel

private def box19788_9_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19788Orientation.signs box19788_9_gram4_right 0 0 1 10 (167951523250564) true).map Grid.toRows)
private def box19788_9_gram8_right : Option (Grid 12) := box19788_9_gram8_rightRows.map Grid.ofRows
private theorem box19788_9_gram8_right_eq : splitChild? row19788Orientation.signs box19788_9_gram4_right 0 0 1 10 (167951523250564) true = box19788_9_gram8_right := by decide +kernel

private theorem box19788_9_gram9_run : box19788_9_gram8_left.bind (run row19788Orientation.signs 0 0x0) = box19788_9_gram8_left :=
  run_from_zero row19788Orientation.signs 0 box19788_9_gram8_left

private def box19788_9_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19788Orientation.signs box19788_9_gram8_left 0 0 3 10 (-44354011863488) false).map Grid.toRows)
private def box19788_9_gram9_left : Option (Grid 12) := box19788_9_gram9_leftRows.map Grid.ofRows
private theorem box19788_9_gram9_left_eq : splitChild? row19788Orientation.signs box19788_9_gram8_left 0 0 3 10 (-44354011863488) false = box19788_9_gram9_left := by decide +kernel

private def box19788_9_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19788Orientation.signs box19788_9_gram8_left 0 0 3 10 (-44354011863488) true).map Grid.toRows)
private def box19788_9_gram9_right : Option (Grid 12) := box19788_9_gram9_rightRows.map Grid.ofRows
private theorem box19788_9_gram9_right_eq : splitChild? row19788Orientation.signs box19788_9_gram8_left 0 0 3 10 (-44354011863488) true = box19788_9_gram9_right := by decide +kernel

private theorem box19788_9_gram10_run : box19788_9_gram9_left.bind (run row19788Orientation.signs 0 0x0) = box19788_9_gram9_left :=
  run_from_zero row19788Orientation.signs 0 box19788_9_gram9_left

private def box19788_9_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19788Orientation.signs box19788_9_gram9_left 0 0 1 10 (148713630934849) false).map Grid.toRows)
private def box19788_9_gram10_left : Option (Grid 12) := box19788_9_gram10_leftRows.map Grid.ofRows
private theorem box19788_9_gram10_left_eq : splitChild? row19788Orientation.signs box19788_9_gram9_left 0 0 1 10 (148713630934849) false = box19788_9_gram10_left := by decide +kernel

private def box19788_9_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19788Orientation.signs box19788_9_gram9_left 0 0 1 10 (148713630934849) true).map Grid.toRows)
private def box19788_9_gram10_right : Option (Grid 12) := box19788_9_gram10_rightRows.map Grid.ofRows
private theorem box19788_9_gram10_right_eq : splitChild? row19788Orientation.signs box19788_9_gram9_left 0 0 1 10 (148713630934849) true = box19788_9_gram10_right := by decide +kernel

private def box19788_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19788_9_gram10_left.bind (run row19788Orientation.signs 17 0x536265325321213063203210215353622130632032102153536265712130321021a5))).map Grid.toRows)
private def box19788_9_gram11_run0 : Option (Grid 12) := box19788_9_gram11_run0Rows.map Grid.ofRows
private theorem box19788_9_gram11_run0_eq : (box19788_9_gram10_left.bind (run row19788Orientation.signs 17 0x536265325321213063203210215353622130632032102153536265712130321021a5)) = box19788_9_gram11_run0 := by decide +kernel

private theorem box19788_9_gram11_run : box19788_9_gram10_left.bind (run row19788Orientation.signs 17 0x536265325321213063203210215353622130632032102153536265712130321021a5) = box19788_9_gram11_run0 :=
  box19788_9_gram11_run0_eq

def box19788_9_gram11 : Tree 12 := .close 17 0x536265325321213063203210215353622130632032102153536265712130321021a5
private theorem box19788_9_gram11_checked : box19788_9_gram11.checkToFrom row19788Orientation.signs (fun _ => false) box19788_9_gram10_left = true :=
  Tree.checkToFrom_close_eq box19788_9_gram11_run (by decide +kernel)

private def box19788_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19788_9_gram10_right.bind (run row19788Orientation.signs 18 0x53626320321021535362213032106375215353626571534132a071a354a143a1a051a031))).map Grid.toRows)
private def box19788_9_gram12_run0 : Option (Grid 12) := box19788_9_gram12_run0Rows.map Grid.ofRows
private theorem box19788_9_gram12_run0_eq : (box19788_9_gram10_right.bind (run row19788Orientation.signs 18 0x53626320321021535362213032106375215353626571534132a071a354a143a1a051a031)) = box19788_9_gram12_run0 := by decide +kernel

private theorem box19788_9_gram12_run : box19788_9_gram10_right.bind (run row19788Orientation.signs 18 0x53626320321021535362213032106375215353626571534132a071a354a143a1a051a031) = box19788_9_gram12_run0 :=
  box19788_9_gram12_run0_eq

def box19788_9_gram12 : Tree 12 := .close 18 0x53626320321021535362213032106375215353626571534132a071a354a143a1a051a031
private theorem box19788_9_gram12_checked : box19788_9_gram12.checkToFrom row19788Orientation.signs (fun _ => false) box19788_9_gram10_right = true :=
  Tree.checkToFrom_close_eq box19788_9_gram12_run (by decide +kernel)

def box19788_9_gram10 : Tree 12 := .split 0 0x0 1 10 (148713630934849) box19788_9_gram11 box19788_9_gram12
private theorem box19788_9_gram10_checked : box19788_9_gram10.checkToFrom row19788Orientation.signs (fun _ => false) box19788_9_gram9_left = true :=
  Tree.checkToFrom_split_eq box19788_9_gram10_run box19788_9_gram10_left_eq box19788_9_gram10_right_eq box19788_9_gram11_checked box19788_9_gram12_checked

private def box19788_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19788_9_gram9_right.bind (run row19788Orientation.signs 32 0x5362653263203210637575a3215353626052502121303210637575a3215353622130321021535362213032102153536221303210637521535362657175ba6375b7a375bab3a8a8b3b7a3b3a7b3a5))).map Grid.toRows)
private def box19788_9_gram13_run0 : Option (Grid 12) := box19788_9_gram13_run0Rows.map Grid.ofRows
private theorem box19788_9_gram13_run0_eq : (box19788_9_gram9_right.bind (run row19788Orientation.signs 32 0x5362653263203210637575a3215353626052502121303210637575a3215353622130321021535362213032102153536221303210637521535362657175ba6375b7a375bab3a8a8b3b7a3b3a7b3a5)) = box19788_9_gram13_run0 := by decide +kernel

private def box19788_9_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19788_9_gram13_run0.bind (run row19788Orientation.signs 7 0x5362653263203210637575a32153))).map Grid.toRows)
private def box19788_9_gram13_run32 : Option (Grid 12) := box19788_9_gram13_run32Rows.map Grid.ofRows
private theorem box19788_9_gram13_run32_eq : (box19788_9_gram13_run0.bind (run row19788Orientation.signs 7 0x5362653263203210637575a32153)) = box19788_9_gram13_run32 := by decide +kernel

private theorem box19788_9_gram13_run : box19788_9_gram9_right.bind (run row19788Orientation.signs 39 0x5362653263203210637575a3215353626052502121303210637575a3215353622130321021535362213032102153536221303210637521535362657175ba6375b7a375bab3a8a8b3b7a3b3a7b3a5) = box19788_9_gram13_run32 :=
  run_from_eq row19788Orientation.signs 32 7 0x5362653263203210637575a3215353626052502121303210637575a3215353622130321021535362213032102153536221303210637521535362657175ba6375b7a375bab3a8a8b3b7a3b3a7b3a5 box19788_9_gram13_run0_eq (box19788_9_gram13_run32_eq)

def box19788_9_gram13 : Tree 12 := .close 39 0x5362653263203210637575a3215353626052502121303210637575a3215353622130321021535362213032102153536221303210637521535362657175ba6375b7a375bab3a8a8b3b7a3b3a7b3a5
private theorem box19788_9_gram13_checked : box19788_9_gram13.checkToFrom row19788Orientation.signs (fun _ => false) box19788_9_gram9_right = true :=
  Tree.checkToFrom_close_eq box19788_9_gram13_run (by decide +kernel)

def box19788_9_gram9 : Tree 12 := .split 0 0x0 3 10 (-44354011863488) box19788_9_gram10 box19788_9_gram13
private theorem box19788_9_gram9_checked : box19788_9_gram9.checkToFrom row19788Orientation.signs (fun _ => false) box19788_9_gram8_left = true :=
  Tree.checkToFrom_split_eq box19788_9_gram9_run box19788_9_gram9_left_eq box19788_9_gram9_right_eq box19788_9_gram10_checked box19788_9_gram13_checked

private def box19788_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19788_9_gram8_right.bind (run row19788Orientation.signs 32 0xa5315362321063752153536253412130321075ba637521535362b7a154a143a1321075bab1a56375a17521535362b7a12130321075bab1a56375a17571a32153b7a16571a351534175ba71a3b7a154a143a1a351))).map Grid.toRows)
private def box19788_9_gram14_run0 : Option (Grid 12) := box19788_9_gram14_run0Rows.map Grid.ofRows
private theorem box19788_9_gram14_run0_eq : (box19788_9_gram8_right.bind (run row19788Orientation.signs 32 0xa5315362321063752153536253412130321075ba637521535362b7a154a143a1321075bab1a56375a17521535362b7a12130321075bab1a56375a17571a32153b7a16571a351534175ba71a3b7a154a143a1a351)) = box19788_9_gram14_run0 := by decide +kernel

private def box19788_9_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19788_9_gram14_run0.bind (run row19788Orientation.signs 10 0xa5315362321063752153536253412130321075ba))).map Grid.toRows)
private def box19788_9_gram14_run32 : Option (Grid 12) := box19788_9_gram14_run32Rows.map Grid.ofRows
private theorem box19788_9_gram14_run32_eq : (box19788_9_gram14_run0.bind (run row19788Orientation.signs 10 0xa5315362321063752153536253412130321075ba)) = box19788_9_gram14_run32 := by decide +kernel

private theorem box19788_9_gram14_run : box19788_9_gram8_right.bind (run row19788Orientation.signs 42 0xa5315362321063752153536253412130321075ba637521535362b7a154a143a1321075bab1a56375a17521535362b7a12130321075bab1a56375a17571a32153b7a16571a351534175ba71a3b7a154a143a1a351) = box19788_9_gram14_run32 :=
  run_from_eq row19788Orientation.signs 32 10 0xa5315362321063752153536253412130321075ba637521535362b7a154a143a1321075bab1a56375a17521535362b7a12130321075bab1a56375a17571a32153b7a16571a351534175ba71a3b7a154a143a1a351 box19788_9_gram14_run0_eq (box19788_9_gram14_run32_eq)

def box19788_9_gram14 : Tree 12 := .close 42 0xa5315362321063752153536253412130321075ba637521535362b7a154a143a1321075bab1a56375a17521535362b7a12130321075bab1a56375a17571a32153b7a16571a351534175ba71a3b7a154a143a1a351
private theorem box19788_9_gram14_checked : box19788_9_gram14.checkToFrom row19788Orientation.signs (fun _ => false) box19788_9_gram8_right = true :=
  Tree.checkToFrom_close_eq box19788_9_gram14_run (by decide +kernel)

def box19788_9_gram8 : Tree 12 := .split 0 0x0 1 10 (167951523250564) box19788_9_gram9 box19788_9_gram14
private theorem box19788_9_gram8_checked : box19788_9_gram8.checkToFrom row19788Orientation.signs (fun _ => false) box19788_9_gram4_right = true :=
  Tree.checkToFrom_split_eq box19788_9_gram8_run box19788_9_gram8_left_eq box19788_9_gram8_right_eq box19788_9_gram9_checked box19788_9_gram14_checked

def box19788_9_gram4 : Tree 12 := .split 0 0x0 3 10 (-65390616865061) box19788_9_gram5 box19788_9_gram8
private theorem box19788_9_gram4_checked : box19788_9_gram4.checkToFrom row19788Orientation.signs (fun _ => false) box19788_9_gram2_right = true :=
  Tree.checkToFrom_split_eq box19788_9_gram4_run box19788_9_gram4_left_eq box19788_9_gram4_right_eq box19788_9_gram5_checked box19788_9_gram8_checked

def box19788_9_gram2 : Tree 12 := .split 17 0x61203210213032102153213032102153605260322130321021535021213032102153 1 10 (129475738619135) box19788_9_gram3 box19788_9_gram4
private theorem box19788_9_gram2_checked : box19788_9_gram2.checkToFrom row19788Orientation.signs (fun _ => false) box19788_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box19788_9_gram2_run box19788_9_gram2_left_eq box19788_9_gram2_right_eq box19788_9_gram3_checked box19788_9_gram4_checked

def box19788_9_gram0 : Tree 12 := .split 15 0x21303210215321303210215332102153213032106375a175215321303210 3 10 (-107463826868208) box19788_9_gram1 box19788_9_gram2
private theorem box19788_9_gram0_checked : box19788_9_gram0.checkToFrom row19788Orientation.signs (fun _ => false) box19788_9_start = true :=
  Tree.checkToFrom_split_eq box19788_9_gram0_run box19788_9_gram0_left_eq box19788_9_gram0_right_eq box19788_9_gram1_checked box19788_9_gram2_checked

def box19788_9 : CoherenceTree 12 := .box box19788_9_gram0

theorem box19788_9_checked : box19788_9.withAngles row19788Pattern row19788Orientation.signs row19788Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row19788Pattern) (s := row19788Orientation.signs) (cuts := row19788Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box19788_9_gram0)
    box19788_9_start_eq box19788_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
