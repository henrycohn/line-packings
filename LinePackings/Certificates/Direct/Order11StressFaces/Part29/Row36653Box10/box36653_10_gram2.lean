module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box10.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box10.Bounds

/-! # Gram checks for row 36653 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36653_10_gram2_run : box36653_10_gram1_left.bind (run row36653Orientation.signs 0 0x0) = box36653_10_gram1_left :=
  run_from_zero row36653Orientation.signs 0 box36653_10_gram1_left

private def box36653_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram1_left 0 0 5 8 (-98743659251047) false).map Grid.toRows)
private def box36653_10_gram2_left : Option (Grid 11) := box36653_10_gram2_leftRows.map Grid.ofRows
private theorem box36653_10_gram2_left_eq : splitChild? row36653Orientation.signs box36653_10_gram1_left 0 0 5 8 (-98743659251047) false = box36653_10_gram2_left := by decide +kernel

private def box36653_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram1_left 0 0 5 8 (-98743659251047) true).map Grid.toRows)
private def box36653_10_gram2_right : Option (Grid 11) := box36653_10_gram2_rightRows.map Grid.ofRows
private theorem box36653_10_gram2_right_eq : splitChild? row36653Orientation.signs box36653_10_gram1_left 0 0 5 8 (-98743659251047) true = box36653_10_gram2_right := by decide +kernel

private theorem box36653_10_gram3_run : box36653_10_gram2_left.bind (run row36653Orientation.signs 0 0x0) = box36653_10_gram2_left :=
  run_from_zero row36653Orientation.signs 0 box36653_10_gram2_left

private def box36653_10_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram2_left 0 0 0 5 (48642364048420) false).map Grid.toRows)
private def box36653_10_gram3_left : Option (Grid 11) := box36653_10_gram3_leftRows.map Grid.ofRows
private theorem box36653_10_gram3_left_eq : splitChild? row36653Orientation.signs box36653_10_gram2_left 0 0 0 5 (48642364048420) false = box36653_10_gram3_left := by decide +kernel

private def box36653_10_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram2_left 0 0 0 5 (48642364048420) true).map Grid.toRows)
private def box36653_10_gram3_right : Option (Grid 11) := box36653_10_gram3_rightRows.map Grid.ofRows
private theorem box36653_10_gram3_right_eq : splitChild? row36653Orientation.signs box36653_10_gram2_left 0 0 0 5 (48642364048420) true = box36653_10_gram3_right := by decide +kernel

private def box36653_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram3_left.bind (run row36653Orientation.signs 3 0x50212150a051))).map Grid.toRows)
private def box36653_10_gram4_run0 : Option (Grid 11) := box36653_10_gram4_run0Rows.map Grid.ofRows
private theorem box36653_10_gram4_run0_eq : (box36653_10_gram3_left.bind (run row36653Orientation.signs 3 0x50212150a051)) = box36653_10_gram4_run0 := by decide +kernel

private theorem box36653_10_gram4_run : box36653_10_gram3_left.bind (run row36653Orientation.signs 3 0x50212150a051) = box36653_10_gram4_run0 :=
  box36653_10_gram4_run0_eq

private def box36653_10_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram4_run0 0 0 0 8 (48642364048420) false).map Grid.toRows)
private def box36653_10_gram4_left : Option (Grid 11) := box36653_10_gram4_leftRows.map Grid.ofRows
private theorem box36653_10_gram4_left_eq : splitChild? row36653Orientation.signs box36653_10_gram4_run0 0 0 0 8 (48642364048420) false = box36653_10_gram4_left := by decide +kernel

private def box36653_10_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram4_run0 0 0 0 8 (48642364048420) true).map Grid.toRows)
private def box36653_10_gram4_right : Option (Grid 11) := box36653_10_gram4_rightRows.map Grid.ofRows
private theorem box36653_10_gram4_right_eq : splitChild? row36653Orientation.signs box36653_10_gram4_run0 0 0 0 8 (48642364048420) true = box36653_10_gram4_right := by decide +kernel

private def box36653_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram4_left.bind (run row36653Orientation.signs 8 0x805185a050a880a5a083851080a5a083))).map Grid.toRows)
private def box36653_10_gram5_run0 : Option (Grid 11) := box36653_10_gram5_run0Rows.map Grid.ofRows
private theorem box36653_10_gram5_run0_eq : (box36653_10_gram4_left.bind (run row36653Orientation.signs 8 0x805185a050a880a5a083851080a5a083)) = box36653_10_gram5_run0 := by decide +kernel

private theorem box36653_10_gram5_run : box36653_10_gram4_left.bind (run row36653Orientation.signs 8 0x805185a050a880a5a083851080a5a083) = box36653_10_gram5_run0 :=
  box36653_10_gram5_run0_eq

def box36653_10_gram5 : Tree 11 := .close 8 0x805185a050a880a5a083851080a5a083
private theorem box36653_10_gram5_checked : box36653_10_gram5.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram4_left = true :=
  Tree.checkToFrom_close_eq box36653_10_gram5_run (by decide +kernel)

private def box36653_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram4_right.bind (run row36653Orientation.signs 3 0x8210a0838150))).map Grid.toRows)
private def box36653_10_gram6_run0 : Option (Grid 11) := box36653_10_gram6_run0Rows.map Grid.ofRows
private theorem box36653_10_gram6_run0_eq : (box36653_10_gram4_right.bind (run row36653Orientation.signs 3 0x8210a0838150)) = box36653_10_gram6_run0 := by decide +kernel

private theorem box36653_10_gram6_run : box36653_10_gram4_right.bind (run row36653Orientation.signs 3 0x8210a0838150) = box36653_10_gram6_run0 :=
  box36653_10_gram6_run0_eq

private def box36653_10_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram6_run0 0 0 5 8 (-148844954453674) false).map Grid.toRows)
private def box36653_10_gram6_left : Option (Grid 11) := box36653_10_gram6_leftRows.map Grid.ofRows
private theorem box36653_10_gram6_left_eq : splitChild? row36653Orientation.signs box36653_10_gram6_run0 0 0 5 8 (-148844954453674) false = box36653_10_gram6_left := by decide +kernel

private def box36653_10_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram6_run0 0 0 5 8 (-148844954453674) true).map Grid.toRows)
private def box36653_10_gram6_right : Option (Grid 11) := box36653_10_gram6_rightRows.map Grid.ofRows
private theorem box36653_10_gram6_right_eq : splitChild? row36653Orientation.signs box36653_10_gram6_run0 0 0 5 8 (-148844954453674) true = box36653_10_gram6_right := by decide +kernel

private def box36653_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram6_left.bind (run row36653Orientation.signs 3 0x80a5a052a285))).map Grid.toRows)
private def box36653_10_gram7_run0 : Option (Grid 11) := box36653_10_gram7_run0Rows.map Grid.ofRows
private theorem box36653_10_gram7_run0_eq : (box36653_10_gram6_left.bind (run row36653Orientation.signs 3 0x80a5a052a285)) = box36653_10_gram7_run0 := by decide +kernel

private theorem box36653_10_gram7_run : box36653_10_gram6_left.bind (run row36653Orientation.signs 3 0x80a5a052a285) = box36653_10_gram7_run0 :=
  box36653_10_gram7_run0_eq

def box36653_10_gram7 : Tree 11 := .close 3 0x80a5a052a285
private theorem box36653_10_gram7_checked : box36653_10_gram7.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram6_left = true :=
  Tree.checkToFrom_close_eq box36653_10_gram7_run (by decide +kernel)

private def box36653_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram6_right.bind (run row36653Orientation.signs 3 0x80a5a052a285))).map Grid.toRows)
private def box36653_10_gram8_run0 : Option (Grid 11) := box36653_10_gram8_run0Rows.map Grid.ofRows
private theorem box36653_10_gram8_run0_eq : (box36653_10_gram6_right.bind (run row36653Orientation.signs 3 0x80a5a052a285)) = box36653_10_gram8_run0 := by decide +kernel

private theorem box36653_10_gram8_run : box36653_10_gram6_right.bind (run row36653Orientation.signs 3 0x80a5a052a285) = box36653_10_gram8_run0 :=
  box36653_10_gram8_run0_eq

def box36653_10_gram8 : Tree 11 := .close 3 0x80a5a052a285
private theorem box36653_10_gram8_checked : box36653_10_gram8.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram6_right = true :=
  Tree.checkToFrom_close_eq box36653_10_gram8_run (by decide +kernel)

def box36653_10_gram6 : Tree 11 := .split 3 0x8210a0838150 5 8 (-148844954453674) box36653_10_gram7 box36653_10_gram8
private theorem box36653_10_gram6_checked : box36653_10_gram6.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram4_right = true :=
  Tree.checkToFrom_split_eq box36653_10_gram6_run box36653_10_gram6_left_eq box36653_10_gram6_right_eq box36653_10_gram7_checked box36653_10_gram8_checked

def box36653_10_gram4 : Tree 11 := .split 3 0x50212150a051 0 8 (48642364048420) box36653_10_gram5 box36653_10_gram6
private theorem box36653_10_gram4_checked : box36653_10_gram4.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram3_left = true :=
  Tree.checkToFrom_split_eq box36653_10_gram4_run box36653_10_gram4_left_eq box36653_10_gram4_right_eq box36653_10_gram5_checked box36653_10_gram6_checked

private def box36653_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram3_right.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_10_gram9_run0 : Option (Grid 11) := box36653_10_gram9_run0Rows.map Grid.ofRows
private theorem box36653_10_gram9_run0_eq : (box36653_10_gram3_right.bind (run row36653Orientation.signs 1 0x2150)) = box36653_10_gram9_run0 := by decide +kernel

private theorem box36653_10_gram9_run : box36653_10_gram3_right.bind (run row36653Orientation.signs 1 0x2150) = box36653_10_gram9_run0 :=
  box36653_10_gram9_run0_eq

private def box36653_10_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram9_run0 0 0 0 8 (48642364048420) false).map Grid.toRows)
private def box36653_10_gram9_left : Option (Grid 11) := box36653_10_gram9_leftRows.map Grid.ofRows
private theorem box36653_10_gram9_left_eq : splitChild? row36653Orientation.signs box36653_10_gram9_run0 0 0 0 8 (48642364048420) false = box36653_10_gram9_left := by decide +kernel

private def box36653_10_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram9_run0 0 0 0 8 (48642364048420) true).map Grid.toRows)
private def box36653_10_gram9_right : Option (Grid 11) := box36653_10_gram9_rightRows.map Grid.ofRows
private theorem box36653_10_gram9_right_eq : splitChild? row36653Orientation.signs box36653_10_gram9_run0 0 0 0 8 (48642364048420) true = box36653_10_gram9_right := by decide +kernel

private def box36653_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram9_left.bind (run row36653Orientation.signs 5 0x603282303210a0833180))).map Grid.toRows)
private def box36653_10_gram10_run0 : Option (Grid 11) := box36653_10_gram10_run0Rows.map Grid.ofRows
private theorem box36653_10_gram10_run0_eq : (box36653_10_gram9_left.bind (run row36653Orientation.signs 5 0x603282303210a0833180)) = box36653_10_gram10_run0 := by decide +kernel

private theorem box36653_10_gram10_run : box36653_10_gram9_left.bind (run row36653Orientation.signs 5 0x603282303210a0833180) = box36653_10_gram10_run0 :=
  box36653_10_gram10_run0_eq

private def box36653_10_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram10_run0 0 0 5 8 (-148844954453674) false).map Grid.toRows)
private def box36653_10_gram10_left : Option (Grid 11) := box36653_10_gram10_leftRows.map Grid.ofRows
private theorem box36653_10_gram10_left_eq : splitChild? row36653Orientation.signs box36653_10_gram10_run0 0 0 5 8 (-148844954453674) false = box36653_10_gram10_left := by decide +kernel

private def box36653_10_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram10_run0 0 0 5 8 (-148844954453674) true).map Grid.toRows)
private def box36653_10_gram10_right : Option (Grid 11) := box36653_10_gram10_rightRows.map Grid.ofRows
private theorem box36653_10_gram10_right_eq : splitChild? row36653Orientation.signs box36653_10_gram10_run0 0 0 5 8 (-148844954453674) true = box36653_10_gram10_right := by decide +kernel

private def box36653_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram10_left.bind (run row36653Orientation.signs 4 0xa052a685a28565a8))).map Grid.toRows)
private def box36653_10_gram11_run0 : Option (Grid 11) := box36653_10_gram11_run0Rows.map Grid.ofRows
private theorem box36653_10_gram11_run0_eq : (box36653_10_gram10_left.bind (run row36653Orientation.signs 4 0xa052a685a28565a8)) = box36653_10_gram11_run0 := by decide +kernel

private theorem box36653_10_gram11_run : box36653_10_gram10_left.bind (run row36653Orientation.signs 4 0xa052a685a28565a8) = box36653_10_gram11_run0 :=
  box36653_10_gram11_run0_eq

private def box36653_10_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram11_run0 0 0 0 5 (73693011649733) false).map Grid.toRows)
private def box36653_10_gram11_left : Option (Grid 11) := box36653_10_gram11_leftRows.map Grid.ofRows
private theorem box36653_10_gram11_left_eq : splitChild? row36653Orientation.signs box36653_10_gram11_run0 0 0 0 5 (73693011649733) false = box36653_10_gram11_left := by decide +kernel

private def box36653_10_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram11_run0 0 0 0 5 (73693011649733) true).map Grid.toRows)
private def box36653_10_gram11_right : Option (Grid 11) := box36653_10_gram11_rightRows.map Grid.ofRows
private theorem box36653_10_gram11_right_eq : splitChild? row36653Orientation.signs box36653_10_gram11_run0 0 0 0 5 (73693011649733) true = box36653_10_gram11_right := by decide +kernel

private def box36653_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram11_left.bind (run row36653Orientation.signs 2 0x80a5a085))).map Grid.toRows)
private def box36653_10_gram12_run0 : Option (Grid 11) := box36653_10_gram12_run0Rows.map Grid.ofRows
private theorem box36653_10_gram12_run0_eq : (box36653_10_gram11_left.bind (run row36653Orientation.signs 2 0x80a5a085)) = box36653_10_gram12_run0 := by decide +kernel

private theorem box36653_10_gram12_run : box36653_10_gram11_left.bind (run row36653Orientation.signs 2 0x80a5a085) = box36653_10_gram12_run0 :=
  box36653_10_gram12_run0_eq

def box36653_10_gram12 : Tree 11 := .close 2 0x80a5a085
private theorem box36653_10_gram12_checked : box36653_10_gram12.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram11_left = true :=
  Tree.checkToFrom_close_eq box36653_10_gram12_run (by decide +kernel)

private def box36653_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram11_right.bind (run row36653Orientation.signs 8 0x80a5a063a362a6803210a08560522150))).map Grid.toRows)
private def box36653_10_gram13_run0 : Option (Grid 11) := box36653_10_gram13_run0Rows.map Grid.ofRows
private theorem box36653_10_gram13_run0_eq : (box36653_10_gram11_right.bind (run row36653Orientation.signs 8 0x80a5a063a362a6803210a08560522150)) = box36653_10_gram13_run0 := by decide +kernel

private theorem box36653_10_gram13_run : box36653_10_gram11_right.bind (run row36653Orientation.signs 8 0x80a5a063a362a6803210a08560522150) = box36653_10_gram13_run0 :=
  box36653_10_gram13_run0_eq

def box36653_10_gram13 : Tree 11 := .close 8 0x80a5a063a362a6803210a08560522150
private theorem box36653_10_gram13_checked : box36653_10_gram13.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram11_right = true :=
  Tree.checkToFrom_close_eq box36653_10_gram13_run (by decide +kernel)

def box36653_10_gram11 : Tree 11 := .split 4 0xa052a685a28565a8 0 5 (73693011649733) box36653_10_gram12 box36653_10_gram13
private theorem box36653_10_gram11_checked : box36653_10_gram11.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram10_left = true :=
  Tree.checkToFrom_split_eq box36653_10_gram11_run box36653_10_gram11_left_eq box36653_10_gram11_right_eq box36653_10_gram12_checked box36653_10_gram13_checked

private def box36653_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram10_right.bind (run row36653Orientation.signs 3 0xa05253a8a285))).map Grid.toRows)
private def box36653_10_gram14_run0 : Option (Grid 11) := box36653_10_gram14_run0Rows.map Grid.ofRows
private theorem box36653_10_gram14_run0_eq : (box36653_10_gram10_right.bind (run row36653Orientation.signs 3 0xa05253a8a285)) = box36653_10_gram14_run0 := by decide +kernel

private theorem box36653_10_gram14_run : box36653_10_gram10_right.bind (run row36653Orientation.signs 3 0xa05253a8a285) = box36653_10_gram14_run0 :=
  box36653_10_gram14_run0_eq

private def box36653_10_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram14_run0 0 0 0 5 (73693011649733) false).map Grid.toRows)
private def box36653_10_gram14_left : Option (Grid 11) := box36653_10_gram14_leftRows.map Grid.ofRows
private theorem box36653_10_gram14_left_eq : splitChild? row36653Orientation.signs box36653_10_gram14_run0 0 0 0 5 (73693011649733) false = box36653_10_gram14_left := by decide +kernel

private def box36653_10_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram14_run0 0 0 0 5 (73693011649733) true).map Grid.toRows)
private def box36653_10_gram14_right : Option (Grid 11) := box36653_10_gram14_rightRows.map Grid.ofRows
private theorem box36653_10_gram14_right_eq : splitChild? row36653Orientation.signs box36653_10_gram14_run0 0 0 0 5 (73693011649733) true = box36653_10_gram14_right := by decide +kernel

private def box36653_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram14_left.bind (run row36653Orientation.signs 8 0x65a3a3615361a6806580a1806180815053206120312053a850a880a5a685a0856085658285a082502150))).map Grid.toRows)
private def box36653_10_gram15_run0 : Option (Grid 11) := box36653_10_gram15_run0Rows.map Grid.ofRows
private theorem box36653_10_gram15_run0_eq : (box36653_10_gram14_left.bind (run row36653Orientation.signs 8 0x65a3a3615361a6806580a1806180815053206120312053a850a880a5a685a0856085658285a082502150)) = box36653_10_gram15_run0 := by decide +kernel

private def box36653_10_gram15_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram15_run0.bind (run row36653Orientation.signs 8 0x65a3a3615361a6806580a1806180815053206120312053a850a8))).map Grid.toRows)
private def box36653_10_gram15_run8 : Option (Grid 11) := box36653_10_gram15_run8Rows.map Grid.ofRows
private theorem box36653_10_gram15_run8_eq : (box36653_10_gram15_run0.bind (run row36653Orientation.signs 8 0x65a3a3615361a6806580a1806180815053206120312053a850a8)) = box36653_10_gram15_run8 := by decide +kernel

private def box36653_10_gram15_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram15_run8.bind (run row36653Orientation.signs 5 0x65a3a3615361a6806580))).map Grid.toRows)
private def box36653_10_gram15_run16 : Option (Grid 11) := box36653_10_gram15_run16Rows.map Grid.ofRows
private theorem box36653_10_gram15_run16_eq : (box36653_10_gram15_run8.bind (run row36653Orientation.signs 5 0x65a3a3615361a6806580)) = box36653_10_gram15_run16 := by decide +kernel

private theorem box36653_10_gram15_run : box36653_10_gram14_left.bind (run row36653Orientation.signs 21 0x65a3a3615361a6806580a1806180815053206120312053a850a880a5a685a0856085658285a082502150) = box36653_10_gram15_run16 :=
  run_from_eq row36653Orientation.signs 8 13 0x65a3a3615361a6806580a1806180815053206120312053a850a880a5a685a0856085658285a082502150 box36653_10_gram15_run0_eq (run_from_eq row36653Orientation.signs 8 5 0x65a3a3615361a6806580a1806180815053206120312053a850a8 box36653_10_gram15_run8_eq (box36653_10_gram15_run16_eq))

def box36653_10_gram15 : Tree 11 := .close 21 0x65a3a3615361a6806580a1806180815053206120312053a850a880a5a685a0856085658285a082502150
private theorem box36653_10_gram15_checked : box36653_10_gram15.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram14_left = true :=
  Tree.checkToFrom_close_eq box36653_10_gram15_run (by decide +kernel)

private def box36653_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram14_right.bind (run row36653Orientation.signs 8 0x65325320312032106085658282502150))).map Grid.toRows)
private def box36653_10_gram16_run0 : Option (Grid 11) := box36653_10_gram16_run0Rows.map Grid.ofRows
private theorem box36653_10_gram16_run0_eq : (box36653_10_gram14_right.bind (run row36653Orientation.signs 8 0x65325320312032106085658282502150)) = box36653_10_gram16_run0 := by decide +kernel

private theorem box36653_10_gram16_run : box36653_10_gram14_right.bind (run row36653Orientation.signs 8 0x65325320312032106085658282502150) = box36653_10_gram16_run0 :=
  box36653_10_gram16_run0_eq

private def box36653_10_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram16_run0 0 0 5 8 (-123794306852361) false).map Grid.toRows)
private def box36653_10_gram16_left : Option (Grid 11) := box36653_10_gram16_leftRows.map Grid.ofRows
private theorem box36653_10_gram16_left_eq : splitChild? row36653Orientation.signs box36653_10_gram16_run0 0 0 5 8 (-123794306852361) false = box36653_10_gram16_left := by decide +kernel

private def box36653_10_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram16_run0 0 0 5 8 (-123794306852361) true).map Grid.toRows)
private def box36653_10_gram16_right : Option (Grid 11) := box36653_10_gram16_rightRows.map Grid.ofRows
private theorem box36653_10_gram16_right_eq : splitChild? row36653Orientation.signs box36653_10_gram16_run0 0 0 5 8 (-123794306852361) true = box36653_10_gram16_right := by decide +kernel

private def box36653_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram16_left.bind (run row36653Orientation.signs 8 0x5320321053a83152a380325053a8a38680a5a685a0856580))).map Grid.toRows)
private def box36653_10_gram17_run0 : Option (Grid 11) := box36653_10_gram17_run0Rows.map Grid.ofRows
private theorem box36653_10_gram17_run0_eq : (box36653_10_gram16_left.bind (run row36653Orientation.signs 8 0x5320321053a83152a380325053a8a38680a5a685a0856580)) = box36653_10_gram17_run0 := by decide +kernel

private def box36653_10_gram17_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram17_run0.bind (run row36653Orientation.signs 4 0x5320321053a83152))).map Grid.toRows)
private def box36653_10_gram17_run8 : Option (Grid 11) := box36653_10_gram17_run8Rows.map Grid.ofRows
private theorem box36653_10_gram17_run8_eq : (box36653_10_gram17_run0.bind (run row36653Orientation.signs 4 0x5320321053a83152)) = box36653_10_gram17_run8 := by decide +kernel

private theorem box36653_10_gram17_run : box36653_10_gram16_left.bind (run row36653Orientation.signs 12 0x5320321053a83152a380325053a8a38680a5a685a0856580) = box36653_10_gram17_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0x5320321053a83152a380325053a8a38680a5a685a0856580 box36653_10_gram17_run0_eq (box36653_10_gram17_run8_eq)

def box36653_10_gram17 : Tree 11 := .close 12 0x5320321053a83152a380325053a8a38680a5a685a0856580
private theorem box36653_10_gram17_checked : box36653_10_gram17.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram16_left = true :=
  Tree.checkToFrom_close_eq box36653_10_gram17_run (by decide +kernel)

private def box36653_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram16_right.bind (run row36653Orientation.signs 8 0x531053a8a3653152321053a8a386a6856582318082508150))).map Grid.toRows)
private def box36653_10_gram18_run0 : Option (Grid 11) := box36653_10_gram18_run0Rows.map Grid.ofRows
private theorem box36653_10_gram18_run0_eq : (box36653_10_gram16_right.bind (run row36653Orientation.signs 8 0x531053a8a3653152321053a8a386a6856582318082508150)) = box36653_10_gram18_run0 := by decide +kernel

private def box36653_10_gram18_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram18_run0.bind (run row36653Orientation.signs 4 0x531053a8a3653152))).map Grid.toRows)
private def box36653_10_gram18_run8 : Option (Grid 11) := box36653_10_gram18_run8Rows.map Grid.ofRows
private theorem box36653_10_gram18_run8_eq : (box36653_10_gram18_run0.bind (run row36653Orientation.signs 4 0x531053a8a3653152)) = box36653_10_gram18_run8 := by decide +kernel

private theorem box36653_10_gram18_run : box36653_10_gram16_right.bind (run row36653Orientation.signs 12 0x531053a8a3653152321053a8a386a6856582318082508150) = box36653_10_gram18_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0x531053a8a3653152321053a8a386a6856582318082508150 box36653_10_gram18_run0_eq (box36653_10_gram18_run8_eq)

def box36653_10_gram18 : Tree 11 := .close 12 0x531053a8a3653152321053a8a386a6856582318082508150
private theorem box36653_10_gram18_checked : box36653_10_gram18.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram16_right = true :=
  Tree.checkToFrom_close_eq box36653_10_gram18_run (by decide +kernel)

def box36653_10_gram16 : Tree 11 := .split 8 0x65325320312032106085658282502150 5 8 (-123794306852361) box36653_10_gram17 box36653_10_gram18
private theorem box36653_10_gram16_checked : box36653_10_gram16.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram14_right = true :=
  Tree.checkToFrom_split_eq box36653_10_gram16_run box36653_10_gram16_left_eq box36653_10_gram16_right_eq box36653_10_gram17_checked box36653_10_gram18_checked

def box36653_10_gram14 : Tree 11 := .split 3 0xa05253a8a285 0 5 (73693011649733) box36653_10_gram15 box36653_10_gram16
private theorem box36653_10_gram14_checked : box36653_10_gram14.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram10_right = true :=
  Tree.checkToFrom_split_eq box36653_10_gram14_run box36653_10_gram14_left_eq box36653_10_gram14_right_eq box36653_10_gram15_checked box36653_10_gram16_checked

def box36653_10_gram10 : Tree 11 := .split 5 0x603282303210a0833180 5 8 (-148844954453674) box36653_10_gram11 box36653_10_gram14
private theorem box36653_10_gram10_checked : box36653_10_gram10.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram9_left = true :=
  Tree.checkToFrom_split_eq box36653_10_gram10_run box36653_10_gram10_left_eq box36653_10_gram10_right_eq box36653_10_gram11_checked box36653_10_gram14_checked

private def box36653_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram9_right.bind (run row36653Orientation.signs 1 0xa083))).map Grid.toRows)
private def box36653_10_gram19_run0 : Option (Grid 11) := box36653_10_gram19_run0Rows.map Grid.ofRows
private theorem box36653_10_gram19_run0_eq : (box36653_10_gram9_right.bind (run row36653Orientation.signs 1 0xa083)) = box36653_10_gram19_run0 := by decide +kernel

private theorem box36653_10_gram19_run : box36653_10_gram9_right.bind (run row36653Orientation.signs 1 0xa083) = box36653_10_gram19_run0 :=
  box36653_10_gram19_run0_eq

private def box36653_10_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram19_run0 0 0 5 8 (-148844954453674) false).map Grid.toRows)
private def box36653_10_gram19_left : Option (Grid 11) := box36653_10_gram19_leftRows.map Grid.ofRows
private theorem box36653_10_gram19_left_eq : splitChild? row36653Orientation.signs box36653_10_gram19_run0 0 0 5 8 (-148844954453674) false = box36653_10_gram19_left := by decide +kernel

private def box36653_10_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram19_run0 0 0 5 8 (-148844954453674) true).map Grid.toRows)
private def box36653_10_gram19_right : Option (Grid 11) := box36653_10_gram19_rightRows.map Grid.ofRows
private theorem box36653_10_gram19_right_eq : splitChild? row36653Orientation.signs box36653_10_gram19_run0 0 0 5 8 (-148844954453674) true = box36653_10_gram19_right := by decide +kernel

private def box36653_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram19_left.bind (run row36653Orientation.signs 5 0xa285821065a854a88150))).map Grid.toRows)
private def box36653_10_gram20_run0 : Option (Grid 11) := box36653_10_gram20_run0Rows.map Grid.ofRows
private theorem box36653_10_gram20_run0_eq : (box36653_10_gram19_left.bind (run row36653Orientation.signs 5 0xa285821065a854a88150)) = box36653_10_gram20_run0 := by decide +kernel

private theorem box36653_10_gram20_run : box36653_10_gram19_left.bind (run row36653Orientation.signs 5 0xa285821065a854a88150) = box36653_10_gram20_run0 :=
  box36653_10_gram20_run0_eq

private def box36653_10_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram20_run0 0 0 0 5 (73693011649733) false).map Grid.toRows)
private def box36653_10_gram20_left : Option (Grid 11) := box36653_10_gram20_leftRows.map Grid.ofRows
private theorem box36653_10_gram20_left_eq : splitChild? row36653Orientation.signs box36653_10_gram20_run0 0 0 0 5 (73693011649733) false = box36653_10_gram20_left := by decide +kernel

private def box36653_10_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram20_run0 0 0 0 5 (73693011649733) true).map Grid.toRows)
private def box36653_10_gram20_right : Option (Grid 11) := box36653_10_gram20_rightRows.map Grid.ofRows
private theorem box36653_10_gram20_right_eq : splitChild? row36653Orientation.signs box36653_10_gram20_run0 0 0 0 5 (73693011649733) true = box36653_10_gram20_right := by decide +kernel

private def box36653_10_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram20_left.bind (run row36653Orientation.signs 8 0x50a880a5a054a083541080a540a5a0524051))).map Grid.toRows)
private def box36653_10_gram21_run0 : Option (Grid 11) := box36653_10_gram21_run0Rows.map Grid.ofRows
private theorem box36653_10_gram21_run0_eq : (box36653_10_gram20_left.bind (run row36653Orientation.signs 8 0x50a880a5a054a083541080a540a5a0524051)) = box36653_10_gram21_run0 := by decide +kernel

private def box36653_10_gram21_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram21_run0.bind (run row36653Orientation.signs 1 0x50a8))).map Grid.toRows)
private def box36653_10_gram21_run8 : Option (Grid 11) := box36653_10_gram21_run8Rows.map Grid.ofRows
private theorem box36653_10_gram21_run8_eq : (box36653_10_gram21_run0.bind (run row36653Orientation.signs 1 0x50a8)) = box36653_10_gram21_run8 := by decide +kernel

private theorem box36653_10_gram21_run : box36653_10_gram20_left.bind (run row36653Orientation.signs 9 0x50a880a5a054a083541080a540a5a0524051) = box36653_10_gram21_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x50a880a5a054a083541080a540a5a0524051 box36653_10_gram21_run0_eq (box36653_10_gram21_run8_eq)

def box36653_10_gram21 : Tree 11 := .close 9 0x50a880a5a054a083541080a540a5a0524051
private theorem box36653_10_gram21_checked : box36653_10_gram21.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram20_left = true :=
  Tree.checkToFrom_close_eq box36653_10_gram21_run (by decide +kernel)

private def box36653_10_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram20_right.bind (run row36653Orientation.signs 6 0xa054a052a285821060522150))).map Grid.toRows)
private def box36653_10_gram22_run0 : Option (Grid 11) := box36653_10_gram22_run0Rows.map Grid.ofRows
private theorem box36653_10_gram22_run0_eq : (box36653_10_gram20_right.bind (run row36653Orientation.signs 6 0xa054a052a285821060522150)) = box36653_10_gram22_run0 := by decide +kernel

private theorem box36653_10_gram22_run : box36653_10_gram20_right.bind (run row36653Orientation.signs 6 0xa054a052a285821060522150) = box36653_10_gram22_run0 :=
  box36653_10_gram22_run0_eq

private def box36653_10_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram22_run0 0 0 0 8 (73693011649733) false).map Grid.toRows)
private def box36653_10_gram22_left : Option (Grid 11) := box36653_10_gram22_leftRows.map Grid.ofRows
private theorem box36653_10_gram22_left_eq : splitChild? row36653Orientation.signs box36653_10_gram22_run0 0 0 0 8 (73693011649733) false = box36653_10_gram22_left := by decide +kernel

private def box36653_10_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram22_run0 0 0 0 8 (73693011649733) true).map Grid.toRows)
private def box36653_10_gram22_right : Option (Grid 11) := box36653_10_gram22_rightRows.map Grid.ofRows
private theorem box36653_10_gram22_right_eq : splitChild? row36653Orientation.signs box36653_10_gram22_run0 0 0 0 8 (73693011649733) true = box36653_10_gram22_right := by decide +kernel

private def box36653_10_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram22_left.bind (run row36653Orientation.signs 8 0xa085a063605285a065a0a68050a8a685a085a083))).map Grid.toRows)
private def box36653_10_gram23_run0 : Option (Grid 11) := box36653_10_gram23_run0Rows.map Grid.ofRows
private theorem box36653_10_gram23_run0_eq : (box36653_10_gram22_left.bind (run row36653Orientation.signs 8 0xa085a063605285a065a0a68050a8a685a085a083)) = box36653_10_gram23_run0 := by decide +kernel

private def box36653_10_gram23_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram23_run0.bind (run row36653Orientation.signs 2 0xa085a063))).map Grid.toRows)
private def box36653_10_gram23_run8 : Option (Grid 11) := box36653_10_gram23_run8Rows.map Grid.ofRows
private theorem box36653_10_gram23_run8_eq : (box36653_10_gram23_run0.bind (run row36653Orientation.signs 2 0xa085a063)) = box36653_10_gram23_run8 := by decide +kernel

private theorem box36653_10_gram23_run : box36653_10_gram22_left.bind (run row36653Orientation.signs 10 0xa085a063605285a065a0a68050a8a685a085a083) = box36653_10_gram23_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0xa085a063605285a065a0a68050a8a685a085a083 box36653_10_gram23_run0_eq (box36653_10_gram23_run8_eq)

def box36653_10_gram23 : Tree 11 := .close 10 0xa085a063605285a065a0a68050a8a685a085a083
private theorem box36653_10_gram23_checked : box36653_10_gram23.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram22_left = true :=
  Tree.checkToFrom_close_eq box36653_10_gram23_run (by decide +kernel)

private def box36653_10_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram22_right.bind (run row36653Orientation.signs 5 0x53605310821031808150))).map Grid.toRows)
private def box36653_10_gram24_run0 : Option (Grid 11) := box36653_10_gram24_run0Rows.map Grid.ofRows
private theorem box36653_10_gram24_run0_eq : (box36653_10_gram22_right.bind (run row36653Orientation.signs 5 0x53605310821031808150)) = box36653_10_gram24_run0 := by decide +kernel

private theorem box36653_10_gram24_run : box36653_10_gram22_right.bind (run row36653Orientation.signs 5 0x53605310821031808150) = box36653_10_gram24_run0 :=
  box36653_10_gram24_run0_eq

private def box36653_10_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram24_run0 0 0 5 8 (-173895602054987) false).map Grid.toRows)
private def box36653_10_gram24_left : Option (Grid 11) := box36653_10_gram24_leftRows.map Grid.ofRows
private theorem box36653_10_gram24_left_eq : splitChild? row36653Orientation.signs box36653_10_gram24_run0 0 0 5 8 (-173895602054987) false = box36653_10_gram24_left := by decide +kernel

private def box36653_10_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram24_run0 0 0 5 8 (-173895602054987) true).map Grid.toRows)
private def box36653_10_gram24_right : Option (Grid 11) := box36653_10_gram24_rightRows.map Grid.ofRows
private theorem box36653_10_gram24_right_eq : splitChild? row36653Orientation.signs box36653_10_gram24_run0 0 0 5 8 (-173895602054987) true = box36653_10_gram24_right := by decide +kernel

private def box36653_10_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram24_left.bind (run row36653Orientation.signs 8 0xa85050a8a083a321a120a285a085a15431808150))).map Grid.toRows)
private def box36653_10_gram25_run0 : Option (Grid 11) := box36653_10_gram25_run0Rows.map Grid.ofRows
private theorem box36653_10_gram25_run0_eq : (box36653_10_gram24_left.bind (run row36653Orientation.signs 8 0xa85050a8a083a321a120a285a085a15431808150)) = box36653_10_gram25_run0 := by decide +kernel

private def box36653_10_gram25_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram25_run0.bind (run row36653Orientation.signs 2 0xa85050a8))).map Grid.toRows)
private def box36653_10_gram25_run8 : Option (Grid 11) := box36653_10_gram25_run8Rows.map Grid.ofRows
private theorem box36653_10_gram25_run8_eq : (box36653_10_gram25_run0.bind (run row36653Orientation.signs 2 0xa85050a8)) = box36653_10_gram25_run8 := by decide +kernel

private theorem box36653_10_gram25_run : box36653_10_gram24_left.bind (run row36653Orientation.signs 10 0xa85050a8a083a321a120a285a085a15431808150) = box36653_10_gram25_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0xa85050a8a083a321a120a285a085a15431808150 box36653_10_gram25_run0_eq (box36653_10_gram25_run8_eq)

def box36653_10_gram25 : Tree 11 := .close 10 0xa85050a8a083a321a120a285a085a15431808150
private theorem box36653_10_gram25_checked : box36653_10_gram25.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram24_left = true :=
  Tree.checkToFrom_close_eq box36653_10_gram25_run (by decide +kernel)

private def box36653_10_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram24_right.bind (run row36653Orientation.signs 6 0x853053a8a386a68565825380))).map Grid.toRows)
private def box36653_10_gram26_run0 : Option (Grid 11) := box36653_10_gram26_run0Rows.map Grid.ofRows
private theorem box36653_10_gram26_run0_eq : (box36653_10_gram24_right.bind (run row36653Orientation.signs 6 0x853053a8a386a68565825380)) = box36653_10_gram26_run0 := by decide +kernel

private theorem box36653_10_gram26_run : box36653_10_gram24_right.bind (run row36653Orientation.signs 6 0x853053a8a386a68565825380) = box36653_10_gram26_run0 :=
  box36653_10_gram26_run0_eq

def box36653_10_gram26 : Tree 11 := .close 6 0x853053a8a386a68565825380
private theorem box36653_10_gram26_checked : box36653_10_gram26.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram24_right = true :=
  Tree.checkToFrom_close_eq box36653_10_gram26_run (by decide +kernel)

def box36653_10_gram24 : Tree 11 := .split 5 0x53605310821031808150 5 8 (-173895602054987) box36653_10_gram25 box36653_10_gram26
private theorem box36653_10_gram24_checked : box36653_10_gram24.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram22_right = true :=
  Tree.checkToFrom_split_eq box36653_10_gram24_run box36653_10_gram24_left_eq box36653_10_gram24_right_eq box36653_10_gram25_checked box36653_10_gram26_checked

def box36653_10_gram22 : Tree 11 := .split 6 0xa054a052a285821060522150 0 8 (73693011649733) box36653_10_gram23 box36653_10_gram24
private theorem box36653_10_gram22_checked : box36653_10_gram22.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram20_right = true :=
  Tree.checkToFrom_split_eq box36653_10_gram22_run box36653_10_gram22_left_eq box36653_10_gram22_right_eq box36653_10_gram23_checked box36653_10_gram24_checked

def box36653_10_gram20 : Tree 11 := .split 5 0xa285821065a854a88150 0 5 (73693011649733) box36653_10_gram21 box36653_10_gram22
private theorem box36653_10_gram20_checked : box36653_10_gram20.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram19_left = true :=
  Tree.checkToFrom_split_eq box36653_10_gram20_run box36653_10_gram20_left_eq box36653_10_gram20_right_eq box36653_10_gram21_checked box36653_10_gram22_checked

private def box36653_10_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram19_right.bind (run row36653Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box36653_10_gram27_run0 : Option (Grid 11) := box36653_10_gram27_run0Rows.map Grid.ofRows
private theorem box36653_10_gram27_run0_eq : (box36653_10_gram19_right.bind (run row36653Orientation.signs 1 0x53a8)) = box36653_10_gram27_run0 := by decide +kernel

private theorem box36653_10_gram27_run : box36653_10_gram19_right.bind (run row36653Orientation.signs 1 0x53a8) = box36653_10_gram27_run0 :=
  box36653_10_gram27_run0_eq

private def box36653_10_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram27_run0 0 0 0 5 (73693011649733) false).map Grid.toRows)
private def box36653_10_gram27_left : Option (Grid 11) := box36653_10_gram27_leftRows.map Grid.ofRows
private theorem box36653_10_gram27_left_eq : splitChild? row36653Orientation.signs box36653_10_gram27_run0 0 0 0 5 (73693011649733) false = box36653_10_gram27_left := by decide +kernel

private def box36653_10_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram27_run0 0 0 0 5 (73693011649733) true).map Grid.toRows)
private def box36653_10_gram27_right : Option (Grid 11) := box36653_10_gram27_rightRows.map Grid.ofRows
private theorem box36653_10_gram27_right_eq : splitChild? row36653Orientation.signs box36653_10_gram27_run0 0 0 0 5 (73693011649733) true = box36653_10_gram27_right := by decide +kernel

private def box36653_10_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram27_left.bind (run row36653Orientation.signs 2 0xa052a285))).map Grid.toRows)
private def box36653_10_gram28_run0 : Option (Grid 11) := box36653_10_gram28_run0Rows.map Grid.ofRows
private theorem box36653_10_gram28_run0_eq : (box36653_10_gram27_left.bind (run row36653Orientation.signs 2 0xa052a285)) = box36653_10_gram28_run0 := by decide +kernel

private theorem box36653_10_gram28_run : box36653_10_gram27_left.bind (run row36653Orientation.signs 2 0xa052a285) = box36653_10_gram28_run0 :=
  box36653_10_gram28_run0_eq

private def box36653_10_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram28_run0 0 0 0 8 (73693011649733) false).map Grid.toRows)
private def box36653_10_gram28_left : Option (Grid 11) := box36653_10_gram28_leftRows.map Grid.ofRows
private theorem box36653_10_gram28_left_eq : splitChild? row36653Orientation.signs box36653_10_gram28_run0 0 0 0 8 (73693011649733) false = box36653_10_gram28_left := by decide +kernel

private def box36653_10_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram28_run0 0 0 0 8 (73693011649733) true).map Grid.toRows)
private def box36653_10_gram28_right : Option (Grid 11) := box36653_10_gram28_rightRows.map Grid.ofRows
private theorem box36653_10_gram28_right_eq : splitChild? row36653Orientation.signs box36653_10_gram28_run0 0 0 0 8 (73693011649733) true = box36653_10_gram28_right := by decide +kernel

private def box36653_10_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram28_left.bind (run row36653Orientation.signs 3 0xa085a08385a0))).map Grid.toRows)
private def box36653_10_gram29_run0 : Option (Grid 11) := box36653_10_gram29_run0Rows.map Grid.ofRows
private theorem box36653_10_gram29_run0_eq : (box36653_10_gram28_left.bind (run row36653Orientation.signs 3 0xa085a08385a0)) = box36653_10_gram29_run0 := by decide +kernel

private theorem box36653_10_gram29_run : box36653_10_gram28_left.bind (run row36653Orientation.signs 3 0xa085a08385a0) = box36653_10_gram29_run0 :=
  box36653_10_gram29_run0_eq

def box36653_10_gram29 : Tree 11 := .close 3 0xa085a08385a0
private theorem box36653_10_gram29_checked : box36653_10_gram29.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram28_left = true :=
  Tree.checkToFrom_close_eq box36653_10_gram29_run (by decide +kernel)

private def box36653_10_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram28_right.bind (run row36653Orientation.signs 6 0x80a5a085a052a28582108150))).map Grid.toRows)
private def box36653_10_gram30_run0 : Option (Grid 11) := box36653_10_gram30_run0Rows.map Grid.ofRows
private theorem box36653_10_gram30_run0_eq : (box36653_10_gram28_right.bind (run row36653Orientation.signs 6 0x80a5a085a052a28582108150)) = box36653_10_gram30_run0 := by decide +kernel

private theorem box36653_10_gram30_run : box36653_10_gram28_right.bind (run row36653Orientation.signs 6 0x80a5a085a052a28582108150) = box36653_10_gram30_run0 :=
  box36653_10_gram30_run0_eq

def box36653_10_gram30 : Tree 11 := .close 6 0x80a5a085a052a28582108150
private theorem box36653_10_gram30_checked : box36653_10_gram30.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram28_right = true :=
  Tree.checkToFrom_close_eq box36653_10_gram30_run (by decide +kernel)

def box36653_10_gram28 : Tree 11 := .split 2 0xa052a285 0 8 (73693011649733) box36653_10_gram29 box36653_10_gram30
private theorem box36653_10_gram28_checked : box36653_10_gram28.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram27_left = true :=
  Tree.checkToFrom_split_eq box36653_10_gram28_run box36653_10_gram28_left_eq box36653_10_gram28_right_eq box36653_10_gram29_checked box36653_10_gram30_checked

private def box36653_10_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram27_right.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_10_gram31_run0 : Option (Grid 11) := box36653_10_gram31_run0Rows.map Grid.ofRows
private theorem box36653_10_gram31_run0_eq : (box36653_10_gram27_right.bind (run row36653Orientation.signs 1 0x2150)) = box36653_10_gram31_run0 := by decide +kernel

private theorem box36653_10_gram31_run : box36653_10_gram27_right.bind (run row36653Orientation.signs 1 0x2150) = box36653_10_gram31_run0 :=
  box36653_10_gram31_run0_eq

private def box36653_10_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram31_run0 0 0 0 8 (73693011649733) false).map Grid.toRows)
private def box36653_10_gram31_left : Option (Grid 11) := box36653_10_gram31_leftRows.map Grid.ofRows
private theorem box36653_10_gram31_left_eq : splitChild? row36653Orientation.signs box36653_10_gram31_run0 0 0 0 8 (73693011649733) false = box36653_10_gram31_left := by decide +kernel

private def box36653_10_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram31_run0 0 0 0 8 (73693011649733) true).map Grid.toRows)
private def box36653_10_gram31_right : Option (Grid 11) := box36653_10_gram31_rightRows.map Grid.ofRows
private theorem box36653_10_gram31_right_eq : splitChild? row36653Orientation.signs box36653_10_gram31_run0 0 0 0 8 (73693011649733) true = box36653_10_gram31_right := by decide +kernel

private def box36653_10_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram31_left.bind (run row36653Orientation.signs 7 0xa052a28553108210a08331808150))).map Grid.toRows)
private def box36653_10_gram32_run0 : Option (Grid 11) := box36653_10_gram32_run0Rows.map Grid.ofRows
private theorem box36653_10_gram32_run0_eq : (box36653_10_gram31_left.bind (run row36653Orientation.signs 7 0xa052a28553108210a08331808150)) = box36653_10_gram32_run0 := by decide +kernel

private theorem box36653_10_gram32_run : box36653_10_gram31_left.bind (run row36653Orientation.signs 7 0xa052a28553108210a08331808150) = box36653_10_gram32_run0 :=
  box36653_10_gram32_run0_eq

private def box36653_10_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram32_run0 0 0 5 8 (-123794306852361) false).map Grid.toRows)
private def box36653_10_gram32_left : Option (Grid 11) := box36653_10_gram32_leftRows.map Grid.ofRows
private theorem box36653_10_gram32_left_eq : splitChild? row36653Orientation.signs box36653_10_gram32_run0 0 0 5 8 (-123794306852361) false = box36653_10_gram32_left := by decide +kernel

private def box36653_10_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram32_run0 0 0 5 8 (-123794306852361) true).map Grid.toRows)
private def box36653_10_gram32_right : Option (Grid 11) := box36653_10_gram32_rightRows.map Grid.ofRows
private theorem box36653_10_gram32_right_eq : splitChild? row36653Orientation.signs box36653_10_gram32_run0 0 0 5 8 (-123794306852361) true = box36653_10_gram32_right := by decide +kernel

private def box36653_10_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram32_left.bind (run row36653Orientation.signs 5 0x30a5a385a08585a05380))).map Grid.toRows)
private def box36653_10_gram33_run0 : Option (Grid 11) := box36653_10_gram33_run0Rows.map Grid.ofRows
private theorem box36653_10_gram33_run0_eq : (box36653_10_gram32_left.bind (run row36653Orientation.signs 5 0x30a5a385a08585a05380)) = box36653_10_gram33_run0 := by decide +kernel

private theorem box36653_10_gram33_run : box36653_10_gram32_left.bind (run row36653Orientation.signs 5 0x30a5a385a08585a05380) = box36653_10_gram33_run0 :=
  box36653_10_gram33_run0_eq

def box36653_10_gram33 : Tree 11 := .close 5 0x30a5a385a08585a05380
private theorem box36653_10_gram33_checked : box36653_10_gram33.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram32_left = true :=
  Tree.checkToFrom_close_eq box36653_10_gram33_run (by decide +kernel)

private def box36653_10_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram32_right.bind (run row36653Orientation.signs 2 0x80a5a085))).map Grid.toRows)
private def box36653_10_gram34_run0 : Option (Grid 11) := box36653_10_gram34_run0Rows.map Grid.ofRows
private theorem box36653_10_gram34_run0_eq : (box36653_10_gram32_right.bind (run row36653Orientation.signs 2 0x80a5a085)) = box36653_10_gram34_run0 := by decide +kernel

private theorem box36653_10_gram34_run : box36653_10_gram32_right.bind (run row36653Orientation.signs 2 0x80a5a085) = box36653_10_gram34_run0 :=
  box36653_10_gram34_run0_eq

def box36653_10_gram34 : Tree 11 := .close 2 0x80a5a085
private theorem box36653_10_gram34_checked : box36653_10_gram34.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram32_right = true :=
  Tree.checkToFrom_close_eq box36653_10_gram34_run (by decide +kernel)

def box36653_10_gram32 : Tree 11 := .split 7 0xa052a28553108210a08331808150 5 8 (-123794306852361) box36653_10_gram33 box36653_10_gram34
private theorem box36653_10_gram32_checked : box36653_10_gram32.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram31_left = true :=
  Tree.checkToFrom_split_eq box36653_10_gram32_run box36653_10_gram32_left_eq box36653_10_gram32_right_eq box36653_10_gram33_checked box36653_10_gram34_checked

private def box36653_10_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram31_right.bind (run row36653Orientation.signs 3 0xa052a2858210))).map Grid.toRows)
private def box36653_10_gram35_run0 : Option (Grid 11) := box36653_10_gram35_run0Rows.map Grid.ofRows
private theorem box36653_10_gram35_run0_eq : (box36653_10_gram31_right.bind (run row36653Orientation.signs 3 0xa052a2858210)) = box36653_10_gram35_run0 := by decide +kernel

private theorem box36653_10_gram35_run : box36653_10_gram31_right.bind (run row36653Orientation.signs 3 0xa052a2858210) = box36653_10_gram35_run0 :=
  box36653_10_gram35_run0_eq

private def box36653_10_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram35_run0 0 0 5 8 (-123794306852361) false).map Grid.toRows)
private def box36653_10_gram35_left : Option (Grid 11) := box36653_10_gram35_leftRows.map Grid.ofRows
private theorem box36653_10_gram35_left_eq : splitChild? row36653Orientation.signs box36653_10_gram35_run0 0 0 5 8 (-123794306852361) false = box36653_10_gram35_left := by decide +kernel

private def box36653_10_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram35_run0 0 0 5 8 (-123794306852361) true).map Grid.toRows)
private def box36653_10_gram35_right : Option (Grid 11) := box36653_10_gram35_rightRows.map Grid.ofRows
private theorem box36653_10_gram35_right_eq : splitChild? row36653Orientation.signs box36653_10_gram35_run0 0 0 5 8 (-123794306852361) true = box36653_10_gram35_right := by decide +kernel

private def box36653_10_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram35_left.bind (run row36653Orientation.signs 2 0x80a5a085))).map Grid.toRows)
private def box36653_10_gram36_run0 : Option (Grid 11) := box36653_10_gram36_run0Rows.map Grid.ofRows
private theorem box36653_10_gram36_run0_eq : (box36653_10_gram35_left.bind (run row36653Orientation.signs 2 0x80a5a085)) = box36653_10_gram36_run0 := by decide +kernel

private theorem box36653_10_gram36_run : box36653_10_gram35_left.bind (run row36653Orientation.signs 2 0x80a5a085) = box36653_10_gram36_run0 :=
  box36653_10_gram36_run0_eq

def box36653_10_gram36 : Tree 11 := .close 2 0x80a5a085
private theorem box36653_10_gram36_checked : box36653_10_gram36.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram35_left = true :=
  Tree.checkToFrom_close_eq box36653_10_gram36_run (by decide +kernel)

private def box36653_10_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram35_right.bind (run row36653Orientation.signs 2 0x80a5a085))).map Grid.toRows)
private def box36653_10_gram37_run0 : Option (Grid 11) := box36653_10_gram37_run0Rows.map Grid.ofRows
private theorem box36653_10_gram37_run0_eq : (box36653_10_gram35_right.bind (run row36653Orientation.signs 2 0x80a5a085)) = box36653_10_gram37_run0 := by decide +kernel

private theorem box36653_10_gram37_run : box36653_10_gram35_right.bind (run row36653Orientation.signs 2 0x80a5a085) = box36653_10_gram37_run0 :=
  box36653_10_gram37_run0_eq

def box36653_10_gram37 : Tree 11 := .close 2 0x80a5a085
private theorem box36653_10_gram37_checked : box36653_10_gram37.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram35_right = true :=
  Tree.checkToFrom_close_eq box36653_10_gram37_run (by decide +kernel)

def box36653_10_gram35 : Tree 11 := .split 3 0xa052a2858210 5 8 (-123794306852361) box36653_10_gram36 box36653_10_gram37
private theorem box36653_10_gram35_checked : box36653_10_gram35.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram31_right = true :=
  Tree.checkToFrom_split_eq box36653_10_gram35_run box36653_10_gram35_left_eq box36653_10_gram35_right_eq box36653_10_gram36_checked box36653_10_gram37_checked

def box36653_10_gram31 : Tree 11 := .split 1 0x2150 0 8 (73693011649733) box36653_10_gram32 box36653_10_gram35
private theorem box36653_10_gram31_checked : box36653_10_gram31.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram27_right = true :=
  Tree.checkToFrom_split_eq box36653_10_gram31_run box36653_10_gram31_left_eq box36653_10_gram31_right_eq box36653_10_gram32_checked box36653_10_gram35_checked

def box36653_10_gram27 : Tree 11 := .split 1 0x53a8 0 5 (73693011649733) box36653_10_gram28 box36653_10_gram31
private theorem box36653_10_gram27_checked : box36653_10_gram27.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram19_right = true :=
  Tree.checkToFrom_split_eq box36653_10_gram27_run box36653_10_gram27_left_eq box36653_10_gram27_right_eq box36653_10_gram28_checked box36653_10_gram31_checked

def box36653_10_gram19 : Tree 11 := .split 1 0xa083 5 8 (-148844954453674) box36653_10_gram20 box36653_10_gram27
private theorem box36653_10_gram19_checked : box36653_10_gram19.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram9_right = true :=
  Tree.checkToFrom_split_eq box36653_10_gram19_run box36653_10_gram19_left_eq box36653_10_gram19_right_eq box36653_10_gram20_checked box36653_10_gram27_checked

def box36653_10_gram9 : Tree 11 := .split 1 0x2150 0 8 (48642364048420) box36653_10_gram10 box36653_10_gram19
private theorem box36653_10_gram9_checked : box36653_10_gram9.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram3_right = true :=
  Tree.checkToFrom_split_eq box36653_10_gram9_run box36653_10_gram9_left_eq box36653_10_gram9_right_eq box36653_10_gram10_checked box36653_10_gram19_checked

def box36653_10_gram3 : Tree 11 := .split 0 0x0 0 5 (48642364048420) box36653_10_gram4 box36653_10_gram9
private theorem box36653_10_gram3_checked : box36653_10_gram3.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram2_left = true :=
  Tree.checkToFrom_split_eq box36653_10_gram3_run box36653_10_gram3_left_eq box36653_10_gram3_right_eq box36653_10_gram4_checked box36653_10_gram9_checked

private theorem box36653_10_gram38_run : box36653_10_gram2_right.bind (run row36653Orientation.signs 0 0x0) = box36653_10_gram2_right :=
  run_from_zero row36653Orientation.signs 0 box36653_10_gram2_right

private def box36653_10_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram2_right 0 0 0 5 (48642364048420) false).map Grid.toRows)
private def box36653_10_gram38_left : Option (Grid 11) := box36653_10_gram38_leftRows.map Grid.ofRows
private theorem box36653_10_gram38_left_eq : splitChild? row36653Orientation.signs box36653_10_gram2_right 0 0 0 5 (48642364048420) false = box36653_10_gram38_left := by decide +kernel

private def box36653_10_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram2_right 0 0 0 5 (48642364048420) true).map Grid.toRows)
private def box36653_10_gram38_right : Option (Grid 11) := box36653_10_gram38_rightRows.map Grid.ofRows
private theorem box36653_10_gram38_right_eq : splitChild? row36653Orientation.signs box36653_10_gram2_right 0 0 0 5 (48642364048420) true = box36653_10_gram38_right := by decide +kernel

private def box36653_10_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram38_left.bind (run row36653Orientation.signs 8 0x502121505021215050212150312050212150))).map Grid.toRows)
private def box36653_10_gram39_run0 : Option (Grid 11) := box36653_10_gram39_run0Rows.map Grid.ofRows
private theorem box36653_10_gram39_run0_eq : (box36653_10_gram38_left.bind (run row36653Orientation.signs 8 0x502121505021215050212150312050212150)) = box36653_10_gram39_run0 := by decide +kernel

private def box36653_10_gram39_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram39_run0.bind (run row36653Orientation.signs 1 0x5021))).map Grid.toRows)
private def box36653_10_gram39_run8 : Option (Grid 11) := box36653_10_gram39_run8Rows.map Grid.ofRows
private theorem box36653_10_gram39_run8_eq : (box36653_10_gram39_run0.bind (run row36653Orientation.signs 1 0x5021)) = box36653_10_gram39_run8 := by decide +kernel

private theorem box36653_10_gram39_run : box36653_10_gram38_left.bind (run row36653Orientation.signs 9 0x502121505021215050212150312050212150) = box36653_10_gram39_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x502121505021215050212150312050212150 box36653_10_gram39_run0_eq (box36653_10_gram39_run8_eq)

private def box36653_10_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram39_run8 0 0 0 8 (48642364048420) false).map Grid.toRows)
private def box36653_10_gram39_left : Option (Grid 11) := box36653_10_gram39_leftRows.map Grid.ofRows
private theorem box36653_10_gram39_left_eq : splitChild? row36653Orientation.signs box36653_10_gram39_run8 0 0 0 8 (48642364048420) false = box36653_10_gram39_left := by decide +kernel

private def box36653_10_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram39_run8 0 0 0 8 (48642364048420) true).map Grid.toRows)
private def box36653_10_gram39_right : Option (Grid 11) := box36653_10_gram39_rightRows.map Grid.ofRows
private theorem box36653_10_gram39_right_eq : splitChild? row36653Orientation.signs box36653_10_gram39_run8 0 0 0 8 (48642364048420) true = box36653_10_gram39_right := by decide +kernel

private def box36653_10_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram39_left.bind (run row36653Orientation.signs 8 0x5031532132503150312053a8a342853242515480823053203210408181303120321031808150))).map Grid.toRows)
private def box36653_10_gram40_run0 : Option (Grid 11) := box36653_10_gram40_run0Rows.map Grid.ofRows
private theorem box36653_10_gram40_run0_eq : (box36653_10_gram39_left.bind (run row36653Orientation.signs 8 0x5031532132503150312053a8a342853242515480823053203210408181303120321031808150)) = box36653_10_gram40_run0 := by decide +kernel

private def box36653_10_gram40_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram40_run0.bind (run row36653Orientation.signs 8 0x5031532132503150312053a8a3428532425154808230))).map Grid.toRows)
private def box36653_10_gram40_run8 : Option (Grid 11) := box36653_10_gram40_run8Rows.map Grid.ofRows
private theorem box36653_10_gram40_run8_eq : (box36653_10_gram40_run0.bind (run row36653Orientation.signs 8 0x5031532132503150312053a8a3428532425154808230)) = box36653_10_gram40_run8 := by decide +kernel

private def box36653_10_gram40_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram40_run8.bind (run row36653Orientation.signs 3 0x503153213250))).map Grid.toRows)
private def box36653_10_gram40_run16 : Option (Grid 11) := box36653_10_gram40_run16Rows.map Grid.ofRows
private theorem box36653_10_gram40_run16_eq : (box36653_10_gram40_run8.bind (run row36653Orientation.signs 3 0x503153213250)) = box36653_10_gram40_run16 := by decide +kernel

private theorem box36653_10_gram40_run : box36653_10_gram39_left.bind (run row36653Orientation.signs 19 0x5031532132503150312053a8a342853242515480823053203210408181303120321031808150) = box36653_10_gram40_run16 :=
  run_from_eq row36653Orientation.signs 8 11 0x5031532132503150312053a8a342853242515480823053203210408181303120321031808150 box36653_10_gram40_run0_eq (run_from_eq row36653Orientation.signs 8 3 0x5031532132503150312053a8a3428532425154808230 box36653_10_gram40_run8_eq (box36653_10_gram40_run16_eq))

def box36653_10_gram40 : Tree 11 := .close 19 0x5031532132503150312053a8a342853242515480823053203210408181303120321031808150
private theorem box36653_10_gram40_checked : box36653_10_gram40.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram39_left = true :=
  Tree.checkToFrom_close_eq box36653_10_gram40_run (by decide +kernel)

private def box36653_10_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram39_right.bind (run row36653Orientation.signs 5 0x53203120321031808150))).map Grid.toRows)
private def box36653_10_gram41_run0 : Option (Grid 11) := box36653_10_gram41_run0Rows.map Grid.ofRows
private theorem box36653_10_gram41_run0_eq : (box36653_10_gram39_right.bind (run row36653Orientation.signs 5 0x53203120321031808150)) = box36653_10_gram41_run0 := by decide +kernel

private theorem box36653_10_gram41_run : box36653_10_gram39_right.bind (run row36653Orientation.signs 5 0x53203120321031808150) = box36653_10_gram41_run0 :=
  box36653_10_gram41_run0_eq

private def box36653_10_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram41_run0 0 0 5 8 (-48642364048421) false).map Grid.toRows)
private def box36653_10_gram41_left : Option (Grid 11) := box36653_10_gram41_leftRows.map Grid.ofRows
private theorem box36653_10_gram41_left_eq : splitChild? row36653Orientation.signs box36653_10_gram41_run0 0 0 5 8 (-48642364048421) false = box36653_10_gram41_left := by decide +kernel

private def box36653_10_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram41_run0 0 0 5 8 (-48642364048421) true).map Grid.toRows)
private def box36653_10_gram41_right : Option (Grid 11) := box36653_10_gram41_rightRows.map Grid.ofRows
private theorem box36653_10_gram41_right_eq : splitChild? row36653Orientation.signs box36653_10_gram41_run0 0 0 5 8 (-48642364048421) true = box36653_10_gram41_right := by decide +kernel

private def box36653_10_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram41_left.bind (run row36653Orientation.signs 8 0x50a4a0838053a052a34243814081425140515480538031808150853053a8a285408182508150))).map Grid.toRows)
private def box36653_10_gram42_run0 : Option (Grid 11) := box36653_10_gram42_run0Rows.map Grid.ofRows
private theorem box36653_10_gram42_run0_eq : (box36653_10_gram41_left.bind (run row36653Orientation.signs 8 0x50a4a0838053a052a34243814081425140515480538031808150853053a8a285408182508150)) = box36653_10_gram42_run0 := by decide +kernel

private def box36653_10_gram42_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram42_run0.bind (run row36653Orientation.signs 8 0x50a4a0838053a052a342438140814251405154805380))).map Grid.toRows)
private def box36653_10_gram42_run8 : Option (Grid 11) := box36653_10_gram42_run8Rows.map Grid.ofRows
private theorem box36653_10_gram42_run8_eq : (box36653_10_gram42_run0.bind (run row36653Orientation.signs 8 0x50a4a0838053a052a342438140814251405154805380)) = box36653_10_gram42_run8 := by decide +kernel

private def box36653_10_gram42_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram42_run8.bind (run row36653Orientation.signs 3 0x50a4a0838053))).map Grid.toRows)
private def box36653_10_gram42_run16 : Option (Grid 11) := box36653_10_gram42_run16Rows.map Grid.ofRows
private theorem box36653_10_gram42_run16_eq : (box36653_10_gram42_run8.bind (run row36653Orientation.signs 3 0x50a4a0838053)) = box36653_10_gram42_run16 := by decide +kernel

private theorem box36653_10_gram42_run : box36653_10_gram41_left.bind (run row36653Orientation.signs 19 0x50a4a0838053a052a34243814081425140515480538031808150853053a8a285408182508150) = box36653_10_gram42_run16 :=
  run_from_eq row36653Orientation.signs 8 11 0x50a4a0838053a052a34243814081425140515480538031808150853053a8a285408182508150 box36653_10_gram42_run0_eq (run_from_eq row36653Orientation.signs 8 3 0x50a4a0838053a052a342438140814251405154805380 box36653_10_gram42_run8_eq (box36653_10_gram42_run16_eq))

def box36653_10_gram42 : Tree 11 := .close 19 0x50a4a0838053a052a34243814081425140515480538031808150853053a8a285408182508150
private theorem box36653_10_gram42_checked : box36653_10_gram42.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram41_left = true :=
  Tree.checkToFrom_close_eq box36653_10_gram42_run (by decide +kernel)

private def box36653_10_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram41_right.bind (run row36653Orientation.signs 8 0xa054a083a342a0424251a051405154803210a285408131808150))).map Grid.toRows)
private def box36653_10_gram43_run0 : Option (Grid 11) := box36653_10_gram43_run0Rows.map Grid.ofRows
private theorem box36653_10_gram43_run0_eq : (box36653_10_gram41_right.bind (run row36653Orientation.signs 8 0xa054a083a342a0424251a051405154803210a285408131808150)) = box36653_10_gram43_run0 := by decide +kernel

private def box36653_10_gram43_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram43_run0.bind (run row36653Orientation.signs 5 0xa054a083a342a0424251))).map Grid.toRows)
private def box36653_10_gram43_run8 : Option (Grid 11) := box36653_10_gram43_run8Rows.map Grid.ofRows
private theorem box36653_10_gram43_run8_eq : (box36653_10_gram43_run0.bind (run row36653Orientation.signs 5 0xa054a083a342a0424251)) = box36653_10_gram43_run8 := by decide +kernel

private theorem box36653_10_gram43_run : box36653_10_gram41_right.bind (run row36653Orientation.signs 13 0xa054a083a342a0424251a051405154803210a285408131808150) = box36653_10_gram43_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0xa054a083a342a0424251a051405154803210a285408131808150 box36653_10_gram43_run0_eq (box36653_10_gram43_run8_eq)

def box36653_10_gram43 : Tree 11 := .close 13 0xa054a083a342a0424251a051405154803210a285408131808150
private theorem box36653_10_gram43_checked : box36653_10_gram43.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram41_right = true :=
  Tree.checkToFrom_close_eq box36653_10_gram43_run (by decide +kernel)

def box36653_10_gram41 : Tree 11 := .split 5 0x53203120321031808150 5 8 (-48642364048421) box36653_10_gram42 box36653_10_gram43
private theorem box36653_10_gram41_checked : box36653_10_gram41.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram39_right = true :=
  Tree.checkToFrom_split_eq box36653_10_gram41_run box36653_10_gram41_left_eq box36653_10_gram41_right_eq box36653_10_gram42_checked box36653_10_gram43_checked

def box36653_10_gram39 : Tree 11 := .split 9 0x502121505021215050212150312050212150 0 8 (48642364048420) box36653_10_gram40 box36653_10_gram41
private theorem box36653_10_gram39_checked : box36653_10_gram39.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram38_left = true :=
  Tree.checkToFrom_split_eq box36653_10_gram39_run box36653_10_gram39_left_eq box36653_10_gram39_right_eq box36653_10_gram40_checked box36653_10_gram41_checked

private def box36653_10_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram38_right.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_10_gram44_run0 : Option (Grid 11) := box36653_10_gram44_run0Rows.map Grid.ofRows
private theorem box36653_10_gram44_run0_eq : (box36653_10_gram38_right.bind (run row36653Orientation.signs 1 0x2150)) = box36653_10_gram44_run0 := by decide +kernel

private theorem box36653_10_gram44_run : box36653_10_gram38_right.bind (run row36653Orientation.signs 1 0x2150) = box36653_10_gram44_run0 :=
  box36653_10_gram44_run0_eq

private def box36653_10_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram44_run0 0 0 0 8 (48642364048420) false).map Grid.toRows)
private def box36653_10_gram44_left : Option (Grid 11) := box36653_10_gram44_leftRows.map Grid.ofRows
private theorem box36653_10_gram44_left_eq : splitChild? row36653Orientation.signs box36653_10_gram44_run0 0 0 0 8 (48642364048420) false = box36653_10_gram44_left := by decide +kernel

private def box36653_10_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram44_run0 0 0 0 8 (48642364048420) true).map Grid.toRows)
private def box36653_10_gram44_right : Option (Grid 11) := box36653_10_gram44_rightRows.map Grid.ofRows
private theorem box36653_10_gram44_right_eq : splitChild? row36653Orientation.signs box36653_10_gram44_run0 0 0 0 8 (48642364048420) true = box36653_10_gram44_right := by decide +kernel

private theorem box36653_10_gram45_run : box36653_10_gram44_left.bind (run row36653Orientation.signs 0 0x0) = box36653_10_gram44_left :=
  run_from_zero row36653Orientation.signs 0 box36653_10_gram44_left

private def box36653_10_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram44_left 0 0 5 8 (-48642364048421) false).map Grid.toRows)
private def box36653_10_gram45_left : Option (Grid 11) := box36653_10_gram45_leftRows.map Grid.ofRows
private theorem box36653_10_gram45_left_eq : splitChild? row36653Orientation.signs box36653_10_gram44_left 0 0 5 8 (-48642364048421) false = box36653_10_gram45_left := by decide +kernel

private def box36653_10_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram44_left 0 0 5 8 (-48642364048421) true).map Grid.toRows)
private def box36653_10_gram45_right : Option (Grid 11) := box36653_10_gram45_rightRows.map Grid.ofRows
private theorem box36653_10_gram45_right_eq : splitChild? row36653Orientation.signs box36653_10_gram44_left 0 0 5 8 (-48642364048421) true = box36653_10_gram45_right := by decide +kernel

private def box36653_10_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram45_left.bind (run row36653Orientation.signs 2 0xa2858250))).map Grid.toRows)
private def box36653_10_gram46_run0 : Option (Grid 11) := box36653_10_gram46_run0Rows.map Grid.ofRows
private theorem box36653_10_gram46_run0_eq : (box36653_10_gram45_left.bind (run row36653Orientation.signs 2 0xa2858250)) = box36653_10_gram46_run0 := by decide +kernel

private theorem box36653_10_gram46_run : box36653_10_gram45_left.bind (run row36653Orientation.signs 2 0xa2858250) = box36653_10_gram46_run0 :=
  box36653_10_gram46_run0_eq

private def box36653_10_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram46_run0 0 0 0 5 (73693011649733) false).map Grid.toRows)
private def box36653_10_gram46_left : Option (Grid 11) := box36653_10_gram46_leftRows.map Grid.ofRows
private theorem box36653_10_gram46_left_eq : splitChild? row36653Orientation.signs box36653_10_gram46_run0 0 0 0 5 (73693011649733) false = box36653_10_gram46_left := by decide +kernel

private def box36653_10_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram46_run0 0 0 0 5 (73693011649733) true).map Grid.toRows)
private def box36653_10_gram46_right : Option (Grid 11) := box36653_10_gram46_rightRows.map Grid.ofRows
private theorem box36653_10_gram46_right_eq : splitChild? row36653Orientation.signs box36653_10_gram46_run0 0 0 0 5 (73693011649733) true = box36653_10_gram46_right := by decide +kernel

private def box36653_10_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram46_left.bind (run row36653Orientation.signs 8 0x503131505320321053a8a38031203210a085a052318081502150))).map Grid.toRows)
private def box36653_10_gram47_run0 : Option (Grid 11) := box36653_10_gram47_run0Rows.map Grid.ofRows
private theorem box36653_10_gram47_run0_eq : (box36653_10_gram46_left.bind (run row36653Orientation.signs 8 0x503131505320321053a8a38031203210a085a052318081502150)) = box36653_10_gram47_run0 := by decide +kernel

private def box36653_10_gram47_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram47_run0.bind (run row36653Orientation.signs 5 0x503131505320321053a8))).map Grid.toRows)
private def box36653_10_gram47_run8 : Option (Grid 11) := box36653_10_gram47_run8Rows.map Grid.ofRows
private theorem box36653_10_gram47_run8_eq : (box36653_10_gram47_run0.bind (run row36653Orientation.signs 5 0x503131505320321053a8)) = box36653_10_gram47_run8 := by decide +kernel

private theorem box36653_10_gram47_run : box36653_10_gram46_left.bind (run row36653Orientation.signs 13 0x503131505320321053a8a38031203210a085a052318081502150) = box36653_10_gram47_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0x503131505320321053a8a38031203210a085a052318081502150 box36653_10_gram47_run0_eq (box36653_10_gram47_run8_eq)

def box36653_10_gram47 : Tree 11 := .close 13 0x503131505320321053a8a38031203210a085a052318081502150
private theorem box36653_10_gram47_checked : box36653_10_gram47.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram46_left = true :=
  Tree.checkToFrom_close_eq box36653_10_gram47_run (by decide +kernel)

private def box36653_10_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram46_right.bind (run row36653Orientation.signs 8 0x5320321053a8a365315053a8a685a3806520532031203210a08560856582a0523180825081502150))).map Grid.toRows)
private def box36653_10_gram48_run0 : Option (Grid 11) := box36653_10_gram48_run0Rows.map Grid.ofRows
private theorem box36653_10_gram48_run0_eq : (box36653_10_gram46_right.bind (run row36653Orientation.signs 8 0x5320321053a8a365315053a8a685a3806520532031203210a08560856582a0523180825081502150)) = box36653_10_gram48_run0 := by decide +kernel

private def box36653_10_gram48_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram48_run0.bind (run row36653Orientation.signs 8 0x5320321053a8a365315053a8a685a3806520532031203210))).map Grid.toRows)
private def box36653_10_gram48_run8 : Option (Grid 11) := box36653_10_gram48_run8Rows.map Grid.ofRows
private theorem box36653_10_gram48_run8_eq : (box36653_10_gram48_run0.bind (run row36653Orientation.signs 8 0x5320321053a8a365315053a8a685a3806520532031203210)) = box36653_10_gram48_run8 := by decide +kernel

private def box36653_10_gram48_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram48_run8.bind (run row36653Orientation.signs 4 0x5320321053a8a365))).map Grid.toRows)
private def box36653_10_gram48_run16 : Option (Grid 11) := box36653_10_gram48_run16Rows.map Grid.ofRows
private theorem box36653_10_gram48_run16_eq : (box36653_10_gram48_run8.bind (run row36653Orientation.signs 4 0x5320321053a8a365)) = box36653_10_gram48_run16 := by decide +kernel

private theorem box36653_10_gram48_run : box36653_10_gram46_right.bind (run row36653Orientation.signs 20 0x5320321053a8a365315053a8a685a3806520532031203210a08560856582a0523180825081502150) = box36653_10_gram48_run16 :=
  run_from_eq row36653Orientation.signs 8 12 0x5320321053a8a365315053a8a685a3806520532031203210a08560856582a0523180825081502150 box36653_10_gram48_run0_eq (run_from_eq row36653Orientation.signs 8 4 0x5320321053a8a365315053a8a685a3806520532031203210 box36653_10_gram48_run8_eq (box36653_10_gram48_run16_eq))

def box36653_10_gram48 : Tree 11 := .close 20 0x5320321053a8a365315053a8a685a3806520532031203210a08560856582a0523180825081502150
private theorem box36653_10_gram48_checked : box36653_10_gram48.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram46_right = true :=
  Tree.checkToFrom_close_eq box36653_10_gram48_run (by decide +kernel)

def box36653_10_gram46 : Tree 11 := .split 2 0xa2858250 0 5 (73693011649733) box36653_10_gram47 box36653_10_gram48
private theorem box36653_10_gram46_checked : box36653_10_gram46.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram45_left = true :=
  Tree.checkToFrom_split_eq box36653_10_gram46_run box36653_10_gram46_left_eq box36653_10_gram46_right_eq box36653_10_gram47_checked box36653_10_gram48_checked

private def box36653_10_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram45_right.bind (run row36653Orientation.signs 8 0x8654658064805480645085406520608540855084405154806520608565324051548053203210658240815380318082508150))).map Grid.toRows)
private def box36653_10_gram49_run0 : Option (Grid 11) := box36653_10_gram49_run0Rows.map Grid.ofRows
private theorem box36653_10_gram49_run0_eq : (box36653_10_gram45_right.bind (run row36653Orientation.signs 8 0x8654658064805480645085406520608540855084405154806520608565324051548053203210658240815380318082508150)) = box36653_10_gram49_run0 := by decide +kernel

private def box36653_10_gram49_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram49_run0.bind (run row36653Orientation.signs 8 0x86546580648054806450854065206085408550844051548065206085653240515480))).map Grid.toRows)
private def box36653_10_gram49_run8 : Option (Grid 11) := box36653_10_gram49_run8Rows.map Grid.ofRows
private theorem box36653_10_gram49_run8_eq : (box36653_10_gram49_run0.bind (run row36653Orientation.signs 8 0x86546580648054806450854065206085408550844051548065206085653240515480)) = box36653_10_gram49_run8 := by decide +kernel

private def box36653_10_gram49_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram49_run8.bind (run row36653Orientation.signs 8 0x865465806480548064508540652060854085))).map Grid.toRows)
private def box36653_10_gram49_run16 : Option (Grid 11) := box36653_10_gram49_run16Rows.map Grid.ofRows
private theorem box36653_10_gram49_run16_eq : (box36653_10_gram49_run8.bind (run row36653Orientation.signs 8 0x865465806480548064508540652060854085)) = box36653_10_gram49_run16 := by decide +kernel

private def box36653_10_gram49_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram49_run16.bind (run row36653Orientation.signs 1 0x8654))).map Grid.toRows)
private def box36653_10_gram49_run24 : Option (Grid 11) := box36653_10_gram49_run24Rows.map Grid.ofRows
private theorem box36653_10_gram49_run24_eq : (box36653_10_gram49_run16.bind (run row36653Orientation.signs 1 0x8654)) = box36653_10_gram49_run24 := by decide +kernel

private theorem box36653_10_gram49_run : box36653_10_gram45_right.bind (run row36653Orientation.signs 25 0x8654658064805480645085406520608540855084405154806520608565324051548053203210658240815380318082508150) = box36653_10_gram49_run24 :=
  run_from_eq row36653Orientation.signs 8 17 0x8654658064805480645085406520608540855084405154806520608565324051548053203210658240815380318082508150 box36653_10_gram49_run0_eq (run_from_eq row36653Orientation.signs 8 9 0x86546580648054806450854065206085408550844051548065206085653240515480 box36653_10_gram49_run8_eq (run_from_eq row36653Orientation.signs 8 1 0x865465806480548064508540652060854085 box36653_10_gram49_run16_eq (box36653_10_gram49_run24_eq)))

def box36653_10_gram49 : Tree 11 := .close 25 0x8654658064805480645085406520608540855084405154806520608565324051548053203210658240815380318082508150
private theorem box36653_10_gram49_checked : box36653_10_gram49.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram45_right = true :=
  Tree.checkToFrom_close_eq box36653_10_gram49_run (by decide +kernel)

def box36653_10_gram45 : Tree 11 := .split 0 0x0 5 8 (-48642364048421) box36653_10_gram46 box36653_10_gram49
private theorem box36653_10_gram45_checked : box36653_10_gram45.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram44_left = true :=
  Tree.checkToFrom_split_eq box36653_10_gram45_run box36653_10_gram45_left_eq box36653_10_gram45_right_eq box36653_10_gram46_checked box36653_10_gram49_checked

private theorem box36653_10_gram50_run : box36653_10_gram44_right.bind (run row36653Orientation.signs 0 0x0) = box36653_10_gram44_right :=
  run_from_zero row36653Orientation.signs 0 box36653_10_gram44_right

private def box36653_10_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram44_right 0 0 5 8 (-48642364048421) false).map Grid.toRows)
private def box36653_10_gram50_left : Option (Grid 11) := box36653_10_gram50_leftRows.map Grid.ofRows
private theorem box36653_10_gram50_left_eq : splitChild? row36653Orientation.signs box36653_10_gram44_right 0 0 5 8 (-48642364048421) false = box36653_10_gram50_left := by decide +kernel

private def box36653_10_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram44_right 0 0 5 8 (-48642364048421) true).map Grid.toRows)
private def box36653_10_gram50_right : Option (Grid 11) := box36653_10_gram50_rightRows.map Grid.ofRows
private theorem box36653_10_gram50_right_eq : splitChild? row36653Orientation.signs box36653_10_gram44_right 0 0 5 8 (-48642364048421) true = box36653_10_gram50_right := by decide +kernel

private def box36653_10_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram50_left.bind (run row36653Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box36653_10_gram51_run0 : Option (Grid 11) := box36653_10_gram51_run0Rows.map Grid.ofRows
private theorem box36653_10_gram51_run0_eq : (box36653_10_gram50_left.bind (run row36653Orientation.signs 1 0x53a8)) = box36653_10_gram51_run0 := by decide +kernel

private theorem box36653_10_gram51_run : box36653_10_gram50_left.bind (run row36653Orientation.signs 1 0x53a8) = box36653_10_gram51_run0 :=
  box36653_10_gram51_run0_eq

private def box36653_10_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram51_run0 0 0 0 5 (73693011649733) false).map Grid.toRows)
private def box36653_10_gram51_left : Option (Grid 11) := box36653_10_gram51_leftRows.map Grid.ofRows
private theorem box36653_10_gram51_left_eq : splitChild? row36653Orientation.signs box36653_10_gram51_run0 0 0 0 5 (73693011649733) false = box36653_10_gram51_left := by decide +kernel

private def box36653_10_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram51_run0 0 0 0 5 (73693011649733) true).map Grid.toRows)
private def box36653_10_gram51_right : Option (Grid 11) := box36653_10_gram51_rightRows.map Grid.ofRows
private theorem box36653_10_gram51_right_eq : splitChild? row36653Orientation.signs box36653_10_gram51_run0 0 0 0 5 (73693011649733) true = box36653_10_gram51_right := by decide +kernel

private def box36653_10_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram51_left.bind (run row36653Orientation.signs 4 0x5320405181502150))).map Grid.toRows)
private def box36653_10_gram52_run0 : Option (Grid 11) := box36653_10_gram52_run0Rows.map Grid.ofRows
private theorem box36653_10_gram52_run0_eq : (box36653_10_gram51_left.bind (run row36653Orientation.signs 4 0x5320405181502150)) = box36653_10_gram52_run0 := by decide +kernel

private theorem box36653_10_gram52_run : box36653_10_gram51_left.bind (run row36653Orientation.signs 4 0x5320405181502150) = box36653_10_gram52_run0 :=
  box36653_10_gram52_run0_eq

private def box36653_10_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram52_run0 0 0 0 8 (73693011649733) false).map Grid.toRows)
private def box36653_10_gram52_left : Option (Grid 11) := box36653_10_gram52_leftRows.map Grid.ofRows
private theorem box36653_10_gram52_left_eq : splitChild? row36653Orientation.signs box36653_10_gram52_run0 0 0 0 8 (73693011649733) false = box36653_10_gram52_left := by decide +kernel

private def box36653_10_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram52_run0 0 0 0 8 (73693011649733) true).map Grid.toRows)
private def box36653_10_gram52_right : Option (Grid 11) := box36653_10_gram52_rightRows.map Grid.ofRows
private theorem box36653_10_gram52_right_eq : splitChild? row36653Orientation.signs box36653_10_gram52_run0 0 0 0 8 (73693011649733) true = box36653_10_gram52_right := by decide +kernel

private def box36653_10_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram52_left.bind (run row36653Orientation.signs 8 0xa085a083a052a3424251548043803210a28540813180825081508210))).map Grid.toRows)
private def box36653_10_gram53_run0 : Option (Grid 11) := box36653_10_gram53_run0Rows.map Grid.ofRows
private theorem box36653_10_gram53_run0_eq : (box36653_10_gram52_left.bind (run row36653Orientation.signs 8 0xa085a083a052a3424251548043803210a28540813180825081508210)) = box36653_10_gram53_run0 := by decide +kernel

private def box36653_10_gram53_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram53_run0.bind (run row36653Orientation.signs 6 0xa085a083a052a34242515480))).map Grid.toRows)
private def box36653_10_gram53_run8 : Option (Grid 11) := box36653_10_gram53_run8Rows.map Grid.ofRows
private theorem box36653_10_gram53_run8_eq : (box36653_10_gram53_run0.bind (run row36653Orientation.signs 6 0xa085a083a052a34242515480)) = box36653_10_gram53_run8 := by decide +kernel

private theorem box36653_10_gram53_run : box36653_10_gram52_left.bind (run row36653Orientation.signs 14 0xa085a083a052a3424251548043803210a28540813180825081508210) = box36653_10_gram53_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0xa085a083a052a3424251548043803210a28540813180825081508210 box36653_10_gram53_run0_eq (box36653_10_gram53_run8_eq)

def box36653_10_gram53 : Tree 11 := .close 14 0xa085a083a052a3424251548043803210a28540813180825081508210
private theorem box36653_10_gram53_checked : box36653_10_gram53.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram52_left = true :=
  Tree.checkToFrom_close_eq box36653_10_gram53_run (by decide +kernel)

private def box36653_10_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram52_right.bind (run row36653Orientation.signs 4 0x853053a8a3855380))).map Grid.toRows)
private def box36653_10_gram54_run0 : Option (Grid 11) := box36653_10_gram54_run0Rows.map Grid.ofRows
private theorem box36653_10_gram54_run0_eq : (box36653_10_gram52_right.bind (run row36653Orientation.signs 4 0x853053a8a3855380)) = box36653_10_gram54_run0 := by decide +kernel

private theorem box36653_10_gram54_run : box36653_10_gram52_right.bind (run row36653Orientation.signs 4 0x853053a8a3855380) = box36653_10_gram54_run0 :=
  box36653_10_gram54_run0_eq

def box36653_10_gram54 : Tree 11 := .close 4 0x853053a8a3855380
private theorem box36653_10_gram54_checked : box36653_10_gram54.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram52_right = true :=
  Tree.checkToFrom_close_eq box36653_10_gram54_run (by decide +kernel)

def box36653_10_gram52 : Tree 11 := .split 4 0x5320405181502150 0 8 (73693011649733) box36653_10_gram53 box36653_10_gram54
private theorem box36653_10_gram52_checked : box36653_10_gram52.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram51_left = true :=
  Tree.checkToFrom_split_eq box36653_10_gram52_run box36653_10_gram52_left_eq box36653_10_gram52_right_eq box36653_10_gram53_checked box36653_10_gram54_checked

private def box36653_10_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram51_right.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_10_gram55_run0 : Option (Grid 11) := box36653_10_gram55_run0Rows.map Grid.ofRows
private theorem box36653_10_gram55_run0_eq : (box36653_10_gram51_right.bind (run row36653Orientation.signs 1 0x2150)) = box36653_10_gram55_run0 := by decide +kernel

private theorem box36653_10_gram55_run : box36653_10_gram51_right.bind (run row36653Orientation.signs 1 0x2150) = box36653_10_gram55_run0 :=
  box36653_10_gram55_run0_eq

private def box36653_10_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram55_run0 0 0 0 8 (73693011649733) false).map Grid.toRows)
private def box36653_10_gram55_left : Option (Grid 11) := box36653_10_gram55_leftRows.map Grid.ofRows
private theorem box36653_10_gram55_left_eq : splitChild? row36653Orientation.signs box36653_10_gram55_run0 0 0 0 8 (73693011649733) false = box36653_10_gram55_left := by decide +kernel

private def box36653_10_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram55_run0 0 0 0 8 (73693011649733) true).map Grid.toRows)
private def box36653_10_gram55_right : Option (Grid 11) := box36653_10_gram55_rightRows.map Grid.ofRows
private theorem box36653_10_gram55_right_eq : splitChild? row36653Orientation.signs box36653_10_gram55_run0 0 0 0 8 (73693011649733) true = box36653_10_gram55_right := by decide +kernel

private def box36653_10_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram55_left.bind (run row36653Orientation.signs 8 0x80a5a083a380a085a052a285a0838250))).map Grid.toRows)
private def box36653_10_gram56_run0 : Option (Grid 11) := box36653_10_gram56_run0Rows.map Grid.ofRows
private theorem box36653_10_gram56_run0_eq : (box36653_10_gram55_left.bind (run row36653Orientation.signs 8 0x80a5a083a380a085a052a285a0838250)) = box36653_10_gram56_run0 := by decide +kernel

private theorem box36653_10_gram56_run : box36653_10_gram55_left.bind (run row36653Orientation.signs 8 0x80a5a083a380a085a052a285a0838250) = box36653_10_gram56_run0 :=
  box36653_10_gram56_run0_eq

def box36653_10_gram56 : Tree 11 := .close 8 0x80a5a083a380a085a052a285a0838250
private theorem box36653_10_gram56_checked : box36653_10_gram56.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram55_left = true :=
  Tree.checkToFrom_close_eq box36653_10_gram56_run (by decide +kernel)

private def box36653_10_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram55_right.bind (run row36653Orientation.signs 8 0x80a5a085a054a083a3424251405154804380a05240515480405154803210a28540813180825081508210))).map Grid.toRows)
private def box36653_10_gram57_run0 : Option (Grid 11) := box36653_10_gram57_run0Rows.map Grid.ofRows
private theorem box36653_10_gram57_run0_eq : (box36653_10_gram55_right.bind (run row36653Orientation.signs 8 0x80a5a085a054a083a3424251405154804380a05240515480405154803210a28540813180825081508210)) = box36653_10_gram57_run0 := by decide +kernel

private def box36653_10_gram57_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram57_run0.bind (run row36653Orientation.signs 8 0x80a5a085a054a083a3424251405154804380a052405154804051))).map Grid.toRows)
private def box36653_10_gram57_run8 : Option (Grid 11) := box36653_10_gram57_run8Rows.map Grid.ofRows
private theorem box36653_10_gram57_run8_eq : (box36653_10_gram57_run0.bind (run row36653Orientation.signs 8 0x80a5a085a054a083a3424251405154804380a052405154804051)) = box36653_10_gram57_run8 := by decide +kernel

private def box36653_10_gram57_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram57_run8.bind (run row36653Orientation.signs 5 0x80a5a085a054a083a342))).map Grid.toRows)
private def box36653_10_gram57_run16 : Option (Grid 11) := box36653_10_gram57_run16Rows.map Grid.ofRows
private theorem box36653_10_gram57_run16_eq : (box36653_10_gram57_run8.bind (run row36653Orientation.signs 5 0x80a5a085a054a083a342)) = box36653_10_gram57_run16 := by decide +kernel

private theorem box36653_10_gram57_run : box36653_10_gram55_right.bind (run row36653Orientation.signs 21 0x80a5a085a054a083a3424251405154804380a05240515480405154803210a28540813180825081508210) = box36653_10_gram57_run16 :=
  run_from_eq row36653Orientation.signs 8 13 0x80a5a085a054a083a3424251405154804380a05240515480405154803210a28540813180825081508210 box36653_10_gram57_run0_eq (run_from_eq row36653Orientation.signs 8 5 0x80a5a085a054a083a3424251405154804380a052405154804051 box36653_10_gram57_run8_eq (box36653_10_gram57_run16_eq))

def box36653_10_gram57 : Tree 11 := .close 21 0x80a5a085a054a083a3424251405154804380a05240515480405154803210a28540813180825081508210
private theorem box36653_10_gram57_checked : box36653_10_gram57.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram55_right = true :=
  Tree.checkToFrom_close_eq box36653_10_gram57_run (by decide +kernel)

def box36653_10_gram55 : Tree 11 := .split 1 0x2150 0 8 (73693011649733) box36653_10_gram56 box36653_10_gram57
private theorem box36653_10_gram55_checked : box36653_10_gram55.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram51_right = true :=
  Tree.checkToFrom_split_eq box36653_10_gram55_run box36653_10_gram55_left_eq box36653_10_gram55_right_eq box36653_10_gram56_checked box36653_10_gram57_checked

def box36653_10_gram51 : Tree 11 := .split 1 0x53a8 0 5 (73693011649733) box36653_10_gram52 box36653_10_gram55
private theorem box36653_10_gram51_checked : box36653_10_gram51.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram50_left = true :=
  Tree.checkToFrom_split_eq box36653_10_gram51_run box36653_10_gram51_left_eq box36653_10_gram51_right_eq box36653_10_gram52_checked box36653_10_gram55_checked

private def box36653_10_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram50_right.bind (run row36653Orientation.signs 8 0xa45154a0a480a45040a550a4a054a08354a1a450a34040a5a08354a1405154804380a3404085a154a054a08354a1405154804380a385a154a0524051548053805320321053a8a28540515480318082508150))).map Grid.toRows)
private def box36653_10_gram58_run0 : Option (Grid 11) := box36653_10_gram58_run0Rows.map Grid.ofRows
private theorem box36653_10_gram58_run0_eq : (box36653_10_gram50_right.bind (run row36653Orientation.signs 8 0xa45154a0a480a45040a550a4a054a08354a1a450a34040a5a08354a1405154804380a3404085a154a054a08354a1405154804380a385a154a0524051548053805320321053a8a28540515480318082508150)) = box36653_10_gram58_run0 := by decide +kernel

private def box36653_10_gram58_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram58_run0.bind (run row36653Orientation.signs 8 0xa45154a0a480a45040a550a4a054a08354a1a450a34040a5a08354a1405154804380a3404085a154a054a08354a1405154804380a385a154a0524051548053805320))).map Grid.toRows)
private def box36653_10_gram58_run8 : Option (Grid 11) := box36653_10_gram58_run8Rows.map Grid.ofRows
private theorem box36653_10_gram58_run8_eq : (box36653_10_gram58_run0.bind (run row36653Orientation.signs 8 0xa45154a0a480a45040a550a4a054a08354a1a450a34040a5a08354a1405154804380a3404085a154a054a08354a1405154804380a385a154a0524051548053805320)) = box36653_10_gram58_run8 := by decide +kernel

private def box36653_10_gram58_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram58_run8.bind (run row36653Orientation.signs 8 0xa45154a0a480a45040a550a4a054a08354a1a450a34040a5a08354a1405154804380a3404085a154a054a08354a140515480))).map Grid.toRows)
private def box36653_10_gram58_run16 : Option (Grid 11) := box36653_10_gram58_run16Rows.map Grid.ofRows
private theorem box36653_10_gram58_run16_eq : (box36653_10_gram58_run8.bind (run row36653Orientation.signs 8 0xa45154a0a480a45040a550a4a054a08354a1a450a34040a5a08354a1405154804380a3404085a154a054a08354a140515480)) = box36653_10_gram58_run16 := by decide +kernel

private def box36653_10_gram58_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram58_run16.bind (run row36653Orientation.signs 8 0xa45154a0a480a45040a550a4a054a08354a1a450a34040a5a08354a1405154804380))).map Grid.toRows)
private def box36653_10_gram58_run24 : Option (Grid 11) := box36653_10_gram58_run24Rows.map Grid.ofRows
private theorem box36653_10_gram58_run24_eq : (box36653_10_gram58_run16.bind (run row36653Orientation.signs 8 0xa45154a0a480a45040a550a4a054a08354a1a450a34040a5a08354a1405154804380)) = box36653_10_gram58_run24 := by decide +kernel

private def box36653_10_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram58_run24.bind (run row36653Orientation.signs 8 0xa45154a0a480a45040a550a4a054a08354a1))).map Grid.toRows)
private def box36653_10_gram58_run32 : Option (Grid 11) := box36653_10_gram58_run32Rows.map Grid.ofRows
private theorem box36653_10_gram58_run32_eq : (box36653_10_gram58_run24.bind (run row36653Orientation.signs 8 0xa45154a0a480a45040a550a4a054a08354a1)) = box36653_10_gram58_run32 := by decide +kernel

private def box36653_10_gram58_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram58_run32.bind (run row36653Orientation.signs 1 0xa451))).map Grid.toRows)
private def box36653_10_gram58_run40 : Option (Grid 11) := box36653_10_gram58_run40Rows.map Grid.ofRows
private theorem box36653_10_gram58_run40_eq : (box36653_10_gram58_run32.bind (run row36653Orientation.signs 1 0xa451)) = box36653_10_gram58_run40 := by decide +kernel

private theorem box36653_10_gram58_run : box36653_10_gram50_right.bind (run row36653Orientation.signs 41 0xa45154a0a480a45040a550a4a054a08354a1a450a34040a5a08354a1405154804380a3404085a154a054a08354a1405154804380a385a154a0524051548053805320321053a8a28540515480318082508150) = box36653_10_gram58_run40 :=
  run_from_eq row36653Orientation.signs 8 33 0xa45154a0a480a45040a550a4a054a08354a1a450a34040a5a08354a1405154804380a3404085a154a054a08354a1405154804380a385a154a0524051548053805320321053a8a28540515480318082508150 box36653_10_gram58_run0_eq (run_from_eq row36653Orientation.signs 8 25 0xa45154a0a480a45040a550a4a054a08354a1a450a34040a5a08354a1405154804380a3404085a154a054a08354a1405154804380a385a154a0524051548053805320 box36653_10_gram58_run8_eq (run_from_eq row36653Orientation.signs 8 17 0xa45154a0a480a45040a550a4a054a08354a1a450a34040a5a08354a1405154804380a3404085a154a054a08354a140515480 box36653_10_gram58_run16_eq (run_from_eq row36653Orientation.signs 8 9 0xa45154a0a480a45040a550a4a054a08354a1a450a34040a5a08354a1405154804380 box36653_10_gram58_run24_eq (run_from_eq row36653Orientation.signs 8 1 0xa45154a0a480a45040a550a4a054a08354a1 box36653_10_gram58_run32_eq (box36653_10_gram58_run40_eq)))))

def box36653_10_gram58 : Tree 11 := .close 41 0xa45154a0a480a45040a550a4a054a08354a1a450a34040a5a08354a1405154804380a3404085a154a054a08354a1405154804380a385a154a0524051548053805320321053a8a28540515480318082508150
private theorem box36653_10_gram58_checked : box36653_10_gram58.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram50_right = true :=
  Tree.checkToFrom_close_eq box36653_10_gram58_run (by decide +kernel)

def box36653_10_gram50 : Tree 11 := .split 0 0x0 5 8 (-48642364048421) box36653_10_gram51 box36653_10_gram58
private theorem box36653_10_gram50_checked : box36653_10_gram50.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram44_right = true :=
  Tree.checkToFrom_split_eq box36653_10_gram50_run box36653_10_gram50_left_eq box36653_10_gram50_right_eq box36653_10_gram51_checked box36653_10_gram58_checked

def box36653_10_gram44 : Tree 11 := .split 1 0x2150 0 8 (48642364048420) box36653_10_gram45 box36653_10_gram50
private theorem box36653_10_gram44_checked : box36653_10_gram44.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram38_right = true :=
  Tree.checkToFrom_split_eq box36653_10_gram44_run box36653_10_gram44_left_eq box36653_10_gram44_right_eq box36653_10_gram45_checked box36653_10_gram50_checked

def box36653_10_gram38 : Tree 11 := .split 0 0x0 0 5 (48642364048420) box36653_10_gram39 box36653_10_gram44
private theorem box36653_10_gram38_checked : box36653_10_gram38.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram2_right = true :=
  Tree.checkToFrom_split_eq box36653_10_gram38_run box36653_10_gram38_left_eq box36653_10_gram38_right_eq box36653_10_gram39_checked box36653_10_gram44_checked

def box36653_10_gram2 : Tree 11 := .split 0 0x0 5 8 (-98743659251047) box36653_10_gram3 box36653_10_gram38
theorem box36653_10_gram2_checked : box36653_10_gram2.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram1_left = true :=
  Tree.checkToFrom_split_eq box36653_10_gram2_run box36653_10_gram2_left_eq box36653_10_gram2_right_eq box36653_10_gram3_checked box36653_10_gram38_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
