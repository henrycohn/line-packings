module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box11.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box11.Bounds

/-! # Gram checks for row 36653 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36653_11_gram2_run : box36653_11_gram1_left.bind (run row36653Orientation.signs 0 0x0) = box36653_11_gram1_left :=
  run_from_zero row36653Orientation.signs 0 box36653_11_gram1_left

private def box36653_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram1_left 0 0 5 8 (-99565591750783) false).map Grid.toRows)
private def box36653_11_gram2_left : Option (Grid 11) := box36653_11_gram2_leftRows.map Grid.ofRows
private theorem box36653_11_gram2_left_eq : splitChild? row36653Orientation.signs box36653_11_gram1_left 0 0 5 8 (-99565591750783) false = box36653_11_gram2_left := by decide +kernel

private def box36653_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram1_left 0 0 5 8 (-99565591750783) true).map Grid.toRows)
private def box36653_11_gram2_right : Option (Grid 11) := box36653_11_gram2_rightRows.map Grid.ofRows
private theorem box36653_11_gram2_right_eq : splitChild? row36653Orientation.signs box36653_11_gram1_left 0 0 5 8 (-99565591750783) true = box36653_11_gram2_right := by decide +kernel

private theorem box36653_11_gram3_run : box36653_11_gram2_left.bind (run row36653Orientation.signs 0 0x0) = box36653_11_gram2_left :=
  run_from_zero row36653Orientation.signs 0 box36653_11_gram2_left

private def box36653_11_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram2_left 0 0 0 5 (49660330265026) false).map Grid.toRows)
private def box36653_11_gram3_left : Option (Grid 11) := box36653_11_gram3_leftRows.map Grid.ofRows
private theorem box36653_11_gram3_left_eq : splitChild? row36653Orientation.signs box36653_11_gram2_left 0 0 0 5 (49660330265026) false = box36653_11_gram3_left := by decide +kernel

private def box36653_11_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram2_left 0 0 0 5 (49660330265026) true).map Grid.toRows)
private def box36653_11_gram3_right : Option (Grid 11) := box36653_11_gram3_rightRows.map Grid.ofRows
private theorem box36653_11_gram3_right_eq : splitChild? row36653Orientation.signs box36653_11_gram2_left 0 0 0 5 (49660330265026) true = box36653_11_gram3_right := by decide +kernel

private def box36653_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram3_left.bind (run row36653Orientation.signs 3 0x50212150a051))).map Grid.toRows)
private def box36653_11_gram4_run0 : Option (Grid 11) := box36653_11_gram4_run0Rows.map Grid.ofRows
private theorem box36653_11_gram4_run0_eq : (box36653_11_gram3_left.bind (run row36653Orientation.signs 3 0x50212150a051)) = box36653_11_gram4_run0 := by decide +kernel

private theorem box36653_11_gram4_run : box36653_11_gram3_left.bind (run row36653Orientation.signs 3 0x50212150a051) = box36653_11_gram4_run0 :=
  box36653_11_gram4_run0_eq

private def box36653_11_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram4_run0 0 0 0 8 (49660330265026) false).map Grid.toRows)
private def box36653_11_gram4_left : Option (Grid 11) := box36653_11_gram4_leftRows.map Grid.ofRows
private theorem box36653_11_gram4_left_eq : splitChild? row36653Orientation.signs box36653_11_gram4_run0 0 0 0 8 (49660330265026) false = box36653_11_gram4_left := by decide +kernel

private def box36653_11_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram4_run0 0 0 0 8 (49660330265026) true).map Grid.toRows)
private def box36653_11_gram4_right : Option (Grid 11) := box36653_11_gram4_rightRows.map Grid.ofRows
private theorem box36653_11_gram4_right_eq : splitChild? row36653Orientation.signs box36653_11_gram4_run0 0 0 0 8 (49660330265026) true = box36653_11_gram4_right := by decide +kernel

private def box36653_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram4_left.bind (run row36653Orientation.signs 8 0x50a880a5a083851080a5a083851080a5a08350212150))).map Grid.toRows)
private def box36653_11_gram5_run0 : Option (Grid 11) := box36653_11_gram5_run0Rows.map Grid.ofRows
private theorem box36653_11_gram5_run0_eq : (box36653_11_gram4_left.bind (run row36653Orientation.signs 8 0x50a880a5a083851080a5a083851080a5a08350212150)) = box36653_11_gram5_run0 := by decide +kernel

private def box36653_11_gram5_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram5_run0.bind (run row36653Orientation.signs 3 0x50a880a5a083))).map Grid.toRows)
private def box36653_11_gram5_run8 : Option (Grid 11) := box36653_11_gram5_run8Rows.map Grid.ofRows
private theorem box36653_11_gram5_run8_eq : (box36653_11_gram5_run0.bind (run row36653Orientation.signs 3 0x50a880a5a083)) = box36653_11_gram5_run8 := by decide +kernel

private theorem box36653_11_gram5_run : box36653_11_gram4_left.bind (run row36653Orientation.signs 11 0x50a880a5a083851080a5a083851080a5a08350212150) = box36653_11_gram5_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x50a880a5a083851080a5a083851080a5a08350212150 box36653_11_gram5_run0_eq (box36653_11_gram5_run8_eq)

def box36653_11_gram5 : Tree 11 := .close 11 0x50a880a5a083851080a5a083851080a5a08350212150
private theorem box36653_11_gram5_checked : box36653_11_gram5.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram4_left = true :=
  Tree.checkToFrom_close_eq box36653_11_gram5_run (by decide +kernel)

private def box36653_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram4_right.bind (run row36653Orientation.signs 3 0x8210a0838150))).map Grid.toRows)
private def box36653_11_gram6_run0 : Option (Grid 11) := box36653_11_gram6_run0Rows.map Grid.ofRows
private theorem box36653_11_gram6_run0_eq : (box36653_11_gram4_right.bind (run row36653Orientation.signs 3 0x8210a0838150)) = box36653_11_gram6_run0 := by decide +kernel

private theorem box36653_11_gram6_run : box36653_11_gram4_right.bind (run row36653Orientation.signs 3 0x8210a0838150) = box36653_11_gram6_run0 :=
  box36653_11_gram6_run0_eq

private def box36653_11_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram6_run0 0 0 5 8 (-149470853236540) false).map Grid.toRows)
private def box36653_11_gram6_left : Option (Grid 11) := box36653_11_gram6_leftRows.map Grid.ofRows
private theorem box36653_11_gram6_left_eq : splitChild? row36653Orientation.signs box36653_11_gram6_run0 0 0 5 8 (-149470853236540) false = box36653_11_gram6_left := by decide +kernel

private def box36653_11_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram6_run0 0 0 5 8 (-149470853236540) true).map Grid.toRows)
private def box36653_11_gram6_right : Option (Grid 11) := box36653_11_gram6_rightRows.map Grid.ofRows
private theorem box36653_11_gram6_right_eq : splitChild? row36653Orientation.signs box36653_11_gram6_run0 0 0 5 8 (-149470853236540) true = box36653_11_gram6_right := by decide +kernel

private def box36653_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram6_left.bind (run row36653Orientation.signs 3 0x80a5a052a285))).map Grid.toRows)
private def box36653_11_gram7_run0 : Option (Grid 11) := box36653_11_gram7_run0Rows.map Grid.ofRows
private theorem box36653_11_gram7_run0_eq : (box36653_11_gram6_left.bind (run row36653Orientation.signs 3 0x80a5a052a285)) = box36653_11_gram7_run0 := by decide +kernel

private theorem box36653_11_gram7_run : box36653_11_gram6_left.bind (run row36653Orientation.signs 3 0x80a5a052a285) = box36653_11_gram7_run0 :=
  box36653_11_gram7_run0_eq

def box36653_11_gram7 : Tree 11 := .close 3 0x80a5a052a285
private theorem box36653_11_gram7_checked : box36653_11_gram7.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram6_left = true :=
  Tree.checkToFrom_close_eq box36653_11_gram7_run (by decide +kernel)

private def box36653_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram6_right.bind (run row36653Orientation.signs 4 0x80a5a085a052a285))).map Grid.toRows)
private def box36653_11_gram8_run0 : Option (Grid 11) := box36653_11_gram8_run0Rows.map Grid.ofRows
private theorem box36653_11_gram8_run0_eq : (box36653_11_gram6_right.bind (run row36653Orientation.signs 4 0x80a5a085a052a285)) = box36653_11_gram8_run0 := by decide +kernel

private theorem box36653_11_gram8_run : box36653_11_gram6_right.bind (run row36653Orientation.signs 4 0x80a5a085a052a285) = box36653_11_gram8_run0 :=
  box36653_11_gram8_run0_eq

def box36653_11_gram8 : Tree 11 := .close 4 0x80a5a085a052a285
private theorem box36653_11_gram8_checked : box36653_11_gram8.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram6_right = true :=
  Tree.checkToFrom_close_eq box36653_11_gram8_run (by decide +kernel)

def box36653_11_gram6 : Tree 11 := .split 3 0x8210a0838150 5 8 (-149470853236540) box36653_11_gram7 box36653_11_gram8
private theorem box36653_11_gram6_checked : box36653_11_gram6.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram4_right = true :=
  Tree.checkToFrom_split_eq box36653_11_gram6_run box36653_11_gram6_left_eq box36653_11_gram6_right_eq box36653_11_gram7_checked box36653_11_gram8_checked

def box36653_11_gram4 : Tree 11 := .split 3 0x50212150a051 0 8 (49660330265026) box36653_11_gram5 box36653_11_gram6
private theorem box36653_11_gram4_checked : box36653_11_gram4.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram3_left = true :=
  Tree.checkToFrom_split_eq box36653_11_gram4_run box36653_11_gram4_left_eq box36653_11_gram4_right_eq box36653_11_gram5_checked box36653_11_gram6_checked

private def box36653_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram3_right.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_11_gram9_run0 : Option (Grid 11) := box36653_11_gram9_run0Rows.map Grid.ofRows
private theorem box36653_11_gram9_run0_eq : (box36653_11_gram3_right.bind (run row36653Orientation.signs 1 0x2150)) = box36653_11_gram9_run0 := by decide +kernel

private theorem box36653_11_gram9_run : box36653_11_gram3_right.bind (run row36653Orientation.signs 1 0x2150) = box36653_11_gram9_run0 :=
  box36653_11_gram9_run0_eq

private def box36653_11_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram9_run0 0 0 0 8 (49660330265026) false).map Grid.toRows)
private def box36653_11_gram9_left : Option (Grid 11) := box36653_11_gram9_leftRows.map Grid.ofRows
private theorem box36653_11_gram9_left_eq : splitChild? row36653Orientation.signs box36653_11_gram9_run0 0 0 0 8 (49660330265026) false = box36653_11_gram9_left := by decide +kernel

private def box36653_11_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram9_run0 0 0 0 8 (49660330265026) true).map Grid.toRows)
private def box36653_11_gram9_right : Option (Grid 11) := box36653_11_gram9_rightRows.map Grid.ofRows
private theorem box36653_11_gram9_right_eq : splitChild? row36653Orientation.signs box36653_11_gram9_run0 0 0 0 8 (49660330265026) true = box36653_11_gram9_right := by decide +kernel

private def box36653_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram9_left.bind (run row36653Orientation.signs 4 0x8210a08331808150))).map Grid.toRows)
private def box36653_11_gram10_run0 : Option (Grid 11) := box36653_11_gram10_run0Rows.map Grid.ofRows
private theorem box36653_11_gram10_run0_eq : (box36653_11_gram9_left.bind (run row36653Orientation.signs 4 0x8210a08331808150)) = box36653_11_gram10_run0 := by decide +kernel

private theorem box36653_11_gram10_run : box36653_11_gram9_left.bind (run row36653Orientation.signs 4 0x8210a08331808150) = box36653_11_gram10_run0 :=
  box36653_11_gram10_run0_eq

private def box36653_11_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram10_run0 0 0 5 8 (-149470853236540) false).map Grid.toRows)
private def box36653_11_gram10_left : Option (Grid 11) := box36653_11_gram10_leftRows.map Grid.ofRows
private theorem box36653_11_gram10_left_eq : splitChild? row36653Orientation.signs box36653_11_gram10_run0 0 0 5 8 (-149470853236540) false = box36653_11_gram10_left := by decide +kernel

private def box36653_11_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram10_run0 0 0 5 8 (-149470853236540) true).map Grid.toRows)
private def box36653_11_gram10_right : Option (Grid 11) := box36653_11_gram10_rightRows.map Grid.ofRows
private theorem box36653_11_gram10_right_eq : splitChild? row36653Orientation.signs box36653_11_gram10_run0 0 0 5 8 (-149470853236540) true = box36653_11_gram10_right := by decide +kernel

private def box36653_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram10_left.bind (run row36653Orientation.signs 4 0xa052a28565a854a8))).map Grid.toRows)
private def box36653_11_gram11_run0 : Option (Grid 11) := box36653_11_gram11_run0Rows.map Grid.ofRows
private theorem box36653_11_gram11_run0_eq : (box36653_11_gram10_left.bind (run row36653Orientation.signs 4 0xa052a28565a854a8)) = box36653_11_gram11_run0 := by decide +kernel

private theorem box36653_11_gram11_run : box36653_11_gram10_left.bind (run row36653Orientation.signs 4 0xa052a28565a854a8) = box36653_11_gram11_run0 :=
  box36653_11_gram11_run0_eq

private def box36653_11_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram11_run0 0 0 0 5 (74612961007904) false).map Grid.toRows)
private def box36653_11_gram11_left : Option (Grid 11) := box36653_11_gram11_leftRows.map Grid.ofRows
private theorem box36653_11_gram11_left_eq : splitChild? row36653Orientation.signs box36653_11_gram11_run0 0 0 0 5 (74612961007904) false = box36653_11_gram11_left := by decide +kernel

private def box36653_11_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram11_run0 0 0 0 5 (74612961007904) true).map Grid.toRows)
private def box36653_11_gram11_right : Option (Grid 11) := box36653_11_gram11_rightRows.map Grid.ofRows
private theorem box36653_11_gram11_right_eq : splitChild? row36653Orientation.signs box36653_11_gram11_run0 0 0 0 5 (74612961007904) true = box36653_11_gram11_right := by decide +kernel

private def box36653_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram11_left.bind (run row36653Orientation.signs 2 0x80a5a085))).map Grid.toRows)
private def box36653_11_gram12_run0 : Option (Grid 11) := box36653_11_gram12_run0Rows.map Grid.ofRows
private theorem box36653_11_gram12_run0_eq : (box36653_11_gram11_left.bind (run row36653Orientation.signs 2 0x80a5a085)) = box36653_11_gram12_run0 := by decide +kernel

private theorem box36653_11_gram12_run : box36653_11_gram11_left.bind (run row36653Orientation.signs 2 0x80a5a085) = box36653_11_gram12_run0 :=
  box36653_11_gram12_run0_eq

def box36653_11_gram12 : Tree 11 := .close 2 0x80a5a085
private theorem box36653_11_gram12_checked : box36653_11_gram12.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram11_left = true :=
  Tree.checkToFrom_close_eq box36653_11_gram12_run (by decide +kernel)

private def box36653_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram11_right.bind (run row36653Orientation.signs 8 0x60a5a063a3626532a68053a8a68585a0a38053203210a0546052408181502150))).map Grid.toRows)
private def box36653_11_gram13_run0 : Option (Grid 11) := box36653_11_gram13_run0Rows.map Grid.ofRows
private theorem box36653_11_gram13_run0_eq : (box36653_11_gram11_right.bind (run row36653Orientation.signs 8 0x60a5a063a3626532a68053a8a68585a0a38053203210a0546052408181502150)) = box36653_11_gram13_run0 := by decide +kernel

private def box36653_11_gram13_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram13_run0.bind (run row36653Orientation.signs 8 0x60a5a063a3626532a68053a8a68585a0))).map Grid.toRows)
private def box36653_11_gram13_run8 : Option (Grid 11) := box36653_11_gram13_run8Rows.map Grid.ofRows
private theorem box36653_11_gram13_run8_eq : (box36653_11_gram13_run0.bind (run row36653Orientation.signs 8 0x60a5a063a3626532a68053a8a68585a0)) = box36653_11_gram13_run8 := by decide +kernel

private theorem box36653_11_gram13_run : box36653_11_gram11_right.bind (run row36653Orientation.signs 16 0x60a5a063a3626532a68053a8a68585a0a38053203210a0546052408181502150) = box36653_11_gram13_run8 :=
  run_from_eq row36653Orientation.signs 8 8 0x60a5a063a3626532a68053a8a68585a0a38053203210a0546052408181502150 box36653_11_gram13_run0_eq (box36653_11_gram13_run8_eq)

def box36653_11_gram13 : Tree 11 := .close 16 0x60a5a063a3626532a68053a8a68585a0a38053203210a0546052408181502150
private theorem box36653_11_gram13_checked : box36653_11_gram13.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram11_right = true :=
  Tree.checkToFrom_close_eq box36653_11_gram13_run (by decide +kernel)

def box36653_11_gram11 : Tree 11 := .split 4 0xa052a28565a854a8 0 5 (74612961007904) box36653_11_gram12 box36653_11_gram13
private theorem box36653_11_gram11_checked : box36653_11_gram11.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram10_left = true :=
  Tree.checkToFrom_split_eq box36653_11_gram11_run box36653_11_gram11_left_eq box36653_11_gram11_right_eq box36653_11_gram12_checked box36653_11_gram13_checked

private def box36653_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram10_right.bind (run row36653Orientation.signs 2 0xa052a285))).map Grid.toRows)
private def box36653_11_gram14_run0 : Option (Grid 11) := box36653_11_gram14_run0Rows.map Grid.ofRows
private theorem box36653_11_gram14_run0_eq : (box36653_11_gram10_right.bind (run row36653Orientation.signs 2 0xa052a285)) = box36653_11_gram14_run0 := by decide +kernel

private theorem box36653_11_gram14_run : box36653_11_gram10_right.bind (run row36653Orientation.signs 2 0xa052a285) = box36653_11_gram14_run0 :=
  box36653_11_gram14_run0_eq

private def box36653_11_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram14_run0 0 0 0 5 (74612961007904) false).map Grid.toRows)
private def box36653_11_gram14_left : Option (Grid 11) := box36653_11_gram14_leftRows.map Grid.ofRows
private theorem box36653_11_gram14_left_eq : splitChild? row36653Orientation.signs box36653_11_gram14_run0 0 0 0 5 (74612961007904) false = box36653_11_gram14_left := by decide +kernel

private def box36653_11_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram14_run0 0 0 0 5 (74612961007904) true).map Grid.toRows)
private def box36653_11_gram14_right : Option (Grid 11) := box36653_11_gram14_rightRows.map Grid.ofRows
private theorem box36653_11_gram14_right_eq : splitChild? row36653Orientation.signs box36653_11_gram14_run0 0 0 0 5 (74612961007904) true = box36653_11_gram14_right := by decide +kernel

private def box36653_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram14_left.bind (run row36653Orientation.signs 5 0x80a5a08380a5a085a052))).map Grid.toRows)
private def box36653_11_gram15_run0 : Option (Grid 11) := box36653_11_gram15_run0Rows.map Grid.ofRows
private theorem box36653_11_gram15_run0_eq : (box36653_11_gram14_left.bind (run row36653Orientation.signs 5 0x80a5a08380a5a085a052)) = box36653_11_gram15_run0 := by decide +kernel

private theorem box36653_11_gram15_run : box36653_11_gram14_left.bind (run row36653Orientation.signs 5 0x80a5a08380a5a085a052) = box36653_11_gram15_run0 :=
  box36653_11_gram15_run0_eq

def box36653_11_gram15 : Tree 11 := .close 5 0x80a5a08380a5a085a052
private theorem box36653_11_gram15_checked : box36653_11_gram15.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram14_left = true :=
  Tree.checkToFrom_close_eq box36653_11_gram15_run (by decide +kernel)

private def box36653_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram14_right.bind (run row36653Orientation.signs 3 0x312032102150))).map Grid.toRows)
private def box36653_11_gram16_run0 : Option (Grid 11) := box36653_11_gram16_run0Rows.map Grid.ofRows
private theorem box36653_11_gram16_run0_eq : (box36653_11_gram14_right.bind (run row36653Orientation.signs 3 0x312032102150)) = box36653_11_gram16_run0 := by decide +kernel

private theorem box36653_11_gram16_run : box36653_11_gram14_right.bind (run row36653Orientation.signs 3 0x312032102150) = box36653_11_gram16_run0 :=
  box36653_11_gram16_run0_eq

private def box36653_11_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram16_run0 0 0 5 8 (-124518222493662) false).map Grid.toRows)
private def box36653_11_gram16_left : Option (Grid 11) := box36653_11_gram16_leftRows.map Grid.ofRows
private theorem box36653_11_gram16_left_eq : splitChild? row36653Orientation.signs box36653_11_gram16_run0 0 0 5 8 (-124518222493662) false = box36653_11_gram16_left := by decide +kernel

private def box36653_11_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram16_run0 0 0 5 8 (-124518222493662) true).map Grid.toRows)
private def box36653_11_gram16_right : Option (Grid 11) := box36653_11_gram16_rightRows.map Grid.ofRows
private theorem box36653_11_gram16_right_eq : splitChild? row36653Orientation.signs box36653_11_gram16_run0 0 0 5 8 (-124518222493662) true = box36653_11_gram16_right := by decide +kernel

private def box36653_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram16_left.bind (run row36653Orientation.signs 8 0x1053315232505320321053a8a362a680318080a5a685a285a08565828250))).map Grid.toRows)
private def box36653_11_gram17_run0 : Option (Grid 11) := box36653_11_gram17_run0Rows.map Grid.ofRows
private theorem box36653_11_gram17_run0_eq : (box36653_11_gram16_left.bind (run row36653Orientation.signs 8 0x1053315232505320321053a8a362a680318080a5a685a285a08565828250)) = box36653_11_gram17_run0 := by decide +kernel

private def box36653_11_gram17_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram17_run0.bind (run row36653Orientation.signs 7 0x1053315232505320321053a8a362))).map Grid.toRows)
private def box36653_11_gram17_run8 : Option (Grid 11) := box36653_11_gram17_run8Rows.map Grid.ofRows
private theorem box36653_11_gram17_run8_eq : (box36653_11_gram17_run0.bind (run row36653Orientation.signs 7 0x1053315232505320321053a8a362)) = box36653_11_gram17_run8 := by decide +kernel

private theorem box36653_11_gram17_run : box36653_11_gram16_left.bind (run row36653Orientation.signs 15 0x1053315232505320321053a8a362a680318080a5a685a285a08565828250) = box36653_11_gram17_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0x1053315232505320321053a8a362a680318080a5a685a285a08565828250 box36653_11_gram17_run0_eq (box36653_11_gram17_run8_eq)

def box36653_11_gram17 : Tree 11 := .close 15 0x1053315232505320321053a8a362a680318080a5a685a285a08565828250
private theorem box36653_11_gram17_checked : box36653_11_gram17.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram16_left = true :=
  Tree.checkToFrom_close_eq box36653_11_gram17_run (by decide +kernel)

private def box36653_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram16_right.bind (run row36653Orientation.signs 8 0x5320321053a8a36231525310321053a8a386a685a2856582318082508150))).map Grid.toRows)
private def box36653_11_gram18_run0 : Option (Grid 11) := box36653_11_gram18_run0Rows.map Grid.ofRows
private theorem box36653_11_gram18_run0_eq : (box36653_11_gram16_right.bind (run row36653Orientation.signs 8 0x5320321053a8a36231525310321053a8a386a685a2856582318082508150)) = box36653_11_gram18_run0 := by decide +kernel

private def box36653_11_gram18_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram18_run0.bind (run row36653Orientation.signs 7 0x5320321053a8a362315253103210))).map Grid.toRows)
private def box36653_11_gram18_run8 : Option (Grid 11) := box36653_11_gram18_run8Rows.map Grid.ofRows
private theorem box36653_11_gram18_run8_eq : (box36653_11_gram18_run0.bind (run row36653Orientation.signs 7 0x5320321053a8a362315253103210)) = box36653_11_gram18_run8 := by decide +kernel

private theorem box36653_11_gram18_run : box36653_11_gram16_right.bind (run row36653Orientation.signs 15 0x5320321053a8a36231525310321053a8a386a685a2856582318082508150) = box36653_11_gram18_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0x5320321053a8a36231525310321053a8a386a685a2856582318082508150 box36653_11_gram18_run0_eq (box36653_11_gram18_run8_eq)

def box36653_11_gram18 : Tree 11 := .close 15 0x5320321053a8a36231525310321053a8a386a685a2856582318082508150
private theorem box36653_11_gram18_checked : box36653_11_gram18.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram16_right = true :=
  Tree.checkToFrom_close_eq box36653_11_gram18_run (by decide +kernel)

def box36653_11_gram16 : Tree 11 := .split 3 0x312032102150 5 8 (-124518222493662) box36653_11_gram17 box36653_11_gram18
private theorem box36653_11_gram16_checked : box36653_11_gram16.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram14_right = true :=
  Tree.checkToFrom_split_eq box36653_11_gram16_run box36653_11_gram16_left_eq box36653_11_gram16_right_eq box36653_11_gram17_checked box36653_11_gram18_checked

def box36653_11_gram14 : Tree 11 := .split 2 0xa052a285 0 5 (74612961007904) box36653_11_gram15 box36653_11_gram16
private theorem box36653_11_gram14_checked : box36653_11_gram14.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram10_right = true :=
  Tree.checkToFrom_split_eq box36653_11_gram14_run box36653_11_gram14_left_eq box36653_11_gram14_right_eq box36653_11_gram15_checked box36653_11_gram16_checked

def box36653_11_gram10 : Tree 11 := .split 4 0x8210a08331808150 5 8 (-149470853236540) box36653_11_gram11 box36653_11_gram14
private theorem box36653_11_gram10_checked : box36653_11_gram10.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram9_left = true :=
  Tree.checkToFrom_split_eq box36653_11_gram10_run box36653_11_gram10_left_eq box36653_11_gram10_right_eq box36653_11_gram11_checked box36653_11_gram14_checked

private def box36653_11_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram9_right.bind (run row36653Orientation.signs 1 0xa083))).map Grid.toRows)
private def box36653_11_gram19_run0 : Option (Grid 11) := box36653_11_gram19_run0Rows.map Grid.ofRows
private theorem box36653_11_gram19_run0_eq : (box36653_11_gram9_right.bind (run row36653Orientation.signs 1 0xa083)) = box36653_11_gram19_run0 := by decide +kernel

private theorem box36653_11_gram19_run : box36653_11_gram9_right.bind (run row36653Orientation.signs 1 0xa083) = box36653_11_gram19_run0 :=
  box36653_11_gram19_run0_eq

private def box36653_11_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram19_run0 0 0 5 8 (-149470853236540) false).map Grid.toRows)
private def box36653_11_gram19_left : Option (Grid 11) := box36653_11_gram19_leftRows.map Grid.ofRows
private theorem box36653_11_gram19_left_eq : splitChild? row36653Orientation.signs box36653_11_gram19_run0 0 0 5 8 (-149470853236540) false = box36653_11_gram19_left := by decide +kernel

private def box36653_11_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram19_run0 0 0 5 8 (-149470853236540) true).map Grid.toRows)
private def box36653_11_gram19_right : Option (Grid 11) := box36653_11_gram19_rightRows.map Grid.ofRows
private theorem box36653_11_gram19_right_eq : splitChild? row36653Orientation.signs box36653_11_gram19_run0 0 0 5 8 (-149470853236540) true = box36653_11_gram19_right := by decide +kernel

private def box36653_11_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram19_left.bind (run row36653Orientation.signs 5 0xa285821065a854a88150))).map Grid.toRows)
private def box36653_11_gram20_run0 : Option (Grid 11) := box36653_11_gram20_run0Rows.map Grid.ofRows
private theorem box36653_11_gram20_run0_eq : (box36653_11_gram19_left.bind (run row36653Orientation.signs 5 0xa285821065a854a88150)) = box36653_11_gram20_run0 := by decide +kernel

private theorem box36653_11_gram20_run : box36653_11_gram19_left.bind (run row36653Orientation.signs 5 0xa285821065a854a88150) = box36653_11_gram20_run0 :=
  box36653_11_gram20_run0_eq

private def box36653_11_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram20_run0 0 0 0 5 (74612961007904) false).map Grid.toRows)
private def box36653_11_gram20_left : Option (Grid 11) := box36653_11_gram20_leftRows.map Grid.ofRows
private theorem box36653_11_gram20_left_eq : splitChild? row36653Orientation.signs box36653_11_gram20_run0 0 0 0 5 (74612961007904) false = box36653_11_gram20_left := by decide +kernel

private def box36653_11_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram20_run0 0 0 0 5 (74612961007904) true).map Grid.toRows)
private def box36653_11_gram20_right : Option (Grid 11) := box36653_11_gram20_rightRows.map Grid.ofRows
private theorem box36653_11_gram20_right_eq : splitChild? row36653Orientation.signs box36653_11_gram20_run0 0 0 0 5 (74612961007904) true = box36653_11_gram20_right := by decide +kernel

private def box36653_11_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram20_left.bind (run row36653Orientation.signs 8 0xa083a3424380421080a540a5a254a054a08354104210321080a540a5a0524051318081502150))).map Grid.toRows)
private def box36653_11_gram21_run0 : Option (Grid 11) := box36653_11_gram21_run0Rows.map Grid.ofRows
private theorem box36653_11_gram21_run0_eq : (box36653_11_gram20_left.bind (run row36653Orientation.signs 8 0xa083a3424380421080a540a5a254a054a08354104210321080a540a5a0524051318081502150)) = box36653_11_gram21_run0 := by decide +kernel

private def box36653_11_gram21_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram21_run0.bind (run row36653Orientation.signs 8 0xa083a3424380421080a540a5a254a054a08354104210))).map Grid.toRows)
private def box36653_11_gram21_run8 : Option (Grid 11) := box36653_11_gram21_run8Rows.map Grid.ofRows
private theorem box36653_11_gram21_run8_eq : (box36653_11_gram21_run0.bind (run row36653Orientation.signs 8 0xa083a3424380421080a540a5a254a054a08354104210)) = box36653_11_gram21_run8 := by decide +kernel

private def box36653_11_gram21_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram21_run8.bind (run row36653Orientation.signs 3 0xa083a3424380))).map Grid.toRows)
private def box36653_11_gram21_run16 : Option (Grid 11) := box36653_11_gram21_run16Rows.map Grid.ofRows
private theorem box36653_11_gram21_run16_eq : (box36653_11_gram21_run8.bind (run row36653Orientation.signs 3 0xa083a3424380)) = box36653_11_gram21_run16 := by decide +kernel

private theorem box36653_11_gram21_run : box36653_11_gram20_left.bind (run row36653Orientation.signs 19 0xa083a3424380421080a540a5a254a054a08354104210321080a540a5a0524051318081502150) = box36653_11_gram21_run16 :=
  run_from_eq row36653Orientation.signs 8 11 0xa083a3424380421080a540a5a254a054a08354104210321080a540a5a0524051318081502150 box36653_11_gram21_run0_eq (run_from_eq row36653Orientation.signs 8 3 0xa083a3424380421080a540a5a254a054a08354104210 box36653_11_gram21_run8_eq (box36653_11_gram21_run16_eq))

def box36653_11_gram21 : Tree 11 := .close 19 0xa083a3424380421080a540a5a254a054a08354104210321080a540a5a0524051318081502150
private theorem box36653_11_gram21_checked : box36653_11_gram21.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram20_left = true :=
  Tree.checkToFrom_close_eq box36653_11_gram21_run (by decide +kernel)

private def box36653_11_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram20_right.bind (run row36653Orientation.signs 6 0xa054a052a285821060522150))).map Grid.toRows)
private def box36653_11_gram22_run0 : Option (Grid 11) := box36653_11_gram22_run0Rows.map Grid.ofRows
private theorem box36653_11_gram22_run0_eq : (box36653_11_gram20_right.bind (run row36653Orientation.signs 6 0xa054a052a285821060522150)) = box36653_11_gram22_run0 := by decide +kernel

private theorem box36653_11_gram22_run : box36653_11_gram20_right.bind (run row36653Orientation.signs 6 0xa054a052a285821060522150) = box36653_11_gram22_run0 :=
  box36653_11_gram22_run0_eq

private def box36653_11_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram22_run0 0 0 0 8 (74612961007904) false).map Grid.toRows)
private def box36653_11_gram22_left : Option (Grid 11) := box36653_11_gram22_leftRows.map Grid.ofRows
private theorem box36653_11_gram22_left_eq : splitChild? row36653Orientation.signs box36653_11_gram22_run0 0 0 0 8 (74612961007904) false = box36653_11_gram22_left := by decide +kernel

private def box36653_11_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram22_run0 0 0 0 8 (74612961007904) true).map Grid.toRows)
private def box36653_11_gram22_right : Option (Grid 11) := box36653_11_gram22_rightRows.map Grid.ofRows
private theorem box36653_11_gram22_right_eq : splitChild? row36653Orientation.signs box36653_11_gram22_run0 0 0 0 8 (74612961007904) true = box36653_11_gram22_right := by decide +kernel

private def box36653_11_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram22_left.bind (run row36653Orientation.signs 8 0x80a5a063605265a0a680a380a685a085a083))).map Grid.toRows)
private def box36653_11_gram23_run0 : Option (Grid 11) := box36653_11_gram23_run0Rows.map Grid.ofRows
private theorem box36653_11_gram23_run0_eq : (box36653_11_gram22_left.bind (run row36653Orientation.signs 8 0x80a5a063605265a0a680a380a685a085a083)) = box36653_11_gram23_run0 := by decide +kernel

private def box36653_11_gram23_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram23_run0.bind (run row36653Orientation.signs 1 0x80a5))).map Grid.toRows)
private def box36653_11_gram23_run8 : Option (Grid 11) := box36653_11_gram23_run8Rows.map Grid.ofRows
private theorem box36653_11_gram23_run8_eq : (box36653_11_gram23_run0.bind (run row36653Orientation.signs 1 0x80a5)) = box36653_11_gram23_run8 := by decide +kernel

private theorem box36653_11_gram23_run : box36653_11_gram22_left.bind (run row36653Orientation.signs 9 0x80a5a063605265a0a680a380a685a085a083) = box36653_11_gram23_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x80a5a063605265a0a680a380a685a085a083 box36653_11_gram23_run0_eq (box36653_11_gram23_run8_eq)

def box36653_11_gram23 : Tree 11 := .close 9 0x80a5a063605265a0a680a380a685a085a083
private theorem box36653_11_gram23_checked : box36653_11_gram23.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram22_left = true :=
  Tree.checkToFrom_close_eq box36653_11_gram23_run (by decide +kernel)

private def box36653_11_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram22_right.bind (run row36653Orientation.signs 2 0x8210a083))).map Grid.toRows)
private def box36653_11_gram24_run0 : Option (Grid 11) := box36653_11_gram24_run0Rows.map Grid.ofRows
private theorem box36653_11_gram24_run0_eq : (box36653_11_gram22_right.bind (run row36653Orientation.signs 2 0x8210a083)) = box36653_11_gram24_run0 := by decide +kernel

private theorem box36653_11_gram24_run : box36653_11_gram22_right.bind (run row36653Orientation.signs 2 0x8210a083) = box36653_11_gram24_run0 :=
  box36653_11_gram24_run0_eq

private def box36653_11_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram24_run0 0 0 5 8 (-174423483979418) false).map Grid.toRows)
private def box36653_11_gram24_left : Option (Grid 11) := box36653_11_gram24_leftRows.map Grid.ofRows
private theorem box36653_11_gram24_left_eq : splitChild? row36653Orientation.signs box36653_11_gram24_run0 0 0 5 8 (-174423483979418) false = box36653_11_gram24_left := by decide +kernel

private def box36653_11_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram24_run0 0 0 5 8 (-174423483979418) true).map Grid.toRows)
private def box36653_11_gram24_right : Option (Grid 11) := box36653_11_gram24_rightRows.map Grid.ofRows
private theorem box36653_11_gram24_right_eq : splitChild? row36653Orientation.signs box36653_11_gram24_run0 0 0 5 8 (-174423483979418) true = box36653_11_gram24_right := by decide +kernel

private def box36653_11_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram24_left.bind (run row36653Orientation.signs 8 0xa85050a8a083a321a120a285a085a15431808150))).map Grid.toRows)
private def box36653_11_gram25_run0 : Option (Grid 11) := box36653_11_gram25_run0Rows.map Grid.ofRows
private theorem box36653_11_gram25_run0_eq : (box36653_11_gram24_left.bind (run row36653Orientation.signs 8 0xa85050a8a083a321a120a285a085a15431808150)) = box36653_11_gram25_run0 := by decide +kernel

private def box36653_11_gram25_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram25_run0.bind (run row36653Orientation.signs 2 0xa85050a8))).map Grid.toRows)
private def box36653_11_gram25_run8 : Option (Grid 11) := box36653_11_gram25_run8Rows.map Grid.ofRows
private theorem box36653_11_gram25_run8_eq : (box36653_11_gram25_run0.bind (run row36653Orientation.signs 2 0xa85050a8)) = box36653_11_gram25_run8 := by decide +kernel

private theorem box36653_11_gram25_run : box36653_11_gram24_left.bind (run row36653Orientation.signs 10 0xa85050a8a083a321a120a285a085a15431808150) = box36653_11_gram25_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0xa85050a8a083a321a120a285a085a15431808150 box36653_11_gram25_run0_eq (box36653_11_gram25_run8_eq)

def box36653_11_gram25 : Tree 11 := .close 10 0xa85050a8a083a321a120a285a085a15431808150
private theorem box36653_11_gram25_checked : box36653_11_gram25.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram24_left = true :=
  Tree.checkToFrom_close_eq box36653_11_gram25_run (by decide +kernel)

private def box36653_11_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram24_right.bind (run row36653Orientation.signs 3 0xa85050a8a085))).map Grid.toRows)
private def box36653_11_gram26_run0 : Option (Grid 11) := box36653_11_gram26_run0Rows.map Grid.ofRows
private theorem box36653_11_gram26_run0_eq : (box36653_11_gram24_right.bind (run row36653Orientation.signs 3 0xa85050a8a085)) = box36653_11_gram26_run0 := by decide +kernel

private theorem box36653_11_gram26_run : box36653_11_gram24_right.bind (run row36653Orientation.signs 3 0xa85050a8a085) = box36653_11_gram26_run0 :=
  box36653_11_gram26_run0_eq

def box36653_11_gram26 : Tree 11 := .close 3 0xa85050a8a085
private theorem box36653_11_gram26_checked : box36653_11_gram26.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram24_right = true :=
  Tree.checkToFrom_close_eq box36653_11_gram26_run (by decide +kernel)

def box36653_11_gram24 : Tree 11 := .split 2 0x8210a083 5 8 (-174423483979418) box36653_11_gram25 box36653_11_gram26
private theorem box36653_11_gram24_checked : box36653_11_gram24.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram22_right = true :=
  Tree.checkToFrom_split_eq box36653_11_gram24_run box36653_11_gram24_left_eq box36653_11_gram24_right_eq box36653_11_gram25_checked box36653_11_gram26_checked

def box36653_11_gram22 : Tree 11 := .split 6 0xa054a052a285821060522150 0 8 (74612961007904) box36653_11_gram23 box36653_11_gram24
private theorem box36653_11_gram22_checked : box36653_11_gram22.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram20_right = true :=
  Tree.checkToFrom_split_eq box36653_11_gram22_run box36653_11_gram22_left_eq box36653_11_gram22_right_eq box36653_11_gram23_checked box36653_11_gram24_checked

def box36653_11_gram20 : Tree 11 := .split 5 0xa285821065a854a88150 0 5 (74612961007904) box36653_11_gram21 box36653_11_gram22
private theorem box36653_11_gram20_checked : box36653_11_gram20.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram19_left = true :=
  Tree.checkToFrom_split_eq box36653_11_gram20_run box36653_11_gram20_left_eq box36653_11_gram20_right_eq box36653_11_gram21_checked box36653_11_gram22_checked

private theorem box36653_11_gram27_run : box36653_11_gram19_right.bind (run row36653Orientation.signs 0 0x0) = box36653_11_gram19_right :=
  run_from_zero row36653Orientation.signs 0 box36653_11_gram19_right

private def box36653_11_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram19_right 0 0 0 5 (74612961007904) false).map Grid.toRows)
private def box36653_11_gram27_left : Option (Grid 11) := box36653_11_gram27_leftRows.map Grid.ofRows
private theorem box36653_11_gram27_left_eq : splitChild? row36653Orientation.signs box36653_11_gram19_right 0 0 0 5 (74612961007904) false = box36653_11_gram27_left := by decide +kernel

private def box36653_11_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram19_right 0 0 0 5 (74612961007904) true).map Grid.toRows)
private def box36653_11_gram27_right : Option (Grid 11) := box36653_11_gram27_rightRows.map Grid.ofRows
private theorem box36653_11_gram27_right_eq : splitChild? row36653Orientation.signs box36653_11_gram19_right 0 0 0 5 (74612961007904) true = box36653_11_gram27_right := by decide +kernel

private def box36653_11_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram27_left.bind (run row36653Orientation.signs 3 0xa052a2858210))).map Grid.toRows)
private def box36653_11_gram28_run0 : Option (Grid 11) := box36653_11_gram28_run0Rows.map Grid.ofRows
private theorem box36653_11_gram28_run0_eq : (box36653_11_gram27_left.bind (run row36653Orientation.signs 3 0xa052a2858210)) = box36653_11_gram28_run0 := by decide +kernel

private theorem box36653_11_gram28_run : box36653_11_gram27_left.bind (run row36653Orientation.signs 3 0xa052a2858210) = box36653_11_gram28_run0 :=
  box36653_11_gram28_run0_eq

private def box36653_11_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram28_run0 0 0 0 8 (74612961007904) false).map Grid.toRows)
private def box36653_11_gram28_left : Option (Grid 11) := box36653_11_gram28_leftRows.map Grid.ofRows
private theorem box36653_11_gram28_left_eq : splitChild? row36653Orientation.signs box36653_11_gram28_run0 0 0 0 8 (74612961007904) false = box36653_11_gram28_left := by decide +kernel

private def box36653_11_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram28_run0 0 0 0 8 (74612961007904) true).map Grid.toRows)
private def box36653_11_gram28_right : Option (Grid 11) := box36653_11_gram28_rightRows.map Grid.ofRows
private theorem box36653_11_gram28_right_eq : splitChild? row36653Orientation.signs box36653_11_gram28_run0 0 0 0 8 (74612961007904) true = box36653_11_gram28_right := by decide +kernel

private def box36653_11_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram28_left.bind (run row36653Orientation.signs 3 0xa085a08385a0))).map Grid.toRows)
private def box36653_11_gram29_run0 : Option (Grid 11) := box36653_11_gram29_run0Rows.map Grid.ofRows
private theorem box36653_11_gram29_run0_eq : (box36653_11_gram28_left.bind (run row36653Orientation.signs 3 0xa085a08385a0)) = box36653_11_gram29_run0 := by decide +kernel

private theorem box36653_11_gram29_run : box36653_11_gram28_left.bind (run row36653Orientation.signs 3 0xa085a08385a0) = box36653_11_gram29_run0 :=
  box36653_11_gram29_run0_eq

def box36653_11_gram29 : Tree 11 := .close 3 0xa085a08385a0
private theorem box36653_11_gram29_checked : box36653_11_gram29.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram28_left = true :=
  Tree.checkToFrom_close_eq box36653_11_gram29_run (by decide +kernel)

private def box36653_11_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram28_right.bind (run row36653Orientation.signs 6 0x80a5a085a052a28582108150))).map Grid.toRows)
private def box36653_11_gram30_run0 : Option (Grid 11) := box36653_11_gram30_run0Rows.map Grid.ofRows
private theorem box36653_11_gram30_run0_eq : (box36653_11_gram28_right.bind (run row36653Orientation.signs 6 0x80a5a085a052a28582108150)) = box36653_11_gram30_run0 := by decide +kernel

private theorem box36653_11_gram30_run : box36653_11_gram28_right.bind (run row36653Orientation.signs 6 0x80a5a085a052a28582108150) = box36653_11_gram30_run0 :=
  box36653_11_gram30_run0_eq

def box36653_11_gram30 : Tree 11 := .close 6 0x80a5a085a052a28582108150
private theorem box36653_11_gram30_checked : box36653_11_gram30.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram28_right = true :=
  Tree.checkToFrom_close_eq box36653_11_gram30_run (by decide +kernel)

def box36653_11_gram28 : Tree 11 := .split 3 0xa052a2858210 0 8 (74612961007904) box36653_11_gram29 box36653_11_gram30
private theorem box36653_11_gram28_checked : box36653_11_gram28.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram27_left = true :=
  Tree.checkToFrom_split_eq box36653_11_gram28_run box36653_11_gram28_left_eq box36653_11_gram28_right_eq box36653_11_gram29_checked box36653_11_gram30_checked

private theorem box36653_11_gram31_run : box36653_11_gram27_right.bind (run row36653Orientation.signs 0 0x0) = box36653_11_gram27_right :=
  run_from_zero row36653Orientation.signs 0 box36653_11_gram27_right

private def box36653_11_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram27_right 0 0 0 8 (74612961007904) false).map Grid.toRows)
private def box36653_11_gram31_left : Option (Grid 11) := box36653_11_gram31_leftRows.map Grid.ofRows
private theorem box36653_11_gram31_left_eq : splitChild? row36653Orientation.signs box36653_11_gram27_right 0 0 0 8 (74612961007904) false = box36653_11_gram31_left := by decide +kernel

private def box36653_11_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram27_right 0 0 0 8 (74612961007904) true).map Grid.toRows)
private def box36653_11_gram31_right : Option (Grid 11) := box36653_11_gram31_rightRows.map Grid.ofRows
private theorem box36653_11_gram31_right_eq : splitChild? row36653Orientation.signs box36653_11_gram27_right 0 0 0 8 (74612961007904) true = box36653_11_gram31_right := by decide +kernel

private def box36653_11_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram31_left.bind (run row36653Orientation.signs 4 0xa052a2858210a083))).map Grid.toRows)
private def box36653_11_gram32_run0 : Option (Grid 11) := box36653_11_gram32_run0Rows.map Grid.ofRows
private theorem box36653_11_gram32_run0_eq : (box36653_11_gram31_left.bind (run row36653Orientation.signs 4 0xa052a2858210a083)) = box36653_11_gram32_run0 := by decide +kernel

private theorem box36653_11_gram32_run : box36653_11_gram31_left.bind (run row36653Orientation.signs 4 0xa052a2858210a083) = box36653_11_gram32_run0 :=
  box36653_11_gram32_run0_eq

private def box36653_11_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram32_run0 0 0 5 8 (-124518222493662) false).map Grid.toRows)
private def box36653_11_gram32_left : Option (Grid 11) := box36653_11_gram32_leftRows.map Grid.ofRows
private theorem box36653_11_gram32_left_eq : splitChild? row36653Orientation.signs box36653_11_gram32_run0 0 0 5 8 (-124518222493662) false = box36653_11_gram32_left := by decide +kernel

private def box36653_11_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram32_run0 0 0 5 8 (-124518222493662) true).map Grid.toRows)
private def box36653_11_gram32_right : Option (Grid 11) := box36653_11_gram32_rightRows.map Grid.ofRows
private theorem box36653_11_gram32_right_eq : splitChild? row36653Orientation.signs box36653_11_gram32_run0 0 0 5 8 (-124518222493662) true = box36653_11_gram32_right := by decide +kernel

private def box36653_11_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram32_left.bind (run row36653Orientation.signs 2 0x80a5a085))).map Grid.toRows)
private def box36653_11_gram33_run0 : Option (Grid 11) := box36653_11_gram33_run0Rows.map Grid.ofRows
private theorem box36653_11_gram33_run0_eq : (box36653_11_gram32_left.bind (run row36653Orientation.signs 2 0x80a5a085)) = box36653_11_gram33_run0 := by decide +kernel

private theorem box36653_11_gram33_run : box36653_11_gram32_left.bind (run row36653Orientation.signs 2 0x80a5a085) = box36653_11_gram33_run0 :=
  box36653_11_gram33_run0_eq

def box36653_11_gram33 : Tree 11 := .close 2 0x80a5a085
private theorem box36653_11_gram33_checked : box36653_11_gram33.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram32_left = true :=
  Tree.checkToFrom_close_eq box36653_11_gram33_run (by decide +kernel)

private def box36653_11_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram32_right.bind (run row36653Orientation.signs 2 0x80a5a085))).map Grid.toRows)
private def box36653_11_gram34_run0 : Option (Grid 11) := box36653_11_gram34_run0Rows.map Grid.ofRows
private theorem box36653_11_gram34_run0_eq : (box36653_11_gram32_right.bind (run row36653Orientation.signs 2 0x80a5a085)) = box36653_11_gram34_run0 := by decide +kernel

private theorem box36653_11_gram34_run : box36653_11_gram32_right.bind (run row36653Orientation.signs 2 0x80a5a085) = box36653_11_gram34_run0 :=
  box36653_11_gram34_run0_eq

def box36653_11_gram34 : Tree 11 := .close 2 0x80a5a085
private theorem box36653_11_gram34_checked : box36653_11_gram34.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram32_right = true :=
  Tree.checkToFrom_close_eq box36653_11_gram34_run (by decide +kernel)

def box36653_11_gram32 : Tree 11 := .split 4 0xa052a2858210a083 5 8 (-124518222493662) box36653_11_gram33 box36653_11_gram34
private theorem box36653_11_gram32_checked : box36653_11_gram32.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram31_left = true :=
  Tree.checkToFrom_split_eq box36653_11_gram32_run box36653_11_gram32_left_eq box36653_11_gram32_right_eq box36653_11_gram33_checked box36653_11_gram34_checked

private def box36653_11_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram31_right.bind (run row36653Orientation.signs 3 0xa052a2858210))).map Grid.toRows)
private def box36653_11_gram35_run0 : Option (Grid 11) := box36653_11_gram35_run0Rows.map Grid.ofRows
private theorem box36653_11_gram35_run0_eq : (box36653_11_gram31_right.bind (run row36653Orientation.signs 3 0xa052a2858210)) = box36653_11_gram35_run0 := by decide +kernel

private theorem box36653_11_gram35_run : box36653_11_gram31_right.bind (run row36653Orientation.signs 3 0xa052a2858210) = box36653_11_gram35_run0 :=
  box36653_11_gram35_run0_eq

private def box36653_11_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram35_run0 0 0 5 8 (-124518222493662) false).map Grid.toRows)
private def box36653_11_gram35_left : Option (Grid 11) := box36653_11_gram35_leftRows.map Grid.ofRows
private theorem box36653_11_gram35_left_eq : splitChild? row36653Orientation.signs box36653_11_gram35_run0 0 0 5 8 (-124518222493662) false = box36653_11_gram35_left := by decide +kernel

private def box36653_11_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram35_run0 0 0 5 8 (-124518222493662) true).map Grid.toRows)
private def box36653_11_gram35_right : Option (Grid 11) := box36653_11_gram35_rightRows.map Grid.ofRows
private theorem box36653_11_gram35_right_eq : splitChild? row36653Orientation.signs box36653_11_gram35_run0 0 0 5 8 (-124518222493662) true = box36653_11_gram35_right := by decide +kernel

private def box36653_11_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram35_left.bind (run row36653Orientation.signs 2 0x80a5a085))).map Grid.toRows)
private def box36653_11_gram36_run0 : Option (Grid 11) := box36653_11_gram36_run0Rows.map Grid.ofRows
private theorem box36653_11_gram36_run0_eq : (box36653_11_gram35_left.bind (run row36653Orientation.signs 2 0x80a5a085)) = box36653_11_gram36_run0 := by decide +kernel

private theorem box36653_11_gram36_run : box36653_11_gram35_left.bind (run row36653Orientation.signs 2 0x80a5a085) = box36653_11_gram36_run0 :=
  box36653_11_gram36_run0_eq

def box36653_11_gram36 : Tree 11 := .close 2 0x80a5a085
private theorem box36653_11_gram36_checked : box36653_11_gram36.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram35_left = true :=
  Tree.checkToFrom_close_eq box36653_11_gram36_run (by decide +kernel)

private def box36653_11_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram35_right.bind (run row36653Orientation.signs 2 0x80a5a085))).map Grid.toRows)
private def box36653_11_gram37_run0 : Option (Grid 11) := box36653_11_gram37_run0Rows.map Grid.ofRows
private theorem box36653_11_gram37_run0_eq : (box36653_11_gram35_right.bind (run row36653Orientation.signs 2 0x80a5a085)) = box36653_11_gram37_run0 := by decide +kernel

private theorem box36653_11_gram37_run : box36653_11_gram35_right.bind (run row36653Orientation.signs 2 0x80a5a085) = box36653_11_gram37_run0 :=
  box36653_11_gram37_run0_eq

def box36653_11_gram37 : Tree 11 := .close 2 0x80a5a085
private theorem box36653_11_gram37_checked : box36653_11_gram37.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram35_right = true :=
  Tree.checkToFrom_close_eq box36653_11_gram37_run (by decide +kernel)

def box36653_11_gram35 : Tree 11 := .split 3 0xa052a2858210 5 8 (-124518222493662) box36653_11_gram36 box36653_11_gram37
private theorem box36653_11_gram35_checked : box36653_11_gram35.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram31_right = true :=
  Tree.checkToFrom_split_eq box36653_11_gram35_run box36653_11_gram35_left_eq box36653_11_gram35_right_eq box36653_11_gram36_checked box36653_11_gram37_checked

def box36653_11_gram31 : Tree 11 := .split 0 0x0 0 8 (74612961007904) box36653_11_gram32 box36653_11_gram35
private theorem box36653_11_gram31_checked : box36653_11_gram31.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram27_right = true :=
  Tree.checkToFrom_split_eq box36653_11_gram31_run box36653_11_gram31_left_eq box36653_11_gram31_right_eq box36653_11_gram32_checked box36653_11_gram35_checked

def box36653_11_gram27 : Tree 11 := .split 0 0x0 0 5 (74612961007904) box36653_11_gram28 box36653_11_gram31
private theorem box36653_11_gram27_checked : box36653_11_gram27.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram19_right = true :=
  Tree.checkToFrom_split_eq box36653_11_gram27_run box36653_11_gram27_left_eq box36653_11_gram27_right_eq box36653_11_gram28_checked box36653_11_gram31_checked

def box36653_11_gram19 : Tree 11 := .split 1 0xa083 5 8 (-149470853236540) box36653_11_gram20 box36653_11_gram27
private theorem box36653_11_gram19_checked : box36653_11_gram19.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram9_right = true :=
  Tree.checkToFrom_split_eq box36653_11_gram19_run box36653_11_gram19_left_eq box36653_11_gram19_right_eq box36653_11_gram20_checked box36653_11_gram27_checked

def box36653_11_gram9 : Tree 11 := .split 1 0x2150 0 8 (49660330265026) box36653_11_gram10 box36653_11_gram19
private theorem box36653_11_gram9_checked : box36653_11_gram9.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram3_right = true :=
  Tree.checkToFrom_split_eq box36653_11_gram9_run box36653_11_gram9_left_eq box36653_11_gram9_right_eq box36653_11_gram10_checked box36653_11_gram19_checked

def box36653_11_gram3 : Tree 11 := .split 0 0x0 0 5 (49660330265026) box36653_11_gram4 box36653_11_gram9
private theorem box36653_11_gram3_checked : box36653_11_gram3.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram2_left = true :=
  Tree.checkToFrom_split_eq box36653_11_gram3_run box36653_11_gram3_left_eq box36653_11_gram3_right_eq box36653_11_gram4_checked box36653_11_gram9_checked

private theorem box36653_11_gram38_run : box36653_11_gram2_right.bind (run row36653Orientation.signs 0 0x0) = box36653_11_gram2_right :=
  run_from_zero row36653Orientation.signs 0 box36653_11_gram2_right

private def box36653_11_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram2_right 0 0 0 5 (49660330265026) false).map Grid.toRows)
private def box36653_11_gram38_left : Option (Grid 11) := box36653_11_gram38_leftRows.map Grid.ofRows
private theorem box36653_11_gram38_left_eq : splitChild? row36653Orientation.signs box36653_11_gram2_right 0 0 0 5 (49660330265026) false = box36653_11_gram38_left := by decide +kernel

private def box36653_11_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram2_right 0 0 0 5 (49660330265026) true).map Grid.toRows)
private def box36653_11_gram38_right : Option (Grid 11) := box36653_11_gram38_rightRows.map Grid.ofRows
private theorem box36653_11_gram38_right_eq : splitChild? row36653Orientation.signs box36653_11_gram2_right 0 0 0 5 (49660330265026) true = box36653_11_gram38_right := by decide +kernel

private def box36653_11_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram38_left.bind (run row36653Orientation.signs 5 0x50212150312050212150))).map Grid.toRows)
private def box36653_11_gram39_run0 : Option (Grid 11) := box36653_11_gram39_run0Rows.map Grid.ofRows
private theorem box36653_11_gram39_run0_eq : (box36653_11_gram38_left.bind (run row36653Orientation.signs 5 0x50212150312050212150)) = box36653_11_gram39_run0 := by decide +kernel

private theorem box36653_11_gram39_run : box36653_11_gram38_left.bind (run row36653Orientation.signs 5 0x50212150312050212150) = box36653_11_gram39_run0 :=
  box36653_11_gram39_run0_eq

private def box36653_11_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram39_run0 0 0 0 8 (49660330265026) false).map Grid.toRows)
private def box36653_11_gram39_left : Option (Grid 11) := box36653_11_gram39_leftRows.map Grid.ofRows
private theorem box36653_11_gram39_left_eq : splitChild? row36653Orientation.signs box36653_11_gram39_run0 0 0 0 8 (49660330265026) false = box36653_11_gram39_left := by decide +kernel

private def box36653_11_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram39_run0 0 0 0 8 (49660330265026) true).map Grid.toRows)
private def box36653_11_gram39_right : Option (Grid 11) := box36653_11_gram39_rightRows.map Grid.ofRows
private theorem box36653_11_gram39_right_eq : splitChild? row36653Orientation.signs box36653_11_gram39_run0 0 0 0 8 (49660330265026) true = box36653_11_gram39_right := by decide +kernel

private def box36653_11_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram39_left.bind (run row36653Orientation.signs 8 0x21a5a183a34242515480315053a8a285a3428532408142515480823081305320312032104081318081508130312032105021318081502150))).map Grid.toRows)
private def box36653_11_gram40_run0 : Option (Grid 11) := box36653_11_gram40_run0Rows.map Grid.ofRows
private theorem box36653_11_gram40_run0_eq : (box36653_11_gram39_left.bind (run row36653Orientation.signs 8 0x21a5a183a34242515480315053a8a285a3428532408142515480823081305320312032104081318081508130312032105021318081502150)) = box36653_11_gram40_run0 := by decide +kernel

private def box36653_11_gram40_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram40_run0.bind (run row36653Orientation.signs 8 0x21a5a183a34242515480315053a8a285a34285324081425154808230813053203120321040813180))).map Grid.toRows)
private def box36653_11_gram40_run8 : Option (Grid 11) := box36653_11_gram40_run8Rows.map Grid.ofRows
private theorem box36653_11_gram40_run8_eq : (box36653_11_gram40_run0.bind (run row36653Orientation.signs 8 0x21a5a183a34242515480315053a8a285a34285324081425154808230813053203120321040813180)) = box36653_11_gram40_run8 := by decide +kernel

private def box36653_11_gram40_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram40_run8.bind (run row36653Orientation.signs 8 0x21a5a183a34242515480315053a8a285a342853240814251))).map Grid.toRows)
private def box36653_11_gram40_run16 : Option (Grid 11) := box36653_11_gram40_run16Rows.map Grid.ofRows
private theorem box36653_11_gram40_run16_eq : (box36653_11_gram40_run8.bind (run row36653Orientation.signs 8 0x21a5a183a34242515480315053a8a285a342853240814251)) = box36653_11_gram40_run16 := by decide +kernel

private def box36653_11_gram40_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram40_run16.bind (run row36653Orientation.signs 4 0x21a5a183a3424251))).map Grid.toRows)
private def box36653_11_gram40_run24 : Option (Grid 11) := box36653_11_gram40_run24Rows.map Grid.ofRows
private theorem box36653_11_gram40_run24_eq : (box36653_11_gram40_run16.bind (run row36653Orientation.signs 4 0x21a5a183a3424251)) = box36653_11_gram40_run24 := by decide +kernel

private theorem box36653_11_gram40_run : box36653_11_gram39_left.bind (run row36653Orientation.signs 28 0x21a5a183a34242515480315053a8a285a3428532408142515480823081305320312032104081318081508130312032105021318081502150) = box36653_11_gram40_run24 :=
  run_from_eq row36653Orientation.signs 8 20 0x21a5a183a34242515480315053a8a285a3428532408142515480823081305320312032104081318081508130312032105021318081502150 box36653_11_gram40_run0_eq (run_from_eq row36653Orientation.signs 8 12 0x21a5a183a34242515480315053a8a285a34285324081425154808230813053203120321040813180 box36653_11_gram40_run8_eq (run_from_eq row36653Orientation.signs 8 4 0x21a5a183a34242515480315053a8a285a342853240814251 box36653_11_gram40_run16_eq (box36653_11_gram40_run24_eq)))

def box36653_11_gram40 : Tree 11 := .close 28 0x21a5a183a34242515480315053a8a285a3428532408142515480823081305320312032104081318081508130312032105021318081502150
private theorem box36653_11_gram40_checked : box36653_11_gram40.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram39_left = true :=
  Tree.checkToFrom_close_eq box36653_11_gram40_run (by decide +kernel)

private def box36653_11_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram39_right.bind (run row36653Orientation.signs 3 0x531031808150))).map Grid.toRows)
private def box36653_11_gram41_run0 : Option (Grid 11) := box36653_11_gram41_run0Rows.map Grid.ofRows
private theorem box36653_11_gram41_run0_eq : (box36653_11_gram39_right.bind (run row36653Orientation.signs 3 0x531031808150)) = box36653_11_gram41_run0 := by decide +kernel

private theorem box36653_11_gram41_run : box36653_11_gram39_right.bind (run row36653Orientation.signs 3 0x531031808150) = box36653_11_gram41_run0 :=
  box36653_11_gram41_run0_eq

private def box36653_11_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram41_run0 0 0 5 8 (-49660330265027) false).map Grid.toRows)
private def box36653_11_gram41_left : Option (Grid 11) := box36653_11_gram41_leftRows.map Grid.ofRows
private theorem box36653_11_gram41_left_eq : splitChild? row36653Orientation.signs box36653_11_gram41_run0 0 0 5 8 (-49660330265027) false = box36653_11_gram41_left := by decide +kernel

private def box36653_11_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram41_run0 0 0 5 8 (-49660330265027) true).map Grid.toRows)
private def box36653_11_gram41_right : Option (Grid 11) := box36653_11_gram41_rightRows.map Grid.ofRows
private theorem box36653_11_gram41_right_eq : splitChild? row36653Orientation.signs box36653_11_gram41_run0 0 0 5 8 (-49660330265027) true = box36653_11_gram41_right := by decide +kernel

private def box36653_11_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram41_left.bind (run row36653Orientation.signs 8 0xa085a0838053a052853053a8a28553808250))).map Grid.toRows)
private def box36653_11_gram42_run0 : Option (Grid 11) := box36653_11_gram42_run0Rows.map Grid.ofRows
private theorem box36653_11_gram42_run0_eq : (box36653_11_gram41_left.bind (run row36653Orientation.signs 8 0xa085a0838053a052853053a8a28553808250)) = box36653_11_gram42_run0 := by decide +kernel

private def box36653_11_gram42_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram42_run0.bind (run row36653Orientation.signs 1 0xa085))).map Grid.toRows)
private def box36653_11_gram42_run8 : Option (Grid 11) := box36653_11_gram42_run8Rows.map Grid.ofRows
private theorem box36653_11_gram42_run8_eq : (box36653_11_gram42_run0.bind (run row36653Orientation.signs 1 0xa085)) = box36653_11_gram42_run8 := by decide +kernel

private theorem box36653_11_gram42_run : box36653_11_gram41_left.bind (run row36653Orientation.signs 9 0xa085a0838053a052853053a8a28553808250) = box36653_11_gram42_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0xa085a0838053a052853053a8a28553808250 box36653_11_gram42_run0_eq (box36653_11_gram42_run8_eq)

def box36653_11_gram42 : Tree 11 := .close 9 0xa085a0838053a052853053a8a28553808250
private theorem box36653_11_gram42_checked : box36653_11_gram42.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram41_left = true :=
  Tree.checkToFrom_close_eq box36653_11_gram42_run (by decide +kernel)

private def box36653_11_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram41_right.bind (run row36653Orientation.signs 8 0xa054a083a342a0424251a051405154803210a285408131808150))).map Grid.toRows)
private def box36653_11_gram43_run0 : Option (Grid 11) := box36653_11_gram43_run0Rows.map Grid.ofRows
private theorem box36653_11_gram43_run0_eq : (box36653_11_gram41_right.bind (run row36653Orientation.signs 8 0xa054a083a342a0424251a051405154803210a285408131808150)) = box36653_11_gram43_run0 := by decide +kernel

private def box36653_11_gram43_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram43_run0.bind (run row36653Orientation.signs 5 0xa054a083a342a0424251))).map Grid.toRows)
private def box36653_11_gram43_run8 : Option (Grid 11) := box36653_11_gram43_run8Rows.map Grid.ofRows
private theorem box36653_11_gram43_run8_eq : (box36653_11_gram43_run0.bind (run row36653Orientation.signs 5 0xa054a083a342a0424251)) = box36653_11_gram43_run8 := by decide +kernel

private theorem box36653_11_gram43_run : box36653_11_gram41_right.bind (run row36653Orientation.signs 13 0xa054a083a342a0424251a051405154803210a285408131808150) = box36653_11_gram43_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0xa054a083a342a0424251a051405154803210a285408131808150 box36653_11_gram43_run0_eq (box36653_11_gram43_run8_eq)

def box36653_11_gram43 : Tree 11 := .close 13 0xa054a083a342a0424251a051405154803210a285408131808150
private theorem box36653_11_gram43_checked : box36653_11_gram43.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram41_right = true :=
  Tree.checkToFrom_close_eq box36653_11_gram43_run (by decide +kernel)

def box36653_11_gram41 : Tree 11 := .split 3 0x531031808150 5 8 (-49660330265027) box36653_11_gram42 box36653_11_gram43
private theorem box36653_11_gram41_checked : box36653_11_gram41.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram39_right = true :=
  Tree.checkToFrom_split_eq box36653_11_gram41_run box36653_11_gram41_left_eq box36653_11_gram41_right_eq box36653_11_gram42_checked box36653_11_gram43_checked

def box36653_11_gram39 : Tree 11 := .split 5 0x50212150312050212150 0 8 (49660330265026) box36653_11_gram40 box36653_11_gram41
private theorem box36653_11_gram39_checked : box36653_11_gram39.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram38_left = true :=
  Tree.checkToFrom_split_eq box36653_11_gram39_run box36653_11_gram39_left_eq box36653_11_gram39_right_eq box36653_11_gram40_checked box36653_11_gram41_checked

private def box36653_11_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram38_right.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_11_gram44_run0 : Option (Grid 11) := box36653_11_gram44_run0Rows.map Grid.ofRows
private theorem box36653_11_gram44_run0_eq : (box36653_11_gram38_right.bind (run row36653Orientation.signs 1 0x2150)) = box36653_11_gram44_run0 := by decide +kernel

private theorem box36653_11_gram44_run : box36653_11_gram38_right.bind (run row36653Orientation.signs 1 0x2150) = box36653_11_gram44_run0 :=
  box36653_11_gram44_run0_eq

private def box36653_11_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram44_run0 0 0 0 8 (49660330265026) false).map Grid.toRows)
private def box36653_11_gram44_left : Option (Grid 11) := box36653_11_gram44_leftRows.map Grid.ofRows
private theorem box36653_11_gram44_left_eq : splitChild? row36653Orientation.signs box36653_11_gram44_run0 0 0 0 8 (49660330265026) false = box36653_11_gram44_left := by decide +kernel

private def box36653_11_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram44_run0 0 0 0 8 (49660330265026) true).map Grid.toRows)
private def box36653_11_gram44_right : Option (Grid 11) := box36653_11_gram44_rightRows.map Grid.ofRows
private theorem box36653_11_gram44_right_eq : splitChild? row36653Orientation.signs box36653_11_gram44_run0 0 0 0 8 (49660330265026) true = box36653_11_gram44_right := by decide +kernel

private def box36653_11_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram44_left.bind (run row36653Orientation.signs 1 0xa083))).map Grid.toRows)
private def box36653_11_gram45_run0 : Option (Grid 11) := box36653_11_gram45_run0Rows.map Grid.ofRows
private theorem box36653_11_gram45_run0_eq : (box36653_11_gram44_left.bind (run row36653Orientation.signs 1 0xa083)) = box36653_11_gram45_run0 := by decide +kernel

private theorem box36653_11_gram45_run : box36653_11_gram44_left.bind (run row36653Orientation.signs 1 0xa083) = box36653_11_gram45_run0 :=
  box36653_11_gram45_run0_eq

private def box36653_11_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram45_run0 0 0 5 8 (-49660330265027) false).map Grid.toRows)
private def box36653_11_gram45_left : Option (Grid 11) := box36653_11_gram45_leftRows.map Grid.ofRows
private theorem box36653_11_gram45_left_eq : splitChild? row36653Orientation.signs box36653_11_gram45_run0 0 0 5 8 (-49660330265027) false = box36653_11_gram45_left := by decide +kernel

private def box36653_11_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram45_run0 0 0 5 8 (-49660330265027) true).map Grid.toRows)
private def box36653_11_gram45_right : Option (Grid 11) := box36653_11_gram45_rightRows.map Grid.ofRows
private theorem box36653_11_gram45_right_eq : splitChild? row36653Orientation.signs box36653_11_gram45_run0 0 0 5 8 (-49660330265027) true = box36653_11_gram45_right := by decide +kernel

private def box36653_11_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram45_left.bind (run row36653Orientation.signs 2 0xa2858250))).map Grid.toRows)
private def box36653_11_gram46_run0 : Option (Grid 11) := box36653_11_gram46_run0Rows.map Grid.ofRows
private theorem box36653_11_gram46_run0_eq : (box36653_11_gram45_left.bind (run row36653Orientation.signs 2 0xa2858250)) = box36653_11_gram46_run0 := by decide +kernel

private theorem box36653_11_gram46_run : box36653_11_gram45_left.bind (run row36653Orientation.signs 2 0xa2858250) = box36653_11_gram46_run0 :=
  box36653_11_gram46_run0_eq

private def box36653_11_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram46_run0 0 0 0 5 (74612961007904) false).map Grid.toRows)
private def box36653_11_gram46_left : Option (Grid 11) := box36653_11_gram46_leftRows.map Grid.ofRows
private theorem box36653_11_gram46_left_eq : splitChild? row36653Orientation.signs box36653_11_gram46_run0 0 0 0 5 (74612961007904) false = box36653_11_gram46_left := by decide +kernel

private def box36653_11_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram46_run0 0 0 0 5 (74612961007904) true).map Grid.toRows)
private def box36653_11_gram46_right : Option (Grid 11) := box36653_11_gram46_rightRows.map Grid.ofRows
private theorem box36653_11_gram46_right_eq : splitChild? row36653Orientation.signs box36653_11_gram46_run0 0 0 0 5 (74612961007904) true = box36653_11_gram46_right := by decide +kernel

private def box36653_11_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram46_left.bind (run row36653Orientation.signs 8 0x5031315053203120321053a8a3803120a085a052318081502150))).map Grid.toRows)
private def box36653_11_gram47_run0 : Option (Grid 11) := box36653_11_gram47_run0Rows.map Grid.ofRows
private theorem box36653_11_gram47_run0_eq : (box36653_11_gram46_left.bind (run row36653Orientation.signs 8 0x5031315053203120321053a8a3803120a085a052318081502150)) = box36653_11_gram47_run0 := by decide +kernel

private def box36653_11_gram47_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram47_run0.bind (run row36653Orientation.signs 5 0x50313150532031203210))).map Grid.toRows)
private def box36653_11_gram47_run8 : Option (Grid 11) := box36653_11_gram47_run8Rows.map Grid.ofRows
private theorem box36653_11_gram47_run8_eq : (box36653_11_gram47_run0.bind (run row36653Orientation.signs 5 0x50313150532031203210)) = box36653_11_gram47_run8 := by decide +kernel

private theorem box36653_11_gram47_run : box36653_11_gram46_left.bind (run row36653Orientation.signs 13 0x5031315053203120321053a8a3803120a085a052318081502150) = box36653_11_gram47_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0x5031315053203120321053a8a3803120a085a052318081502150 box36653_11_gram47_run0_eq (box36653_11_gram47_run8_eq)

def box36653_11_gram47 : Tree 11 := .close 13 0x5031315053203120321053a8a3803120a085a052318081502150
private theorem box36653_11_gram47_checked : box36653_11_gram47.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram46_left = true :=
  Tree.checkToFrom_close_eq box36653_11_gram47_run (by decide +kernel)

private def box36653_11_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram46_right.bind (run row36653Orientation.signs 8 0x5320321053a8a352315053a8a380532031203210a285a085a0523180825081502150))).map Grid.toRows)
private def box36653_11_gram48_run0 : Option (Grid 11) := box36653_11_gram48_run0Rows.map Grid.ofRows
private theorem box36653_11_gram48_run0_eq : (box36653_11_gram46_right.bind (run row36653Orientation.signs 8 0x5320321053a8a352315053a8a380532031203210a285a085a0523180825081502150)) = box36653_11_gram48_run0 := by decide +kernel

private def box36653_11_gram48_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram48_run0.bind (run row36653Orientation.signs 8 0x5320321053a8a352315053a8a38053203120))).map Grid.toRows)
private def box36653_11_gram48_run8 : Option (Grid 11) := box36653_11_gram48_run8Rows.map Grid.ofRows
private theorem box36653_11_gram48_run8_eq : (box36653_11_gram48_run0.bind (run row36653Orientation.signs 8 0x5320321053a8a352315053a8a38053203120)) = box36653_11_gram48_run8 := by decide +kernel

private def box36653_11_gram48_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram48_run8.bind (run row36653Orientation.signs 1 0x5320))).map Grid.toRows)
private def box36653_11_gram48_run16 : Option (Grid 11) := box36653_11_gram48_run16Rows.map Grid.ofRows
private theorem box36653_11_gram48_run16_eq : (box36653_11_gram48_run8.bind (run row36653Orientation.signs 1 0x5320)) = box36653_11_gram48_run16 := by decide +kernel

private theorem box36653_11_gram48_run : box36653_11_gram46_right.bind (run row36653Orientation.signs 17 0x5320321053a8a352315053a8a380532031203210a285a085a0523180825081502150) = box36653_11_gram48_run16 :=
  run_from_eq row36653Orientation.signs 8 9 0x5320321053a8a352315053a8a380532031203210a285a085a0523180825081502150 box36653_11_gram48_run0_eq (run_from_eq row36653Orientation.signs 8 1 0x5320321053a8a352315053a8a38053203120 box36653_11_gram48_run8_eq (box36653_11_gram48_run16_eq))

def box36653_11_gram48 : Tree 11 := .close 17 0x5320321053a8a352315053a8a380532031203210a285a085a0523180825081502150
private theorem box36653_11_gram48_checked : box36653_11_gram48.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram46_right = true :=
  Tree.checkToFrom_close_eq box36653_11_gram48_run (by decide +kernel)

def box36653_11_gram46 : Tree 11 := .split 2 0xa2858250 0 5 (74612961007904) box36653_11_gram47 box36653_11_gram48
private theorem box36653_11_gram46_checked : box36653_11_gram46.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram45_left = true :=
  Tree.checkToFrom_split_eq box36653_11_gram46_run box36653_11_gram46_left_eq box36653_11_gram46_right_eq box36653_11_gram47_checked box36653_11_gram48_checked

private def box36653_11_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram45_right.bind (run row36653Orientation.signs 8 0x86546580648054806450854065206085408550848054405154806520608565324051548053203210658240815380318082508150))).map Grid.toRows)
private def box36653_11_gram49_run0 : Option (Grid 11) := box36653_11_gram49_run0Rows.map Grid.ofRows
private theorem box36653_11_gram49_run0_eq : (box36653_11_gram45_right.bind (run row36653Orientation.signs 8 0x86546580648054806450854065206085408550848054405154806520608565324051548053203210658240815380318082508150)) = box36653_11_gram49_run0 := by decide +kernel

private def box36653_11_gram49_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram49_run0.bind (run row36653Orientation.signs 8 0x865465806480548064508540652060854085508480544051548065206085653240515480))).map Grid.toRows)
private def box36653_11_gram49_run8 : Option (Grid 11) := box36653_11_gram49_run8Rows.map Grid.ofRows
private theorem box36653_11_gram49_run8_eq : (box36653_11_gram49_run0.bind (run row36653Orientation.signs 8 0x865465806480548064508540652060854085508480544051548065206085653240515480)) = box36653_11_gram49_run8 := by decide +kernel

private def box36653_11_gram49_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram49_run8.bind (run row36653Orientation.signs 8 0x8654658064805480645085406520608540855084))).map Grid.toRows)
private def box36653_11_gram49_run16 : Option (Grid 11) := box36653_11_gram49_run16Rows.map Grid.ofRows
private theorem box36653_11_gram49_run16_eq : (box36653_11_gram49_run8.bind (run row36653Orientation.signs 8 0x8654658064805480645085406520608540855084)) = box36653_11_gram49_run16 := by decide +kernel

private def box36653_11_gram49_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram49_run16.bind (run row36653Orientation.signs 2 0x86546580))).map Grid.toRows)
private def box36653_11_gram49_run24 : Option (Grid 11) := box36653_11_gram49_run24Rows.map Grid.ofRows
private theorem box36653_11_gram49_run24_eq : (box36653_11_gram49_run16.bind (run row36653Orientation.signs 2 0x86546580)) = box36653_11_gram49_run24 := by decide +kernel

private theorem box36653_11_gram49_run : box36653_11_gram45_right.bind (run row36653Orientation.signs 26 0x86546580648054806450854065206085408550848054405154806520608565324051548053203210658240815380318082508150) = box36653_11_gram49_run24 :=
  run_from_eq row36653Orientation.signs 8 18 0x86546580648054806450854065206085408550848054405154806520608565324051548053203210658240815380318082508150 box36653_11_gram49_run0_eq (run_from_eq row36653Orientation.signs 8 10 0x865465806480548064508540652060854085508480544051548065206085653240515480 box36653_11_gram49_run8_eq (run_from_eq row36653Orientation.signs 8 2 0x8654658064805480645085406520608540855084 box36653_11_gram49_run16_eq (box36653_11_gram49_run24_eq)))

def box36653_11_gram49 : Tree 11 := .close 26 0x86546580648054806450854065206085408550848054405154806520608565324051548053203210658240815380318082508150
private theorem box36653_11_gram49_checked : box36653_11_gram49.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram45_right = true :=
  Tree.checkToFrom_close_eq box36653_11_gram49_run (by decide +kernel)

def box36653_11_gram45 : Tree 11 := .split 1 0xa083 5 8 (-49660330265027) box36653_11_gram46 box36653_11_gram49
private theorem box36653_11_gram45_checked : box36653_11_gram45.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram44_left = true :=
  Tree.checkToFrom_split_eq box36653_11_gram45_run box36653_11_gram45_left_eq box36653_11_gram45_right_eq box36653_11_gram46_checked box36653_11_gram49_checked

private theorem box36653_11_gram50_run : box36653_11_gram44_right.bind (run row36653Orientation.signs 0 0x0) = box36653_11_gram44_right :=
  run_from_zero row36653Orientation.signs 0 box36653_11_gram44_right

private def box36653_11_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram44_right 0 0 5 8 (-49660330265027) false).map Grid.toRows)
private def box36653_11_gram50_left : Option (Grid 11) := box36653_11_gram50_leftRows.map Grid.ofRows
private theorem box36653_11_gram50_left_eq : splitChild? row36653Orientation.signs box36653_11_gram44_right 0 0 5 8 (-49660330265027) false = box36653_11_gram50_left := by decide +kernel

private def box36653_11_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram44_right 0 0 5 8 (-49660330265027) true).map Grid.toRows)
private def box36653_11_gram50_right : Option (Grid 11) := box36653_11_gram50_rightRows.map Grid.ofRows
private theorem box36653_11_gram50_right_eq : splitChild? row36653Orientation.signs box36653_11_gram44_right 0 0 5 8 (-49660330265027) true = box36653_11_gram50_right := by decide +kernel

private def box36653_11_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram50_left.bind (run row36653Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box36653_11_gram51_run0 : Option (Grid 11) := box36653_11_gram51_run0Rows.map Grid.ofRows
private theorem box36653_11_gram51_run0_eq : (box36653_11_gram50_left.bind (run row36653Orientation.signs 1 0x53a8)) = box36653_11_gram51_run0 := by decide +kernel

private theorem box36653_11_gram51_run : box36653_11_gram50_left.bind (run row36653Orientation.signs 1 0x53a8) = box36653_11_gram51_run0 :=
  box36653_11_gram51_run0_eq

private def box36653_11_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram51_run0 0 0 0 5 (74612961007904) false).map Grid.toRows)
private def box36653_11_gram51_left : Option (Grid 11) := box36653_11_gram51_leftRows.map Grid.ofRows
private theorem box36653_11_gram51_left_eq : splitChild? row36653Orientation.signs box36653_11_gram51_run0 0 0 0 5 (74612961007904) false = box36653_11_gram51_left := by decide +kernel

private def box36653_11_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram51_run0 0 0 0 5 (74612961007904) true).map Grid.toRows)
private def box36653_11_gram51_right : Option (Grid 11) := box36653_11_gram51_rightRows.map Grid.ofRows
private theorem box36653_11_gram51_right_eq : splitChild? row36653Orientation.signs box36653_11_gram51_run0 0 0 0 5 (74612961007904) true = box36653_11_gram51_right := by decide +kernel

private def box36653_11_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram51_left.bind (run row36653Orientation.signs 6 0x532032103120318081502150))).map Grid.toRows)
private def box36653_11_gram52_run0 : Option (Grid 11) := box36653_11_gram52_run0Rows.map Grid.ofRows
private theorem box36653_11_gram52_run0_eq : (box36653_11_gram51_left.bind (run row36653Orientation.signs 6 0x532032103120318081502150)) = box36653_11_gram52_run0 := by decide +kernel

private theorem box36653_11_gram52_run : box36653_11_gram51_left.bind (run row36653Orientation.signs 6 0x532032103120318081502150) = box36653_11_gram52_run0 :=
  box36653_11_gram52_run0_eq

private def box36653_11_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram52_run0 0 0 0 8 (74612961007904) false).map Grid.toRows)
private def box36653_11_gram52_left : Option (Grid 11) := box36653_11_gram52_leftRows.map Grid.ofRows
private theorem box36653_11_gram52_left_eq : splitChild? row36653Orientation.signs box36653_11_gram52_run0 0 0 0 8 (74612961007904) false = box36653_11_gram52_left := by decide +kernel

private def box36653_11_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram52_run0 0 0 0 8 (74612961007904) true).map Grid.toRows)
private def box36653_11_gram52_right : Option (Grid 11) := box36653_11_gram52_rightRows.map Grid.ofRows
private theorem box36653_11_gram52_right_eq : splitChild? row36653Orientation.signs box36653_11_gram52_run0 0 0 0 8 (74612961007904) true = box36653_11_gram52_right := by decide +kernel

private def box36653_11_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram52_left.bind (run row36653Orientation.signs 8 0xa085a083a052a34242515480438032508530321053a8a385a28540815380318082508150))).map Grid.toRows)
private def box36653_11_gram53_run0 : Option (Grid 11) := box36653_11_gram53_run0Rows.map Grid.ofRows
private theorem box36653_11_gram53_run0_eq : (box36653_11_gram52_left.bind (run row36653Orientation.signs 8 0xa085a083a052a34242515480438032508530321053a8a385a28540815380318082508150)) = box36653_11_gram53_run0 := by decide +kernel

private def box36653_11_gram53_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram53_run0.bind (run row36653Orientation.signs 8 0xa085a083a052a342425154804380325085303210))).map Grid.toRows)
private def box36653_11_gram53_run8 : Option (Grid 11) := box36653_11_gram53_run8Rows.map Grid.ofRows
private theorem box36653_11_gram53_run8_eq : (box36653_11_gram53_run0.bind (run row36653Orientation.signs 8 0xa085a083a052a342425154804380325085303210)) = box36653_11_gram53_run8 := by decide +kernel

private def box36653_11_gram53_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram53_run8.bind (run row36653Orientation.signs 2 0xa085a083))).map Grid.toRows)
private def box36653_11_gram53_run16 : Option (Grid 11) := box36653_11_gram53_run16Rows.map Grid.ofRows
private theorem box36653_11_gram53_run16_eq : (box36653_11_gram53_run8.bind (run row36653Orientation.signs 2 0xa085a083)) = box36653_11_gram53_run16 := by decide +kernel

private theorem box36653_11_gram53_run : box36653_11_gram52_left.bind (run row36653Orientation.signs 18 0xa085a083a052a34242515480438032508530321053a8a385a28540815380318082508150) = box36653_11_gram53_run16 :=
  run_from_eq row36653Orientation.signs 8 10 0xa085a083a052a34242515480438032508530321053a8a385a28540815380318082508150 box36653_11_gram53_run0_eq (run_from_eq row36653Orientation.signs 8 2 0xa085a083a052a342425154804380325085303210 box36653_11_gram53_run8_eq (box36653_11_gram53_run16_eq))

def box36653_11_gram53 : Tree 11 := .close 18 0xa085a083a052a34242515480438032508530321053a8a385a28540815380318082508150
private theorem box36653_11_gram53_checked : box36653_11_gram53.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram52_left = true :=
  Tree.checkToFrom_close_eq box36653_11_gram53_run (by decide +kernel)

private def box36653_11_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram52_right.bind (run row36653Orientation.signs 4 0x853053a8a3855380))).map Grid.toRows)
private def box36653_11_gram54_run0 : Option (Grid 11) := box36653_11_gram54_run0Rows.map Grid.ofRows
private theorem box36653_11_gram54_run0_eq : (box36653_11_gram52_right.bind (run row36653Orientation.signs 4 0x853053a8a3855380)) = box36653_11_gram54_run0 := by decide +kernel

private theorem box36653_11_gram54_run : box36653_11_gram52_right.bind (run row36653Orientation.signs 4 0x853053a8a3855380) = box36653_11_gram54_run0 :=
  box36653_11_gram54_run0_eq

def box36653_11_gram54 : Tree 11 := .close 4 0x853053a8a3855380
private theorem box36653_11_gram54_checked : box36653_11_gram54.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram52_right = true :=
  Tree.checkToFrom_close_eq box36653_11_gram54_run (by decide +kernel)

def box36653_11_gram52 : Tree 11 := .split 6 0x532032103120318081502150 0 8 (74612961007904) box36653_11_gram53 box36653_11_gram54
private theorem box36653_11_gram52_checked : box36653_11_gram52.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram51_left = true :=
  Tree.checkToFrom_split_eq box36653_11_gram52_run box36653_11_gram52_left_eq box36653_11_gram52_right_eq box36653_11_gram53_checked box36653_11_gram54_checked

private def box36653_11_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram51_right.bind (run row36653Orientation.signs 2 0x40512150))).map Grid.toRows)
private def box36653_11_gram55_run0 : Option (Grid 11) := box36653_11_gram55_run0Rows.map Grid.ofRows
private theorem box36653_11_gram55_run0_eq : (box36653_11_gram51_right.bind (run row36653Orientation.signs 2 0x40512150)) = box36653_11_gram55_run0 := by decide +kernel

private theorem box36653_11_gram55_run : box36653_11_gram51_right.bind (run row36653Orientation.signs 2 0x40512150) = box36653_11_gram55_run0 :=
  box36653_11_gram55_run0_eq

private def box36653_11_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram55_run0 0 0 0 8 (74612961007904) false).map Grid.toRows)
private def box36653_11_gram55_left : Option (Grid 11) := box36653_11_gram55_leftRows.map Grid.ofRows
private theorem box36653_11_gram55_left_eq : splitChild? row36653Orientation.signs box36653_11_gram55_run0 0 0 0 8 (74612961007904) false = box36653_11_gram55_left := by decide +kernel

private def box36653_11_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram55_run0 0 0 0 8 (74612961007904) true).map Grid.toRows)
private def box36653_11_gram55_right : Option (Grid 11) := box36653_11_gram55_rightRows.map Grid.ofRows
private theorem box36653_11_gram55_right_eq : splitChild? row36653Orientation.signs box36653_11_gram55_run0 0 0 0 8 (74612961007904) true = box36653_11_gram55_right := by decide +kernel

private def box36653_11_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram55_left.bind (run row36653Orientation.signs 8 0x80a5a083a380a085a052a285a0838250))).map Grid.toRows)
private def box36653_11_gram56_run0 : Option (Grid 11) := box36653_11_gram56_run0Rows.map Grid.ofRows
private theorem box36653_11_gram56_run0_eq : (box36653_11_gram55_left.bind (run row36653Orientation.signs 8 0x80a5a083a380a085a052a285a0838250)) = box36653_11_gram56_run0 := by decide +kernel

private theorem box36653_11_gram56_run : box36653_11_gram55_left.bind (run row36653Orientation.signs 8 0x80a5a083a380a085a052a285a0838250) = box36653_11_gram56_run0 :=
  box36653_11_gram56_run0_eq

def box36653_11_gram56 : Tree 11 := .close 8 0x80a5a083a380a085a052a285a0838250
private theorem box36653_11_gram56_checked : box36653_11_gram56.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram55_left = true :=
  Tree.checkToFrom_close_eq box36653_11_gram56_run (by decide +kernel)

private def box36653_11_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram55_right.bind (run row36653Orientation.signs 8 0x80a5a085a054a083a342425140515480438040515480a052405154804286a28540515480821032104081318082508150))).map Grid.toRows)
private def box36653_11_gram57_run0 : Option (Grid 11) := box36653_11_gram57_run0Rows.map Grid.ofRows
private theorem box36653_11_gram57_run0_eq : (box36653_11_gram55_right.bind (run row36653Orientation.signs 8 0x80a5a085a054a083a342425140515480438040515480a052405154804286a28540515480821032104081318082508150)) = box36653_11_gram57_run0 := by decide +kernel

private def box36653_11_gram57_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram57_run0.bind (run row36653Orientation.signs 8 0x80a5a085a054a083a342425140515480438040515480a052405154804286a285))).map Grid.toRows)
private def box36653_11_gram57_run8 : Option (Grid 11) := box36653_11_gram57_run8Rows.map Grid.ofRows
private theorem box36653_11_gram57_run8_eq : (box36653_11_gram57_run0.bind (run row36653Orientation.signs 8 0x80a5a085a054a083a342425140515480438040515480a052405154804286a285)) = box36653_11_gram57_run8 := by decide +kernel

private def box36653_11_gram57_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram57_run8.bind (run row36653Orientation.signs 8 0x80a5a085a054a083a342425140515480))).map Grid.toRows)
private def box36653_11_gram57_run16 : Option (Grid 11) := box36653_11_gram57_run16Rows.map Grid.ofRows
private theorem box36653_11_gram57_run16_eq : (box36653_11_gram57_run8.bind (run row36653Orientation.signs 8 0x80a5a085a054a083a342425140515480)) = box36653_11_gram57_run16 := by decide +kernel

private theorem box36653_11_gram57_run : box36653_11_gram55_right.bind (run row36653Orientation.signs 24 0x80a5a085a054a083a342425140515480438040515480a052405154804286a28540515480821032104081318082508150) = box36653_11_gram57_run16 :=
  run_from_eq row36653Orientation.signs 8 16 0x80a5a085a054a083a342425140515480438040515480a052405154804286a28540515480821032104081318082508150 box36653_11_gram57_run0_eq (run_from_eq row36653Orientation.signs 8 8 0x80a5a085a054a083a342425140515480438040515480a052405154804286a285 box36653_11_gram57_run8_eq (box36653_11_gram57_run16_eq))

def box36653_11_gram57 : Tree 11 := .close 24 0x80a5a085a054a083a342425140515480438040515480a052405154804286a28540515480821032104081318082508150
private theorem box36653_11_gram57_checked : box36653_11_gram57.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram55_right = true :=
  Tree.checkToFrom_close_eq box36653_11_gram57_run (by decide +kernel)

def box36653_11_gram55 : Tree 11 := .split 2 0x40512150 0 8 (74612961007904) box36653_11_gram56 box36653_11_gram57
private theorem box36653_11_gram55_checked : box36653_11_gram55.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram51_right = true :=
  Tree.checkToFrom_split_eq box36653_11_gram55_run box36653_11_gram55_left_eq box36653_11_gram55_right_eq box36653_11_gram56_checked box36653_11_gram57_checked

def box36653_11_gram51 : Tree 11 := .split 1 0x53a8 0 5 (74612961007904) box36653_11_gram52 box36653_11_gram55
private theorem box36653_11_gram51_checked : box36653_11_gram51.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram50_left = true :=
  Tree.checkToFrom_split_eq box36653_11_gram51_run box36653_11_gram51_left_eq box36653_11_gram51_right_eq box36653_11_gram52_checked box36653_11_gram55_checked

private def box36653_11_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram50_right.bind (run row36653Orientation.signs 8 0x43a04380a45040a580a4a05454a1a45154a0a45040a550a4a154a083a340a05454a1548043804085a154a08340515480a05240515480a28540515480))).map Grid.toRows)
private def box36653_11_gram58_run0 : Option (Grid 11) := box36653_11_gram58_run0Rows.map Grid.ofRows
private theorem box36653_11_gram58_run0_eq : (box36653_11_gram50_right.bind (run row36653Orientation.signs 8 0x43a04380a45040a580a4a05454a1a45154a0a45040a550a4a154a083a340a05454a1548043804085a154a08340515480a05240515480a28540515480)) = box36653_11_gram58_run0 := by decide +kernel

private def box36653_11_gram58_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram58_run0.bind (run row36653Orientation.signs 8 0x43a04380a45040a580a4a05454a1a45154a0a45040a550a4a154a083a340a05454a1548043804085a154a083))).map Grid.toRows)
private def box36653_11_gram58_run8 : Option (Grid 11) := box36653_11_gram58_run8Rows.map Grid.ofRows
private theorem box36653_11_gram58_run8_eq : (box36653_11_gram58_run0.bind (run row36653Orientation.signs 8 0x43a04380a45040a580a4a05454a1a45154a0a45040a550a4a154a083a340a05454a1548043804085a154a083)) = box36653_11_gram58_run8 := by decide +kernel

private def box36653_11_gram58_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram58_run8.bind (run row36653Orientation.signs 8 0x43a04380a45040a580a4a05454a1a45154a0a45040a550a4a154a083))).map Grid.toRows)
private def box36653_11_gram58_run16 : Option (Grid 11) := box36653_11_gram58_run16Rows.map Grid.ofRows
private theorem box36653_11_gram58_run16_eq : (box36653_11_gram58_run8.bind (run row36653Orientation.signs 8 0x43a04380a45040a580a4a05454a1a45154a0a45040a550a4a154a083)) = box36653_11_gram58_run16 := by decide +kernel

private def box36653_11_gram58_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram58_run16.bind (run row36653Orientation.signs 6 0x43a04380a45040a580a4a054))).map Grid.toRows)
private def box36653_11_gram58_run24 : Option (Grid 11) := box36653_11_gram58_run24Rows.map Grid.ofRows
private theorem box36653_11_gram58_run24_eq : (box36653_11_gram58_run16.bind (run row36653Orientation.signs 6 0x43a04380a45040a580a4a054)) = box36653_11_gram58_run24 := by decide +kernel

private theorem box36653_11_gram58_run : box36653_11_gram50_right.bind (run row36653Orientation.signs 30 0x43a04380a45040a580a4a05454a1a45154a0a45040a550a4a154a083a340a05454a1548043804085a154a08340515480a05240515480a28540515480) = box36653_11_gram58_run24 :=
  run_from_eq row36653Orientation.signs 8 22 0x43a04380a45040a580a4a05454a1a45154a0a45040a550a4a154a083a340a05454a1548043804085a154a08340515480a05240515480a28540515480 box36653_11_gram58_run0_eq (run_from_eq row36653Orientation.signs 8 14 0x43a04380a45040a580a4a05454a1a45154a0a45040a550a4a154a083a340a05454a1548043804085a154a083 box36653_11_gram58_run8_eq (run_from_eq row36653Orientation.signs 8 6 0x43a04380a45040a580a4a05454a1a45154a0a45040a550a4a154a083 box36653_11_gram58_run16_eq (box36653_11_gram58_run24_eq)))

def box36653_11_gram58 : Tree 11 := .close 30 0x43a04380a45040a580a4a05454a1a45154a0a45040a550a4a154a083a340a05454a1548043804085a154a08340515480a05240515480a28540515480
private theorem box36653_11_gram58_checked : box36653_11_gram58.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram50_right = true :=
  Tree.checkToFrom_close_eq box36653_11_gram58_run (by decide +kernel)

def box36653_11_gram50 : Tree 11 := .split 0 0x0 5 8 (-49660330265027) box36653_11_gram51 box36653_11_gram58
private theorem box36653_11_gram50_checked : box36653_11_gram50.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram44_right = true :=
  Tree.checkToFrom_split_eq box36653_11_gram50_run box36653_11_gram50_left_eq box36653_11_gram50_right_eq box36653_11_gram51_checked box36653_11_gram58_checked

def box36653_11_gram44 : Tree 11 := .split 1 0x2150 0 8 (49660330265026) box36653_11_gram45 box36653_11_gram50
private theorem box36653_11_gram44_checked : box36653_11_gram44.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram38_right = true :=
  Tree.checkToFrom_split_eq box36653_11_gram44_run box36653_11_gram44_left_eq box36653_11_gram44_right_eq box36653_11_gram45_checked box36653_11_gram50_checked

def box36653_11_gram38 : Tree 11 := .split 0 0x0 0 5 (49660330265026) box36653_11_gram39 box36653_11_gram44
private theorem box36653_11_gram38_checked : box36653_11_gram38.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram2_right = true :=
  Tree.checkToFrom_split_eq box36653_11_gram38_run box36653_11_gram38_left_eq box36653_11_gram38_right_eq box36653_11_gram39_checked box36653_11_gram44_checked

def box36653_11_gram2 : Tree 11 := .split 0 0x0 5 8 (-99565591750783) box36653_11_gram3 box36653_11_gram38
theorem box36653_11_gram2_checked : box36653_11_gram2.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram1_left = true :=
  Tree.checkToFrom_split_eq box36653_11_gram2_run box36653_11_gram2_left_eq box36653_11_gram2_right_eq box36653_11_gram3_checked box36653_11_gram38_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
