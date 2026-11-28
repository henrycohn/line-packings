module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box15.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box15.Bounds

/-! # Gram checks for row 36653 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36653_15_gram2_run : box36653_15_gram1_left.bind (run row36653Orientation.signs 0 0x0) = box36653_15_gram1_left :=
  run_from_zero row36653Orientation.signs 0 box36653_15_gram1_left

private def box36653_15_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram1_left 0 0 5 8 (-102866451440838) false).map Grid.toRows)
private def box36653_15_gram2_left : Option (Grid 11) := box36653_15_gram2_leftRows.map Grid.ofRows
private theorem box36653_15_gram2_left_eq : splitChild? row36653Orientation.signs box36653_15_gram1_left 0 0 5 8 (-102866451440838) false = box36653_15_gram2_left := by decide +kernel

private def box36653_15_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram1_left 0 0 5 8 (-102866451440838) true).map Grid.toRows)
private def box36653_15_gram2_right : Option (Grid 11) := box36653_15_gram2_rightRows.map Grid.ofRows
private theorem box36653_15_gram2_right_eq : splitChild? row36653Orientation.signs box36653_15_gram1_left 0 0 5 8 (-102866451440838) true = box36653_15_gram2_right := by decide +kernel

private theorem box36653_15_gram3_run : box36653_15_gram2_left.bind (run row36653Orientation.signs 0 0x0) = box36653_15_gram2_left :=
  run_from_zero row36653Orientation.signs 0 box36653_15_gram2_left

private def box36653_15_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram2_left 0 0 0 5 (53751889668118) false).map Grid.toRows)
private def box36653_15_gram3_left : Option (Grid 11) := box36653_15_gram3_leftRows.map Grid.ofRows
private theorem box36653_15_gram3_left_eq : splitChild? row36653Orientation.signs box36653_15_gram2_left 0 0 0 5 (53751889668118) false = box36653_15_gram3_left := by decide +kernel

private def box36653_15_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram2_left 0 0 0 5 (53751889668118) true).map Grid.toRows)
private def box36653_15_gram3_right : Option (Grid 11) := box36653_15_gram3_rightRows.map Grid.ofRows
private theorem box36653_15_gram3_right_eq : splitChild? row36653Orientation.signs box36653_15_gram2_left 0 0 0 5 (53751889668118) true = box36653_15_gram3_right := by decide +kernel

private def box36653_15_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram3_left.bind (run row36653Orientation.signs 7 0x5021215050212150a05150212150))).map Grid.toRows)
private def box36653_15_gram4_run0 : Option (Grid 11) := box36653_15_gram4_run0Rows.map Grid.ofRows
private theorem box36653_15_gram4_run0_eq : (box36653_15_gram3_left.bind (run row36653Orientation.signs 7 0x5021215050212150a05150212150)) = box36653_15_gram4_run0 := by decide +kernel

private theorem box36653_15_gram4_run : box36653_15_gram3_left.bind (run row36653Orientation.signs 7 0x5021215050212150a05150212150) = box36653_15_gram4_run0 :=
  box36653_15_gram4_run0_eq

private def box36653_15_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram4_run0 0 0 0 8 (53751889668118) false).map Grid.toRows)
private def box36653_15_gram4_left : Option (Grid 11) := box36653_15_gram4_leftRows.map Grid.ofRows
private theorem box36653_15_gram4_left_eq : splitChild? row36653Orientation.signs box36653_15_gram4_run0 0 0 0 8 (53751889668118) false = box36653_15_gram4_left := by decide +kernel

private def box36653_15_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram4_run0 0 0 0 8 (53751889668118) true).map Grid.toRows)
private def box36653_15_gram4_right : Option (Grid 11) := box36653_15_gram4_rightRows.map Grid.ofRows
private theorem box36653_15_gram4_right_eq : splitChild? row36653Orientation.signs box36653_15_gram4_run0 0 0 0 8 (53751889668118) true = box36653_15_gram4_right := by decide +kernel

private def box36653_15_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram4_left.bind (run row36653Orientation.signs 8 0x80a5a083a052851080a5a285a083a0528510821080a5a285a083502121508510821080a5a0835021815021508510))).map Grid.toRows)
private def box36653_15_gram5_run0 : Option (Grid 11) := box36653_15_gram5_run0Rows.map Grid.ofRows
private theorem box36653_15_gram5_run0_eq : (box36653_15_gram4_left.bind (run row36653Orientation.signs 8 0x80a5a083a052851080a5a285a083a0528510821080a5a285a083502121508510821080a5a0835021815021508510)) = box36653_15_gram5_run0 := by decide +kernel

private def box36653_15_gram5_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram5_run0.bind (run row36653Orientation.signs 8 0x80a5a083a052851080a5a285a083a0528510821080a5a285a08350212150))).map Grid.toRows)
private def box36653_15_gram5_run8 : Option (Grid 11) := box36653_15_gram5_run8Rows.map Grid.ofRows
private theorem box36653_15_gram5_run8_eq : (box36653_15_gram5_run0.bind (run row36653Orientation.signs 8 0x80a5a083a052851080a5a285a083a0528510821080a5a285a08350212150)) = box36653_15_gram5_run8 := by decide +kernel

private def box36653_15_gram5_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram5_run8.bind (run row36653Orientation.signs 7 0x80a5a083a052851080a5a285a083))).map Grid.toRows)
private def box36653_15_gram5_run16 : Option (Grid 11) := box36653_15_gram5_run16Rows.map Grid.ofRows
private theorem box36653_15_gram5_run16_eq : (box36653_15_gram5_run8.bind (run row36653Orientation.signs 7 0x80a5a083a052851080a5a285a083)) = box36653_15_gram5_run16 := by decide +kernel

private theorem box36653_15_gram5_run : box36653_15_gram4_left.bind (run row36653Orientation.signs 23 0x80a5a083a052851080a5a285a083a0528510821080a5a285a083502121508510821080a5a0835021815021508510) = box36653_15_gram5_run16 :=
  run_from_eq row36653Orientation.signs 8 15 0x80a5a083a052851080a5a285a083a0528510821080a5a285a083502121508510821080a5a0835021815021508510 box36653_15_gram5_run0_eq (run_from_eq row36653Orientation.signs 8 7 0x80a5a083a052851080a5a285a083a0528510821080a5a285a08350212150 box36653_15_gram5_run8_eq (box36653_15_gram5_run16_eq))

def box36653_15_gram5 : Tree 11 := .close 23 0x80a5a083a052851080a5a285a083a0528510821080a5a285a083502121508510821080a5a0835021815021508510
private theorem box36653_15_gram5_checked : box36653_15_gram5.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram4_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram5_run (by decide +kernel)

private def box36653_15_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram4_right.bind (run row36653Orientation.signs 3 0x8210a0838150))).map Grid.toRows)
private def box36653_15_gram6_run0 : Option (Grid 11) := box36653_15_gram6_run0Rows.map Grid.ofRows
private theorem box36653_15_gram6_run0_eq : (box36653_15_gram4_right.bind (run row36653Orientation.signs 3 0x8210a0838150)) = box36653_15_gram6_run0 := by decide +kernel

private theorem box36653_15_gram6_run : box36653_15_gram4_right.bind (run row36653Orientation.signs 3 0x8210a0838150) = box36653_15_gram6_run0 :=
  box36653_15_gram6_run0_eq

private def box36653_15_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram6_run0 0 0 5 8 (-151981013213558) false).map Grid.toRows)
private def box36653_15_gram6_left : Option (Grid 11) := box36653_15_gram6_leftRows.map Grid.ofRows
private theorem box36653_15_gram6_left_eq : splitChild? row36653Orientation.signs box36653_15_gram6_run0 0 0 5 8 (-151981013213558) false = box36653_15_gram6_left := by decide +kernel

private def box36653_15_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram6_run0 0 0 5 8 (-151981013213558) true).map Grid.toRows)
private def box36653_15_gram6_right : Option (Grid 11) := box36653_15_gram6_rightRows.map Grid.ofRows
private theorem box36653_15_gram6_right_eq : splitChild? row36653Orientation.signs box36653_15_gram6_run0 0 0 5 8 (-151981013213558) true = box36653_15_gram6_right := by decide +kernel

private def box36653_15_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram6_left.bind (run row36653Orientation.signs 5 0x80a5a054a05254a8a285))).map Grid.toRows)
private def box36653_15_gram7_run0 : Option (Grid 11) := box36653_15_gram7_run0Rows.map Grid.ofRows
private theorem box36653_15_gram7_run0_eq : (box36653_15_gram6_left.bind (run row36653Orientation.signs 5 0x80a5a054a05254a8a285)) = box36653_15_gram7_run0 := by decide +kernel

private theorem box36653_15_gram7_run : box36653_15_gram6_left.bind (run row36653Orientation.signs 5 0x80a5a054a05254a8a285) = box36653_15_gram7_run0 :=
  box36653_15_gram7_run0_eq

def box36653_15_gram7 : Tree 11 := .close 5 0x80a5a054a05254a8a285
private theorem box36653_15_gram7_checked : box36653_15_gram7.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram6_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram7_run (by decide +kernel)

private def box36653_15_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram6_right.bind (run row36653Orientation.signs 4 0x80a5a085a052a285))).map Grid.toRows)
private def box36653_15_gram8_run0 : Option (Grid 11) := box36653_15_gram8_run0Rows.map Grid.ofRows
private theorem box36653_15_gram8_run0_eq : (box36653_15_gram6_right.bind (run row36653Orientation.signs 4 0x80a5a085a052a285)) = box36653_15_gram8_run0 := by decide +kernel

private theorem box36653_15_gram8_run : box36653_15_gram6_right.bind (run row36653Orientation.signs 4 0x80a5a085a052a285) = box36653_15_gram8_run0 :=
  box36653_15_gram8_run0_eq

def box36653_15_gram8 : Tree 11 := .close 4 0x80a5a085a052a285
private theorem box36653_15_gram8_checked : box36653_15_gram8.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram6_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram8_run (by decide +kernel)

def box36653_15_gram6 : Tree 11 := .split 3 0x8210a0838150 5 8 (-151981013213558) box36653_15_gram7 box36653_15_gram8
private theorem box36653_15_gram6_checked : box36653_15_gram6.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram4_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram6_run box36653_15_gram6_left_eq box36653_15_gram6_right_eq box36653_15_gram7_checked box36653_15_gram8_checked

def box36653_15_gram4 : Tree 11 := .split 7 0x5021215050212150a05150212150 0 8 (53751889668118) box36653_15_gram5 box36653_15_gram6
private theorem box36653_15_gram4_checked : box36653_15_gram4.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram3_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram4_run box36653_15_gram4_left_eq box36653_15_gram4_right_eq box36653_15_gram5_checked box36653_15_gram6_checked

private def box36653_15_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram3_right.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_15_gram9_run0 : Option (Grid 11) := box36653_15_gram9_run0Rows.map Grid.ofRows
private theorem box36653_15_gram9_run0_eq : (box36653_15_gram3_right.bind (run row36653Orientation.signs 1 0x2150)) = box36653_15_gram9_run0 := by decide +kernel

private theorem box36653_15_gram9_run : box36653_15_gram3_right.bind (run row36653Orientation.signs 1 0x2150) = box36653_15_gram9_run0 :=
  box36653_15_gram9_run0_eq

private def box36653_15_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram9_run0 0 0 0 8 (53751889668118) false).map Grid.toRows)
private def box36653_15_gram9_left : Option (Grid 11) := box36653_15_gram9_leftRows.map Grid.ofRows
private theorem box36653_15_gram9_left_eq : splitChild? row36653Orientation.signs box36653_15_gram9_run0 0 0 0 8 (53751889668118) false = box36653_15_gram9_left := by decide +kernel

private def box36653_15_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram9_run0 0 0 0 8 (53751889668118) true).map Grid.toRows)
private def box36653_15_gram9_right : Option (Grid 11) := box36653_15_gram9_rightRows.map Grid.ofRows
private theorem box36653_15_gram9_right_eq : splitChild? row36653Orientation.signs box36653_15_gram9_run0 0 0 0 8 (53751889668118) true = box36653_15_gram9_right := by decide +kernel

private def box36653_15_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram9_left.bind (run row36653Orientation.signs 1 0xa083))).map Grid.toRows)
private def box36653_15_gram10_run0 : Option (Grid 11) := box36653_15_gram10_run0Rows.map Grid.ofRows
private theorem box36653_15_gram10_run0_eq : (box36653_15_gram9_left.bind (run row36653Orientation.signs 1 0xa083)) = box36653_15_gram10_run0 := by decide +kernel

private theorem box36653_15_gram10_run : box36653_15_gram9_left.bind (run row36653Orientation.signs 1 0xa083) = box36653_15_gram10_run0 :=
  box36653_15_gram10_run0_eq

private def box36653_15_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram10_run0 0 0 5 8 (-151981013213558) false).map Grid.toRows)
private def box36653_15_gram10_left : Option (Grid 11) := box36653_15_gram10_leftRows.map Grid.ofRows
private theorem box36653_15_gram10_left_eq : splitChild? row36653Orientation.signs box36653_15_gram10_run0 0 0 5 8 (-151981013213558) false = box36653_15_gram10_left := by decide +kernel

private def box36653_15_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram10_run0 0 0 5 8 (-151981013213558) true).map Grid.toRows)
private def box36653_15_gram10_right : Option (Grid 11) := box36653_15_gram10_rightRows.map Grid.ofRows
private theorem box36653_15_gram10_right_eq : splitChild? row36653Orientation.signs box36653_15_gram10_run0 0 0 5 8 (-151981013213558) true = box36653_15_gram10_right := by decide +kernel

private def box36653_15_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram10_left.bind (run row36653Orientation.signs 7 0xa052a685a285821065a854a88150))).map Grid.toRows)
private def box36653_15_gram11_run0 : Option (Grid 11) := box36653_15_gram11_run0Rows.map Grid.ofRows
private theorem box36653_15_gram11_run0_eq : (box36653_15_gram10_left.bind (run row36653Orientation.signs 7 0xa052a685a285821065a854a88150)) = box36653_15_gram11_run0 := by decide +kernel

private theorem box36653_15_gram11_run : box36653_15_gram10_left.bind (run row36653Orientation.signs 7 0xa052a685a285821065a854a88150) = box36653_15_gram11_run0 :=
  box36653_15_gram11_run0_eq

private def box36653_15_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram11_run0 0 0 0 5 (78309170554478) false).map Grid.toRows)
private def box36653_15_gram11_left : Option (Grid 11) := box36653_15_gram11_leftRows.map Grid.ofRows
private theorem box36653_15_gram11_left_eq : splitChild? row36653Orientation.signs box36653_15_gram11_run0 0 0 0 5 (78309170554478) false = box36653_15_gram11_left := by decide +kernel

private def box36653_15_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram11_run0 0 0 0 5 (78309170554478) true).map Grid.toRows)
private def box36653_15_gram11_right : Option (Grid 11) := box36653_15_gram11_rightRows.map Grid.ofRows
private theorem box36653_15_gram11_right_eq : splitChild? row36653Orientation.signs box36653_15_gram11_run0 0 0 0 5 (78309170554478) true = box36653_15_gram11_right := by decide +kernel

private def box36653_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram11_left.bind (run row36653Orientation.signs 4 0x80a5a054a0524081))).map Grid.toRows)
private def box36653_15_gram12_run0 : Option (Grid 11) := box36653_15_gram12_run0Rows.map Grid.ofRows
private theorem box36653_15_gram12_run0_eq : (box36653_15_gram11_left.bind (run row36653Orientation.signs 4 0x80a5a054a0524081)) = box36653_15_gram12_run0 := by decide +kernel

private theorem box36653_15_gram12_run : box36653_15_gram11_left.bind (run row36653Orientation.signs 4 0x80a5a054a0524081) = box36653_15_gram12_run0 :=
  box36653_15_gram12_run0_eq

def box36653_15_gram12 : Tree 11 := .close 4 0x80a5a054a0524081
private theorem box36653_15_gram12_checked : box36653_15_gram12.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram11_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram12_run (by decide +kernel)

private def box36653_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram11_right.bind (run row36653Orientation.signs 3 0xa05460524081))).map Grid.toRows)
private def box36653_15_gram13_run0 : Option (Grid 11) := box36653_15_gram13_run0Rows.map Grid.ofRows
private theorem box36653_15_gram13_run0_eq : (box36653_15_gram11_right.bind (run row36653Orientation.signs 3 0xa05460524081)) = box36653_15_gram13_run0 := by decide +kernel

private theorem box36653_15_gram13_run : box36653_15_gram11_right.bind (run row36653Orientation.signs 3 0xa05460524081) = box36653_15_gram13_run0 :=
  box36653_15_gram13_run0_eq

private def box36653_15_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram13_run0 0 0 0 8 (29194608781758) false).map Grid.toRows)
private def box36653_15_gram13_left : Option (Grid 11) := box36653_15_gram13_leftRows.map Grid.ofRows
private theorem box36653_15_gram13_left_eq : splitChild? row36653Orientation.signs box36653_15_gram13_run0 0 0 0 8 (29194608781758) false = box36653_15_gram13_left := by decide +kernel

private def box36653_15_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram13_run0 0 0 0 8 (29194608781758) true).map Grid.toRows)
private def box36653_15_gram13_right : Option (Grid 11) := box36653_15_gram13_rightRows.map Grid.ofRows
private theorem box36653_15_gram13_right_eq : splitChild? row36653Orientation.signs box36653_15_gram13_run0 0 0 0 8 (29194608781758) true = box36653_15_gram13_right := by decide +kernel

private def box36653_15_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram13_left.bind (run row36653Orientation.signs 4 0x80a5a063a680a380))).map Grid.toRows)
private def box36653_15_gram14_run0 : Option (Grid 11) := box36653_15_gram14_run0Rows.map Grid.ofRows
private theorem box36653_15_gram14_run0_eq : (box36653_15_gram13_left.bind (run row36653Orientation.signs 4 0x80a5a063a680a380)) = box36653_15_gram14_run0 := by decide +kernel

private theorem box36653_15_gram14_run : box36653_15_gram13_left.bind (run row36653Orientation.signs 4 0x80a5a063a680a380) = box36653_15_gram14_run0 :=
  box36653_15_gram14_run0_eq

def box36653_15_gram14 : Tree 11 := .close 4 0x80a5a063a680a380
private theorem box36653_15_gram14_checked : box36653_15_gram14.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram13_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram14_run (by decide +kernel)

private def box36653_15_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram13_right.bind (run row36653Orientation.signs 3 0x80a5a083a380))).map Grid.toRows)
private def box36653_15_gram15_run0 : Option (Grid 11) := box36653_15_gram15_run0Rows.map Grid.ofRows
private theorem box36653_15_gram15_run0_eq : (box36653_15_gram13_right.bind (run row36653Orientation.signs 3 0x80a5a083a380)) = box36653_15_gram15_run0 := by decide +kernel

private theorem box36653_15_gram15_run : box36653_15_gram13_right.bind (run row36653Orientation.signs 3 0x80a5a083a380) = box36653_15_gram15_run0 :=
  box36653_15_gram15_run0_eq

def box36653_15_gram15 : Tree 11 := .close 3 0x80a5a083a380
private theorem box36653_15_gram15_checked : box36653_15_gram15.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram13_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram15_run (by decide +kernel)

def box36653_15_gram13 : Tree 11 := .split 3 0xa05460524081 0 8 (29194608781758) box36653_15_gram14 box36653_15_gram15
private theorem box36653_15_gram13_checked : box36653_15_gram13.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram11_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram13_run box36653_15_gram13_left_eq box36653_15_gram13_right_eq box36653_15_gram14_checked box36653_15_gram15_checked

def box36653_15_gram11 : Tree 11 := .split 7 0xa052a685a285821065a854a88150 0 5 (78309170554478) box36653_15_gram12 box36653_15_gram13
private theorem box36653_15_gram11_checked : box36653_15_gram11.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram10_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram11_run box36653_15_gram11_left_eq box36653_15_gram11_right_eq box36653_15_gram12_checked box36653_15_gram13_checked

private def box36653_15_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram10_right.bind (run row36653Orientation.signs 2 0xa052a285))).map Grid.toRows)
private def box36653_15_gram16_run0 : Option (Grid 11) := box36653_15_gram16_run0Rows.map Grid.ofRows
private theorem box36653_15_gram16_run0_eq : (box36653_15_gram10_right.bind (run row36653Orientation.signs 2 0xa052a285)) = box36653_15_gram16_run0 := by decide +kernel

private theorem box36653_15_gram16_run : box36653_15_gram10_right.bind (run row36653Orientation.signs 2 0xa052a285) = box36653_15_gram16_run0 :=
  box36653_15_gram16_run0_eq

private def box36653_15_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram16_run0 0 0 0 5 (78309170554478) false).map Grid.toRows)
private def box36653_15_gram16_left : Option (Grid 11) := box36653_15_gram16_leftRows.map Grid.ofRows
private theorem box36653_15_gram16_left_eq : splitChild? row36653Orientation.signs box36653_15_gram16_run0 0 0 0 5 (78309170554478) false = box36653_15_gram16_left := by decide +kernel

private def box36653_15_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram16_run0 0 0 0 5 (78309170554478) true).map Grid.toRows)
private def box36653_15_gram16_right : Option (Grid 11) := box36653_15_gram16_rightRows.map Grid.ofRows
private theorem box36653_15_gram16_right_eq : splitChild? row36653Orientation.signs box36653_15_gram16_run0 0 0 0 5 (78309170554478) true = box36653_15_gram16_right := by decide +kernel

private def box36653_15_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram16_left.bind (run row36653Orientation.signs 2 0xa0522150))).map Grid.toRows)
private def box36653_15_gram17_run0 : Option (Grid 11) := box36653_15_gram17_run0Rows.map Grid.ofRows
private theorem box36653_15_gram17_run0_eq : (box36653_15_gram16_left.bind (run row36653Orientation.signs 2 0xa0522150)) = box36653_15_gram17_run0 := by decide +kernel

private theorem box36653_15_gram17_run : box36653_15_gram16_left.bind (run row36653Orientation.signs 2 0xa0522150) = box36653_15_gram17_run0 :=
  box36653_15_gram17_run0_eq

private def box36653_15_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram17_run0 0 0 0 8 (29194608781758) false).map Grid.toRows)
private def box36653_15_gram17_left : Option (Grid 11) := box36653_15_gram17_leftRows.map Grid.ofRows
private theorem box36653_15_gram17_left_eq : splitChild? row36653Orientation.signs box36653_15_gram17_run0 0 0 0 8 (29194608781758) false = box36653_15_gram17_left := by decide +kernel

private def box36653_15_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram17_run0 0 0 0 8 (29194608781758) true).map Grid.toRows)
private def box36653_15_gram17_right : Option (Grid 11) := box36653_15_gram17_rightRows.map Grid.ofRows
private theorem box36653_15_gram17_right_eq : splitChild? row36653Orientation.signs box36653_15_gram17_run0 0 0 0 8 (29194608781758) true = box36653_15_gram17_right := by decide +kernel

private def box36653_15_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram17_left.bind (run row36653Orientation.signs 8 0x805185a081303120321050a880a5a085a0833180))).map Grid.toRows)
private def box36653_15_gram18_run0 : Option (Grid 11) := box36653_15_gram18_run0Rows.map Grid.ofRows
private theorem box36653_15_gram18_run0_eq : (box36653_15_gram17_left.bind (run row36653Orientation.signs 8 0x805185a081303120321050a880a5a085a0833180)) = box36653_15_gram18_run0 := by decide +kernel

private def box36653_15_gram18_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram18_run0.bind (run row36653Orientation.signs 2 0x805185a0))).map Grid.toRows)
private def box36653_15_gram18_run8 : Option (Grid 11) := box36653_15_gram18_run8Rows.map Grid.ofRows
private theorem box36653_15_gram18_run8_eq : (box36653_15_gram18_run0.bind (run row36653Orientation.signs 2 0x805185a0)) = box36653_15_gram18_run8 := by decide +kernel

private theorem box36653_15_gram18_run : box36653_15_gram17_left.bind (run row36653Orientation.signs 10 0x805185a081303120321050a880a5a085a0833180) = box36653_15_gram18_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x805185a081303120321050a880a5a085a0833180 box36653_15_gram18_run0_eq (box36653_15_gram18_run8_eq)

def box36653_15_gram18 : Tree 11 := .close 10 0x805185a081303120321050a880a5a085a0833180
private theorem box36653_15_gram18_checked : box36653_15_gram18.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram17_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram18_run (by decide +kernel)

private def box36653_15_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram17_right.bind (run row36653Orientation.signs 4 0xa08585a080a5a083))).map Grid.toRows)
private def box36653_15_gram19_run0 : Option (Grid 11) := box36653_15_gram19_run0Rows.map Grid.ofRows
private theorem box36653_15_gram19_run0_eq : (box36653_15_gram17_right.bind (run row36653Orientation.signs 4 0xa08585a080a5a083)) = box36653_15_gram19_run0 := by decide +kernel

private theorem box36653_15_gram19_run : box36653_15_gram17_right.bind (run row36653Orientation.signs 4 0xa08585a080a5a083) = box36653_15_gram19_run0 :=
  box36653_15_gram19_run0_eq

def box36653_15_gram19 : Tree 11 := .close 4 0xa08585a080a5a083
private theorem box36653_15_gram19_checked : box36653_15_gram19.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram17_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram19_run (by decide +kernel)

def box36653_15_gram17 : Tree 11 := .split 2 0xa0522150 0 8 (29194608781758) box36653_15_gram18 box36653_15_gram19
private theorem box36653_15_gram17_checked : box36653_15_gram17.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram16_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram17_run box36653_15_gram17_left_eq box36653_15_gram17_right_eq box36653_15_gram18_checked box36653_15_gram19_checked

private def box36653_15_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram16_right.bind (run row36653Orientation.signs 2 0x31202150))).map Grid.toRows)
private def box36653_15_gram20_run0 : Option (Grid 11) := box36653_15_gram20_run0Rows.map Grid.ofRows
private theorem box36653_15_gram20_run0_eq : (box36653_15_gram16_right.bind (run row36653Orientation.signs 2 0x31202150)) = box36653_15_gram20_run0 := by decide +kernel

private theorem box36653_15_gram20_run : box36653_15_gram16_right.bind (run row36653Orientation.signs 2 0x31202150) = box36653_15_gram20_run0 :=
  box36653_15_gram20_run0_eq

private def box36653_15_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram20_run0 0 0 0 8 (29194608781758) false).map Grid.toRows)
private def box36653_15_gram20_left : Option (Grid 11) := box36653_15_gram20_leftRows.map Grid.ofRows
private theorem box36653_15_gram20_left_eq : splitChild? row36653Orientation.signs box36653_15_gram20_run0 0 0 0 8 (29194608781758) false = box36653_15_gram20_left := by decide +kernel

private def box36653_15_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram20_run0 0 0 0 8 (29194608781758) true).map Grid.toRows)
private def box36653_15_gram20_right : Option (Grid 11) := box36653_15_gram20_rightRows.map Grid.ofRows
private theorem box36653_15_gram20_right_eq : splitChild? row36653Orientation.signs box36653_15_gram20_run0 0 0 0 8 (29194608781758) true = box36653_15_gram20_right := by decide +kernel

private def box36653_15_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram20_left.bind (run row36653Orientation.signs 8 0x5031315053a885a0a3805310a085a0833180))).map Grid.toRows)
private def box36653_15_gram21_run0 : Option (Grid 11) := box36653_15_gram21_run0Rows.map Grid.ofRows
private theorem box36653_15_gram21_run0_eq : (box36653_15_gram20_left.bind (run row36653Orientation.signs 8 0x5031315053a885a0a3805310a085a0833180)) = box36653_15_gram21_run0 := by decide +kernel

private def box36653_15_gram21_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram21_run0.bind (run row36653Orientation.signs 1 0x5031))).map Grid.toRows)
private def box36653_15_gram21_run8 : Option (Grid 11) := box36653_15_gram21_run8Rows.map Grid.ofRows
private theorem box36653_15_gram21_run8_eq : (box36653_15_gram21_run0.bind (run row36653Orientation.signs 1 0x5031)) = box36653_15_gram21_run8 := by decide +kernel

private theorem box36653_15_gram21_run : box36653_15_gram20_left.bind (run row36653Orientation.signs 9 0x5031315053a885a0a3805310a085a0833180) = box36653_15_gram21_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x5031315053a885a0a3805310a085a0833180 box36653_15_gram21_run0_eq (box36653_15_gram21_run8_eq)

def box36653_15_gram21 : Tree 11 := .close 9 0x5031315053a885a0a3805310a085a0833180
private theorem box36653_15_gram21_checked : box36653_15_gram21.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram20_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram21_run (by decide +kernel)

private def box36653_15_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram20_right.bind (run row36653Orientation.signs 1 0xa083))).map Grid.toRows)
private def box36653_15_gram22_run0 : Option (Grid 11) := box36653_15_gram22_run0Rows.map Grid.ofRows
private theorem box36653_15_gram22_run0_eq : (box36653_15_gram20_right.bind (run row36653Orientation.signs 1 0xa083)) = box36653_15_gram22_run0 := by decide +kernel

private theorem box36653_15_gram22_run : box36653_15_gram20_right.bind (run row36653Orientation.signs 1 0xa083) = box36653_15_gram22_run0 :=
  box36653_15_gram22_run0_eq

private def box36653_15_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram22_run0 0 0 5 8 (-127423732327198) false).map Grid.toRows)
private def box36653_15_gram22_left : Option (Grid 11) := box36653_15_gram22_leftRows.map Grid.ofRows
private theorem box36653_15_gram22_left_eq : splitChild? row36653Orientation.signs box36653_15_gram22_run0 0 0 5 8 (-127423732327198) false = box36653_15_gram22_left := by decide +kernel

private def box36653_15_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram22_run0 0 0 5 8 (-127423732327198) true).map Grid.toRows)
private def box36653_15_gram22_right : Option (Grid 11) := box36653_15_gram22_rightRows.map Grid.ofRows
private theorem box36653_15_gram22_right_eq : splitChild? row36653Orientation.signs box36653_15_gram22_run0 0 0 5 8 (-127423732327198) true = box36653_15_gram22_right := by decide +kernel

private def box36653_15_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram22_left.bind (run row36653Orientation.signs 2 0x80a5a085))).map Grid.toRows)
private def box36653_15_gram23_run0 : Option (Grid 11) := box36653_15_gram23_run0Rows.map Grid.ofRows
private theorem box36653_15_gram23_run0_eq : (box36653_15_gram22_left.bind (run row36653Orientation.signs 2 0x80a5a085)) = box36653_15_gram23_run0 := by decide +kernel

private theorem box36653_15_gram23_run : box36653_15_gram22_left.bind (run row36653Orientation.signs 2 0x80a5a085) = box36653_15_gram23_run0 :=
  box36653_15_gram23_run0_eq

def box36653_15_gram23 : Tree 11 := .close 2 0x80a5a085
private theorem box36653_15_gram23_checked : box36653_15_gram23.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram22_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram23_run (by decide +kernel)

private def box36653_15_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram22_right.bind (run row36653Orientation.signs 8 0x31a0a380a1803180815050a880a5a085))).map Grid.toRows)
private def box36653_15_gram24_run0 : Option (Grid 11) := box36653_15_gram24_run0Rows.map Grid.ofRows
private theorem box36653_15_gram24_run0_eq : (box36653_15_gram22_right.bind (run row36653Orientation.signs 8 0x31a0a380a1803180815050a880a5a085)) = box36653_15_gram24_run0 := by decide +kernel

private theorem box36653_15_gram24_run : box36653_15_gram22_right.bind (run row36653Orientation.signs 8 0x31a0a380a1803180815050a880a5a085) = box36653_15_gram24_run0 :=
  box36653_15_gram24_run0_eq

def box36653_15_gram24 : Tree 11 := .close 8 0x31a0a380a1803180815050a880a5a085
private theorem box36653_15_gram24_checked : box36653_15_gram24.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram22_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram24_run (by decide +kernel)

def box36653_15_gram22 : Tree 11 := .split 1 0xa083 5 8 (-127423732327198) box36653_15_gram23 box36653_15_gram24
private theorem box36653_15_gram22_checked : box36653_15_gram22.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram20_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram22_run box36653_15_gram22_left_eq box36653_15_gram22_right_eq box36653_15_gram23_checked box36653_15_gram24_checked

def box36653_15_gram20 : Tree 11 := .split 2 0x31202150 0 8 (29194608781758) box36653_15_gram21 box36653_15_gram22
private theorem box36653_15_gram20_checked : box36653_15_gram20.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram16_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram20_run box36653_15_gram20_left_eq box36653_15_gram20_right_eq box36653_15_gram21_checked box36653_15_gram22_checked

def box36653_15_gram16 : Tree 11 := .split 2 0xa052a285 0 5 (78309170554478) box36653_15_gram17 box36653_15_gram20
private theorem box36653_15_gram16_checked : box36653_15_gram16.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram10_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram16_run box36653_15_gram16_left_eq box36653_15_gram16_right_eq box36653_15_gram17_checked box36653_15_gram20_checked

def box36653_15_gram10 : Tree 11 := .split 1 0xa083 5 8 (-151981013213558) box36653_15_gram11 box36653_15_gram16
private theorem box36653_15_gram10_checked : box36653_15_gram10.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram9_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram10_run box36653_15_gram10_left_eq box36653_15_gram10_right_eq box36653_15_gram11_checked box36653_15_gram16_checked

private def box36653_15_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram9_right.bind (run row36653Orientation.signs 1 0xa083))).map Grid.toRows)
private def box36653_15_gram25_run0 : Option (Grid 11) := box36653_15_gram25_run0Rows.map Grid.ofRows
private theorem box36653_15_gram25_run0_eq : (box36653_15_gram9_right.bind (run row36653Orientation.signs 1 0xa083)) = box36653_15_gram25_run0 := by decide +kernel

private theorem box36653_15_gram25_run : box36653_15_gram9_right.bind (run row36653Orientation.signs 1 0xa083) = box36653_15_gram25_run0 :=
  box36653_15_gram25_run0_eq

private def box36653_15_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram25_run0 0 0 5 8 (-151981013213558) false).map Grid.toRows)
private def box36653_15_gram25_left : Option (Grid 11) := box36653_15_gram25_leftRows.map Grid.ofRows
private theorem box36653_15_gram25_left_eq : splitChild? row36653Orientation.signs box36653_15_gram25_run0 0 0 5 8 (-151981013213558) false = box36653_15_gram25_left := by decide +kernel

private def box36653_15_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram25_run0 0 0 5 8 (-151981013213558) true).map Grid.toRows)
private def box36653_15_gram25_right : Option (Grid 11) := box36653_15_gram25_rightRows.map Grid.ofRows
private theorem box36653_15_gram25_right_eq : splitChild? row36653Orientation.signs box36653_15_gram25_run0 0 0 5 8 (-151981013213558) true = box36653_15_gram25_right := by decide +kernel

private def box36653_15_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram25_left.bind (run row36653Orientation.signs 5 0xa285821065a854a88150))).map Grid.toRows)
private def box36653_15_gram26_run0 : Option (Grid 11) := box36653_15_gram26_run0Rows.map Grid.ofRows
private theorem box36653_15_gram26_run0_eq : (box36653_15_gram25_left.bind (run row36653Orientation.signs 5 0xa285821065a854a88150)) = box36653_15_gram26_run0 := by decide +kernel

private theorem box36653_15_gram26_run : box36653_15_gram25_left.bind (run row36653Orientation.signs 5 0xa285821065a854a88150) = box36653_15_gram26_run0 :=
  box36653_15_gram26_run0_eq

private def box36653_15_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram26_run0 0 0 0 5 (78309170554478) false).map Grid.toRows)
private def box36653_15_gram26_left : Option (Grid 11) := box36653_15_gram26_leftRows.map Grid.ofRows
private theorem box36653_15_gram26_left_eq : splitChild? row36653Orientation.signs box36653_15_gram26_run0 0 0 0 5 (78309170554478) false = box36653_15_gram26_left := by decide +kernel

private def box36653_15_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram26_run0 0 0 0 5 (78309170554478) true).map Grid.toRows)
private def box36653_15_gram26_right : Option (Grid 11) := box36653_15_gram26_rightRows.map Grid.ofRows
private theorem box36653_15_gram26_right_eq : splitChild? row36653Orientation.signs box36653_15_gram26_run0 0 0 0 5 (78309170554478) true = box36653_15_gram26_right := by decide +kernel

private def box36653_15_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram26_left.bind (run row36653Orientation.signs 8 0x80a5a054a083a34243804210321054a850a880a540a5a254a054a08385a0318081502150421054a850a880a540a5a054a08385a054a880a5a054a08385a080a540a5a054a052a254421040a5a05240512150))).map Grid.toRows)
private def box36653_15_gram27_run0 : Option (Grid 11) := box36653_15_gram27_run0Rows.map Grid.ofRows
private theorem box36653_15_gram27_run0_eq : (box36653_15_gram26_left.bind (run row36653Orientation.signs 8 0x80a5a054a083a34243804210321054a850a880a540a5a254a054a08385a0318081502150421054a850a880a540a5a054a08385a054a880a5a054a08385a080a540a5a054a052a254421040a5a05240512150)) = box36653_15_gram27_run0 := by decide +kernel

private def box36653_15_gram27_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram27_run0.bind (run row36653Orientation.signs 8 0x80a5a054a083a34243804210321054a850a880a540a5a254a054a08385a0318081502150421054a850a880a540a5a054a08385a054a880a5a054a08385a080a540a5))).map Grid.toRows)
private def box36653_15_gram27_run8 : Option (Grid 11) := box36653_15_gram27_run8Rows.map Grid.ofRows
private theorem box36653_15_gram27_run8_eq : (box36653_15_gram27_run0.bind (run row36653Orientation.signs 8 0x80a5a054a083a34243804210321054a850a880a540a5a254a054a08385a0318081502150421054a850a880a540a5a054a08385a054a880a5a054a08385a080a540a5)) = box36653_15_gram27_run8 := by decide +kernel

private def box36653_15_gram27_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram27_run8.bind (run row36653Orientation.signs 8 0x80a5a054a083a34243804210321054a850a880a540a5a254a054a08385a0318081502150421054a850a880a540a5a054a083))).map Grid.toRows)
private def box36653_15_gram27_run16 : Option (Grid 11) := box36653_15_gram27_run16Rows.map Grid.ofRows
private theorem box36653_15_gram27_run16_eq : (box36653_15_gram27_run8.bind (run row36653Orientation.signs 8 0x80a5a054a083a34243804210321054a850a880a540a5a254a054a08385a0318081502150421054a850a880a540a5a054a083)) = box36653_15_gram27_run16 := by decide +kernel

private def box36653_15_gram27_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram27_run16.bind (run row36653Orientation.signs 8 0x80a5a054a083a34243804210321054a850a880a540a5a254a054a08385a031808150))).map Grid.toRows)
private def box36653_15_gram27_run24 : Option (Grid 11) := box36653_15_gram27_run24Rows.map Grid.ofRows
private theorem box36653_15_gram27_run24_eq : (box36653_15_gram27_run16.bind (run row36653Orientation.signs 8 0x80a5a054a083a34243804210321054a850a880a540a5a254a054a08385a031808150)) = box36653_15_gram27_run24 := by decide +kernel

private def box36653_15_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram27_run24.bind (run row36653Orientation.signs 8 0x80a5a054a083a34243804210321054a850a8))).map Grid.toRows)
private def box36653_15_gram27_run32 : Option (Grid 11) := box36653_15_gram27_run32Rows.map Grid.ofRows
private theorem box36653_15_gram27_run32_eq : (box36653_15_gram27_run24.bind (run row36653Orientation.signs 8 0x80a5a054a083a34243804210321054a850a8)) = box36653_15_gram27_run32 := by decide +kernel

private def box36653_15_gram27_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram27_run32.bind (run row36653Orientation.signs 1 0x80a5))).map Grid.toRows)
private def box36653_15_gram27_run40 : Option (Grid 11) := box36653_15_gram27_run40Rows.map Grid.ofRows
private theorem box36653_15_gram27_run40_eq : (box36653_15_gram27_run32.bind (run row36653Orientation.signs 1 0x80a5)) = box36653_15_gram27_run40 := by decide +kernel

private theorem box36653_15_gram27_run : box36653_15_gram26_left.bind (run row36653Orientation.signs 41 0x80a5a054a083a34243804210321054a850a880a540a5a254a054a08385a0318081502150421054a850a880a540a5a054a08385a054a880a5a054a08385a080a540a5a054a052a254421040a5a05240512150) = box36653_15_gram27_run40 :=
  run_from_eq row36653Orientation.signs 8 33 0x80a5a054a083a34243804210321054a850a880a540a5a254a054a08385a0318081502150421054a850a880a540a5a054a08385a054a880a5a054a08385a080a540a5a054a052a254421040a5a05240512150 box36653_15_gram27_run0_eq (run_from_eq row36653Orientation.signs 8 25 0x80a5a054a083a34243804210321054a850a880a540a5a254a054a08385a0318081502150421054a850a880a540a5a054a08385a054a880a5a054a08385a080a540a5 box36653_15_gram27_run8_eq (run_from_eq row36653Orientation.signs 8 17 0x80a5a054a083a34243804210321054a850a880a540a5a254a054a08385a0318081502150421054a850a880a540a5a054a083 box36653_15_gram27_run16_eq (run_from_eq row36653Orientation.signs 8 9 0x80a5a054a083a34243804210321054a850a880a540a5a254a054a08385a031808150 box36653_15_gram27_run24_eq (run_from_eq row36653Orientation.signs 8 1 0x80a5a054a083a34243804210321054a850a8 box36653_15_gram27_run32_eq (box36653_15_gram27_run40_eq)))))

def box36653_15_gram27 : Tree 11 := .close 41 0x80a5a054a083a34243804210321054a850a880a540a5a254a054a08385a0318081502150421054a850a880a540a5a054a08385a054a880a5a054a08385a080a540a5a054a052a254421040a5a05240512150
private theorem box36653_15_gram27_checked : box36653_15_gram27.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram26_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram27_run (by decide +kernel)

private def box36653_15_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram26_right.bind (run row36653Orientation.signs 6 0xa054a052a285821060522150))).map Grid.toRows)
private def box36653_15_gram28_run0 : Option (Grid 11) := box36653_15_gram28_run0Rows.map Grid.ofRows
private theorem box36653_15_gram28_run0_eq : (box36653_15_gram26_right.bind (run row36653Orientation.signs 6 0xa054a052a285821060522150)) = box36653_15_gram28_run0 := by decide +kernel

private theorem box36653_15_gram28_run : box36653_15_gram26_right.bind (run row36653Orientation.signs 6 0xa054a052a285821060522150) = box36653_15_gram28_run0 :=
  box36653_15_gram28_run0_eq

private def box36653_15_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram28_run0 0 0 0 8 (78309170554478) false).map Grid.toRows)
private def box36653_15_gram28_left : Option (Grid 11) := box36653_15_gram28_leftRows.map Grid.ofRows
private theorem box36653_15_gram28_left_eq : splitChild? row36653Orientation.signs box36653_15_gram28_run0 0 0 0 8 (78309170554478) false = box36653_15_gram28_left := by decide +kernel

private def box36653_15_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram28_run0 0 0 0 8 (78309170554478) true).map Grid.toRows)
private def box36653_15_gram28_right : Option (Grid 11) := box36653_15_gram28_rightRows.map Grid.ofRows
private theorem box36653_15_gram28_right_eq : splitChild? row36653Orientation.signs box36653_15_gram28_run0 0 0 0 8 (78309170554478) true = box36653_15_gram28_right := by decide +kernel

private def box36653_15_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram28_left.bind (run row36653Orientation.signs 8 0xa052a281a250a15081502150a12050a880a5a083a362a680a68282103210a285a085a083318081508210))).map Grid.toRows)
private def box36653_15_gram29_run0 : Option (Grid 11) := box36653_15_gram29_run0Rows.map Grid.ofRows
private theorem box36653_15_gram29_run0_eq : (box36653_15_gram28_left.bind (run row36653Orientation.signs 8 0xa052a281a250a15081502150a12050a880a5a083a362a680a68282103210a285a085a083318081508210)) = box36653_15_gram29_run0 := by decide +kernel

private def box36653_15_gram29_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram29_run0.bind (run row36653Orientation.signs 8 0xa052a281a250a15081502150a12050a880a5a083a362a680a682))).map Grid.toRows)
private def box36653_15_gram29_run8 : Option (Grid 11) := box36653_15_gram29_run8Rows.map Grid.ofRows
private theorem box36653_15_gram29_run8_eq : (box36653_15_gram29_run0.bind (run row36653Orientation.signs 8 0xa052a281a250a15081502150a12050a880a5a083a362a680a682)) = box36653_15_gram29_run8 := by decide +kernel

private def box36653_15_gram29_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram29_run8.bind (run row36653Orientation.signs 5 0xa052a281a250a1508150))).map Grid.toRows)
private def box36653_15_gram29_run16 : Option (Grid 11) := box36653_15_gram29_run16Rows.map Grid.ofRows
private theorem box36653_15_gram29_run16_eq : (box36653_15_gram29_run8.bind (run row36653Orientation.signs 5 0xa052a281a250a1508150)) = box36653_15_gram29_run16 := by decide +kernel

private theorem box36653_15_gram29_run : box36653_15_gram28_left.bind (run row36653Orientation.signs 21 0xa052a281a250a15081502150a12050a880a5a083a362a680a68282103210a285a085a083318081508210) = box36653_15_gram29_run16 :=
  run_from_eq row36653Orientation.signs 8 13 0xa052a281a250a15081502150a12050a880a5a083a362a680a68282103210a285a085a083318081508210 box36653_15_gram29_run0_eq (run_from_eq row36653Orientation.signs 8 5 0xa052a281a250a15081502150a12050a880a5a083a362a680a682 box36653_15_gram29_run8_eq (box36653_15_gram29_run16_eq))

def box36653_15_gram29 : Tree 11 := .close 21 0xa052a281a250a15081502150a12050a880a5a083a362a680a68282103210a285a085a083318081508210
private theorem box36653_15_gram29_checked : box36653_15_gram29.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram28_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram29_run (by decide +kernel)

private def box36653_15_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram28_right.bind (run row36653Orientation.signs 2 0x82108150))).map Grid.toRows)
private def box36653_15_gram30_run0 : Option (Grid 11) := box36653_15_gram30_run0Rows.map Grid.ofRows
private theorem box36653_15_gram30_run0_eq : (box36653_15_gram28_right.bind (run row36653Orientation.signs 2 0x82108150)) = box36653_15_gram30_run0 := by decide +kernel

private theorem box36653_15_gram30_run : box36653_15_gram28_right.bind (run row36653Orientation.signs 2 0x82108150) = box36653_15_gram30_run0 :=
  box36653_15_gram30_run0_eq

private def box36653_15_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram30_run0 0 0 5 8 (-176538294099918) false).map Grid.toRows)
private def box36653_15_gram30_left : Option (Grid 11) := box36653_15_gram30_leftRows.map Grid.ofRows
private theorem box36653_15_gram30_left_eq : splitChild? row36653Orientation.signs box36653_15_gram30_run0 0 0 5 8 (-176538294099918) false = box36653_15_gram30_left := by decide +kernel

private def box36653_15_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram30_run0 0 0 5 8 (-176538294099918) true).map Grid.toRows)
private def box36653_15_gram30_right : Option (Grid 11) := box36653_15_gram30_rightRows.map Grid.ofRows
private theorem box36653_15_gram30_right_eq : splitChild? row36653Orientation.signs box36653_15_gram30_run0 0 0 5 8 (-176538294099918) true = box36653_15_gram30_right := by decide +kernel

private def box36653_15_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram30_left.bind (run row36653Orientation.signs 7 0xa083a360a685a054605265a854a8))).map Grid.toRows)
private def box36653_15_gram31_run0 : Option (Grid 11) := box36653_15_gram31_run0Rows.map Grid.ofRows
private theorem box36653_15_gram31_run0_eq : (box36653_15_gram30_left.bind (run row36653Orientation.signs 7 0xa083a360a685a054605265a854a8)) = box36653_15_gram31_run0 := by decide +kernel

private theorem box36653_15_gram31_run : box36653_15_gram30_left.bind (run row36653Orientation.signs 7 0xa083a360a685a054605265a854a8) = box36653_15_gram31_run0 :=
  box36653_15_gram31_run0_eq

def box36653_15_gram31 : Tree 11 := .close 7 0xa083a360a685a054605265a854a8
private theorem box36653_15_gram31_checked : box36653_15_gram31.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram30_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram31_run (by decide +kernel)

private def box36653_15_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram30_right.bind (run row36653Orientation.signs 7 0x50a880a5a085a083a386a6856582))).map Grid.toRows)
private def box36653_15_gram32_run0 : Option (Grid 11) := box36653_15_gram32_run0Rows.map Grid.ofRows
private theorem box36653_15_gram32_run0_eq : (box36653_15_gram30_right.bind (run row36653Orientation.signs 7 0x50a880a5a085a083a386a6856582)) = box36653_15_gram32_run0 := by decide +kernel

private theorem box36653_15_gram32_run : box36653_15_gram30_right.bind (run row36653Orientation.signs 7 0x50a880a5a085a083a386a6856582) = box36653_15_gram32_run0 :=
  box36653_15_gram32_run0_eq

def box36653_15_gram32 : Tree 11 := .close 7 0x50a880a5a085a083a386a6856582
private theorem box36653_15_gram32_checked : box36653_15_gram32.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram30_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram32_run (by decide +kernel)

def box36653_15_gram30 : Tree 11 := .split 2 0x82108150 5 8 (-176538294099918) box36653_15_gram31 box36653_15_gram32
private theorem box36653_15_gram30_checked : box36653_15_gram30.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram28_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram30_run box36653_15_gram30_left_eq box36653_15_gram30_right_eq box36653_15_gram31_checked box36653_15_gram32_checked

def box36653_15_gram28 : Tree 11 := .split 6 0xa054a052a285821060522150 0 8 (78309170554478) box36653_15_gram29 box36653_15_gram30
private theorem box36653_15_gram28_checked : box36653_15_gram28.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram26_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram28_run box36653_15_gram28_left_eq box36653_15_gram28_right_eq box36653_15_gram29_checked box36653_15_gram30_checked

def box36653_15_gram26 : Tree 11 := .split 5 0xa285821065a854a88150 0 5 (78309170554478) box36653_15_gram27 box36653_15_gram28
private theorem box36653_15_gram26_checked : box36653_15_gram26.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram25_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram26_run box36653_15_gram26_left_eq box36653_15_gram26_right_eq box36653_15_gram27_checked box36653_15_gram28_checked

private theorem box36653_15_gram33_run : box36653_15_gram25_right.bind (run row36653Orientation.signs 0 0x0) = box36653_15_gram25_right :=
  run_from_zero row36653Orientation.signs 0 box36653_15_gram25_right

private def box36653_15_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram25_right 0 0 0 5 (78309170554478) false).map Grid.toRows)
private def box36653_15_gram33_left : Option (Grid 11) := box36653_15_gram33_leftRows.map Grid.ofRows
private theorem box36653_15_gram33_left_eq : splitChild? row36653Orientation.signs box36653_15_gram25_right 0 0 0 5 (78309170554478) false = box36653_15_gram33_left := by decide +kernel

private def box36653_15_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram25_right 0 0 0 5 (78309170554478) true).map Grid.toRows)
private def box36653_15_gram33_right : Option (Grid 11) := box36653_15_gram33_rightRows.map Grid.ofRows
private theorem box36653_15_gram33_right_eq : splitChild? row36653Orientation.signs box36653_15_gram25_right 0 0 0 5 (78309170554478) true = box36653_15_gram33_right := by decide +kernel

private def box36653_15_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram33_left.bind (run row36653Orientation.signs 1 0x8150))).map Grid.toRows)
private def box36653_15_gram34_run0 : Option (Grid 11) := box36653_15_gram34_run0Rows.map Grid.ofRows
private theorem box36653_15_gram34_run0_eq : (box36653_15_gram33_left.bind (run row36653Orientation.signs 1 0x8150)) = box36653_15_gram34_run0 := by decide +kernel

private theorem box36653_15_gram34_run : box36653_15_gram33_left.bind (run row36653Orientation.signs 1 0x8150) = box36653_15_gram34_run0 :=
  box36653_15_gram34_run0_eq

private def box36653_15_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram34_run0 0 0 0 8 (78309170554478) false).map Grid.toRows)
private def box36653_15_gram34_left : Option (Grid 11) := box36653_15_gram34_leftRows.map Grid.ofRows
private theorem box36653_15_gram34_left_eq : splitChild? row36653Orientation.signs box36653_15_gram34_run0 0 0 0 8 (78309170554478) false = box36653_15_gram34_left := by decide +kernel

private def box36653_15_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram34_run0 0 0 0 8 (78309170554478) true).map Grid.toRows)
private def box36653_15_gram34_right : Option (Grid 11) := box36653_15_gram34_rightRows.map Grid.ofRows
private theorem box36653_15_gram34_right_eq : splitChild? row36653Orientation.signs box36653_15_gram34_run0 0 0 0 8 (78309170554478) true = box36653_15_gram34_right := by decide +kernel

private def box36653_15_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram34_left.bind (run row36653Orientation.signs 5 0x80a5a085a052a2858210))).map Grid.toRows)
private def box36653_15_gram35_run0 : Option (Grid 11) := box36653_15_gram35_run0Rows.map Grid.ofRows
private theorem box36653_15_gram35_run0_eq : (box36653_15_gram34_left.bind (run row36653Orientation.signs 5 0x80a5a085a052a2858210)) = box36653_15_gram35_run0 := by decide +kernel

private theorem box36653_15_gram35_run : box36653_15_gram34_left.bind (run row36653Orientation.signs 5 0x80a5a085a052a2858210) = box36653_15_gram35_run0 :=
  box36653_15_gram35_run0_eq

def box36653_15_gram35 : Tree 11 := .close 5 0x80a5a085a052a2858210
private theorem box36653_15_gram35_checked : box36653_15_gram35.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram34_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram35_run (by decide +kernel)

private def box36653_15_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram34_right.bind (run row36653Orientation.signs 3 0xa052a2858210))).map Grid.toRows)
private def box36653_15_gram36_run0 : Option (Grid 11) := box36653_15_gram36_run0Rows.map Grid.ofRows
private theorem box36653_15_gram36_run0_eq : (box36653_15_gram34_right.bind (run row36653Orientation.signs 3 0xa052a2858210)) = box36653_15_gram36_run0 := by decide +kernel

private theorem box36653_15_gram36_run : box36653_15_gram34_right.bind (run row36653Orientation.signs 3 0xa052a2858210) = box36653_15_gram36_run0 :=
  box36653_15_gram36_run0_eq

private def box36653_15_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram36_run0 0 0 5 8 (-127423732327198) false).map Grid.toRows)
private def box36653_15_gram36_left : Option (Grid 11) := box36653_15_gram36_leftRows.map Grid.ofRows
private theorem box36653_15_gram36_left_eq : splitChild? row36653Orientation.signs box36653_15_gram36_run0 0 0 5 8 (-127423732327198) false = box36653_15_gram36_left := by decide +kernel

private def box36653_15_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram36_run0 0 0 5 8 (-127423732327198) true).map Grid.toRows)
private def box36653_15_gram36_right : Option (Grid 11) := box36653_15_gram36_rightRows.map Grid.ofRows
private theorem box36653_15_gram36_right_eq : splitChild? row36653Orientation.signs box36653_15_gram36_run0 0 0 5 8 (-127423732327198) true = box36653_15_gram36_right := by decide +kernel

private def box36653_15_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram36_left.bind (run row36653Orientation.signs 2 0x80a5a085))).map Grid.toRows)
private def box36653_15_gram37_run0 : Option (Grid 11) := box36653_15_gram37_run0Rows.map Grid.ofRows
private theorem box36653_15_gram37_run0_eq : (box36653_15_gram36_left.bind (run row36653Orientation.signs 2 0x80a5a085)) = box36653_15_gram37_run0 := by decide +kernel

private theorem box36653_15_gram37_run : box36653_15_gram36_left.bind (run row36653Orientation.signs 2 0x80a5a085) = box36653_15_gram37_run0 :=
  box36653_15_gram37_run0_eq

def box36653_15_gram37 : Tree 11 := .close 2 0x80a5a085
private theorem box36653_15_gram37_checked : box36653_15_gram37.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram36_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram37_run (by decide +kernel)

private def box36653_15_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram36_right.bind (run row36653Orientation.signs 2 0x80a5a085))).map Grid.toRows)
private def box36653_15_gram38_run0 : Option (Grid 11) := box36653_15_gram38_run0Rows.map Grid.ofRows
private theorem box36653_15_gram38_run0_eq : (box36653_15_gram36_right.bind (run row36653Orientation.signs 2 0x80a5a085)) = box36653_15_gram38_run0 := by decide +kernel

private theorem box36653_15_gram38_run : box36653_15_gram36_right.bind (run row36653Orientation.signs 2 0x80a5a085) = box36653_15_gram38_run0 :=
  box36653_15_gram38_run0_eq

def box36653_15_gram38 : Tree 11 := .close 2 0x80a5a085
private theorem box36653_15_gram38_checked : box36653_15_gram38.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram36_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram38_run (by decide +kernel)

def box36653_15_gram36 : Tree 11 := .split 3 0xa052a2858210 5 8 (-127423732327198) box36653_15_gram37 box36653_15_gram38
private theorem box36653_15_gram36_checked : box36653_15_gram36.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram34_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram36_run box36653_15_gram36_left_eq box36653_15_gram36_right_eq box36653_15_gram37_checked box36653_15_gram38_checked

def box36653_15_gram34 : Tree 11 := .split 1 0x8150 0 8 (78309170554478) box36653_15_gram35 box36653_15_gram36
private theorem box36653_15_gram34_checked : box36653_15_gram34.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram33_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram34_run box36653_15_gram34_left_eq box36653_15_gram34_right_eq box36653_15_gram35_checked box36653_15_gram36_checked

private theorem box36653_15_gram39_run : box36653_15_gram33_right.bind (run row36653Orientation.signs 0 0x0) = box36653_15_gram33_right :=
  run_from_zero row36653Orientation.signs 0 box36653_15_gram33_right

private def box36653_15_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram33_right 0 0 0 8 (78309170554478) false).map Grid.toRows)
private def box36653_15_gram39_left : Option (Grid 11) := box36653_15_gram39_leftRows.map Grid.ofRows
private theorem box36653_15_gram39_left_eq : splitChild? row36653Orientation.signs box36653_15_gram33_right 0 0 0 8 (78309170554478) false = box36653_15_gram39_left := by decide +kernel

private def box36653_15_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram33_right 0 0 0 8 (78309170554478) true).map Grid.toRows)
private def box36653_15_gram39_right : Option (Grid 11) := box36653_15_gram39_rightRows.map Grid.ofRows
private theorem box36653_15_gram39_right_eq : splitChild? row36653Orientation.signs box36653_15_gram33_right 0 0 0 8 (78309170554478) true = box36653_15_gram39_right := by decide +kernel

private def box36653_15_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram39_left.bind (run row36653Orientation.signs 4 0xa052a2858210a083))).map Grid.toRows)
private def box36653_15_gram40_run0 : Option (Grid 11) := box36653_15_gram40_run0Rows.map Grid.ofRows
private theorem box36653_15_gram40_run0_eq : (box36653_15_gram39_left.bind (run row36653Orientation.signs 4 0xa052a2858210a083)) = box36653_15_gram40_run0 := by decide +kernel

private theorem box36653_15_gram40_run : box36653_15_gram39_left.bind (run row36653Orientation.signs 4 0xa052a2858210a083) = box36653_15_gram40_run0 :=
  box36653_15_gram40_run0_eq

private def box36653_15_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram40_run0 0 0 5 8 (-127423732327198) false).map Grid.toRows)
private def box36653_15_gram40_left : Option (Grid 11) := box36653_15_gram40_leftRows.map Grid.ofRows
private theorem box36653_15_gram40_left_eq : splitChild? row36653Orientation.signs box36653_15_gram40_run0 0 0 5 8 (-127423732327198) false = box36653_15_gram40_left := by decide +kernel

private def box36653_15_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram40_run0 0 0 5 8 (-127423732327198) true).map Grid.toRows)
private def box36653_15_gram40_right : Option (Grid 11) := box36653_15_gram40_rightRows.map Grid.ofRows
private theorem box36653_15_gram40_right_eq : splitChild? row36653Orientation.signs box36653_15_gram40_run0 0 0 5 8 (-127423732327198) true = box36653_15_gram40_right := by decide +kernel

private def box36653_15_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram40_left.bind (run row36653Orientation.signs 2 0x80a5a085))).map Grid.toRows)
private def box36653_15_gram41_run0 : Option (Grid 11) := box36653_15_gram41_run0Rows.map Grid.ofRows
private theorem box36653_15_gram41_run0_eq : (box36653_15_gram40_left.bind (run row36653Orientation.signs 2 0x80a5a085)) = box36653_15_gram41_run0 := by decide +kernel

private theorem box36653_15_gram41_run : box36653_15_gram40_left.bind (run row36653Orientation.signs 2 0x80a5a085) = box36653_15_gram41_run0 :=
  box36653_15_gram41_run0_eq

def box36653_15_gram41 : Tree 11 := .close 2 0x80a5a085
private theorem box36653_15_gram41_checked : box36653_15_gram41.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram40_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram41_run (by decide +kernel)

private def box36653_15_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram40_right.bind (run row36653Orientation.signs 2 0x80a5a085))).map Grid.toRows)
private def box36653_15_gram42_run0 : Option (Grid 11) := box36653_15_gram42_run0Rows.map Grid.ofRows
private theorem box36653_15_gram42_run0_eq : (box36653_15_gram40_right.bind (run row36653Orientation.signs 2 0x80a5a085)) = box36653_15_gram42_run0 := by decide +kernel

private theorem box36653_15_gram42_run : box36653_15_gram40_right.bind (run row36653Orientation.signs 2 0x80a5a085) = box36653_15_gram42_run0 :=
  box36653_15_gram42_run0_eq

def box36653_15_gram42 : Tree 11 := .close 2 0x80a5a085
private theorem box36653_15_gram42_checked : box36653_15_gram42.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram40_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram42_run (by decide +kernel)

def box36653_15_gram40 : Tree 11 := .split 4 0xa052a2858210a083 5 8 (-127423732327198) box36653_15_gram41 box36653_15_gram42
private theorem box36653_15_gram40_checked : box36653_15_gram40.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram39_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram40_run box36653_15_gram40_left_eq box36653_15_gram40_right_eq box36653_15_gram41_checked box36653_15_gram42_checked

private def box36653_15_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram39_right.bind (run row36653Orientation.signs 5 0xa052a2858210a0838150))).map Grid.toRows)
private def box36653_15_gram43_run0 : Option (Grid 11) := box36653_15_gram43_run0Rows.map Grid.ofRows
private theorem box36653_15_gram43_run0_eq : (box36653_15_gram39_right.bind (run row36653Orientation.signs 5 0xa052a2858210a0838150)) = box36653_15_gram43_run0 := by decide +kernel

private theorem box36653_15_gram43_run : box36653_15_gram39_right.bind (run row36653Orientation.signs 5 0xa052a2858210a0838150) = box36653_15_gram43_run0 :=
  box36653_15_gram43_run0_eq

private def box36653_15_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram43_run0 0 0 5 8 (-127423732327198) false).map Grid.toRows)
private def box36653_15_gram43_left : Option (Grid 11) := box36653_15_gram43_leftRows.map Grid.ofRows
private theorem box36653_15_gram43_left_eq : splitChild? row36653Orientation.signs box36653_15_gram43_run0 0 0 5 8 (-127423732327198) false = box36653_15_gram43_left := by decide +kernel

private def box36653_15_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram43_run0 0 0 5 8 (-127423732327198) true).map Grid.toRows)
private def box36653_15_gram43_right : Option (Grid 11) := box36653_15_gram43_rightRows.map Grid.ofRows
private theorem box36653_15_gram43_right_eq : splitChild? row36653Orientation.signs box36653_15_gram43_run0 0 0 5 8 (-127423732327198) true = box36653_15_gram43_right := by decide +kernel

private def box36653_15_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram43_left.bind (run row36653Orientation.signs 8 0xa32132a0a380a18031808150215050a880a5a285a085))).map Grid.toRows)
private def box36653_15_gram44_run0 : Option (Grid 11) := box36653_15_gram44_run0Rows.map Grid.ofRows
private theorem box36653_15_gram44_run0_eq : (box36653_15_gram43_left.bind (run row36653Orientation.signs 8 0xa32132a0a380a18031808150215050a880a5a285a085)) = box36653_15_gram44_run0 := by decide +kernel

private def box36653_15_gram44_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram44_run0.bind (run row36653Orientation.signs 3 0xa32132a0a380))).map Grid.toRows)
private def box36653_15_gram44_run8 : Option (Grid 11) := box36653_15_gram44_run8Rows.map Grid.ofRows
private theorem box36653_15_gram44_run8_eq : (box36653_15_gram44_run0.bind (run row36653Orientation.signs 3 0xa32132a0a380)) = box36653_15_gram44_run8 := by decide +kernel

private theorem box36653_15_gram44_run : box36653_15_gram43_left.bind (run row36653Orientation.signs 11 0xa32132a0a380a18031808150215050a880a5a285a085) = box36653_15_gram44_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0xa32132a0a380a18031808150215050a880a5a285a085 box36653_15_gram44_run0_eq (box36653_15_gram44_run8_eq)

def box36653_15_gram44 : Tree 11 := .close 11 0xa32132a0a380a18031808150215050a880a5a285a085
private theorem box36653_15_gram44_checked : box36653_15_gram44.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram43_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram44_run (by decide +kernel)

private def box36653_15_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram43_right.bind (run row36653Orientation.signs 2 0x80a5a085))).map Grid.toRows)
private def box36653_15_gram45_run0 : Option (Grid 11) := box36653_15_gram45_run0Rows.map Grid.ofRows
private theorem box36653_15_gram45_run0_eq : (box36653_15_gram43_right.bind (run row36653Orientation.signs 2 0x80a5a085)) = box36653_15_gram45_run0 := by decide +kernel

private theorem box36653_15_gram45_run : box36653_15_gram43_right.bind (run row36653Orientation.signs 2 0x80a5a085) = box36653_15_gram45_run0 :=
  box36653_15_gram45_run0_eq

def box36653_15_gram45 : Tree 11 := .close 2 0x80a5a085
private theorem box36653_15_gram45_checked : box36653_15_gram45.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram43_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram45_run (by decide +kernel)

def box36653_15_gram43 : Tree 11 := .split 5 0xa052a2858210a0838150 5 8 (-127423732327198) box36653_15_gram44 box36653_15_gram45
private theorem box36653_15_gram43_checked : box36653_15_gram43.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram39_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram43_run box36653_15_gram43_left_eq box36653_15_gram43_right_eq box36653_15_gram44_checked box36653_15_gram45_checked

def box36653_15_gram39 : Tree 11 := .split 0 0x0 0 8 (78309170554478) box36653_15_gram40 box36653_15_gram43
private theorem box36653_15_gram39_checked : box36653_15_gram39.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram33_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram39_run box36653_15_gram39_left_eq box36653_15_gram39_right_eq box36653_15_gram40_checked box36653_15_gram43_checked

def box36653_15_gram33 : Tree 11 := .split 0 0x0 0 5 (78309170554478) box36653_15_gram34 box36653_15_gram39
private theorem box36653_15_gram33_checked : box36653_15_gram33.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram25_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram33_run box36653_15_gram33_left_eq box36653_15_gram33_right_eq box36653_15_gram34_checked box36653_15_gram39_checked

def box36653_15_gram25 : Tree 11 := .split 1 0xa083 5 8 (-151981013213558) box36653_15_gram26 box36653_15_gram33
private theorem box36653_15_gram25_checked : box36653_15_gram25.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram9_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram25_run box36653_15_gram25_left_eq box36653_15_gram25_right_eq box36653_15_gram26_checked box36653_15_gram33_checked

def box36653_15_gram9 : Tree 11 := .split 1 0x2150 0 8 (53751889668118) box36653_15_gram10 box36653_15_gram25
private theorem box36653_15_gram9_checked : box36653_15_gram9.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram3_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram9_run box36653_15_gram9_left_eq box36653_15_gram9_right_eq box36653_15_gram10_checked box36653_15_gram25_checked

def box36653_15_gram3 : Tree 11 := .split 0 0x0 0 5 (53751889668118) box36653_15_gram4 box36653_15_gram9
private theorem box36653_15_gram3_checked : box36653_15_gram3.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram2_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram3_run box36653_15_gram3_left_eq box36653_15_gram3_right_eq box36653_15_gram4_checked box36653_15_gram9_checked

private theorem box36653_15_gram46_run : box36653_15_gram2_right.bind (run row36653Orientation.signs 0 0x0) = box36653_15_gram2_right :=
  run_from_zero row36653Orientation.signs 0 box36653_15_gram2_right

private def box36653_15_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram2_right 0 0 0 5 (53751889668118) false).map Grid.toRows)
private def box36653_15_gram46_left : Option (Grid 11) := box36653_15_gram46_leftRows.map Grid.ofRows
private theorem box36653_15_gram46_left_eq : splitChild? row36653Orientation.signs box36653_15_gram2_right 0 0 0 5 (53751889668118) false = box36653_15_gram46_left := by decide +kernel

private def box36653_15_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram2_right 0 0 0 5 (53751889668118) true).map Grid.toRows)
private def box36653_15_gram46_right : Option (Grid 11) := box36653_15_gram46_rightRows.map Grid.ofRows
private theorem box36653_15_gram46_right_eq : splitChild? row36653Orientation.signs box36653_15_gram2_right 0 0 0 5 (53751889668118) true = box36653_15_gram46_right := by decide +kernel

private def box36653_15_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram46_left.bind (run row36653Orientation.signs 3 0x502121505320))).map Grid.toRows)
private def box36653_15_gram47_run0 : Option (Grid 11) := box36653_15_gram47_run0Rows.map Grid.ofRows
private theorem box36653_15_gram47_run0_eq : (box36653_15_gram46_left.bind (run row36653Orientation.signs 3 0x502121505320)) = box36653_15_gram47_run0 := by decide +kernel

private theorem box36653_15_gram47_run : box36653_15_gram46_left.bind (run row36653Orientation.signs 3 0x502121505320) = box36653_15_gram47_run0 :=
  box36653_15_gram47_run0_eq

private def box36653_15_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram47_run0 0 0 0 8 (53751889668118) false).map Grid.toRows)
private def box36653_15_gram47_left : Option (Grid 11) := box36653_15_gram47_leftRows.map Grid.ofRows
private theorem box36653_15_gram47_left_eq : splitChild? row36653Orientation.signs box36653_15_gram47_run0 0 0 0 8 (53751889668118) false = box36653_15_gram47_left := by decide +kernel

private def box36653_15_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram47_run0 0 0 0 8 (53751889668118) true).map Grid.toRows)
private def box36653_15_gram47_right : Option (Grid 11) := box36653_15_gram47_rightRows.map Grid.ofRows
private theorem box36653_15_gram47_right_eq : splitChild? row36653Orientation.signs box36653_15_gram47_run0 0 0 0 8 (53751889668118) true = box36653_15_gram47_right := by decide +kernel

private def box36653_15_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram47_left.bind (run row36653Orientation.signs 8 0xa3426532425154a0a052405153203210a2854081318081508230813031203210502131808150215031203210a0835021318021503120))).map Grid.toRows)
private def box36653_15_gram48_run0 : Option (Grid 11) := box36653_15_gram48_run0Rows.map Grid.ofRows
private theorem box36653_15_gram48_run0_eq : (box36653_15_gram47_left.bind (run row36653Orientation.signs 8 0xa3426532425154a0a052405153203210a2854081318081508230813031203210502131808150215031203210a0835021318021503120)) = box36653_15_gram48_run0 := by decide +kernel

private def box36653_15_gram48_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram48_run0.bind (run row36653Orientation.signs 8 0xa3426532425154a0a052405153203210a2854081318081508230813031203210502131808150))).map Grid.toRows)
private def box36653_15_gram48_run8 : Option (Grid 11) := box36653_15_gram48_run8Rows.map Grid.ofRows
private theorem box36653_15_gram48_run8_eq : (box36653_15_gram48_run0.bind (run row36653Orientation.signs 8 0xa3426532425154a0a052405153203210a2854081318081508230813031203210502131808150)) = box36653_15_gram48_run8 := by decide +kernel

private def box36653_15_gram48_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram48_run8.bind (run row36653Orientation.signs 8 0xa3426532425154a0a052405153203210a28540813180))).map Grid.toRows)
private def box36653_15_gram48_run16 : Option (Grid 11) := box36653_15_gram48_run16Rows.map Grid.ofRows
private theorem box36653_15_gram48_run16_eq : (box36653_15_gram48_run8.bind (run row36653Orientation.signs 8 0xa3426532425154a0a052405153203210a28540813180)) = box36653_15_gram48_run16 := by decide +kernel

private def box36653_15_gram48_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram48_run16.bind (run row36653Orientation.signs 3 0xa34265324251))).map Grid.toRows)
private def box36653_15_gram48_run24 : Option (Grid 11) := box36653_15_gram48_run24Rows.map Grid.ofRows
private theorem box36653_15_gram48_run24_eq : (box36653_15_gram48_run16.bind (run row36653Orientation.signs 3 0xa34265324251)) = box36653_15_gram48_run24 := by decide +kernel

private theorem box36653_15_gram48_run : box36653_15_gram47_left.bind (run row36653Orientation.signs 27 0xa3426532425154a0a052405153203210a2854081318081508230813031203210502131808150215031203210a0835021318021503120) = box36653_15_gram48_run24 :=
  run_from_eq row36653Orientation.signs 8 19 0xa3426532425154a0a052405153203210a2854081318081508230813031203210502131808150215031203210a0835021318021503120 box36653_15_gram48_run0_eq (run_from_eq row36653Orientation.signs 8 11 0xa3426532425154a0a052405153203210a2854081318081508230813031203210502131808150 box36653_15_gram48_run8_eq (run_from_eq row36653Orientation.signs 8 3 0xa3426532425154a0a052405153203210a28540813180 box36653_15_gram48_run16_eq (box36653_15_gram48_run24_eq)))

private def box36653_15_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram48_run24 0 0 5 8 (-54901459557402) false).map Grid.toRows)
private def box36653_15_gram48_left : Option (Grid 11) := box36653_15_gram48_leftRows.map Grid.ofRows
private theorem box36653_15_gram48_left_eq : splitChild? row36653Orientation.signs box36653_15_gram48_run24 0 0 5 8 (-54901459557402) false = box36653_15_gram48_left := by decide +kernel

private def box36653_15_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram48_run24 0 0 5 8 (-54901459557402) true).map Grid.toRows)
private def box36653_15_gram48_right : Option (Grid 11) := box36653_15_gram48_rightRows.map Grid.ofRows
private theorem box36653_15_gram48_right_eq : splitChild? row36653Orientation.signs box36653_15_gram48_run24 0 0 5 8 (-54901459557402) true = box36653_15_gram48_right := by decide +kernel

private def box36653_15_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram48_left.bind (run row36653Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box36653_15_gram49_run0 : Option (Grid 11) := box36653_15_gram49_run0Rows.map Grid.ofRows
private theorem box36653_15_gram49_run0_eq : (box36653_15_gram48_left.bind (run row36653Orientation.signs 1 0x53a8)) = box36653_15_gram49_run0 := by decide +kernel

private theorem box36653_15_gram49_run : box36653_15_gram48_left.bind (run row36653Orientation.signs 1 0x53a8) = box36653_15_gram49_run0 :=
  box36653_15_gram49_run0_eq

def box36653_15_gram49 : Tree 11 := .close 1 0x53a8
private theorem box36653_15_gram49_checked : box36653_15_gram49.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram48_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram49_run (by decide +kernel)

private def box36653_15_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram48_right.bind (run row36653Orientation.signs 2 0x85626580))).map Grid.toRows)
private def box36653_15_gram50_run0 : Option (Grid 11) := box36653_15_gram50_run0Rows.map Grid.ofRows
private theorem box36653_15_gram50_run0_eq : (box36653_15_gram48_right.bind (run row36653Orientation.signs 2 0x85626580)) = box36653_15_gram50_run0 := by decide +kernel

private theorem box36653_15_gram50_run : box36653_15_gram48_right.bind (run row36653Orientation.signs 2 0x85626580) = box36653_15_gram50_run0 :=
  box36653_15_gram50_run0_eq

def box36653_15_gram50 : Tree 11 := .close 2 0x85626580
private theorem box36653_15_gram50_checked : box36653_15_gram50.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram48_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram50_run (by decide +kernel)

def box36653_15_gram48 : Tree 11 := .split 27 0xa3426532425154a0a052405153203210a2854081318081508230813031203210502131808150215031203210a0835021318021503120 5 8 (-54901459557402) box36653_15_gram49 box36653_15_gram50
private theorem box36653_15_gram48_checked : box36653_15_gram48.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram47_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram48_run box36653_15_gram48_left_eq box36653_15_gram48_right_eq box36653_15_gram49_checked box36653_15_gram50_checked

private def box36653_15_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram47_right.bind (run row36653Orientation.signs 3 0x502121503120))).map Grid.toRows)
private def box36653_15_gram51_run0 : Option (Grid 11) := box36653_15_gram51_run0Rows.map Grid.ofRows
private theorem box36653_15_gram51_run0_eq : (box36653_15_gram47_right.bind (run row36653Orientation.signs 3 0x502121503120)) = box36653_15_gram51_run0 := by decide +kernel

private theorem box36653_15_gram51_run : box36653_15_gram47_right.bind (run row36653Orientation.signs 3 0x502121503120) = box36653_15_gram51_run0 :=
  box36653_15_gram51_run0_eq

private def box36653_15_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram51_run0 0 0 5 8 (-53751889668118) false).map Grid.toRows)
private def box36653_15_gram51_left : Option (Grid 11) := box36653_15_gram51_leftRows.map Grid.ofRows
private theorem box36653_15_gram51_left_eq : splitChild? row36653Orientation.signs box36653_15_gram51_run0 0 0 5 8 (-53751889668118) false = box36653_15_gram51_left := by decide +kernel

private def box36653_15_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram51_run0 0 0 5 8 (-53751889668118) true).map Grid.toRows)
private def box36653_15_gram51_right : Option (Grid 11) := box36653_15_gram51_rightRows.map Grid.ofRows
private theorem box36653_15_gram51_right_eq : splitChild? row36653Orientation.signs box36653_15_gram51_run0 0 0 5 8 (-53751889668118) true = box36653_15_gram51_right := by decide +kernel

private def box36653_15_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram51_left.bind (run row36653Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box36653_15_gram52_run0 : Option (Grid 11) := box36653_15_gram52_run0Rows.map Grid.ofRows
private theorem box36653_15_gram52_run0_eq : (box36653_15_gram51_left.bind (run row36653Orientation.signs 1 0x53a8)) = box36653_15_gram52_run0 := by decide +kernel

private theorem box36653_15_gram52_run : box36653_15_gram51_left.bind (run row36653Orientation.signs 1 0x53a8) = box36653_15_gram52_run0 :=
  box36653_15_gram52_run0_eq

private def box36653_15_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram52_run0 0 0 0 8 (78309170554478) false).map Grid.toRows)
private def box36653_15_gram52_left : Option (Grid 11) := box36653_15_gram52_leftRows.map Grid.ofRows
private theorem box36653_15_gram52_left_eq : splitChild? row36653Orientation.signs box36653_15_gram52_run0 0 0 0 8 (78309170554478) false = box36653_15_gram52_left := by decide +kernel

private def box36653_15_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram52_run0 0 0 0 8 (78309170554478) true).map Grid.toRows)
private def box36653_15_gram52_right : Option (Grid 11) := box36653_15_gram52_rightRows.map Grid.ofRows
private theorem box36653_15_gram52_right_eq : splitChild? row36653Orientation.signs box36653_15_gram52_run0 0 0 0 8 (78309170554478) true = box36653_15_gram52_right := by decide +kernel

private def box36653_15_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram52_left.bind (run row36653Orientation.signs 4 0x853053a8a3855380))).map Grid.toRows)
private def box36653_15_gram53_run0 : Option (Grid 11) := box36653_15_gram53_run0Rows.map Grid.ofRows
private theorem box36653_15_gram53_run0_eq : (box36653_15_gram52_left.bind (run row36653Orientation.signs 4 0x853053a8a3855380)) = box36653_15_gram53_run0 := by decide +kernel

private theorem box36653_15_gram53_run : box36653_15_gram52_left.bind (run row36653Orientation.signs 4 0x853053a8a3855380) = box36653_15_gram53_run0 :=
  box36653_15_gram53_run0_eq

def box36653_15_gram53 : Tree 11 := .close 4 0x853053a8a3855380
private theorem box36653_15_gram53_checked : box36653_15_gram53.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram52_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram53_run (by decide +kernel)

private def box36653_15_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram52_right.bind (run row36653Orientation.signs 3 0x805353808530))).map Grid.toRows)
private def box36653_15_gram54_run0 : Option (Grid 11) := box36653_15_gram54_run0Rows.map Grid.ofRows
private theorem box36653_15_gram54_run0_eq : (box36653_15_gram52_right.bind (run row36653Orientation.signs 3 0x805353808530)) = box36653_15_gram54_run0 := by decide +kernel

private theorem box36653_15_gram54_run : box36653_15_gram52_right.bind (run row36653Orientation.signs 3 0x805353808530) = box36653_15_gram54_run0 :=
  box36653_15_gram54_run0_eq

def box36653_15_gram54 : Tree 11 := .close 3 0x805353808530
private theorem box36653_15_gram54_checked : box36653_15_gram54.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram52_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram54_run (by decide +kernel)

def box36653_15_gram52 : Tree 11 := .split 1 0x53a8 0 8 (78309170554478) box36653_15_gram53 box36653_15_gram54
private theorem box36653_15_gram52_checked : box36653_15_gram52.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram51_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram52_run box36653_15_gram52_left_eq box36653_15_gram52_right_eq box36653_15_gram53_checked box36653_15_gram54_checked

private def box36653_15_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram51_right.bind (run row36653Orientation.signs 8 0x40a54085a083a34254a14251a0514051548043803250321053a8a1854081538031808150))).map Grid.toRows)
private def box36653_15_gram55_run0 : Option (Grid 11) := box36653_15_gram55_run0Rows.map Grid.ofRows
private theorem box36653_15_gram55_run0_eq : (box36653_15_gram51_right.bind (run row36653Orientation.signs 8 0x40a54085a083a34254a14251a0514051548043803250321053a8a1854081538031808150)) = box36653_15_gram55_run0 := by decide +kernel

private def box36653_15_gram55_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram55_run0.bind (run row36653Orientation.signs 8 0x40a54085a083a34254a14251a051405154804380))).map Grid.toRows)
private def box36653_15_gram55_run8 : Option (Grid 11) := box36653_15_gram55_run8Rows.map Grid.ofRows
private theorem box36653_15_gram55_run8_eq : (box36653_15_gram55_run0.bind (run row36653Orientation.signs 8 0x40a54085a083a34254a14251a051405154804380)) = box36653_15_gram55_run8 := by decide +kernel

private def box36653_15_gram55_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram55_run8.bind (run row36653Orientation.signs 2 0x40a54085))).map Grid.toRows)
private def box36653_15_gram55_run16 : Option (Grid 11) := box36653_15_gram55_run16Rows.map Grid.ofRows
private theorem box36653_15_gram55_run16_eq : (box36653_15_gram55_run8.bind (run row36653Orientation.signs 2 0x40a54085)) = box36653_15_gram55_run16 := by decide +kernel

private theorem box36653_15_gram55_run : box36653_15_gram51_right.bind (run row36653Orientation.signs 18 0x40a54085a083a34254a14251a0514051548043803250321053a8a1854081538031808150) = box36653_15_gram55_run16 :=
  run_from_eq row36653Orientation.signs 8 10 0x40a54085a083a34254a14251a0514051548043803250321053a8a1854081538031808150 box36653_15_gram55_run0_eq (run_from_eq row36653Orientation.signs 8 2 0x40a54085a083a34254a14251a051405154804380 box36653_15_gram55_run8_eq (box36653_15_gram55_run16_eq))

def box36653_15_gram55 : Tree 11 := .close 18 0x40a54085a083a34254a14251a0514051548043803250321053a8a1854081538031808150
private theorem box36653_15_gram55_checked : box36653_15_gram55.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram51_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram55_run (by decide +kernel)

def box36653_15_gram51 : Tree 11 := .split 3 0x502121503120 5 8 (-53751889668118) box36653_15_gram52 box36653_15_gram55
private theorem box36653_15_gram51_checked : box36653_15_gram51.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram47_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram51_run box36653_15_gram51_left_eq box36653_15_gram51_right_eq box36653_15_gram52_checked box36653_15_gram55_checked

def box36653_15_gram47 : Tree 11 := .split 3 0x502121505320 0 8 (53751889668118) box36653_15_gram48 box36653_15_gram51
private theorem box36653_15_gram47_checked : box36653_15_gram47.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram46_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram47_run box36653_15_gram47_left_eq box36653_15_gram47_right_eq box36653_15_gram48_checked box36653_15_gram51_checked

private def box36653_15_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram46_right.bind (run row36653Orientation.signs 2 0x31202150))).map Grid.toRows)
private def box36653_15_gram56_run0 : Option (Grid 11) := box36653_15_gram56_run0Rows.map Grid.ofRows
private theorem box36653_15_gram56_run0_eq : (box36653_15_gram46_right.bind (run row36653Orientation.signs 2 0x31202150)) = box36653_15_gram56_run0 := by decide +kernel

private theorem box36653_15_gram56_run : box36653_15_gram46_right.bind (run row36653Orientation.signs 2 0x31202150) = box36653_15_gram56_run0 :=
  box36653_15_gram56_run0_eq

private def box36653_15_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram56_run0 0 0 0 8 (53751889668118) false).map Grid.toRows)
private def box36653_15_gram56_left : Option (Grid 11) := box36653_15_gram56_leftRows.map Grid.ofRows
private theorem box36653_15_gram56_left_eq : splitChild? row36653Orientation.signs box36653_15_gram56_run0 0 0 0 8 (53751889668118) false = box36653_15_gram56_left := by decide +kernel

private def box36653_15_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram56_run0 0 0 0 8 (53751889668118) true).map Grid.toRows)
private def box36653_15_gram56_right : Option (Grid 11) := box36653_15_gram56_rightRows.map Grid.ofRows
private theorem box36653_15_gram56_right_eq : splitChild? row36653Orientation.signs box36653_15_gram56_run0 0 0 0 8 (53751889668118) true = box36653_15_gram56_right := by decide +kernel

private def box36653_15_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram56_left.bind (run row36653Orientation.signs 1 0x8130))).map Grid.toRows)
private def box36653_15_gram57_run0 : Option (Grid 11) := box36653_15_gram57_run0Rows.map Grid.ofRows
private theorem box36653_15_gram57_run0_eq : (box36653_15_gram56_left.bind (run row36653Orientation.signs 1 0x8130)) = box36653_15_gram57_run0 := by decide +kernel

private theorem box36653_15_gram57_run : box36653_15_gram56_left.bind (run row36653Orientation.signs 1 0x8130) = box36653_15_gram57_run0 :=
  box36653_15_gram57_run0_eq

private def box36653_15_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram57_run0 0 0 5 8 (-53751889668118) false).map Grid.toRows)
private def box36653_15_gram57_left : Option (Grid 11) := box36653_15_gram57_leftRows.map Grid.ofRows
private theorem box36653_15_gram57_left_eq : splitChild? row36653Orientation.signs box36653_15_gram57_run0 0 0 5 8 (-53751889668118) false = box36653_15_gram57_left := by decide +kernel

private def box36653_15_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram57_run0 0 0 5 8 (-53751889668118) true).map Grid.toRows)
private def box36653_15_gram57_right : Option (Grid 11) := box36653_15_gram57_rightRows.map Grid.ofRows
private theorem box36653_15_gram57_right_eq : splitChild? row36653Orientation.signs box36653_15_gram57_run0 0 0 5 8 (-53751889668118) true = box36653_15_gram57_right := by decide +kernel

private def box36653_15_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram57_left.bind (run row36653Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box36653_15_gram58_run0 : Option (Grid 11) := box36653_15_gram58_run0Rows.map Grid.ofRows
private theorem box36653_15_gram58_run0_eq : (box36653_15_gram57_left.bind (run row36653Orientation.signs 1 0x53a8)) = box36653_15_gram58_run0 := by decide +kernel

private theorem box36653_15_gram58_run : box36653_15_gram57_left.bind (run row36653Orientation.signs 1 0x53a8) = box36653_15_gram58_run0 :=
  box36653_15_gram58_run0_eq

private def box36653_15_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram58_run0 0 0 0 5 (78309170554478) false).map Grid.toRows)
private def box36653_15_gram58_left : Option (Grid 11) := box36653_15_gram58_leftRows.map Grid.ofRows
private theorem box36653_15_gram58_left_eq : splitChild? row36653Orientation.signs box36653_15_gram58_run0 0 0 0 5 (78309170554478) false = box36653_15_gram58_left := by decide +kernel

private def box36653_15_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram58_run0 0 0 0 5 (78309170554478) true).map Grid.toRows)
private def box36653_15_gram58_right : Option (Grid 11) := box36653_15_gram58_rightRows.map Grid.ofRows
private theorem box36653_15_gram58_right_eq : splitChild? row36653Orientation.signs box36653_15_gram58_run0 0 0 0 5 (78309170554478) true = box36653_15_gram58_right := by decide +kernel

private def box36653_15_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram58_left.bind (run row36653Orientation.signs 8 0x5320321053a8a36531526580652053a8a685608565326032a38053103210a085a0523120a2853180825081502150))).map Grid.toRows)
private def box36653_15_gram59_run0 : Option (Grid 11) := box36653_15_gram59_run0Rows.map Grid.ofRows
private theorem box36653_15_gram59_run0_eq : (box36653_15_gram58_left.bind (run row36653Orientation.signs 8 0x5320321053a8a36531526580652053a8a685608565326032a38053103210a085a0523120a2853180825081502150)) = box36653_15_gram59_run0 := by decide +kernel

private def box36653_15_gram59_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram59_run0.bind (run row36653Orientation.signs 8 0x5320321053a8a36531526580652053a8a685608565326032a38053103210))).map Grid.toRows)
private def box36653_15_gram59_run8 : Option (Grid 11) := box36653_15_gram59_run8Rows.map Grid.ofRows
private theorem box36653_15_gram59_run8_eq : (box36653_15_gram59_run0.bind (run row36653Orientation.signs 8 0x5320321053a8a36531526580652053a8a685608565326032a38053103210)) = box36653_15_gram59_run8 := by decide +kernel

private def box36653_15_gram59_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram59_run8.bind (run row36653Orientation.signs 7 0x5320321053a8a365315265806520))).map Grid.toRows)
private def box36653_15_gram59_run16 : Option (Grid 11) := box36653_15_gram59_run16Rows.map Grid.ofRows
private theorem box36653_15_gram59_run16_eq : (box36653_15_gram59_run8.bind (run row36653Orientation.signs 7 0x5320321053a8a365315265806520)) = box36653_15_gram59_run16 := by decide +kernel

private theorem box36653_15_gram59_run : box36653_15_gram58_left.bind (run row36653Orientation.signs 23 0x5320321053a8a36531526580652053a8a685608565326032a38053103210a085a0523120a2853180825081502150) = box36653_15_gram59_run16 :=
  run_from_eq row36653Orientation.signs 8 15 0x5320321053a8a36531526580652053a8a685608565326032a38053103210a085a0523120a2853180825081502150 box36653_15_gram59_run0_eq (run_from_eq row36653Orientation.signs 8 7 0x5320321053a8a36531526580652053a8a685608565326032a38053103210 box36653_15_gram59_run8_eq (box36653_15_gram59_run16_eq))

def box36653_15_gram59 : Tree 11 := .close 23 0x5320321053a8a36531526580652053a8a685608565326032a38053103210a085a0523120a2853180825081502150
private theorem box36653_15_gram59_checked : box36653_15_gram59.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram58_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram59_run (by decide +kernel)

private def box36653_15_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram58_right.bind (run row36653Orientation.signs 8 0xa68585a3a653653253203210a385a365315053a8a365a6856580608565326032532031203210318081502150))).map Grid.toRows)
private def box36653_15_gram60_run0 : Option (Grid 11) := box36653_15_gram60_run0Rows.map Grid.ofRows
private theorem box36653_15_gram60_run0_eq : (box36653_15_gram58_right.bind (run row36653Orientation.signs 8 0xa68585a3a653653253203210a385a365315053a8a365a6856580608565326032532031203210318081502150)) = box36653_15_gram60_run0 := by decide +kernel

private def box36653_15_gram60_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram60_run0.bind (run row36653Orientation.signs 8 0xa68585a3a653653253203210a385a365315053a8a365a68565806085))).map Grid.toRows)
private def box36653_15_gram60_run8 : Option (Grid 11) := box36653_15_gram60_run8Rows.map Grid.ofRows
private theorem box36653_15_gram60_run8_eq : (box36653_15_gram60_run0.bind (run row36653Orientation.signs 8 0xa68585a3a653653253203210a385a365315053a8a365a68565806085)) = box36653_15_gram60_run8 := by decide +kernel

private def box36653_15_gram60_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram60_run8.bind (run row36653Orientation.signs 6 0xa68585a3a653653253203210))).map Grid.toRows)
private def box36653_15_gram60_run16 : Option (Grid 11) := box36653_15_gram60_run16Rows.map Grid.ofRows
private theorem box36653_15_gram60_run16_eq : (box36653_15_gram60_run8.bind (run row36653Orientation.signs 6 0xa68585a3a653653253203210)) = box36653_15_gram60_run16 := by decide +kernel

private theorem box36653_15_gram60_run : box36653_15_gram58_right.bind (run row36653Orientation.signs 22 0xa68585a3a653653253203210a385a365315053a8a365a6856580608565326032532031203210318081502150) = box36653_15_gram60_run16 :=
  run_from_eq row36653Orientation.signs 8 14 0xa68585a3a653653253203210a385a365315053a8a365a6856580608565326032532031203210318081502150 box36653_15_gram60_run0_eq (run_from_eq row36653Orientation.signs 8 6 0xa68585a3a653653253203210a385a365315053a8a365a68565806085 box36653_15_gram60_run8_eq (box36653_15_gram60_run16_eq))

def box36653_15_gram60 : Tree 11 := .close 22 0xa68585a3a653653253203210a385a365315053a8a365a6856580608565326032532031203210318081502150
private theorem box36653_15_gram60_checked : box36653_15_gram60.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram58_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram60_run (by decide +kernel)

def box36653_15_gram58 : Tree 11 := .split 1 0x53a8 0 5 (78309170554478) box36653_15_gram59 box36653_15_gram60
private theorem box36653_15_gram58_checked : box36653_15_gram58.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram57_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram58_run box36653_15_gram58_left_eq box36653_15_gram58_right_eq box36653_15_gram59_checked box36653_15_gram60_checked

private def box36653_15_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram57_right.bind (run row36653Orientation.signs 8 0x6541648054806530613053a8408663856085408531658065658461848154a352603254a1658064805480854081406520642053206120321053a881a5608540855084a1548054a3526532603254a1a4514251405154808540a34031404310321053a8a3854085a1548054a08354a1405154804380318081508540a154805454a140515480a152a05240515480a2854051548082305320321053a8408131808150))).map Grid.toRows)
private def box36653_15_gram61_run0 : Option (Grid 11) := box36653_15_gram61_run0Rows.map Grid.ofRows
private theorem box36653_15_gram61_run0_eq : (box36653_15_gram57_right.bind (run row36653Orientation.signs 8 0x6541648054806530613053a8408663856085408531658065658461848154a352603254a1658064805480854081406520642053206120321053a881a5608540855084a1548054a3526532603254a1a4514251405154808540a34031404310321053a8a3854085a1548054a08354a1405154804380318081508540a154805454a140515480a152a05240515480a2854051548082305320321053a8408131808150)) = box36653_15_gram61_run0 := by decide +kernel

private def box36653_15_gram61_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram61_run0.bind (run row36653Orientation.signs 8 0x6541648054806530613053a8408663856085408531658065658461848154a352603254a1658064805480854081406520642053206120321053a881a5608540855084a1548054a3526532603254a1a4514251405154808540a34031404310321053a8a3854085a1548054a08354a1405154804380318081508540a154805454a140515480a152a05240515480a2854051))).map Grid.toRows)
private def box36653_15_gram61_run8 : Option (Grid 11) := box36653_15_gram61_run8Rows.map Grid.ofRows
private theorem box36653_15_gram61_run8_eq : (box36653_15_gram61_run0.bind (run row36653Orientation.signs 8 0x6541648054806530613053a8408663856085408531658065658461848154a352603254a1658064805480854081406520642053206120321053a881a5608540855084a1548054a3526532603254a1a4514251405154808540a34031404310321053a8a3854085a1548054a08354a1405154804380318081508540a154805454a140515480a152a05240515480a2854051)) = box36653_15_gram61_run8 := by decide +kernel

private def box36653_15_gram61_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram61_run8.bind (run row36653Orientation.signs 8 0x6541648054806530613053a8408663856085408531658065658461848154a352603254a1658064805480854081406520642053206120321053a881a5608540855084a1548054a3526532603254a1a4514251405154808540a34031404310321053a8a3854085a1548054a08354a1405154804380318081508540a154805454a1))).map Grid.toRows)
private def box36653_15_gram61_run16 : Option (Grid 11) := box36653_15_gram61_run16Rows.map Grid.ofRows
private theorem box36653_15_gram61_run16_eq : (box36653_15_gram61_run8.bind (run row36653Orientation.signs 8 0x6541648054806530613053a8408663856085408531658065658461848154a352603254a1658064805480854081406520642053206120321053a881a5608540855084a1548054a3526532603254a1a4514251405154808540a34031404310321053a8a3854085a1548054a08354a1405154804380318081508540a154805454a1)) = box36653_15_gram61_run16 := by decide +kernel

private def box36653_15_gram61_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram61_run16.bind (run row36653Orientation.signs 8 0x6541648054806530613053a8408663856085408531658065658461848154a352603254a1658064805480854081406520642053206120321053a881a5608540855084a1548054a3526532603254a1a4514251405154808540a34031404310321053a8a3854085a1548054a08354a14051))).map Grid.toRows)
private def box36653_15_gram61_run24 : Option (Grid 11) := box36653_15_gram61_run24Rows.map Grid.ofRows
private theorem box36653_15_gram61_run24_eq : (box36653_15_gram61_run16.bind (run row36653Orientation.signs 8 0x6541648054806530613053a8408663856085408531658065658461848154a352603254a1658064805480854081406520642053206120321053a881a5608540855084a1548054a3526532603254a1a4514251405154808540a34031404310321053a8a3854085a1548054a08354a14051)) = box36653_15_gram61_run24 := by decide +kernel

private def box36653_15_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram61_run24.bind (run row36653Orientation.signs 8 0x6541648054806530613053a8408663856085408531658065658461848154a352603254a1658064805480854081406520642053206120321053a881a5608540855084a1548054a3526532603254a1a4514251405154808540a340314043103210))).map Grid.toRows)
private def box36653_15_gram61_run32 : Option (Grid 11) := box36653_15_gram61_run32Rows.map Grid.ofRows
private theorem box36653_15_gram61_run32_eq : (box36653_15_gram61_run24.bind (run row36653Orientation.signs 8 0x6541648054806530613053a8408663856085408531658065658461848154a352603254a1658064805480854081406520642053206120321053a881a5608540855084a1548054a3526532603254a1a4514251405154808540a340314043103210)) = box36653_15_gram61_run32 := by decide +kernel

private def box36653_15_gram61_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram61_run32.bind (run row36653Orientation.signs 8 0x6541648054806530613053a8408663856085408531658065658461848154a352603254a1658064805480854081406520642053206120321053a881a5608540855084a1548054a3526532603254a1a451))).map Grid.toRows)
private def box36653_15_gram61_run40 : Option (Grid 11) := box36653_15_gram61_run40Rows.map Grid.ofRows
private theorem box36653_15_gram61_run40_eq : (box36653_15_gram61_run32.bind (run row36653Orientation.signs 8 0x6541648054806530613053a8408663856085408531658065658461848154a352603254a1658064805480854081406520642053206120321053a881a5608540855084a1548054a3526532603254a1a451)) = box36653_15_gram61_run40 := by decide +kernel

private def box36653_15_gram61_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram61_run40.bind (run row36653Orientation.signs 8 0x6541648054806530613053a8408663856085408531658065658461848154a352603254a1658064805480854081406520642053206120321053a881a560854085))).map Grid.toRows)
private def box36653_15_gram61_run48 : Option (Grid 11) := box36653_15_gram61_run48Rows.map Grid.ofRows
private theorem box36653_15_gram61_run48_eq : (box36653_15_gram61_run40.bind (run row36653Orientation.signs 8 0x6541648054806530613053a8408663856085408531658065658461848154a352603254a1658064805480854081406520642053206120321053a881a560854085)) = box36653_15_gram61_run48 := by decide +kernel

private def box36653_15_gram61_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram61_run48.bind (run row36653Orientation.signs 8 0x6541648054806530613053a8408663856085408531658065658461848154a352603254a1658064805480854081406520))).map Grid.toRows)
private def box36653_15_gram61_run56 : Option (Grid 11) := box36653_15_gram61_run56Rows.map Grid.ofRows
private theorem box36653_15_gram61_run56_eq : (box36653_15_gram61_run48.bind (run row36653Orientation.signs 8 0x6541648054806530613053a8408663856085408531658065658461848154a352603254a1658064805480854081406520)) = box36653_15_gram61_run56 := by decide +kernel

private def box36653_15_gram61_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram61_run56.bind (run row36653Orientation.signs 8 0x6541648054806530613053a8408663856085408531658065658461848154a352))).map Grid.toRows)
private def box36653_15_gram61_run64 : Option (Grid 11) := box36653_15_gram61_run64Rows.map Grid.ofRows
private theorem box36653_15_gram61_run64_eq : (box36653_15_gram61_run56.bind (run row36653Orientation.signs 8 0x6541648054806530613053a8408663856085408531658065658461848154a352)) = box36653_15_gram61_run64 := by decide +kernel

private def box36653_15_gram61_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram61_run64.bind (run row36653Orientation.signs 8 0x6541648054806530613053a840866385))).map Grid.toRows)
private def box36653_15_gram61_run72 : Option (Grid 11) := box36653_15_gram61_run72Rows.map Grid.ofRows
private theorem box36653_15_gram61_run72_eq : (box36653_15_gram61_run64.bind (run row36653Orientation.signs 8 0x6541648054806530613053a840866385)) = box36653_15_gram61_run72 := by decide +kernel

private theorem box36653_15_gram61_run : box36653_15_gram57_right.bind (run row36653Orientation.signs 80 0x6541648054806530613053a8408663856085408531658065658461848154a352603254a1658064805480854081406520642053206120321053a881a5608540855084a1548054a3526532603254a1a4514251405154808540a34031404310321053a8a3854085a1548054a08354a1405154804380318081508540a154805454a140515480a152a05240515480a2854051548082305320321053a8408131808150) = box36653_15_gram61_run72 :=
  run_from_eq row36653Orientation.signs 8 72 0x6541648054806530613053a8408663856085408531658065658461848154a352603254a1658064805480854081406520642053206120321053a881a5608540855084a1548054a3526532603254a1a4514251405154808540a34031404310321053a8a3854085a1548054a08354a1405154804380318081508540a154805454a140515480a152a05240515480a2854051548082305320321053a8408131808150 box36653_15_gram61_run0_eq (run_from_eq row36653Orientation.signs 8 64 0x6541648054806530613053a8408663856085408531658065658461848154a352603254a1658064805480854081406520642053206120321053a881a5608540855084a1548054a3526532603254a1a4514251405154808540a34031404310321053a8a3854085a1548054a08354a1405154804380318081508540a154805454a140515480a152a05240515480a2854051 box36653_15_gram61_run8_eq (run_from_eq row36653Orientation.signs 8 56 0x6541648054806530613053a8408663856085408531658065658461848154a352603254a1658064805480854081406520642053206120321053a881a5608540855084a1548054a3526532603254a1a4514251405154808540a34031404310321053a8a3854085a1548054a08354a1405154804380318081508540a154805454a1 box36653_15_gram61_run16_eq (run_from_eq row36653Orientation.signs 8 48 0x6541648054806530613053a8408663856085408531658065658461848154a352603254a1658064805480854081406520642053206120321053a881a5608540855084a1548054a3526532603254a1a4514251405154808540a34031404310321053a8a3854085a1548054a08354a14051 box36653_15_gram61_run24_eq (run_from_eq row36653Orientation.signs 8 40 0x6541648054806530613053a8408663856085408531658065658461848154a352603254a1658064805480854081406520642053206120321053a881a5608540855084a1548054a3526532603254a1a4514251405154808540a340314043103210 box36653_15_gram61_run32_eq (run_from_eq row36653Orientation.signs 8 32 0x6541648054806530613053a8408663856085408531658065658461848154a352603254a1658064805480854081406520642053206120321053a881a5608540855084a1548054a3526532603254a1a451 box36653_15_gram61_run40_eq (run_from_eq row36653Orientation.signs 8 24 0x6541648054806530613053a8408663856085408531658065658461848154a352603254a1658064805480854081406520642053206120321053a881a560854085 box36653_15_gram61_run48_eq (run_from_eq row36653Orientation.signs 8 16 0x6541648054806530613053a8408663856085408531658065658461848154a352603254a1658064805480854081406520 box36653_15_gram61_run56_eq (run_from_eq row36653Orientation.signs 8 8 0x6541648054806530613053a8408663856085408531658065658461848154a352 box36653_15_gram61_run64_eq (box36653_15_gram61_run72_eq)))))))))

def box36653_15_gram61 : Tree 11 := .close 80 0x6541648054806530613053a8408663856085408531658065658461848154a352603254a1658064805480854081406520642053206120321053a881a5608540855084a1548054a3526532603254a1a4514251405154808540a34031404310321053a8a3854085a1548054a08354a1405154804380318081508540a154805454a140515480a152a05240515480a2854051548082305320321053a8408131808150
private theorem box36653_15_gram61_checked : box36653_15_gram61.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram57_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram61_run (by decide +kernel)

def box36653_15_gram57 : Tree 11 := .split 1 0x8130 5 8 (-53751889668118) box36653_15_gram58 box36653_15_gram61
private theorem box36653_15_gram57_checked : box36653_15_gram57.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram56_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram57_run box36653_15_gram57_left_eq box36653_15_gram57_right_eq box36653_15_gram58_checked box36653_15_gram61_checked

private theorem box36653_15_gram62_run : box36653_15_gram56_right.bind (run row36653Orientation.signs 0 0x0) = box36653_15_gram56_right :=
  run_from_zero row36653Orientation.signs 0 box36653_15_gram56_right

private def box36653_15_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram56_right 0 0 5 8 (-53751889668118) false).map Grid.toRows)
private def box36653_15_gram62_left : Option (Grid 11) := box36653_15_gram62_leftRows.map Grid.ofRows
private theorem box36653_15_gram62_left_eq : splitChild? row36653Orientation.signs box36653_15_gram56_right 0 0 5 8 (-53751889668118) false = box36653_15_gram62_left := by decide +kernel

private def box36653_15_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram56_right 0 0 5 8 (-53751889668118) true).map Grid.toRows)
private def box36653_15_gram62_right : Option (Grid 11) := box36653_15_gram62_rightRows.map Grid.ofRows
private theorem box36653_15_gram62_right_eq : splitChild? row36653Orientation.signs box36653_15_gram56_right 0 0 5 8 (-53751889668118) true = box36653_15_gram62_right := by decide +kernel

private def box36653_15_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram62_left.bind (run row36653Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box36653_15_gram63_run0 : Option (Grid 11) := box36653_15_gram63_run0Rows.map Grid.ofRows
private theorem box36653_15_gram63_run0_eq : (box36653_15_gram62_left.bind (run row36653Orientation.signs 1 0x53a8)) = box36653_15_gram63_run0 := by decide +kernel

private theorem box36653_15_gram63_run : box36653_15_gram62_left.bind (run row36653Orientation.signs 1 0x53a8) = box36653_15_gram63_run0 :=
  box36653_15_gram63_run0_eq

private def box36653_15_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram63_run0 0 0 0 5 (78309170554478) false).map Grid.toRows)
private def box36653_15_gram63_left : Option (Grid 11) := box36653_15_gram63_leftRows.map Grid.ofRows
private theorem box36653_15_gram63_left_eq : splitChild? row36653Orientation.signs box36653_15_gram63_run0 0 0 0 5 (78309170554478) false = box36653_15_gram63_left := by decide +kernel

private def box36653_15_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram63_run0 0 0 0 5 (78309170554478) true).map Grid.toRows)
private def box36653_15_gram63_right : Option (Grid 11) := box36653_15_gram63_rightRows.map Grid.ofRows
private theorem box36653_15_gram63_right_eq : splitChild? row36653Orientation.signs box36653_15_gram63_run0 0 0 0 5 (78309170554478) true = box36653_15_gram63_right := by decide +kernel

private def box36653_15_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram63_left.bind (run row36653Orientation.signs 1 0x5320))).map Grid.toRows)
private def box36653_15_gram64_run0 : Option (Grid 11) := box36653_15_gram64_run0Rows.map Grid.ofRows
private theorem box36653_15_gram64_run0_eq : (box36653_15_gram63_left.bind (run row36653Orientation.signs 1 0x5320)) = box36653_15_gram64_run0 := by decide +kernel

private theorem box36653_15_gram64_run : box36653_15_gram63_left.bind (run row36653Orientation.signs 1 0x5320) = box36653_15_gram64_run0 :=
  box36653_15_gram64_run0_eq

private def box36653_15_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram64_run0 0 0 0 8 (78309170554478) false).map Grid.toRows)
private def box36653_15_gram64_left : Option (Grid 11) := box36653_15_gram64_leftRows.map Grid.ofRows
private theorem box36653_15_gram64_left_eq : splitChild? row36653Orientation.signs box36653_15_gram64_run0 0 0 0 8 (78309170554478) false = box36653_15_gram64_left := by decide +kernel

private def box36653_15_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram64_run0 0 0 0 8 (78309170554478) true).map Grid.toRows)
private def box36653_15_gram64_right : Option (Grid 11) := box36653_15_gram64_rightRows.map Grid.ofRows
private theorem box36653_15_gram64_right_eq : splitChild? row36653Orientation.signs box36653_15_gram64_run0 0 0 0 8 (78309170554478) true = box36653_15_gram64_right := by decide +kernel

private def box36653_15_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram64_left.bind (run row36653Orientation.signs 4 0xa052a285a0838250))).map Grid.toRows)
private def box36653_15_gram65_run0 : Option (Grid 11) := box36653_15_gram65_run0Rows.map Grid.ofRows
private theorem box36653_15_gram65_run0_eq : (box36653_15_gram64_left.bind (run row36653Orientation.signs 4 0xa052a285a0838250)) = box36653_15_gram65_run0 := by decide +kernel

private theorem box36653_15_gram65_run : box36653_15_gram64_left.bind (run row36653Orientation.signs 4 0xa052a285a0838250) = box36653_15_gram65_run0 :=
  box36653_15_gram65_run0_eq

private def box36653_15_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram65_run0 0 0 5 8 (-78309170554478) false).map Grid.toRows)
private def box36653_15_gram65_left : Option (Grid 11) := box36653_15_gram65_leftRows.map Grid.ofRows
private theorem box36653_15_gram65_left_eq : splitChild? row36653Orientation.signs box36653_15_gram65_run0 0 0 5 8 (-78309170554478) false = box36653_15_gram65_left := by decide +kernel

private def box36653_15_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram65_run0 0 0 5 8 (-78309170554478) true).map Grid.toRows)
private def box36653_15_gram65_right : Option (Grid 11) := box36653_15_gram65_rightRows.map Grid.ofRows
private theorem box36653_15_gram65_right_eq : splitChild? row36653Orientation.signs box36653_15_gram65_run0 0 0 5 8 (-78309170554478) true = box36653_15_gram65_right := by decide +kernel

private def box36653_15_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram65_left.bind (run row36653Orientation.signs 2 0x80a5a085))).map Grid.toRows)
private def box36653_15_gram66_run0 : Option (Grid 11) := box36653_15_gram66_run0Rows.map Grid.ofRows
private theorem box36653_15_gram66_run0_eq : (box36653_15_gram65_left.bind (run row36653Orientation.signs 2 0x80a5a085)) = box36653_15_gram66_run0 := by decide +kernel

private theorem box36653_15_gram66_run : box36653_15_gram65_left.bind (run row36653Orientation.signs 2 0x80a5a085) = box36653_15_gram66_run0 :=
  box36653_15_gram66_run0_eq

def box36653_15_gram66 : Tree 11 := .close 2 0x80a5a085
private theorem box36653_15_gram66_checked : box36653_15_gram66.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram65_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram66_run (by decide +kernel)

private def box36653_15_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram65_right.bind (run row36653Orientation.signs 3 0x53a8a3855380))).map Grid.toRows)
private def box36653_15_gram67_run0 : Option (Grid 11) := box36653_15_gram67_run0Rows.map Grid.ofRows
private theorem box36653_15_gram67_run0_eq : (box36653_15_gram65_right.bind (run row36653Orientation.signs 3 0x53a8a3855380)) = box36653_15_gram67_run0 := by decide +kernel

private theorem box36653_15_gram67_run : box36653_15_gram65_right.bind (run row36653Orientation.signs 3 0x53a8a3855380) = box36653_15_gram67_run0 :=
  box36653_15_gram67_run0_eq

def box36653_15_gram67 : Tree 11 := .close 3 0x53a8a3855380
private theorem box36653_15_gram67_checked : box36653_15_gram67.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram65_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram67_run (by decide +kernel)

def box36653_15_gram65 : Tree 11 := .split 4 0xa052a285a0838250 5 8 (-78309170554478) box36653_15_gram66 box36653_15_gram67
private theorem box36653_15_gram65_checked : box36653_15_gram65.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram64_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram65_run box36653_15_gram65_left_eq box36653_15_gram65_right_eq box36653_15_gram66_checked box36653_15_gram67_checked

private def box36653_15_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram64_right.bind (run row36653Orientation.signs 8 0xa085a08350838053a052853053a8a385a28553808250))).map Grid.toRows)
private def box36653_15_gram68_run0 : Option (Grid 11) := box36653_15_gram68_run0Rows.map Grid.ofRows
private theorem box36653_15_gram68_run0_eq : (box36653_15_gram64_right.bind (run row36653Orientation.signs 8 0xa085a08350838053a052853053a8a385a28553808250)) = box36653_15_gram68_run0 := by decide +kernel

private def box36653_15_gram68_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram68_run0.bind (run row36653Orientation.signs 3 0xa085a0835083))).map Grid.toRows)
private def box36653_15_gram68_run8 : Option (Grid 11) := box36653_15_gram68_run8Rows.map Grid.ofRows
private theorem box36653_15_gram68_run8_eq : (box36653_15_gram68_run0.bind (run row36653Orientation.signs 3 0xa085a0835083)) = box36653_15_gram68_run8 := by decide +kernel

private theorem box36653_15_gram68_run : box36653_15_gram64_right.bind (run row36653Orientation.signs 11 0xa085a08350838053a052853053a8a385a28553808250) = box36653_15_gram68_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0xa085a08350838053a052853053a8a385a28553808250 box36653_15_gram68_run0_eq (box36653_15_gram68_run8_eq)

def box36653_15_gram68 : Tree 11 := .close 11 0xa085a08350838053a052853053a8a385a28553808250
private theorem box36653_15_gram68_checked : box36653_15_gram68.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram64_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram68_run (by decide +kernel)

def box36653_15_gram64 : Tree 11 := .split 1 0x5320 0 8 (78309170554478) box36653_15_gram65 box36653_15_gram68
private theorem box36653_15_gram64_checked : box36653_15_gram64.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram63_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram64_run box36653_15_gram64_left_eq box36653_15_gram64_right_eq box36653_15_gram65_checked box36653_15_gram68_checked

private theorem box36653_15_gram69_run : box36653_15_gram63_right.bind (run row36653Orientation.signs 0 0x0) = box36653_15_gram63_right :=
  run_from_zero row36653Orientation.signs 0 box36653_15_gram63_right

private def box36653_15_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram63_right 0 0 0 8 (78309170554478) false).map Grid.toRows)
private def box36653_15_gram69_left : Option (Grid 11) := box36653_15_gram69_leftRows.map Grid.ofRows
private theorem box36653_15_gram69_left_eq : splitChild? row36653Orientation.signs box36653_15_gram63_right 0 0 0 8 (78309170554478) false = box36653_15_gram69_left := by decide +kernel

private def box36653_15_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram63_right 0 0 0 8 (78309170554478) true).map Grid.toRows)
private def box36653_15_gram69_right : Option (Grid 11) := box36653_15_gram69_rightRows.map Grid.ofRows
private theorem box36653_15_gram69_right_eq : splitChild? row36653Orientation.signs box36653_15_gram63_right 0 0 0 8 (78309170554478) true = box36653_15_gram69_right := by decide +kernel

private def box36653_15_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram69_left.bind (run row36653Orientation.signs 4 0xa052a285a0838250))).map Grid.toRows)
private def box36653_15_gram70_run0 : Option (Grid 11) := box36653_15_gram70_run0Rows.map Grid.ofRows
private theorem box36653_15_gram70_run0_eq : (box36653_15_gram69_left.bind (run row36653Orientation.signs 4 0xa052a285a0838250)) = box36653_15_gram70_run0 := by decide +kernel

private theorem box36653_15_gram70_run : box36653_15_gram69_left.bind (run row36653Orientation.signs 4 0xa052a285a0838250) = box36653_15_gram70_run0 :=
  box36653_15_gram70_run0_eq

private def box36653_15_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram70_run0 0 0 5 8 (-78309170554478) false).map Grid.toRows)
private def box36653_15_gram70_left : Option (Grid 11) := box36653_15_gram70_leftRows.map Grid.ofRows
private theorem box36653_15_gram70_left_eq : splitChild? row36653Orientation.signs box36653_15_gram70_run0 0 0 5 8 (-78309170554478) false = box36653_15_gram70_left := by decide +kernel

private def box36653_15_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram70_run0 0 0 5 8 (-78309170554478) true).map Grid.toRows)
private def box36653_15_gram70_right : Option (Grid 11) := box36653_15_gram70_rightRows.map Grid.ofRows
private theorem box36653_15_gram70_right_eq : splitChild? row36653Orientation.signs box36653_15_gram70_run0 0 0 5 8 (-78309170554478) true = box36653_15_gram70_right := by decide +kernel

private def box36653_15_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram70_left.bind (run row36653Orientation.signs 3 0xa083a380a085))).map Grid.toRows)
private def box36653_15_gram71_run0 : Option (Grid 11) := box36653_15_gram71_run0Rows.map Grid.ofRows
private theorem box36653_15_gram71_run0_eq : (box36653_15_gram70_left.bind (run row36653Orientation.signs 3 0xa083a380a085)) = box36653_15_gram71_run0 := by decide +kernel

private theorem box36653_15_gram71_run : box36653_15_gram70_left.bind (run row36653Orientation.signs 3 0xa083a380a085) = box36653_15_gram71_run0 :=
  box36653_15_gram71_run0_eq

def box36653_15_gram71 : Tree 11 := .close 3 0xa083a380a085
private theorem box36653_15_gram71_checked : box36653_15_gram71.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram70_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram71_run (by decide +kernel)

private def box36653_15_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram70_right.bind (run row36653Orientation.signs 8 0xa083a352321053a8a385a285a085538031808150))).map Grid.toRows)
private def box36653_15_gram72_run0 : Option (Grid 11) := box36653_15_gram72_run0Rows.map Grid.ofRows
private theorem box36653_15_gram72_run0_eq : (box36653_15_gram70_right.bind (run row36653Orientation.signs 8 0xa083a352321053a8a385a285a085538031808150)) = box36653_15_gram72_run0 := by decide +kernel

private def box36653_15_gram72_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram72_run0.bind (run row36653Orientation.signs 2 0xa083a352))).map Grid.toRows)
private def box36653_15_gram72_run8 : Option (Grid 11) := box36653_15_gram72_run8Rows.map Grid.ofRows
private theorem box36653_15_gram72_run8_eq : (box36653_15_gram72_run0.bind (run row36653Orientation.signs 2 0xa083a352)) = box36653_15_gram72_run8 := by decide +kernel

private theorem box36653_15_gram72_run : box36653_15_gram70_right.bind (run row36653Orientation.signs 10 0xa083a352321053a8a385a285a085538031808150) = box36653_15_gram72_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0xa083a352321053a8a385a285a085538031808150 box36653_15_gram72_run0_eq (box36653_15_gram72_run8_eq)

def box36653_15_gram72 : Tree 11 := .close 10 0xa083a352321053a8a385a285a085538031808150
private theorem box36653_15_gram72_checked : box36653_15_gram72.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram70_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram72_run (by decide +kernel)

def box36653_15_gram70 : Tree 11 := .split 4 0xa052a285a0838250 5 8 (-78309170554478) box36653_15_gram71 box36653_15_gram72
private theorem box36653_15_gram70_checked : box36653_15_gram70.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram69_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram70_run box36653_15_gram70_left_eq box36653_15_gram70_right_eq box36653_15_gram71_checked box36653_15_gram72_checked

private def box36653_15_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram69_right.bind (run row36653Orientation.signs 3 0x531031808150))).map Grid.toRows)
private def box36653_15_gram73_run0 : Option (Grid 11) := box36653_15_gram73_run0Rows.map Grid.ofRows
private theorem box36653_15_gram73_run0_eq : (box36653_15_gram69_right.bind (run row36653Orientation.signs 3 0x531031808150)) = box36653_15_gram73_run0 := by decide +kernel

private theorem box36653_15_gram73_run : box36653_15_gram69_right.bind (run row36653Orientation.signs 3 0x531031808150) = box36653_15_gram73_run0 :=
  box36653_15_gram73_run0_eq

private def box36653_15_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram73_run0 0 0 5 8 (-78309170554478) false).map Grid.toRows)
private def box36653_15_gram73_left : Option (Grid 11) := box36653_15_gram73_leftRows.map Grid.ofRows
private theorem box36653_15_gram73_left_eq : splitChild? row36653Orientation.signs box36653_15_gram73_run0 0 0 5 8 (-78309170554478) false = box36653_15_gram73_left := by decide +kernel

private def box36653_15_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram73_run0 0 0 5 8 (-78309170554478) true).map Grid.toRows)
private def box36653_15_gram73_right : Option (Grid 11) := box36653_15_gram73_rightRows.map Grid.ofRows
private theorem box36653_15_gram73_right_eq : splitChild? row36653Orientation.signs box36653_15_gram73_run0 0 0 5 8 (-78309170554478) true = box36653_15_gram73_right := by decide +kernel

private def box36653_15_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram73_left.bind (run row36653Orientation.signs 4 0x853053a8a3855380))).map Grid.toRows)
private def box36653_15_gram74_run0 : Option (Grid 11) := box36653_15_gram74_run0Rows.map Grid.ofRows
private theorem box36653_15_gram74_run0_eq : (box36653_15_gram73_left.bind (run row36653Orientation.signs 4 0x853053a8a3855380)) = box36653_15_gram74_run0 := by decide +kernel

private theorem box36653_15_gram74_run : box36653_15_gram73_left.bind (run row36653Orientation.signs 4 0x853053a8a3855380) = box36653_15_gram74_run0 :=
  box36653_15_gram74_run0_eq

def box36653_15_gram74 : Tree 11 := .close 4 0x853053a8a3855380
private theorem box36653_15_gram74_checked : box36653_15_gram74.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram73_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram74_run (by decide +kernel)

private def box36653_15_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram73_right.bind (run row36653Orientation.signs 4 0x853053a8a3855380))).map Grid.toRows)
private def box36653_15_gram75_run0 : Option (Grid 11) := box36653_15_gram75_run0Rows.map Grid.ofRows
private theorem box36653_15_gram75_run0_eq : (box36653_15_gram73_right.bind (run row36653Orientation.signs 4 0x853053a8a3855380)) = box36653_15_gram75_run0 := by decide +kernel

private theorem box36653_15_gram75_run : box36653_15_gram73_right.bind (run row36653Orientation.signs 4 0x853053a8a3855380) = box36653_15_gram75_run0 :=
  box36653_15_gram75_run0_eq

def box36653_15_gram75 : Tree 11 := .close 4 0x853053a8a3855380
private theorem box36653_15_gram75_checked : box36653_15_gram75.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram73_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram75_run (by decide +kernel)

def box36653_15_gram73 : Tree 11 := .split 3 0x531031808150 5 8 (-78309170554478) box36653_15_gram74 box36653_15_gram75
private theorem box36653_15_gram73_checked : box36653_15_gram73.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram69_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram73_run box36653_15_gram73_left_eq box36653_15_gram73_right_eq box36653_15_gram74_checked box36653_15_gram75_checked

def box36653_15_gram69 : Tree 11 := .split 0 0x0 0 8 (78309170554478) box36653_15_gram70 box36653_15_gram73
private theorem box36653_15_gram69_checked : box36653_15_gram69.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram63_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram69_run box36653_15_gram69_left_eq box36653_15_gram69_right_eq box36653_15_gram70_checked box36653_15_gram73_checked

def box36653_15_gram63 : Tree 11 := .split 1 0x53a8 0 5 (78309170554478) box36653_15_gram64 box36653_15_gram69
private theorem box36653_15_gram63_checked : box36653_15_gram63.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram62_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram63_run box36653_15_gram63_left_eq box36653_15_gram63_right_eq box36653_15_gram64_checked box36653_15_gram69_checked

private theorem box36653_15_gram76_run : box36653_15_gram62_right.bind (run row36653Orientation.signs 0 0x0) = box36653_15_gram62_right :=
  run_from_zero row36653Orientation.signs 0 box36653_15_gram62_right

private def box36653_15_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram62_right 0 0 0 5 (78309170554478) false).map Grid.toRows)
private def box36653_15_gram76_left : Option (Grid 11) := box36653_15_gram76_leftRows.map Grid.ofRows
private theorem box36653_15_gram76_left_eq : splitChild? row36653Orientation.signs box36653_15_gram62_right 0 0 0 5 (78309170554478) false = box36653_15_gram76_left := by decide +kernel

private def box36653_15_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram62_right 0 0 0 5 (78309170554478) true).map Grid.toRows)
private def box36653_15_gram76_right : Option (Grid 11) := box36653_15_gram76_rightRows.map Grid.ofRows
private theorem box36653_15_gram76_right_eq : splitChild? row36653Orientation.signs box36653_15_gram62_right 0 0 0 5 (78309170554478) true = box36653_15_gram76_right := by decide +kernel

private def box36653_15_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram76_left.bind (run row36653Orientation.signs 8 0xa45154a0a45040a5a054a083a052a34254a142515480438032104085a15440515480405154803120a28540515480318081502150))).map Grid.toRows)
private def box36653_15_gram77_run0 : Option (Grid 11) := box36653_15_gram77_run0Rows.map Grid.ofRows
private theorem box36653_15_gram77_run0_eq : (box36653_15_gram76_left.bind (run row36653Orientation.signs 8 0xa45154a0a45040a5a054a083a052a34254a142515480438032104085a15440515480405154803120a28540515480318081502150)) = box36653_15_gram77_run0 := by decide +kernel

private def box36653_15_gram77_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram77_run0.bind (run row36653Orientation.signs 8 0xa45154a0a45040a5a054a083a052a34254a142515480438032104085a154405154804051))).map Grid.toRows)
private def box36653_15_gram77_run8 : Option (Grid 11) := box36653_15_gram77_run8Rows.map Grid.ofRows
private theorem box36653_15_gram77_run8_eq : (box36653_15_gram77_run0.bind (run row36653Orientation.signs 8 0xa45154a0a45040a5a054a083a052a34254a142515480438032104085a154405154804051)) = box36653_15_gram77_run8 := by decide +kernel

private def box36653_15_gram77_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram77_run8.bind (run row36653Orientation.signs 8 0xa45154a0a45040a5a054a083a052a34254a14251))).map Grid.toRows)
private def box36653_15_gram77_run16 : Option (Grid 11) := box36653_15_gram77_run16Rows.map Grid.ofRows
private theorem box36653_15_gram77_run16_eq : (box36653_15_gram77_run8.bind (run row36653Orientation.signs 8 0xa45154a0a45040a5a054a083a052a34254a14251)) = box36653_15_gram77_run16 := by decide +kernel

private def box36653_15_gram77_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram77_run16.bind (run row36653Orientation.signs 2 0xa45154a0))).map Grid.toRows)
private def box36653_15_gram77_run24 : Option (Grid 11) := box36653_15_gram77_run24Rows.map Grid.ofRows
private theorem box36653_15_gram77_run24_eq : (box36653_15_gram77_run16.bind (run row36653Orientation.signs 2 0xa45154a0)) = box36653_15_gram77_run24 := by decide +kernel

private theorem box36653_15_gram77_run : box36653_15_gram76_left.bind (run row36653Orientation.signs 26 0xa45154a0a45040a5a054a083a052a34254a142515480438032104085a15440515480405154803120a28540515480318081502150) = box36653_15_gram77_run24 :=
  run_from_eq row36653Orientation.signs 8 18 0xa45154a0a45040a5a054a083a052a34254a142515480438032104085a15440515480405154803120a28540515480318081502150 box36653_15_gram77_run0_eq (run_from_eq row36653Orientation.signs 8 10 0xa45154a0a45040a5a054a083a052a34254a142515480438032104085a154405154804051 box36653_15_gram77_run8_eq (run_from_eq row36653Orientation.signs 8 2 0xa45154a0a45040a5a054a083a052a34254a14251 box36653_15_gram77_run16_eq (box36653_15_gram77_run24_eq)))

def box36653_15_gram77 : Tree 11 := .close 26 0xa45154a0a45040a5a054a083a052a34254a142515480438032104085a15440515480405154803120a28540515480318081502150
private theorem box36653_15_gram77_checked : box36653_15_gram77.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram76_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram77_run (by decide +kernel)

private def box36653_15_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram76_right.bind (run row36653Orientation.signs 8 0x6042643242514051502154a0a480324043a821a580a46084a0544263643254a1a4514251405154a0a450a3403240a21043a821a54263a152643254a1a251a051405154a04380a450a250a150a340324021a54263643254a14251a051405154a04380a450a250a150a210a08354a1a340a154a054a08354a1405154804380a15454a140515480a152a052405154803210a2854081318081502150))).map Grid.toRows)
private def box36653_15_gram78_run0 : Option (Grid 11) := box36653_15_gram78_run0Rows.map Grid.ofRows
private theorem box36653_15_gram78_run0_eq : (box36653_15_gram76_right.bind (run row36653Orientation.signs 8 0x6042643242514051502154a0a480324043a821a580a46084a0544263643254a1a4514251405154a0a450a3403240a21043a821a54263a152643254a1a251a051405154a04380a450a250a150a340324021a54263643254a14251a051405154a04380a450a250a150a210a08354a1a340a154a054a08354a1405154804380a15454a140515480a152a052405154803210a2854081318081502150)) = box36653_15_gram78_run0 := by decide +kernel

private def box36653_15_gram78_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram78_run0.bind (run row36653Orientation.signs 8 0x6042643242514051502154a0a480324043a821a580a46084a0544263643254a1a4514251405154a0a450a3403240a21043a821a54263a152643254a1a251a051405154a04380a450a250a150a340324021a54263643254a14251a051405154a04380a450a250a150a210a08354a1a340a154a054a08354a1405154804380a15454a140515480a152a052))).map Grid.toRows)
private def box36653_15_gram78_run8 : Option (Grid 11) := box36653_15_gram78_run8Rows.map Grid.ofRows
private theorem box36653_15_gram78_run8_eq : (box36653_15_gram78_run0.bind (run row36653Orientation.signs 8 0x6042643242514051502154a0a480324043a821a580a46084a0544263643254a1a4514251405154a0a450a3403240a21043a821a54263a152643254a1a251a051405154a04380a450a250a150a340324021a54263643254a14251a051405154a04380a450a250a150a210a08354a1a340a154a054a08354a1405154804380a15454a140515480a152a052)) = box36653_15_gram78_run8 := by decide +kernel

private def box36653_15_gram78_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram78_run8.bind (run row36653Orientation.signs 8 0x6042643242514051502154a0a480324043a821a580a46084a0544263643254a1a4514251405154a0a450a3403240a21043a821a54263a152643254a1a251a051405154a04380a450a250a150a340324021a54263643254a14251a051405154a04380a450a250a150a210a08354a1a340a154a054a08354a14051))).map Grid.toRows)
private def box36653_15_gram78_run16 : Option (Grid 11) := box36653_15_gram78_run16Rows.map Grid.ofRows
private theorem box36653_15_gram78_run16_eq : (box36653_15_gram78_run8.bind (run row36653Orientation.signs 8 0x6042643242514051502154a0a480324043a821a580a46084a0544263643254a1a4514251405154a0a450a3403240a21043a821a54263a152643254a1a251a051405154a04380a450a250a150a340324021a54263643254a14251a051405154a04380a450a250a150a210a08354a1a340a154a054a08354a14051)) = box36653_15_gram78_run16 := by decide +kernel

private def box36653_15_gram78_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram78_run16.bind (run row36653Orientation.signs 8 0x6042643242514051502154a0a480324043a821a580a46084a0544263643254a1a4514251405154a0a450a3403240a21043a821a54263a152643254a1a251a051405154a04380a450a250a150a340324021a54263643254a14251a051405154a04380a450a250a150a210))).map Grid.toRows)
private def box36653_15_gram78_run24 : Option (Grid 11) := box36653_15_gram78_run24Rows.map Grid.ofRows
private theorem box36653_15_gram78_run24_eq : (box36653_15_gram78_run16.bind (run row36653Orientation.signs 8 0x6042643242514051502154a0a480324043a821a580a46084a0544263643254a1a4514251405154a0a450a3403240a21043a821a54263a152643254a1a251a051405154a04380a450a250a150a340324021a54263643254a14251a051405154a04380a450a250a150a210)) = box36653_15_gram78_run24 := by decide +kernel

private def box36653_15_gram78_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram78_run24.bind (run row36653Orientation.signs 8 0x6042643242514051502154a0a480324043a821a580a46084a0544263643254a1a4514251405154a0a450a3403240a21043a821a54263a152643254a1a251a051405154a04380a450a250a150a340324021a54263643254a14251))).map Grid.toRows)
private def box36653_15_gram78_run32 : Option (Grid 11) := box36653_15_gram78_run32Rows.map Grid.ofRows
private theorem box36653_15_gram78_run32_eq : (box36653_15_gram78_run24.bind (run row36653Orientation.signs 8 0x6042643242514051502154a0a480324043a821a580a46084a0544263643254a1a4514251405154a0a450a3403240a21043a821a54263a152643254a1a251a051405154a04380a450a250a150a340324021a54263643254a14251)) = box36653_15_gram78_run32 := by decide +kernel

private def box36653_15_gram78_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram78_run32.bind (run row36653Orientation.signs 8 0x6042643242514051502154a0a480324043a821a580a46084a0544263643254a1a4514251405154a0a450a3403240a21043a821a54263a152643254a1a251a051405154a04380a450a250))).map Grid.toRows)
private def box36653_15_gram78_run40 : Option (Grid 11) := box36653_15_gram78_run40Rows.map Grid.ofRows
private theorem box36653_15_gram78_run40_eq : (box36653_15_gram78_run32.bind (run row36653Orientation.signs 8 0x6042643242514051502154a0a480324043a821a580a46084a0544263643254a1a4514251405154a0a450a3403240a21043a821a54263a152643254a1a251a051405154a04380a450a250)) = box36653_15_gram78_run40 := by decide +kernel

private def box36653_15_gram78_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram78_run40.bind (run row36653Orientation.signs 8 0x6042643242514051502154a0a480324043a821a580a46084a0544263643254a1a4514251405154a0a450a3403240a21043a821a54263a1526432))).map Grid.toRows)
private def box36653_15_gram78_run48 : Option (Grid 11) := box36653_15_gram78_run48Rows.map Grid.ofRows
private theorem box36653_15_gram78_run48_eq : (box36653_15_gram78_run40.bind (run row36653Orientation.signs 8 0x6042643242514051502154a0a480324043a821a580a46084a0544263643254a1a4514251405154a0a450a3403240a21043a821a54263a1526432)) = box36653_15_gram78_run48 := by decide +kernel

private def box36653_15_gram78_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram78_run48.bind (run row36653Orientation.signs 8 0x6042643242514051502154a0a480324043a821a580a46084a0544263643254a1a4514251405154a0a450))).map Grid.toRows)
private def box36653_15_gram78_run56 : Option (Grid 11) := box36653_15_gram78_run56Rows.map Grid.ofRows
private theorem box36653_15_gram78_run56_eq : (box36653_15_gram78_run48.bind (run row36653Orientation.signs 8 0x6042643242514051502154a0a480324043a821a580a46084a0544263643254a1a4514251405154a0a450)) = box36653_15_gram78_run56 := by decide +kernel

private def box36653_15_gram78_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram78_run56.bind (run row36653Orientation.signs 8 0x6042643242514051502154a0a480324043a821a580a46084a054))).map Grid.toRows)
private def box36653_15_gram78_run64 : Option (Grid 11) := box36653_15_gram78_run64Rows.map Grid.ofRows
private theorem box36653_15_gram78_run64_eq : (box36653_15_gram78_run56.bind (run row36653Orientation.signs 8 0x6042643242514051502154a0a480324043a821a580a46084a054)) = box36653_15_gram78_run64 := by decide +kernel

private def box36653_15_gram78_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram78_run64.bind (run row36653Orientation.signs 5 0x60426432425140515021))).map Grid.toRows)
private def box36653_15_gram78_run72 : Option (Grid 11) := box36653_15_gram78_run72Rows.map Grid.ofRows
private theorem box36653_15_gram78_run72_eq : (box36653_15_gram78_run64.bind (run row36653Orientation.signs 5 0x60426432425140515021)) = box36653_15_gram78_run72 := by decide +kernel

private theorem box36653_15_gram78_run : box36653_15_gram76_right.bind (run row36653Orientation.signs 77 0x6042643242514051502154a0a480324043a821a580a46084a0544263643254a1a4514251405154a0a450a3403240a21043a821a54263a152643254a1a251a051405154a04380a450a250a150a340324021a54263643254a14251a051405154a04380a450a250a150a210a08354a1a340a154a054a08354a1405154804380a15454a140515480a152a052405154803210a2854081318081502150) = box36653_15_gram78_run72 :=
  run_from_eq row36653Orientation.signs 8 69 0x6042643242514051502154a0a480324043a821a580a46084a0544263643254a1a4514251405154a0a450a3403240a21043a821a54263a152643254a1a251a051405154a04380a450a250a150a340324021a54263643254a14251a051405154a04380a450a250a150a210a08354a1a340a154a054a08354a1405154804380a15454a140515480a152a052405154803210a2854081318081502150 box36653_15_gram78_run0_eq (run_from_eq row36653Orientation.signs 8 61 0x6042643242514051502154a0a480324043a821a580a46084a0544263643254a1a4514251405154a0a450a3403240a21043a821a54263a152643254a1a251a051405154a04380a450a250a150a340324021a54263643254a14251a051405154a04380a450a250a150a210a08354a1a340a154a054a08354a1405154804380a15454a140515480a152a052 box36653_15_gram78_run8_eq (run_from_eq row36653Orientation.signs 8 53 0x6042643242514051502154a0a480324043a821a580a46084a0544263643254a1a4514251405154a0a450a3403240a21043a821a54263a152643254a1a251a051405154a04380a450a250a150a340324021a54263643254a14251a051405154a04380a450a250a150a210a08354a1a340a154a054a08354a14051 box36653_15_gram78_run16_eq (run_from_eq row36653Orientation.signs 8 45 0x6042643242514051502154a0a480324043a821a580a46084a0544263643254a1a4514251405154a0a450a3403240a21043a821a54263a152643254a1a251a051405154a04380a450a250a150a340324021a54263643254a14251a051405154a04380a450a250a150a210 box36653_15_gram78_run24_eq (run_from_eq row36653Orientation.signs 8 37 0x6042643242514051502154a0a480324043a821a580a46084a0544263643254a1a4514251405154a0a450a3403240a21043a821a54263a152643254a1a251a051405154a04380a450a250a150a340324021a54263643254a14251 box36653_15_gram78_run32_eq (run_from_eq row36653Orientation.signs 8 29 0x6042643242514051502154a0a480324043a821a580a46084a0544263643254a1a4514251405154a0a450a3403240a21043a821a54263a152643254a1a251a051405154a04380a450a250 box36653_15_gram78_run40_eq (run_from_eq row36653Orientation.signs 8 21 0x6042643242514051502154a0a480324043a821a580a46084a0544263643254a1a4514251405154a0a450a3403240a21043a821a54263a1526432 box36653_15_gram78_run48_eq (run_from_eq row36653Orientation.signs 8 13 0x6042643242514051502154a0a480324043a821a580a46084a0544263643254a1a4514251405154a0a450 box36653_15_gram78_run56_eq (run_from_eq row36653Orientation.signs 8 5 0x6042643242514051502154a0a480324043a821a580a46084a054 box36653_15_gram78_run64_eq (box36653_15_gram78_run72_eq)))))))))

def box36653_15_gram78 : Tree 11 := .close 77 0x6042643242514051502154a0a480324043a821a580a46084a0544263643254a1a4514251405154a0a450a3403240a21043a821a54263a152643254a1a251a051405154a04380a450a250a150a340324021a54263643254a14251a051405154a04380a450a250a150a210a08354a1a340a154a054a08354a1405154804380a15454a140515480a152a052405154803210a2854081318081502150
private theorem box36653_15_gram78_checked : box36653_15_gram78.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram76_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram78_run (by decide +kernel)

def box36653_15_gram76 : Tree 11 := .split 0 0x0 0 5 (78309170554478) box36653_15_gram77 box36653_15_gram78
private theorem box36653_15_gram76_checked : box36653_15_gram76.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram62_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram76_run box36653_15_gram76_left_eq box36653_15_gram76_right_eq box36653_15_gram77_checked box36653_15_gram78_checked

def box36653_15_gram62 : Tree 11 := .split 0 0x0 5 8 (-53751889668118) box36653_15_gram63 box36653_15_gram76
private theorem box36653_15_gram62_checked : box36653_15_gram62.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram56_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram62_run box36653_15_gram62_left_eq box36653_15_gram62_right_eq box36653_15_gram63_checked box36653_15_gram76_checked

def box36653_15_gram56 : Tree 11 := .split 2 0x31202150 0 8 (53751889668118) box36653_15_gram57 box36653_15_gram62
private theorem box36653_15_gram56_checked : box36653_15_gram56.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram46_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram56_run box36653_15_gram56_left_eq box36653_15_gram56_right_eq box36653_15_gram57_checked box36653_15_gram62_checked

def box36653_15_gram46 : Tree 11 := .split 0 0x0 0 5 (53751889668118) box36653_15_gram47 box36653_15_gram56
private theorem box36653_15_gram46_checked : box36653_15_gram46.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram2_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram46_run box36653_15_gram46_left_eq box36653_15_gram46_right_eq box36653_15_gram47_checked box36653_15_gram56_checked

def box36653_15_gram2 : Tree 11 := .split 0 0x0 5 8 (-102866451440838) box36653_15_gram3 box36653_15_gram46
theorem box36653_15_gram2_checked : box36653_15_gram2.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram1_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram2_run box36653_15_gram2_left_eq box36653_15_gram2_right_eq box36653_15_gram3_checked box36653_15_gram46_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
