module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box14.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box14.Bounds

/-! # Gram checks for row 36653 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36653_14_gram2_run : box36653_14_gram1_left.bind (run row36653Orientation.signs 0 0x0) = box36653_14_gram1_left :=
  run_from_zero row36653Orientation.signs 0 box36653_14_gram1_left

private def box36653_14_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram1_left 0 0 5 8 (-102039267064658) false).map Grid.toRows)
private def box36653_14_gram2_left : Option (Grid 11) := box36653_14_gram2_leftRows.map Grid.ofRows
private theorem box36653_14_gram2_left_eq : splitChild? row36653Orientation.signs box36653_14_gram1_left 0 0 5 8 (-102039267064658) false = box36653_14_gram2_left := by decide +kernel

private def box36653_14_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram1_left 0 0 5 8 (-102039267064658) true).map Grid.toRows)
private def box36653_14_gram2_right : Option (Grid 11) := box36653_14_gram2_rightRows.map Grid.ofRows
private theorem box36653_14_gram2_right_eq : splitChild? row36653Orientation.signs box36653_14_gram1_left 0 0 5 8 (-102039267064658) true = box36653_14_gram2_right := by decide +kernel

private theorem box36653_14_gram3_run : box36653_14_gram2_left.bind (run row36653Orientation.signs 0 0x0) = box36653_14_gram2_left :=
  run_from_zero row36653Orientation.signs 0 box36653_14_gram2_left

private def box36653_14_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram2_left 0 0 0 5 (52726045636846) false).map Grid.toRows)
private def box36653_14_gram3_left : Option (Grid 11) := box36653_14_gram3_leftRows.map Grid.ofRows
private theorem box36653_14_gram3_left_eq : splitChild? row36653Orientation.signs box36653_14_gram2_left 0 0 0 5 (52726045636846) false = box36653_14_gram3_left := by decide +kernel

private def box36653_14_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram2_left 0 0 0 5 (52726045636846) true).map Grid.toRows)
private def box36653_14_gram3_right : Option (Grid 11) := box36653_14_gram3_rightRows.map Grid.ofRows
private theorem box36653_14_gram3_right_eq : splitChild? row36653Orientation.signs box36653_14_gram2_left 0 0 0 5 (52726045636846) true = box36653_14_gram3_right := by decide +kernel

private def box36653_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram3_left.bind (run row36653Orientation.signs 3 0x5021a0512150))).map Grid.toRows)
private def box36653_14_gram4_run0 : Option (Grid 11) := box36653_14_gram4_run0Rows.map Grid.ofRows
private theorem box36653_14_gram4_run0_eq : (box36653_14_gram3_left.bind (run row36653Orientation.signs 3 0x5021a0512150)) = box36653_14_gram4_run0 := by decide +kernel

private theorem box36653_14_gram4_run : box36653_14_gram3_left.bind (run row36653Orientation.signs 3 0x5021a0512150) = box36653_14_gram4_run0 :=
  box36653_14_gram4_run0_eq

private def box36653_14_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram4_run0 0 0 0 8 (52726045636846) false).map Grid.toRows)
private def box36653_14_gram4_left : Option (Grid 11) := box36653_14_gram4_leftRows.map Grid.ofRows
private theorem box36653_14_gram4_left_eq : splitChild? row36653Orientation.signs box36653_14_gram4_run0 0 0 0 8 (52726045636846) false = box36653_14_gram4_left := by decide +kernel

private def box36653_14_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram4_run0 0 0 0 8 (52726045636846) true).map Grid.toRows)
private def box36653_14_gram4_right : Option (Grid 11) := box36653_14_gram4_rightRows.map Grid.ofRows
private theorem box36653_14_gram4_right_eq : splitChild? row36653Orientation.signs box36653_14_gram4_run0 0 0 0 8 (52726045636846) true = box36653_14_gram4_right := by decide +kernel

private def box36653_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram4_left.bind (run row36653Orientation.signs 8 0x80a5a083a052a2858510821080a5a083502181502150851080a5a083502121508510))).map Grid.toRows)
private def box36653_14_gram5_run0 : Option (Grid 11) := box36653_14_gram5_run0Rows.map Grid.ofRows
private theorem box36653_14_gram5_run0_eq : (box36653_14_gram4_left.bind (run row36653Orientation.signs 8 0x80a5a083a052a2858510821080a5a083502181502150851080a5a083502121508510)) = box36653_14_gram5_run0 := by decide +kernel

private def box36653_14_gram5_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram5_run0.bind (run row36653Orientation.signs 8 0x80a5a083a052a2858510821080a5a0835021))).map Grid.toRows)
private def box36653_14_gram5_run8 : Option (Grid 11) := box36653_14_gram5_run8Rows.map Grid.ofRows
private theorem box36653_14_gram5_run8_eq : (box36653_14_gram5_run0.bind (run row36653Orientation.signs 8 0x80a5a083a052a2858510821080a5a0835021)) = box36653_14_gram5_run8 := by decide +kernel

private def box36653_14_gram5_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram5_run8.bind (run row36653Orientation.signs 1 0x80a5))).map Grid.toRows)
private def box36653_14_gram5_run16 : Option (Grid 11) := box36653_14_gram5_run16Rows.map Grid.ofRows
private theorem box36653_14_gram5_run16_eq : (box36653_14_gram5_run8.bind (run row36653Orientation.signs 1 0x80a5)) = box36653_14_gram5_run16 := by decide +kernel

private theorem box36653_14_gram5_run : box36653_14_gram4_left.bind (run row36653Orientation.signs 17 0x80a5a083a052a2858510821080a5a083502181502150851080a5a083502121508510) = box36653_14_gram5_run16 :=
  run_from_eq row36653Orientation.signs 8 9 0x80a5a083a052a2858510821080a5a083502181502150851080a5a083502121508510 box36653_14_gram5_run0_eq (run_from_eq row36653Orientation.signs 8 1 0x80a5a083a052a2858510821080a5a0835021 box36653_14_gram5_run8_eq (box36653_14_gram5_run16_eq))

def box36653_14_gram5 : Tree 11 := .close 17 0x80a5a083a052a2858510821080a5a083502181502150851080a5a083502121508510
private theorem box36653_14_gram5_checked : box36653_14_gram5.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram4_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram5_run (by decide +kernel)

private def box36653_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram4_right.bind (run row36653Orientation.signs 3 0x8210a0838150))).map Grid.toRows)
private def box36653_14_gram6_run0 : Option (Grid 11) := box36653_14_gram6_run0Rows.map Grid.ofRows
private theorem box36653_14_gram6_run0_eq : (box36653_14_gram4_right.bind (run row36653Orientation.signs 3 0x8210a0838150)) = box36653_14_gram6_run0 := by decide +kernel

private theorem box36653_14_gram6_run : box36653_14_gram4_right.bind (run row36653Orientation.signs 3 0x8210a0838150) = box36653_14_gram6_run0 :=
  box36653_14_gram6_run0_eq

private def box36653_14_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram6_run0 0 0 5 8 (-151352488492470) false).map Grid.toRows)
private def box36653_14_gram6_left : Option (Grid 11) := box36653_14_gram6_leftRows.map Grid.ofRows
private theorem box36653_14_gram6_left_eq : splitChild? row36653Orientation.signs box36653_14_gram6_run0 0 0 5 8 (-151352488492470) false = box36653_14_gram6_left := by decide +kernel

private def box36653_14_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram6_run0 0 0 5 8 (-151352488492470) true).map Grid.toRows)
private def box36653_14_gram6_right : Option (Grid 11) := box36653_14_gram6_rightRows.map Grid.ofRows
private theorem box36653_14_gram6_right_eq : splitChild? row36653Orientation.signs box36653_14_gram6_run0 0 0 5 8 (-151352488492470) true = box36653_14_gram6_right := by decide +kernel

private def box36653_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram6_left.bind (run row36653Orientation.signs 4 0x80a5a085a052a285))).map Grid.toRows)
private def box36653_14_gram7_run0 : Option (Grid 11) := box36653_14_gram7_run0Rows.map Grid.ofRows
private theorem box36653_14_gram7_run0_eq : (box36653_14_gram6_left.bind (run row36653Orientation.signs 4 0x80a5a085a052a285)) = box36653_14_gram7_run0 := by decide +kernel

private theorem box36653_14_gram7_run : box36653_14_gram6_left.bind (run row36653Orientation.signs 4 0x80a5a085a052a285) = box36653_14_gram7_run0 :=
  box36653_14_gram7_run0_eq

def box36653_14_gram7 : Tree 11 := .close 4 0x80a5a085a052a285
private theorem box36653_14_gram7_checked : box36653_14_gram7.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram6_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram7_run (by decide +kernel)

private def box36653_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram6_right.bind (run row36653Orientation.signs 4 0x80a5a085a052a285))).map Grid.toRows)
private def box36653_14_gram8_run0 : Option (Grid 11) := box36653_14_gram8_run0Rows.map Grid.ofRows
private theorem box36653_14_gram8_run0_eq : (box36653_14_gram6_right.bind (run row36653Orientation.signs 4 0x80a5a085a052a285)) = box36653_14_gram8_run0 := by decide +kernel

private theorem box36653_14_gram8_run : box36653_14_gram6_right.bind (run row36653Orientation.signs 4 0x80a5a085a052a285) = box36653_14_gram8_run0 :=
  box36653_14_gram8_run0_eq

def box36653_14_gram8 : Tree 11 := .close 4 0x80a5a085a052a285
private theorem box36653_14_gram8_checked : box36653_14_gram8.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram6_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram8_run (by decide +kernel)

def box36653_14_gram6 : Tree 11 := .split 3 0x8210a0838150 5 8 (-151352488492470) box36653_14_gram7 box36653_14_gram8
private theorem box36653_14_gram6_checked : box36653_14_gram6.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram4_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram6_run box36653_14_gram6_left_eq box36653_14_gram6_right_eq box36653_14_gram7_checked box36653_14_gram8_checked

def box36653_14_gram4 : Tree 11 := .split 3 0x5021a0512150 0 8 (52726045636846) box36653_14_gram5 box36653_14_gram6
private theorem box36653_14_gram4_checked : box36653_14_gram4.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram3_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram4_run box36653_14_gram4_left_eq box36653_14_gram4_right_eq box36653_14_gram5_checked box36653_14_gram6_checked

private def box36653_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram3_right.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_14_gram9_run0 : Option (Grid 11) := box36653_14_gram9_run0Rows.map Grid.ofRows
private theorem box36653_14_gram9_run0_eq : (box36653_14_gram3_right.bind (run row36653Orientation.signs 1 0x2150)) = box36653_14_gram9_run0 := by decide +kernel

private theorem box36653_14_gram9_run : box36653_14_gram3_right.bind (run row36653Orientation.signs 1 0x2150) = box36653_14_gram9_run0 :=
  box36653_14_gram9_run0_eq

private def box36653_14_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram9_run0 0 0 0 8 (52726045636846) false).map Grid.toRows)
private def box36653_14_gram9_left : Option (Grid 11) := box36653_14_gram9_leftRows.map Grid.ofRows
private theorem box36653_14_gram9_left_eq : splitChild? row36653Orientation.signs box36653_14_gram9_run0 0 0 0 8 (52726045636846) false = box36653_14_gram9_left := by decide +kernel

private def box36653_14_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram9_run0 0 0 0 8 (52726045636846) true).map Grid.toRows)
private def box36653_14_gram9_right : Option (Grid 11) := box36653_14_gram9_rightRows.map Grid.ofRows
private theorem box36653_14_gram9_right_eq : splitChild? row36653Orientation.signs box36653_14_gram9_run0 0 0 0 8 (52726045636846) true = box36653_14_gram9_right := by decide +kernel

private def box36653_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram9_left.bind (run row36653Orientation.signs 2 0xa0833180))).map Grid.toRows)
private def box36653_14_gram10_run0 : Option (Grid 11) := box36653_14_gram10_run0Rows.map Grid.ofRows
private theorem box36653_14_gram10_run0_eq : (box36653_14_gram9_left.bind (run row36653Orientation.signs 2 0xa0833180)) = box36653_14_gram10_run0 := by decide +kernel

private theorem box36653_14_gram10_run : box36653_14_gram9_left.bind (run row36653Orientation.signs 2 0xa0833180) = box36653_14_gram10_run0 :=
  box36653_14_gram10_run0_eq

private def box36653_14_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram10_run0 0 0 5 8 (-151352488492470) false).map Grid.toRows)
private def box36653_14_gram10_left : Option (Grid 11) := box36653_14_gram10_leftRows.map Grid.ofRows
private theorem box36653_14_gram10_left_eq : splitChild? row36653Orientation.signs box36653_14_gram10_run0 0 0 5 8 (-151352488492470) false = box36653_14_gram10_left := by decide +kernel

private def box36653_14_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram10_run0 0 0 5 8 (-151352488492470) true).map Grid.toRows)
private def box36653_14_gram10_right : Option (Grid 11) := box36653_14_gram10_rightRows.map Grid.ofRows
private theorem box36653_14_gram10_right_eq : splitChild? row36653Orientation.signs box36653_14_gram10_run0 0 0 5 8 (-151352488492470) true = box36653_14_gram10_right := by decide +kernel

private def box36653_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram10_left.bind (run row36653Orientation.signs 6 0xa052a285821065a854a88150))).map Grid.toRows)
private def box36653_14_gram11_run0 : Option (Grid 11) := box36653_14_gram11_run0Rows.map Grid.ofRows
private theorem box36653_14_gram11_run0_eq : (box36653_14_gram10_left.bind (run row36653Orientation.signs 6 0xa052a285821065a854a88150)) = box36653_14_gram11_run0 := by decide +kernel

private theorem box36653_14_gram11_run : box36653_14_gram10_left.bind (run row36653Orientation.signs 6 0xa052a285821065a854a88150) = box36653_14_gram11_run0 :=
  box36653_14_gram11_run0_eq

private def box36653_14_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram11_run0 0 0 0 5 (77382656350752) false).map Grid.toRows)
private def box36653_14_gram11_left : Option (Grid 11) := box36653_14_gram11_leftRows.map Grid.ofRows
private theorem box36653_14_gram11_left_eq : splitChild? row36653Orientation.signs box36653_14_gram11_run0 0 0 0 5 (77382656350752) false = box36653_14_gram11_left := by decide +kernel

private def box36653_14_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram11_run0 0 0 0 5 (77382656350752) true).map Grid.toRows)
private def box36653_14_gram11_right : Option (Grid 11) := box36653_14_gram11_rightRows.map Grid.ofRows
private theorem box36653_14_gram11_right_eq : splitChild? row36653Orientation.signs box36653_14_gram11_run0 0 0 0 5 (77382656350752) true = box36653_14_gram11_right := by decide +kernel

private def box36653_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram11_left.bind (run row36653Orientation.signs 2 0x80a5a085))).map Grid.toRows)
private def box36653_14_gram12_run0 : Option (Grid 11) := box36653_14_gram12_run0Rows.map Grid.ofRows
private theorem box36653_14_gram12_run0_eq : (box36653_14_gram11_left.bind (run row36653Orientation.signs 2 0x80a5a085)) = box36653_14_gram12_run0 := by decide +kernel

private theorem box36653_14_gram12_run : box36653_14_gram11_left.bind (run row36653Orientation.signs 2 0x80a5a085) = box36653_14_gram12_run0 :=
  box36653_14_gram12_run0_eq

def box36653_14_gram12 : Tree 11 := .close 2 0x80a5a085
private theorem box36653_14_gram12_checked : box36653_14_gram12.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram11_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram12_run (by decide +kernel)

private def box36653_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram11_right.bind (run row36653Orientation.signs 8 0x6350653053a8a3655360a685653253a8a380536053203210a054605240812150))).map Grid.toRows)
private def box36653_14_gram13_run0 : Option (Grid 11) := box36653_14_gram13_run0Rows.map Grid.ofRows
private theorem box36653_14_gram13_run0_eq : (box36653_14_gram11_right.bind (run row36653Orientation.signs 8 0x6350653053a8a3655360a685653253a8a380536053203210a054605240812150)) = box36653_14_gram13_run0 := by decide +kernel

private def box36653_14_gram13_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram13_run0.bind (run row36653Orientation.signs 8 0x6350653053a8a3655360a685653253a8))).map Grid.toRows)
private def box36653_14_gram13_run8 : Option (Grid 11) := box36653_14_gram13_run8Rows.map Grid.ofRows
private theorem box36653_14_gram13_run8_eq : (box36653_14_gram13_run0.bind (run row36653Orientation.signs 8 0x6350653053a8a3655360a685653253a8)) = box36653_14_gram13_run8 := by decide +kernel

private theorem box36653_14_gram13_run : box36653_14_gram11_right.bind (run row36653Orientation.signs 16 0x6350653053a8a3655360a685653253a8a380536053203210a054605240812150) = box36653_14_gram13_run8 :=
  run_from_eq row36653Orientation.signs 8 8 0x6350653053a8a3655360a685653253a8a380536053203210a054605240812150 box36653_14_gram13_run0_eq (box36653_14_gram13_run8_eq)

def box36653_14_gram13 : Tree 11 := .close 16 0x6350653053a8a3655360a685653253a8a380536053203210a054605240812150
private theorem box36653_14_gram13_checked : box36653_14_gram13.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram11_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram13_run (by decide +kernel)

def box36653_14_gram11 : Tree 11 := .split 6 0xa052a285821065a854a88150 0 5 (77382656350752) box36653_14_gram12 box36653_14_gram13
private theorem box36653_14_gram11_checked : box36653_14_gram11.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram10_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram11_run box36653_14_gram11_left_eq box36653_14_gram11_right_eq box36653_14_gram12_checked box36653_14_gram13_checked

private def box36653_14_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram10_right.bind (run row36653Orientation.signs 2 0xa052a285))).map Grid.toRows)
private def box36653_14_gram14_run0 : Option (Grid 11) := box36653_14_gram14_run0Rows.map Grid.ofRows
private theorem box36653_14_gram14_run0_eq : (box36653_14_gram10_right.bind (run row36653Orientation.signs 2 0xa052a285)) = box36653_14_gram14_run0 := by decide +kernel

private theorem box36653_14_gram14_run : box36653_14_gram10_right.bind (run row36653Orientation.signs 2 0xa052a285) = box36653_14_gram14_run0 :=
  box36653_14_gram14_run0_eq

private def box36653_14_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram14_run0 0 0 0 5 (77382656350752) false).map Grid.toRows)
private def box36653_14_gram14_left : Option (Grid 11) := box36653_14_gram14_leftRows.map Grid.ofRows
private theorem box36653_14_gram14_left_eq : splitChild? row36653Orientation.signs box36653_14_gram14_run0 0 0 0 5 (77382656350752) false = box36653_14_gram14_left := by decide +kernel

private def box36653_14_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram14_run0 0 0 0 5 (77382656350752) true).map Grid.toRows)
private def box36653_14_gram14_right : Option (Grid 11) := box36653_14_gram14_rightRows.map Grid.ofRows
private theorem box36653_14_gram14_right_eq : splitChild? row36653Orientation.signs box36653_14_gram14_run0 0 0 0 5 (77382656350752) true = box36653_14_gram14_right := by decide +kernel

private def box36653_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram14_left.bind (run row36653Orientation.signs 1 0xa052))).map Grid.toRows)
private def box36653_14_gram15_run0 : Option (Grid 11) := box36653_14_gram15_run0Rows.map Grid.ofRows
private theorem box36653_14_gram15_run0_eq : (box36653_14_gram14_left.bind (run row36653Orientation.signs 1 0xa052)) = box36653_14_gram15_run0 := by decide +kernel

private theorem box36653_14_gram15_run : box36653_14_gram14_left.bind (run row36653Orientation.signs 1 0xa052) = box36653_14_gram15_run0 :=
  box36653_14_gram15_run0_eq

private def box36653_14_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram15_run0 0 0 0 8 (28069434922940) false).map Grid.toRows)
private def box36653_14_gram15_left : Option (Grid 11) := box36653_14_gram15_leftRows.map Grid.ofRows
private theorem box36653_14_gram15_left_eq : splitChild? row36653Orientation.signs box36653_14_gram15_run0 0 0 0 8 (28069434922940) false = box36653_14_gram15_left := by decide +kernel

private def box36653_14_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram15_run0 0 0 0 8 (28069434922940) true).map Grid.toRows)
private def box36653_14_gram15_right : Option (Grid 11) := box36653_14_gram15_rightRows.map Grid.ofRows
private theorem box36653_14_gram15_right_eq : splitChild? row36653Orientation.signs box36653_14_gram15_run0 0 0 0 8 (28069434922940) true = box36653_14_gram15_right := by decide +kernel

private def box36653_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram15_left.bind (run row36653Orientation.signs 3 0x85a0a085a083))).map Grid.toRows)
private def box36653_14_gram16_run0 : Option (Grid 11) := box36653_14_gram16_run0Rows.map Grid.ofRows
private theorem box36653_14_gram16_run0_eq : (box36653_14_gram15_left.bind (run row36653Orientation.signs 3 0x85a0a085a083)) = box36653_14_gram16_run0 := by decide +kernel

private theorem box36653_14_gram16_run : box36653_14_gram15_left.bind (run row36653Orientation.signs 3 0x85a0a085a083) = box36653_14_gram16_run0 :=
  box36653_14_gram16_run0_eq

def box36653_14_gram16 : Tree 11 := .close 3 0x85a0a085a083
private theorem box36653_14_gram16_checked : box36653_14_gram16.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram15_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram16_run (by decide +kernel)

private def box36653_14_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram15_right.bind (run row36653Orientation.signs 3 0xa08585a0a083))).map Grid.toRows)
private def box36653_14_gram17_run0 : Option (Grid 11) := box36653_14_gram17_run0Rows.map Grid.ofRows
private theorem box36653_14_gram17_run0_eq : (box36653_14_gram15_right.bind (run row36653Orientation.signs 3 0xa08585a0a083)) = box36653_14_gram17_run0 := by decide +kernel

private theorem box36653_14_gram17_run : box36653_14_gram15_right.bind (run row36653Orientation.signs 3 0xa08585a0a083) = box36653_14_gram17_run0 :=
  box36653_14_gram17_run0_eq

def box36653_14_gram17 : Tree 11 := .close 3 0xa08585a0a083
private theorem box36653_14_gram17_checked : box36653_14_gram17.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram15_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram17_run (by decide +kernel)

def box36653_14_gram15 : Tree 11 := .split 1 0xa052 0 8 (28069434922940) box36653_14_gram16 box36653_14_gram17
private theorem box36653_14_gram15_checked : box36653_14_gram15.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram14_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram15_run box36653_14_gram15_left_eq box36653_14_gram15_right_eq box36653_14_gram16_checked box36653_14_gram17_checked

private def box36653_14_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram14_right.bind (run row36653Orientation.signs 1 0x3120))).map Grid.toRows)
private def box36653_14_gram18_run0 : Option (Grid 11) := box36653_14_gram18_run0Rows.map Grid.ofRows
private theorem box36653_14_gram18_run0_eq : (box36653_14_gram14_right.bind (run row36653Orientation.signs 1 0x3120)) = box36653_14_gram18_run0 := by decide +kernel

private theorem box36653_14_gram18_run : box36653_14_gram14_right.bind (run row36653Orientation.signs 1 0x3120) = box36653_14_gram18_run0 :=
  box36653_14_gram18_run0_eq

private def box36653_14_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram18_run0 0 0 0 8 (28069434922940) false).map Grid.toRows)
private def box36653_14_gram18_left : Option (Grid 11) := box36653_14_gram18_leftRows.map Grid.ofRows
private theorem box36653_14_gram18_left_eq : splitChild? row36653Orientation.signs box36653_14_gram18_run0 0 0 0 8 (28069434922940) false = box36653_14_gram18_left := by decide +kernel

private def box36653_14_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram18_run0 0 0 0 8 (28069434922940) true).map Grid.toRows)
private def box36653_14_gram18_right : Option (Grid 11) := box36653_14_gram18_rightRows.map Grid.ofRows
private theorem box36653_14_gram18_right_eq : splitChild? row36653Orientation.signs box36653_14_gram18_run0 0 0 0 8 (28069434922940) true = box36653_14_gram18_right := by decide +kernel

private def box36653_14_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram18_left.bind (run row36653Orientation.signs 8 0x5031315053a885a0a3805310a085a0833180))).map Grid.toRows)
private def box36653_14_gram19_run0 : Option (Grid 11) := box36653_14_gram19_run0Rows.map Grid.ofRows
private theorem box36653_14_gram19_run0_eq : (box36653_14_gram18_left.bind (run row36653Orientation.signs 8 0x5031315053a885a0a3805310a085a0833180)) = box36653_14_gram19_run0 := by decide +kernel

private def box36653_14_gram19_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram19_run0.bind (run row36653Orientation.signs 1 0x5031))).map Grid.toRows)
private def box36653_14_gram19_run8 : Option (Grid 11) := box36653_14_gram19_run8Rows.map Grid.ofRows
private theorem box36653_14_gram19_run8_eq : (box36653_14_gram19_run0.bind (run row36653Orientation.signs 1 0x5031)) = box36653_14_gram19_run8 := by decide +kernel

private theorem box36653_14_gram19_run : box36653_14_gram18_left.bind (run row36653Orientation.signs 9 0x5031315053a885a0a3805310a085a0833180) = box36653_14_gram19_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x5031315053a885a0a3805310a085a0833180 box36653_14_gram19_run0_eq (box36653_14_gram19_run8_eq)

def box36653_14_gram19 : Tree 11 := .close 9 0x5031315053a885a0a3805310a085a0833180
private theorem box36653_14_gram19_checked : box36653_14_gram19.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram18_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram19_run (by decide +kernel)

private def box36653_14_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram18_right.bind (run row36653Orientation.signs 1 0xa083))).map Grid.toRows)
private def box36653_14_gram20_run0 : Option (Grid 11) := box36653_14_gram20_run0Rows.map Grid.ofRows
private theorem box36653_14_gram20_run0_eq : (box36653_14_gram18_right.bind (run row36653Orientation.signs 1 0xa083)) = box36653_14_gram20_run0 := by decide +kernel

private theorem box36653_14_gram20_run : box36653_14_gram18_right.bind (run row36653Orientation.signs 1 0xa083) = box36653_14_gram20_run0 :=
  box36653_14_gram20_run0_eq

private def box36653_14_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram20_run0 0 0 5 8 (-126695877778564) false).map Grid.toRows)
private def box36653_14_gram20_left : Option (Grid 11) := box36653_14_gram20_leftRows.map Grid.ofRows
private theorem box36653_14_gram20_left_eq : splitChild? row36653Orientation.signs box36653_14_gram20_run0 0 0 5 8 (-126695877778564) false = box36653_14_gram20_left := by decide +kernel

private def box36653_14_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram20_run0 0 0 5 8 (-126695877778564) true).map Grid.toRows)
private def box36653_14_gram20_right : Option (Grid 11) := box36653_14_gram20_rightRows.map Grid.ofRows
private theorem box36653_14_gram20_right_eq : splitChild? row36653Orientation.signs box36653_14_gram20_run0 0 0 5 8 (-126695877778564) true = box36653_14_gram20_right := by decide +kernel

private def box36653_14_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram20_left.bind (run row36653Orientation.signs 2 0x80a5a085))).map Grid.toRows)
private def box36653_14_gram21_run0 : Option (Grid 11) := box36653_14_gram21_run0Rows.map Grid.ofRows
private theorem box36653_14_gram21_run0_eq : (box36653_14_gram20_left.bind (run row36653Orientation.signs 2 0x80a5a085)) = box36653_14_gram21_run0 := by decide +kernel

private theorem box36653_14_gram21_run : box36653_14_gram20_left.bind (run row36653Orientation.signs 2 0x80a5a085) = box36653_14_gram21_run0 :=
  box36653_14_gram21_run0_eq

def box36653_14_gram21 : Tree 11 := .close 2 0x80a5a085
private theorem box36653_14_gram21_checked : box36653_14_gram21.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram20_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram21_run (by decide +kernel)

private def box36653_14_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram20_right.bind (run row36653Orientation.signs 7 0x31a0a380a1803180815080a5a085))).map Grid.toRows)
private def box36653_14_gram22_run0 : Option (Grid 11) := box36653_14_gram22_run0Rows.map Grid.ofRows
private theorem box36653_14_gram22_run0_eq : (box36653_14_gram20_right.bind (run row36653Orientation.signs 7 0x31a0a380a1803180815080a5a085)) = box36653_14_gram22_run0 := by decide +kernel

private theorem box36653_14_gram22_run : box36653_14_gram20_right.bind (run row36653Orientation.signs 7 0x31a0a380a1803180815080a5a085) = box36653_14_gram22_run0 :=
  box36653_14_gram22_run0_eq

def box36653_14_gram22 : Tree 11 := .close 7 0x31a0a380a1803180815080a5a085
private theorem box36653_14_gram22_checked : box36653_14_gram22.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram20_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram22_run (by decide +kernel)

def box36653_14_gram20 : Tree 11 := .split 1 0xa083 5 8 (-126695877778564) box36653_14_gram21 box36653_14_gram22
private theorem box36653_14_gram20_checked : box36653_14_gram20.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram18_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram20_run box36653_14_gram20_left_eq box36653_14_gram20_right_eq box36653_14_gram21_checked box36653_14_gram22_checked

def box36653_14_gram18 : Tree 11 := .split 1 0x3120 0 8 (28069434922940) box36653_14_gram19 box36653_14_gram20
private theorem box36653_14_gram18_checked : box36653_14_gram18.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram14_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram18_run box36653_14_gram18_left_eq box36653_14_gram18_right_eq box36653_14_gram19_checked box36653_14_gram20_checked

def box36653_14_gram14 : Tree 11 := .split 2 0xa052a285 0 5 (77382656350752) box36653_14_gram15 box36653_14_gram18
private theorem box36653_14_gram14_checked : box36653_14_gram14.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram10_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram14_run box36653_14_gram14_left_eq box36653_14_gram14_right_eq box36653_14_gram15_checked box36653_14_gram18_checked

def box36653_14_gram10 : Tree 11 := .split 2 0xa0833180 5 8 (-151352488492470) box36653_14_gram11 box36653_14_gram14
private theorem box36653_14_gram10_checked : box36653_14_gram10.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram9_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram10_run box36653_14_gram10_left_eq box36653_14_gram10_right_eq box36653_14_gram11_checked box36653_14_gram14_checked

private def box36653_14_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram9_right.bind (run row36653Orientation.signs 1 0xa083))).map Grid.toRows)
private def box36653_14_gram23_run0 : Option (Grid 11) := box36653_14_gram23_run0Rows.map Grid.ofRows
private theorem box36653_14_gram23_run0_eq : (box36653_14_gram9_right.bind (run row36653Orientation.signs 1 0xa083)) = box36653_14_gram23_run0 := by decide +kernel

private theorem box36653_14_gram23_run : box36653_14_gram9_right.bind (run row36653Orientation.signs 1 0xa083) = box36653_14_gram23_run0 :=
  box36653_14_gram23_run0_eq

private def box36653_14_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram23_run0 0 0 5 8 (-151352488492470) false).map Grid.toRows)
private def box36653_14_gram23_left : Option (Grid 11) := box36653_14_gram23_leftRows.map Grid.ofRows
private theorem box36653_14_gram23_left_eq : splitChild? row36653Orientation.signs box36653_14_gram23_run0 0 0 5 8 (-151352488492470) false = box36653_14_gram23_left := by decide +kernel

private def box36653_14_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram23_run0 0 0 5 8 (-151352488492470) true).map Grid.toRows)
private def box36653_14_gram23_right : Option (Grid 11) := box36653_14_gram23_rightRows.map Grid.ofRows
private theorem box36653_14_gram23_right_eq : splitChild? row36653Orientation.signs box36653_14_gram23_run0 0 0 5 8 (-151352488492470) true = box36653_14_gram23_right := by decide +kernel

private def box36653_14_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram23_left.bind (run row36653Orientation.signs 5 0xa285821065a854a88150))).map Grid.toRows)
private def box36653_14_gram24_run0 : Option (Grid 11) := box36653_14_gram24_run0Rows.map Grid.ofRows
private theorem box36653_14_gram24_run0_eq : (box36653_14_gram23_left.bind (run row36653Orientation.signs 5 0xa285821065a854a88150)) = box36653_14_gram24_run0 := by decide +kernel

private theorem box36653_14_gram24_run : box36653_14_gram23_left.bind (run row36653Orientation.signs 5 0xa285821065a854a88150) = box36653_14_gram24_run0 :=
  box36653_14_gram24_run0_eq

private def box36653_14_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram24_run0 0 0 0 5 (77382656350752) false).map Grid.toRows)
private def box36653_14_gram24_left : Option (Grid 11) := box36653_14_gram24_leftRows.map Grid.ofRows
private theorem box36653_14_gram24_left_eq : splitChild? row36653Orientation.signs box36653_14_gram24_run0 0 0 0 5 (77382656350752) false = box36653_14_gram24_left := by decide +kernel

private def box36653_14_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram24_run0 0 0 0 5 (77382656350752) true).map Grid.toRows)
private def box36653_14_gram24_right : Option (Grid 11) := box36653_14_gram24_rightRows.map Grid.ofRows
private theorem box36653_14_gram24_right_eq : splitChild? row36653Orientation.signs box36653_14_gram24_run0 0 0 0 5 (77382656350752) true = box36653_14_gram24_right := by decide +kernel

private def box36653_14_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram24_left.bind (run row36653Orientation.signs 8 0x80a5a083a34243804210321080a540a5a285a085a08385a03180821050a880a5a054a052a254421040a5a052405181502150))).map Grid.toRows)
private def box36653_14_gram25_run0 : Option (Grid 11) := box36653_14_gram25_run0Rows.map Grid.ofRows
private theorem box36653_14_gram25_run0_eq : (box36653_14_gram24_left.bind (run row36653Orientation.signs 8 0x80a5a083a34243804210321080a540a5a285a085a08385a03180821050a880a5a054a052a254421040a5a052405181502150)) = box36653_14_gram25_run0 := by decide +kernel

private def box36653_14_gram25_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram25_run0.bind (run row36653Orientation.signs 8 0x80a5a083a34243804210321080a540a5a285a085a08385a03180821050a880a5a054))).map Grid.toRows)
private def box36653_14_gram25_run8 : Option (Grid 11) := box36653_14_gram25_run8Rows.map Grid.ofRows
private theorem box36653_14_gram25_run8_eq : (box36653_14_gram25_run0.bind (run row36653Orientation.signs 8 0x80a5a083a34243804210321080a540a5a285a085a08385a03180821050a880a5a054)) = box36653_14_gram25_run8 := by decide +kernel

private def box36653_14_gram25_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram25_run8.bind (run row36653Orientation.signs 8 0x80a5a083a34243804210321080a540a5a285))).map Grid.toRows)
private def box36653_14_gram25_run16 : Option (Grid 11) := box36653_14_gram25_run16Rows.map Grid.ofRows
private theorem box36653_14_gram25_run16_eq : (box36653_14_gram25_run8.bind (run row36653Orientation.signs 8 0x80a5a083a34243804210321080a540a5a285)) = box36653_14_gram25_run16 := by decide +kernel

private def box36653_14_gram25_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram25_run16.bind (run row36653Orientation.signs 1 0x80a5))).map Grid.toRows)
private def box36653_14_gram25_run24 : Option (Grid 11) := box36653_14_gram25_run24Rows.map Grid.ofRows
private theorem box36653_14_gram25_run24_eq : (box36653_14_gram25_run16.bind (run row36653Orientation.signs 1 0x80a5)) = box36653_14_gram25_run24 := by decide +kernel

private theorem box36653_14_gram25_run : box36653_14_gram24_left.bind (run row36653Orientation.signs 25 0x80a5a083a34243804210321080a540a5a285a085a08385a03180821050a880a5a054a052a254421040a5a052405181502150) = box36653_14_gram25_run24 :=
  run_from_eq row36653Orientation.signs 8 17 0x80a5a083a34243804210321080a540a5a285a085a08385a03180821050a880a5a054a052a254421040a5a052405181502150 box36653_14_gram25_run0_eq (run_from_eq row36653Orientation.signs 8 9 0x80a5a083a34243804210321080a540a5a285a085a08385a03180821050a880a5a054 box36653_14_gram25_run8_eq (run_from_eq row36653Orientation.signs 8 1 0x80a5a083a34243804210321080a540a5a285 box36653_14_gram25_run16_eq (box36653_14_gram25_run24_eq)))

def box36653_14_gram25 : Tree 11 := .close 25 0x80a5a083a34243804210321080a540a5a285a085a08385a03180821050a880a5a054a052a254421040a5a052405181502150
private theorem box36653_14_gram25_checked : box36653_14_gram25.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram24_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram25_run (by decide +kernel)

private def box36653_14_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram24_right.bind (run row36653Orientation.signs 6 0xa054a052a285821060522150))).map Grid.toRows)
private def box36653_14_gram26_run0 : Option (Grid 11) := box36653_14_gram26_run0Rows.map Grid.ofRows
private theorem box36653_14_gram26_run0_eq : (box36653_14_gram24_right.bind (run row36653Orientation.signs 6 0xa054a052a285821060522150)) = box36653_14_gram26_run0 := by decide +kernel

private theorem box36653_14_gram26_run : box36653_14_gram24_right.bind (run row36653Orientation.signs 6 0xa054a052a285821060522150) = box36653_14_gram26_run0 :=
  box36653_14_gram26_run0_eq

private def box36653_14_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram26_run0 0 0 0 8 (77382656350752) false).map Grid.toRows)
private def box36653_14_gram26_left : Option (Grid 11) := box36653_14_gram26_leftRows.map Grid.ofRows
private theorem box36653_14_gram26_left_eq : splitChild? row36653Orientation.signs box36653_14_gram26_run0 0 0 0 8 (77382656350752) false = box36653_14_gram26_left := by decide +kernel

private def box36653_14_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram26_run0 0 0 0 8 (77382656350752) true).map Grid.toRows)
private def box36653_14_gram26_right : Option (Grid 11) := box36653_14_gram26_rightRows.map Grid.ofRows
private theorem box36653_14_gram26_right_eq : splitChild? row36653Orientation.signs box36653_14_gram26_run0 0 0 0 8 (77382656350752) true = box36653_14_gram26_right := by decide +kernel

private def box36653_14_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram26_left.bind (run row36653Orientation.signs 8 0x50a880a5a083a362a680a68282103210a285318081508210))).map Grid.toRows)
private def box36653_14_gram27_run0 : Option (Grid 11) := box36653_14_gram27_run0Rows.map Grid.ofRows
private theorem box36653_14_gram27_run0_eq : (box36653_14_gram26_left.bind (run row36653Orientation.signs 8 0x50a880a5a083a362a680a68282103210a285318081508210)) = box36653_14_gram27_run0 := by decide +kernel

private def box36653_14_gram27_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram27_run0.bind (run row36653Orientation.signs 4 0x50a880a5a083a362))).map Grid.toRows)
private def box36653_14_gram27_run8 : Option (Grid 11) := box36653_14_gram27_run8Rows.map Grid.ofRows
private theorem box36653_14_gram27_run8_eq : (box36653_14_gram27_run0.bind (run row36653Orientation.signs 4 0x50a880a5a083a362)) = box36653_14_gram27_run8 := by decide +kernel

private theorem box36653_14_gram27_run : box36653_14_gram26_left.bind (run row36653Orientation.signs 12 0x50a880a5a083a362a680a68282103210a285318081508210) = box36653_14_gram27_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0x50a880a5a083a362a680a68282103210a285318081508210 box36653_14_gram27_run0_eq (box36653_14_gram27_run8_eq)

def box36653_14_gram27 : Tree 11 := .close 12 0x50a880a5a083a362a680a68282103210a285318081508210
private theorem box36653_14_gram27_checked : box36653_14_gram27.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram26_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram27_run (by decide +kernel)

private def box36653_14_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram26_right.bind (run row36653Orientation.signs 2 0x8210a083))).map Grid.toRows)
private def box36653_14_gram28_run0 : Option (Grid 11) := box36653_14_gram28_run0Rows.map Grid.ofRows
private theorem box36653_14_gram28_run0_eq : (box36653_14_gram26_right.bind (run row36653Orientation.signs 2 0x8210a083)) = box36653_14_gram28_run0 := by decide +kernel

private theorem box36653_14_gram28_run : box36653_14_gram26_right.bind (run row36653Orientation.signs 2 0x8210a083) = box36653_14_gram28_run0 :=
  box36653_14_gram28_run0_eq

private def box36653_14_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram28_run0 0 0 5 8 (-176009099206376) false).map Grid.toRows)
private def box36653_14_gram28_left : Option (Grid 11) := box36653_14_gram28_leftRows.map Grid.ofRows
private theorem box36653_14_gram28_left_eq : splitChild? row36653Orientation.signs box36653_14_gram28_run0 0 0 5 8 (-176009099206376) false = box36653_14_gram28_left := by decide +kernel

private def box36653_14_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram28_run0 0 0 5 8 (-176009099206376) true).map Grid.toRows)
private def box36653_14_gram28_right : Option (Grid 11) := box36653_14_gram28_rightRows.map Grid.ofRows
private theorem box36653_14_gram28_right_eq : splitChild? row36653Orientation.signs box36653_14_gram28_run0 0 0 5 8 (-176009099206376) true = box36653_14_gram28_right := by decide +kernel

private def box36653_14_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram28_left.bind (run row36653Orientation.signs 8 0xa0636052a05165a0a680a150a12050a8a154a054a0836052a321a18065a854a8a285a085a154548131808150))).map Grid.toRows)
private def box36653_14_gram29_run0 : Option (Grid 11) := box36653_14_gram29_run0Rows.map Grid.ofRows
private theorem box36653_14_gram29_run0_eq : (box36653_14_gram28_left.bind (run row36653Orientation.signs 8 0xa0636052a05165a0a680a150a12050a8a154a054a0836052a321a18065a854a8a285a085a154548131808150)) = box36653_14_gram29_run0 := by decide +kernel

private def box36653_14_gram29_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram29_run0.bind (run row36653Orientation.signs 8 0xa0636052a05165a0a680a150a12050a8a154a054a0836052a321a180))).map Grid.toRows)
private def box36653_14_gram29_run8 : Option (Grid 11) := box36653_14_gram29_run8Rows.map Grid.ofRows
private theorem box36653_14_gram29_run8_eq : (box36653_14_gram29_run0.bind (run row36653Orientation.signs 8 0xa0636052a05165a0a680a150a12050a8a154a054a0836052a321a180)) = box36653_14_gram29_run8 := by decide +kernel

private def box36653_14_gram29_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram29_run8.bind (run row36653Orientation.signs 6 0xa0636052a05165a0a680a150))).map Grid.toRows)
private def box36653_14_gram29_run16 : Option (Grid 11) := box36653_14_gram29_run16Rows.map Grid.ofRows
private theorem box36653_14_gram29_run16_eq : (box36653_14_gram29_run8.bind (run row36653Orientation.signs 6 0xa0636052a05165a0a680a150)) = box36653_14_gram29_run16 := by decide +kernel

private theorem box36653_14_gram29_run : box36653_14_gram28_left.bind (run row36653Orientation.signs 22 0xa0636052a05165a0a680a150a12050a8a154a054a0836052a321a18065a854a8a285a085a154548131808150) = box36653_14_gram29_run16 :=
  run_from_eq row36653Orientation.signs 8 14 0xa0636052a05165a0a680a150a12050a8a154a054a0836052a321a18065a854a8a285a085a154548131808150 box36653_14_gram29_run0_eq (run_from_eq row36653Orientation.signs 8 6 0xa0636052a05165a0a680a150a12050a8a154a054a0836052a321a180 box36653_14_gram29_run8_eq (box36653_14_gram29_run16_eq))

def box36653_14_gram29 : Tree 11 := .close 22 0xa0636052a05165a0a680a150a12050a8a154a054a0836052a321a18065a854a8a285a085a154548131808150
private theorem box36653_14_gram29_checked : box36653_14_gram29.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram28_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram29_run (by decide +kernel)

private def box36653_14_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram28_right.bind (run row36653Orientation.signs 8 0x80a5a083a321a18031808150215050a8a285a085))).map Grid.toRows)
private def box36653_14_gram30_run0 : Option (Grid 11) := box36653_14_gram30_run0Rows.map Grid.ofRows
private theorem box36653_14_gram30_run0_eq : (box36653_14_gram28_right.bind (run row36653Orientation.signs 8 0x80a5a083a321a18031808150215050a8a285a085)) = box36653_14_gram30_run0 := by decide +kernel

private def box36653_14_gram30_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram30_run0.bind (run row36653Orientation.signs 2 0x80a5a083))).map Grid.toRows)
private def box36653_14_gram30_run8 : Option (Grid 11) := box36653_14_gram30_run8Rows.map Grid.ofRows
private theorem box36653_14_gram30_run8_eq : (box36653_14_gram30_run0.bind (run row36653Orientation.signs 2 0x80a5a083)) = box36653_14_gram30_run8 := by decide +kernel

private theorem box36653_14_gram30_run : box36653_14_gram28_right.bind (run row36653Orientation.signs 10 0x80a5a083a321a18031808150215050a8a285a085) = box36653_14_gram30_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x80a5a083a321a18031808150215050a8a285a085 box36653_14_gram30_run0_eq (box36653_14_gram30_run8_eq)

def box36653_14_gram30 : Tree 11 := .close 10 0x80a5a083a321a18031808150215050a8a285a085
private theorem box36653_14_gram30_checked : box36653_14_gram30.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram28_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram30_run (by decide +kernel)

def box36653_14_gram28 : Tree 11 := .split 2 0x8210a083 5 8 (-176009099206376) box36653_14_gram29 box36653_14_gram30
private theorem box36653_14_gram28_checked : box36653_14_gram28.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram26_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram28_run box36653_14_gram28_left_eq box36653_14_gram28_right_eq box36653_14_gram29_checked box36653_14_gram30_checked

def box36653_14_gram26 : Tree 11 := .split 6 0xa054a052a285821060522150 0 8 (77382656350752) box36653_14_gram27 box36653_14_gram28
private theorem box36653_14_gram26_checked : box36653_14_gram26.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram24_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram26_run box36653_14_gram26_left_eq box36653_14_gram26_right_eq box36653_14_gram27_checked box36653_14_gram28_checked

def box36653_14_gram24 : Tree 11 := .split 5 0xa285821065a854a88150 0 5 (77382656350752) box36653_14_gram25 box36653_14_gram26
private theorem box36653_14_gram24_checked : box36653_14_gram24.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram23_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram24_run box36653_14_gram24_left_eq box36653_14_gram24_right_eq box36653_14_gram25_checked box36653_14_gram26_checked

private theorem box36653_14_gram31_run : box36653_14_gram23_right.bind (run row36653Orientation.signs 0 0x0) = box36653_14_gram23_right :=
  run_from_zero row36653Orientation.signs 0 box36653_14_gram23_right

private def box36653_14_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram23_right 0 0 0 5 (77382656350752) false).map Grid.toRows)
private def box36653_14_gram31_left : Option (Grid 11) := box36653_14_gram31_leftRows.map Grid.ofRows
private theorem box36653_14_gram31_left_eq : splitChild? row36653Orientation.signs box36653_14_gram23_right 0 0 0 5 (77382656350752) false = box36653_14_gram31_left := by decide +kernel

private def box36653_14_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram23_right 0 0 0 5 (77382656350752) true).map Grid.toRows)
private def box36653_14_gram31_right : Option (Grid 11) := box36653_14_gram31_rightRows.map Grid.ofRows
private theorem box36653_14_gram31_right_eq : splitChild? row36653Orientation.signs box36653_14_gram23_right 0 0 0 5 (77382656350752) true = box36653_14_gram31_right := by decide +kernel

private def box36653_14_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram31_left.bind (run row36653Orientation.signs 3 0xa052a2858210))).map Grid.toRows)
private def box36653_14_gram32_run0 : Option (Grid 11) := box36653_14_gram32_run0Rows.map Grid.ofRows
private theorem box36653_14_gram32_run0_eq : (box36653_14_gram31_left.bind (run row36653Orientation.signs 3 0xa052a2858210)) = box36653_14_gram32_run0 := by decide +kernel

private theorem box36653_14_gram32_run : box36653_14_gram31_left.bind (run row36653Orientation.signs 3 0xa052a2858210) = box36653_14_gram32_run0 :=
  box36653_14_gram32_run0_eq

private def box36653_14_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram32_run0 0 0 0 8 (77382656350752) false).map Grid.toRows)
private def box36653_14_gram32_left : Option (Grid 11) := box36653_14_gram32_leftRows.map Grid.ofRows
private theorem box36653_14_gram32_left_eq : splitChild? row36653Orientation.signs box36653_14_gram32_run0 0 0 0 8 (77382656350752) false = box36653_14_gram32_left := by decide +kernel

private def box36653_14_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram32_run0 0 0 0 8 (77382656350752) true).map Grid.toRows)
private def box36653_14_gram32_right : Option (Grid 11) := box36653_14_gram32_rightRows.map Grid.ofRows
private theorem box36653_14_gram32_right_eq : splitChild? row36653Orientation.signs box36653_14_gram32_run0 0 0 0 8 (77382656350752) true = box36653_14_gram32_right := by decide +kernel

private def box36653_14_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram32_left.bind (run row36653Orientation.signs 3 0xa08585a0a083))).map Grid.toRows)
private def box36653_14_gram33_run0 : Option (Grid 11) := box36653_14_gram33_run0Rows.map Grid.ofRows
private theorem box36653_14_gram33_run0_eq : (box36653_14_gram32_left.bind (run row36653Orientation.signs 3 0xa08585a0a083)) = box36653_14_gram33_run0 := by decide +kernel

private theorem box36653_14_gram33_run : box36653_14_gram32_left.bind (run row36653Orientation.signs 3 0xa08585a0a083) = box36653_14_gram33_run0 :=
  box36653_14_gram33_run0_eq

def box36653_14_gram33 : Tree 11 := .close 3 0xa08585a0a083
private theorem box36653_14_gram33_checked : box36653_14_gram33.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram32_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram33_run (by decide +kernel)

private def box36653_14_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram32_right.bind (run row36653Orientation.signs 3 0xa052a2858210))).map Grid.toRows)
private def box36653_14_gram34_run0 : Option (Grid 11) := box36653_14_gram34_run0Rows.map Grid.ofRows
private theorem box36653_14_gram34_run0_eq : (box36653_14_gram32_right.bind (run row36653Orientation.signs 3 0xa052a2858210)) = box36653_14_gram34_run0 := by decide +kernel

private theorem box36653_14_gram34_run : box36653_14_gram32_right.bind (run row36653Orientation.signs 3 0xa052a2858210) = box36653_14_gram34_run0 :=
  box36653_14_gram34_run0_eq

private def box36653_14_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram34_run0 0 0 5 8 (-126695877778564) false).map Grid.toRows)
private def box36653_14_gram34_left : Option (Grid 11) := box36653_14_gram34_leftRows.map Grid.ofRows
private theorem box36653_14_gram34_left_eq : splitChild? row36653Orientation.signs box36653_14_gram34_run0 0 0 5 8 (-126695877778564) false = box36653_14_gram34_left := by decide +kernel

private def box36653_14_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram34_run0 0 0 5 8 (-126695877778564) true).map Grid.toRows)
private def box36653_14_gram34_right : Option (Grid 11) := box36653_14_gram34_rightRows.map Grid.ofRows
private theorem box36653_14_gram34_right_eq : splitChild? row36653Orientation.signs box36653_14_gram34_run0 0 0 5 8 (-126695877778564) true = box36653_14_gram34_right := by decide +kernel

private def box36653_14_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram34_left.bind (run row36653Orientation.signs 2 0x80a5a085))).map Grid.toRows)
private def box36653_14_gram35_run0 : Option (Grid 11) := box36653_14_gram35_run0Rows.map Grid.ofRows
private theorem box36653_14_gram35_run0_eq : (box36653_14_gram34_left.bind (run row36653Orientation.signs 2 0x80a5a085)) = box36653_14_gram35_run0 := by decide +kernel

private theorem box36653_14_gram35_run : box36653_14_gram34_left.bind (run row36653Orientation.signs 2 0x80a5a085) = box36653_14_gram35_run0 :=
  box36653_14_gram35_run0_eq

def box36653_14_gram35 : Tree 11 := .close 2 0x80a5a085
private theorem box36653_14_gram35_checked : box36653_14_gram35.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram34_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram35_run (by decide +kernel)

private def box36653_14_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram34_right.bind (run row36653Orientation.signs 2 0x80a5a085))).map Grid.toRows)
private def box36653_14_gram36_run0 : Option (Grid 11) := box36653_14_gram36_run0Rows.map Grid.ofRows
private theorem box36653_14_gram36_run0_eq : (box36653_14_gram34_right.bind (run row36653Orientation.signs 2 0x80a5a085)) = box36653_14_gram36_run0 := by decide +kernel

private theorem box36653_14_gram36_run : box36653_14_gram34_right.bind (run row36653Orientation.signs 2 0x80a5a085) = box36653_14_gram36_run0 :=
  box36653_14_gram36_run0_eq

def box36653_14_gram36 : Tree 11 := .close 2 0x80a5a085
private theorem box36653_14_gram36_checked : box36653_14_gram36.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram34_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram36_run (by decide +kernel)

def box36653_14_gram34 : Tree 11 := .split 3 0xa052a2858210 5 8 (-126695877778564) box36653_14_gram35 box36653_14_gram36
private theorem box36653_14_gram34_checked : box36653_14_gram34.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram32_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram34_run box36653_14_gram34_left_eq box36653_14_gram34_right_eq box36653_14_gram35_checked box36653_14_gram36_checked

def box36653_14_gram32 : Tree 11 := .split 3 0xa052a2858210 0 8 (77382656350752) box36653_14_gram33 box36653_14_gram34
private theorem box36653_14_gram32_checked : box36653_14_gram32.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram31_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram32_run box36653_14_gram32_left_eq box36653_14_gram32_right_eq box36653_14_gram33_checked box36653_14_gram34_checked

private theorem box36653_14_gram37_run : box36653_14_gram31_right.bind (run row36653Orientation.signs 0 0x0) = box36653_14_gram31_right :=
  run_from_zero row36653Orientation.signs 0 box36653_14_gram31_right

private def box36653_14_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram31_right 0 0 0 8 (77382656350752) false).map Grid.toRows)
private def box36653_14_gram37_left : Option (Grid 11) := box36653_14_gram37_leftRows.map Grid.ofRows
private theorem box36653_14_gram37_left_eq : splitChild? row36653Orientation.signs box36653_14_gram31_right 0 0 0 8 (77382656350752) false = box36653_14_gram37_left := by decide +kernel

private def box36653_14_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram31_right 0 0 0 8 (77382656350752) true).map Grid.toRows)
private def box36653_14_gram37_right : Option (Grid 11) := box36653_14_gram37_rightRows.map Grid.ofRows
private theorem box36653_14_gram37_right_eq : splitChild? row36653Orientation.signs box36653_14_gram31_right 0 0 0 8 (77382656350752) true = box36653_14_gram37_right := by decide +kernel

private def box36653_14_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram37_left.bind (run row36653Orientation.signs 4 0xa052a2858210a083))).map Grid.toRows)
private def box36653_14_gram38_run0 : Option (Grid 11) := box36653_14_gram38_run0Rows.map Grid.ofRows
private theorem box36653_14_gram38_run0_eq : (box36653_14_gram37_left.bind (run row36653Orientation.signs 4 0xa052a2858210a083)) = box36653_14_gram38_run0 := by decide +kernel

private theorem box36653_14_gram38_run : box36653_14_gram37_left.bind (run row36653Orientation.signs 4 0xa052a2858210a083) = box36653_14_gram38_run0 :=
  box36653_14_gram38_run0_eq

private def box36653_14_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram38_run0 0 0 5 8 (-126695877778564) false).map Grid.toRows)
private def box36653_14_gram38_left : Option (Grid 11) := box36653_14_gram38_leftRows.map Grid.ofRows
private theorem box36653_14_gram38_left_eq : splitChild? row36653Orientation.signs box36653_14_gram38_run0 0 0 5 8 (-126695877778564) false = box36653_14_gram38_left := by decide +kernel

private def box36653_14_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram38_run0 0 0 5 8 (-126695877778564) true).map Grid.toRows)
private def box36653_14_gram38_right : Option (Grid 11) := box36653_14_gram38_rightRows.map Grid.ofRows
private theorem box36653_14_gram38_right_eq : splitChild? row36653Orientation.signs box36653_14_gram38_run0 0 0 5 8 (-126695877778564) true = box36653_14_gram38_right := by decide +kernel

private def box36653_14_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram38_left.bind (run row36653Orientation.signs 2 0x80a5a085))).map Grid.toRows)
private def box36653_14_gram39_run0 : Option (Grid 11) := box36653_14_gram39_run0Rows.map Grid.ofRows
private theorem box36653_14_gram39_run0_eq : (box36653_14_gram38_left.bind (run row36653Orientation.signs 2 0x80a5a085)) = box36653_14_gram39_run0 := by decide +kernel

private theorem box36653_14_gram39_run : box36653_14_gram38_left.bind (run row36653Orientation.signs 2 0x80a5a085) = box36653_14_gram39_run0 :=
  box36653_14_gram39_run0_eq

def box36653_14_gram39 : Tree 11 := .close 2 0x80a5a085
private theorem box36653_14_gram39_checked : box36653_14_gram39.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram38_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram39_run (by decide +kernel)

private def box36653_14_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram38_right.bind (run row36653Orientation.signs 2 0x80a5a085))).map Grid.toRows)
private def box36653_14_gram40_run0 : Option (Grid 11) := box36653_14_gram40_run0Rows.map Grid.ofRows
private theorem box36653_14_gram40_run0_eq : (box36653_14_gram38_right.bind (run row36653Orientation.signs 2 0x80a5a085)) = box36653_14_gram40_run0 := by decide +kernel

private theorem box36653_14_gram40_run : box36653_14_gram38_right.bind (run row36653Orientation.signs 2 0x80a5a085) = box36653_14_gram40_run0 :=
  box36653_14_gram40_run0_eq

def box36653_14_gram40 : Tree 11 := .close 2 0x80a5a085
private theorem box36653_14_gram40_checked : box36653_14_gram40.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram38_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram40_run (by decide +kernel)

def box36653_14_gram38 : Tree 11 := .split 4 0xa052a2858210a083 5 8 (-126695877778564) box36653_14_gram39 box36653_14_gram40
private theorem box36653_14_gram38_checked : box36653_14_gram38.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram37_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram38_run box36653_14_gram38_left_eq box36653_14_gram38_right_eq box36653_14_gram39_checked box36653_14_gram40_checked

private def box36653_14_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram37_right.bind (run row36653Orientation.signs 5 0xa052a2858210a0838250))).map Grid.toRows)
private def box36653_14_gram41_run0 : Option (Grid 11) := box36653_14_gram41_run0Rows.map Grid.ofRows
private theorem box36653_14_gram41_run0_eq : (box36653_14_gram37_right.bind (run row36653Orientation.signs 5 0xa052a2858210a0838250)) = box36653_14_gram41_run0 := by decide +kernel

private theorem box36653_14_gram41_run : box36653_14_gram37_right.bind (run row36653Orientation.signs 5 0xa052a2858210a0838250) = box36653_14_gram41_run0 :=
  box36653_14_gram41_run0_eq

private def box36653_14_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram41_run0 0 0 5 8 (-126695877778564) false).map Grid.toRows)
private def box36653_14_gram41_left : Option (Grid 11) := box36653_14_gram41_leftRows.map Grid.ofRows
private theorem box36653_14_gram41_left_eq : splitChild? row36653Orientation.signs box36653_14_gram41_run0 0 0 5 8 (-126695877778564) false = box36653_14_gram41_left := by decide +kernel

private def box36653_14_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram41_run0 0 0 5 8 (-126695877778564) true).map Grid.toRows)
private def box36653_14_gram41_right : Option (Grid 11) := box36653_14_gram41_rightRows.map Grid.ofRows
private theorem box36653_14_gram41_right_eq : splitChild? row36653Orientation.signs box36653_14_gram41_run0 0 0 5 8 (-126695877778564) true = box36653_14_gram41_right := by decide +kernel

private def box36653_14_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram41_left.bind (run row36653Orientation.signs 4 0xa85050a880a5a085))).map Grid.toRows)
private def box36653_14_gram42_run0 : Option (Grid 11) := box36653_14_gram42_run0Rows.map Grid.ofRows
private theorem box36653_14_gram42_run0_eq : (box36653_14_gram41_left.bind (run row36653Orientation.signs 4 0xa85050a880a5a085)) = box36653_14_gram42_run0 := by decide +kernel

private theorem box36653_14_gram42_run : box36653_14_gram41_left.bind (run row36653Orientation.signs 4 0xa85050a880a5a085) = box36653_14_gram42_run0 :=
  box36653_14_gram42_run0_eq

def box36653_14_gram42 : Tree 11 := .close 4 0xa85050a880a5a085
private theorem box36653_14_gram42_checked : box36653_14_gram42.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram41_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram42_run (by decide +kernel)

private def box36653_14_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram41_right.bind (run row36653Orientation.signs 2 0x80a5a085))).map Grid.toRows)
private def box36653_14_gram43_run0 : Option (Grid 11) := box36653_14_gram43_run0Rows.map Grid.ofRows
private theorem box36653_14_gram43_run0_eq : (box36653_14_gram41_right.bind (run row36653Orientation.signs 2 0x80a5a085)) = box36653_14_gram43_run0 := by decide +kernel

private theorem box36653_14_gram43_run : box36653_14_gram41_right.bind (run row36653Orientation.signs 2 0x80a5a085) = box36653_14_gram43_run0 :=
  box36653_14_gram43_run0_eq

def box36653_14_gram43 : Tree 11 := .close 2 0x80a5a085
private theorem box36653_14_gram43_checked : box36653_14_gram43.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram41_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram43_run (by decide +kernel)

def box36653_14_gram41 : Tree 11 := .split 5 0xa052a2858210a0838250 5 8 (-126695877778564) box36653_14_gram42 box36653_14_gram43
private theorem box36653_14_gram41_checked : box36653_14_gram41.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram37_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram41_run box36653_14_gram41_left_eq box36653_14_gram41_right_eq box36653_14_gram42_checked box36653_14_gram43_checked

def box36653_14_gram37 : Tree 11 := .split 0 0x0 0 8 (77382656350752) box36653_14_gram38 box36653_14_gram41
private theorem box36653_14_gram37_checked : box36653_14_gram37.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram31_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram37_run box36653_14_gram37_left_eq box36653_14_gram37_right_eq box36653_14_gram38_checked box36653_14_gram41_checked

def box36653_14_gram31 : Tree 11 := .split 0 0x0 0 5 (77382656350752) box36653_14_gram32 box36653_14_gram37
private theorem box36653_14_gram31_checked : box36653_14_gram31.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram23_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram31_run box36653_14_gram31_left_eq box36653_14_gram31_right_eq box36653_14_gram32_checked box36653_14_gram37_checked

def box36653_14_gram23 : Tree 11 := .split 1 0xa083 5 8 (-151352488492470) box36653_14_gram24 box36653_14_gram31
private theorem box36653_14_gram23_checked : box36653_14_gram23.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram9_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram23_run box36653_14_gram23_left_eq box36653_14_gram23_right_eq box36653_14_gram24_checked box36653_14_gram31_checked

def box36653_14_gram9 : Tree 11 := .split 1 0x2150 0 8 (52726045636846) box36653_14_gram10 box36653_14_gram23
private theorem box36653_14_gram9_checked : box36653_14_gram9.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram3_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram9_run box36653_14_gram9_left_eq box36653_14_gram9_right_eq box36653_14_gram10_checked box36653_14_gram23_checked

def box36653_14_gram3 : Tree 11 := .split 0 0x0 0 5 (52726045636846) box36653_14_gram4 box36653_14_gram9
private theorem box36653_14_gram3_checked : box36653_14_gram3.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram2_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram3_run box36653_14_gram3_left_eq box36653_14_gram3_right_eq box36653_14_gram4_checked box36653_14_gram9_checked

private theorem box36653_14_gram44_run : box36653_14_gram2_right.bind (run row36653Orientation.signs 0 0x0) = box36653_14_gram2_right :=
  run_from_zero row36653Orientation.signs 0 box36653_14_gram2_right

private def box36653_14_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram2_right 0 0 0 5 (52726045636846) false).map Grid.toRows)
private def box36653_14_gram44_left : Option (Grid 11) := box36653_14_gram44_leftRows.map Grid.ofRows
private theorem box36653_14_gram44_left_eq : splitChild? row36653Orientation.signs box36653_14_gram2_right 0 0 0 5 (52726045636846) false = box36653_14_gram44_left := by decide +kernel

private def box36653_14_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram2_right 0 0 0 5 (52726045636846) true).map Grid.toRows)
private def box36653_14_gram44_right : Option (Grid 11) := box36653_14_gram44_rightRows.map Grid.ofRows
private theorem box36653_14_gram44_right_eq : splitChild? row36653Orientation.signs box36653_14_gram2_right 0 0 0 5 (52726045636846) true = box36653_14_gram44_right := by decide +kernel

private def box36653_14_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram44_left.bind (run row36653Orientation.signs 8 0x50212150502121503120502121505021215050212150405150212150))).map Grid.toRows)
private def box36653_14_gram45_run0 : Option (Grid 11) := box36653_14_gram45_run0Rows.map Grid.ofRows
private theorem box36653_14_gram45_run0_eq : (box36653_14_gram44_left.bind (run row36653Orientation.signs 8 0x50212150502121503120502121505021215050212150405150212150)) = box36653_14_gram45_run0 := by decide +kernel

private def box36653_14_gram45_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram45_run0.bind (run row36653Orientation.signs 6 0x502121505021215031205021))).map Grid.toRows)
private def box36653_14_gram45_run8 : Option (Grid 11) := box36653_14_gram45_run8Rows.map Grid.ofRows
private theorem box36653_14_gram45_run8_eq : (box36653_14_gram45_run0.bind (run row36653Orientation.signs 6 0x502121505021215031205021)) = box36653_14_gram45_run8 := by decide +kernel

private theorem box36653_14_gram45_run : box36653_14_gram44_left.bind (run row36653Orientation.signs 14 0x50212150502121503120502121505021215050212150405150212150) = box36653_14_gram45_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0x50212150502121503120502121505021215050212150405150212150 box36653_14_gram45_run0_eq (box36653_14_gram45_run8_eq)

private def box36653_14_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram45_run8 0 0 0 8 (52726045636846) false).map Grid.toRows)
private def box36653_14_gram45_left : Option (Grid 11) := box36653_14_gram45_leftRows.map Grid.ofRows
private theorem box36653_14_gram45_left_eq : splitChild? row36653Orientation.signs box36653_14_gram45_run8 0 0 0 8 (52726045636846) false = box36653_14_gram45_left := by decide +kernel

private def box36653_14_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram45_run8 0 0 0 8 (52726045636846) true).map Grid.toRows)
private def box36653_14_gram45_right : Option (Grid 11) := box36653_14_gram45_rightRows.map Grid.ofRows
private theorem box36653_14_gram45_right_eq : splitChild? row36653Orientation.signs box36653_14_gram45_run8 0 0 0 8 (52726045636846) true = box36653_14_gram45_right := by decide +kernel

private def box36653_14_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram45_left.bind (run row36653Orientation.signs 8 0xa685a653658085608530652053203210608565323150321053a8a34285326032425154a08230532031203210a052408131203210a2858230813031203210a08331808150))).map Grid.toRows)
private def box36653_14_gram46_run0 : Option (Grid 11) := box36653_14_gram46_run0Rows.map Grid.ofRows
private theorem box36653_14_gram46_run0_eq : (box36653_14_gram45_left.bind (run row36653Orientation.signs 8 0xa685a653658085608530652053203210608565323150321053a8a34285326032425154a08230532031203210a052408131203210a2858230813031203210a08331808150)) = box36653_14_gram46_run0 := by decide +kernel

private def box36653_14_gram46_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram46_run0.bind (run row36653Orientation.signs 8 0xa685a653658085608530652053203210608565323150321053a8a34285326032425154a08230532031203210a052408131203210))).map Grid.toRows)
private def box36653_14_gram46_run8 : Option (Grid 11) := box36653_14_gram46_run8Rows.map Grid.ofRows
private theorem box36653_14_gram46_run8_eq : (box36653_14_gram46_run0.bind (run row36653Orientation.signs 8 0xa685a653658085608530652053203210608565323150321053a8a34285326032425154a08230532031203210a052408131203210)) = box36653_14_gram46_run8 := by decide +kernel

private def box36653_14_gram46_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram46_run8.bind (run row36653Orientation.signs 8 0xa685a653658085608530652053203210608565323150321053a8a34285326032425154a0))).map Grid.toRows)
private def box36653_14_gram46_run16 : Option (Grid 11) := box36653_14_gram46_run16Rows.map Grid.ofRows
private theorem box36653_14_gram46_run16_eq : (box36653_14_gram46_run8.bind (run row36653Orientation.signs 8 0xa685a653658085608530652053203210608565323150321053a8a34285326032425154a0)) = box36653_14_gram46_run16 := by decide +kernel

private def box36653_14_gram46_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram46_run16.bind (run row36653Orientation.signs 8 0xa685a65365808560853065205320321060856532))).map Grid.toRows)
private def box36653_14_gram46_run24 : Option (Grid 11) := box36653_14_gram46_run24Rows.map Grid.ofRows
private theorem box36653_14_gram46_run24_eq : (box36653_14_gram46_run16.bind (run row36653Orientation.signs 8 0xa685a65365808560853065205320321060856532)) = box36653_14_gram46_run24 := by decide +kernel

private def box36653_14_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram46_run24.bind (run row36653Orientation.signs 2 0xa685a653))).map Grid.toRows)
private def box36653_14_gram46_run32 : Option (Grid 11) := box36653_14_gram46_run32Rows.map Grid.ofRows
private theorem box36653_14_gram46_run32_eq : (box36653_14_gram46_run24.bind (run row36653Orientation.signs 2 0xa685a653)) = box36653_14_gram46_run32 := by decide +kernel

private theorem box36653_14_gram46_run : box36653_14_gram45_left.bind (run row36653Orientation.signs 34 0xa685a653658085608530652053203210608565323150321053a8a34285326032425154a08230532031203210a052408131203210a2858230813031203210a08331808150) = box36653_14_gram46_run32 :=
  run_from_eq row36653Orientation.signs 8 26 0xa685a653658085608530652053203210608565323150321053a8a34285326032425154a08230532031203210a052408131203210a2858230813031203210a08331808150 box36653_14_gram46_run0_eq (run_from_eq row36653Orientation.signs 8 18 0xa685a653658085608530652053203210608565323150321053a8a34285326032425154a08230532031203210a052408131203210 box36653_14_gram46_run8_eq (run_from_eq row36653Orientation.signs 8 10 0xa685a653658085608530652053203210608565323150321053a8a34285326032425154a0 box36653_14_gram46_run16_eq (run_from_eq row36653Orientation.signs 8 2 0xa685a65365808560853065205320321060856532 box36653_14_gram46_run24_eq (box36653_14_gram46_run32_eq))))

def box36653_14_gram46 : Tree 11 := .close 34 0xa685a653658085608530652053203210608565323150321053a8a34285326032425154a08230532031203210a052408131203210a2858230813031203210a08331808150
private theorem box36653_14_gram46_checked : box36653_14_gram46.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram45_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram46_run (by decide +kernel)

private def box36653_14_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram45_right.bind (run row36653Orientation.signs 4 0x5320321031808150))).map Grid.toRows)
private def box36653_14_gram47_run0 : Option (Grid 11) := box36653_14_gram47_run0Rows.map Grid.ofRows
private theorem box36653_14_gram47_run0_eq : (box36653_14_gram45_right.bind (run row36653Orientation.signs 4 0x5320321031808150)) = box36653_14_gram47_run0 := by decide +kernel

private theorem box36653_14_gram47_run : box36653_14_gram45_right.bind (run row36653Orientation.signs 4 0x5320321031808150) = box36653_14_gram47_run0 :=
  box36653_14_gram47_run0_eq

private def box36653_14_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram47_run0 0 0 5 8 (-52726045636846) false).map Grid.toRows)
private def box36653_14_gram47_left : Option (Grid 11) := box36653_14_gram47_leftRows.map Grid.ofRows
private theorem box36653_14_gram47_left_eq : splitChild? row36653Orientation.signs box36653_14_gram47_run0 0 0 5 8 (-52726045636846) false = box36653_14_gram47_left := by decide +kernel

private def box36653_14_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram47_run0 0 0 5 8 (-52726045636846) true).map Grid.toRows)
private def box36653_14_gram47_right : Option (Grid 11) := box36653_14_gram47_rightRows.map Grid.ofRows
private theorem box36653_14_gram47_right_eq : splitChild? row36653Orientation.signs box36653_14_gram47_run0 0 0 5 8 (-52726045636846) true = box36653_14_gram47_right := by decide +kernel

private def box36653_14_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram47_left.bind (run row36653Orientation.signs 8 0x80a5a085a0838053a052853053a8a28553808250))).map Grid.toRows)
private def box36653_14_gram48_run0 : Option (Grid 11) := box36653_14_gram48_run0Rows.map Grid.ofRows
private theorem box36653_14_gram48_run0_eq : (box36653_14_gram47_left.bind (run row36653Orientation.signs 8 0x80a5a085a0838053a052853053a8a28553808250)) = box36653_14_gram48_run0 := by decide +kernel

private def box36653_14_gram48_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram48_run0.bind (run row36653Orientation.signs 2 0x80a5a085))).map Grid.toRows)
private def box36653_14_gram48_run8 : Option (Grid 11) := box36653_14_gram48_run8Rows.map Grid.ofRows
private theorem box36653_14_gram48_run8_eq : (box36653_14_gram48_run0.bind (run row36653Orientation.signs 2 0x80a5a085)) = box36653_14_gram48_run8 := by decide +kernel

private theorem box36653_14_gram48_run : box36653_14_gram47_left.bind (run row36653Orientation.signs 10 0x80a5a085a0838053a052853053a8a28553808250) = box36653_14_gram48_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x80a5a085a0838053a052853053a8a28553808250 box36653_14_gram48_run0_eq (box36653_14_gram48_run8_eq)

def box36653_14_gram48 : Tree 11 := .close 10 0x80a5a085a0838053a052853053a8a28553808250
private theorem box36653_14_gram48_checked : box36653_14_gram48.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram47_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram48_run (by decide +kernel)

private def box36653_14_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram47_right.bind (run row36653Orientation.signs 8 0x50a4a054a083a342a0424251a0514051548043803210a285408131808150))).map Grid.toRows)
private def box36653_14_gram49_run0 : Option (Grid 11) := box36653_14_gram49_run0Rows.map Grid.ofRows
private theorem box36653_14_gram49_run0_eq : (box36653_14_gram47_right.bind (run row36653Orientation.signs 8 0x50a4a054a083a342a0424251a0514051548043803210a285408131808150)) = box36653_14_gram49_run0 := by decide +kernel

private def box36653_14_gram49_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram49_run0.bind (run row36653Orientation.signs 7 0x50a4a054a083a342a0424251a051))).map Grid.toRows)
private def box36653_14_gram49_run8 : Option (Grid 11) := box36653_14_gram49_run8Rows.map Grid.ofRows
private theorem box36653_14_gram49_run8_eq : (box36653_14_gram49_run0.bind (run row36653Orientation.signs 7 0x50a4a054a083a342a0424251a051)) = box36653_14_gram49_run8 := by decide +kernel

private theorem box36653_14_gram49_run : box36653_14_gram47_right.bind (run row36653Orientation.signs 15 0x50a4a054a083a342a0424251a0514051548043803210a285408131808150) = box36653_14_gram49_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0x50a4a054a083a342a0424251a0514051548043803210a285408131808150 box36653_14_gram49_run0_eq (box36653_14_gram49_run8_eq)

def box36653_14_gram49 : Tree 11 := .close 15 0x50a4a054a083a342a0424251a0514051548043803210a285408131808150
private theorem box36653_14_gram49_checked : box36653_14_gram49.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram47_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram49_run (by decide +kernel)

def box36653_14_gram47 : Tree 11 := .split 4 0x5320321031808150 5 8 (-52726045636846) box36653_14_gram48 box36653_14_gram49
private theorem box36653_14_gram47_checked : box36653_14_gram47.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram45_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram47_run box36653_14_gram47_left_eq box36653_14_gram47_right_eq box36653_14_gram48_checked box36653_14_gram49_checked

def box36653_14_gram45 : Tree 11 := .split 14 0x50212150502121503120502121505021215050212150405150212150 0 8 (52726045636846) box36653_14_gram46 box36653_14_gram47
private theorem box36653_14_gram45_checked : box36653_14_gram45.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram44_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram45_run box36653_14_gram45_left_eq box36653_14_gram45_right_eq box36653_14_gram46_checked box36653_14_gram47_checked

private def box36653_14_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram44_right.bind (run row36653Orientation.signs 2 0x31202150))).map Grid.toRows)
private def box36653_14_gram50_run0 : Option (Grid 11) := box36653_14_gram50_run0Rows.map Grid.ofRows
private theorem box36653_14_gram50_run0_eq : (box36653_14_gram44_right.bind (run row36653Orientation.signs 2 0x31202150)) = box36653_14_gram50_run0 := by decide +kernel

private theorem box36653_14_gram50_run : box36653_14_gram44_right.bind (run row36653Orientation.signs 2 0x31202150) = box36653_14_gram50_run0 :=
  box36653_14_gram50_run0_eq

private def box36653_14_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram50_run0 0 0 0 8 (52726045636846) false).map Grid.toRows)
private def box36653_14_gram50_left : Option (Grid 11) := box36653_14_gram50_leftRows.map Grid.ofRows
private theorem box36653_14_gram50_left_eq : splitChild? row36653Orientation.signs box36653_14_gram50_run0 0 0 0 8 (52726045636846) false = box36653_14_gram50_left := by decide +kernel

private def box36653_14_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram50_run0 0 0 0 8 (52726045636846) true).map Grid.toRows)
private def box36653_14_gram50_right : Option (Grid 11) := box36653_14_gram50_rightRows.map Grid.ofRows
private theorem box36653_14_gram50_right_eq : splitChild? row36653Orientation.signs box36653_14_gram50_run0 0 0 0 8 (52726045636846) true = box36653_14_gram50_right := by decide +kernel

private def box36653_14_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram50_left.bind (run row36653Orientation.signs 2 0xa0838130))).map Grid.toRows)
private def box36653_14_gram51_run0 : Option (Grid 11) := box36653_14_gram51_run0Rows.map Grid.ofRows
private theorem box36653_14_gram51_run0_eq : (box36653_14_gram50_left.bind (run row36653Orientation.signs 2 0xa0838130)) = box36653_14_gram51_run0 := by decide +kernel

private theorem box36653_14_gram51_run : box36653_14_gram50_left.bind (run row36653Orientation.signs 2 0xa0838130) = box36653_14_gram51_run0 :=
  box36653_14_gram51_run0_eq

private def box36653_14_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram51_run0 0 0 5 8 (-52726045636846) false).map Grid.toRows)
private def box36653_14_gram51_left : Option (Grid 11) := box36653_14_gram51_leftRows.map Grid.ofRows
private theorem box36653_14_gram51_left_eq : splitChild? row36653Orientation.signs box36653_14_gram51_run0 0 0 5 8 (-52726045636846) false = box36653_14_gram51_left := by decide +kernel

private def box36653_14_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram51_run0 0 0 5 8 (-52726045636846) true).map Grid.toRows)
private def box36653_14_gram51_right : Option (Grid 11) := box36653_14_gram51_rightRows.map Grid.ofRows
private theorem box36653_14_gram51_right_eq : splitChild? row36653Orientation.signs box36653_14_gram51_run0 0 0 5 8 (-52726045636846) true = box36653_14_gram51_right := by decide +kernel

private def box36653_14_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram51_left.bind (run row36653Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box36653_14_gram52_run0 : Option (Grid 11) := box36653_14_gram52_run0Rows.map Grid.ofRows
private theorem box36653_14_gram52_run0_eq : (box36653_14_gram51_left.bind (run row36653Orientation.signs 1 0x53a8)) = box36653_14_gram52_run0 := by decide +kernel

private theorem box36653_14_gram52_run : box36653_14_gram51_left.bind (run row36653Orientation.signs 1 0x53a8) = box36653_14_gram52_run0 :=
  box36653_14_gram52_run0_eq

private def box36653_14_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram52_run0 0 0 0 5 (77382656350752) false).map Grid.toRows)
private def box36653_14_gram52_left : Option (Grid 11) := box36653_14_gram52_leftRows.map Grid.ofRows
private theorem box36653_14_gram52_left_eq : splitChild? row36653Orientation.signs box36653_14_gram52_run0 0 0 0 5 (77382656350752) false = box36653_14_gram52_left := by decide +kernel

private def box36653_14_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram52_run0 0 0 0 5 (77382656350752) true).map Grid.toRows)
private def box36653_14_gram52_right : Option (Grid 11) := box36653_14_gram52_rightRows.map Grid.ofRows
private theorem box36653_14_gram52_right_eq : splitChild? row36653Orientation.signs box36653_14_gram52_run0 0 0 0 5 (77382656350752) true = box36653_14_gram52_right := by decide +kernel

private def box36653_14_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram52_left.bind (run row36653Orientation.signs 8 0x21a5a263a163a653a6806120312053a8a685608560326580a380652053203210a0856085a05265326032532031203210a2853180825081502150))).map Grid.toRows)
private def box36653_14_gram53_run0 : Option (Grid 11) := box36653_14_gram53_run0Rows.map Grid.ofRows
private theorem box36653_14_gram53_run0_eq : (box36653_14_gram52_left.bind (run row36653Orientation.signs 8 0x21a5a263a163a653a6806120312053a8a685608560326580a380652053203210a0856085a05265326032532031203210a2853180825081502150)) = box36653_14_gram53_run0 := by decide +kernel

private def box36653_14_gram53_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram53_run0.bind (run row36653Orientation.signs 8 0x21a5a263a163a653a6806120312053a8a685608560326580a380652053203210a0856085a05265326032))).map Grid.toRows)
private def box36653_14_gram53_run8 : Option (Grid 11) := box36653_14_gram53_run8Rows.map Grid.ofRows
private theorem box36653_14_gram53_run8_eq : (box36653_14_gram53_run0.bind (run row36653Orientation.signs 8 0x21a5a263a163a653a6806120312053a8a685608560326580a380652053203210a0856085a05265326032)) = box36653_14_gram53_run8 := by decide +kernel

private def box36653_14_gram53_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram53_run8.bind (run row36653Orientation.signs 8 0x21a5a263a163a653a6806120312053a8a685608560326580a380))).map Grid.toRows)
private def box36653_14_gram53_run16 : Option (Grid 11) := box36653_14_gram53_run16Rows.map Grid.ofRows
private theorem box36653_14_gram53_run16_eq : (box36653_14_gram53_run8.bind (run row36653Orientation.signs 8 0x21a5a263a163a653a6806120312053a8a685608560326580a380)) = box36653_14_gram53_run16 := by decide +kernel

private def box36653_14_gram53_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram53_run16.bind (run row36653Orientation.signs 5 0x21a5a263a163a653a680))).map Grid.toRows)
private def box36653_14_gram53_run24 : Option (Grid 11) := box36653_14_gram53_run24Rows.map Grid.ofRows
private theorem box36653_14_gram53_run24_eq : (box36653_14_gram53_run16.bind (run row36653Orientation.signs 5 0x21a5a263a163a653a680)) = box36653_14_gram53_run24 := by decide +kernel

private theorem box36653_14_gram53_run : box36653_14_gram52_left.bind (run row36653Orientation.signs 29 0x21a5a263a163a653a6806120312053a8a685608560326580a380652053203210a0856085a05265326032532031203210a2853180825081502150) = box36653_14_gram53_run24 :=
  run_from_eq row36653Orientation.signs 8 21 0x21a5a263a163a653a6806120312053a8a685608560326580a380652053203210a0856085a05265326032532031203210a2853180825081502150 box36653_14_gram53_run0_eq (run_from_eq row36653Orientation.signs 8 13 0x21a5a263a163a653a6806120312053a8a685608560326580a380652053203210a0856085a05265326032 box36653_14_gram53_run8_eq (run_from_eq row36653Orientation.signs 8 5 0x21a5a263a163a653a6806120312053a8a685608560326580a380 box36653_14_gram53_run16_eq (box36653_14_gram53_run24_eq)))

def box36653_14_gram53 : Tree 11 := .close 29 0x21a5a263a163a653a6806120312053a8a685608560326580a380652053203210a0856085a05265326032532031203210a2853180825081502150
private theorem box36653_14_gram53_checked : box36653_14_gram53.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram52_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram53_run (by decide +kernel)

private def box36653_14_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram52_right.bind (run row36653Orientation.signs 8 0xa685a653653253203210315053a8a3656580a380a685a0856085a05265326032532031203210a2853180825081502150))).map Grid.toRows)
private def box36653_14_gram54_run0 : Option (Grid 11) := box36653_14_gram54_run0Rows.map Grid.ofRows
private theorem box36653_14_gram54_run0_eq : (box36653_14_gram52_right.bind (run row36653Orientation.signs 8 0xa685a653653253203210315053a8a3656580a380a685a0856085a05265326032532031203210a2853180825081502150)) = box36653_14_gram54_run0 := by decide +kernel

private def box36653_14_gram54_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram54_run0.bind (run row36653Orientation.signs 8 0xa685a653653253203210315053a8a3656580a380a685a0856085a05265326032))).map Grid.toRows)
private def box36653_14_gram54_run8 : Option (Grid 11) := box36653_14_gram54_run8Rows.map Grid.ofRows
private theorem box36653_14_gram54_run8_eq : (box36653_14_gram54_run0.bind (run row36653Orientation.signs 8 0xa685a653653253203210315053a8a3656580a380a685a0856085a05265326032)) = box36653_14_gram54_run8 := by decide +kernel

private def box36653_14_gram54_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram54_run8.bind (run row36653Orientation.signs 8 0xa685a653653253203210315053a8a365))).map Grid.toRows)
private def box36653_14_gram54_run16 : Option (Grid 11) := box36653_14_gram54_run16Rows.map Grid.ofRows
private theorem box36653_14_gram54_run16_eq : (box36653_14_gram54_run8.bind (run row36653Orientation.signs 8 0xa685a653653253203210315053a8a365)) = box36653_14_gram54_run16 := by decide +kernel

private theorem box36653_14_gram54_run : box36653_14_gram52_right.bind (run row36653Orientation.signs 24 0xa685a653653253203210315053a8a3656580a380a685a0856085a05265326032532031203210a2853180825081502150) = box36653_14_gram54_run16 :=
  run_from_eq row36653Orientation.signs 8 16 0xa685a653653253203210315053a8a3656580a380a685a0856085a05265326032532031203210a2853180825081502150 box36653_14_gram54_run0_eq (run_from_eq row36653Orientation.signs 8 8 0xa685a653653253203210315053a8a3656580a380a685a0856085a05265326032 box36653_14_gram54_run8_eq (box36653_14_gram54_run16_eq))

def box36653_14_gram54 : Tree 11 := .close 24 0xa685a653653253203210315053a8a3656580a380a685a0856085a05265326032532031203210a2853180825081502150
private theorem box36653_14_gram54_checked : box36653_14_gram54.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram52_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram54_run (by decide +kernel)

def box36653_14_gram52 : Tree 11 := .split 1 0x53a8 0 5 (77382656350752) box36653_14_gram53 box36653_14_gram54
private theorem box36653_14_gram52_checked : box36653_14_gram52.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram51_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram52_run box36653_14_gram52_left_eq box36653_14_gram52_right_eq box36653_14_gram53_checked box36653_14_gram54_checked

private def box36653_14_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram51_right.bind (run row36653Orientation.signs 8 0x40866085408580656584805354a165806480652064205320321053a860845084a1544251548031808540a3408140642043104085a054805454a142514051548064506085a154a05240515480a28565326032405154803210658240815380318082508150))).map Grid.toRows)
private def box36653_14_gram55_run0 : Option (Grid 11) := box36653_14_gram55_run0Rows.map Grid.ofRows
private theorem box36653_14_gram55_run0_eq : (box36653_14_gram51_right.bind (run row36653Orientation.signs 8 0x40866085408580656584805354a165806480652064205320321053a860845084a1544251548031808540a3408140642043104085a054805454a142514051548064506085a154a05240515480a28565326032405154803210658240815380318082508150)) = box36653_14_gram55_run0 := by decide +kernel

private def box36653_14_gram55_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram55_run0.bind (run row36653Orientation.signs 8 0x40866085408580656584805354a165806480652064205320321053a860845084a1544251548031808540a3408140642043104085a054805454a142514051548064506085a154a05240515480a285653260324051))).map Grid.toRows)
private def box36653_14_gram55_run8 : Option (Grid 11) := box36653_14_gram55_run8Rows.map Grid.ofRows
private theorem box36653_14_gram55_run8_eq : (box36653_14_gram55_run0.bind (run row36653Orientation.signs 8 0x40866085408580656584805354a165806480652064205320321053a860845084a1544251548031808540a3408140642043104085a054805454a142514051548064506085a154a05240515480a285653260324051)) = box36653_14_gram55_run8 := by decide +kernel

private def box36653_14_gram55_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram55_run8.bind (run row36653Orientation.signs 8 0x40866085408580656584805354a165806480652064205320321053a860845084a1544251548031808540a3408140642043104085a054805454a142514051548064506085))).map Grid.toRows)
private def box36653_14_gram55_run16 : Option (Grid 11) := box36653_14_gram55_run16Rows.map Grid.ofRows
private theorem box36653_14_gram55_run16_eq : (box36653_14_gram55_run8.bind (run row36653Orientation.signs 8 0x40866085408580656584805354a165806480652064205320321053a860845084a1544251548031808540a3408140642043104085a054805454a142514051548064506085)) = box36653_14_gram55_run16 := by decide +kernel

private def box36653_14_gram55_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram55_run16.bind (run row36653Orientation.signs 8 0x40866085408580656584805354a165806480652064205320321053a860845084a1544251548031808540a3408140642043104085))).map Grid.toRows)
private def box36653_14_gram55_run24 : Option (Grid 11) := box36653_14_gram55_run24Rows.map Grid.ofRows
private theorem box36653_14_gram55_run24_eq : (box36653_14_gram55_run16.bind (run row36653Orientation.signs 8 0x40866085408580656584805354a165806480652064205320321053a860845084a1544251548031808540a3408140642043104085)) = box36653_14_gram55_run24 := by decide +kernel

private def box36653_14_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram55_run24.bind (run row36653Orientation.signs 8 0x40866085408580656584805354a165806480652064205320321053a860845084a1544251))).map Grid.toRows)
private def box36653_14_gram55_run32 : Option (Grid 11) := box36653_14_gram55_run32Rows.map Grid.ofRows
private theorem box36653_14_gram55_run32_eq : (box36653_14_gram55_run24.bind (run row36653Orientation.signs 8 0x40866085408580656584805354a165806480652064205320321053a860845084a1544251)) = box36653_14_gram55_run32 := by decide +kernel

private def box36653_14_gram55_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram55_run32.bind (run row36653Orientation.signs 8 0x40866085408580656584805354a1658064806520))).map Grid.toRows)
private def box36653_14_gram55_run40 : Option (Grid 11) := box36653_14_gram55_run40Rows.map Grid.ofRows
private theorem box36653_14_gram55_run40_eq : (box36653_14_gram55_run32.bind (run row36653Orientation.signs 8 0x40866085408580656584805354a1658064806520)) = box36653_14_gram55_run40 := by decide +kernel

private def box36653_14_gram55_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram55_run40.bind (run row36653Orientation.signs 2 0x40866085))).map Grid.toRows)
private def box36653_14_gram55_run48 : Option (Grid 11) := box36653_14_gram55_run48Rows.map Grid.ofRows
private theorem box36653_14_gram55_run48_eq : (box36653_14_gram55_run40.bind (run row36653Orientation.signs 2 0x40866085)) = box36653_14_gram55_run48 := by decide +kernel

private theorem box36653_14_gram55_run : box36653_14_gram51_right.bind (run row36653Orientation.signs 50 0x40866085408580656584805354a165806480652064205320321053a860845084a1544251548031808540a3408140642043104085a054805454a142514051548064506085a154a05240515480a28565326032405154803210658240815380318082508150) = box36653_14_gram55_run48 :=
  run_from_eq row36653Orientation.signs 8 42 0x40866085408580656584805354a165806480652064205320321053a860845084a1544251548031808540a3408140642043104085a054805454a142514051548064506085a154a05240515480a28565326032405154803210658240815380318082508150 box36653_14_gram55_run0_eq (run_from_eq row36653Orientation.signs 8 34 0x40866085408580656584805354a165806480652064205320321053a860845084a1544251548031808540a3408140642043104085a054805454a142514051548064506085a154a05240515480a285653260324051 box36653_14_gram55_run8_eq (run_from_eq row36653Orientation.signs 8 26 0x40866085408580656584805354a165806480652064205320321053a860845084a1544251548031808540a3408140642043104085a054805454a142514051548064506085 box36653_14_gram55_run16_eq (run_from_eq row36653Orientation.signs 8 18 0x40866085408580656584805354a165806480652064205320321053a860845084a1544251548031808540a3408140642043104085 box36653_14_gram55_run24_eq (run_from_eq row36653Orientation.signs 8 10 0x40866085408580656584805354a165806480652064205320321053a860845084a1544251 box36653_14_gram55_run32_eq (run_from_eq row36653Orientation.signs 8 2 0x40866085408580656584805354a1658064806520 box36653_14_gram55_run40_eq (box36653_14_gram55_run48_eq))))))

def box36653_14_gram55 : Tree 11 := .close 50 0x40866085408580656584805354a165806480652064205320321053a860845084a1544251548031808540a3408140642043104085a054805454a142514051548064506085a154a05240515480a28565326032405154803210658240815380318082508150
private theorem box36653_14_gram55_checked : box36653_14_gram55.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram51_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram55_run (by decide +kernel)

def box36653_14_gram51 : Tree 11 := .split 2 0xa0838130 5 8 (-52726045636846) box36653_14_gram52 box36653_14_gram55
private theorem box36653_14_gram51_checked : box36653_14_gram51.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram50_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram51_run box36653_14_gram51_left_eq box36653_14_gram51_right_eq box36653_14_gram52_checked box36653_14_gram55_checked

private theorem box36653_14_gram56_run : box36653_14_gram50_right.bind (run row36653Orientation.signs 0 0x0) = box36653_14_gram50_right :=
  run_from_zero row36653Orientation.signs 0 box36653_14_gram50_right

private def box36653_14_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram50_right 0 0 5 8 (-52726045636846) false).map Grid.toRows)
private def box36653_14_gram56_left : Option (Grid 11) := box36653_14_gram56_leftRows.map Grid.ofRows
private theorem box36653_14_gram56_left_eq : splitChild? row36653Orientation.signs box36653_14_gram50_right 0 0 5 8 (-52726045636846) false = box36653_14_gram56_left := by decide +kernel

private def box36653_14_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram50_right 0 0 5 8 (-52726045636846) true).map Grid.toRows)
private def box36653_14_gram56_right : Option (Grid 11) := box36653_14_gram56_rightRows.map Grid.ofRows
private theorem box36653_14_gram56_right_eq : splitChild? row36653Orientation.signs box36653_14_gram50_right 0 0 5 8 (-52726045636846) true = box36653_14_gram56_right := by decide +kernel

private def box36653_14_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram56_left.bind (run row36653Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box36653_14_gram57_run0 : Option (Grid 11) := box36653_14_gram57_run0Rows.map Grid.ofRows
private theorem box36653_14_gram57_run0_eq : (box36653_14_gram56_left.bind (run row36653Orientation.signs 1 0x53a8)) = box36653_14_gram57_run0 := by decide +kernel

private theorem box36653_14_gram57_run : box36653_14_gram56_left.bind (run row36653Orientation.signs 1 0x53a8) = box36653_14_gram57_run0 :=
  box36653_14_gram57_run0_eq

private def box36653_14_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram57_run0 0 0 0 5 (77382656350752) false).map Grid.toRows)
private def box36653_14_gram57_left : Option (Grid 11) := box36653_14_gram57_leftRows.map Grid.ofRows
private theorem box36653_14_gram57_left_eq : splitChild? row36653Orientation.signs box36653_14_gram57_run0 0 0 0 5 (77382656350752) false = box36653_14_gram57_left := by decide +kernel

private def box36653_14_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram57_run0 0 0 0 5 (77382656350752) true).map Grid.toRows)
private def box36653_14_gram57_right : Option (Grid 11) := box36653_14_gram57_rightRows.map Grid.ofRows
private theorem box36653_14_gram57_right_eq : splitChild? row36653Orientation.signs box36653_14_gram57_run0 0 0 0 5 (77382656350752) true = box36653_14_gram57_right := by decide +kernel

private def box36653_14_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram57_left.bind (run row36653Orientation.signs 3 0x405121505320))).map Grid.toRows)
private def box36653_14_gram58_run0 : Option (Grid 11) := box36653_14_gram58_run0Rows.map Grid.ofRows
private theorem box36653_14_gram58_run0_eq : (box36653_14_gram57_left.bind (run row36653Orientation.signs 3 0x405121505320)) = box36653_14_gram58_run0 := by decide +kernel

private theorem box36653_14_gram58_run : box36653_14_gram57_left.bind (run row36653Orientation.signs 3 0x405121505320) = box36653_14_gram58_run0 :=
  box36653_14_gram58_run0_eq

private def box36653_14_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram58_run0 0 0 0 8 (77382656350752) false).map Grid.toRows)
private def box36653_14_gram58_left : Option (Grid 11) := box36653_14_gram58_leftRows.map Grid.ofRows
private theorem box36653_14_gram58_left_eq : splitChild? row36653Orientation.signs box36653_14_gram58_run0 0 0 0 8 (77382656350752) false = box36653_14_gram58_left := by decide +kernel

private def box36653_14_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram58_run0 0 0 0 8 (77382656350752) true).map Grid.toRows)
private def box36653_14_gram58_right : Option (Grid 11) := box36653_14_gram58_rightRows.map Grid.ofRows
private theorem box36653_14_gram58_right_eq : splitChild? row36653Orientation.signs box36653_14_gram58_run0 0 0 0 8 (77382656350752) true = box36653_14_gram58_right := by decide +kernel

private def box36653_14_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram58_left.bind (run row36653Orientation.signs 8 0x50a880a5a083a342425154804380321040515480a05240515480a28540515480312082104081318082508150))).map Grid.toRows)
private def box36653_14_gram59_run0 : Option (Grid 11) := box36653_14_gram59_run0Rows.map Grid.ofRows
private theorem box36653_14_gram59_run0_eq : (box36653_14_gram58_left.bind (run row36653Orientation.signs 8 0x50a880a5a083a342425154804380321040515480a05240515480a28540515480312082104081318082508150)) = box36653_14_gram59_run0 := by decide +kernel

private def box36653_14_gram59_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram59_run0.bind (run row36653Orientation.signs 8 0x50a880a5a083a342425154804380321040515480a05240515480a285))).map Grid.toRows)
private def box36653_14_gram59_run8 : Option (Grid 11) := box36653_14_gram59_run8Rows.map Grid.ofRows
private theorem box36653_14_gram59_run8_eq : (box36653_14_gram59_run0.bind (run row36653Orientation.signs 8 0x50a880a5a083a342425154804380321040515480a05240515480a285)) = box36653_14_gram59_run8 := by decide +kernel

private def box36653_14_gram59_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram59_run8.bind (run row36653Orientation.signs 6 0x50a880a5a083a34242515480))).map Grid.toRows)
private def box36653_14_gram59_run16 : Option (Grid 11) := box36653_14_gram59_run16Rows.map Grid.ofRows
private theorem box36653_14_gram59_run16_eq : (box36653_14_gram59_run8.bind (run row36653Orientation.signs 6 0x50a880a5a083a34242515480)) = box36653_14_gram59_run16 := by decide +kernel

private theorem box36653_14_gram59_run : box36653_14_gram58_left.bind (run row36653Orientation.signs 22 0x50a880a5a083a342425154804380321040515480a05240515480a28540515480312082104081318082508150) = box36653_14_gram59_run16 :=
  run_from_eq row36653Orientation.signs 8 14 0x50a880a5a083a342425154804380321040515480a05240515480a28540515480312082104081318082508150 box36653_14_gram59_run0_eq (run_from_eq row36653Orientation.signs 8 6 0x50a880a5a083a342425154804380321040515480a05240515480a285 box36653_14_gram59_run8_eq (box36653_14_gram59_run16_eq))

def box36653_14_gram59 : Tree 11 := .close 22 0x50a880a5a083a342425154804380321040515480a05240515480a28540515480312082104081318082508150
private theorem box36653_14_gram59_checked : box36653_14_gram59.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram58_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram59_run (by decide +kernel)

private def box36653_14_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram58_right.bind (run row36653Orientation.signs 4 0x853053a8a3855380))).map Grid.toRows)
private def box36653_14_gram60_run0 : Option (Grid 11) := box36653_14_gram60_run0Rows.map Grid.ofRows
private theorem box36653_14_gram60_run0_eq : (box36653_14_gram58_right.bind (run row36653Orientation.signs 4 0x853053a8a3855380)) = box36653_14_gram60_run0 := by decide +kernel

private theorem box36653_14_gram60_run : box36653_14_gram58_right.bind (run row36653Orientation.signs 4 0x853053a8a3855380) = box36653_14_gram60_run0 :=
  box36653_14_gram60_run0_eq

def box36653_14_gram60 : Tree 11 := .close 4 0x853053a8a3855380
private theorem box36653_14_gram60_checked : box36653_14_gram60.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram58_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram60_run (by decide +kernel)

def box36653_14_gram58 : Tree 11 := .split 3 0x405121505320 0 8 (77382656350752) box36653_14_gram59 box36653_14_gram60
private theorem box36653_14_gram58_checked : box36653_14_gram58.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram57_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram58_run box36653_14_gram58_left_eq box36653_14_gram58_right_eq box36653_14_gram59_checked box36653_14_gram60_checked

private def box36653_14_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram57_right.bind (run row36653Orientation.signs 5 0x53203210318081502150))).map Grid.toRows)
private def box36653_14_gram61_run0 : Option (Grid 11) := box36653_14_gram61_run0Rows.map Grid.ofRows
private theorem box36653_14_gram61_run0_eq : (box36653_14_gram57_right.bind (run row36653Orientation.signs 5 0x53203210318081502150)) = box36653_14_gram61_run0 := by decide +kernel

private theorem box36653_14_gram61_run : box36653_14_gram57_right.bind (run row36653Orientation.signs 5 0x53203210318081502150) = box36653_14_gram61_run0 :=
  box36653_14_gram61_run0_eq

private def box36653_14_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram61_run0 0 0 0 8 (77382656350752) false).map Grid.toRows)
private def box36653_14_gram61_left : Option (Grid 11) := box36653_14_gram61_leftRows.map Grid.ofRows
private theorem box36653_14_gram61_left_eq : splitChild? row36653Orientation.signs box36653_14_gram61_run0 0 0 0 8 (77382656350752) false = box36653_14_gram61_left := by decide +kernel

private def box36653_14_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram61_run0 0 0 0 8 (77382656350752) true).map Grid.toRows)
private def box36653_14_gram61_right : Option (Grid 11) := box36653_14_gram61_rightRows.map Grid.ofRows
private theorem box36653_14_gram61_right_eq : splitChild? row36653Orientation.signs box36653_14_gram61_run0 0 0 0 8 (77382656350752) true = box36653_14_gram61_right := by decide +kernel

private def box36653_14_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram61_left.bind (run row36653Orientation.signs 8 0xa085a08385a0a38080a5a083a380a085a052a2858210a08382508150))).map Grid.toRows)
private def box36653_14_gram62_run0 : Option (Grid 11) := box36653_14_gram62_run0Rows.map Grid.ofRows
private theorem box36653_14_gram62_run0_eq : (box36653_14_gram61_left.bind (run row36653Orientation.signs 8 0xa085a08385a0a38080a5a083a380a085a052a2858210a08382508150)) = box36653_14_gram62_run0 := by decide +kernel

private def box36653_14_gram62_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram62_run0.bind (run row36653Orientation.signs 6 0xa085a08385a0a38080a5a083))).map Grid.toRows)
private def box36653_14_gram62_run8 : Option (Grid 11) := box36653_14_gram62_run8Rows.map Grid.ofRows
private theorem box36653_14_gram62_run8_eq : (box36653_14_gram62_run0.bind (run row36653Orientation.signs 6 0xa085a08385a0a38080a5a083)) = box36653_14_gram62_run8 := by decide +kernel

private theorem box36653_14_gram62_run : box36653_14_gram61_left.bind (run row36653Orientation.signs 14 0xa085a08385a0a38080a5a083a380a085a052a2858210a08382508150) = box36653_14_gram62_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0xa085a08385a0a38080a5a083a380a085a052a2858210a08382508150 box36653_14_gram62_run0_eq (box36653_14_gram62_run8_eq)

def box36653_14_gram62 : Tree 11 := .close 14 0xa085a08385a0a38080a5a083a380a085a052a2858210a08382508150
private theorem box36653_14_gram62_checked : box36653_14_gram62.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram61_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram62_run (by decide +kernel)

private theorem box36653_14_gram63_run : box36653_14_gram61_right.bind (run row36653Orientation.signs 0 0x0) = box36653_14_gram61_right :=
  run_from_zero row36653Orientation.signs 0 box36653_14_gram61_right

private def box36653_14_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram61_right 0 0 5 8 (-77382656350752) false).map Grid.toRows)
private def box36653_14_gram63_left : Option (Grid 11) := box36653_14_gram63_leftRows.map Grid.ofRows
private theorem box36653_14_gram63_left_eq : splitChild? row36653Orientation.signs box36653_14_gram61_right 0 0 5 8 (-77382656350752) false = box36653_14_gram63_left := by decide +kernel

private def box36653_14_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram61_right 0 0 5 8 (-77382656350752) true).map Grid.toRows)
private def box36653_14_gram63_right : Option (Grid 11) := box36653_14_gram63_rightRows.map Grid.ofRows
private theorem box36653_14_gram63_right_eq : splitChild? row36653Orientation.signs box36653_14_gram61_right 0 0 5 8 (-77382656350752) true = box36653_14_gram63_right := by decide +kernel

private def box36653_14_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram63_left.bind (run row36653Orientation.signs 4 0x853053a8a3855380))).map Grid.toRows)
private def box36653_14_gram64_run0 : Option (Grid 11) := box36653_14_gram64_run0Rows.map Grid.ofRows
private theorem box36653_14_gram64_run0_eq : (box36653_14_gram63_left.bind (run row36653Orientation.signs 4 0x853053a8a3855380)) = box36653_14_gram64_run0 := by decide +kernel

private theorem box36653_14_gram64_run : box36653_14_gram63_left.bind (run row36653Orientation.signs 4 0x853053a8a3855380) = box36653_14_gram64_run0 :=
  box36653_14_gram64_run0_eq

def box36653_14_gram64 : Tree 11 := .close 4 0x853053a8a3855380
private theorem box36653_14_gram64_checked : box36653_14_gram64.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram63_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram64_run (by decide +kernel)

private def box36653_14_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram63_right.bind (run row36653Orientation.signs 3 0x53a8a3855380))).map Grid.toRows)
private def box36653_14_gram65_run0 : Option (Grid 11) := box36653_14_gram65_run0Rows.map Grid.ofRows
private theorem box36653_14_gram65_run0_eq : (box36653_14_gram63_right.bind (run row36653Orientation.signs 3 0x53a8a3855380)) = box36653_14_gram65_run0 := by decide +kernel

private theorem box36653_14_gram65_run : box36653_14_gram63_right.bind (run row36653Orientation.signs 3 0x53a8a3855380) = box36653_14_gram65_run0 :=
  box36653_14_gram65_run0_eq

def box36653_14_gram65 : Tree 11 := .close 3 0x53a8a3855380
private theorem box36653_14_gram65_checked : box36653_14_gram65.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram63_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram65_run (by decide +kernel)

def box36653_14_gram63 : Tree 11 := .split 0 0x0 5 8 (-77382656350752) box36653_14_gram64 box36653_14_gram65
private theorem box36653_14_gram63_checked : box36653_14_gram63.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram61_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram63_run box36653_14_gram63_left_eq box36653_14_gram63_right_eq box36653_14_gram64_checked box36653_14_gram65_checked

def box36653_14_gram61 : Tree 11 := .split 5 0x53203210318081502150 0 8 (77382656350752) box36653_14_gram62 box36653_14_gram63
private theorem box36653_14_gram61_checked : box36653_14_gram61.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram57_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram61_run box36653_14_gram61_left_eq box36653_14_gram61_right_eq box36653_14_gram62_checked box36653_14_gram63_checked

def box36653_14_gram57 : Tree 11 := .split 1 0x53a8 0 5 (77382656350752) box36653_14_gram58 box36653_14_gram61
private theorem box36653_14_gram57_checked : box36653_14_gram57.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram56_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram57_run box36653_14_gram57_left_eq box36653_14_gram57_right_eq box36653_14_gram58_checked box36653_14_gram61_checked

private def box36653_14_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram56_right.bind (run row36653Orientation.signs 4 0x531053a831808150))).map Grid.toRows)
private def box36653_14_gram66_run0 : Option (Grid 11) := box36653_14_gram66_run0Rows.map Grid.ofRows
private theorem box36653_14_gram66_run0_eq : (box36653_14_gram56_right.bind (run row36653Orientation.signs 4 0x531053a831808150)) = box36653_14_gram66_run0 := by decide +kernel

private theorem box36653_14_gram66_run : box36653_14_gram56_right.bind (run row36653Orientation.signs 4 0x531053a831808150) = box36653_14_gram66_run0 :=
  box36653_14_gram66_run0_eq

private def box36653_14_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram66_run0 0 0 0 5 (77382656350752) false).map Grid.toRows)
private def box36653_14_gram66_left : Option (Grid 11) := box36653_14_gram66_leftRows.map Grid.ofRows
private theorem box36653_14_gram66_left_eq : splitChild? row36653Orientation.signs box36653_14_gram66_run0 0 0 0 5 (77382656350752) false = box36653_14_gram66_left := by decide +kernel

private def box36653_14_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram66_run0 0 0 0 5 (77382656350752) true).map Grid.toRows)
private def box36653_14_gram66_right : Option (Grid 11) := box36653_14_gram66_rightRows.map Grid.ofRows
private theorem box36653_14_gram66_right_eq : splitChild? row36653Orientation.signs box36653_14_gram66_run0 0 0 0 5 (77382656350752) true = box36653_14_gram66_right := by decide +kernel

private def box36653_14_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram66_left.bind (run row36653Orientation.signs 8 0xa054a08354a1a45154a0a450a150a3404085a154a054405154804380a083a05240515480a385a285405154805380))).map Grid.toRows)
private def box36653_14_gram67_run0 : Option (Grid 11) := box36653_14_gram67_run0Rows.map Grid.ofRows
private theorem box36653_14_gram67_run0_eq : (box36653_14_gram66_left.bind (run row36653Orientation.signs 8 0xa054a08354a1a45154a0a450a150a3404085a154a054405154804380a083a05240515480a385a285405154805380)) = box36653_14_gram67_run0 := by decide +kernel

private def box36653_14_gram67_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram67_run0.bind (run row36653Orientation.signs 8 0xa054a08354a1a45154a0a450a150a3404085a154a054405154804380a083))).map Grid.toRows)
private def box36653_14_gram67_run8 : Option (Grid 11) := box36653_14_gram67_run8Rows.map Grid.ofRows
private theorem box36653_14_gram67_run8_eq : (box36653_14_gram67_run0.bind (run row36653Orientation.signs 8 0xa054a08354a1a45154a0a450a150a3404085a154a054405154804380a083)) = box36653_14_gram67_run8 := by decide +kernel

private def box36653_14_gram67_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram67_run8.bind (run row36653Orientation.signs 7 0xa054a08354a1a45154a0a450a150))).map Grid.toRows)
private def box36653_14_gram67_run16 : Option (Grid 11) := box36653_14_gram67_run16Rows.map Grid.ofRows
private theorem box36653_14_gram67_run16_eq : (box36653_14_gram67_run8.bind (run row36653Orientation.signs 7 0xa054a08354a1a45154a0a450a150)) = box36653_14_gram67_run16 := by decide +kernel

private theorem box36653_14_gram67_run : box36653_14_gram66_left.bind (run row36653Orientation.signs 23 0xa054a08354a1a45154a0a450a150a3404085a154a054405154804380a083a05240515480a385a285405154805380) = box36653_14_gram67_run16 :=
  run_from_eq row36653Orientation.signs 8 15 0xa054a08354a1a45154a0a450a150a3404085a154a054405154804380a083a05240515480a385a285405154805380 box36653_14_gram67_run0_eq (run_from_eq row36653Orientation.signs 8 7 0xa054a08354a1a45154a0a450a150a3404085a154a054405154804380a083 box36653_14_gram67_run8_eq (box36653_14_gram67_run16_eq))

def box36653_14_gram67 : Tree 11 := .close 23 0xa054a08354a1a45154a0a450a150a3404085a154a054405154804380a083a05240515480a385a285405154805380
private theorem box36653_14_gram67_checked : box36653_14_gram67.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram66_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram67_run (by decide +kernel)

private def box36653_14_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram66_right.bind (run row36653Orientation.signs 8 0x40626042603242514051502154a021a56084a0544263643254a1a4514251405154a04380a450a250a150324021a5a0834263643254a14251a051405154a04380a450a250a150a340a210a154a054a083405154804380a340405154804380a083a052405154803210a385a2854051548053803180825081502150))).map Grid.toRows)
private def box36653_14_gram68_run0 : Option (Grid 11) := box36653_14_gram68_run0Rows.map Grid.ofRows
private theorem box36653_14_gram68_run0_eq : (box36653_14_gram66_right.bind (run row36653Orientation.signs 8 0x40626042603242514051502154a021a56084a0544263643254a1a4514251405154a04380a450a250a150324021a5a0834263643254a14251a051405154a04380a450a250a150a340a210a154a054a083405154804380a340405154804380a083a052405154803210a385a2854051548053803180825081502150)) = box36653_14_gram68_run0 := by decide +kernel

private def box36653_14_gram68_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram68_run0.bind (run row36653Orientation.signs 8 0x40626042603242514051502154a021a56084a0544263643254a1a4514251405154a04380a450a250a150324021a5a0834263643254a14251a051405154a04380a450a250a150a340a210a154a054a083405154804380a340405154804380a083a052405154803210a385))).map Grid.toRows)
private def box36653_14_gram68_run8 : Option (Grid 11) := box36653_14_gram68_run8Rows.map Grid.ofRows
private theorem box36653_14_gram68_run8_eq : (box36653_14_gram68_run0.bind (run row36653Orientation.signs 8 0x40626042603242514051502154a021a56084a0544263643254a1a4514251405154a04380a450a250a150324021a5a0834263643254a14251a051405154a04380a450a250a150a340a210a154a054a083405154804380a340405154804380a083a052405154803210a385)) = box36653_14_gram68_run8 := by decide +kernel

private def box36653_14_gram68_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram68_run8.bind (run row36653Orientation.signs 8 0x40626042603242514051502154a021a56084a0544263643254a1a4514251405154a04380a450a250a150324021a5a0834263643254a14251a051405154a04380a450a250a150a340a210a154a054a083405154804380a3404051))).map Grid.toRows)
private def box36653_14_gram68_run16 : Option (Grid 11) := box36653_14_gram68_run16Rows.map Grid.ofRows
private theorem box36653_14_gram68_run16_eq : (box36653_14_gram68_run8.bind (run row36653Orientation.signs 8 0x40626042603242514051502154a021a56084a0544263643254a1a4514251405154a04380a450a250a150324021a5a0834263643254a14251a051405154a04380a450a250a150a340a210a154a054a083405154804380a3404051)) = box36653_14_gram68_run16 := by decide +kernel

private def box36653_14_gram68_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram68_run16.bind (run row36653Orientation.signs 8 0x40626042603242514051502154a021a56084a0544263643254a1a4514251405154a04380a450a250a150324021a5a0834263643254a14251a051405154a04380a450a250a150a340a210))).map Grid.toRows)
private def box36653_14_gram68_run24 : Option (Grid 11) := box36653_14_gram68_run24Rows.map Grid.ofRows
private theorem box36653_14_gram68_run24_eq : (box36653_14_gram68_run16.bind (run row36653Orientation.signs 8 0x40626042603242514051502154a021a56084a0544263643254a1a4514251405154a04380a450a250a150324021a5a0834263643254a14251a051405154a04380a450a250a150a340a210)) = box36653_14_gram68_run24 := by decide +kernel

private def box36653_14_gram68_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram68_run24.bind (run row36653Orientation.signs 8 0x40626042603242514051502154a021a56084a0544263643254a1a4514251405154a04380a450a250a150324021a5a0834263643254a14251a051))).map Grid.toRows)
private def box36653_14_gram68_run32 : Option (Grid 11) := box36653_14_gram68_run32Rows.map Grid.ofRows
private theorem box36653_14_gram68_run32_eq : (box36653_14_gram68_run24.bind (run row36653Orientation.signs 8 0x40626042603242514051502154a021a56084a0544263643254a1a4514251405154a04380a450a250a150324021a5a0834263643254a14251a051)) = box36653_14_gram68_run32 := by decide +kernel

private def box36653_14_gram68_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram68_run32.bind (run row36653Orientation.signs 8 0x40626042603242514051502154a021a56084a0544263643254a1a4514251405154a04380a450a250a150))).map Grid.toRows)
private def box36653_14_gram68_run40 : Option (Grid 11) := box36653_14_gram68_run40Rows.map Grid.ofRows
private theorem box36653_14_gram68_run40_eq : (box36653_14_gram68_run32.bind (run row36653Orientation.signs 8 0x40626042603242514051502154a021a56084a0544263643254a1a4514251405154a04380a450a250a150)) = box36653_14_gram68_run40 := by decide +kernel

private def box36653_14_gram68_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram68_run40.bind (run row36653Orientation.signs 8 0x40626042603242514051502154a021a56084a0544263643254a1))).map Grid.toRows)
private def box36653_14_gram68_run48 : Option (Grid 11) := box36653_14_gram68_run48Rows.map Grid.ofRows
private theorem box36653_14_gram68_run48_eq : (box36653_14_gram68_run40.bind (run row36653Orientation.signs 8 0x40626042603242514051502154a021a56084a0544263643254a1)) = box36653_14_gram68_run48 := by decide +kernel

private def box36653_14_gram68_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram68_run48.bind (run row36653Orientation.signs 5 0x40626042603242514051))).map Grid.toRows)
private def box36653_14_gram68_run56 : Option (Grid 11) := box36653_14_gram68_run56Rows.map Grid.ofRows
private theorem box36653_14_gram68_run56_eq : (box36653_14_gram68_run48.bind (run row36653Orientation.signs 5 0x40626042603242514051)) = box36653_14_gram68_run56 := by decide +kernel

private theorem box36653_14_gram68_run : box36653_14_gram66_right.bind (run row36653Orientation.signs 61 0x40626042603242514051502154a021a56084a0544263643254a1a4514251405154a04380a450a250a150324021a5a0834263643254a14251a051405154a04380a450a250a150a340a210a154a054a083405154804380a340405154804380a083a052405154803210a385a2854051548053803180825081502150) = box36653_14_gram68_run56 :=
  run_from_eq row36653Orientation.signs 8 53 0x40626042603242514051502154a021a56084a0544263643254a1a4514251405154a04380a450a250a150324021a5a0834263643254a14251a051405154a04380a450a250a150a340a210a154a054a083405154804380a340405154804380a083a052405154803210a385a2854051548053803180825081502150 box36653_14_gram68_run0_eq (run_from_eq row36653Orientation.signs 8 45 0x40626042603242514051502154a021a56084a0544263643254a1a4514251405154a04380a450a250a150324021a5a0834263643254a14251a051405154a04380a450a250a150a340a210a154a054a083405154804380a340405154804380a083a052405154803210a385 box36653_14_gram68_run8_eq (run_from_eq row36653Orientation.signs 8 37 0x40626042603242514051502154a021a56084a0544263643254a1a4514251405154a04380a450a250a150324021a5a0834263643254a14251a051405154a04380a450a250a150a340a210a154a054a083405154804380a3404051 box36653_14_gram68_run16_eq (run_from_eq row36653Orientation.signs 8 29 0x40626042603242514051502154a021a56084a0544263643254a1a4514251405154a04380a450a250a150324021a5a0834263643254a14251a051405154a04380a450a250a150a340a210 box36653_14_gram68_run24_eq (run_from_eq row36653Orientation.signs 8 21 0x40626042603242514051502154a021a56084a0544263643254a1a4514251405154a04380a450a250a150324021a5a0834263643254a14251a051 box36653_14_gram68_run32_eq (run_from_eq row36653Orientation.signs 8 13 0x40626042603242514051502154a021a56084a0544263643254a1a4514251405154a04380a450a250a150 box36653_14_gram68_run40_eq (run_from_eq row36653Orientation.signs 8 5 0x40626042603242514051502154a021a56084a0544263643254a1 box36653_14_gram68_run48_eq (box36653_14_gram68_run56_eq)))))))

def box36653_14_gram68 : Tree 11 := .close 61 0x40626042603242514051502154a021a56084a0544263643254a1a4514251405154a04380a450a250a150324021a5a0834263643254a14251a051405154a04380a450a250a150a340a210a154a054a083405154804380a340405154804380a083a052405154803210a385a2854051548053803180825081502150
private theorem box36653_14_gram68_checked : box36653_14_gram68.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram66_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram68_run (by decide +kernel)

def box36653_14_gram66 : Tree 11 := .split 4 0x531053a831808150 0 5 (77382656350752) box36653_14_gram67 box36653_14_gram68
private theorem box36653_14_gram66_checked : box36653_14_gram66.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram56_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram66_run box36653_14_gram66_left_eq box36653_14_gram66_right_eq box36653_14_gram67_checked box36653_14_gram68_checked

def box36653_14_gram56 : Tree 11 := .split 0 0x0 5 8 (-52726045636846) box36653_14_gram57 box36653_14_gram66
private theorem box36653_14_gram56_checked : box36653_14_gram56.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram50_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram56_run box36653_14_gram56_left_eq box36653_14_gram56_right_eq box36653_14_gram57_checked box36653_14_gram66_checked

def box36653_14_gram50 : Tree 11 := .split 2 0x31202150 0 8 (52726045636846) box36653_14_gram51 box36653_14_gram56
private theorem box36653_14_gram50_checked : box36653_14_gram50.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram44_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram50_run box36653_14_gram50_left_eq box36653_14_gram50_right_eq box36653_14_gram51_checked box36653_14_gram56_checked

def box36653_14_gram44 : Tree 11 := .split 0 0x0 0 5 (52726045636846) box36653_14_gram45 box36653_14_gram50
private theorem box36653_14_gram44_checked : box36653_14_gram44.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram2_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram44_run box36653_14_gram44_left_eq box36653_14_gram44_right_eq box36653_14_gram45_checked box36653_14_gram50_checked

def box36653_14_gram2 : Tree 11 := .split 0 0x0 5 8 (-102039267064658) box36653_14_gram3 box36653_14_gram44
theorem box36653_14_gram2_checked : box36653_14_gram2.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram1_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram2_run box36653_14_gram2_left_eq box36653_14_gram2_right_eq box36653_14_gram3_checked box36653_14_gram44_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
