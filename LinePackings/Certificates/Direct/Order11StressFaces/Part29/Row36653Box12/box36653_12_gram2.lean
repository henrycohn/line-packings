module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box12.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box12.Bounds

/-! # Gram checks for row 36653 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36653_12_gram2_run : box36653_12_gram1_left.bind (run row36653Orientation.signs 0 0x0) = box36653_12_gram1_left :=
  run_from_zero row36653Orientation.signs 0 box36653_12_gram1_left

private def box36653_12_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram1_left 0 0 5 8 (-100388837219631) false).map Grid.toRows)
private def box36653_12_gram2_left : Option (Grid 11) := box36653_12_gram2_leftRows.map Grid.ofRows
private theorem box36653_12_gram2_left_eq : splitChild? row36653Orientation.signs box36653_12_gram1_left 0 0 5 8 (-100388837219631) false = box36653_12_gram2_left := by decide +kernel

private def box36653_12_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram1_left 0 0 5 8 (-100388837219631) true).map Grid.toRows)
private def box36653_12_gram2_right : Option (Grid 11) := box36653_12_gram2_rightRows.map Grid.ofRows
private theorem box36653_12_gram2_right_eq : splitChild? row36653Orientation.signs box36653_12_gram1_left 0 0 5 8 (-100388837219631) true = box36653_12_gram2_right := by decide +kernel

private theorem box36653_12_gram3_run : box36653_12_gram2_left.bind (run row36653Orientation.signs 0 0x0) = box36653_12_gram2_left :=
  run_from_zero row36653Orientation.signs 0 box36653_12_gram2_left

private def box36653_12_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram2_left 0 0 0 5 (50680265935300) false).map Grid.toRows)
private def box36653_12_gram3_left : Option (Grid 11) := box36653_12_gram3_leftRows.map Grid.ofRows
private theorem box36653_12_gram3_left_eq : splitChild? row36653Orientation.signs box36653_12_gram2_left 0 0 0 5 (50680265935300) false = box36653_12_gram3_left := by decide +kernel

private def box36653_12_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram2_left 0 0 0 5 (50680265935300) true).map Grid.toRows)
private def box36653_12_gram3_right : Option (Grid 11) := box36653_12_gram3_rightRows.map Grid.ofRows
private theorem box36653_12_gram3_right_eq : splitChild? row36653Orientation.signs box36653_12_gram2_left 0 0 0 5 (50680265935300) true = box36653_12_gram3_right := by decide +kernel

private def box36653_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram3_left.bind (run row36653Orientation.signs 3 0xa05150212150))).map Grid.toRows)
private def box36653_12_gram4_run0 : Option (Grid 11) := box36653_12_gram4_run0Rows.map Grid.ofRows
private theorem box36653_12_gram4_run0_eq : (box36653_12_gram3_left.bind (run row36653Orientation.signs 3 0xa05150212150)) = box36653_12_gram4_run0 := by decide +kernel

private theorem box36653_12_gram4_run : box36653_12_gram3_left.bind (run row36653Orientation.signs 3 0xa05150212150) = box36653_12_gram4_run0 :=
  box36653_12_gram4_run0_eq

private def box36653_12_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram4_run0 0 0 0 8 (50680265935300) false).map Grid.toRows)
private def box36653_12_gram4_left : Option (Grid 11) := box36653_12_gram4_leftRows.map Grid.ofRows
private theorem box36653_12_gram4_left_eq : splitChild? row36653Orientation.signs box36653_12_gram4_run0 0 0 0 8 (50680265935300) false = box36653_12_gram4_left := by decide +kernel

private def box36653_12_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram4_run0 0 0 0 8 (50680265935300) true).map Grid.toRows)
private def box36653_12_gram4_right : Option (Grid 11) := box36653_12_gram4_rightRows.map Grid.ofRows
private theorem box36653_12_gram4_right_eq : splitChild? row36653Orientation.signs box36653_12_gram4_run0 0 0 0 8 (50680265935300) true = box36653_12_gram4_right := by decide +kernel

private def box36653_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram4_left.bind (run row36653Orientation.signs 8 0x80a5a083a052a2858510821080a5a08380a5a083502181502150))).map Grid.toRows)
private def box36653_12_gram5_run0 : Option (Grid 11) := box36653_12_gram5_run0Rows.map Grid.ofRows
private theorem box36653_12_gram5_run0_eq : (box36653_12_gram4_left.bind (run row36653Orientation.signs 8 0x80a5a083a052a2858510821080a5a08380a5a083502181502150)) = box36653_12_gram5_run0 := by decide +kernel

private def box36653_12_gram5_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram5_run0.bind (run row36653Orientation.signs 5 0x80a5a083a052a2858510))).map Grid.toRows)
private def box36653_12_gram5_run8 : Option (Grid 11) := box36653_12_gram5_run8Rows.map Grid.ofRows
private theorem box36653_12_gram5_run8_eq : (box36653_12_gram5_run0.bind (run row36653Orientation.signs 5 0x80a5a083a052a2858510)) = box36653_12_gram5_run8 := by decide +kernel

private theorem box36653_12_gram5_run : box36653_12_gram4_left.bind (run row36653Orientation.signs 13 0x80a5a083a052a2858510821080a5a08380a5a083502181502150) = box36653_12_gram5_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0x80a5a083a052a2858510821080a5a08380a5a083502181502150 box36653_12_gram5_run0_eq (box36653_12_gram5_run8_eq)

def box36653_12_gram5 : Tree 11 := .close 13 0x80a5a083a052a2858510821080a5a08380a5a083502181502150
private theorem box36653_12_gram5_checked : box36653_12_gram5.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram4_left = true :=
  Tree.checkToFrom_close_eq box36653_12_gram5_run (by decide +kernel)

private def box36653_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram4_right.bind (run row36653Orientation.signs 3 0x8210a0838150))).map Grid.toRows)
private def box36653_12_gram6_run0 : Option (Grid 11) := box36653_12_gram6_run0Rows.map Grid.ofRows
private theorem box36653_12_gram6_run0_eq : (box36653_12_gram4_right.bind (run row36653Orientation.signs 3 0x8210a0838150)) = box36653_12_gram6_run0 := by decide +kernel

private theorem box36653_12_gram6_run : box36653_12_gram4_right.bind (run row36653Orientation.signs 3 0x8210a0838150) = box36653_12_gram6_run0 :=
  box36653_12_gram6_run0_eq

private def box36653_12_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram6_run0 0 0 5 8 (-150097408503961) false).map Grid.toRows)
private def box36653_12_gram6_left : Option (Grid 11) := box36653_12_gram6_leftRows.map Grid.ofRows
private theorem box36653_12_gram6_left_eq : splitChild? row36653Orientation.signs box36653_12_gram6_run0 0 0 5 8 (-150097408503961) false = box36653_12_gram6_left := by decide +kernel

private def box36653_12_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram6_run0 0 0 5 8 (-150097408503961) true).map Grid.toRows)
private def box36653_12_gram6_right : Option (Grid 11) := box36653_12_gram6_rightRows.map Grid.ofRows
private theorem box36653_12_gram6_right_eq : splitChild? row36653Orientation.signs box36653_12_gram6_run0 0 0 5 8 (-150097408503961) true = box36653_12_gram6_right := by decide +kernel

private def box36653_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram6_left.bind (run row36653Orientation.signs 4 0x80a5a085a052a285))).map Grid.toRows)
private def box36653_12_gram7_run0 : Option (Grid 11) := box36653_12_gram7_run0Rows.map Grid.ofRows
private theorem box36653_12_gram7_run0_eq : (box36653_12_gram6_left.bind (run row36653Orientation.signs 4 0x80a5a085a052a285)) = box36653_12_gram7_run0 := by decide +kernel

private theorem box36653_12_gram7_run : box36653_12_gram6_left.bind (run row36653Orientation.signs 4 0x80a5a085a052a285) = box36653_12_gram7_run0 :=
  box36653_12_gram7_run0_eq

def box36653_12_gram7 : Tree 11 := .close 4 0x80a5a085a052a285
private theorem box36653_12_gram7_checked : box36653_12_gram7.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram6_left = true :=
  Tree.checkToFrom_close_eq box36653_12_gram7_run (by decide +kernel)

private def box36653_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram6_right.bind (run row36653Orientation.signs 4 0x80a5a085a052a285))).map Grid.toRows)
private def box36653_12_gram8_run0 : Option (Grid 11) := box36653_12_gram8_run0Rows.map Grid.ofRows
private theorem box36653_12_gram8_run0_eq : (box36653_12_gram6_right.bind (run row36653Orientation.signs 4 0x80a5a085a052a285)) = box36653_12_gram8_run0 := by decide +kernel

private theorem box36653_12_gram8_run : box36653_12_gram6_right.bind (run row36653Orientation.signs 4 0x80a5a085a052a285) = box36653_12_gram8_run0 :=
  box36653_12_gram8_run0_eq

def box36653_12_gram8 : Tree 11 := .close 4 0x80a5a085a052a285
private theorem box36653_12_gram8_checked : box36653_12_gram8.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram6_right = true :=
  Tree.checkToFrom_close_eq box36653_12_gram8_run (by decide +kernel)

def box36653_12_gram6 : Tree 11 := .split 3 0x8210a0838150 5 8 (-150097408503961) box36653_12_gram7 box36653_12_gram8
private theorem box36653_12_gram6_checked : box36653_12_gram6.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram4_right = true :=
  Tree.checkToFrom_split_eq box36653_12_gram6_run box36653_12_gram6_left_eq box36653_12_gram6_right_eq box36653_12_gram7_checked box36653_12_gram8_checked

def box36653_12_gram4 : Tree 11 := .split 3 0xa05150212150 0 8 (50680265935300) box36653_12_gram5 box36653_12_gram6
private theorem box36653_12_gram4_checked : box36653_12_gram4.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram3_left = true :=
  Tree.checkToFrom_split_eq box36653_12_gram4_run box36653_12_gram4_left_eq box36653_12_gram4_right_eq box36653_12_gram5_checked box36653_12_gram6_checked

private def box36653_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram3_right.bind (run row36653Orientation.signs 2 0x31202150))).map Grid.toRows)
private def box36653_12_gram9_run0 : Option (Grid 11) := box36653_12_gram9_run0Rows.map Grid.ofRows
private theorem box36653_12_gram9_run0_eq : (box36653_12_gram3_right.bind (run row36653Orientation.signs 2 0x31202150)) = box36653_12_gram9_run0 := by decide +kernel

private theorem box36653_12_gram9_run : box36653_12_gram3_right.bind (run row36653Orientation.signs 2 0x31202150) = box36653_12_gram9_run0 :=
  box36653_12_gram9_run0_eq

private def box36653_12_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram9_run0 0 0 0 8 (50680265935300) false).map Grid.toRows)
private def box36653_12_gram9_left : Option (Grid 11) := box36653_12_gram9_leftRows.map Grid.ofRows
private theorem box36653_12_gram9_left_eq : splitChild? row36653Orientation.signs box36653_12_gram9_run0 0 0 0 8 (50680265935300) false = box36653_12_gram9_left := by decide +kernel

private def box36653_12_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram9_run0 0 0 0 8 (50680265935300) true).map Grid.toRows)
private def box36653_12_gram9_right : Option (Grid 11) := box36653_12_gram9_rightRows.map Grid.ofRows
private theorem box36653_12_gram9_right_eq : splitChild? row36653Orientation.signs box36653_12_gram9_run0 0 0 0 8 (50680265935300) true = box36653_12_gram9_right := by decide +kernel

private def box36653_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram9_left.bind (run row36653Orientation.signs 4 0x82303210a0833180))).map Grid.toRows)
private def box36653_12_gram10_run0 : Option (Grid 11) := box36653_12_gram10_run0Rows.map Grid.ofRows
private theorem box36653_12_gram10_run0_eq : (box36653_12_gram9_left.bind (run row36653Orientation.signs 4 0x82303210a0833180)) = box36653_12_gram10_run0 := by decide +kernel

private theorem box36653_12_gram10_run : box36653_12_gram9_left.bind (run row36653Orientation.signs 4 0x82303210a0833180) = box36653_12_gram10_run0 :=
  box36653_12_gram10_run0_eq

private def box36653_12_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram10_run0 0 0 5 8 (-150097408503961) false).map Grid.toRows)
private def box36653_12_gram10_left : Option (Grid 11) := box36653_12_gram10_leftRows.map Grid.ofRows
private theorem box36653_12_gram10_left_eq : splitChild? row36653Orientation.signs box36653_12_gram10_run0 0 0 5 8 (-150097408503961) false = box36653_12_gram10_left := by decide +kernel

private def box36653_12_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram10_run0 0 0 5 8 (-150097408503961) true).map Grid.toRows)
private def box36653_12_gram10_right : Option (Grid 11) := box36653_12_gram10_rightRows.map Grid.ofRows
private theorem box36653_12_gram10_right_eq : splitChild? row36653Orientation.signs box36653_12_gram10_run0 0 0 5 8 (-150097408503961) true = box36653_12_gram10_right := by decide +kernel

private def box36653_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram10_left.bind (run row36653Orientation.signs 7 0xa052a685a285821065a854a88150))).map Grid.toRows)
private def box36653_12_gram11_run0 : Option (Grid 11) := box36653_12_gram11_run0Rows.map Grid.ofRows
private theorem box36653_12_gram11_run0_eq : (box36653_12_gram10_left.bind (run row36653Orientation.signs 7 0xa052a685a285821065a854a88150)) = box36653_12_gram11_run0 := by decide +kernel

private theorem box36653_12_gram11_run : box36653_12_gram10_left.bind (run row36653Orientation.signs 7 0xa052a685a285821065a854a88150) = box36653_12_gram11_run0 :=
  box36653_12_gram11_run0_eq

private def box36653_12_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram11_run0 0 0 0 5 (75534551577465) false).map Grid.toRows)
private def box36653_12_gram11_left : Option (Grid 11) := box36653_12_gram11_leftRows.map Grid.ofRows
private theorem box36653_12_gram11_left_eq : splitChild? row36653Orientation.signs box36653_12_gram11_run0 0 0 0 5 (75534551577465) false = box36653_12_gram11_left := by decide +kernel

private def box36653_12_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram11_run0 0 0 0 5 (75534551577465) true).map Grid.toRows)
private def box36653_12_gram11_right : Option (Grid 11) := box36653_12_gram11_rightRows.map Grid.ofRows
private theorem box36653_12_gram11_right_eq : splitChild? row36653Orientation.signs box36653_12_gram11_run0 0 0 0 5 (75534551577465) true = box36653_12_gram11_right := by decide +kernel

private def box36653_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram11_left.bind (run row36653Orientation.signs 2 0x80a5a085))).map Grid.toRows)
private def box36653_12_gram12_run0 : Option (Grid 11) := box36653_12_gram12_run0Rows.map Grid.ofRows
private theorem box36653_12_gram12_run0_eq : (box36653_12_gram11_left.bind (run row36653Orientation.signs 2 0x80a5a085)) = box36653_12_gram12_run0 := by decide +kernel

private theorem box36653_12_gram12_run : box36653_12_gram11_left.bind (run row36653Orientation.signs 2 0x80a5a085) = box36653_12_gram12_run0 :=
  box36653_12_gram12_run0_eq

def box36653_12_gram12 : Tree 11 := .close 2 0x80a5a085
private theorem box36653_12_gram12_checked : box36653_12_gram12.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram11_left = true :=
  Tree.checkToFrom_close_eq box36653_12_gram12_run (by decide +kernel)

private def box36653_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram11_right.bind (run row36653Orientation.signs 8 0x653053a8a3656052653253a8a380536053203210a0546052408181502150))).map Grid.toRows)
private def box36653_12_gram13_run0 : Option (Grid 11) := box36653_12_gram13_run0Rows.map Grid.ofRows
private theorem box36653_12_gram13_run0_eq : (box36653_12_gram11_right.bind (run row36653Orientation.signs 8 0x653053a8a3656052653253a8a380536053203210a0546052408181502150)) = box36653_12_gram13_run0 := by decide +kernel

private def box36653_12_gram13_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram13_run0.bind (run row36653Orientation.signs 7 0x653053a8a3656052653253a8a380))).map Grid.toRows)
private def box36653_12_gram13_run8 : Option (Grid 11) := box36653_12_gram13_run8Rows.map Grid.ofRows
private theorem box36653_12_gram13_run8_eq : (box36653_12_gram13_run0.bind (run row36653Orientation.signs 7 0x653053a8a3656052653253a8a380)) = box36653_12_gram13_run8 := by decide +kernel

private theorem box36653_12_gram13_run : box36653_12_gram11_right.bind (run row36653Orientation.signs 15 0x653053a8a3656052653253a8a380536053203210a0546052408181502150) = box36653_12_gram13_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0x653053a8a3656052653253a8a380536053203210a0546052408181502150 box36653_12_gram13_run0_eq (box36653_12_gram13_run8_eq)

def box36653_12_gram13 : Tree 11 := .close 15 0x653053a8a3656052653253a8a380536053203210a0546052408181502150
private theorem box36653_12_gram13_checked : box36653_12_gram13.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram11_right = true :=
  Tree.checkToFrom_close_eq box36653_12_gram13_run (by decide +kernel)

def box36653_12_gram11 : Tree 11 := .split 7 0xa052a685a285821065a854a88150 0 5 (75534551577465) box36653_12_gram12 box36653_12_gram13
private theorem box36653_12_gram11_checked : box36653_12_gram11.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram10_left = true :=
  Tree.checkToFrom_split_eq box36653_12_gram11_run box36653_12_gram11_left_eq box36653_12_gram11_right_eq box36653_12_gram12_checked box36653_12_gram13_checked

private def box36653_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram10_right.bind (run row36653Orientation.signs 3 0xa05253a8a285))).map Grid.toRows)
private def box36653_12_gram14_run0 : Option (Grid 11) := box36653_12_gram14_run0Rows.map Grid.ofRows
private theorem box36653_12_gram14_run0_eq : (box36653_12_gram10_right.bind (run row36653Orientation.signs 3 0xa05253a8a285)) = box36653_12_gram14_run0 := by decide +kernel

private theorem box36653_12_gram14_run : box36653_12_gram10_right.bind (run row36653Orientation.signs 3 0xa05253a8a285) = box36653_12_gram14_run0 :=
  box36653_12_gram14_run0_eq

private def box36653_12_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram14_run0 0 0 0 5 (75534551577465) false).map Grid.toRows)
private def box36653_12_gram14_left : Option (Grid 11) := box36653_12_gram14_leftRows.map Grid.ofRows
private theorem box36653_12_gram14_left_eq : splitChild? row36653Orientation.signs box36653_12_gram14_run0 0 0 0 5 (75534551577465) false = box36653_12_gram14_left := by decide +kernel

private def box36653_12_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram14_run0 0 0 0 5 (75534551577465) true).map Grid.toRows)
private def box36653_12_gram14_right : Option (Grid 11) := box36653_12_gram14_rightRows.map Grid.ofRows
private theorem box36653_12_gram14_right_eq : splitChild? row36653Orientation.signs box36653_12_gram14_run0 0 0 0 5 (75534551577465) true = box36653_12_gram14_right := by decide +kernel

private def box36653_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram14_left.bind (run row36653Orientation.signs 8 0x508680a5a08385a06580652080a5a08560856582a05285a08250))).map Grid.toRows)
private def box36653_12_gram15_run0 : Option (Grid 11) := box36653_12_gram15_run0Rows.map Grid.ofRows
private theorem box36653_12_gram15_run0_eq : (box36653_12_gram14_left.bind (run row36653Orientation.signs 8 0x508680a5a08385a06580652080a5a08560856582a05285a08250)) = box36653_12_gram15_run0 := by decide +kernel

private def box36653_12_gram15_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram15_run0.bind (run row36653Orientation.signs 5 0x508680a5a08385a06580))).map Grid.toRows)
private def box36653_12_gram15_run8 : Option (Grid 11) := box36653_12_gram15_run8Rows.map Grid.ofRows
private theorem box36653_12_gram15_run8_eq : (box36653_12_gram15_run0.bind (run row36653Orientation.signs 5 0x508680a5a08385a06580)) = box36653_12_gram15_run8 := by decide +kernel

private theorem box36653_12_gram15_run : box36653_12_gram14_left.bind (run row36653Orientation.signs 13 0x508680a5a08385a06580652080a5a08560856582a05285a08250) = box36653_12_gram15_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0x508680a5a08385a06580652080a5a08560856582a05285a08250 box36653_12_gram15_run0_eq (box36653_12_gram15_run8_eq)

def box36653_12_gram15 : Tree 11 := .close 13 0x508680a5a08385a06580652080a5a08560856582a05285a08250
private theorem box36653_12_gram15_checked : box36653_12_gram15.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram14_left = true :=
  Tree.checkToFrom_close_eq box36653_12_gram15_run (by decide +kernel)

private def box36653_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram14_right.bind (run row36653Orientation.signs 8 0x65326032532032106085658282502150))).map Grid.toRows)
private def box36653_12_gram16_run0 : Option (Grid 11) := box36653_12_gram16_run0Rows.map Grid.ofRows
private theorem box36653_12_gram16_run0_eq : (box36653_12_gram14_right.bind (run row36653Orientation.signs 8 0x65326032532032106085658282502150)) = box36653_12_gram16_run0 := by decide +kernel

private theorem box36653_12_gram16_run : box36653_12_gram14_right.bind (run row36653Orientation.signs 8 0x65326032532032106085658282502150) = box36653_12_gram16_run0 :=
  box36653_12_gram16_run0_eq

private def box36653_12_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram16_run0 0 0 0 8 (25825980293135) false).map Grid.toRows)
private def box36653_12_gram16_left : Option (Grid 11) := box36653_12_gram16_leftRows.map Grid.ofRows
private theorem box36653_12_gram16_left_eq : splitChild? row36653Orientation.signs box36653_12_gram16_run0 0 0 0 8 (25825980293135) false = box36653_12_gram16_left := by decide +kernel

private def box36653_12_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram16_run0 0 0 0 8 (25825980293135) true).map Grid.toRows)
private def box36653_12_gram16_right : Option (Grid 11) := box36653_12_gram16_rightRows.map Grid.ofRows
private theorem box36653_12_gram16_right_eq : splitChild? row36653Orientation.signs box36653_12_gram16_run0 0 0 0 8 (25825980293135) true = box36653_12_gram16_right := by decide +kernel

private def box36653_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram16_left.bind (run row36653Orientation.signs 8 0x53a663a56532a6805320321053a8a386a685a0856085a083658031808150))).map Grid.toRows)
private def box36653_12_gram17_run0 : Option (Grid 11) := box36653_12_gram17_run0Rows.map Grid.ofRows
private theorem box36653_12_gram17_run0_eq : (box36653_12_gram16_left.bind (run row36653Orientation.signs 8 0x53a663a56532a6805320321053a8a386a685a0856085a083658031808150)) = box36653_12_gram17_run0 := by decide +kernel

private def box36653_12_gram17_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram17_run0.bind (run row36653Orientation.signs 7 0x53a663a56532a6805320321053a8))).map Grid.toRows)
private def box36653_12_gram17_run8 : Option (Grid 11) := box36653_12_gram17_run8Rows.map Grid.ofRows
private theorem box36653_12_gram17_run8_eq : (box36653_12_gram17_run0.bind (run row36653Orientation.signs 7 0x53a663a56532a6805320321053a8)) = box36653_12_gram17_run8 := by decide +kernel

private theorem box36653_12_gram17_run : box36653_12_gram16_left.bind (run row36653Orientation.signs 15 0x53a663a56532a6805320321053a8a386a685a0856085a083658031808150) = box36653_12_gram17_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0x53a663a56532a6805320321053a8a386a685a0856085a083658031808150 box36653_12_gram17_run0_eq (box36653_12_gram17_run8_eq)

def box36653_12_gram17 : Tree 11 := .close 15 0x53a663a56532a6805320321053a8a386a685a0856085a083658031808150
private theorem box36653_12_gram17_checked : box36653_12_gram17.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram16_left = true :=
  Tree.checkToFrom_close_eq box36653_12_gram17_run (by decide +kernel)

private def box36653_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram16_right.bind (run row36653Orientation.signs 1 0xa083))).map Grid.toRows)
private def box36653_12_gram18_run0 : Option (Grid 11) := box36653_12_gram18_run0Rows.map Grid.ofRows
private theorem box36653_12_gram18_run0_eq : (box36653_12_gram16_right.bind (run row36653Orientation.signs 1 0xa083)) = box36653_12_gram18_run0 := by decide +kernel

private theorem box36653_12_gram18_run : box36653_12_gram16_right.bind (run row36653Orientation.signs 1 0xa083) = box36653_12_gram18_run0 :=
  box36653_12_gram18_run0_eq

private def box36653_12_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram18_run0 0 0 5 8 (-125243122861796) false).map Grid.toRows)
private def box36653_12_gram18_left : Option (Grid 11) := box36653_12_gram18_leftRows.map Grid.ofRows
private theorem box36653_12_gram18_left_eq : splitChild? row36653Orientation.signs box36653_12_gram18_run0 0 0 5 8 (-125243122861796) false = box36653_12_gram18_left := by decide +kernel

private def box36653_12_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram18_run0 0 0 5 8 (-125243122861796) true).map Grid.toRows)
private def box36653_12_gram18_right : Option (Grid 11) := box36653_12_gram18_rightRows.map Grid.ofRows
private theorem box36653_12_gram18_right_eq : splitChild? row36653Orientation.signs box36653_12_gram18_run0 0 0 5 8 (-125243122861796) true = box36653_12_gram18_right := by decide +kernel

private def box36653_12_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram18_left.bind (run row36653Orientation.signs 2 0x80a5a085))).map Grid.toRows)
private def box36653_12_gram19_run0 : Option (Grid 11) := box36653_12_gram19_run0Rows.map Grid.ofRows
private theorem box36653_12_gram19_run0_eq : (box36653_12_gram18_left.bind (run row36653Orientation.signs 2 0x80a5a085)) = box36653_12_gram19_run0 := by decide +kernel

private theorem box36653_12_gram19_run : box36653_12_gram18_left.bind (run row36653Orientation.signs 2 0x80a5a085) = box36653_12_gram19_run0 :=
  box36653_12_gram19_run0_eq

def box36653_12_gram19 : Tree 11 := .close 2 0x80a5a085
private theorem box36653_12_gram19_checked : box36653_12_gram19.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram18_left = true :=
  Tree.checkToFrom_close_eq box36653_12_gram19_run (by decide +kernel)

private def box36653_12_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram18_right.bind (run row36653Orientation.signs 2 0x80a5a085))).map Grid.toRows)
private def box36653_12_gram20_run0 : Option (Grid 11) := box36653_12_gram20_run0Rows.map Grid.ofRows
private theorem box36653_12_gram20_run0_eq : (box36653_12_gram18_right.bind (run row36653Orientation.signs 2 0x80a5a085)) = box36653_12_gram20_run0 := by decide +kernel

private theorem box36653_12_gram20_run : box36653_12_gram18_right.bind (run row36653Orientation.signs 2 0x80a5a085) = box36653_12_gram20_run0 :=
  box36653_12_gram20_run0_eq

def box36653_12_gram20 : Tree 11 := .close 2 0x80a5a085
private theorem box36653_12_gram20_checked : box36653_12_gram20.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram18_right = true :=
  Tree.checkToFrom_close_eq box36653_12_gram20_run (by decide +kernel)

def box36653_12_gram18 : Tree 11 := .split 1 0xa083 5 8 (-125243122861796) box36653_12_gram19 box36653_12_gram20
private theorem box36653_12_gram18_checked : box36653_12_gram18.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram16_right = true :=
  Tree.checkToFrom_split_eq box36653_12_gram18_run box36653_12_gram18_left_eq box36653_12_gram18_right_eq box36653_12_gram19_checked box36653_12_gram20_checked

def box36653_12_gram16 : Tree 11 := .split 8 0x65326032532032106085658282502150 0 8 (25825980293135) box36653_12_gram17 box36653_12_gram18
private theorem box36653_12_gram16_checked : box36653_12_gram16.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram14_right = true :=
  Tree.checkToFrom_split_eq box36653_12_gram16_run box36653_12_gram16_left_eq box36653_12_gram16_right_eq box36653_12_gram17_checked box36653_12_gram18_checked

def box36653_12_gram14 : Tree 11 := .split 3 0xa05253a8a285 0 5 (75534551577465) box36653_12_gram15 box36653_12_gram16
private theorem box36653_12_gram14_checked : box36653_12_gram14.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram10_right = true :=
  Tree.checkToFrom_split_eq box36653_12_gram14_run box36653_12_gram14_left_eq box36653_12_gram14_right_eq box36653_12_gram15_checked box36653_12_gram16_checked

def box36653_12_gram10 : Tree 11 := .split 4 0x82303210a0833180 5 8 (-150097408503961) box36653_12_gram11 box36653_12_gram14
private theorem box36653_12_gram10_checked : box36653_12_gram10.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram9_left = true :=
  Tree.checkToFrom_split_eq box36653_12_gram10_run box36653_12_gram10_left_eq box36653_12_gram10_right_eq box36653_12_gram11_checked box36653_12_gram14_checked

private def box36653_12_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram9_right.bind (run row36653Orientation.signs 1 0xa083))).map Grid.toRows)
private def box36653_12_gram21_run0 : Option (Grid 11) := box36653_12_gram21_run0Rows.map Grid.ofRows
private theorem box36653_12_gram21_run0_eq : (box36653_12_gram9_right.bind (run row36653Orientation.signs 1 0xa083)) = box36653_12_gram21_run0 := by decide +kernel

private theorem box36653_12_gram21_run : box36653_12_gram9_right.bind (run row36653Orientation.signs 1 0xa083) = box36653_12_gram21_run0 :=
  box36653_12_gram21_run0_eq

private def box36653_12_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram21_run0 0 0 5 8 (-150097408503961) false).map Grid.toRows)
private def box36653_12_gram21_left : Option (Grid 11) := box36653_12_gram21_leftRows.map Grid.ofRows
private theorem box36653_12_gram21_left_eq : splitChild? row36653Orientation.signs box36653_12_gram21_run0 0 0 5 8 (-150097408503961) false = box36653_12_gram21_left := by decide +kernel

private def box36653_12_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram21_run0 0 0 5 8 (-150097408503961) true).map Grid.toRows)
private def box36653_12_gram21_right : Option (Grid 11) := box36653_12_gram21_rightRows.map Grid.ofRows
private theorem box36653_12_gram21_right_eq : splitChild? row36653Orientation.signs box36653_12_gram21_run0 0 0 5 8 (-150097408503961) true = box36653_12_gram21_right := by decide +kernel

private def box36653_12_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram21_left.bind (run row36653Orientation.signs 5 0xa285821065a854a88150))).map Grid.toRows)
private def box36653_12_gram22_run0 : Option (Grid 11) := box36653_12_gram22_run0Rows.map Grid.ofRows
private theorem box36653_12_gram22_run0_eq : (box36653_12_gram21_left.bind (run row36653Orientation.signs 5 0xa285821065a854a88150)) = box36653_12_gram22_run0 := by decide +kernel

private theorem box36653_12_gram22_run : box36653_12_gram21_left.bind (run row36653Orientation.signs 5 0xa285821065a854a88150) = box36653_12_gram22_run0 :=
  box36653_12_gram22_run0_eq

private def box36653_12_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram22_run0 0 0 0 5 (75534551577465) false).map Grid.toRows)
private def box36653_12_gram22_left : Option (Grid 11) := box36653_12_gram22_leftRows.map Grid.ofRows
private theorem box36653_12_gram22_left_eq : splitChild? row36653Orientation.signs box36653_12_gram22_run0 0 0 0 5 (75534551577465) false = box36653_12_gram22_left := by decide +kernel

private def box36653_12_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram22_run0 0 0 0 5 (75534551577465) true).map Grid.toRows)
private def box36653_12_gram22_right : Option (Grid 11) := box36653_12_gram22_rightRows.map Grid.ofRows
private theorem box36653_12_gram22_right_eq : splitChild? row36653Orientation.signs box36653_12_gram22_run0 0 0 0 5 (75534551577465) true = box36653_12_gram22_right := by decide +kernel

private def box36653_12_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram22_left.bind (run row36653Orientation.signs 8 0xa054a083a34254a04380a4505410421050a880a540a5a054a052a2544210321040a5a0524051318081502150))).map Grid.toRows)
private def box36653_12_gram23_run0 : Option (Grid 11) := box36653_12_gram23_run0Rows.map Grid.ofRows
private theorem box36653_12_gram23_run0_eq : (box36653_12_gram22_left.bind (run row36653Orientation.signs 8 0xa054a083a34254a04380a4505410421050a880a540a5a054a052a2544210321040a5a0524051318081502150)) = box36653_12_gram23_run0 := by decide +kernel

private def box36653_12_gram23_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram23_run0.bind (run row36653Orientation.signs 8 0xa054a083a34254a04380a4505410421050a880a540a5a054a052a254))).map Grid.toRows)
private def box36653_12_gram23_run8 : Option (Grid 11) := box36653_12_gram23_run8Rows.map Grid.ofRows
private theorem box36653_12_gram23_run8_eq : (box36653_12_gram23_run0.bind (run row36653Orientation.signs 8 0xa054a083a34254a04380a4505410421050a880a540a5a054a052a254)) = box36653_12_gram23_run8 := by decide +kernel

private def box36653_12_gram23_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram23_run8.bind (run row36653Orientation.signs 6 0xa054a083a34254a04380a450))).map Grid.toRows)
private def box36653_12_gram23_run16 : Option (Grid 11) := box36653_12_gram23_run16Rows.map Grid.ofRows
private theorem box36653_12_gram23_run16_eq : (box36653_12_gram23_run8.bind (run row36653Orientation.signs 6 0xa054a083a34254a04380a450)) = box36653_12_gram23_run16 := by decide +kernel

private theorem box36653_12_gram23_run : box36653_12_gram22_left.bind (run row36653Orientation.signs 22 0xa054a083a34254a04380a4505410421050a880a540a5a054a052a2544210321040a5a0524051318081502150) = box36653_12_gram23_run16 :=
  run_from_eq row36653Orientation.signs 8 14 0xa054a083a34254a04380a4505410421050a880a540a5a054a052a2544210321040a5a0524051318081502150 box36653_12_gram23_run0_eq (run_from_eq row36653Orientation.signs 8 6 0xa054a083a34254a04380a4505410421050a880a540a5a054a052a254 box36653_12_gram23_run8_eq (box36653_12_gram23_run16_eq))

def box36653_12_gram23 : Tree 11 := .close 22 0xa054a083a34254a04380a4505410421050a880a540a5a054a052a2544210321040a5a0524051318081502150
private theorem box36653_12_gram23_checked : box36653_12_gram23.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram22_left = true :=
  Tree.checkToFrom_close_eq box36653_12_gram23_run (by decide +kernel)

private def box36653_12_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram22_right.bind (run row36653Orientation.signs 7 0xa054a052a2858210605281502150))).map Grid.toRows)
private def box36653_12_gram24_run0 : Option (Grid 11) := box36653_12_gram24_run0Rows.map Grid.ofRows
private theorem box36653_12_gram24_run0_eq : (box36653_12_gram22_right.bind (run row36653Orientation.signs 7 0xa054a052a2858210605281502150)) = box36653_12_gram24_run0 := by decide +kernel

private theorem box36653_12_gram24_run : box36653_12_gram22_right.bind (run row36653Orientation.signs 7 0xa054a052a2858210605281502150) = box36653_12_gram24_run0 :=
  box36653_12_gram24_run0_eq

private def box36653_12_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram24_run0 0 0 0 8 (75534551577465) false).map Grid.toRows)
private def box36653_12_gram24_left : Option (Grid 11) := box36653_12_gram24_leftRows.map Grid.ofRows
private theorem box36653_12_gram24_left_eq : splitChild? row36653Orientation.signs box36653_12_gram24_run0 0 0 0 8 (75534551577465) false = box36653_12_gram24_left := by decide +kernel

private def box36653_12_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram24_run0 0 0 0 8 (75534551577465) true).map Grid.toRows)
private def box36653_12_gram24_right : Option (Grid 11) := box36653_12_gram24_rightRows.map Grid.ofRows
private theorem box36653_12_gram24_right_eq : splitChild? row36653Orientation.signs box36653_12_gram24_run0 0 0 0 8 (75534551577465) true = box36653_12_gram24_right := by decide +kernel

private def box36653_12_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram24_left.bind (run row36653Orientation.signs 8 0x80a5a083a362a6803210a685a083658231808210))).map Grid.toRows)
private def box36653_12_gram25_run0 : Option (Grid 11) := box36653_12_gram25_run0Rows.map Grid.ofRows
private theorem box36653_12_gram25_run0_eq : (box36653_12_gram24_left.bind (run row36653Orientation.signs 8 0x80a5a083a362a6803210a685a083658231808210)) = box36653_12_gram25_run0 := by decide +kernel

private def box36653_12_gram25_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram25_run0.bind (run row36653Orientation.signs 2 0x80a5a083))).map Grid.toRows)
private def box36653_12_gram25_run8 : Option (Grid 11) := box36653_12_gram25_run8Rows.map Grid.ofRows
private theorem box36653_12_gram25_run8_eq : (box36653_12_gram25_run0.bind (run row36653Orientation.signs 2 0x80a5a083)) = box36653_12_gram25_run8 := by decide +kernel

private theorem box36653_12_gram25_run : box36653_12_gram24_left.bind (run row36653Orientation.signs 10 0x80a5a083a362a6803210a685a083658231808210) = box36653_12_gram25_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x80a5a083a362a6803210a685a083658231808210 box36653_12_gram25_run0_eq (box36653_12_gram25_run8_eq)

def box36653_12_gram25 : Tree 11 := .close 10 0x80a5a083a362a6803210a685a083658231808210
private theorem box36653_12_gram25_checked : box36653_12_gram25.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram24_left = true :=
  Tree.checkToFrom_close_eq box36653_12_gram25_run (by decide +kernel)

private def box36653_12_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram24_right.bind (run row36653Orientation.signs 2 0xa0838210))).map Grid.toRows)
private def box36653_12_gram26_run0 : Option (Grid 11) := box36653_12_gram26_run0Rows.map Grid.ofRows
private theorem box36653_12_gram26_run0_eq : (box36653_12_gram24_right.bind (run row36653Orientation.signs 2 0xa0838210)) = box36653_12_gram26_run0 := by decide +kernel

private theorem box36653_12_gram26_run : box36653_12_gram24_right.bind (run row36653Orientation.signs 2 0xa0838210) = box36653_12_gram26_run0 :=
  box36653_12_gram26_run0_eq

private def box36653_12_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram26_run0 0 0 5 8 (-174951694146126) false).map Grid.toRows)
private def box36653_12_gram26_left : Option (Grid 11) := box36653_12_gram26_leftRows.map Grid.ofRows
private theorem box36653_12_gram26_left_eq : splitChild? row36653Orientation.signs box36653_12_gram26_run0 0 0 5 8 (-174951694146126) false = box36653_12_gram26_left := by decide +kernel

private def box36653_12_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram26_run0 0 0 5 8 (-174951694146126) true).map Grid.toRows)
private def box36653_12_gram26_right : Option (Grid 11) := box36653_12_gram26_rightRows.map Grid.ofRows
private theorem box36653_12_gram26_right_eq : splitChild? row36653Orientation.signs box36653_12_gram26_run0 0 0 5 8 (-174951694146126) true = box36653_12_gram26_right := by decide +kernel

private def box36653_12_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram26_left.bind (run row36653Orientation.signs 8 0xa85050a8a054a083a321a12054a8a285a154548131808150))).map Grid.toRows)
private def box36653_12_gram27_run0 : Option (Grid 11) := box36653_12_gram27_run0Rows.map Grid.ofRows
private theorem box36653_12_gram27_run0_eq : (box36653_12_gram26_left.bind (run row36653Orientation.signs 8 0xa85050a8a054a083a321a12054a8a285a154548131808150)) = box36653_12_gram27_run0 := by decide +kernel

private def box36653_12_gram27_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram27_run0.bind (run row36653Orientation.signs 4 0xa85050a8a054a083))).map Grid.toRows)
private def box36653_12_gram27_run8 : Option (Grid 11) := box36653_12_gram27_run8Rows.map Grid.ofRows
private theorem box36653_12_gram27_run8_eq : (box36653_12_gram27_run0.bind (run row36653Orientation.signs 4 0xa85050a8a054a083)) = box36653_12_gram27_run8 := by decide +kernel

private theorem box36653_12_gram27_run : box36653_12_gram26_left.bind (run row36653Orientation.signs 12 0xa85050a8a054a083a321a12054a8a285a154548131808150) = box36653_12_gram27_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0xa85050a8a054a083a321a12054a8a285a154548131808150 box36653_12_gram27_run0_eq (box36653_12_gram27_run8_eq)

def box36653_12_gram27 : Tree 11 := .close 12 0xa85050a8a054a083a321a12054a8a285a154548131808150
private theorem box36653_12_gram27_checked : box36653_12_gram27.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram26_left = true :=
  Tree.checkToFrom_close_eq box36653_12_gram27_run (by decide +kernel)

private def box36653_12_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram26_right.bind (run row36653Orientation.signs 8 0x80535380536053a850a8a386a685a0856582))).map Grid.toRows)
private def box36653_12_gram28_run0 : Option (Grid 11) := box36653_12_gram28_run0Rows.map Grid.ofRows
private theorem box36653_12_gram28_run0_eq : (box36653_12_gram26_right.bind (run row36653Orientation.signs 8 0x80535380536053a850a8a386a685a0856582)) = box36653_12_gram28_run0 := by decide +kernel

private def box36653_12_gram28_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram28_run0.bind (run row36653Orientation.signs 1 0x8053))).map Grid.toRows)
private def box36653_12_gram28_run8 : Option (Grid 11) := box36653_12_gram28_run8Rows.map Grid.ofRows
private theorem box36653_12_gram28_run8_eq : (box36653_12_gram28_run0.bind (run row36653Orientation.signs 1 0x8053)) = box36653_12_gram28_run8 := by decide +kernel

private theorem box36653_12_gram28_run : box36653_12_gram26_right.bind (run row36653Orientation.signs 9 0x80535380536053a850a8a386a685a0856582) = box36653_12_gram28_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x80535380536053a850a8a386a685a0856582 box36653_12_gram28_run0_eq (box36653_12_gram28_run8_eq)

def box36653_12_gram28 : Tree 11 := .close 9 0x80535380536053a850a8a386a685a0856582
private theorem box36653_12_gram28_checked : box36653_12_gram28.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram26_right = true :=
  Tree.checkToFrom_close_eq box36653_12_gram28_run (by decide +kernel)

def box36653_12_gram26 : Tree 11 := .split 2 0xa0838210 5 8 (-174951694146126) box36653_12_gram27 box36653_12_gram28
private theorem box36653_12_gram26_checked : box36653_12_gram26.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram24_right = true :=
  Tree.checkToFrom_split_eq box36653_12_gram26_run box36653_12_gram26_left_eq box36653_12_gram26_right_eq box36653_12_gram27_checked box36653_12_gram28_checked

def box36653_12_gram24 : Tree 11 := .split 7 0xa054a052a2858210605281502150 0 8 (75534551577465) box36653_12_gram25 box36653_12_gram26
private theorem box36653_12_gram24_checked : box36653_12_gram24.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram22_right = true :=
  Tree.checkToFrom_split_eq box36653_12_gram24_run box36653_12_gram24_left_eq box36653_12_gram24_right_eq box36653_12_gram25_checked box36653_12_gram26_checked

def box36653_12_gram22 : Tree 11 := .split 5 0xa285821065a854a88150 0 5 (75534551577465) box36653_12_gram23 box36653_12_gram24
private theorem box36653_12_gram22_checked : box36653_12_gram22.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram21_left = true :=
  Tree.checkToFrom_split_eq box36653_12_gram22_run box36653_12_gram22_left_eq box36653_12_gram22_right_eq box36653_12_gram23_checked box36653_12_gram24_checked

private theorem box36653_12_gram29_run : box36653_12_gram21_right.bind (run row36653Orientation.signs 0 0x0) = box36653_12_gram21_right :=
  run_from_zero row36653Orientation.signs 0 box36653_12_gram21_right

private def box36653_12_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram21_right 0 0 0 5 (75534551577465) false).map Grid.toRows)
private def box36653_12_gram29_left : Option (Grid 11) := box36653_12_gram29_leftRows.map Grid.ofRows
private theorem box36653_12_gram29_left_eq : splitChild? row36653Orientation.signs box36653_12_gram21_right 0 0 0 5 (75534551577465) false = box36653_12_gram29_left := by decide +kernel

private def box36653_12_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram21_right 0 0 0 5 (75534551577465) true).map Grid.toRows)
private def box36653_12_gram29_right : Option (Grid 11) := box36653_12_gram29_rightRows.map Grid.ofRows
private theorem box36653_12_gram29_right_eq : splitChild? row36653Orientation.signs box36653_12_gram21_right 0 0 0 5 (75534551577465) true = box36653_12_gram29_right := by decide +kernel

private def box36653_12_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram29_left.bind (run row36653Orientation.signs 3 0xa052a2852150))).map Grid.toRows)
private def box36653_12_gram30_run0 : Option (Grid 11) := box36653_12_gram30_run0Rows.map Grid.ofRows
private theorem box36653_12_gram30_run0_eq : (box36653_12_gram29_left.bind (run row36653Orientation.signs 3 0xa052a2852150)) = box36653_12_gram30_run0 := by decide +kernel

private theorem box36653_12_gram30_run : box36653_12_gram29_left.bind (run row36653Orientation.signs 3 0xa052a2852150) = box36653_12_gram30_run0 :=
  box36653_12_gram30_run0_eq

private def box36653_12_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram30_run0 0 0 0 8 (75534551577465) false).map Grid.toRows)
private def box36653_12_gram30_left : Option (Grid 11) := box36653_12_gram30_leftRows.map Grid.ofRows
private theorem box36653_12_gram30_left_eq : splitChild? row36653Orientation.signs box36653_12_gram30_run0 0 0 0 8 (75534551577465) false = box36653_12_gram30_left := by decide +kernel

private def box36653_12_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram30_run0 0 0 0 8 (75534551577465) true).map Grid.toRows)
private def box36653_12_gram30_right : Option (Grid 11) := box36653_12_gram30_rightRows.map Grid.ofRows
private theorem box36653_12_gram30_right_eq : splitChild? row36653Orientation.signs box36653_12_gram30_run0 0 0 0 8 (75534551577465) true = box36653_12_gram30_right := by decide +kernel

private def box36653_12_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram30_left.bind (run row36653Orientation.signs 3 0xa08585a0a083))).map Grid.toRows)
private def box36653_12_gram31_run0 : Option (Grid 11) := box36653_12_gram31_run0Rows.map Grid.ofRows
private theorem box36653_12_gram31_run0_eq : (box36653_12_gram30_left.bind (run row36653Orientation.signs 3 0xa08585a0a083)) = box36653_12_gram31_run0 := by decide +kernel

private theorem box36653_12_gram31_run : box36653_12_gram30_left.bind (run row36653Orientation.signs 3 0xa08585a0a083) = box36653_12_gram31_run0 :=
  box36653_12_gram31_run0_eq

def box36653_12_gram31 : Tree 11 := .close 3 0xa08585a0a083
private theorem box36653_12_gram31_checked : box36653_12_gram31.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram30_left = true :=
  Tree.checkToFrom_close_eq box36653_12_gram31_run (by decide +kernel)

private def box36653_12_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram30_right.bind (run row36653Orientation.signs 6 0x80a5a085a052a28582108150))).map Grid.toRows)
private def box36653_12_gram32_run0 : Option (Grid 11) := box36653_12_gram32_run0Rows.map Grid.ofRows
private theorem box36653_12_gram32_run0_eq : (box36653_12_gram30_right.bind (run row36653Orientation.signs 6 0x80a5a085a052a28582108150)) = box36653_12_gram32_run0 := by decide +kernel

private theorem box36653_12_gram32_run : box36653_12_gram30_right.bind (run row36653Orientation.signs 6 0x80a5a085a052a28582108150) = box36653_12_gram32_run0 :=
  box36653_12_gram32_run0_eq

def box36653_12_gram32 : Tree 11 := .close 6 0x80a5a085a052a28582108150
private theorem box36653_12_gram32_checked : box36653_12_gram32.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram30_right = true :=
  Tree.checkToFrom_close_eq box36653_12_gram32_run (by decide +kernel)

def box36653_12_gram30 : Tree 11 := .split 3 0xa052a2852150 0 8 (75534551577465) box36653_12_gram31 box36653_12_gram32
private theorem box36653_12_gram30_checked : box36653_12_gram30.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram29_left = true :=
  Tree.checkToFrom_split_eq box36653_12_gram30_run box36653_12_gram30_left_eq box36653_12_gram30_right_eq box36653_12_gram31_checked box36653_12_gram32_checked

private theorem box36653_12_gram33_run : box36653_12_gram29_right.bind (run row36653Orientation.signs 0 0x0) = box36653_12_gram29_right :=
  run_from_zero row36653Orientation.signs 0 box36653_12_gram29_right

private def box36653_12_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram29_right 0 0 0 8 (75534551577465) false).map Grid.toRows)
private def box36653_12_gram33_left : Option (Grid 11) := box36653_12_gram33_leftRows.map Grid.ofRows
private theorem box36653_12_gram33_left_eq : splitChild? row36653Orientation.signs box36653_12_gram29_right 0 0 0 8 (75534551577465) false = box36653_12_gram33_left := by decide +kernel

private def box36653_12_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram29_right 0 0 0 8 (75534551577465) true).map Grid.toRows)
private def box36653_12_gram33_right : Option (Grid 11) := box36653_12_gram33_rightRows.map Grid.ofRows
private theorem box36653_12_gram33_right_eq : splitChild? row36653Orientation.signs box36653_12_gram29_right 0 0 0 8 (75534551577465) true = box36653_12_gram33_right := by decide +kernel

private def box36653_12_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram33_left.bind (run row36653Orientation.signs 4 0xa052a2858210a083))).map Grid.toRows)
private def box36653_12_gram34_run0 : Option (Grid 11) := box36653_12_gram34_run0Rows.map Grid.ofRows
private theorem box36653_12_gram34_run0_eq : (box36653_12_gram33_left.bind (run row36653Orientation.signs 4 0xa052a2858210a083)) = box36653_12_gram34_run0 := by decide +kernel

private theorem box36653_12_gram34_run : box36653_12_gram33_left.bind (run row36653Orientation.signs 4 0xa052a2858210a083) = box36653_12_gram34_run0 :=
  box36653_12_gram34_run0_eq

private def box36653_12_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram34_run0 0 0 5 8 (-125243122861796) false).map Grid.toRows)
private def box36653_12_gram34_left : Option (Grid 11) := box36653_12_gram34_leftRows.map Grid.ofRows
private theorem box36653_12_gram34_left_eq : splitChild? row36653Orientation.signs box36653_12_gram34_run0 0 0 5 8 (-125243122861796) false = box36653_12_gram34_left := by decide +kernel

private def box36653_12_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram34_run0 0 0 5 8 (-125243122861796) true).map Grid.toRows)
private def box36653_12_gram34_right : Option (Grid 11) := box36653_12_gram34_rightRows.map Grid.ofRows
private theorem box36653_12_gram34_right_eq : splitChild? row36653Orientation.signs box36653_12_gram34_run0 0 0 5 8 (-125243122861796) true = box36653_12_gram34_right := by decide +kernel

private def box36653_12_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram34_left.bind (run row36653Orientation.signs 2 0x80a5a085))).map Grid.toRows)
private def box36653_12_gram35_run0 : Option (Grid 11) := box36653_12_gram35_run0Rows.map Grid.ofRows
private theorem box36653_12_gram35_run0_eq : (box36653_12_gram34_left.bind (run row36653Orientation.signs 2 0x80a5a085)) = box36653_12_gram35_run0 := by decide +kernel

private theorem box36653_12_gram35_run : box36653_12_gram34_left.bind (run row36653Orientation.signs 2 0x80a5a085) = box36653_12_gram35_run0 :=
  box36653_12_gram35_run0_eq

def box36653_12_gram35 : Tree 11 := .close 2 0x80a5a085
private theorem box36653_12_gram35_checked : box36653_12_gram35.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram34_left = true :=
  Tree.checkToFrom_close_eq box36653_12_gram35_run (by decide +kernel)

private def box36653_12_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram34_right.bind (run row36653Orientation.signs 2 0x80a5a085))).map Grid.toRows)
private def box36653_12_gram36_run0 : Option (Grid 11) := box36653_12_gram36_run0Rows.map Grid.ofRows
private theorem box36653_12_gram36_run0_eq : (box36653_12_gram34_right.bind (run row36653Orientation.signs 2 0x80a5a085)) = box36653_12_gram36_run0 := by decide +kernel

private theorem box36653_12_gram36_run : box36653_12_gram34_right.bind (run row36653Orientation.signs 2 0x80a5a085) = box36653_12_gram36_run0 :=
  box36653_12_gram36_run0_eq

def box36653_12_gram36 : Tree 11 := .close 2 0x80a5a085
private theorem box36653_12_gram36_checked : box36653_12_gram36.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram34_right = true :=
  Tree.checkToFrom_close_eq box36653_12_gram36_run (by decide +kernel)

def box36653_12_gram34 : Tree 11 := .split 4 0xa052a2858210a083 5 8 (-125243122861796) box36653_12_gram35 box36653_12_gram36
private theorem box36653_12_gram34_checked : box36653_12_gram34.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram33_left = true :=
  Tree.checkToFrom_split_eq box36653_12_gram34_run box36653_12_gram34_left_eq box36653_12_gram34_right_eq box36653_12_gram35_checked box36653_12_gram36_checked

private def box36653_12_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram33_right.bind (run row36653Orientation.signs 4 0xa052a2858210a083))).map Grid.toRows)
private def box36653_12_gram37_run0 : Option (Grid 11) := box36653_12_gram37_run0Rows.map Grid.ofRows
private theorem box36653_12_gram37_run0_eq : (box36653_12_gram33_right.bind (run row36653Orientation.signs 4 0xa052a2858210a083)) = box36653_12_gram37_run0 := by decide +kernel

private theorem box36653_12_gram37_run : box36653_12_gram33_right.bind (run row36653Orientation.signs 4 0xa052a2858210a083) = box36653_12_gram37_run0 :=
  box36653_12_gram37_run0_eq

private def box36653_12_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram37_run0 0 0 5 8 (-125243122861796) false).map Grid.toRows)
private def box36653_12_gram37_left : Option (Grid 11) := box36653_12_gram37_leftRows.map Grid.ofRows
private theorem box36653_12_gram37_left_eq : splitChild? row36653Orientation.signs box36653_12_gram37_run0 0 0 5 8 (-125243122861796) false = box36653_12_gram37_left := by decide +kernel

private def box36653_12_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram37_run0 0 0 5 8 (-125243122861796) true).map Grid.toRows)
private def box36653_12_gram37_right : Option (Grid 11) := box36653_12_gram37_rightRows.map Grid.ofRows
private theorem box36653_12_gram37_right_eq : splitChild? row36653Orientation.signs box36653_12_gram37_run0 0 0 5 8 (-125243122861796) true = box36653_12_gram37_right := by decide +kernel

private def box36653_12_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram37_left.bind (run row36653Orientation.signs 2 0x80a5a085))).map Grid.toRows)
private def box36653_12_gram38_run0 : Option (Grid 11) := box36653_12_gram38_run0Rows.map Grid.ofRows
private theorem box36653_12_gram38_run0_eq : (box36653_12_gram37_left.bind (run row36653Orientation.signs 2 0x80a5a085)) = box36653_12_gram38_run0 := by decide +kernel

private theorem box36653_12_gram38_run : box36653_12_gram37_left.bind (run row36653Orientation.signs 2 0x80a5a085) = box36653_12_gram38_run0 :=
  box36653_12_gram38_run0_eq

def box36653_12_gram38 : Tree 11 := .close 2 0x80a5a085
private theorem box36653_12_gram38_checked : box36653_12_gram38.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram37_left = true :=
  Tree.checkToFrom_close_eq box36653_12_gram38_run (by decide +kernel)

private def box36653_12_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram37_right.bind (run row36653Orientation.signs 2 0x80a5a085))).map Grid.toRows)
private def box36653_12_gram39_run0 : Option (Grid 11) := box36653_12_gram39_run0Rows.map Grid.ofRows
private theorem box36653_12_gram39_run0_eq : (box36653_12_gram37_right.bind (run row36653Orientation.signs 2 0x80a5a085)) = box36653_12_gram39_run0 := by decide +kernel

private theorem box36653_12_gram39_run : box36653_12_gram37_right.bind (run row36653Orientation.signs 2 0x80a5a085) = box36653_12_gram39_run0 :=
  box36653_12_gram39_run0_eq

def box36653_12_gram39 : Tree 11 := .close 2 0x80a5a085
private theorem box36653_12_gram39_checked : box36653_12_gram39.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram37_right = true :=
  Tree.checkToFrom_close_eq box36653_12_gram39_run (by decide +kernel)

def box36653_12_gram37 : Tree 11 := .split 4 0xa052a2858210a083 5 8 (-125243122861796) box36653_12_gram38 box36653_12_gram39
private theorem box36653_12_gram37_checked : box36653_12_gram37.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram33_right = true :=
  Tree.checkToFrom_split_eq box36653_12_gram37_run box36653_12_gram37_left_eq box36653_12_gram37_right_eq box36653_12_gram38_checked box36653_12_gram39_checked

def box36653_12_gram33 : Tree 11 := .split 0 0x0 0 8 (75534551577465) box36653_12_gram34 box36653_12_gram37
private theorem box36653_12_gram33_checked : box36653_12_gram33.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram29_right = true :=
  Tree.checkToFrom_split_eq box36653_12_gram33_run box36653_12_gram33_left_eq box36653_12_gram33_right_eq box36653_12_gram34_checked box36653_12_gram37_checked

def box36653_12_gram29 : Tree 11 := .split 0 0x0 0 5 (75534551577465) box36653_12_gram30 box36653_12_gram33
private theorem box36653_12_gram29_checked : box36653_12_gram29.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram21_right = true :=
  Tree.checkToFrom_split_eq box36653_12_gram29_run box36653_12_gram29_left_eq box36653_12_gram29_right_eq box36653_12_gram30_checked box36653_12_gram33_checked

def box36653_12_gram21 : Tree 11 := .split 1 0xa083 5 8 (-150097408503961) box36653_12_gram22 box36653_12_gram29
private theorem box36653_12_gram21_checked : box36653_12_gram21.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram9_right = true :=
  Tree.checkToFrom_split_eq box36653_12_gram21_run box36653_12_gram21_left_eq box36653_12_gram21_right_eq box36653_12_gram22_checked box36653_12_gram29_checked

def box36653_12_gram9 : Tree 11 := .split 2 0x31202150 0 8 (50680265935300) box36653_12_gram10 box36653_12_gram21
private theorem box36653_12_gram9_checked : box36653_12_gram9.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram3_right = true :=
  Tree.checkToFrom_split_eq box36653_12_gram9_run box36653_12_gram9_left_eq box36653_12_gram9_right_eq box36653_12_gram10_checked box36653_12_gram21_checked

def box36653_12_gram3 : Tree 11 := .split 0 0x0 0 5 (50680265935300) box36653_12_gram4 box36653_12_gram9
private theorem box36653_12_gram3_checked : box36653_12_gram3.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram2_left = true :=
  Tree.checkToFrom_split_eq box36653_12_gram3_run box36653_12_gram3_left_eq box36653_12_gram3_right_eq box36653_12_gram4_checked box36653_12_gram9_checked

private theorem box36653_12_gram40_run : box36653_12_gram2_right.bind (run row36653Orientation.signs 0 0x0) = box36653_12_gram2_right :=
  run_from_zero row36653Orientation.signs 0 box36653_12_gram2_right

private def box36653_12_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram2_right 0 0 5 8 (-50680265935301) false).map Grid.toRows)
private def box36653_12_gram40_left : Option (Grid 11) := box36653_12_gram40_leftRows.map Grid.ofRows
private theorem box36653_12_gram40_left_eq : splitChild? row36653Orientation.signs box36653_12_gram2_right 0 0 5 8 (-50680265935301) false = box36653_12_gram40_left := by decide +kernel

private def box36653_12_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram2_right 0 0 5 8 (-50680265935301) true).map Grid.toRows)
private def box36653_12_gram40_right : Option (Grid 11) := box36653_12_gram40_rightRows.map Grid.ofRows
private theorem box36653_12_gram40_right_eq : splitChild? row36653Orientation.signs box36653_12_gram2_right 0 0 5 8 (-50680265935301) true = box36653_12_gram40_right := by decide +kernel

private def box36653_12_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram40_left.bind (run row36653Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box36653_12_gram41_run0 : Option (Grid 11) := box36653_12_gram41_run0Rows.map Grid.ofRows
private theorem box36653_12_gram41_run0_eq : (box36653_12_gram40_left.bind (run row36653Orientation.signs 1 0x53a8)) = box36653_12_gram41_run0 := by decide +kernel

private theorem box36653_12_gram41_run : box36653_12_gram40_left.bind (run row36653Orientation.signs 1 0x53a8) = box36653_12_gram41_run0 :=
  box36653_12_gram41_run0_eq

private def box36653_12_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram41_run0 0 0 0 5 (50680265935300) false).map Grid.toRows)
private def box36653_12_gram41_left : Option (Grid 11) := box36653_12_gram41_leftRows.map Grid.ofRows
private theorem box36653_12_gram41_left_eq : splitChild? row36653Orientation.signs box36653_12_gram41_run0 0 0 0 5 (50680265935300) false = box36653_12_gram41_left := by decide +kernel

private def box36653_12_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram41_run0 0 0 0 5 (50680265935300) true).map Grid.toRows)
private def box36653_12_gram41_right : Option (Grid 11) := box36653_12_gram41_rightRows.map Grid.ofRows
private theorem box36653_12_gram41_right_eq : splitChild? row36653Orientation.signs box36653_12_gram41_run0 0 0 0 5 (50680265935300) true = box36653_12_gram41_right := by decide +kernel

private def box36653_12_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram41_left.bind (run row36653Orientation.signs 8 0x502121508053502121505320312050212150))).map Grid.toRows)
private def box36653_12_gram42_run0 : Option (Grid 11) := box36653_12_gram42_run0Rows.map Grid.ofRows
private theorem box36653_12_gram42_run0_eq : (box36653_12_gram41_left.bind (run row36653Orientation.signs 8 0x502121508053502121505320312050212150)) = box36653_12_gram42_run0 := by decide +kernel

private def box36653_12_gram42_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram42_run0.bind (run row36653Orientation.signs 1 0x5021))).map Grid.toRows)
private def box36653_12_gram42_run8 : Option (Grid 11) := box36653_12_gram42_run8Rows.map Grid.ofRows
private theorem box36653_12_gram42_run8_eq : (box36653_12_gram42_run0.bind (run row36653Orientation.signs 1 0x5021)) = box36653_12_gram42_run8 := by decide +kernel

private theorem box36653_12_gram42_run : box36653_12_gram41_left.bind (run row36653Orientation.signs 9 0x502121508053502121505320312050212150) = box36653_12_gram42_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x502121508053502121505320312050212150 box36653_12_gram42_run0_eq (box36653_12_gram42_run8_eq)

private def box36653_12_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram42_run8 0 0 0 8 (49142729912214) false).map Grid.toRows)
private def box36653_12_gram42_left : Option (Grid 11) := box36653_12_gram42_leftRows.map Grid.ofRows
private theorem box36653_12_gram42_left_eq : splitChild? row36653Orientation.signs box36653_12_gram42_run8 0 0 0 8 (49142729912214) false = box36653_12_gram42_left := by decide +kernel

private def box36653_12_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram42_run8 0 0 0 8 (49142729912214) true).map Grid.toRows)
private def box36653_12_gram42_right : Option (Grid 11) := box36653_12_gram42_rightRows.map Grid.ofRows
private theorem box36653_12_gram42_right_eq : splitChild? row36653Orientation.signs box36653_12_gram42_run8 0 0 0 8 (49142729912214) true = box36653_12_gram42_right := by decide +kernel

private def box36653_12_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram42_left.bind (run row36653Orientation.signs 8 0xa085a0658065a6535062a0526052536165808560652061203120321060856582318082508150))).map Grid.toRows)
private def box36653_12_gram43_run0 : Option (Grid 11) := box36653_12_gram43_run0Rows.map Grid.ofRows
private theorem box36653_12_gram43_run0_eq : (box36653_12_gram42_left.bind (run row36653Orientation.signs 8 0xa085a0658065a6535062a0526052536165808560652061203120321060856582318082508150)) = box36653_12_gram43_run0 := by decide +kernel

private def box36653_12_gram43_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram43_run0.bind (run row36653Orientation.signs 8 0xa085a0658065a6535062a05260525361658085606520))).map Grid.toRows)
private def box36653_12_gram43_run8 : Option (Grid 11) := box36653_12_gram43_run8Rows.map Grid.ofRows
private theorem box36653_12_gram43_run8_eq : (box36653_12_gram43_run0.bind (run row36653Orientation.signs 8 0xa085a0658065a6535062a05260525361658085606520)) = box36653_12_gram43_run8 := by decide +kernel

private def box36653_12_gram43_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram43_run8.bind (run row36653Orientation.signs 3 0xa085a0658065))).map Grid.toRows)
private def box36653_12_gram43_run16 : Option (Grid 11) := box36653_12_gram43_run16Rows.map Grid.ofRows
private theorem box36653_12_gram43_run16_eq : (box36653_12_gram43_run8.bind (run row36653Orientation.signs 3 0xa085a0658065)) = box36653_12_gram43_run16 := by decide +kernel

private theorem box36653_12_gram43_run : box36653_12_gram42_left.bind (run row36653Orientation.signs 19 0xa085a0658065a6535062a0526052536165808560652061203120321060856582318082508150) = box36653_12_gram43_run16 :=
  run_from_eq row36653Orientation.signs 8 11 0xa085a0658065a6535062a0526052536165808560652061203120321060856582318082508150 box36653_12_gram43_run0_eq (run_from_eq row36653Orientation.signs 8 3 0xa085a0658065a6535062a05260525361658085606520 box36653_12_gram43_run8_eq (box36653_12_gram43_run16_eq))

def box36653_12_gram43 : Tree 11 := .close 19 0xa085a0658065a6535062a0526052536165808560652061203120321060856582318082508150
private theorem box36653_12_gram43_checked : box36653_12_gram43.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram42_left = true :=
  Tree.checkToFrom_close_eq box36653_12_gram43_run (by decide +kernel)

private def box36653_12_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram42_right.bind (run row36653Orientation.signs 8 0xa085a0838053a052a34242515480853053203210a2854081318082508150))).map Grid.toRows)
private def box36653_12_gram44_run0 : Option (Grid 11) := box36653_12_gram44_run0Rows.map Grid.ofRows
private theorem box36653_12_gram44_run0_eq : (box36653_12_gram42_right.bind (run row36653Orientation.signs 8 0xa085a0838053a052a34242515480853053203210a2854081318082508150)) = box36653_12_gram44_run0 := by decide +kernel

private def box36653_12_gram44_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram44_run0.bind (run row36653Orientation.signs 7 0xa085a0838053a052a34242515480))).map Grid.toRows)
private def box36653_12_gram44_run8 : Option (Grid 11) := box36653_12_gram44_run8Rows.map Grid.ofRows
private theorem box36653_12_gram44_run8_eq : (box36653_12_gram44_run0.bind (run row36653Orientation.signs 7 0xa085a0838053a052a34242515480)) = box36653_12_gram44_run8 := by decide +kernel

private theorem box36653_12_gram44_run : box36653_12_gram42_right.bind (run row36653Orientation.signs 15 0xa085a0838053a052a34242515480853053203210a2854081318082508150) = box36653_12_gram44_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0xa085a0838053a052a34242515480853053203210a2854081318082508150 box36653_12_gram44_run0_eq (box36653_12_gram44_run8_eq)

def box36653_12_gram44 : Tree 11 := .close 15 0xa085a0838053a052a34242515480853053203210a2854081318082508150
private theorem box36653_12_gram44_checked : box36653_12_gram44.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram42_right = true :=
  Tree.checkToFrom_close_eq box36653_12_gram44_run (by decide +kernel)

def box36653_12_gram42 : Tree 11 := .split 9 0x502121508053502121505320312050212150 0 8 (49142729912214) box36653_12_gram43 box36653_12_gram44
private theorem box36653_12_gram42_checked : box36653_12_gram42.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram41_left = true :=
  Tree.checkToFrom_split_eq box36653_12_gram42_run box36653_12_gram42_left_eq box36653_12_gram42_right_eq box36653_12_gram43_checked box36653_12_gram44_checked

private def box36653_12_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram41_right.bind (run row36653Orientation.signs 2 0x31202150))).map Grid.toRows)
private def box36653_12_gram45_run0 : Option (Grid 11) := box36653_12_gram45_run0Rows.map Grid.ofRows
private theorem box36653_12_gram45_run0_eq : (box36653_12_gram41_right.bind (run row36653Orientation.signs 2 0x31202150)) = box36653_12_gram45_run0 := by decide +kernel

private theorem box36653_12_gram45_run : box36653_12_gram41_right.bind (run row36653Orientation.signs 2 0x31202150) = box36653_12_gram45_run0 :=
  box36653_12_gram45_run0_eq

private def box36653_12_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram45_run0 0 0 0 8 (50680265935300) false).map Grid.toRows)
private def box36653_12_gram45_left : Option (Grid 11) := box36653_12_gram45_leftRows.map Grid.ofRows
private theorem box36653_12_gram45_left_eq : splitChild? row36653Orientation.signs box36653_12_gram45_run0 0 0 0 8 (50680265935300) false = box36653_12_gram45_left := by decide +kernel

private def box36653_12_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram45_run0 0 0 0 8 (50680265935300) true).map Grid.toRows)
private def box36653_12_gram45_right : Option (Grid 11) := box36653_12_gram45_rightRows.map Grid.ofRows
private theorem box36653_12_gram45_right_eq : splitChild? row36653Orientation.signs box36653_12_gram45_run0 0 0 0 8 (50680265935300) true = box36653_12_gram45_right := by decide +kernel

private theorem box36653_12_gram46_run : box36653_12_gram45_left.bind (run row36653Orientation.signs 0 0x0) = box36653_12_gram45_left :=
  run_from_zero row36653Orientation.signs 0 box36653_12_gram45_left

private def box36653_12_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram45_left 0 0 0 5 (75534551577465) false).map Grid.toRows)
private def box36653_12_gram46_left : Option (Grid 11) := box36653_12_gram46_leftRows.map Grid.ofRows
private theorem box36653_12_gram46_left_eq : splitChild? row36653Orientation.signs box36653_12_gram45_left 0 0 0 5 (75534551577465) false = box36653_12_gram46_left := by decide +kernel

private def box36653_12_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram45_left 0 0 0 5 (75534551577465) true).map Grid.toRows)
private def box36653_12_gram46_right : Option (Grid 11) := box36653_12_gram46_rightRows.map Grid.ofRows
private theorem box36653_12_gram46_right_eq : splitChild? row36653Orientation.signs box36653_12_gram45_left 0 0 0 5 (75534551577465) true = box36653_12_gram46_right := by decide +kernel

private def box36653_12_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram46_left.bind (run row36653Orientation.signs 8 0x5320321053a8a36531656580a3806520532061203120a685a0856085a05265323210a285658231808250815021505320))).map Grid.toRows)
private def box36653_12_gram47_run0 : Option (Grid 11) := box36653_12_gram47_run0Rows.map Grid.ofRows
private theorem box36653_12_gram47_run0_eq : (box36653_12_gram46_left.bind (run row36653Orientation.signs 8 0x5320321053a8a36531656580a3806520532061203120a685a0856085a05265323210a285658231808250815021505320)) = box36653_12_gram47_run0 := by decide +kernel

private def box36653_12_gram47_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram47_run0.bind (run row36653Orientation.signs 8 0x5320321053a8a36531656580a3806520532061203120a685a0856085a0526532))).map Grid.toRows)
private def box36653_12_gram47_run8 : Option (Grid 11) := box36653_12_gram47_run8Rows.map Grid.ofRows
private theorem box36653_12_gram47_run8_eq : (box36653_12_gram47_run0.bind (run row36653Orientation.signs 8 0x5320321053a8a36531656580a3806520532061203120a685a0856085a0526532)) = box36653_12_gram47_run8 := by decide +kernel

private def box36653_12_gram47_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram47_run8.bind (run row36653Orientation.signs 8 0x5320321053a8a36531656580a3806520))).map Grid.toRows)
private def box36653_12_gram47_run16 : Option (Grid 11) := box36653_12_gram47_run16Rows.map Grid.ofRows
private theorem box36653_12_gram47_run16_eq : (box36653_12_gram47_run8.bind (run row36653Orientation.signs 8 0x5320321053a8a36531656580a3806520)) = box36653_12_gram47_run16 := by decide +kernel

private theorem box36653_12_gram47_run : box36653_12_gram46_left.bind (run row36653Orientation.signs 24 0x5320321053a8a36531656580a3806520532061203120a685a0856085a05265323210a285658231808250815021505320) = box36653_12_gram47_run16 :=
  run_from_eq row36653Orientation.signs 8 16 0x5320321053a8a36531656580a3806520532061203120a685a0856085a05265323210a285658231808250815021505320 box36653_12_gram47_run0_eq (run_from_eq row36653Orientation.signs 8 8 0x5320321053a8a36531656580a3806520532061203120a685a0856085a0526532 box36653_12_gram47_run8_eq (box36653_12_gram47_run16_eq))

def box36653_12_gram47 : Tree 11 := .close 24 0x5320321053a8a36531656580a3806520532061203120a685a0856085a05265323210a285658231808250815021505320
private theorem box36653_12_gram47_checked : box36653_12_gram47.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram46_left = true :=
  Tree.checkToFrom_close_eq box36653_12_gram47_run (by decide +kernel)

private def box36653_12_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram46_right.bind (run row36653Orientation.signs 8 0x105350313150532053a8a3656580a6856532312053103210318081502150))).map Grid.toRows)
private def box36653_12_gram48_run0 : Option (Grid 11) := box36653_12_gram48_run0Rows.map Grid.ofRows
private theorem box36653_12_gram48_run0_eq : (box36653_12_gram46_right.bind (run row36653Orientation.signs 8 0x105350313150532053a8a3656580a6856532312053103210318081502150)) = box36653_12_gram48_run0 := by decide +kernel

private def box36653_12_gram48_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram48_run0.bind (run row36653Orientation.signs 7 0x105350313150532053a8a3656580))).map Grid.toRows)
private def box36653_12_gram48_run8 : Option (Grid 11) := box36653_12_gram48_run8Rows.map Grid.ofRows
private theorem box36653_12_gram48_run8_eq : (box36653_12_gram48_run0.bind (run row36653Orientation.signs 7 0x105350313150532053a8a3656580)) = box36653_12_gram48_run8 := by decide +kernel

private theorem box36653_12_gram48_run : box36653_12_gram46_right.bind (run row36653Orientation.signs 15 0x105350313150532053a8a3656580a6856532312053103210318081502150) = box36653_12_gram48_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0x105350313150532053a8a3656580a6856532312053103210318081502150 box36653_12_gram48_run0_eq (box36653_12_gram48_run8_eq)

def box36653_12_gram48 : Tree 11 := .close 15 0x105350313150532053a8a3656580a6856532312053103210318081502150
private theorem box36653_12_gram48_checked : box36653_12_gram48.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram46_right = true :=
  Tree.checkToFrom_close_eq box36653_12_gram48_run (by decide +kernel)

def box36653_12_gram46 : Tree 11 := .split 0 0x0 0 5 (75534551577465) box36653_12_gram47 box36653_12_gram48
private theorem box36653_12_gram46_checked : box36653_12_gram46.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram45_left = true :=
  Tree.checkToFrom_split_eq box36653_12_gram46_run box36653_12_gram46_left_eq box36653_12_gram46_right_eq box36653_12_gram47_checked box36653_12_gram48_checked

private theorem box36653_12_gram49_run : box36653_12_gram45_right.bind (run row36653Orientation.signs 0 0x0) = box36653_12_gram45_right :=
  run_from_zero row36653Orientation.signs 0 box36653_12_gram45_right

private def box36653_12_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram45_right 0 0 0 5 (75534551577465) false).map Grid.toRows)
private def box36653_12_gram49_left : Option (Grid 11) := box36653_12_gram49_leftRows.map Grid.ofRows
private theorem box36653_12_gram49_left_eq : splitChild? row36653Orientation.signs box36653_12_gram45_right 0 0 0 5 (75534551577465) false = box36653_12_gram49_left := by decide +kernel

private def box36653_12_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram45_right 0 0 0 5 (75534551577465) true).map Grid.toRows)
private def box36653_12_gram49_right : Option (Grid 11) := box36653_12_gram49_rightRows.map Grid.ofRows
private theorem box36653_12_gram49_right_eq : splitChild? row36653Orientation.signs box36653_12_gram45_right 0 0 0 5 (75534551577465) true = box36653_12_gram49_right := by decide +kernel

private def box36653_12_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram49_left.bind (run row36653Orientation.signs 3 0x405121505320))).map Grid.toRows)
private def box36653_12_gram50_run0 : Option (Grid 11) := box36653_12_gram50_run0Rows.map Grid.ofRows
private theorem box36653_12_gram50_run0_eq : (box36653_12_gram49_left.bind (run row36653Orientation.signs 3 0x405121505320)) = box36653_12_gram50_run0 := by decide +kernel

private theorem box36653_12_gram50_run : box36653_12_gram49_left.bind (run row36653Orientation.signs 3 0x405121505320) = box36653_12_gram50_run0 :=
  box36653_12_gram50_run0_eq

private def box36653_12_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram50_run0 0 0 0 8 (75534551577465) false).map Grid.toRows)
private def box36653_12_gram50_left : Option (Grid 11) := box36653_12_gram50_leftRows.map Grid.ofRows
private theorem box36653_12_gram50_left_eq : splitChild? row36653Orientation.signs box36653_12_gram50_run0 0 0 0 8 (75534551577465) false = box36653_12_gram50_left := by decide +kernel

private def box36653_12_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram50_run0 0 0 0 8 (75534551577465) true).map Grid.toRows)
private def box36653_12_gram50_right : Option (Grid 11) := box36653_12_gram50_rightRows.map Grid.ofRows
private theorem box36653_12_gram50_right_eq : splitChild? row36653Orientation.signs box36653_12_gram50_run0 0 0 0 8 (75534551577465) true = box36653_12_gram50_right := by decide +kernel

private def box36653_12_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram50_left.bind (run row36653Orientation.signs 8 0xa085a083a052a3424251548043803250321053a8a385a285405154805380531082104081318082508150))).map Grid.toRows)
private def box36653_12_gram51_run0 : Option (Grid 11) := box36653_12_gram51_run0Rows.map Grid.ofRows
private theorem box36653_12_gram51_run0_eq : (box36653_12_gram50_left.bind (run row36653Orientation.signs 8 0xa085a083a052a3424251548043803250321053a8a385a285405154805380531082104081318082508150)) = box36653_12_gram51_run0 := by decide +kernel

private def box36653_12_gram51_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram51_run0.bind (run row36653Orientation.signs 8 0xa085a083a052a3424251548043803250321053a8a385a2854051))).map Grid.toRows)
private def box36653_12_gram51_run8 : Option (Grid 11) := box36653_12_gram51_run8Rows.map Grid.ofRows
private theorem box36653_12_gram51_run8_eq : (box36653_12_gram51_run0.bind (run row36653Orientation.signs 8 0xa085a083a052a3424251548043803250321053a8a385a2854051)) = box36653_12_gram51_run8 := by decide +kernel

private def box36653_12_gram51_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram51_run8.bind (run row36653Orientation.signs 5 0xa085a083a052a3424251))).map Grid.toRows)
private def box36653_12_gram51_run16 : Option (Grid 11) := box36653_12_gram51_run16Rows.map Grid.ofRows
private theorem box36653_12_gram51_run16_eq : (box36653_12_gram51_run8.bind (run row36653Orientation.signs 5 0xa085a083a052a3424251)) = box36653_12_gram51_run16 := by decide +kernel

private theorem box36653_12_gram51_run : box36653_12_gram50_left.bind (run row36653Orientation.signs 21 0xa085a083a052a3424251548043803250321053a8a385a285405154805380531082104081318082508150) = box36653_12_gram51_run16 :=
  run_from_eq row36653Orientation.signs 8 13 0xa085a083a052a3424251548043803250321053a8a385a285405154805380531082104081318082508150 box36653_12_gram51_run0_eq (run_from_eq row36653Orientation.signs 8 5 0xa085a083a052a3424251548043803250321053a8a385a2854051 box36653_12_gram51_run8_eq (box36653_12_gram51_run16_eq))

def box36653_12_gram51 : Tree 11 := .close 21 0xa085a083a052a3424251548043803250321053a8a385a285405154805380531082104081318082508150
private theorem box36653_12_gram51_checked : box36653_12_gram51.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram50_left = true :=
  Tree.checkToFrom_close_eq box36653_12_gram51_run (by decide +kernel)

private def box36653_12_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram50_right.bind (run row36653Orientation.signs 4 0x853053a8a3855380))).map Grid.toRows)
private def box36653_12_gram52_run0 : Option (Grid 11) := box36653_12_gram52_run0Rows.map Grid.ofRows
private theorem box36653_12_gram52_run0_eq : (box36653_12_gram50_right.bind (run row36653Orientation.signs 4 0x853053a8a3855380)) = box36653_12_gram52_run0 := by decide +kernel

private theorem box36653_12_gram52_run : box36653_12_gram50_right.bind (run row36653Orientation.signs 4 0x853053a8a3855380) = box36653_12_gram52_run0 :=
  box36653_12_gram52_run0_eq

def box36653_12_gram52 : Tree 11 := .close 4 0x853053a8a3855380
private theorem box36653_12_gram52_checked : box36653_12_gram52.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram50_right = true :=
  Tree.checkToFrom_close_eq box36653_12_gram52_run (by decide +kernel)

def box36653_12_gram50 : Tree 11 := .split 3 0x405121505320 0 8 (75534551577465) box36653_12_gram51 box36653_12_gram52
private theorem box36653_12_gram50_checked : box36653_12_gram50.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram49_left = true :=
  Tree.checkToFrom_split_eq box36653_12_gram50_run box36653_12_gram50_left_eq box36653_12_gram50_right_eq box36653_12_gram51_checked box36653_12_gram52_checked

private def box36653_12_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram49_right.bind (run row36653Orientation.signs 5 0x53108210318081502150))).map Grid.toRows)
private def box36653_12_gram53_run0 : Option (Grid 11) := box36653_12_gram53_run0Rows.map Grid.ofRows
private theorem box36653_12_gram53_run0_eq : (box36653_12_gram49_right.bind (run row36653Orientation.signs 5 0x53108210318081502150)) = box36653_12_gram53_run0 := by decide +kernel

private theorem box36653_12_gram53_run : box36653_12_gram49_right.bind (run row36653Orientation.signs 5 0x53108210318081502150) = box36653_12_gram53_run0 :=
  box36653_12_gram53_run0_eq

private def box36653_12_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram53_run0 0 0 0 8 (75534551577465) false).map Grid.toRows)
private def box36653_12_gram53_left : Option (Grid 11) := box36653_12_gram53_leftRows.map Grid.ofRows
private theorem box36653_12_gram53_left_eq : splitChild? row36653Orientation.signs box36653_12_gram53_run0 0 0 0 8 (75534551577465) false = box36653_12_gram53_left := by decide +kernel

private def box36653_12_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram53_run0 0 0 0 8 (75534551577465) true).map Grid.toRows)
private def box36653_12_gram53_right : Option (Grid 11) := box36653_12_gram53_rightRows.map Grid.ofRows
private theorem box36653_12_gram53_right_eq : splitChild? row36653Orientation.signs box36653_12_gram53_run0 0 0 0 8 (75534551577465) true = box36653_12_gram53_right := by decide +kernel

private def box36653_12_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram53_left.bind (run row36653Orientation.signs 8 0x80a5a083a380a085a052a285a0838250))).map Grid.toRows)
private def box36653_12_gram54_run0 : Option (Grid 11) := box36653_12_gram54_run0Rows.map Grid.ofRows
private theorem box36653_12_gram54_run0_eq : (box36653_12_gram53_left.bind (run row36653Orientation.signs 8 0x80a5a083a380a085a052a285a0838250)) = box36653_12_gram54_run0 := by decide +kernel

private theorem box36653_12_gram54_run : box36653_12_gram53_left.bind (run row36653Orientation.signs 8 0x80a5a083a380a085a052a285a0838250) = box36653_12_gram54_run0 :=
  box36653_12_gram54_run0_eq

def box36653_12_gram54 : Tree 11 := .close 8 0x80a5a083a380a085a052a285a0838250
private theorem box36653_12_gram54_checked : box36653_12_gram54.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram53_left = true :=
  Tree.checkToFrom_close_eq box36653_12_gram54_run (by decide +kernel)

private def box36653_12_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram53_right.bind (run row36653Orientation.signs 1 0x8210))).map Grid.toRows)
private def box36653_12_gram55_run0 : Option (Grid 11) := box36653_12_gram55_run0Rows.map Grid.ofRows
private theorem box36653_12_gram55_run0_eq : (box36653_12_gram53_right.bind (run row36653Orientation.signs 1 0x8210)) = box36653_12_gram55_run0 := by decide +kernel

private theorem box36653_12_gram55_run : box36653_12_gram53_right.bind (run row36653Orientation.signs 1 0x8210) = box36653_12_gram55_run0 :=
  box36653_12_gram55_run0_eq

private def box36653_12_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram55_run0 0 0 5 8 (-75534551577466) false).map Grid.toRows)
private def box36653_12_gram55_left : Option (Grid 11) := box36653_12_gram55_leftRows.map Grid.ofRows
private theorem box36653_12_gram55_left_eq : splitChild? row36653Orientation.signs box36653_12_gram55_run0 0 0 5 8 (-75534551577466) false = box36653_12_gram55_left := by decide +kernel

private def box36653_12_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram55_run0 0 0 5 8 (-75534551577466) true).map Grid.toRows)
private def box36653_12_gram55_right : Option (Grid 11) := box36653_12_gram55_rightRows.map Grid.ofRows
private theorem box36653_12_gram55_right_eq : splitChild? row36653Orientation.signs box36653_12_gram55_run0 0 0 5 8 (-75534551577466) true = box36653_12_gram55_right := by decide +kernel

private def box36653_12_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram55_left.bind (run row36653Orientation.signs 6 0x63a5a685a385658253808250))).map Grid.toRows)
private def box36653_12_gram56_run0 : Option (Grid 11) := box36653_12_gram56_run0Rows.map Grid.ofRows
private theorem box36653_12_gram56_run0_eq : (box36653_12_gram55_left.bind (run row36653Orientation.signs 6 0x63a5a685a385658253808250)) = box36653_12_gram56_run0 := by decide +kernel

private theorem box36653_12_gram56_run : box36653_12_gram55_left.bind (run row36653Orientation.signs 6 0x63a5a685a385658253808250) = box36653_12_gram56_run0 :=
  box36653_12_gram56_run0_eq

def box36653_12_gram56 : Tree 11 := .close 6 0x63a5a685a385658253808250
private theorem box36653_12_gram56_checked : box36653_12_gram56.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram55_left = true :=
  Tree.checkToFrom_close_eq box36653_12_gram56_run (by decide +kernel)

private def box36653_12_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram55_right.bind (run row36653Orientation.signs 3 0x53a8a3855380))).map Grid.toRows)
private def box36653_12_gram57_run0 : Option (Grid 11) := box36653_12_gram57_run0Rows.map Grid.ofRows
private theorem box36653_12_gram57_run0_eq : (box36653_12_gram55_right.bind (run row36653Orientation.signs 3 0x53a8a3855380)) = box36653_12_gram57_run0 := by decide +kernel

private theorem box36653_12_gram57_run : box36653_12_gram55_right.bind (run row36653Orientation.signs 3 0x53a8a3855380) = box36653_12_gram57_run0 :=
  box36653_12_gram57_run0_eq

def box36653_12_gram57 : Tree 11 := .close 3 0x53a8a3855380
private theorem box36653_12_gram57_checked : box36653_12_gram57.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram55_right = true :=
  Tree.checkToFrom_close_eq box36653_12_gram57_run (by decide +kernel)

def box36653_12_gram55 : Tree 11 := .split 1 0x8210 5 8 (-75534551577466) box36653_12_gram56 box36653_12_gram57
private theorem box36653_12_gram55_checked : box36653_12_gram55.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram53_right = true :=
  Tree.checkToFrom_split_eq box36653_12_gram55_run box36653_12_gram55_left_eq box36653_12_gram55_right_eq box36653_12_gram56_checked box36653_12_gram57_checked

def box36653_12_gram53 : Tree 11 := .split 5 0x53108210318081502150 0 8 (75534551577465) box36653_12_gram54 box36653_12_gram55
private theorem box36653_12_gram53_checked : box36653_12_gram53.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram49_right = true :=
  Tree.checkToFrom_split_eq box36653_12_gram53_run box36653_12_gram53_left_eq box36653_12_gram53_right_eq box36653_12_gram54_checked box36653_12_gram55_checked

def box36653_12_gram49 : Tree 11 := .split 0 0x0 0 5 (75534551577465) box36653_12_gram50 box36653_12_gram53
private theorem box36653_12_gram49_checked : box36653_12_gram49.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram45_right = true :=
  Tree.checkToFrom_split_eq box36653_12_gram49_run box36653_12_gram49_left_eq box36653_12_gram49_right_eq box36653_12_gram50_checked box36653_12_gram53_checked

def box36653_12_gram45 : Tree 11 := .split 2 0x31202150 0 8 (50680265935300) box36653_12_gram46 box36653_12_gram49
private theorem box36653_12_gram45_checked : box36653_12_gram45.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram41_right = true :=
  Tree.checkToFrom_split_eq box36653_12_gram45_run box36653_12_gram45_left_eq box36653_12_gram45_right_eq box36653_12_gram46_checked box36653_12_gram49_checked

def box36653_12_gram41 : Tree 11 := .split 1 0x53a8 0 5 (50680265935300) box36653_12_gram42 box36653_12_gram45
private theorem box36653_12_gram41_checked : box36653_12_gram41.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram40_left = true :=
  Tree.checkToFrom_split_eq box36653_12_gram41_run box36653_12_gram41_left_eq box36653_12_gram41_right_eq box36653_12_gram42_checked box36653_12_gram45_checked

private def box36653_12_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram40_right.bind (run row36653Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box36653_12_gram58_run0 : Option (Grid 11) := box36653_12_gram58_run0Rows.map Grid.ofRows
private theorem box36653_12_gram58_run0_eq : (box36653_12_gram40_right.bind (run row36653Orientation.signs 1 0x53a8)) = box36653_12_gram58_run0 := by decide +kernel

private theorem box36653_12_gram58_run : box36653_12_gram40_right.bind (run row36653Orientation.signs 1 0x53a8) = box36653_12_gram58_run0 :=
  box36653_12_gram58_run0_eq

private def box36653_12_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram58_run0 0 0 0 5 (50680265935300) false).map Grid.toRows)
private def box36653_12_gram58_left : Option (Grid 11) := box36653_12_gram58_leftRows.map Grid.ofRows
private theorem box36653_12_gram58_left_eq : splitChild? row36653Orientation.signs box36653_12_gram58_run0 0 0 0 5 (50680265935300) false = box36653_12_gram58_left := by decide +kernel

private def box36653_12_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram58_run0 0 0 0 5 (50680265935300) true).map Grid.toRows)
private def box36653_12_gram58_right : Option (Grid 11) := box36653_12_gram58_rightRows.map Grid.ofRows
private theorem box36653_12_gram58_right_eq : splitChild? row36653Orientation.signs box36653_12_gram58_run0 0 0 0 5 (50680265935300) true = box36653_12_gram58_right := by decide +kernel

private def box36653_12_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram58_left.bind (run row36653Orientation.signs 8 0xa152a251a152a251405150212150a285a152a2518250a285a152502182502150a28550218250215050212150))).map Grid.toRows)
private def box36653_12_gram59_run0 : Option (Grid 11) := box36653_12_gram59_run0Rows.map Grid.ofRows
private theorem box36653_12_gram59_run0_eq : (box36653_12_gram58_left.bind (run row36653Orientation.signs 8 0xa152a251a152a251405150212150a285a152a2518250a285a152502182502150a28550218250215050212150)) = box36653_12_gram59_run0 := by decide +kernel

private def box36653_12_gram59_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram59_run0.bind (run row36653Orientation.signs 8 0xa152a251a152a251405150212150a285a152a2518250a285a1525021))).map Grid.toRows)
private def box36653_12_gram59_run8 : Option (Grid 11) := box36653_12_gram59_run8Rows.map Grid.ofRows
private theorem box36653_12_gram59_run8_eq : (box36653_12_gram59_run0.bind (run row36653Orientation.signs 8 0xa152a251a152a251405150212150a285a152a2518250a285a1525021)) = box36653_12_gram59_run8 := by decide +kernel

private def box36653_12_gram59_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram59_run8.bind (run row36653Orientation.signs 6 0xa152a251a152a25140515021))).map Grid.toRows)
private def box36653_12_gram59_run16 : Option (Grid 11) := box36653_12_gram59_run16Rows.map Grid.ofRows
private theorem box36653_12_gram59_run16_eq : (box36653_12_gram59_run8.bind (run row36653Orientation.signs 6 0xa152a251a152a25140515021)) = box36653_12_gram59_run16 := by decide +kernel

private theorem box36653_12_gram59_run : box36653_12_gram58_left.bind (run row36653Orientation.signs 22 0xa152a251a152a251405150212150a285a152a2518250a285a152502182502150a28550218250215050212150) = box36653_12_gram59_run16 :=
  run_from_eq row36653Orientation.signs 8 14 0xa152a251a152a251405150212150a285a152a2518250a285a152502182502150a28550218250215050212150 box36653_12_gram59_run0_eq (run_from_eq row36653Orientation.signs 8 6 0xa152a251a152a251405150212150a285a152a2518250a285a1525021 box36653_12_gram59_run8_eq (box36653_12_gram59_run16_eq))

private def box36653_12_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram59_run16 0 0 0 8 (50680265935300) false).map Grid.toRows)
private def box36653_12_gram59_left : Option (Grid 11) := box36653_12_gram59_leftRows.map Grid.ofRows
private theorem box36653_12_gram59_left_eq : splitChild? row36653Orientation.signs box36653_12_gram59_run16 0 0 0 8 (50680265935300) false = box36653_12_gram59_left := by decide +kernel

private def box36653_12_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram59_run16 0 0 0 8 (50680265935300) true).map Grid.toRows)
private def box36653_12_gram59_right : Option (Grid 11) := box36653_12_gram59_rightRows.map Grid.ofRows
private theorem box36653_12_gram59_right_eq : splitChild? row36653Orientation.signs box36653_12_gram59_run16 0 0 0 8 (50680265935300) true = box36653_12_gram59_right := by decide +kernel

private def box36653_12_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram59_left.bind (run row36653Orientation.signs 3 0x856265808250))).map Grid.toRows)
private def box36653_12_gram60_run0 : Option (Grid 11) := box36653_12_gram60_run0Rows.map Grid.ofRows
private theorem box36653_12_gram60_run0_eq : (box36653_12_gram59_left.bind (run row36653Orientation.signs 3 0x856265808250)) = box36653_12_gram60_run0 := by decide +kernel

private theorem box36653_12_gram60_run : box36653_12_gram59_left.bind (run row36653Orientation.signs 3 0x856265808250) = box36653_12_gram60_run0 :=
  box36653_12_gram60_run0_eq

def box36653_12_gram60 : Tree 11 := .close 3 0x856265808250
private theorem box36653_12_gram60_checked : box36653_12_gram60.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram59_left = true :=
  Tree.checkToFrom_close_eq box36653_12_gram60_run (by decide +kernel)

private def box36653_12_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram59_right.bind (run row36653Orientation.signs 8 0xa04343a24382a042a25142514051548082503250a15053203210a0548054a083a15254a14081a251a0515480318081503120))).map Grid.toRows)
private def box36653_12_gram61_run0 : Option (Grid 11) := box36653_12_gram61_run0Rows.map Grid.ofRows
private theorem box36653_12_gram61_run0_eq : (box36653_12_gram59_right.bind (run row36653Orientation.signs 8 0xa04343a24382a042a25142514051548082503250a15053203210a0548054a083a15254a14081a251a0515480318081503120)) = box36653_12_gram61_run0 := by decide +kernel

private def box36653_12_gram61_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram61_run0.bind (run row36653Orientation.signs 8 0xa04343a24382a042a25142514051548082503250a15053203210a0548054a083a152))).map Grid.toRows)
private def box36653_12_gram61_run8 : Option (Grid 11) := box36653_12_gram61_run8Rows.map Grid.ofRows
private theorem box36653_12_gram61_run8_eq : (box36653_12_gram61_run0.bind (run row36653Orientation.signs 8 0xa04343a24382a042a25142514051548082503250a15053203210a0548054a083a152)) = box36653_12_gram61_run8 := by decide +kernel

private def box36653_12_gram61_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram61_run8.bind (run row36653Orientation.signs 8 0xa04343a24382a042a2514251405154808250))).map Grid.toRows)
private def box36653_12_gram61_run16 : Option (Grid 11) := box36653_12_gram61_run16Rows.map Grid.ofRows
private theorem box36653_12_gram61_run16_eq : (box36653_12_gram61_run8.bind (run row36653Orientation.signs 8 0xa04343a24382a042a2514251405154808250)) = box36653_12_gram61_run16 := by decide +kernel

private def box36653_12_gram61_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram61_run16.bind (run row36653Orientation.signs 1 0xa043))).map Grid.toRows)
private def box36653_12_gram61_run24 : Option (Grid 11) := box36653_12_gram61_run24Rows.map Grid.ofRows
private theorem box36653_12_gram61_run24_eq : (box36653_12_gram61_run16.bind (run row36653Orientation.signs 1 0xa043)) = box36653_12_gram61_run24 := by decide +kernel

private theorem box36653_12_gram61_run : box36653_12_gram59_right.bind (run row36653Orientation.signs 25 0xa04343a24382a042a25142514051548082503250a15053203210a0548054a083a15254a14081a251a0515480318081503120) = box36653_12_gram61_run24 :=
  run_from_eq row36653Orientation.signs 8 17 0xa04343a24382a042a25142514051548082503250a15053203210a0548054a083a15254a14081a251a0515480318081503120 box36653_12_gram61_run0_eq (run_from_eq row36653Orientation.signs 8 9 0xa04343a24382a042a25142514051548082503250a15053203210a0548054a083a152 box36653_12_gram61_run8_eq (run_from_eq row36653Orientation.signs 8 1 0xa04343a24382a042a2514251405154808250 box36653_12_gram61_run16_eq (box36653_12_gram61_run24_eq)))

def box36653_12_gram61 : Tree 11 := .close 25 0xa04343a24382a042a25142514051548082503250a15053203210a0548054a083a15254a14081a251a0515480318081503120
private theorem box36653_12_gram61_checked : box36653_12_gram61.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram59_right = true :=
  Tree.checkToFrom_close_eq box36653_12_gram61_run (by decide +kernel)

def box36653_12_gram59 : Tree 11 := .split 22 0xa152a251a152a251405150212150a285a152a2518250a285a152502182502150a28550218250215050212150 0 8 (50680265935300) box36653_12_gram60 box36653_12_gram61
private theorem box36653_12_gram59_checked : box36653_12_gram59.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram58_left = true :=
  Tree.checkToFrom_split_eq box36653_12_gram59_run box36653_12_gram59_left_eq box36653_12_gram59_right_eq box36653_12_gram60_checked box36653_12_gram61_checked

private def box36653_12_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram58_right.bind (run row36653Orientation.signs 3 0x312040512150))).map Grid.toRows)
private def box36653_12_gram62_run0 : Option (Grid 11) := box36653_12_gram62_run0Rows.map Grid.ofRows
private theorem box36653_12_gram62_run0_eq : (box36653_12_gram58_right.bind (run row36653Orientation.signs 3 0x312040512150)) = box36653_12_gram62_run0 := by decide +kernel

private theorem box36653_12_gram62_run : box36653_12_gram58_right.bind (run row36653Orientation.signs 3 0x312040512150) = box36653_12_gram62_run0 :=
  box36653_12_gram62_run0_eq

private def box36653_12_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram62_run0 0 0 0 8 (50680265935300) false).map Grid.toRows)
private def box36653_12_gram62_left : Option (Grid 11) := box36653_12_gram62_leftRows.map Grid.ofRows
private theorem box36653_12_gram62_left_eq : splitChild? row36653Orientation.signs box36653_12_gram62_run0 0 0 0 8 (50680265935300) false = box36653_12_gram62_left := by decide +kernel

private def box36653_12_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram62_run0 0 0 0 8 (50680265935300) true).map Grid.toRows)
private def box36653_12_gram62_right : Option (Grid 11) := box36653_12_gram62_rightRows.map Grid.ofRows
private theorem box36653_12_gram62_right_eq : splitChild? row36653Orientation.signs box36653_12_gram62_run0 0 0 0 8 (50680265935300) true = box36653_12_gram62_right := by decide +kernel

private def box36653_12_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram62_left.bind (run row36653Orientation.signs 8 0x865465806480548064508540652060854085508440515480653240515480532032104081318081508130))).map Grid.toRows)
private def box36653_12_gram63_run0 : Option (Grid 11) := box36653_12_gram63_run0Rows.map Grid.ofRows
private theorem box36653_12_gram63_run0_eq : (box36653_12_gram62_left.bind (run row36653Orientation.signs 8 0x865465806480548064508540652060854085508440515480653240515480532032104081318081508130)) = box36653_12_gram63_run0 := by decide +kernel

private def box36653_12_gram63_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram63_run0.bind (run row36653Orientation.signs 8 0x8654658064805480645085406520608540855084405154806532))).map Grid.toRows)
private def box36653_12_gram63_run8 : Option (Grid 11) := box36653_12_gram63_run8Rows.map Grid.ofRows
private theorem box36653_12_gram63_run8_eq : (box36653_12_gram63_run0.bind (run row36653Orientation.signs 8 0x8654658064805480645085406520608540855084405154806532)) = box36653_12_gram63_run8 := by decide +kernel

private def box36653_12_gram63_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram63_run8.bind (run row36653Orientation.signs 5 0x86546580648054806450))).map Grid.toRows)
private def box36653_12_gram63_run16 : Option (Grid 11) := box36653_12_gram63_run16Rows.map Grid.ofRows
private theorem box36653_12_gram63_run16_eq : (box36653_12_gram63_run8.bind (run row36653Orientation.signs 5 0x86546580648054806450)) = box36653_12_gram63_run16 := by decide +kernel

private theorem box36653_12_gram63_run : box36653_12_gram62_left.bind (run row36653Orientation.signs 21 0x865465806480548064508540652060854085508440515480653240515480532032104081318081508130) = box36653_12_gram63_run16 :=
  run_from_eq row36653Orientation.signs 8 13 0x865465806480548064508540652060854085508440515480653240515480532032104081318081508130 box36653_12_gram63_run0_eq (run_from_eq row36653Orientation.signs 8 5 0x8654658064805480645085406520608540855084405154806532 box36653_12_gram63_run8_eq (box36653_12_gram63_run16_eq))

def box36653_12_gram63 : Tree 11 := .close 21 0x865465806480548064508540652060854085508440515480653240515480532032104081318081508130
private theorem box36653_12_gram63_checked : box36653_12_gram63.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram62_left = true :=
  Tree.checkToFrom_close_eq box36653_12_gram63_run (by decide +kernel)

private def box36653_12_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram62_right.bind (run row36653Orientation.signs 8 0x30a880a4a05454a1a451405154a0a450a15040a550a4a054a08354a1a450a150a34040a550a4a054a08354a1a3404085a154a05454a1405154804380a154a08340515480a385a0524051548053805310a28540515480318082508150))).map Grid.toRows)
private def box36653_12_gram64_run0 : Option (Grid 11) := box36653_12_gram64_run0Rows.map Grid.ofRows
private theorem box36653_12_gram64_run0_eq : (box36653_12_gram62_right.bind (run row36653Orientation.signs 8 0x30a880a4a05454a1a451405154a0a450a15040a550a4a054a08354a1a450a150a34040a550a4a054a08354a1a3404085a154a05454a1405154804380a154a08340515480a385a0524051548053805310a28540515480318082508150)) = box36653_12_gram64_run0 := by decide +kernel

private def box36653_12_gram64_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram64_run0.bind (run row36653Orientation.signs 8 0x30a880a4a05454a1a451405154a0a450a15040a550a4a054a08354a1a450a150a34040a550a4a054a08354a1a3404085a154a05454a1405154804380a154a08340515480a385a05240515480))).map Grid.toRows)
private def box36653_12_gram64_run8 : Option (Grid 11) := box36653_12_gram64_run8Rows.map Grid.ofRows
private theorem box36653_12_gram64_run8_eq : (box36653_12_gram64_run0.bind (run row36653Orientation.signs 8 0x30a880a4a05454a1a451405154a0a450a15040a550a4a054a08354a1a450a150a34040a550a4a054a08354a1a3404085a154a05454a1405154804380a154a08340515480a385a05240515480)) = box36653_12_gram64_run8 := by decide +kernel

private def box36653_12_gram64_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram64_run8.bind (run row36653Orientation.signs 8 0x30a880a4a05454a1a451405154a0a450a15040a550a4a054a08354a1a450a150a34040a550a4a054a08354a1a3404085a154a05454a1405154804380))).map Grid.toRows)
private def box36653_12_gram64_run16 : Option (Grid 11) := box36653_12_gram64_run16Rows.map Grid.ofRows
private theorem box36653_12_gram64_run16_eq : (box36653_12_gram64_run8.bind (run row36653Orientation.signs 8 0x30a880a4a05454a1a451405154a0a450a15040a550a4a054a08354a1a450a150a34040a550a4a054a08354a1a3404085a154a05454a1405154804380)) = box36653_12_gram64_run16 := by decide +kernel

private def box36653_12_gram64_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram64_run16.bind (run row36653Orientation.signs 8 0x30a880a4a05454a1a451405154a0a450a15040a550a4a054a08354a1a450a150a34040a550a4a054a08354a1))).map Grid.toRows)
private def box36653_12_gram64_run24 : Option (Grid 11) := box36653_12_gram64_run24Rows.map Grid.ofRows
private theorem box36653_12_gram64_run24_eq : (box36653_12_gram64_run16.bind (run row36653Orientation.signs 8 0x30a880a4a05454a1a451405154a0a450a15040a550a4a054a08354a1a450a150a34040a550a4a054a08354a1)) = box36653_12_gram64_run24 := by decide +kernel

private def box36653_12_gram64_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram64_run24.bind (run row36653Orientation.signs 8 0x30a880a4a05454a1a451405154a0a450a15040a550a4a054a08354a1))).map Grid.toRows)
private def box36653_12_gram64_run32 : Option (Grid 11) := box36653_12_gram64_run32Rows.map Grid.ofRows
private theorem box36653_12_gram64_run32_eq : (box36653_12_gram64_run24.bind (run row36653Orientation.signs 8 0x30a880a4a05454a1a451405154a0a450a15040a550a4a054a08354a1)) = box36653_12_gram64_run32 := by decide +kernel

private def box36653_12_gram64_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram64_run32.bind (run row36653Orientation.signs 6 0x30a880a4a05454a1a4514051))).map Grid.toRows)
private def box36653_12_gram64_run40 : Option (Grid 11) := box36653_12_gram64_run40Rows.map Grid.ofRows
private theorem box36653_12_gram64_run40_eq : (box36653_12_gram64_run32.bind (run row36653Orientation.signs 6 0x30a880a4a05454a1a4514051)) = box36653_12_gram64_run40 := by decide +kernel

private theorem box36653_12_gram64_run : box36653_12_gram62_right.bind (run row36653Orientation.signs 46 0x30a880a4a05454a1a451405154a0a450a15040a550a4a054a08354a1a450a150a34040a550a4a054a08354a1a3404085a154a05454a1405154804380a154a08340515480a385a0524051548053805310a28540515480318082508150) = box36653_12_gram64_run40 :=
  run_from_eq row36653Orientation.signs 8 38 0x30a880a4a05454a1a451405154a0a450a15040a550a4a054a08354a1a450a150a34040a550a4a054a08354a1a3404085a154a05454a1405154804380a154a08340515480a385a0524051548053805310a28540515480318082508150 box36653_12_gram64_run0_eq (run_from_eq row36653Orientation.signs 8 30 0x30a880a4a05454a1a451405154a0a450a15040a550a4a054a08354a1a450a150a34040a550a4a054a08354a1a3404085a154a05454a1405154804380a154a08340515480a385a05240515480 box36653_12_gram64_run8_eq (run_from_eq row36653Orientation.signs 8 22 0x30a880a4a05454a1a451405154a0a450a15040a550a4a054a08354a1a450a150a34040a550a4a054a08354a1a3404085a154a05454a1405154804380 box36653_12_gram64_run16_eq (run_from_eq row36653Orientation.signs 8 14 0x30a880a4a05454a1a451405154a0a450a15040a550a4a054a08354a1a450a150a34040a550a4a054a08354a1 box36653_12_gram64_run24_eq (run_from_eq row36653Orientation.signs 8 6 0x30a880a4a05454a1a451405154a0a450a15040a550a4a054a08354a1 box36653_12_gram64_run32_eq (box36653_12_gram64_run40_eq)))))

def box36653_12_gram64 : Tree 11 := .close 46 0x30a880a4a05454a1a451405154a0a450a15040a550a4a054a08354a1a450a150a34040a550a4a054a08354a1a3404085a154a05454a1405154804380a154a08340515480a385a0524051548053805310a28540515480318082508150
private theorem box36653_12_gram64_checked : box36653_12_gram64.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram62_right = true :=
  Tree.checkToFrom_close_eq box36653_12_gram64_run (by decide +kernel)

def box36653_12_gram62 : Tree 11 := .split 3 0x312040512150 0 8 (50680265935300) box36653_12_gram63 box36653_12_gram64
private theorem box36653_12_gram62_checked : box36653_12_gram62.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram58_right = true :=
  Tree.checkToFrom_split_eq box36653_12_gram62_run box36653_12_gram62_left_eq box36653_12_gram62_right_eq box36653_12_gram63_checked box36653_12_gram64_checked

def box36653_12_gram58 : Tree 11 := .split 1 0x53a8 0 5 (50680265935300) box36653_12_gram59 box36653_12_gram62
private theorem box36653_12_gram58_checked : box36653_12_gram58.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram40_right = true :=
  Tree.checkToFrom_split_eq box36653_12_gram58_run box36653_12_gram58_left_eq box36653_12_gram58_right_eq box36653_12_gram59_checked box36653_12_gram62_checked

def box36653_12_gram40 : Tree 11 := .split 0 0x0 5 8 (-50680265935301) box36653_12_gram41 box36653_12_gram58
private theorem box36653_12_gram40_checked : box36653_12_gram40.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram2_right = true :=
  Tree.checkToFrom_split_eq box36653_12_gram40_run box36653_12_gram40_left_eq box36653_12_gram40_right_eq box36653_12_gram41_checked box36653_12_gram58_checked

def box36653_12_gram2 : Tree 11 := .split 0 0x0 5 8 (-100388837219631) box36653_12_gram3 box36653_12_gram40
theorem box36653_12_gram2_checked : box36653_12_gram2.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram1_left = true :=
  Tree.checkToFrom_split_eq box36653_12_gram2_run box36653_12_gram2_left_eq box36653_12_gram2_right_eq box36653_12_gram3_checked box36653_12_gram40_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
