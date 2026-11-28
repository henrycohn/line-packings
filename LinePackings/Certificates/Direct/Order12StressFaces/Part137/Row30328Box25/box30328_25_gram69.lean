module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box25.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box25.Bounds

/-! # Gram checks for row 30328 on coherence interval 25

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_25_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram13_right.bind (run row30328Orientation.signs 3 0x65a7a1b5ba75))).map Grid.toRows)
private def box30328_25_gram69_run0 : Option (Grid 12) := box30328_25_gram69_run0Rows.map Grid.ofRows
private theorem box30328_25_gram69_run0_eq : (box30328_25_gram13_right.bind (run row30328Orientation.signs 3 0x65a7a1b5ba75)) = box30328_25_gram69_run0 := by decide +kernel

private theorem box30328_25_gram69_run : box30328_25_gram13_right.bind (run row30328Orientation.signs 3 0x65a7a1b5ba75) = box30328_25_gram69_run0 :=
  box30328_25_gram69_run0_eq

private def box30328_25_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram69_run0 0 0 0 5 (95180821442663) false).map Grid.toRows)
private def box30328_25_gram69_left : Option (Grid 12) := box30328_25_gram69_leftRows.map Grid.ofRows
private theorem box30328_25_gram69_left_eq : splitChild? row30328Orientation.signs box30328_25_gram69_run0 0 0 0 5 (95180821442663) false = box30328_25_gram69_left := by decide +kernel

private def box30328_25_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram69_run0 0 0 0 5 (95180821442663) true).map Grid.toRows)
private def box30328_25_gram69_right : Option (Grid 12) := box30328_25_gram69_rightRows.map Grid.ofRows
private theorem box30328_25_gram69_right_eq : splitChild? row30328Orientation.signs box30328_25_gram69_run0 0 0 0 5 (95180821442663) true = box30328_25_gram69_right := by decide +kernel

private def box30328_25_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram69_left.bind (run row30328Orientation.signs 3 0xa052b0512150))).map Grid.toRows)
private def box30328_25_gram70_run0 : Option (Grid 12) := box30328_25_gram70_run0Rows.map Grid.ofRows
private theorem box30328_25_gram70_run0_eq : (box30328_25_gram69_left.bind (run row30328Orientation.signs 3 0xa052b0512150)) = box30328_25_gram70_run0 := by decide +kernel

private theorem box30328_25_gram70_run : box30328_25_gram69_left.bind (run row30328Orientation.signs 3 0xa052b0512150) = box30328_25_gram70_run0 :=
  box30328_25_gram70_run0_eq

private def box30328_25_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram70_run0 0 0 0 7 (95180821442663) false).map Grid.toRows)
private def box30328_25_gram70_left : Option (Grid 12) := box30328_25_gram70_leftRows.map Grid.ofRows
private theorem box30328_25_gram70_left_eq : splitChild? row30328Orientation.signs box30328_25_gram70_run0 0 0 0 7 (95180821442663) false = box30328_25_gram70_left := by decide +kernel

private def box30328_25_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram70_run0 0 0 0 7 (95180821442663) true).map Grid.toRows)
private def box30328_25_gram70_right : Option (Grid 12) := box30328_25_gram70_rightRows.map Grid.ofRows
private theorem box30328_25_gram70_right_eq : splitChild? row30328Orientation.signs box30328_25_gram70_run0 0 0 0 7 (95180821442663) true = box30328_25_gram70_right := by decide +kernel

private def box30328_25_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram70_left.bind (run row30328Orientation.signs 11 0x607272a0a120a0b7a07272a072b5a072b210b0a77250))).map Grid.toRows)
private def box30328_25_gram71_run0 : Option (Grid 12) := box30328_25_gram71_run0Rows.map Grid.ofRows
private theorem box30328_25_gram71_run0_eq : (box30328_25_gram70_left.bind (run row30328Orientation.signs 11 0x607272a0a120a0b7a07272a072b5a072b210b0a77250)) = box30328_25_gram71_run0 := by decide +kernel

private theorem box30328_25_gram71_run : box30328_25_gram70_left.bind (run row30328Orientation.signs 11 0x607272a0a120a0b7a07272a072b5a072b210b0a77250) = box30328_25_gram71_run0 :=
  box30328_25_gram71_run0_eq

private def box30328_25_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram71_run0 0 0 5 7 (-147067109458813) false).map Grid.toRows)
private def box30328_25_gram71_left : Option (Grid 12) := box30328_25_gram71_leftRows.map Grid.ofRows
private theorem box30328_25_gram71_left_eq : splitChild? row30328Orientation.signs box30328_25_gram71_run0 0 0 5 7 (-147067109458813) false = box30328_25_gram71_left := by decide +kernel

private def box30328_25_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram71_run0 0 0 5 7 (-147067109458813) true).map Grid.toRows)
private def box30328_25_gram71_right : Option (Grid 12) := box30328_25_gram71_rightRows.map Grid.ofRows
private theorem box30328_25_gram71_right_eq : splitChild? row30328Orientation.signs box30328_25_gram71_run0 0 0 5 7 (-147067109458813) true = box30328_25_gram71_right := by decide +kernel

private def box30328_25_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram71_left.bind (run row30328Orientation.signs 12 0x217072502150712050b7b0a772b5a0b5b2a571a5b0a5ba75))).map Grid.toRows)
private def box30328_25_gram72_run0 : Option (Grid 12) := box30328_25_gram72_run0Rows.map Grid.ofRows
private theorem box30328_25_gram72_run0_eq : (box30328_25_gram71_left.bind (run row30328Orientation.signs 12 0x217072502150712050b7b0a772b5a0b5b2a571a5b0a5ba75)) = box30328_25_gram72_run0 := by decide +kernel

private theorem box30328_25_gram72_run : box30328_25_gram71_left.bind (run row30328Orientation.signs 12 0x217072502150712050b7b0a772b5a0b5b2a571a5b0a5ba75) = box30328_25_gram72_run0 :=
  box30328_25_gram72_run0_eq

def box30328_25_gram72 : Tree 12 := .close 12 0x217072502150712050b7b0a772b5a0b5b2a571a5b0a5ba75
private theorem box30328_25_gram72_checked : box30328_25_gram72.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram71_left = true :=
  Tree.checkToFrom_close_eq box30328_25_gram72_run (by decide +kernel)

private def box30328_25_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram71_right.bind (run row30328Orientation.signs 3 0x607560526570))).map Grid.toRows)
private def box30328_25_gram73_run0 : Option (Grid 12) := box30328_25_gram73_run0Rows.map Grid.ofRows
private theorem box30328_25_gram73_run0_eq : (box30328_25_gram71_right.bind (run row30328Orientation.signs 3 0x607560526570)) = box30328_25_gram73_run0 := by decide +kernel

private theorem box30328_25_gram73_run : box30328_25_gram71_right.bind (run row30328Orientation.signs 3 0x607560526570) = box30328_25_gram73_run0 :=
  box30328_25_gram73_run0_eq

def box30328_25_gram73 : Tree 12 := .close 3 0x607560526570
private theorem box30328_25_gram73_checked : box30328_25_gram73.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram71_right = true :=
  Tree.checkToFrom_close_eq box30328_25_gram73_run (by decide +kernel)

def box30328_25_gram71 : Tree 12 := .split 11 0x607272a0a120a0b7a07272a072b5a072b210b0a77250 5 7 (-147067109458813) box30328_25_gram72 box30328_25_gram73
private theorem box30328_25_gram71_checked : box30328_25_gram71.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram70_left = true :=
  Tree.checkToFrom_split_eq box30328_25_gram71_run box30328_25_gram71_left_eq box30328_25_gram71_right_eq box30328_25_gram72_checked box30328_25_gram73_checked

private def box30328_25_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram70_right.bind (run row30328Orientation.signs 2 0x72507230))).map Grid.toRows)
private def box30328_25_gram74_run0 : Option (Grid 12) := box30328_25_gram74_run0Rows.map Grid.ofRows
private theorem box30328_25_gram74_run0_eq : (box30328_25_gram70_right.bind (run row30328Orientation.signs 2 0x72507230)) = box30328_25_gram74_run0 := by decide +kernel

private theorem box30328_25_gram74_run : box30328_25_gram70_right.bind (run row30328Orientation.signs 2 0x72507230) = box30328_25_gram74_run0 :=
  box30328_25_gram74_run0_eq

private def box30328_25_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram74_run0 0 0 5 7 (-147067109458813) false).map Grid.toRows)
private def box30328_25_gram74_left : Option (Grid 12) := box30328_25_gram74_leftRows.map Grid.ofRows
private theorem box30328_25_gram74_left_eq : splitChild? row30328Orientation.signs box30328_25_gram74_run0 0 0 5 7 (-147067109458813) false = box30328_25_gram74_left := by decide +kernel

private def box30328_25_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram74_run0 0 0 5 7 (-147067109458813) true).map Grid.toRows)
private def box30328_25_gram74_right : Option (Grid 12) := box30328_25_gram74_rightRows.map Grid.ofRows
private theorem box30328_25_gram74_right_eq : splitChild? row30328Orientation.signs box30328_25_gram74_run0 0 0 5 7 (-147067109458813) true = box30328_25_gram74_right := by decide +kernel

private def box30328_25_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram74_left.bind (run row30328Orientation.signs 22 0x70a5a075a072a051a1b772b57120b2a7721071a5a1b7712072a0a0b7b0a771a5b052a051a1b5b2a5ba75a072))).map Grid.toRows)
private def box30328_25_gram75_run0 : Option (Grid 12) := box30328_25_gram75_run0Rows.map Grid.ofRows
private theorem box30328_25_gram75_run0_eq : (box30328_25_gram74_left.bind (run row30328Orientation.signs 22 0x70a5a075a072a051a1b772b57120b2a7721071a5a1b7712072a0a0b7b0a771a5b052a051a1b5b2a5ba75a072)) = box30328_25_gram75_run0 := by decide +kernel

private theorem box30328_25_gram75_run : box30328_25_gram74_left.bind (run row30328Orientation.signs 22 0x70a5a075a072a051a1b772b57120b2a7721071a5a1b7712072a0a0b7b0a771a5b052a051a1b5b2a5ba75a072) = box30328_25_gram75_run0 :=
  box30328_25_gram75_run0_eq

def box30328_25_gram75 : Tree 12 := .close 22 0x70a5a075a072a051a1b772b57120b2a7721071a5a1b7712072a0a0b7b0a771a5b052a051a1b5b2a5ba75a072
private theorem box30328_25_gram75_checked : box30328_25_gram75.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram74_left = true :=
  Tree.checkToFrom_close_eq box30328_25_gram75_run (by decide +kernel)

private def box30328_25_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram74_right.bind (run row30328Orientation.signs 8 0x50b7b0a7a0b5b0a5a0b7b0a7ba75a072))).map Grid.toRows)
private def box30328_25_gram76_run0 : Option (Grid 12) := box30328_25_gram76_run0Rows.map Grid.ofRows
private theorem box30328_25_gram76_run0_eq : (box30328_25_gram74_right.bind (run row30328Orientation.signs 8 0x50b7b0a7a0b5b0a5a0b7b0a7ba75a072)) = box30328_25_gram76_run0 := by decide +kernel

private theorem box30328_25_gram76_run : box30328_25_gram74_right.bind (run row30328Orientation.signs 8 0x50b7b0a7a0b5b0a5a0b7b0a7ba75a072) = box30328_25_gram76_run0 :=
  box30328_25_gram76_run0_eq

def box30328_25_gram76 : Tree 12 := .close 8 0x50b7b0a7a0b5b0a5a0b7b0a7ba75a072
private theorem box30328_25_gram76_checked : box30328_25_gram76.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram74_right = true :=
  Tree.checkToFrom_close_eq box30328_25_gram76_run (by decide +kernel)

def box30328_25_gram74 : Tree 12 := .split 2 0x72507230 5 7 (-147067109458813) box30328_25_gram75 box30328_25_gram76
private theorem box30328_25_gram74_checked : box30328_25_gram74.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram70_right = true :=
  Tree.checkToFrom_split_eq box30328_25_gram74_run box30328_25_gram74_left_eq box30328_25_gram74_right_eq box30328_25_gram75_checked box30328_25_gram76_checked

def box30328_25_gram70 : Tree 12 := .split 3 0xa052b0512150 0 7 (95180821442663) box30328_25_gram71 box30328_25_gram74
private theorem box30328_25_gram70_checked : box30328_25_gram70.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram69_left = true :=
  Tree.checkToFrom_split_eq box30328_25_gram70_run box30328_25_gram70_left_eq box30328_25_gram70_right_eq box30328_25_gram71_checked box30328_25_gram74_checked

private def box30328_25_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram69_right.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_25_gram77_run0 : Option (Grid 12) := box30328_25_gram77_run0Rows.map Grid.ofRows
private theorem box30328_25_gram77_run0_eq : (box30328_25_gram69_right.bind (run row30328Orientation.signs 1 0x2150)) = box30328_25_gram77_run0 := by decide +kernel

private theorem box30328_25_gram77_run : box30328_25_gram69_right.bind (run row30328Orientation.signs 1 0x2150) = box30328_25_gram77_run0 :=
  box30328_25_gram77_run0_eq

private def box30328_25_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram77_run0 0 0 0 7 (95180821442663) false).map Grid.toRows)
private def box30328_25_gram77_left : Option (Grid 12) := box30328_25_gram77_leftRows.map Grid.ofRows
private theorem box30328_25_gram77_left_eq : splitChild? row30328Orientation.signs box30328_25_gram77_run0 0 0 0 7 (95180821442663) false = box30328_25_gram77_left := by decide +kernel

private def box30328_25_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram77_run0 0 0 0 7 (95180821442663) true).map Grid.toRows)
private def box30328_25_gram77_right : Option (Grid 12) := box30328_25_gram77_rightRows.map Grid.ofRows
private theorem box30328_25_gram77_right_eq : splitChild? row30328Orientation.signs box30328_25_gram77_run0 0 0 0 7 (95180821442663) true = box30328_25_gram77_right := by decide +kernel

private def box30328_25_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram77_left.bind (run row30328Orientation.signs 2 0x71207250))).map Grid.toRows)
private def box30328_25_gram78_run0 : Option (Grid 12) := box30328_25_gram78_run0Rows.map Grid.ofRows
private theorem box30328_25_gram78_run0_eq : (box30328_25_gram77_left.bind (run row30328Orientation.signs 2 0x71207250)) = box30328_25_gram78_run0 := by decide +kernel

private theorem box30328_25_gram78_run : box30328_25_gram77_left.bind (run row30328Orientation.signs 2 0x71207250) = box30328_25_gram78_run0 :=
  box30328_25_gram78_run0_eq

private def box30328_25_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram78_run0 0 0 5 7 (-147067109458813) false).map Grid.toRows)
private def box30328_25_gram78_left : Option (Grid 12) := box30328_25_gram78_leftRows.map Grid.ofRows
private theorem box30328_25_gram78_left_eq : splitChild? row30328Orientation.signs box30328_25_gram78_run0 0 0 5 7 (-147067109458813) false = box30328_25_gram78_left := by decide +kernel

private def box30328_25_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram78_run0 0 0 5 7 (-147067109458813) true).map Grid.toRows)
private def box30328_25_gram78_right : Option (Grid 12) := box30328_25_gram78_rightRows.map Grid.ofRows
private theorem box30328_25_gram78_right_eq : splitChild? row30328Orientation.signs box30328_25_gram78_run0 0 0 5 7 (-147067109458813) true = box30328_25_gram78_right := by decide +kernel

private def box30328_25_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram78_left.bind (run row30328Orientation.signs 12 0x70a5a075a051a1b7a0b7a072b052712072b5b2a571a5ba75))).map Grid.toRows)
private def box30328_25_gram79_run0 : Option (Grid 12) := box30328_25_gram79_run0Rows.map Grid.ofRows
private theorem box30328_25_gram79_run0_eq : (box30328_25_gram78_left.bind (run row30328Orientation.signs 12 0x70a5a075a051a1b7a0b7a072b052712072b5b2a571a5ba75)) = box30328_25_gram79_run0 := by decide +kernel

private theorem box30328_25_gram79_run : box30328_25_gram78_left.bind (run row30328Orientation.signs 12 0x70a5a075a051a1b7a0b7a072b052712072b5b2a571a5ba75) = box30328_25_gram79_run0 :=
  box30328_25_gram79_run0_eq

def box30328_25_gram79 : Tree 12 := .close 12 0x70a5a075a051a1b7a0b7a072b052712072b5b2a571a5ba75
private theorem box30328_25_gram79_checked : box30328_25_gram79.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram78_left = true :=
  Tree.checkToFrom_close_eq box30328_25_gram79_run (by decide +kernel)

private def box30328_25_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram78_right.bind (run row30328Orientation.signs 11 0xa075a0727251a05171507120a1b772b5b2a571a5ba75))).map Grid.toRows)
private def box30328_25_gram80_run0 : Option (Grid 12) := box30328_25_gram80_run0Rows.map Grid.ofRows
private theorem box30328_25_gram80_run0_eq : (box30328_25_gram78_right.bind (run row30328Orientation.signs 11 0xa075a0727251a05171507120a1b772b5b2a571a5ba75)) = box30328_25_gram80_run0 := by decide +kernel

private theorem box30328_25_gram80_run : box30328_25_gram78_right.bind (run row30328Orientation.signs 11 0xa075a0727251a05171507120a1b772b5b2a571a5ba75) = box30328_25_gram80_run0 :=
  box30328_25_gram80_run0_eq

def box30328_25_gram80 : Tree 12 := .close 11 0xa075a0727251a05171507120a1b772b5b2a571a5ba75
private theorem box30328_25_gram80_checked : box30328_25_gram80.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram78_right = true :=
  Tree.checkToFrom_close_eq box30328_25_gram80_run (by decide +kernel)

def box30328_25_gram78 : Tree 12 := .split 2 0x71207250 5 7 (-147067109458813) box30328_25_gram79 box30328_25_gram80
private theorem box30328_25_gram78_checked : box30328_25_gram78.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram77_left = true :=
  Tree.checkToFrom_split_eq box30328_25_gram78_run box30328_25_gram78_left_eq box30328_25_gram78_right_eq box30328_25_gram79_checked box30328_25_gram80_checked

private def box30328_25_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram77_right.bind (run row30328Orientation.signs 3 0x712072507230))).map Grid.toRows)
private def box30328_25_gram81_run0 : Option (Grid 12) := box30328_25_gram81_run0Rows.map Grid.ofRows
private theorem box30328_25_gram81_run0_eq : (box30328_25_gram77_right.bind (run row30328Orientation.signs 3 0x712072507230)) = box30328_25_gram81_run0 := by decide +kernel

private theorem box30328_25_gram81_run : box30328_25_gram77_right.bind (run row30328Orientation.signs 3 0x712072507230) = box30328_25_gram81_run0 :=
  box30328_25_gram81_run0_eq

private def box30328_25_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram81_run0 0 0 5 7 (-147067109458813) false).map Grid.toRows)
private def box30328_25_gram81_left : Option (Grid 12) := box30328_25_gram81_leftRows.map Grid.ofRows
private theorem box30328_25_gram81_left_eq : splitChild? row30328Orientation.signs box30328_25_gram81_run0 0 0 5 7 (-147067109458813) false = box30328_25_gram81_left := by decide +kernel

private def box30328_25_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram81_run0 0 0 5 7 (-147067109458813) true).map Grid.toRows)
private def box30328_25_gram81_right : Option (Grid 12) := box30328_25_gram81_rightRows.map Grid.ofRows
private theorem box30328_25_gram81_right_eq : splitChild? row30328Orientation.signs box30328_25_gram81_run0 0 0 5 7 (-147067109458813) true = box30328_25_gram81_right := by decide +kernel

private def box30328_25_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram81_left.bind (run row30328Orientation.signs 9 0x72a0a0b7a0b571a5b052a051a1b5b2a5ba75))).map Grid.toRows)
private def box30328_25_gram82_run0 : Option (Grid 12) := box30328_25_gram82_run0Rows.map Grid.ofRows
private theorem box30328_25_gram82_run0_eq : (box30328_25_gram81_left.bind (run row30328Orientation.signs 9 0x72a0a0b7a0b571a5b052a051a1b5b2a5ba75)) = box30328_25_gram82_run0 := by decide +kernel

private theorem box30328_25_gram82_run : box30328_25_gram81_left.bind (run row30328Orientation.signs 9 0x72a0a0b7a0b571a5b052a051a1b5b2a5ba75) = box30328_25_gram82_run0 :=
  box30328_25_gram82_run0_eq

private def box30328_25_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram82_run0 0 0 0 5 (106521794291261) false).map Grid.toRows)
private def box30328_25_gram82_left : Option (Grid 12) := box30328_25_gram82_leftRows.map Grid.ofRows
private theorem box30328_25_gram82_left_eq : splitChild? row30328Orientation.signs box30328_25_gram82_run0 0 0 0 5 (106521794291261) false = box30328_25_gram82_left := by decide +kernel

private def box30328_25_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram82_run0 0 0 0 5 (106521794291261) true).map Grid.toRows)
private def box30328_25_gram82_right : Option (Grid 12) := box30328_25_gram82_rightRows.map Grid.ofRows
private theorem box30328_25_gram82_right_eq : splitChild? row30328Orientation.signs box30328_25_gram82_run0 0 0 0 5 (106521794291261) true = box30328_25_gram82_right := by decide +kernel

private def box30328_25_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram82_left.bind (run row30328Orientation.signs 9 0x70b5b075b052b210b0a7a051a1b771202150))).map Grid.toRows)
private def box30328_25_gram83_run0 : Option (Grid 12) := box30328_25_gram83_run0Rows.map Grid.ofRows
private theorem box30328_25_gram83_run0_eq : (box30328_25_gram82_left.bind (run row30328Orientation.signs 9 0x70b5b075b052b210b0a7a051a1b771202150)) = box30328_25_gram83_run0 := by decide +kernel

private theorem box30328_25_gram83_run : box30328_25_gram82_left.bind (run row30328Orientation.signs 9 0x70b5b075b052b210b0a7a051a1b771202150) = box30328_25_gram83_run0 :=
  box30328_25_gram83_run0_eq

def box30328_25_gram83 : Tree 12 := .close 9 0x70b5b075b052b210b0a7a051a1b771202150
private theorem box30328_25_gram83_checked : box30328_25_gram83.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram82_left = true :=
  Tree.checkToFrom_close_eq box30328_25_gram83_run (by decide +kernel)

private def box30328_25_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram82_right.bind (run row30328Orientation.signs 32 0x20b5b075b2656583b0735073865370536372635253705320321053b731b7b3a5b1a5a1756572a372532071207210321053a772b571a5a372a1723172b2713270721072b571a5b271a12071207210a0b772b5b052b210b0a771a5a051a1b7712031202150))).map Grid.toRows)
private def box30328_25_gram84_run0 : Option (Grid 12) := box30328_25_gram84_run0Rows.map Grid.ofRows
private theorem box30328_25_gram84_run0_eq : (box30328_25_gram82_right.bind (run row30328Orientation.signs 32 0x20b5b075b2656583b0735073865370536372635253705320321053b731b7b3a5b1a5a1756572a372532071207210321053a772b571a5a372a1723172b2713270721072b571a5b271a12071207210a0b772b5b052b210b0a771a5a051a1b7712031202150)) = box30328_25_gram84_run0 := by decide +kernel

private def box30328_25_gram84_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram84_run0.bind (run row30328Orientation.signs 18 0x20b5b075b2656583b0735073865370536372635253705320321053b731b7b3a5b1a5a175))).map Grid.toRows)
private def box30328_25_gram84_run32 : Option (Grid 12) := box30328_25_gram84_run32Rows.map Grid.ofRows
private theorem box30328_25_gram84_run32_eq : (box30328_25_gram84_run0.bind (run row30328Orientation.signs 18 0x20b5b075b2656583b0735073865370536372635253705320321053b731b7b3a5b1a5a175)) = box30328_25_gram84_run32 := by decide +kernel

private theorem box30328_25_gram84_run : box30328_25_gram82_right.bind (run row30328Orientation.signs 50 0x20b5b075b2656583b0735073865370536372635253705320321053b731b7b3a5b1a5a1756572a372532071207210321053a772b571a5a372a1723172b2713270721072b571a5b271a12071207210a0b772b5b052b210b0a771a5a051a1b7712031202150) = box30328_25_gram84_run32 :=
  run_from_eq row30328Orientation.signs 32 18 0x20b5b075b2656583b0735073865370536372635253705320321053b731b7b3a5b1a5a1756572a372532071207210321053a772b571a5a372a1723172b2713270721072b571a5b271a12071207210a0b772b5b052b210b0a771a5a051a1b7712031202150 box30328_25_gram84_run0_eq (box30328_25_gram84_run32_eq)

def box30328_25_gram84 : Tree 12 := .close 50 0x20b5b075b2656583b0735073865370536372635253705320321053b731b7b3a5b1a5a1756572a372532071207210321053a772b571a5a372a1723172b2713270721072b571a5b271a12071207210a0b772b5b052b210b0a771a5a051a1b7712031202150
private theorem box30328_25_gram84_checked : box30328_25_gram84.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram82_right = true :=
  Tree.checkToFrom_close_eq box30328_25_gram84_run (by decide +kernel)

def box30328_25_gram82 : Tree 12 := .split 9 0x72a0a0b7a0b571a5b052a051a1b5b2a5ba75 0 5 (106521794291261) box30328_25_gram83 box30328_25_gram84
private theorem box30328_25_gram82_checked : box30328_25_gram82.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram81_left = true :=
  Tree.checkToFrom_split_eq box30328_25_gram82_run box30328_25_gram82_left_eq box30328_25_gram82_right_eq box30328_25_gram83_checked box30328_25_gram84_checked

private def box30328_25_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram81_right.bind (run row30328Orientation.signs 7 0x50727250721071a5a1b771a5ba75))).map Grid.toRows)
private def box30328_25_gram85_run0 : Option (Grid 12) := box30328_25_gram85_run0Rows.map Grid.ofRows
private theorem box30328_25_gram85_run0_eq : (box30328_25_gram81_right.bind (run row30328Orientation.signs 7 0x50727250721071a5a1b771a5ba75)) = box30328_25_gram85_run0 := by decide +kernel

private theorem box30328_25_gram85_run : box30328_25_gram81_right.bind (run row30328Orientation.signs 7 0x50727250721071a5a1b771a5ba75) = box30328_25_gram85_run0 :=
  box30328_25_gram85_run0_eq

def box30328_25_gram85 : Tree 12 := .close 7 0x50727250721071a5a1b771a5ba75
private theorem box30328_25_gram85_checked : box30328_25_gram85.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram81_right = true :=
  Tree.checkToFrom_close_eq box30328_25_gram85_run (by decide +kernel)

def box30328_25_gram81 : Tree 12 := .split 3 0x712072507230 5 7 (-147067109458813) box30328_25_gram82 box30328_25_gram85
private theorem box30328_25_gram81_checked : box30328_25_gram81.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram77_right = true :=
  Tree.checkToFrom_split_eq box30328_25_gram81_run box30328_25_gram81_left_eq box30328_25_gram81_right_eq box30328_25_gram82_checked box30328_25_gram85_checked

def box30328_25_gram77 : Tree 12 := .split 1 0x2150 0 7 (95180821442663) box30328_25_gram78 box30328_25_gram81
private theorem box30328_25_gram77_checked : box30328_25_gram77.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram69_right = true :=
  Tree.checkToFrom_split_eq box30328_25_gram77_run box30328_25_gram77_left_eq box30328_25_gram77_right_eq box30328_25_gram78_checked box30328_25_gram81_checked

def box30328_25_gram69 : Tree 12 := .split 3 0x65a7a1b5ba75 0 5 (95180821442663) box30328_25_gram70 box30328_25_gram77
theorem box30328_25_gram69_checked : box30328_25_gram69.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram13_right = true :=
  Tree.checkToFrom_split_eq box30328_25_gram69_run box30328_25_gram69_left_eq box30328_25_gram69_right_eq box30328_25_gram70_checked box30328_25_gram77_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
