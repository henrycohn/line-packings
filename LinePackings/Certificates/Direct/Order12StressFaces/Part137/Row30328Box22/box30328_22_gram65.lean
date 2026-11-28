module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box22.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box22.Bounds

/-! # Gram checks for row 30328 on coherence interval 22

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_22_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram11_right.bind (run row30328Orientation.signs 2 0xa1b5ba75))).map Grid.toRows)
private def box30328_22_gram65_run0 : Option (Grid 12) := box30328_22_gram65_run0Rows.map Grid.ofRows
private theorem box30328_22_gram65_run0_eq : (box30328_22_gram11_right.bind (run row30328Orientation.signs 2 0xa1b5ba75)) = box30328_22_gram65_run0 := by decide +kernel

private theorem box30328_22_gram65_run : box30328_22_gram11_right.bind (run row30328Orientation.signs 2 0xa1b5ba75) = box30328_22_gram65_run0 :=
  box30328_22_gram65_run0_eq

private def box30328_22_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram65_run0 0 0 0 5 (93948630028776) false).map Grid.toRows)
private def box30328_22_gram65_left : Option (Grid 12) := box30328_22_gram65_leftRows.map Grid.ofRows
private theorem box30328_22_gram65_left_eq : splitChild? row30328Orientation.signs box30328_22_gram65_run0 0 0 0 5 (93948630028776) false = box30328_22_gram65_left := by decide +kernel

private def box30328_22_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram65_run0 0 0 0 5 (93948630028776) true).map Grid.toRows)
private def box30328_22_gram65_right : Option (Grid 12) := box30328_22_gram65_rightRows.map Grid.ofRows
private theorem box30328_22_gram65_right_eq : splitChild? row30328Orientation.signs box30328_22_gram65_run0 0 0 0 5 (93948630028776) true = box30328_22_gram65_right := by decide +kernel

private def box30328_22_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram65_left.bind (run row30328Orientation.signs 3 0xa052b0512150))).map Grid.toRows)
private def box30328_22_gram66_run0 : Option (Grid 12) := box30328_22_gram66_run0Rows.map Grid.ofRows
private theorem box30328_22_gram66_run0_eq : (box30328_22_gram65_left.bind (run row30328Orientation.signs 3 0xa052b0512150)) = box30328_22_gram66_run0 := by decide +kernel

private theorem box30328_22_gram66_run : box30328_22_gram65_left.bind (run row30328Orientation.signs 3 0xa052b0512150) = box30328_22_gram66_run0 :=
  box30328_22_gram66_run0_eq

private def box30328_22_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram66_run0 0 0 0 7 (93948630028776) false).map Grid.toRows)
private def box30328_22_gram66_left : Option (Grid 12) := box30328_22_gram66_leftRows.map Grid.ofRows
private theorem box30328_22_gram66_left_eq : splitChild? row30328Orientation.signs box30328_22_gram66_run0 0 0 0 7 (93948630028776) false = box30328_22_gram66_left := by decide +kernel

private def box30328_22_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram66_run0 0 0 0 7 (93948630028776) true).map Grid.toRows)
private def box30328_22_gram66_right : Option (Grid 12) := box30328_22_gram66_rightRows.map Grid.ofRows
private theorem box30328_22_gram66_right_eq : splitChild? row30328Orientation.signs box30328_22_gram66_run0 0 0 0 7 (93948630028776) true = box30328_22_gram66_right := by decide +kernel

private def box30328_22_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram66_left.bind (run row30328Orientation.signs 9 0xa07575a0a0b7a0b5a072b052b210b0a77250))).map Grid.toRows)
private def box30328_22_gram67_run0 : Option (Grid 12) := box30328_22_gram67_run0Rows.map Grid.ofRows
private theorem box30328_22_gram67_run0_eq : (box30328_22_gram66_left.bind (run row30328Orientation.signs 9 0xa07575a0a0b7a0b5a072b052b210b0a77250)) = box30328_22_gram67_run0 := by decide +kernel

private theorem box30328_22_gram67_run : box30328_22_gram66_left.bind (run row30328Orientation.signs 9 0xa07575a0a0b7a0b5a072b052b210b0a77250) = box30328_22_gram67_run0 :=
  box30328_22_gram67_run0_eq

def box30328_22_gram67 : Tree 12 := .close 9 0xa07575a0a0b7a0b5a072b052b210b0a77250
private theorem box30328_22_gram67_checked : box30328_22_gram67.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram66_left = true :=
  Tree.checkToFrom_close_eq box30328_22_gram67_run (by decide +kernel)

private def box30328_22_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram66_right.bind (run row30328Orientation.signs 4 0x7120a07272507230))).map Grid.toRows)
private def box30328_22_gram68_run0 : Option (Grid 12) := box30328_22_gram68_run0Rows.map Grid.ofRows
private theorem box30328_22_gram68_run0_eq : (box30328_22_gram66_right.bind (run row30328Orientation.signs 4 0x7120a07272507230)) = box30328_22_gram68_run0 := by decide +kernel

private theorem box30328_22_gram68_run : box30328_22_gram66_right.bind (run row30328Orientation.signs 4 0x7120a07272507230) = box30328_22_gram68_run0 :=
  box30328_22_gram68_run0_eq

private def box30328_22_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram68_run0 0 0 5 7 (-145365376474197) false).map Grid.toRows)
private def box30328_22_gram68_left : Option (Grid 12) := box30328_22_gram68_leftRows.map Grid.ofRows
private theorem box30328_22_gram68_left_eq : splitChild? row30328Orientation.signs box30328_22_gram68_run0 0 0 5 7 (-145365376474197) false = box30328_22_gram68_left := by decide +kernel

private def box30328_22_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram68_run0 0 0 5 7 (-145365376474197) true).map Grid.toRows)
private def box30328_22_gram68_right : Option (Grid 12) := box30328_22_gram68_rightRows.map Grid.ofRows
private theorem box30328_22_gram68_right_eq : splitChild? row30328Orientation.signs box30328_22_gram68_run0 0 0 5 7 (-145365376474197) true = box30328_22_gram68_right := by decide +kernel

private def box30328_22_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram68_left.bind (run row30328Orientation.signs 32 0x7150712050b7b0a772b5a0b571a5b0a5a1b7a0b7b2a7b0a7a0b5b0a5a07271207210b0a771a5a05172a0a1b7a0b7b0a771a5b052a0517120a1b5b2a5ba757250))).map Grid.toRows)
private def box30328_22_gram69_run0 : Option (Grid 12) := box30328_22_gram69_run0Rows.map Grid.ofRows
private theorem box30328_22_gram69_run0_eq : (box30328_22_gram68_left.bind (run row30328Orientation.signs 32 0x7150712050b7b0a772b5a0b571a5b0a5a1b7a0b7b2a7b0a7a0b5b0a5a07271207210b0a771a5a05172a0a1b7a0b7b0a771a5b052a0517120a1b5b2a5ba757250)) = box30328_22_gram69_run0 := by decide +kernel

private theorem box30328_22_gram69_run : box30328_22_gram68_left.bind (run row30328Orientation.signs 32 0x7150712050b7b0a772b5a0b571a5b0a5a1b7a0b7b2a7b0a7a0b5b0a5a07271207210b0a771a5a05172a0a1b7a0b7b0a771a5b052a0517120a1b5b2a5ba757250) = box30328_22_gram69_run0 :=
  box30328_22_gram69_run0_eq

def box30328_22_gram69 : Tree 12 := .close 32 0x7150712050b7b0a772b5a0b571a5b0a5a1b7a0b7b2a7b0a7a0b5b0a5a07271207210b0a771a5a05172a0a1b7a0b7b0a771a5b052a0517120a1b5b2a5ba757250
private theorem box30328_22_gram69_checked : box30328_22_gram69.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram68_left = true :=
  Tree.checkToFrom_close_eq box30328_22_gram69_run (by decide +kernel)

private def box30328_22_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram68_right.bind (run row30328Orientation.signs 8 0x70a5a075a051a1b7a0b7b0a771a5ba75))).map Grid.toRows)
private def box30328_22_gram70_run0 : Option (Grid 12) := box30328_22_gram70_run0Rows.map Grid.ofRows
private theorem box30328_22_gram70_run0_eq : (box30328_22_gram68_right.bind (run row30328Orientation.signs 8 0x70a5a075a051a1b7a0b7b0a771a5ba75)) = box30328_22_gram70_run0 := by decide +kernel

private theorem box30328_22_gram70_run : box30328_22_gram68_right.bind (run row30328Orientation.signs 8 0x70a5a075a051a1b7a0b7b0a771a5ba75) = box30328_22_gram70_run0 :=
  box30328_22_gram70_run0_eq

def box30328_22_gram70 : Tree 12 := .close 8 0x70a5a075a051a1b7a0b7b0a771a5ba75
private theorem box30328_22_gram70_checked : box30328_22_gram70.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram68_right = true :=
  Tree.checkToFrom_close_eq box30328_22_gram70_run (by decide +kernel)

def box30328_22_gram68 : Tree 12 := .split 4 0x7120a07272507230 5 7 (-145365376474197) box30328_22_gram69 box30328_22_gram70
private theorem box30328_22_gram68_checked : box30328_22_gram68.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram66_right = true :=
  Tree.checkToFrom_split_eq box30328_22_gram68_run box30328_22_gram68_left_eq box30328_22_gram68_right_eq box30328_22_gram69_checked box30328_22_gram70_checked

def box30328_22_gram66 : Tree 12 := .split 3 0xa052b0512150 0 7 (93948630028776) box30328_22_gram67 box30328_22_gram68
private theorem box30328_22_gram66_checked : box30328_22_gram66.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram65_left = true :=
  Tree.checkToFrom_split_eq box30328_22_gram66_run box30328_22_gram66_left_eq box30328_22_gram66_right_eq box30328_22_gram67_checked box30328_22_gram68_checked

private def box30328_22_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram65_right.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_22_gram71_run0 : Option (Grid 12) := box30328_22_gram71_run0Rows.map Grid.ofRows
private theorem box30328_22_gram71_run0_eq : (box30328_22_gram65_right.bind (run row30328Orientation.signs 1 0x2150)) = box30328_22_gram71_run0 := by decide +kernel

private theorem box30328_22_gram71_run : box30328_22_gram65_right.bind (run row30328Orientation.signs 1 0x2150) = box30328_22_gram71_run0 :=
  box30328_22_gram71_run0_eq

private def box30328_22_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram71_run0 0 0 0 7 (93948630028776) false).map Grid.toRows)
private def box30328_22_gram71_left : Option (Grid 12) := box30328_22_gram71_leftRows.map Grid.ofRows
private theorem box30328_22_gram71_left_eq : splitChild? row30328Orientation.signs box30328_22_gram71_run0 0 0 0 7 (93948630028776) false = box30328_22_gram71_left := by decide +kernel

private def box30328_22_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram71_run0 0 0 0 7 (93948630028776) true).map Grid.toRows)
private def box30328_22_gram71_right : Option (Grid 12) := box30328_22_gram71_rightRows.map Grid.ofRows
private theorem box30328_22_gram71_right_eq : splitChild? row30328Orientation.signs box30328_22_gram71_run0 0 0 0 7 (93948630028776) true = box30328_22_gram71_right := by decide +kernel

private def box30328_22_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram71_left.bind (run row30328Orientation.signs 2 0x71207250))).map Grid.toRows)
private def box30328_22_gram72_run0 : Option (Grid 12) := box30328_22_gram72_run0Rows.map Grid.ofRows
private theorem box30328_22_gram72_run0_eq : (box30328_22_gram71_left.bind (run row30328Orientation.signs 2 0x71207250)) = box30328_22_gram72_run0 := by decide +kernel

private theorem box30328_22_gram72_run : box30328_22_gram71_left.bind (run row30328Orientation.signs 2 0x71207250) = box30328_22_gram72_run0 :=
  box30328_22_gram72_run0_eq

private def box30328_22_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram72_run0 0 0 5 7 (-145365376474197) false).map Grid.toRows)
private def box30328_22_gram72_left : Option (Grid 12) := box30328_22_gram72_leftRows.map Grid.ofRows
private theorem box30328_22_gram72_left_eq : splitChild? row30328Orientation.signs box30328_22_gram72_run0 0 0 5 7 (-145365376474197) false = box30328_22_gram72_left := by decide +kernel

private def box30328_22_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram72_run0 0 0 5 7 (-145365376474197) true).map Grid.toRows)
private def box30328_22_gram72_right : Option (Grid 12) := box30328_22_gram72_rightRows.map Grid.ofRows
private theorem box30328_22_gram72_right_eq : splitChild? row30328Orientation.signs box30328_22_gram72_run0 0 0 5 7 (-145365376474197) true = box30328_22_gram72_right := by decide +kernel

private def box30328_22_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram72_left.bind (run row30328Orientation.signs 12 0x70a5a075a0727251a0517150712072b5a1b5b2a571a5ba75))).map Grid.toRows)
private def box30328_22_gram73_run0 : Option (Grid 12) := box30328_22_gram73_run0Rows.map Grid.ofRows
private theorem box30328_22_gram73_run0_eq : (box30328_22_gram72_left.bind (run row30328Orientation.signs 12 0x70a5a075a0727251a0517150712072b5a1b5b2a571a5ba75)) = box30328_22_gram73_run0 := by decide +kernel

private theorem box30328_22_gram73_run : box30328_22_gram72_left.bind (run row30328Orientation.signs 12 0x70a5a075a0727251a0517150712072b5a1b5b2a571a5ba75) = box30328_22_gram73_run0 :=
  box30328_22_gram73_run0_eq

def box30328_22_gram73 : Tree 12 := .close 12 0x70a5a075a0727251a0517150712072b5a1b5b2a571a5ba75
private theorem box30328_22_gram73_checked : box30328_22_gram73.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram72_left = true :=
  Tree.checkToFrom_close_eq box30328_22_gram73_run (by decide +kernel)

private def box30328_22_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram72_right.bind (run row30328Orientation.signs 11 0xa075a0727251a05171507120a1b772b5b2a571a5ba75))).map Grid.toRows)
private def box30328_22_gram74_run0 : Option (Grid 12) := box30328_22_gram74_run0Rows.map Grid.ofRows
private theorem box30328_22_gram74_run0_eq : (box30328_22_gram72_right.bind (run row30328Orientation.signs 11 0xa075a0727251a05171507120a1b772b5b2a571a5ba75)) = box30328_22_gram74_run0 := by decide +kernel

private theorem box30328_22_gram74_run : box30328_22_gram72_right.bind (run row30328Orientation.signs 11 0xa075a0727251a05171507120a1b772b5b2a571a5ba75) = box30328_22_gram74_run0 :=
  box30328_22_gram74_run0_eq

def box30328_22_gram74 : Tree 12 := .close 11 0xa075a0727251a05171507120a1b772b5b2a571a5ba75
private theorem box30328_22_gram74_checked : box30328_22_gram74.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram72_right = true :=
  Tree.checkToFrom_close_eq box30328_22_gram74_run (by decide +kernel)

def box30328_22_gram72 : Tree 12 := .split 2 0x71207250 5 7 (-145365376474197) box30328_22_gram73 box30328_22_gram74
private theorem box30328_22_gram72_checked : box30328_22_gram72.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram71_left = true :=
  Tree.checkToFrom_split_eq box30328_22_gram72_run box30328_22_gram72_left_eq box30328_22_gram72_right_eq box30328_22_gram73_checked box30328_22_gram74_checked

private def box30328_22_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram71_right.bind (run row30328Orientation.signs 4 0x7120a07372507230))).map Grid.toRows)
private def box30328_22_gram75_run0 : Option (Grid 12) := box30328_22_gram75_run0Rows.map Grid.ofRows
private theorem box30328_22_gram75_run0_eq : (box30328_22_gram71_right.bind (run row30328Orientation.signs 4 0x7120a07372507230)) = box30328_22_gram75_run0 := by decide +kernel

private theorem box30328_22_gram75_run : box30328_22_gram71_right.bind (run row30328Orientation.signs 4 0x7120a07372507230) = box30328_22_gram75_run0 :=
  box30328_22_gram75_run0_eq

private def box30328_22_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram75_run0 0 0 5 7 (-145365376474197) false).map Grid.toRows)
private def box30328_22_gram75_left : Option (Grid 12) := box30328_22_gram75_leftRows.map Grid.ofRows
private theorem box30328_22_gram75_left_eq : splitChild? row30328Orientation.signs box30328_22_gram75_run0 0 0 5 7 (-145365376474197) false = box30328_22_gram75_left := by decide +kernel

private def box30328_22_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram75_run0 0 0 5 7 (-145365376474197) true).map Grid.toRows)
private def box30328_22_gram75_right : Option (Grid 12) := box30328_22_gram75_rightRows.map Grid.ofRows
private theorem box30328_22_gram75_right_eq : splitChild? row30328Orientation.signs box30328_22_gram75_run0 0 0 5 7 (-145365376474197) true = box30328_22_gram75_right := by decide +kernel

private def box30328_22_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram75_left.bind (run row30328Orientation.signs 9 0xb2a7721071a5a1b771a572b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_22_gram76_run0 : Option (Grid 12) := box30328_22_gram76_run0Rows.map Grid.ofRows
private theorem box30328_22_gram76_run0_eq : (box30328_22_gram75_left.bind (run row30328Orientation.signs 9 0xb2a7721071a5a1b771a572b5a1b5b2a5ba75)) = box30328_22_gram76_run0 := by decide +kernel

private theorem box30328_22_gram76_run : box30328_22_gram75_left.bind (run row30328Orientation.signs 9 0xb2a7721071a5a1b771a572b5a1b5b2a5ba75) = box30328_22_gram76_run0 :=
  box30328_22_gram76_run0_eq

private def box30328_22_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram76_run0 0 0 0 5 (105357406632722) false).map Grid.toRows)
private def box30328_22_gram76_left : Option (Grid 12) := box30328_22_gram76_leftRows.map Grid.ofRows
private theorem box30328_22_gram76_left_eq : splitChild? row30328Orientation.signs box30328_22_gram76_run0 0 0 0 5 (105357406632722) false = box30328_22_gram76_left := by decide +kernel

private def box30328_22_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram76_run0 0 0 0 5 (105357406632722) true).map Grid.toRows)
private def box30328_22_gram76_right : Option (Grid 12) := box30328_22_gram76_rightRows.map Grid.ofRows
private theorem box30328_22_gram76_right_eq : splitChild? row30328Orientation.signs box30328_22_gram76_run0 0 0 0 5 (105357406632722) true = box30328_22_gram76_right := by decide +kernel

private def box30328_22_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram76_left.bind (run row30328Orientation.signs 13 0x70b5b0a5b075a075b052a051a120b210a0b7b0a7b052a0512150))).map Grid.toRows)
private def box30328_22_gram77_run0 : Option (Grid 12) := box30328_22_gram77_run0Rows.map Grid.ofRows
private theorem box30328_22_gram77_run0_eq : (box30328_22_gram76_left.bind (run row30328Orientation.signs 13 0x70b5b0a5b075a075b052a051a120b210a0b7b0a7b052a0512150)) = box30328_22_gram77_run0 := by decide +kernel

private theorem box30328_22_gram77_run : box30328_22_gram76_left.bind (run row30328Orientation.signs 13 0x70b5b0a5b075a075b052a051a120b210a0b7b0a7b052a0512150) = box30328_22_gram77_run0 :=
  box30328_22_gram77_run0_eq

def box30328_22_gram77 : Tree 12 := .close 13 0x70b5b0a5b075a075b052a051a120b210a0b7b0a7b052a0512150
private theorem box30328_22_gram77_checked : box30328_22_gram77.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram76_left = true :=
  Tree.checkToFrom_close_eq box30328_22_gram77_run (by decide +kernel)

private def box30328_22_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram76_right.bind (run row30328Orientation.signs 20 0xb0a7b075a075b052b271a051a12071207210a0b772b571a5b052a120b210a0b7b0a7b052a0512150))).map Grid.toRows)
private def box30328_22_gram78_run0 : Option (Grid 12) := box30328_22_gram78_run0Rows.map Grid.ofRows
private theorem box30328_22_gram78_run0_eq : (box30328_22_gram76_right.bind (run row30328Orientation.signs 20 0xb0a7b075a075b052b271a051a12071207210a0b772b571a5b052a120b210a0b7b0a7b052a0512150)) = box30328_22_gram78_run0 := by decide +kernel

private theorem box30328_22_gram78_run : box30328_22_gram76_right.bind (run row30328Orientation.signs 20 0xb0a7b075a075b052b271a051a12071207210a0b772b571a5b052a120b210a0b7b0a7b052a0512150) = box30328_22_gram78_run0 :=
  box30328_22_gram78_run0_eq

def box30328_22_gram78 : Tree 12 := .close 20 0xb0a7b075a075b052b271a051a12071207210a0b772b571a5b052a120b210a0b7b0a7b052a0512150
private theorem box30328_22_gram78_checked : box30328_22_gram78.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram76_right = true :=
  Tree.checkToFrom_close_eq box30328_22_gram78_run (by decide +kernel)

def box30328_22_gram76 : Tree 12 := .split 9 0xb2a7721071a5a1b771a572b5a1b5b2a5ba75 0 5 (105357406632722) box30328_22_gram77 box30328_22_gram78
private theorem box30328_22_gram76_checked : box30328_22_gram76.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram75_left = true :=
  Tree.checkToFrom_split_eq box30328_22_gram76_run box30328_22_gram76_left_eq box30328_22_gram76_right_eq box30328_22_gram77_checked box30328_22_gram78_checked

private def box30328_22_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram75_right.bind (run row30328Orientation.signs 10 0x50b7b0a7a075b052a051b210a1b7b0a771a5ba75))).map Grid.toRows)
private def box30328_22_gram79_run0 : Option (Grid 12) := box30328_22_gram79_run0Rows.map Grid.ofRows
private theorem box30328_22_gram79_run0_eq : (box30328_22_gram75_right.bind (run row30328Orientation.signs 10 0x50b7b0a7a075b052a051b210a1b7b0a771a5ba75)) = box30328_22_gram79_run0 := by decide +kernel

private theorem box30328_22_gram79_run : box30328_22_gram75_right.bind (run row30328Orientation.signs 10 0x50b7b0a7a075b052a051b210a1b7b0a771a5ba75) = box30328_22_gram79_run0 :=
  box30328_22_gram79_run0_eq

def box30328_22_gram79 : Tree 12 := .close 10 0x50b7b0a7a075b052a051b210a1b7b0a771a5ba75
private theorem box30328_22_gram79_checked : box30328_22_gram79.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram75_right = true :=
  Tree.checkToFrom_close_eq box30328_22_gram79_run (by decide +kernel)

def box30328_22_gram75 : Tree 12 := .split 4 0x7120a07372507230 5 7 (-145365376474197) box30328_22_gram76 box30328_22_gram79
private theorem box30328_22_gram75_checked : box30328_22_gram75.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram71_right = true :=
  Tree.checkToFrom_split_eq box30328_22_gram75_run box30328_22_gram75_left_eq box30328_22_gram75_right_eq box30328_22_gram76_checked box30328_22_gram79_checked

def box30328_22_gram71 : Tree 12 := .split 1 0x2150 0 7 (93948630028776) box30328_22_gram72 box30328_22_gram75
private theorem box30328_22_gram71_checked : box30328_22_gram71.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram65_right = true :=
  Tree.checkToFrom_split_eq box30328_22_gram71_run box30328_22_gram71_left_eq box30328_22_gram71_right_eq box30328_22_gram72_checked box30328_22_gram75_checked

def box30328_22_gram65 : Tree 12 := .split 2 0xa1b5ba75 0 5 (93948630028776) box30328_22_gram66 box30328_22_gram71
theorem box30328_22_gram65_checked : box30328_22_gram65.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram11_right = true :=
  Tree.checkToFrom_split_eq box30328_22_gram65_run box30328_22_gram65_left_eq box30328_22_gram65_right_eq box30328_22_gram66_checked box30328_22_gram71_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
