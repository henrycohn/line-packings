module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box24.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box24.Bounds

/-! # Gram checks for row 30328 on coherence interval 24

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_24_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram13_right.bind (run row30328Orientation.signs 2 0x65a7ba75))).map Grid.toRows)
private def box30328_24_gram63_run0 : Option (Grid 12) := box30328_24_gram63_run0Rows.map Grid.ofRows
private theorem box30328_24_gram63_run0_eq : (box30328_24_gram13_right.bind (run row30328Orientation.signs 2 0x65a7ba75)) = box30328_24_gram63_run0 := by decide +kernel

private theorem box30328_24_gram63_run : box30328_24_gram13_right.bind (run row30328Orientation.signs 2 0x65a7ba75) = box30328_24_gram63_run0 :=
  box30328_24_gram63_run0_eq

private def box30328_24_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram63_run0 0 0 0 5 (94769787918475) false).map Grid.toRows)
private def box30328_24_gram63_left : Option (Grid 12) := box30328_24_gram63_leftRows.map Grid.ofRows
private theorem box30328_24_gram63_left_eq : splitChild? row30328Orientation.signs box30328_24_gram63_run0 0 0 0 5 (94769787918475) false = box30328_24_gram63_left := by decide +kernel

private def box30328_24_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram63_run0 0 0 0 5 (94769787918475) true).map Grid.toRows)
private def box30328_24_gram63_right : Option (Grid 12) := box30328_24_gram63_rightRows.map Grid.ofRows
private theorem box30328_24_gram63_right_eq : splitChild? row30328Orientation.signs box30328_24_gram63_run0 0 0 0 5 (94769787918475) true = box30328_24_gram63_right := by decide +kernel

private def box30328_24_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram63_left.bind (run row30328Orientation.signs 3 0xa052b0512150))).map Grid.toRows)
private def box30328_24_gram64_run0 : Option (Grid 12) := box30328_24_gram64_run0Rows.map Grid.ofRows
private theorem box30328_24_gram64_run0_eq : (box30328_24_gram63_left.bind (run row30328Orientation.signs 3 0xa052b0512150)) = box30328_24_gram64_run0 := by decide +kernel

private theorem box30328_24_gram64_run : box30328_24_gram63_left.bind (run row30328Orientation.signs 3 0xa052b0512150) = box30328_24_gram64_run0 :=
  box30328_24_gram64_run0_eq

private def box30328_24_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram64_run0 0 0 0 7 (94769787918475) false).map Grid.toRows)
private def box30328_24_gram64_left : Option (Grid 12) := box30328_24_gram64_leftRows.map Grid.ofRows
private theorem box30328_24_gram64_left_eq : splitChild? row30328Orientation.signs box30328_24_gram64_run0 0 0 0 7 (94769787918475) false = box30328_24_gram64_left := by decide +kernel

private def box30328_24_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram64_run0 0 0 0 7 (94769787918475) true).map Grid.toRows)
private def box30328_24_gram64_right : Option (Grid 12) := box30328_24_gram64_rightRows.map Grid.ofRows
private theorem box30328_24_gram64_right_eq : splitChild? row30328Orientation.signs box30328_24_gram64_run0 0 0 0 7 (94769787918475) true = box30328_24_gram64_right := by decide +kernel

private def box30328_24_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram64_left.bind (run row30328Orientation.signs 24 0x7652725165707120721072b571a5607272a0a1207120b210a0b772b5a072b05272a0b21072b5a072b05272a0b210b0a7))).map Grid.toRows)
private def box30328_24_gram65_run0 : Option (Grid 12) := box30328_24_gram65_run0Rows.map Grid.ofRows
private theorem box30328_24_gram65_run0_eq : (box30328_24_gram64_left.bind (run row30328Orientation.signs 24 0x7652725165707120721072b571a5607272a0a1207120b210a0b772b5a072b05272a0b21072b5a072b05272a0b210b0a7)) = box30328_24_gram65_run0 := by decide +kernel

private theorem box30328_24_gram65_run : box30328_24_gram64_left.bind (run row30328Orientation.signs 24 0x7652725165707120721072b571a5607272a0a1207120b210a0b772b5a072b05272a0b21072b5a072b05272a0b210b0a7) = box30328_24_gram65_run0 :=
  box30328_24_gram65_run0_eq

def box30328_24_gram65 : Tree 12 := .close 24 0x7652725165707120721072b571a5607272a0a1207120b210a0b772b5a072b05272a0b21072b5a072b05272a0b210b0a7
private theorem box30328_24_gram65_checked : box30328_24_gram65.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram64_left = true :=
  Tree.checkToFrom_close_eq box30328_24_gram65_run (by decide +kernel)

private def box30328_24_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram64_right.bind (run row30328Orientation.signs 2 0x72507230))).map Grid.toRows)
private def box30328_24_gram66_run0 : Option (Grid 12) := box30328_24_gram66_run0Rows.map Grid.ofRows
private theorem box30328_24_gram66_run0_eq : (box30328_24_gram64_right.bind (run row30328Orientation.signs 2 0x72507230)) = box30328_24_gram66_run0 := by decide +kernel

private theorem box30328_24_gram66_run : box30328_24_gram64_right.bind (run row30328Orientation.signs 2 0x72507230) = box30328_24_gram66_run0 :=
  box30328_24_gram66_run0_eq

private def box30328_24_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram66_run0 0 0 5 7 (-146494155052863) false).map Grid.toRows)
private def box30328_24_gram66_left : Option (Grid 12) := box30328_24_gram66_leftRows.map Grid.ofRows
private theorem box30328_24_gram66_left_eq : splitChild? row30328Orientation.signs box30328_24_gram66_run0 0 0 5 7 (-146494155052863) false = box30328_24_gram66_left := by decide +kernel

private def box30328_24_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram66_run0 0 0 5 7 (-146494155052863) true).map Grid.toRows)
private def box30328_24_gram66_right : Option (Grid 12) := box30328_24_gram66_rightRows.map Grid.ofRows
private theorem box30328_24_gram66_right_eq : splitChild? row30328Orientation.signs box30328_24_gram66_run0 0 0 5 7 (-146494155052863) true = box30328_24_gram66_right := by decide +kernel

private def box30328_24_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram66_left.bind (run row30328Orientation.signs 27 0x70a5a075a072a051721072b571a5a1b7b2a7721072a0712071a5a05172a0a1b7a0b7b0a771a5b052a0517120a1b5b2a5ba75a0727250))).map Grid.toRows)
private def box30328_24_gram67_run0 : Option (Grid 12) := box30328_24_gram67_run0Rows.map Grid.ofRows
private theorem box30328_24_gram67_run0_eq : (box30328_24_gram66_left.bind (run row30328Orientation.signs 27 0x70a5a075a072a051721072b571a5a1b7b2a7721072a0712071a5a05172a0a1b7a0b7b0a771a5b052a0517120a1b5b2a5ba75a0727250)) = box30328_24_gram67_run0 := by decide +kernel

private theorem box30328_24_gram67_run : box30328_24_gram66_left.bind (run row30328Orientation.signs 27 0x70a5a075a072a051721072b571a5a1b7b2a7721072a0712071a5a05172a0a1b7a0b7b0a771a5b052a0517120a1b5b2a5ba75a0727250) = box30328_24_gram67_run0 :=
  box30328_24_gram67_run0_eq

def box30328_24_gram67 : Tree 12 := .close 27 0x70a5a075a072a051721072b571a5a1b7b2a7721072a0712071a5a05172a0a1b7a0b7b0a771a5b052a0517120a1b5b2a5ba75a0727250
private theorem box30328_24_gram67_checked : box30328_24_gram67.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram66_left = true :=
  Tree.checkToFrom_close_eq box30328_24_gram67_run (by decide +kernel)

private def box30328_24_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram66_right.bind (run row30328Orientation.signs 8 0x50b7b0a7a0b5b0a5a0b7b0a7ba75a072))).map Grid.toRows)
private def box30328_24_gram68_run0 : Option (Grid 12) := box30328_24_gram68_run0Rows.map Grid.ofRows
private theorem box30328_24_gram68_run0_eq : (box30328_24_gram66_right.bind (run row30328Orientation.signs 8 0x50b7b0a7a0b5b0a5a0b7b0a7ba75a072)) = box30328_24_gram68_run0 := by decide +kernel

private theorem box30328_24_gram68_run : box30328_24_gram66_right.bind (run row30328Orientation.signs 8 0x50b7b0a7a0b5b0a5a0b7b0a7ba75a072) = box30328_24_gram68_run0 :=
  box30328_24_gram68_run0_eq

def box30328_24_gram68 : Tree 12 := .close 8 0x50b7b0a7a0b5b0a5a0b7b0a7ba75a072
private theorem box30328_24_gram68_checked : box30328_24_gram68.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram66_right = true :=
  Tree.checkToFrom_close_eq box30328_24_gram68_run (by decide +kernel)

def box30328_24_gram66 : Tree 12 := .split 2 0x72507230 5 7 (-146494155052863) box30328_24_gram67 box30328_24_gram68
private theorem box30328_24_gram66_checked : box30328_24_gram66.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram64_right = true :=
  Tree.checkToFrom_split_eq box30328_24_gram66_run box30328_24_gram66_left_eq box30328_24_gram66_right_eq box30328_24_gram67_checked box30328_24_gram68_checked

def box30328_24_gram64 : Tree 12 := .split 3 0xa052b0512150 0 7 (94769787918475) box30328_24_gram65 box30328_24_gram66
private theorem box30328_24_gram64_checked : box30328_24_gram64.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram63_left = true :=
  Tree.checkToFrom_split_eq box30328_24_gram64_run box30328_24_gram64_left_eq box30328_24_gram64_right_eq box30328_24_gram65_checked box30328_24_gram66_checked

private def box30328_24_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram63_right.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_24_gram69_run0 : Option (Grid 12) := box30328_24_gram69_run0Rows.map Grid.ofRows
private theorem box30328_24_gram69_run0_eq : (box30328_24_gram63_right.bind (run row30328Orientation.signs 1 0x2150)) = box30328_24_gram69_run0 := by decide +kernel

private theorem box30328_24_gram69_run : box30328_24_gram63_right.bind (run row30328Orientation.signs 1 0x2150) = box30328_24_gram69_run0 :=
  box30328_24_gram69_run0_eq

private def box30328_24_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram69_run0 0 0 0 7 (94769787918475) false).map Grid.toRows)
private def box30328_24_gram69_left : Option (Grid 12) := box30328_24_gram69_leftRows.map Grid.ofRows
private theorem box30328_24_gram69_left_eq : splitChild? row30328Orientation.signs box30328_24_gram69_run0 0 0 0 7 (94769787918475) false = box30328_24_gram69_left := by decide +kernel

private def box30328_24_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram69_run0 0 0 0 7 (94769787918475) true).map Grid.toRows)
private def box30328_24_gram69_right : Option (Grid 12) := box30328_24_gram69_rightRows.map Grid.ofRows
private theorem box30328_24_gram69_right_eq : splitChild? row30328Orientation.signs box30328_24_gram69_run0 0 0 0 7 (94769787918475) true = box30328_24_gram69_right := by decide +kernel

private def box30328_24_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram69_left.bind (run row30328Orientation.signs 2 0x71207250))).map Grid.toRows)
private def box30328_24_gram70_run0 : Option (Grid 12) := box30328_24_gram70_run0Rows.map Grid.ofRows
private theorem box30328_24_gram70_run0_eq : (box30328_24_gram69_left.bind (run row30328Orientation.signs 2 0x71207250)) = box30328_24_gram70_run0 := by decide +kernel

private theorem box30328_24_gram70_run : box30328_24_gram69_left.bind (run row30328Orientation.signs 2 0x71207250) = box30328_24_gram70_run0 :=
  box30328_24_gram70_run0_eq

private def box30328_24_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram70_run0 0 0 5 7 (-146494155052863) false).map Grid.toRows)
private def box30328_24_gram70_left : Option (Grid 12) := box30328_24_gram70_leftRows.map Grid.ofRows
private theorem box30328_24_gram70_left_eq : splitChild? row30328Orientation.signs box30328_24_gram70_run0 0 0 5 7 (-146494155052863) false = box30328_24_gram70_left := by decide +kernel

private def box30328_24_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram70_run0 0 0 5 7 (-146494155052863) true).map Grid.toRows)
private def box30328_24_gram70_right : Option (Grid 12) := box30328_24_gram70_rightRows.map Grid.ofRows
private theorem box30328_24_gram70_right_eq : splitChild? row30328Orientation.signs box30328_24_gram70_run0 0 0 5 7 (-146494155052863) true = box30328_24_gram70_right := by decide +kernel

private def box30328_24_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram70_left.bind (run row30328Orientation.signs 12 0xa0755072a0517210a0b771a5a072b05272b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_24_gram71_run0 : Option (Grid 12) := box30328_24_gram71_run0Rows.map Grid.ofRows
private theorem box30328_24_gram71_run0_eq : (box30328_24_gram70_left.bind (run row30328Orientation.signs 12 0xa0755072a0517210a0b771a5a072b05272b5a1b5b2a5ba75)) = box30328_24_gram71_run0 := by decide +kernel

private theorem box30328_24_gram71_run : box30328_24_gram70_left.bind (run row30328Orientation.signs 12 0xa0755072a0517210a0b771a5a072b05272b5a1b5b2a5ba75) = box30328_24_gram71_run0 :=
  box30328_24_gram71_run0_eq

def box30328_24_gram71 : Tree 12 := .close 12 0xa0755072a0517210a0b771a5a072b05272b5a1b5b2a5ba75
private theorem box30328_24_gram71_checked : box30328_24_gram71.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram70_left = true :=
  Tree.checkToFrom_close_eq box30328_24_gram71_run (by decide +kernel)

private def box30328_24_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram70_right.bind (run row30328Orientation.signs 11 0xa075a0727251a05171507120a1b772b5b2a571a5ba75))).map Grid.toRows)
private def box30328_24_gram72_run0 : Option (Grid 12) := box30328_24_gram72_run0Rows.map Grid.ofRows
private theorem box30328_24_gram72_run0_eq : (box30328_24_gram70_right.bind (run row30328Orientation.signs 11 0xa075a0727251a05171507120a1b772b5b2a571a5ba75)) = box30328_24_gram72_run0 := by decide +kernel

private theorem box30328_24_gram72_run : box30328_24_gram70_right.bind (run row30328Orientation.signs 11 0xa075a0727251a05171507120a1b772b5b2a571a5ba75) = box30328_24_gram72_run0 :=
  box30328_24_gram72_run0_eq

def box30328_24_gram72 : Tree 12 := .close 11 0xa075a0727251a05171507120a1b772b5b2a571a5ba75
private theorem box30328_24_gram72_checked : box30328_24_gram72.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram70_right = true :=
  Tree.checkToFrom_close_eq box30328_24_gram72_run (by decide +kernel)

def box30328_24_gram70 : Tree 12 := .split 2 0x71207250 5 7 (-146494155052863) box30328_24_gram71 box30328_24_gram72
private theorem box30328_24_gram70_checked : box30328_24_gram70.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram69_left = true :=
  Tree.checkToFrom_split_eq box30328_24_gram70_run box30328_24_gram70_left_eq box30328_24_gram70_right_eq box30328_24_gram71_checked box30328_24_gram72_checked

private def box30328_24_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram69_right.bind (run row30328Orientation.signs 3 0x712072507230))).map Grid.toRows)
private def box30328_24_gram73_run0 : Option (Grid 12) := box30328_24_gram73_run0Rows.map Grid.ofRows
private theorem box30328_24_gram73_run0_eq : (box30328_24_gram69_right.bind (run row30328Orientation.signs 3 0x712072507230)) = box30328_24_gram73_run0 := by decide +kernel

private theorem box30328_24_gram73_run : box30328_24_gram69_right.bind (run row30328Orientation.signs 3 0x712072507230) = box30328_24_gram73_run0 :=
  box30328_24_gram73_run0_eq

private def box30328_24_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram73_run0 0 0 5 7 (-146494155052863) false).map Grid.toRows)
private def box30328_24_gram73_left : Option (Grid 12) := box30328_24_gram73_leftRows.map Grid.ofRows
private theorem box30328_24_gram73_left_eq : splitChild? row30328Orientation.signs box30328_24_gram73_run0 0 0 5 7 (-146494155052863) false = box30328_24_gram73_left := by decide +kernel

private def box30328_24_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram73_run0 0 0 5 7 (-146494155052863) true).map Grid.toRows)
private def box30328_24_gram73_right : Option (Grid 12) := box30328_24_gram73_rightRows.map Grid.ofRows
private theorem box30328_24_gram73_right_eq : splitChild? row30328Orientation.signs box30328_24_gram73_run0 0 0 5 7 (-146494155052863) true = box30328_24_gram73_right := by decide +kernel

private def box30328_24_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram73_left.bind (run row30328Orientation.signs 10 0x71a572a0a1b7a0b571a5b052a051a1b5b2a5ba75))).map Grid.toRows)
private def box30328_24_gram74_run0 : Option (Grid 12) := box30328_24_gram74_run0Rows.map Grid.ofRows
private theorem box30328_24_gram74_run0_eq : (box30328_24_gram73_left.bind (run row30328Orientation.signs 10 0x71a572a0a1b7a0b571a5b052a051a1b5b2a5ba75)) = box30328_24_gram74_run0 := by decide +kernel

private theorem box30328_24_gram74_run : box30328_24_gram73_left.bind (run row30328Orientation.signs 10 0x71a572a0a1b7a0b571a5b052a051a1b5b2a5ba75) = box30328_24_gram74_run0 :=
  box30328_24_gram74_run0_eq

private def box30328_24_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram74_run0 0 0 0 5 (106133392324145) false).map Grid.toRows)
private def box30328_24_gram74_left : Option (Grid 12) := box30328_24_gram74_leftRows.map Grid.ofRows
private theorem box30328_24_gram74_left_eq : splitChild? row30328Orientation.signs box30328_24_gram74_run0 0 0 0 5 (106133392324145) false = box30328_24_gram74_left := by decide +kernel

private def box30328_24_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram74_run0 0 0 0 5 (106133392324145) true).map Grid.toRows)
private def box30328_24_gram74_right : Option (Grid 12) := box30328_24_gram74_rightRows.map Grid.ofRows
private theorem box30328_24_gram74_right_eq : splitChild? row30328Orientation.signs box30328_24_gram74_run0 0 0 0 5 (106133392324145) true = box30328_24_gram74_right := by decide +kernel

private def box30328_24_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram74_left.bind (run row30328Orientation.signs 19 0x50b7b0a770a5a075b052b271a0517210a1b7a0b771a5a172b0527120b2107210b0a7a0512150))).map Grid.toRows)
private def box30328_24_gram75_run0 : Option (Grid 12) := box30328_24_gram75_run0Rows.map Grid.ofRows
private theorem box30328_24_gram75_run0_eq : (box30328_24_gram74_left.bind (run row30328Orientation.signs 19 0x50b7b0a770a5a075b052b271a0517210a1b7a0b771a5a172b0527120b2107210b0a7a0512150)) = box30328_24_gram75_run0 := by decide +kernel

private theorem box30328_24_gram75_run : box30328_24_gram74_left.bind (run row30328Orientation.signs 19 0x50b7b0a770a5a075b052b271a0517210a1b7a0b771a5a172b0527120b2107210b0a7a0512150) = box30328_24_gram75_run0 :=
  box30328_24_gram75_run0_eq

def box30328_24_gram75 : Tree 12 := .close 19 0x50b7b0a770a5a075b052b271a0517210a1b7a0b771a5a172b0527120b2107210b0a7a0512150
private theorem box30328_24_gram75_checked : box30328_24_gram75.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram74_left = true :=
  Tree.checkToFrom_close_eq box30328_24_gram75_run (by decide +kernel)

private def box30328_24_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram74_right.bind (run row30328Orientation.signs 32 0x607565838573865363726072605276b153705320321053b731b7b1a5a175876565726172b3a071207210b0a772b571a5b275a372b271a0513270a12071207210a0b772b571a5b052b210b0a7a051a1b7712031202150))).map Grid.toRows)
private def box30328_24_gram76_run0 : Option (Grid 12) := box30328_24_gram76_run0Rows.map Grid.ofRows
private theorem box30328_24_gram76_run0_eq : (box30328_24_gram74_right.bind (run row30328Orientation.signs 32 0x607565838573865363726072605276b153705320321053b731b7b1a5a175876565726172b3a071207210b0a772b571a5b275a372b271a0513270a12071207210a0b772b571a5b052b210b0a7a051a1b7712031202150)) = box30328_24_gram76_run0 := by decide +kernel

private def box30328_24_gram76_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram76_run0.bind (run row30328Orientation.signs 11 0x607565838573865363726072605276b1537053203210))).map Grid.toRows)
private def box30328_24_gram76_run32 : Option (Grid 12) := box30328_24_gram76_run32Rows.map Grid.ofRows
private theorem box30328_24_gram76_run32_eq : (box30328_24_gram76_run0.bind (run row30328Orientation.signs 11 0x607565838573865363726072605276b1537053203210)) = box30328_24_gram76_run32 := by decide +kernel

private theorem box30328_24_gram76_run : box30328_24_gram74_right.bind (run row30328Orientation.signs 43 0x607565838573865363726072605276b153705320321053b731b7b1a5a175876565726172b3a071207210b0a772b571a5b275a372b271a0513270a12071207210a0b772b571a5b052b210b0a7a051a1b7712031202150) = box30328_24_gram76_run32 :=
  run_from_eq row30328Orientation.signs 32 11 0x607565838573865363726072605276b153705320321053b731b7b1a5a175876565726172b3a071207210b0a772b571a5b275a372b271a0513270a12071207210a0b772b571a5b052b210b0a7a051a1b7712031202150 box30328_24_gram76_run0_eq (box30328_24_gram76_run32_eq)

def box30328_24_gram76 : Tree 12 := .close 43 0x607565838573865363726072605276b153705320321053b731b7b1a5a175876565726172b3a071207210b0a772b571a5b275a372b271a0513270a12071207210a0b772b571a5b052b210b0a7a051a1b7712031202150
private theorem box30328_24_gram76_checked : box30328_24_gram76.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram74_right = true :=
  Tree.checkToFrom_close_eq box30328_24_gram76_run (by decide +kernel)

def box30328_24_gram74 : Tree 12 := .split 10 0x71a572a0a1b7a0b571a5b052a051a1b5b2a5ba75 0 5 (106133392324145) box30328_24_gram75 box30328_24_gram76
private theorem box30328_24_gram74_checked : box30328_24_gram74.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram73_left = true :=
  Tree.checkToFrom_split_eq box30328_24_gram74_run box30328_24_gram74_left_eq box30328_24_gram74_right_eq box30328_24_gram75_checked box30328_24_gram76_checked

private def box30328_24_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram73_right.bind (run row30328Orientation.signs 7 0x50727250721071a5a1b771a5ba75))).map Grid.toRows)
private def box30328_24_gram77_run0 : Option (Grid 12) := box30328_24_gram77_run0Rows.map Grid.ofRows
private theorem box30328_24_gram77_run0_eq : (box30328_24_gram73_right.bind (run row30328Orientation.signs 7 0x50727250721071a5a1b771a5ba75)) = box30328_24_gram77_run0 := by decide +kernel

private theorem box30328_24_gram77_run : box30328_24_gram73_right.bind (run row30328Orientation.signs 7 0x50727250721071a5a1b771a5ba75) = box30328_24_gram77_run0 :=
  box30328_24_gram77_run0_eq

def box30328_24_gram77 : Tree 12 := .close 7 0x50727250721071a5a1b771a5ba75
private theorem box30328_24_gram77_checked : box30328_24_gram77.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram73_right = true :=
  Tree.checkToFrom_close_eq box30328_24_gram77_run (by decide +kernel)

def box30328_24_gram73 : Tree 12 := .split 3 0x712072507230 5 7 (-146494155052863) box30328_24_gram74 box30328_24_gram77
private theorem box30328_24_gram73_checked : box30328_24_gram73.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram69_right = true :=
  Tree.checkToFrom_split_eq box30328_24_gram73_run box30328_24_gram73_left_eq box30328_24_gram73_right_eq box30328_24_gram74_checked box30328_24_gram77_checked

def box30328_24_gram69 : Tree 12 := .split 1 0x2150 0 7 (94769787918475) box30328_24_gram70 box30328_24_gram73
private theorem box30328_24_gram69_checked : box30328_24_gram69.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram63_right = true :=
  Tree.checkToFrom_split_eq box30328_24_gram69_run box30328_24_gram69_left_eq box30328_24_gram69_right_eq box30328_24_gram70_checked box30328_24_gram73_checked

def box30328_24_gram63 : Tree 12 := .split 2 0x65a7ba75 0 5 (94769787918475) box30328_24_gram64 box30328_24_gram69
theorem box30328_24_gram63_checked : box30328_24_gram63.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram13_right = true :=
  Tree.checkToFrom_split_eq box30328_24_gram63_run box30328_24_gram63_left_eq box30328_24_gram63_right_eq box30328_24_gram64_checked box30328_24_gram69_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
