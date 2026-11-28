module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box23.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box23.Bounds

/-! # Gram checks for row 30328 on coherence interval 23

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_23_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram11_right.bind (run row30328Orientation.signs 3 0xa1b5b2a5ba75))).map Grid.toRows)
private def box30328_23_gram61_run0 : Option (Grid 12) := box30328_23_gram61_run0Rows.map Grid.ofRows
private theorem box30328_23_gram61_run0_eq : (box30328_23_gram11_right.bind (run row30328Orientation.signs 3 0xa1b5b2a5ba75)) = box30328_23_gram61_run0 := by decide +kernel

private theorem box30328_23_gram61_run : box30328_23_gram11_right.bind (run row30328Orientation.signs 3 0xa1b5b2a5ba75) = box30328_23_gram61_run0 :=
  box30328_23_gram61_run0_eq

private def box30328_23_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram61_run0 0 0 0 5 (94359057447178) false).map Grid.toRows)
private def box30328_23_gram61_left : Option (Grid 12) := box30328_23_gram61_leftRows.map Grid.ofRows
private theorem box30328_23_gram61_left_eq : splitChild? row30328Orientation.signs box30328_23_gram61_run0 0 0 0 5 (94359057447178) false = box30328_23_gram61_left := by decide +kernel

private def box30328_23_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram61_run0 0 0 0 5 (94359057447178) true).map Grid.toRows)
private def box30328_23_gram61_right : Option (Grid 12) := box30328_23_gram61_rightRows.map Grid.ofRows
private theorem box30328_23_gram61_right_eq : splitChild? row30328Orientation.signs box30328_23_gram61_run0 0 0 0 5 (94359057447178) true = box30328_23_gram61_right := by decide +kernel

private def box30328_23_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram61_left.bind (run row30328Orientation.signs 3 0xa052b0512150))).map Grid.toRows)
private def box30328_23_gram62_run0 : Option (Grid 12) := box30328_23_gram62_run0Rows.map Grid.ofRows
private theorem box30328_23_gram62_run0_eq : (box30328_23_gram61_left.bind (run row30328Orientation.signs 3 0xa052b0512150)) = box30328_23_gram62_run0 := by decide +kernel

private theorem box30328_23_gram62_run : box30328_23_gram61_left.bind (run row30328Orientation.signs 3 0xa052b0512150) = box30328_23_gram62_run0 :=
  box30328_23_gram62_run0_eq

private def box30328_23_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram62_run0 0 0 0 7 (94359057447178) false).map Grid.toRows)
private def box30328_23_gram62_left : Option (Grid 12) := box30328_23_gram62_leftRows.map Grid.ofRows
private theorem box30328_23_gram62_left_eq : splitChild? row30328Orientation.signs box30328_23_gram62_run0 0 0 0 7 (94359057447178) false = box30328_23_gram62_left := by decide +kernel

private def box30328_23_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram62_run0 0 0 0 7 (94359057447178) true).map Grid.toRows)
private def box30328_23_gram62_right : Option (Grid 12) := box30328_23_gram62_rightRows.map Grid.ofRows
private theorem box30328_23_gram62_right_eq : splitChild? row30328Orientation.signs box30328_23_gram62_run0 0 0 0 7 (94359057447178) true = box30328_23_gram62_right := by decide +kernel

private def box30328_23_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram62_left.bind (run row30328Orientation.signs 21 0x705175a0715071207210a0b772b571a5b0a5a051a1207120b210a0b7a072b05272a0b210b0a7a0727250))).map Grid.toRows)
private def box30328_23_gram63_run0 : Option (Grid 12) := box30328_23_gram63_run0Rows.map Grid.ofRows
private theorem box30328_23_gram63_run0_eq : (box30328_23_gram62_left.bind (run row30328Orientation.signs 21 0x705175a0715071207210a0b772b571a5b0a5a051a1207120b210a0b7a072b05272a0b210b0a7a0727250)) = box30328_23_gram63_run0 := by decide +kernel

private theorem box30328_23_gram63_run : box30328_23_gram62_left.bind (run row30328Orientation.signs 21 0x705175a0715071207210a0b772b571a5b0a5a051a1207120b210a0b7a072b05272a0b210b0a7a0727250) = box30328_23_gram63_run0 :=
  box30328_23_gram63_run0_eq

def box30328_23_gram63 : Tree 12 := .close 21 0x705175a0715071207210a0b772b571a5b0a5a051a1207120b210a0b7a072b05272a0b210b0a7a0727250
private theorem box30328_23_gram63_checked : box30328_23_gram63.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram62_left = true :=
  Tree.checkToFrom_close_eq box30328_23_gram63_run (by decide +kernel)

private def box30328_23_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram62_right.bind (run row30328Orientation.signs 2 0x72507230))).map Grid.toRows)
private def box30328_23_gram64_run0 : Option (Grid 12) := box30328_23_gram64_run0Rows.map Grid.ofRows
private theorem box30328_23_gram64_run0_eq : (box30328_23_gram62_right.bind (run row30328Orientation.signs 2 0x72507230)) = box30328_23_gram64_run0 := by decide +kernel

private theorem box30328_23_gram64_run : box30328_23_gram62_right.bind (run row30328Orientation.signs 2 0x72507230) = box30328_23_gram64_run0 :=
  box30328_23_gram64_run0_eq

private def box30328_23_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram64_run0 0 0 5 7 (-145926923221783) false).map Grid.toRows)
private def box30328_23_gram64_left : Option (Grid 12) := box30328_23_gram64_leftRows.map Grid.ofRows
private theorem box30328_23_gram64_left_eq : splitChild? row30328Orientation.signs box30328_23_gram64_run0 0 0 5 7 (-145926923221783) false = box30328_23_gram64_left := by decide +kernel

private def box30328_23_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram64_run0 0 0 5 7 (-145926923221783) true).map Grid.toRows)
private def box30328_23_gram64_right : Option (Grid 12) := box30328_23_gram64_rightRows.map Grid.ofRows
private theorem box30328_23_gram64_right_eq : splitChild? row30328Orientation.signs box30328_23_gram64_run0 0 0 5 7 (-145926923221783) true = box30328_23_gram64_right := by decide +kernel

private def box30328_23_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram64_left.bind (run row30328Orientation.signs 27 0x507270525071725121707120721072b571a5a1b7b2a77120721071a572a0a1b7a0b7b0a771a5b052a0517120a1b5b2a5ba75a0727250))).map Grid.toRows)
private def box30328_23_gram65_run0 : Option (Grid 12) := box30328_23_gram65_run0Rows.map Grid.ofRows
private theorem box30328_23_gram65_run0_eq : (box30328_23_gram64_left.bind (run row30328Orientation.signs 27 0x507270525071725121707120721072b571a5a1b7b2a77120721071a572a0a1b7a0b7b0a771a5b052a0517120a1b5b2a5ba75a0727250)) = box30328_23_gram65_run0 := by decide +kernel

private theorem box30328_23_gram65_run : box30328_23_gram64_left.bind (run row30328Orientation.signs 27 0x507270525071725121707120721072b571a5a1b7b2a77120721071a572a0a1b7a0b7b0a771a5b052a0517120a1b5b2a5ba75a0727250) = box30328_23_gram65_run0 :=
  box30328_23_gram65_run0_eq

def box30328_23_gram65 : Tree 12 := .close 27 0x507270525071725121707120721072b571a5a1b7b2a77120721071a572a0a1b7a0b7b0a771a5b052a0517120a1b5b2a5ba75a0727250
private theorem box30328_23_gram65_checked : box30328_23_gram65.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram64_left = true :=
  Tree.checkToFrom_close_eq box30328_23_gram65_run (by decide +kernel)

private def box30328_23_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram64_right.bind (run row30328Orientation.signs 8 0x50b7b0a7a0b5b0a5a0b7b0a7ba75a072))).map Grid.toRows)
private def box30328_23_gram66_run0 : Option (Grid 12) := box30328_23_gram66_run0Rows.map Grid.ofRows
private theorem box30328_23_gram66_run0_eq : (box30328_23_gram64_right.bind (run row30328Orientation.signs 8 0x50b7b0a7a0b5b0a5a0b7b0a7ba75a072)) = box30328_23_gram66_run0 := by decide +kernel

private theorem box30328_23_gram66_run : box30328_23_gram64_right.bind (run row30328Orientation.signs 8 0x50b7b0a7a0b5b0a5a0b7b0a7ba75a072) = box30328_23_gram66_run0 :=
  box30328_23_gram66_run0_eq

def box30328_23_gram66 : Tree 12 := .close 8 0x50b7b0a7a0b5b0a5a0b7b0a7ba75a072
private theorem box30328_23_gram66_checked : box30328_23_gram66.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram64_right = true :=
  Tree.checkToFrom_close_eq box30328_23_gram66_run (by decide +kernel)

def box30328_23_gram64 : Tree 12 := .split 2 0x72507230 5 7 (-145926923221783) box30328_23_gram65 box30328_23_gram66
private theorem box30328_23_gram64_checked : box30328_23_gram64.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram62_right = true :=
  Tree.checkToFrom_split_eq box30328_23_gram64_run box30328_23_gram64_left_eq box30328_23_gram64_right_eq box30328_23_gram65_checked box30328_23_gram66_checked

def box30328_23_gram62 : Tree 12 := .split 3 0xa052b0512150 0 7 (94359057447178) box30328_23_gram63 box30328_23_gram64
private theorem box30328_23_gram62_checked : box30328_23_gram62.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram61_left = true :=
  Tree.checkToFrom_split_eq box30328_23_gram62_run box30328_23_gram62_left_eq box30328_23_gram62_right_eq box30328_23_gram63_checked box30328_23_gram64_checked

private def box30328_23_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram61_right.bind (run row30328Orientation.signs 2 0xb0522150))).map Grid.toRows)
private def box30328_23_gram67_run0 : Option (Grid 12) := box30328_23_gram67_run0Rows.map Grid.ofRows
private theorem box30328_23_gram67_run0_eq : (box30328_23_gram61_right.bind (run row30328Orientation.signs 2 0xb0522150)) = box30328_23_gram67_run0 := by decide +kernel

private theorem box30328_23_gram67_run : box30328_23_gram61_right.bind (run row30328Orientation.signs 2 0xb0522150) = box30328_23_gram67_run0 :=
  box30328_23_gram67_run0_eq

private def box30328_23_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram67_run0 0 0 0 7 (94359057447178) false).map Grid.toRows)
private def box30328_23_gram67_left : Option (Grid 12) := box30328_23_gram67_leftRows.map Grid.ofRows
private theorem box30328_23_gram67_left_eq : splitChild? row30328Orientation.signs box30328_23_gram67_run0 0 0 0 7 (94359057447178) false = box30328_23_gram67_left := by decide +kernel

private def box30328_23_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram67_run0 0 0 0 7 (94359057447178) true).map Grid.toRows)
private def box30328_23_gram67_right : Option (Grid 12) := box30328_23_gram67_rightRows.map Grid.ofRows
private theorem box30328_23_gram67_right_eq : splitChild? row30328Orientation.signs box30328_23_gram67_run0 0 0 0 7 (94359057447178) true = box30328_23_gram67_right := by decide +kernel

private def box30328_23_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram67_left.bind (run row30328Orientation.signs 2 0x71207250))).map Grid.toRows)
private def box30328_23_gram68_run0 : Option (Grid 12) := box30328_23_gram68_run0Rows.map Grid.ofRows
private theorem box30328_23_gram68_run0_eq : (box30328_23_gram67_left.bind (run row30328Orientation.signs 2 0x71207250)) = box30328_23_gram68_run0 := by decide +kernel

private theorem box30328_23_gram68_run : box30328_23_gram67_left.bind (run row30328Orientation.signs 2 0x71207250) = box30328_23_gram68_run0 :=
  box30328_23_gram68_run0_eq

private def box30328_23_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram68_run0 0 0 5 7 (-145926923221783) false).map Grid.toRows)
private def box30328_23_gram68_left : Option (Grid 12) := box30328_23_gram68_leftRows.map Grid.ofRows
private theorem box30328_23_gram68_left_eq : splitChild? row30328Orientation.signs box30328_23_gram68_run0 0 0 5 7 (-145926923221783) false = box30328_23_gram68_left := by decide +kernel

private def box30328_23_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram68_run0 0 0 5 7 (-145926923221783) true).map Grid.toRows)
private def box30328_23_gram68_right : Option (Grid 12) := box30328_23_gram68_rightRows.map Grid.ofRows
private theorem box30328_23_gram68_right_eq : splitChild? row30328Orientation.signs box30328_23_gram68_run0 0 0 5 7 (-145926923221783) true = box30328_23_gram68_right := by decide +kernel

private def box30328_23_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram68_left.bind (run row30328Orientation.signs 12 0x70a5a075a0727251a0517150712072b5a1b5b2a571a5ba75))).map Grid.toRows)
private def box30328_23_gram69_run0 : Option (Grid 12) := box30328_23_gram69_run0Rows.map Grid.ofRows
private theorem box30328_23_gram69_run0_eq : (box30328_23_gram68_left.bind (run row30328Orientation.signs 12 0x70a5a075a0727251a0517150712072b5a1b5b2a571a5ba75)) = box30328_23_gram69_run0 := by decide +kernel

private theorem box30328_23_gram69_run : box30328_23_gram68_left.bind (run row30328Orientation.signs 12 0x70a5a075a0727251a0517150712072b5a1b5b2a571a5ba75) = box30328_23_gram69_run0 :=
  box30328_23_gram69_run0_eq

def box30328_23_gram69 : Tree 12 := .close 12 0x70a5a075a0727251a0517150712072b5a1b5b2a571a5ba75
private theorem box30328_23_gram69_checked : box30328_23_gram69.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram68_left = true :=
  Tree.checkToFrom_close_eq box30328_23_gram69_run (by decide +kernel)

private def box30328_23_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram68_right.bind (run row30328Orientation.signs 11 0xa075a0727251a05171507120a1b772b5b2a571a5ba75))).map Grid.toRows)
private def box30328_23_gram70_run0 : Option (Grid 12) := box30328_23_gram70_run0Rows.map Grid.ofRows
private theorem box30328_23_gram70_run0_eq : (box30328_23_gram68_right.bind (run row30328Orientation.signs 11 0xa075a0727251a05171507120a1b772b5b2a571a5ba75)) = box30328_23_gram70_run0 := by decide +kernel

private theorem box30328_23_gram70_run : box30328_23_gram68_right.bind (run row30328Orientation.signs 11 0xa075a0727251a05171507120a1b772b5b2a571a5ba75) = box30328_23_gram70_run0 :=
  box30328_23_gram70_run0_eq

def box30328_23_gram70 : Tree 12 := .close 11 0xa075a0727251a05171507120a1b772b5b2a571a5ba75
private theorem box30328_23_gram70_checked : box30328_23_gram70.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram68_right = true :=
  Tree.checkToFrom_close_eq box30328_23_gram70_run (by decide +kernel)

def box30328_23_gram68 : Tree 12 := .split 2 0x71207250 5 7 (-145926923221783) box30328_23_gram69 box30328_23_gram70
private theorem box30328_23_gram68_checked : box30328_23_gram68.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram67_left = true :=
  Tree.checkToFrom_split_eq box30328_23_gram68_run box30328_23_gram68_left_eq box30328_23_gram68_right_eq box30328_23_gram69_checked box30328_23_gram70_checked

private def box30328_23_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram67_right.bind (run row30328Orientation.signs 4 0x7120a07372507230))).map Grid.toRows)
private def box30328_23_gram71_run0 : Option (Grid 12) := box30328_23_gram71_run0Rows.map Grid.ofRows
private theorem box30328_23_gram71_run0_eq : (box30328_23_gram67_right.bind (run row30328Orientation.signs 4 0x7120a07372507230)) = box30328_23_gram71_run0 := by decide +kernel

private theorem box30328_23_gram71_run : box30328_23_gram67_right.bind (run row30328Orientation.signs 4 0x7120a07372507230) = box30328_23_gram71_run0 :=
  box30328_23_gram71_run0_eq

private def box30328_23_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram71_run0 0 0 5 7 (-145926923221783) false).map Grid.toRows)
private def box30328_23_gram71_left : Option (Grid 12) := box30328_23_gram71_leftRows.map Grid.ofRows
private theorem box30328_23_gram71_left_eq : splitChild? row30328Orientation.signs box30328_23_gram71_run0 0 0 5 7 (-145926923221783) false = box30328_23_gram71_left := by decide +kernel

private def box30328_23_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram71_run0 0 0 5 7 (-145926923221783) true).map Grid.toRows)
private def box30328_23_gram71_right : Option (Grid 12) := box30328_23_gram71_rightRows.map Grid.ofRows
private theorem box30328_23_gram71_right_eq : splitChild? row30328Orientation.signs box30328_23_gram71_run0 0 0 5 7 (-145926923221783) true = box30328_23_gram71_right := by decide +kernel

private def box30328_23_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram71_left.bind (run row30328Orientation.signs 6 0xa1b771a53270a1b5b2a5ba75))).map Grid.toRows)
private def box30328_23_gram72_run0 : Option (Grid 12) := box30328_23_gram72_run0Rows.map Grid.ofRows
private theorem box30328_23_gram72_run0_eq : (box30328_23_gram71_left.bind (run row30328Orientation.signs 6 0xa1b771a53270a1b5b2a5ba75)) = box30328_23_gram72_run0 := by decide +kernel

private theorem box30328_23_gram72_run : box30328_23_gram71_left.bind (run row30328Orientation.signs 6 0xa1b771a53270a1b5b2a5ba75) = box30328_23_gram72_run0 :=
  box30328_23_gram72_run0_eq

private def box30328_23_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram72_run0 0 0 0 5 (105745263104631) false).map Grid.toRows)
private def box30328_23_gram72_left : Option (Grid 12) := box30328_23_gram72_leftRows.map Grid.ofRows
private theorem box30328_23_gram72_left_eq : splitChild? row30328Orientation.signs box30328_23_gram72_run0 0 0 0 5 (105745263104631) false = box30328_23_gram72_left := by decide +kernel

private def box30328_23_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram72_run0 0 0 0 5 (105745263104631) true).map Grid.toRows)
private def box30328_23_gram72_right : Option (Grid 12) := box30328_23_gram72_rightRows.map Grid.ofRows
private theorem box30328_23_gram72_right_eq : splitChild? row30328Orientation.signs box30328_23_gram72_run0 0 0 0 5 (105745263104631) true = box30328_23_gram72_right := by decide +kernel

private def box30328_23_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram72_left.bind (run row30328Orientation.signs 11 0x70a5a075a051a120a0b7b052b210b0a7b052a0512150))).map Grid.toRows)
private def box30328_23_gram73_run0 : Option (Grid 12) := box30328_23_gram73_run0Rows.map Grid.ofRows
private theorem box30328_23_gram73_run0_eq : (box30328_23_gram72_left.bind (run row30328Orientation.signs 11 0x70a5a075a051a120a0b7b052b210b0a7b052a0512150)) = box30328_23_gram73_run0 := by decide +kernel

private theorem box30328_23_gram73_run : box30328_23_gram72_left.bind (run row30328Orientation.signs 11 0x70a5a075a051a120a0b7b052b210b0a7b052a0512150) = box30328_23_gram73_run0 :=
  box30328_23_gram73_run0_eq

def box30328_23_gram73 : Tree 12 := .close 11 0x70a5a075a051a120a0b7b052b210b0a7b052a0512150
private theorem box30328_23_gram73_checked : box30328_23_gram73.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram72_left = true :=
  Tree.checkToFrom_close_eq box30328_23_gram73_run (by decide +kernel)

private def box30328_23_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram72_right.bind (run row30328Orientation.signs 32 0x72517150713031b7b3a5b1a5a175a372532071207210321053a772b571a5a372a1723172b27132707120721072b571a5a120a0b7b0523120b210b0a7b052a0512150))).map Grid.toRows)
private def box30328_23_gram74_run0 : Option (Grid 12) := box30328_23_gram74_run0Rows.map Grid.ofRows
private theorem box30328_23_gram74_run0_eq : (box30328_23_gram72_right.bind (run row30328Orientation.signs 32 0x72517150713031b7b3a5b1a5a175a372532071207210321053a772b571a5a372a1723172b27132707120721072b571a5a120a0b7b0523120b210b0a7b052a0512150)) = box30328_23_gram74_run0 := by decide +kernel

private def box30328_23_gram74_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram74_run0.bind (run row30328Orientation.signs 1 0x7251))).map Grid.toRows)
private def box30328_23_gram74_run32 : Option (Grid 12) := box30328_23_gram74_run32Rows.map Grid.ofRows
private theorem box30328_23_gram74_run32_eq : (box30328_23_gram74_run0.bind (run row30328Orientation.signs 1 0x7251)) = box30328_23_gram74_run32 := by decide +kernel

private theorem box30328_23_gram74_run : box30328_23_gram72_right.bind (run row30328Orientation.signs 33 0x72517150713031b7b3a5b1a5a175a372532071207210321053a772b571a5a372a1723172b27132707120721072b571a5a120a0b7b0523120b210b0a7b052a0512150) = box30328_23_gram74_run32 :=
  run_from_eq row30328Orientation.signs 32 1 0x72517150713031b7b3a5b1a5a175a372532071207210321053a772b571a5a372a1723172b27132707120721072b571a5a120a0b7b0523120b210b0a7b052a0512150 box30328_23_gram74_run0_eq (box30328_23_gram74_run32_eq)

def box30328_23_gram74 : Tree 12 := .close 33 0x72517150713031b7b3a5b1a5a175a372532071207210321053a772b571a5a372a1723172b27132707120721072b571a5a120a0b7b0523120b210b0a7b052a0512150
private theorem box30328_23_gram74_checked : box30328_23_gram74.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram72_right = true :=
  Tree.checkToFrom_close_eq box30328_23_gram74_run (by decide +kernel)

def box30328_23_gram72 : Tree 12 := .split 6 0xa1b771a53270a1b5b2a5ba75 0 5 (105745263104631) box30328_23_gram73 box30328_23_gram74
private theorem box30328_23_gram72_checked : box30328_23_gram72.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram71_left = true :=
  Tree.checkToFrom_split_eq box30328_23_gram72_run box30328_23_gram72_left_eq box30328_23_gram72_right_eq box30328_23_gram73_checked box30328_23_gram74_checked

private def box30328_23_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram71_right.bind (run row30328Orientation.signs 10 0x50b7b0a7a075b052a051b210a1b7b0a771a5ba75))).map Grid.toRows)
private def box30328_23_gram75_run0 : Option (Grid 12) := box30328_23_gram75_run0Rows.map Grid.ofRows
private theorem box30328_23_gram75_run0_eq : (box30328_23_gram71_right.bind (run row30328Orientation.signs 10 0x50b7b0a7a075b052a051b210a1b7b0a771a5ba75)) = box30328_23_gram75_run0 := by decide +kernel

private theorem box30328_23_gram75_run : box30328_23_gram71_right.bind (run row30328Orientation.signs 10 0x50b7b0a7a075b052a051b210a1b7b0a771a5ba75) = box30328_23_gram75_run0 :=
  box30328_23_gram75_run0_eq

def box30328_23_gram75 : Tree 12 := .close 10 0x50b7b0a7a075b052a051b210a1b7b0a771a5ba75
private theorem box30328_23_gram75_checked : box30328_23_gram75.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram71_right = true :=
  Tree.checkToFrom_close_eq box30328_23_gram75_run (by decide +kernel)

def box30328_23_gram71 : Tree 12 := .split 4 0x7120a07372507230 5 7 (-145926923221783) box30328_23_gram72 box30328_23_gram75
private theorem box30328_23_gram71_checked : box30328_23_gram71.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram67_right = true :=
  Tree.checkToFrom_split_eq box30328_23_gram71_run box30328_23_gram71_left_eq box30328_23_gram71_right_eq box30328_23_gram72_checked box30328_23_gram75_checked

def box30328_23_gram67 : Tree 12 := .split 2 0xb0522150 0 7 (94359057447178) box30328_23_gram68 box30328_23_gram71
private theorem box30328_23_gram67_checked : box30328_23_gram67.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram61_right = true :=
  Tree.checkToFrom_split_eq box30328_23_gram67_run box30328_23_gram67_left_eq box30328_23_gram67_right_eq box30328_23_gram68_checked box30328_23_gram71_checked

def box30328_23_gram61 : Tree 12 := .split 3 0xa1b5b2a5ba75 0 5 (94359057447178) box30328_23_gram62 box30328_23_gram67
theorem box30328_23_gram61_checked : box30328_23_gram61.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram11_right = true :=
  Tree.checkToFrom_split_eq box30328_23_gram61_run box30328_23_gram61_left_eq box30328_23_gram61_right_eq box30328_23_gram62_checked box30328_23_gram67_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
