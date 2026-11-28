module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box21.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box21.Bounds

/-! # Gram checks for row 30328 on coherence interval 21

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_21_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram11_right.bind (run row30328Orientation.signs 2 0xa1b5ba75))).map Grid.toRows)
private def box30328_21_gram59_run0 : Option (Grid 12) := box30328_21_gram59_run0Rows.map Grid.ofRows
private theorem box30328_21_gram59_run0_eq : (box30328_21_gram11_right.bind (run row30328Orientation.signs 2 0xa1b5ba75)) = box30328_21_gram59_run0 := by decide +kernel

private theorem box30328_21_gram59_run : box30328_21_gram11_right.bind (run row30328Orientation.signs 2 0xa1b5ba75) = box30328_21_gram59_run0 :=
  box30328_21_gram59_run0_eq

private def box30328_21_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram59_run0 0 0 0 5 (93538505663265) false).map Grid.toRows)
private def box30328_21_gram59_left : Option (Grid 12) := box30328_21_gram59_leftRows.map Grid.ofRows
private theorem box30328_21_gram59_left_eq : splitChild? row30328Orientation.signs box30328_21_gram59_run0 0 0 0 5 (93538505663265) false = box30328_21_gram59_left := by decide +kernel

private def box30328_21_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram59_run0 0 0 0 5 (93538505663265) true).map Grid.toRows)
private def box30328_21_gram59_right : Option (Grid 12) := box30328_21_gram59_rightRows.map Grid.ofRows
private theorem box30328_21_gram59_right_eq : splitChild? row30328Orientation.signs box30328_21_gram59_run0 0 0 0 5 (93538505663265) true = box30328_21_gram59_right := by decide +kernel

private def box30328_21_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram59_left.bind (run row30328Orientation.signs 3 0xa052b0512150))).map Grid.toRows)
private def box30328_21_gram60_run0 : Option (Grid 12) := box30328_21_gram60_run0Rows.map Grid.ofRows
private theorem box30328_21_gram60_run0_eq : (box30328_21_gram59_left.bind (run row30328Orientation.signs 3 0xa052b0512150)) = box30328_21_gram60_run0 := by decide +kernel

private theorem box30328_21_gram60_run : box30328_21_gram59_left.bind (run row30328Orientation.signs 3 0xa052b0512150) = box30328_21_gram60_run0 :=
  box30328_21_gram60_run0_eq

private def box30328_21_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram60_run0 0 0 0 7 (93538505663265) false).map Grid.toRows)
private def box30328_21_gram60_left : Option (Grid 12) := box30328_21_gram60_leftRows.map Grid.ofRows
private theorem box30328_21_gram60_left_eq : splitChild? row30328Orientation.signs box30328_21_gram60_run0 0 0 0 7 (93538505663265) false = box30328_21_gram60_left := by decide +kernel

private def box30328_21_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram60_run0 0 0 0 7 (93538505663265) true).map Grid.toRows)
private def box30328_21_gram60_right : Option (Grid 12) := box30328_21_gram60_rightRows.map Grid.ofRows
private theorem box30328_21_gram60_right_eq : splitChild? row30328Orientation.signs box30328_21_gram60_run0 0 0 0 7 (93538505663265) true = box30328_21_gram60_right := by decide +kernel

private def box30328_21_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram60_left.bind (run row30328Orientation.signs 10 0xa075a05175b0a120a0b7b052b210b0a7a0727250))).map Grid.toRows)
private def box30328_21_gram61_run0 : Option (Grid 12) := box30328_21_gram61_run0Rows.map Grid.ofRows
private theorem box30328_21_gram61_run0_eq : (box30328_21_gram60_left.bind (run row30328Orientation.signs 10 0xa075a05175b0a120a0b7b052b210b0a7a0727250)) = box30328_21_gram61_run0 := by decide +kernel

private theorem box30328_21_gram61_run : box30328_21_gram60_left.bind (run row30328Orientation.signs 10 0xa075a05175b0a120a0b7b052b210b0a7a0727250) = box30328_21_gram61_run0 :=
  box30328_21_gram61_run0_eq

def box30328_21_gram61 : Tree 12 := .close 10 0xa075a05175b0a120a0b7b052b210b0a7a0727250
private theorem box30328_21_gram61_checked : box30328_21_gram61.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram60_left = true :=
  Tree.checkToFrom_close_eq box30328_21_gram61_run (by decide +kernel)

private def box30328_21_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram60_right.bind (run row30328Orientation.signs 4 0x7120a07272507230))).map Grid.toRows)
private def box30328_21_gram62_run0 : Option (Grid 12) := box30328_21_gram62_run0Rows.map Grid.ofRows
private theorem box30328_21_gram62_run0_eq : (box30328_21_gram60_right.bind (run row30328Orientation.signs 4 0x7120a07272507230)) = box30328_21_gram62_run0 := by decide +kernel

private theorem box30328_21_gram62_run : box30328_21_gram60_right.bind (run row30328Orientation.signs 4 0x7120a07272507230) = box30328_21_gram62_run0 :=
  box30328_21_gram62_run0_eq

private def box30328_21_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram62_run0 0 0 5 7 (-144809477712410) false).map Grid.toRows)
private def box30328_21_gram62_left : Option (Grid 12) := box30328_21_gram62_leftRows.map Grid.ofRows
private theorem box30328_21_gram62_left_eq : splitChild? row30328Orientation.signs box30328_21_gram62_run0 0 0 5 7 (-144809477712410) false = box30328_21_gram62_left := by decide +kernel

private def box30328_21_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram62_run0 0 0 5 7 (-144809477712410) true).map Grid.toRows)
private def box30328_21_gram62_right : Option (Grid 12) := box30328_21_gram62_rightRows.map Grid.ofRows
private theorem box30328_21_gram62_right_eq : splitChild? row30328Orientation.signs box30328_21_gram62_run0 0 0 5 7 (-144809477712410) true = box30328_21_gram62_right := by decide +kernel

private def box30328_21_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram62_left.bind (run row30328Orientation.signs 20 0xa07575a0a0b7a0b5b0a5a0727210b0a771a5a05172a0a1b7a0b7b0a771a5a0517120a1b5ba757250))).map Grid.toRows)
private def box30328_21_gram63_run0 : Option (Grid 12) := box30328_21_gram63_run0Rows.map Grid.ofRows
private theorem box30328_21_gram63_run0_eq : (box30328_21_gram62_left.bind (run row30328Orientation.signs 20 0xa07575a0a0b7a0b5b0a5a0727210b0a771a5a05172a0a1b7a0b7b0a771a5a0517120a1b5ba757250)) = box30328_21_gram63_run0 := by decide +kernel

private theorem box30328_21_gram63_run : box30328_21_gram62_left.bind (run row30328Orientation.signs 20 0xa07575a0a0b7a0b5b0a5a0727210b0a771a5a05172a0a1b7a0b7b0a771a5a0517120a1b5ba757250) = box30328_21_gram63_run0 :=
  box30328_21_gram63_run0_eq

def box30328_21_gram63 : Tree 12 := .close 20 0xa07575a0a0b7a0b5b0a5a0727210b0a771a5a05172a0a1b7a0b7b0a771a5a0517120a1b5ba757250
private theorem box30328_21_gram63_checked : box30328_21_gram63.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram62_left = true :=
  Tree.checkToFrom_close_eq box30328_21_gram63_run (by decide +kernel)

private def box30328_21_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram62_right.bind (run row30328Orientation.signs 8 0x70a5a075a051a1b7a0b7b0a771a5ba75))).map Grid.toRows)
private def box30328_21_gram64_run0 : Option (Grid 12) := box30328_21_gram64_run0Rows.map Grid.ofRows
private theorem box30328_21_gram64_run0_eq : (box30328_21_gram62_right.bind (run row30328Orientation.signs 8 0x70a5a075a051a1b7a0b7b0a771a5ba75)) = box30328_21_gram64_run0 := by decide +kernel

private theorem box30328_21_gram64_run : box30328_21_gram62_right.bind (run row30328Orientation.signs 8 0x70a5a075a051a1b7a0b7b0a771a5ba75) = box30328_21_gram64_run0 :=
  box30328_21_gram64_run0_eq

def box30328_21_gram64 : Tree 12 := .close 8 0x70a5a075a051a1b7a0b7b0a771a5ba75
private theorem box30328_21_gram64_checked : box30328_21_gram64.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram62_right = true :=
  Tree.checkToFrom_close_eq box30328_21_gram64_run (by decide +kernel)

def box30328_21_gram62 : Tree 12 := .split 4 0x7120a07272507230 5 7 (-144809477712410) box30328_21_gram63 box30328_21_gram64
private theorem box30328_21_gram62_checked : box30328_21_gram62.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram60_right = true :=
  Tree.checkToFrom_split_eq box30328_21_gram62_run box30328_21_gram62_left_eq box30328_21_gram62_right_eq box30328_21_gram63_checked box30328_21_gram64_checked

def box30328_21_gram60 : Tree 12 := .split 3 0xa052b0512150 0 7 (93538505663265) box30328_21_gram61 box30328_21_gram62
private theorem box30328_21_gram60_checked : box30328_21_gram60.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram59_left = true :=
  Tree.checkToFrom_split_eq box30328_21_gram60_run box30328_21_gram60_left_eq box30328_21_gram60_right_eq box30328_21_gram61_checked box30328_21_gram62_checked

private def box30328_21_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram59_right.bind (run row30328Orientation.signs 2 0x31202150))).map Grid.toRows)
private def box30328_21_gram65_run0 : Option (Grid 12) := box30328_21_gram65_run0Rows.map Grid.ofRows
private theorem box30328_21_gram65_run0_eq : (box30328_21_gram59_right.bind (run row30328Orientation.signs 2 0x31202150)) = box30328_21_gram65_run0 := by decide +kernel

private theorem box30328_21_gram65_run : box30328_21_gram59_right.bind (run row30328Orientation.signs 2 0x31202150) = box30328_21_gram65_run0 :=
  box30328_21_gram65_run0_eq

private def box30328_21_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram65_run0 0 0 0 7 (93538505663265) false).map Grid.toRows)
private def box30328_21_gram65_left : Option (Grid 12) := box30328_21_gram65_leftRows.map Grid.ofRows
private theorem box30328_21_gram65_left_eq : splitChild? row30328Orientation.signs box30328_21_gram65_run0 0 0 0 7 (93538505663265) false = box30328_21_gram65_left := by decide +kernel

private def box30328_21_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram65_run0 0 0 0 7 (93538505663265) true).map Grid.toRows)
private def box30328_21_gram65_right : Option (Grid 12) := box30328_21_gram65_rightRows.map Grid.ofRows
private theorem box30328_21_gram65_right_eq : splitChild? row30328Orientation.signs box30328_21_gram65_run0 0 0 0 7 (93538505663265) true = box30328_21_gram65_right := by decide +kernel

private def box30328_21_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram65_left.bind (run row30328Orientation.signs 2 0x71207250))).map Grid.toRows)
private def box30328_21_gram66_run0 : Option (Grid 12) := box30328_21_gram66_run0Rows.map Grid.ofRows
private theorem box30328_21_gram66_run0_eq : (box30328_21_gram65_left.bind (run row30328Orientation.signs 2 0x71207250)) = box30328_21_gram66_run0 := by decide +kernel

private theorem box30328_21_gram66_run : box30328_21_gram65_left.bind (run row30328Orientation.signs 2 0x71207250) = box30328_21_gram66_run0 :=
  box30328_21_gram66_run0_eq

private def box30328_21_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram66_run0 0 0 5 7 (-144809477712410) false).map Grid.toRows)
private def box30328_21_gram66_left : Option (Grid 12) := box30328_21_gram66_leftRows.map Grid.ofRows
private theorem box30328_21_gram66_left_eq : splitChild? row30328Orientation.signs box30328_21_gram66_run0 0 0 5 7 (-144809477712410) false = box30328_21_gram66_left := by decide +kernel

private def box30328_21_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram66_run0 0 0 5 7 (-144809477712410) true).map Grid.toRows)
private def box30328_21_gram66_right : Option (Grid 12) := box30328_21_gram66_rightRows.map Grid.ofRows
private theorem box30328_21_gram66_right_eq : splitChild? row30328Orientation.signs box30328_21_gram66_run0 0 0 5 7 (-144809477712410) true = box30328_21_gram66_right := by decide +kernel

private def box30328_21_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram66_left.bind (run row30328Orientation.signs 12 0xa075a0727251a0517150712072b5a1b5b2a571a5ba757250))).map Grid.toRows)
private def box30328_21_gram67_run0 : Option (Grid 12) := box30328_21_gram67_run0Rows.map Grid.ofRows
private theorem box30328_21_gram67_run0_eq : (box30328_21_gram66_left.bind (run row30328Orientation.signs 12 0xa075a0727251a0517150712072b5a1b5b2a571a5ba757250)) = box30328_21_gram67_run0 := by decide +kernel

private theorem box30328_21_gram67_run : box30328_21_gram66_left.bind (run row30328Orientation.signs 12 0xa075a0727251a0517150712072b5a1b5b2a571a5ba757250) = box30328_21_gram67_run0 :=
  box30328_21_gram67_run0_eq

def box30328_21_gram67 : Tree 12 := .close 12 0xa075a0727251a0517150712072b5a1b5b2a571a5ba757250
private theorem box30328_21_gram67_checked : box30328_21_gram67.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram66_left = true :=
  Tree.checkToFrom_close_eq box30328_21_gram67_run (by decide +kernel)

private def box30328_21_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram66_right.bind (run row30328Orientation.signs 11 0xa075a0727251a05171507120a1b772b5b2a571a5ba75))).map Grid.toRows)
private def box30328_21_gram68_run0 : Option (Grid 12) := box30328_21_gram68_run0Rows.map Grid.ofRows
private theorem box30328_21_gram68_run0_eq : (box30328_21_gram66_right.bind (run row30328Orientation.signs 11 0xa075a0727251a05171507120a1b772b5b2a571a5ba75)) = box30328_21_gram68_run0 := by decide +kernel

private theorem box30328_21_gram68_run : box30328_21_gram66_right.bind (run row30328Orientation.signs 11 0xa075a0727251a05171507120a1b772b5b2a571a5ba75) = box30328_21_gram68_run0 :=
  box30328_21_gram68_run0_eq

def box30328_21_gram68 : Tree 12 := .close 11 0xa075a0727251a05171507120a1b772b5b2a571a5ba75
private theorem box30328_21_gram68_checked : box30328_21_gram68.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram66_right = true :=
  Tree.checkToFrom_close_eq box30328_21_gram68_run (by decide +kernel)

def box30328_21_gram66 : Tree 12 := .split 2 0x71207250 5 7 (-144809477712410) box30328_21_gram67 box30328_21_gram68
private theorem box30328_21_gram66_checked : box30328_21_gram66.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram65_left = true :=
  Tree.checkToFrom_split_eq box30328_21_gram66_run box30328_21_gram66_left_eq box30328_21_gram66_right_eq box30328_21_gram67_checked box30328_21_gram68_checked

private def box30328_21_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram65_right.bind (run row30328Orientation.signs 16 0xa1b771a5a1b771a5a1b771a5a1b771a5a1b771a5712072a6a073a67272507230))).map Grid.toRows)
private def box30328_21_gram69_run0 : Option (Grid 12) := box30328_21_gram69_run0Rows.map Grid.ofRows
private theorem box30328_21_gram69_run0_eq : (box30328_21_gram65_right.bind (run row30328Orientation.signs 16 0xa1b771a5a1b771a5a1b771a5a1b771a5a1b771a5712072a6a073a67272507230)) = box30328_21_gram69_run0 := by decide +kernel

private theorem box30328_21_gram69_run : box30328_21_gram65_right.bind (run row30328Orientation.signs 16 0xa1b771a5a1b771a5a1b771a5a1b771a5a1b771a5712072a6a073a67272507230) = box30328_21_gram69_run0 :=
  box30328_21_gram69_run0_eq

private def box30328_21_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram69_run0 0 0 5 7 (-144809477712410) false).map Grid.toRows)
private def box30328_21_gram69_left : Option (Grid 12) := box30328_21_gram69_leftRows.map Grid.ofRows
private theorem box30328_21_gram69_left_eq : splitChild? row30328Orientation.signs box30328_21_gram69_run0 0 0 5 7 (-144809477712410) false = box30328_21_gram69_left := by decide +kernel

private def box30328_21_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram69_run0 0 0 5 7 (-144809477712410) true).map Grid.toRows)
private def box30328_21_gram69_right : Option (Grid 12) := box30328_21_gram69_rightRows.map Grid.ofRows
private theorem box30328_21_gram69_right_eq : splitChild? row30328Orientation.signs box30328_21_gram69_run0 0 0 5 7 (-144809477712410) true = box30328_21_gram69_right := by decide +kernel

private def box30328_21_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram69_left.bind (run row30328Orientation.signs 32 0x705353705320321053b731b7b3a5b1a5a1752175a372507132a0532071207210321053a7a2b572b571a5b275a175a3723172a072a05132707210a1b7b2a772b571a5a1207120b2107210a0b7b0a772b571a5b052a051a120a0b7b2a7b052b2107210b0a771a5b052a051a1b772b5b2a571a5ba75))).map Grid.toRows)
private def box30328_21_gram70_run0 : Option (Grid 12) := box30328_21_gram70_run0Rows.map Grid.ofRows
private theorem box30328_21_gram70_run0_eq : (box30328_21_gram69_left.bind (run row30328Orientation.signs 32 0x705353705320321053b731b7b3a5b1a5a1752175a372507132a0532071207210321053a7a2b572b571a5b275a175a3723172a072a05132707210a1b7b2a772b571a5a1207120b2107210a0b7b0a772b571a5b052a051a120a0b7b2a7b052b2107210b0a771a5b052a051a1b772b5b2a571a5ba75)) = box30328_21_gram70_run0 := by decide +kernel

private def box30328_21_gram70_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram70_run0.bind (run row30328Orientation.signs 26 0x705353705320321053b731b7b3a5b1a5a1752175a372507132a0532071207210321053a7a2b572b571a5b275a175a3723172a072))).map Grid.toRows)
private def box30328_21_gram70_run32 : Option (Grid 12) := box30328_21_gram70_run32Rows.map Grid.ofRows
private theorem box30328_21_gram70_run32_eq : (box30328_21_gram70_run0.bind (run row30328Orientation.signs 26 0x705353705320321053b731b7b3a5b1a5a1752175a372507132a0532071207210321053a7a2b572b571a5b275a175a3723172a072)) = box30328_21_gram70_run32 := by decide +kernel

private theorem box30328_21_gram70_run : box30328_21_gram69_left.bind (run row30328Orientation.signs 58 0x705353705320321053b731b7b3a5b1a5a1752175a372507132a0532071207210321053a7a2b572b571a5b275a175a3723172a072a05132707210a1b7b2a772b571a5a1207120b2107210a0b7b0a772b571a5b052a051a120a0b7b2a7b052b2107210b0a771a5b052a051a1b772b5b2a571a5ba75) = box30328_21_gram70_run32 :=
  run_from_eq row30328Orientation.signs 32 26 0x705353705320321053b731b7b3a5b1a5a1752175a372507132a0532071207210321053a7a2b572b571a5b275a175a3723172a072a05132707210a1b7b2a772b571a5a1207120b2107210a0b7b0a772b571a5b052a051a120a0b7b2a7b052b2107210b0a771a5b052a051a1b772b5b2a571a5ba75 box30328_21_gram70_run0_eq (box30328_21_gram70_run32_eq)

def box30328_21_gram70 : Tree 12 := .close 58 0x705353705320321053b731b7b3a5b1a5a1752175a372507132a0532071207210321053a7a2b572b571a5b275a175a3723172a072a05132707210a1b7b2a772b571a5a1207120b2107210a0b7b0a772b571a5b052a051a120a0b7b2a7b052b2107210b0a771a5b052a051a1b772b5b2a571a5ba75
private theorem box30328_21_gram70_checked : box30328_21_gram70.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram69_left = true :=
  Tree.checkToFrom_close_eq box30328_21_gram70_run (by decide +kernel)

private def box30328_21_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram69_right.bind (run row30328Orientation.signs 9 0x50b7b0a7a075b052a051b210a1b7b0a7ba75))).map Grid.toRows)
private def box30328_21_gram71_run0 : Option (Grid 12) := box30328_21_gram71_run0Rows.map Grid.ofRows
private theorem box30328_21_gram71_run0_eq : (box30328_21_gram69_right.bind (run row30328Orientation.signs 9 0x50b7b0a7a075b052a051b210a1b7b0a7ba75)) = box30328_21_gram71_run0 := by decide +kernel

private theorem box30328_21_gram71_run : box30328_21_gram69_right.bind (run row30328Orientation.signs 9 0x50b7b0a7a075b052a051b210a1b7b0a7ba75) = box30328_21_gram71_run0 :=
  box30328_21_gram71_run0_eq

def box30328_21_gram71 : Tree 12 := .close 9 0x50b7b0a7a075b052a051b210a1b7b0a7ba75
private theorem box30328_21_gram71_checked : box30328_21_gram71.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram69_right = true :=
  Tree.checkToFrom_close_eq box30328_21_gram71_run (by decide +kernel)

def box30328_21_gram69 : Tree 12 := .split 16 0xa1b771a5a1b771a5a1b771a5a1b771a5a1b771a5712072a6a073a67272507230 5 7 (-144809477712410) box30328_21_gram70 box30328_21_gram71
private theorem box30328_21_gram69_checked : box30328_21_gram69.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram65_right = true :=
  Tree.checkToFrom_split_eq box30328_21_gram69_run box30328_21_gram69_left_eq box30328_21_gram69_right_eq box30328_21_gram70_checked box30328_21_gram71_checked

def box30328_21_gram65 : Tree 12 := .split 2 0x31202150 0 7 (93538505663265) box30328_21_gram66 box30328_21_gram69
private theorem box30328_21_gram65_checked : box30328_21_gram65.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram59_right = true :=
  Tree.checkToFrom_split_eq box30328_21_gram65_run box30328_21_gram65_left_eq box30328_21_gram65_right_eq box30328_21_gram66_checked box30328_21_gram69_checked

def box30328_21_gram59 : Tree 12 := .split 2 0xa1b5ba75 0 5 (93538505663265) box30328_21_gram60 box30328_21_gram65
theorem box30328_21_gram59_checked : box30328_21_gram59.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram11_right = true :=
  Tree.checkToFrom_split_eq box30328_21_gram59_run box30328_21_gram59_left_eq box30328_21_gram59_right_eq box30328_21_gram60_checked box30328_21_gram65_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
