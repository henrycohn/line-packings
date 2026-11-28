module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box13.Bounds

/-! # Gram checks for row 11439 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box11439_13_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_13_gram3_right.bind (run row11439Orientation.signs 1 0x4053))).map Grid.toRows)
private def box11439_13_gram59_run0 : Option (Grid 12) := box11439_13_gram59_run0Rows.map Grid.ofRows
private theorem box11439_13_gram59_run0_eq : (box11439_13_gram3_right.bind (run row11439Orientation.signs 1 0x4053)) = box11439_13_gram59_run0 := by decide +kernel

private theorem box11439_13_gram59_run : box11439_13_gram3_right.bind (run row11439Orientation.signs 1 0x4053) = box11439_13_gram59_run0 :=
  box11439_13_gram59_run0_eq

private def box11439_13_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_13_gram59_run0 0 0 3 10 (-163640562402262) false).map Grid.toRows)
private def box11439_13_gram59_left : Option (Grid 12) := box11439_13_gram59_leftRows.map Grid.ofRows
private theorem box11439_13_gram59_left_eq : splitChild? row11439Orientation.signs box11439_13_gram59_run0 0 0 3 10 (-163640562402262) false = box11439_13_gram59_left := by decide +kernel

private def box11439_13_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_13_gram59_run0 0 0 3 10 (-163640562402262) true).map Grid.toRows)
private def box11439_13_gram59_right : Option (Grid 12) := box11439_13_gram59_rightRows.map Grid.ofRows
private theorem box11439_13_gram59_right_eq : splitChild? row11439Orientation.signs box11439_13_gram59_run0 0 0 3 10 (-163640562402262) true = box11439_13_gram59_right := by decide +kernel

private def box11439_13_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_13_gram59_left.bind (run row11439Orientation.signs 4 0x5072708387a3a753))).map Grid.toRows)
private def box11439_13_gram60_run0 : Option (Grid 12) := box11439_13_gram60_run0Rows.map Grid.ofRows
private theorem box11439_13_gram60_run0_eq : (box11439_13_gram59_left.bind (run row11439Orientation.signs 4 0x5072708387a3a753)) = box11439_13_gram60_run0 := by decide +kernel

private theorem box11439_13_gram60_run : box11439_13_gram59_left.bind (run row11439Orientation.signs 4 0x5072708387a3a753) = box11439_13_gram60_run0 :=
  box11439_13_gram60_run0_eq

private def box11439_13_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_13_gram60_run0 0 0 3 5 (-71452509214338) false).map Grid.toRows)
private def box11439_13_gram60_left : Option (Grid 12) := box11439_13_gram60_leftRows.map Grid.ofRows
private theorem box11439_13_gram60_left_eq : splitChild? row11439Orientation.signs box11439_13_gram60_run0 0 0 3 5 (-71452509214338) false = box11439_13_gram60_left := by decide +kernel

private def box11439_13_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_13_gram60_run0 0 0 3 5 (-71452509214338) true).map Grid.toRows)
private def box11439_13_gram60_right : Option (Grid 12) := box11439_13_gram60_rightRows.map Grid.ofRows
private theorem box11439_13_gram60_right_eq : splitChild? row11439Orientation.signs box11439_13_gram60_run0 0 0 3 5 (-71452509214338) true = box11439_13_gram60_right := by decide +kernel

private def box11439_13_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_13_gram60_left.bind (run row11439Orientation.signs 3 0xa38585a38530))).map Grid.toRows)
private def box11439_13_gram61_run0 : Option (Grid 12) := box11439_13_gram61_run0Rows.map Grid.ofRows
private theorem box11439_13_gram61_run0_eq : (box11439_13_gram60_left.bind (run row11439Orientation.signs 3 0xa38585a38530)) = box11439_13_gram61_run0 := by decide +kernel

private theorem box11439_13_gram61_run : box11439_13_gram60_left.bind (run row11439Orientation.signs 3 0xa38585a38530) = box11439_13_gram61_run0 :=
  box11439_13_gram61_run0_eq

def box11439_13_gram61 : Tree 12 := .close 3 0xa38585a38530
private theorem box11439_13_gram61_checked : box11439_13_gram61.checkToFrom row11439Orientation.signs (fun _ => false) box11439_13_gram60_left = true :=
  Tree.checkToFrom_close_eq box11439_13_gram61_run (by decide +kernel)

private theorem box11439_13_gram62_run : box11439_13_gram60_right.bind (run row11439Orientation.signs 0 0x0) = box11439_13_gram60_right :=
  run_from_zero row11439Orientation.signs 0 box11439_13_gram60_right

private def box11439_13_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_13_gram60_right 0 0 0 5 (147420881900992) false).map Grid.toRows)
private def box11439_13_gram62_left : Option (Grid 12) := box11439_13_gram62_leftRows.map Grid.ofRows
private theorem box11439_13_gram62_left_eq : splitChild? row11439Orientation.signs box11439_13_gram60_right 0 0 0 5 (147420881900992) false = box11439_13_gram62_left := by decide +kernel

private def box11439_13_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_13_gram60_right 0 0 0 5 (147420881900992) true).map Grid.toRows)
private def box11439_13_gram62_right : Option (Grid 12) := box11439_13_gram62_rightRows.map Grid.ofRows
private theorem box11439_13_gram62_right_eq : splitChild? row11439Orientation.signs box11439_13_gram60_right 0 0 0 5 (147420881900992) true = box11439_13_gram62_right := by decide +kernel

private theorem box11439_13_gram63_run : box11439_13_gram62_left.bind (run row11439Orientation.signs 0 0x0) = box11439_13_gram62_left :=
  run_from_zero row11439Orientation.signs 0 box11439_13_gram62_left

private def box11439_13_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_13_gram62_left 0 0 3 10 (-186300274118918) false).map Grid.toRows)
private def box11439_13_gram63_left : Option (Grid 12) := box11439_13_gram63_leftRows.map Grid.ofRows
private theorem box11439_13_gram63_left_eq : splitChild? row11439Orientation.signs box11439_13_gram62_left 0 0 3 10 (-186300274118918) false = box11439_13_gram63_left := by decide +kernel

private def box11439_13_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_13_gram62_left 0 0 3 10 (-186300274118918) true).map Grid.toRows)
private def box11439_13_gram63_right : Option (Grid 12) := box11439_13_gram63_rightRows.map Grid.ofRows
private theorem box11439_13_gram63_right_eq : splitChild? row11439Orientation.signs box11439_13_gram62_left 0 0 3 10 (-186300274118918) true = box11439_13_gram63_right := by decide +kernel

private def box11439_13_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_13_gram63_left.bind (run row11439Orientation.signs 2 0xa076a753))).map Grid.toRows)
private def box11439_13_gram64_run0 : Option (Grid 12) := box11439_13_gram64_run0Rows.map Grid.ofRows
private theorem box11439_13_gram64_run0_eq : (box11439_13_gram63_left.bind (run row11439Orientation.signs 2 0xa076a753)) = box11439_13_gram64_run0 := by decide +kernel

private theorem box11439_13_gram64_run : box11439_13_gram63_left.bind (run row11439Orientation.signs 2 0xa076a753) = box11439_13_gram64_run0 :=
  box11439_13_gram64_run0_eq

def box11439_13_gram64 : Tree 12 := .close 2 0xa076a753
private theorem box11439_13_gram64_checked : box11439_13_gram64.checkToFrom row11439Orientation.signs (fun _ => false) box11439_13_gram63_left = true :=
  Tree.checkToFrom_close_eq box11439_13_gram64_run (by decide +kernel)

private theorem box11439_13_gram65_run : box11439_13_gram63_right.bind (run row11439Orientation.signs 0 0x0) = box11439_13_gram63_right :=
  run_from_zero row11439Orientation.signs 0 box11439_13_gram63_right

private def box11439_13_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_13_gram63_right 0 0 3 5 (-50594021456306) false).map Grid.toRows)
private def box11439_13_gram65_left : Option (Grid 12) := box11439_13_gram65_leftRows.map Grid.ofRows
private theorem box11439_13_gram65_left_eq : splitChild? row11439Orientation.signs box11439_13_gram63_right 0 0 3 5 (-50594021456306) false = box11439_13_gram65_left := by decide +kernel

private def box11439_13_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_13_gram63_right 0 0 3 5 (-50594021456306) true).map Grid.toRows)
private def box11439_13_gram65_right : Option (Grid 12) := box11439_13_gram65_rightRows.map Grid.ofRows
private theorem box11439_13_gram65_right_eq : splitChild? row11439Orientation.signs box11439_13_gram63_right 0 0 3 5 (-50594021456306) true = box11439_13_gram65_right := by decide +kernel

private def box11439_13_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_13_gram65_left.bind (run row11439Orientation.signs 2 0x53a88530))).map Grid.toRows)
private def box11439_13_gram66_run0 : Option (Grid 12) := box11439_13_gram66_run0Rows.map Grid.ofRows
private theorem box11439_13_gram66_run0_eq : (box11439_13_gram65_left.bind (run row11439Orientation.signs 2 0x53a88530)) = box11439_13_gram66_run0 := by decide +kernel

private theorem box11439_13_gram66_run : box11439_13_gram65_left.bind (run row11439Orientation.signs 2 0x53a88530) = box11439_13_gram66_run0 :=
  box11439_13_gram66_run0_eq

def box11439_13_gram66 : Tree 12 := .close 2 0x53a88530
private theorem box11439_13_gram66_checked : box11439_13_gram66.checkToFrom row11439Orientation.signs (fun _ => false) box11439_13_gram65_left = true :=
  Tree.checkToFrom_close_eq box11439_13_gram66_run (by decide +kernel)

private def box11439_13_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_13_gram65_right.bind (run row11439Orientation.signs 2 0xa076a753))).map Grid.toRows)
private def box11439_13_gram67_run0 : Option (Grid 12) := box11439_13_gram67_run0Rows.map Grid.ofRows
private theorem box11439_13_gram67_run0_eq : (box11439_13_gram65_right.bind (run row11439Orientation.signs 2 0xa076a753)) = box11439_13_gram67_run0 := by decide +kernel

private theorem box11439_13_gram67_run : box11439_13_gram65_right.bind (run row11439Orientation.signs 2 0xa076a753) = box11439_13_gram67_run0 :=
  box11439_13_gram67_run0_eq

def box11439_13_gram67 : Tree 12 := .close 2 0xa076a753
private theorem box11439_13_gram67_checked : box11439_13_gram67.checkToFrom row11439Orientation.signs (fun _ => false) box11439_13_gram65_right = true :=
  Tree.checkToFrom_close_eq box11439_13_gram67_run (by decide +kernel)

def box11439_13_gram65 : Tree 12 := .split 0 0x0 3 5 (-50594021456306) box11439_13_gram66 box11439_13_gram67
private theorem box11439_13_gram65_checked : box11439_13_gram65.checkToFrom row11439Orientation.signs (fun _ => false) box11439_13_gram63_right = true :=
  Tree.checkToFrom_split_eq box11439_13_gram65_run box11439_13_gram65_left_eq box11439_13_gram65_right_eq box11439_13_gram66_checked box11439_13_gram67_checked

def box11439_13_gram63 : Tree 12 := .split 0 0x0 3 10 (-186300274118918) box11439_13_gram64 box11439_13_gram65
private theorem box11439_13_gram63_checked : box11439_13_gram63.checkToFrom row11439Orientation.signs (fun _ => false) box11439_13_gram62_left = true :=
  Tree.checkToFrom_split_eq box11439_13_gram63_run box11439_13_gram63_left_eq box11439_13_gram63_right_eq box11439_13_gram64_checked box11439_13_gram65_checked

private def box11439_13_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_13_gram62_right.bind (run row11439Orientation.signs 1 0x7150))).map Grid.toRows)
private def box11439_13_gram68_run0 : Option (Grid 12) := box11439_13_gram68_run0Rows.map Grid.ofRows
private theorem box11439_13_gram68_run0_eq : (box11439_13_gram62_right.bind (run row11439Orientation.signs 1 0x7150)) = box11439_13_gram68_run0 := by decide +kernel

private theorem box11439_13_gram68_run : box11439_13_gram62_right.bind (run row11439Orientation.signs 1 0x7150) = box11439_13_gram68_run0 :=
  box11439_13_gram68_run0_eq

def box11439_13_gram68 : Tree 12 := .close 1 0x7150
private theorem box11439_13_gram68_checked : box11439_13_gram68.checkToFrom row11439Orientation.signs (fun _ => false) box11439_13_gram62_right = true :=
  Tree.checkToFrom_close_eq box11439_13_gram68_run (by decide +kernel)

def box11439_13_gram62 : Tree 12 := .split 0 0x0 0 5 (147420881900992) box11439_13_gram63 box11439_13_gram68
private theorem box11439_13_gram62_checked : box11439_13_gram62.checkToFrom row11439Orientation.signs (fun _ => false) box11439_13_gram60_right = true :=
  Tree.checkToFrom_split_eq box11439_13_gram62_run box11439_13_gram62_left_eq box11439_13_gram62_right_eq box11439_13_gram63_checked box11439_13_gram68_checked

def box11439_13_gram60 : Tree 12 := .split 4 0x5072708387a3a753 3 5 (-71452509214338) box11439_13_gram61 box11439_13_gram62
private theorem box11439_13_gram60_checked : box11439_13_gram60.checkToFrom row11439Orientation.signs (fun _ => false) box11439_13_gram59_left = true :=
  Tree.checkToFrom_split_eq box11439_13_gram60_run box11439_13_gram60_left_eq box11439_13_gram60_right_eq box11439_13_gram61_checked box11439_13_gram62_checked

private def box11439_13_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_13_gram59_right.bind (run row11439Orientation.signs 2 0x40314310))).map Grid.toRows)
private def box11439_13_gram69_run0 : Option (Grid 12) := box11439_13_gram69_run0Rows.map Grid.ofRows
private theorem box11439_13_gram69_run0_eq : (box11439_13_gram59_right.bind (run row11439Orientation.signs 2 0x40314310)) = box11439_13_gram69_run0 := by decide +kernel

private theorem box11439_13_gram69_run : box11439_13_gram59_right.bind (run row11439Orientation.signs 2 0x40314310) = box11439_13_gram69_run0 :=
  box11439_13_gram69_run0_eq

private def box11439_13_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_13_gram69_run0 0 0 3 5 (-71452509214338) false).map Grid.toRows)
private def box11439_13_gram69_left : Option (Grid 12) := box11439_13_gram69_leftRows.map Grid.ofRows
private theorem box11439_13_gram69_left_eq : splitChild? row11439Orientation.signs box11439_13_gram69_run0 0 0 3 5 (-71452509214338) false = box11439_13_gram69_left := by decide +kernel

private def box11439_13_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_13_gram69_run0 0 0 3 5 (-71452509214338) true).map Grid.toRows)
private def box11439_13_gram69_right : Option (Grid 12) := box11439_13_gram69_rightRows.map Grid.ofRows
private theorem box11439_13_gram69_right_eq : splitChild? row11439Orientation.signs box11439_13_gram69_run0 0 0 3 5 (-71452509214338) true = box11439_13_gram69_right := by decide +kernel

private def box11439_13_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_13_gram69_left.bind (run row11439Orientation.signs 3 0x513053a88530))).map Grid.toRows)
private def box11439_13_gram70_run0 : Option (Grid 12) := box11439_13_gram70_run0Rows.map Grid.ofRows
private theorem box11439_13_gram70_run0_eq : (box11439_13_gram69_left.bind (run row11439Orientation.signs 3 0x513053a88530)) = box11439_13_gram70_run0 := by decide +kernel

private theorem box11439_13_gram70_run : box11439_13_gram69_left.bind (run row11439Orientation.signs 3 0x513053a88530) = box11439_13_gram70_run0 :=
  box11439_13_gram70_run0_eq

def box11439_13_gram70 : Tree 12 := .close 3 0x513053a88530
private theorem box11439_13_gram70_checked : box11439_13_gram70.checkToFrom row11439Orientation.signs (fun _ => false) box11439_13_gram69_left = true :=
  Tree.checkToFrom_close_eq box11439_13_gram70_run (by decide +kernel)

private def box11439_13_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_13_gram69_right.bind (run row11439Orientation.signs 1 0x7053))).map Grid.toRows)
private def box11439_13_gram71_run0 : Option (Grid 12) := box11439_13_gram71_run0Rows.map Grid.ofRows
private theorem box11439_13_gram71_run0_eq : (box11439_13_gram69_right.bind (run row11439Orientation.signs 1 0x7053)) = box11439_13_gram71_run0 := by decide +kernel

private theorem box11439_13_gram71_run : box11439_13_gram69_right.bind (run row11439Orientation.signs 1 0x7053) = box11439_13_gram71_run0 :=
  box11439_13_gram71_run0_eq

private def box11439_13_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_13_gram71_run0 0 0 0 5 (156870775212408) false).map Grid.toRows)
private def box11439_13_gram71_left : Option (Grid 12) := box11439_13_gram71_leftRows.map Grid.ofRows
private theorem box11439_13_gram71_left_eq : splitChild? row11439Orientation.signs box11439_13_gram71_run0 0 0 0 5 (156870775212408) false = box11439_13_gram71_left := by decide +kernel

private def box11439_13_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_13_gram71_run0 0 0 0 5 (156870775212408) true).map Grid.toRows)
private def box11439_13_gram71_right : Option (Grid 12) := box11439_13_gram71_rightRows.map Grid.ofRows
private theorem box11439_13_gram71_right_eq : splitChild? row11439Orientation.signs box11439_13_gram71_run0 0 0 0 5 (156870775212408) true = box11439_13_gram71_right := by decide +kernel

private theorem box11439_13_gram72_run : box11439_13_gram71_left.bind (run row11439Orientation.signs 0 0x0) = box11439_13_gram71_left :=
  run_from_zero row11439Orientation.signs 0 box11439_13_gram71_left

private def box11439_13_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_13_gram71_left 0 0 3 10 (-140980850685607) false).map Grid.toRows)
private def box11439_13_gram72_left : Option (Grid 12) := box11439_13_gram72_leftRows.map Grid.ofRows
private theorem box11439_13_gram72_left_eq : splitChild? row11439Orientation.signs box11439_13_gram71_left 0 0 3 10 (-140980850685607) false = box11439_13_gram72_left := by decide +kernel

private def box11439_13_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_13_gram71_left 0 0 3 10 (-140980850685607) true).map Grid.toRows)
private def box11439_13_gram72_right : Option (Grid 12) := box11439_13_gram72_rightRows.map Grid.ofRows
private theorem box11439_13_gram72_right_eq : splitChild? row11439Orientation.signs box11439_13_gram71_left 0 0 3 10 (-140980850685607) true = box11439_13_gram72_right := by decide +kernel

private def box11439_13_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_13_gram72_left.bind (run row11439Orientation.signs 9 0xa052a183a07370838170a27676a587a3a753))).map Grid.toRows)
private def box11439_13_gram73_run0 : Option (Grid 12) := box11439_13_gram73_run0Rows.map Grid.ofRows
private theorem box11439_13_gram73_run0_eq : (box11439_13_gram72_left.bind (run row11439Orientation.signs 9 0xa052a183a07370838170a27676a587a3a753)) = box11439_13_gram73_run0 := by decide +kernel

private theorem box11439_13_gram73_run : box11439_13_gram72_left.bind (run row11439Orientation.signs 9 0xa052a183a07370838170a27676a587a3a753) = box11439_13_gram73_run0 :=
  box11439_13_gram73_run0_eq

private def box11439_13_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_13_gram73_run0 0 0 3 5 (-49567400658333) false).map Grid.toRows)
private def box11439_13_gram73_left : Option (Grid 12) := box11439_13_gram73_leftRows.map Grid.ofRows
private theorem box11439_13_gram73_left_eq : splitChild? row11439Orientation.signs box11439_13_gram73_run0 0 0 3 5 (-49567400658333) false = box11439_13_gram73_left := by decide +kernel

private def box11439_13_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_13_gram73_run0 0 0 3 5 (-49567400658333) true).map Grid.toRows)
private def box11439_13_gram73_right : Option (Grid 12) := box11439_13_gram73_rightRows.map Grid.ofRows
private theorem box11439_13_gram73_right_eq : splitChild? row11439Orientation.signs box11439_13_gram73_run0 0 0 3 5 (-49567400658333) true = box11439_13_gram73_right := by decide +kernel

private def box11439_13_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_13_gram73_left.bind (run row11439Orientation.signs 13 0x805282508240823082a542503240431085a3405340a142508530))).map Grid.toRows)
private def box11439_13_gram74_run0 : Option (Grid 12) := box11439_13_gram74_run0Rows.map Grid.ofRows
private theorem box11439_13_gram74_run0_eq : (box11439_13_gram73_left.bind (run row11439Orientation.signs 13 0x805282508240823082a542503240431085a3405340a142508530)) = box11439_13_gram74_run0 := by decide +kernel

private theorem box11439_13_gram74_run : box11439_13_gram73_left.bind (run row11439Orientation.signs 13 0x805282508240823082a542503240431085a3405340a142508530) = box11439_13_gram74_run0 :=
  box11439_13_gram74_run0_eq

def box11439_13_gram74 : Tree 12 := .close 13 0x805282508240823082a542503240431085a3405340a142508530
private theorem box11439_13_gram74_checked : box11439_13_gram74.checkToFrom row11439Orientation.signs (fun _ => false) box11439_13_gram73_left = true :=
  Tree.checkToFrom_close_eq box11439_13_gram74_run (by decide +kernel)

private def box11439_13_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_13_gram73_right.bind (run row11439Orientation.signs 2 0xa076a753))).map Grid.toRows)
private def box11439_13_gram75_run0 : Option (Grid 12) := box11439_13_gram75_run0Rows.map Grid.ofRows
private theorem box11439_13_gram75_run0_eq : (box11439_13_gram73_right.bind (run row11439Orientation.signs 2 0xa076a753)) = box11439_13_gram75_run0 := by decide +kernel

private theorem box11439_13_gram75_run : box11439_13_gram73_right.bind (run row11439Orientation.signs 2 0xa076a753) = box11439_13_gram75_run0 :=
  box11439_13_gram75_run0_eq

def box11439_13_gram75 : Tree 12 := .close 2 0xa076a753
private theorem box11439_13_gram75_checked : box11439_13_gram75.checkToFrom row11439Orientation.signs (fun _ => false) box11439_13_gram73_right = true :=
  Tree.checkToFrom_close_eq box11439_13_gram75_run (by decide +kernel)

def box11439_13_gram73 : Tree 12 := .split 9 0xa052a183a07370838170a27676a587a3a753 3 5 (-49567400658333) box11439_13_gram74 box11439_13_gram75
private theorem box11439_13_gram73_checked : box11439_13_gram73.checkToFrom row11439Orientation.signs (fun _ => false) box11439_13_gram72_left = true :=
  Tree.checkToFrom_split_eq box11439_13_gram73_run box11439_13_gram73_left_eq box11439_13_gram73_right_eq box11439_13_gram74_checked box11439_13_gram75_checked

private def box11439_13_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_13_gram72_right.bind (run row11439Orientation.signs 3 0x708387a385a3))).map Grid.toRows)
private def box11439_13_gram76_run0 : Option (Grid 12) := box11439_13_gram76_run0Rows.map Grid.ofRows
private theorem box11439_13_gram76_run0_eq : (box11439_13_gram72_right.bind (run row11439Orientation.signs 3 0x708387a385a3)) = box11439_13_gram76_run0 := by decide +kernel

private theorem box11439_13_gram76_run : box11439_13_gram72_right.bind (run row11439Orientation.signs 3 0x708387a385a3) = box11439_13_gram76_run0 :=
  box11439_13_gram76_run0_eq

private def box11439_13_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_13_gram76_run0 0 0 3 5 (-49567400658333) false).map Grid.toRows)
private def box11439_13_gram76_left : Option (Grid 12) := box11439_13_gram76_leftRows.map Grid.ofRows
private theorem box11439_13_gram76_left_eq : splitChild? row11439Orientation.signs box11439_13_gram76_run0 0 0 3 5 (-49567400658333) false = box11439_13_gram76_left := by decide +kernel

private def box11439_13_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_13_gram76_run0 0 0 3 5 (-49567400658333) true).map Grid.toRows)
private def box11439_13_gram76_right : Option (Grid 12) := box11439_13_gram76_rightRows.map Grid.ofRows
private theorem box11439_13_gram76_right_eq : splitChild? row11439Orientation.signs box11439_13_gram76_run0 0 0 3 5 (-49567400658333) true = box11439_13_gram76_right := by decide +kernel

private def box11439_13_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_13_gram76_left.bind (run row11439Orientation.signs 32 0x50a880a3a0835082a052805282718231a240853082308130213082a532a550838053a243a043a05240313270817042504310a27676a585a37083a7538753425370534053403143508530))).map Grid.toRows)
private def box11439_13_gram77_run0 : Option (Grid 12) := box11439_13_gram77_run0Rows.map Grid.ofRows
private theorem box11439_13_gram77_run0_eq : (box11439_13_gram76_left.bind (run row11439Orientation.signs 32 0x50a880a3a0835082a052805282718231a240853082308130213082a532a550838053a243a043a05240313270817042504310a27676a585a37083a7538753425370534053403143508530)) = box11439_13_gram77_run0 := by decide +kernel

private def box11439_13_gram77_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_13_gram77_run0.bind (run row11439Orientation.signs 5 0x50a880a3a0835082a052))).map Grid.toRows)
private def box11439_13_gram77_run32 : Option (Grid 12) := box11439_13_gram77_run32Rows.map Grid.ofRows
private theorem box11439_13_gram77_run32_eq : (box11439_13_gram77_run0.bind (run row11439Orientation.signs 5 0x50a880a3a0835082a052)) = box11439_13_gram77_run32 := by decide +kernel

private theorem box11439_13_gram77_run : box11439_13_gram76_left.bind (run row11439Orientation.signs 37 0x50a880a3a0835082a052805282718231a240853082308130213082a532a550838053a243a043a05240313270817042504310a27676a585a37083a7538753425370534053403143508530) = box11439_13_gram77_run32 :=
  run_from_eq row11439Orientation.signs 32 5 0x50a880a3a0835082a052805282718231a240853082308130213082a532a550838053a243a043a05240313270817042504310a27676a585a37083a7538753425370534053403143508530 box11439_13_gram77_run0_eq (box11439_13_gram77_run32_eq)

def box11439_13_gram77 : Tree 12 := .close 37 0x50a880a3a0835082a052805282718231a240853082308130213082a532a550838053a243a043a05240313270817042504310a27676a585a37083a7538753425370534053403143508530
private theorem box11439_13_gram77_checked : box11439_13_gram77.checkToFrom row11439Orientation.signs (fun _ => false) box11439_13_gram76_left = true :=
  Tree.checkToFrom_close_eq box11439_13_gram77_run (by decide +kernel)

private def box11439_13_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_13_gram76_right.bind (run row11439Orientation.signs 23 0x312021a4a453a2534253a15251323241213043204210425340a13241213032a5a183a0528170a276a073a7537053))).map Grid.toRows)
private def box11439_13_gram78_run0 : Option (Grid 12) := box11439_13_gram78_run0Rows.map Grid.ofRows
private theorem box11439_13_gram78_run0_eq : (box11439_13_gram76_right.bind (run row11439Orientation.signs 23 0x312021a4a453a2534253a15251323241213043204210425340a13241213032a5a183a0528170a276a073a7537053)) = box11439_13_gram78_run0 := by decide +kernel

private theorem box11439_13_gram78_run : box11439_13_gram76_right.bind (run row11439Orientation.signs 23 0x312021a4a453a2534253a15251323241213043204210425340a13241213032a5a183a0528170a276a073a7537053) = box11439_13_gram78_run0 :=
  box11439_13_gram78_run0_eq

def box11439_13_gram78 : Tree 12 := .close 23 0x312021a4a453a2534253a15251323241213043204210425340a13241213032a5a183a0528170a276a073a7537053
private theorem box11439_13_gram78_checked : box11439_13_gram78.checkToFrom row11439Orientation.signs (fun _ => false) box11439_13_gram76_right = true :=
  Tree.checkToFrom_close_eq box11439_13_gram78_run (by decide +kernel)

def box11439_13_gram76 : Tree 12 := .split 3 0x708387a385a3 3 5 (-49567400658333) box11439_13_gram77 box11439_13_gram78
private theorem box11439_13_gram76_checked : box11439_13_gram76.checkToFrom row11439Orientation.signs (fun _ => false) box11439_13_gram72_right = true :=
  Tree.checkToFrom_split_eq box11439_13_gram76_run box11439_13_gram76_left_eq box11439_13_gram76_right_eq box11439_13_gram77_checked box11439_13_gram78_checked

def box11439_13_gram72 : Tree 12 := .split 0 0x0 3 10 (-140980850685607) box11439_13_gram73 box11439_13_gram76
private theorem box11439_13_gram72_checked : box11439_13_gram72.checkToFrom row11439Orientation.signs (fun _ => false) box11439_13_gram71_left = true :=
  Tree.checkToFrom_split_eq box11439_13_gram72_run box11439_13_gram72_left_eq box11439_13_gram72_right_eq box11439_13_gram73_checked box11439_13_gram76_checked

private def box11439_13_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_13_gram71_right.bind (run row11439Orientation.signs 2 0x53a88530))).map Grid.toRows)
private def box11439_13_gram79_run0 : Option (Grid 12) := box11439_13_gram79_run0Rows.map Grid.ofRows
private theorem box11439_13_gram79_run0_eq : (box11439_13_gram71_right.bind (run row11439Orientation.signs 2 0x53a88530)) = box11439_13_gram79_run0 := by decide +kernel

private theorem box11439_13_gram79_run : box11439_13_gram71_right.bind (run row11439Orientation.signs 2 0x53a88530) = box11439_13_gram79_run0 :=
  box11439_13_gram79_run0_eq

def box11439_13_gram79 : Tree 12 := .close 2 0x53a88530
private theorem box11439_13_gram79_checked : box11439_13_gram79.checkToFrom row11439Orientation.signs (fun _ => false) box11439_13_gram71_right = true :=
  Tree.checkToFrom_close_eq box11439_13_gram79_run (by decide +kernel)

def box11439_13_gram71 : Tree 12 := .split 1 0x7053 0 5 (156870775212408) box11439_13_gram72 box11439_13_gram79
private theorem box11439_13_gram71_checked : box11439_13_gram71.checkToFrom row11439Orientation.signs (fun _ => false) box11439_13_gram69_right = true :=
  Tree.checkToFrom_split_eq box11439_13_gram71_run box11439_13_gram71_left_eq box11439_13_gram71_right_eq box11439_13_gram72_checked box11439_13_gram79_checked

def box11439_13_gram69 : Tree 12 := .split 2 0x40314310 3 5 (-71452509214338) box11439_13_gram70 box11439_13_gram71
private theorem box11439_13_gram69_checked : box11439_13_gram69.checkToFrom row11439Orientation.signs (fun _ => false) box11439_13_gram59_right = true :=
  Tree.checkToFrom_split_eq box11439_13_gram69_run box11439_13_gram69_left_eq box11439_13_gram69_right_eq box11439_13_gram70_checked box11439_13_gram71_checked

def box11439_13_gram59 : Tree 12 := .split 1 0x4053 3 10 (-163640562402262) box11439_13_gram60 box11439_13_gram69
theorem box11439_13_gram59_checked : box11439_13_gram59.checkToFrom row11439Orientation.signs (fun _ => false) box11439_13_gram3_right = true :=
  Tree.checkToFrom_split_eq box11439_13_gram59_run box11439_13_gram59_left_eq box11439_13_gram59_right_eq box11439_13_gram60_checked box11439_13_gram69_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
