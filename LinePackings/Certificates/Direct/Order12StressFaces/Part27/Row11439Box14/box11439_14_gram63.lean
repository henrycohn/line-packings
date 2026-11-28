module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box14.Bounds

/-! # Gram checks for row 11439 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box11439_14_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_14_gram3_right.bind (run row11439Orientation.signs 1 0x4053))).map Grid.toRows)
private def box11439_14_gram63_run0 : Option (Grid 12) := box11439_14_gram63_run0Rows.map Grid.ofRows
private theorem box11439_14_gram63_run0_eq : (box11439_14_gram3_right.bind (run row11439Orientation.signs 1 0x4053)) = box11439_14_gram63_run0 := by decide +kernel

private theorem box11439_14_gram63_run : box11439_14_gram3_right.bind (run row11439Orientation.signs 1 0x4053) = box11439_14_gram63_run0 :=
  box11439_14_gram63_run0_eq

private def box11439_14_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_14_gram63_run0 0 0 3 10 (-164191656871557) false).map Grid.toRows)
private def box11439_14_gram63_left : Option (Grid 12) := box11439_14_gram63_leftRows.map Grid.ofRows
private theorem box11439_14_gram63_left_eq : splitChild? row11439Orientation.signs box11439_14_gram63_run0 0 0 3 10 (-164191656871557) false = box11439_14_gram63_left := by decide +kernel

private def box11439_14_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_14_gram63_run0 0 0 3 10 (-164191656871557) true).map Grid.toRows)
private def box11439_14_gram63_right : Option (Grid 12) := box11439_14_gram63_rightRows.map Grid.ofRows
private theorem box11439_14_gram63_right_eq : splitChild? row11439Orientation.signs box11439_14_gram63_run0 0 0 3 10 (-164191656871557) true = box11439_14_gram63_right := by decide +kernel

private def box11439_14_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_14_gram63_left.bind (run row11439Orientation.signs 4 0x5072708387a3a753))).map Grid.toRows)
private def box11439_14_gram64_run0 : Option (Grid 12) := box11439_14_gram64_run0Rows.map Grid.ofRows
private theorem box11439_14_gram64_run0_eq : (box11439_14_gram63_left.bind (run row11439Orientation.signs 4 0x5072708387a3a753)) = box11439_14_gram64_run0 := by decide +kernel

private theorem box11439_14_gram64_run : box11439_14_gram63_left.bind (run row11439Orientation.signs 4 0x5072708387a3a753) = box11439_14_gram64_run0 :=
  box11439_14_gram64_run0_eq

private def box11439_14_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_14_gram64_run0 0 0 3 5 (-71794378605327) false).map Grid.toRows)
private def box11439_14_gram64_left : Option (Grid 12) := box11439_14_gram64_leftRows.map Grid.ofRows
private theorem box11439_14_gram64_left_eq : splitChild? row11439Orientation.signs box11439_14_gram64_run0 0 0 3 5 (-71794378605327) false = box11439_14_gram64_left := by decide +kernel

private def box11439_14_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_14_gram64_run0 0 0 3 5 (-71794378605327) true).map Grid.toRows)
private def box11439_14_gram64_right : Option (Grid 12) := box11439_14_gram64_rightRows.map Grid.ofRows
private theorem box11439_14_gram64_right_eq : splitChild? row11439Orientation.signs box11439_14_gram64_run0 0 0 3 5 (-71794378605327) true = box11439_14_gram64_right := by decide +kernel

private def box11439_14_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_14_gram64_left.bind (run row11439Orientation.signs 3 0xa38585a38530))).map Grid.toRows)
private def box11439_14_gram65_run0 : Option (Grid 12) := box11439_14_gram65_run0Rows.map Grid.ofRows
private theorem box11439_14_gram65_run0_eq : (box11439_14_gram64_left.bind (run row11439Orientation.signs 3 0xa38585a38530)) = box11439_14_gram65_run0 := by decide +kernel

private theorem box11439_14_gram65_run : box11439_14_gram64_left.bind (run row11439Orientation.signs 3 0xa38585a38530) = box11439_14_gram65_run0 :=
  box11439_14_gram65_run0_eq

def box11439_14_gram65 : Tree 12 := .close 3 0xa38585a38530
private theorem box11439_14_gram65_checked : box11439_14_gram65.checkToFrom row11439Orientation.signs (fun _ => false) box11439_14_gram64_left = true :=
  Tree.checkToFrom_close_eq box11439_14_gram65_run (by decide +kernel)

private theorem box11439_14_gram66_run : box11439_14_gram64_right.bind (run row11439Orientation.signs 0 0x0) = box11439_14_gram64_right :=
  run_from_zero row11439Orientation.signs 0 box11439_14_gram64_right

private def box11439_14_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_14_gram64_right 0 0 0 5 (147052734961861) false).map Grid.toRows)
private def box11439_14_gram66_left : Option (Grid 12) := box11439_14_gram66_leftRows.map Grid.ofRows
private theorem box11439_14_gram66_left_eq : splitChild? row11439Orientation.signs box11439_14_gram64_right 0 0 0 5 (147052734961861) false = box11439_14_gram66_left := by decide +kernel

private def box11439_14_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_14_gram64_right 0 0 0 5 (147052734961861) true).map Grid.toRows)
private def box11439_14_gram66_right : Option (Grid 12) := box11439_14_gram66_rightRows.map Grid.ofRows
private theorem box11439_14_gram66_right_eq : splitChild? row11439Orientation.signs box11439_14_gram64_right 0 0 0 5 (147052734961861) true = box11439_14_gram66_right := by decide +kernel

private theorem box11439_14_gram67_run : box11439_14_gram66_left.bind (run row11439Orientation.signs 0 0x0) = box11439_14_gram66_left :=
  run_from_zero row11439Orientation.signs 0 box11439_14_gram66_left

private def box11439_14_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_14_gram66_left 0 0 3 10 (-186760539307032) false).map Grid.toRows)
private def box11439_14_gram67_left : Option (Grid 12) := box11439_14_gram67_leftRows.map Grid.ofRows
private theorem box11439_14_gram67_left_eq : splitChild? row11439Orientation.signs box11439_14_gram66_left 0 0 3 10 (-186760539307032) false = box11439_14_gram67_left := by decide +kernel

private def box11439_14_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_14_gram66_left 0 0 3 10 (-186760539307032) true).map Grid.toRows)
private def box11439_14_gram67_right : Option (Grid 12) := box11439_14_gram67_rightRows.map Grid.ofRows
private theorem box11439_14_gram67_right_eq : splitChild? row11439Orientation.signs box11439_14_gram66_left 0 0 3 10 (-186760539307032) true = box11439_14_gram67_right := by decide +kernel

private def box11439_14_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_14_gram67_left.bind (run row11439Orientation.signs 2 0xa076a753))).map Grid.toRows)
private def box11439_14_gram68_run0 : Option (Grid 12) := box11439_14_gram68_run0Rows.map Grid.ofRows
private theorem box11439_14_gram68_run0_eq : (box11439_14_gram67_left.bind (run row11439Orientation.signs 2 0xa076a753)) = box11439_14_gram68_run0 := by decide +kernel

private theorem box11439_14_gram68_run : box11439_14_gram67_left.bind (run row11439Orientation.signs 2 0xa076a753) = box11439_14_gram68_run0 :=
  box11439_14_gram68_run0_eq

def box11439_14_gram68 : Tree 12 := .close 2 0xa076a753
private theorem box11439_14_gram68_checked : box11439_14_gram68.checkToFrom row11439Orientation.signs (fun _ => false) box11439_14_gram67_left = true :=
  Tree.checkToFrom_close_eq box11439_14_gram68_run (by decide +kernel)

private theorem box11439_14_gram69_run : box11439_14_gram67_right.bind (run row11439Orientation.signs 0 0x0) = box11439_14_gram67_right :=
  run_from_zero row11439Orientation.signs 0 box11439_14_gram67_right

private def box11439_14_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_14_gram67_right 0 0 3 5 (-51199202940763) false).map Grid.toRows)
private def box11439_14_gram69_left : Option (Grid 12) := box11439_14_gram69_leftRows.map Grid.ofRows
private theorem box11439_14_gram69_left_eq : splitChild? row11439Orientation.signs box11439_14_gram67_right 0 0 3 5 (-51199202940763) false = box11439_14_gram69_left := by decide +kernel

private def box11439_14_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_14_gram67_right 0 0 3 5 (-51199202940763) true).map Grid.toRows)
private def box11439_14_gram69_right : Option (Grid 12) := box11439_14_gram69_rightRows.map Grid.ofRows
private theorem box11439_14_gram69_right_eq : splitChild? row11439Orientation.signs box11439_14_gram67_right 0 0 3 5 (-51199202940763) true = box11439_14_gram69_right := by decide +kernel

private def box11439_14_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_14_gram69_left.bind (run row11439Orientation.signs 2 0x53a88530))).map Grid.toRows)
private def box11439_14_gram70_run0 : Option (Grid 12) := box11439_14_gram70_run0Rows.map Grid.ofRows
private theorem box11439_14_gram70_run0_eq : (box11439_14_gram69_left.bind (run row11439Orientation.signs 2 0x53a88530)) = box11439_14_gram70_run0 := by decide +kernel

private theorem box11439_14_gram70_run : box11439_14_gram69_left.bind (run row11439Orientation.signs 2 0x53a88530) = box11439_14_gram70_run0 :=
  box11439_14_gram70_run0_eq

def box11439_14_gram70 : Tree 12 := .close 2 0x53a88530
private theorem box11439_14_gram70_checked : box11439_14_gram70.checkToFrom row11439Orientation.signs (fun _ => false) box11439_14_gram69_left = true :=
  Tree.checkToFrom_close_eq box11439_14_gram70_run (by decide +kernel)

private def box11439_14_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_14_gram69_right.bind (run row11439Orientation.signs 2 0xa076a753))).map Grid.toRows)
private def box11439_14_gram71_run0 : Option (Grid 12) := box11439_14_gram71_run0Rows.map Grid.ofRows
private theorem box11439_14_gram71_run0_eq : (box11439_14_gram69_right.bind (run row11439Orientation.signs 2 0xa076a753)) = box11439_14_gram71_run0 := by decide +kernel

private theorem box11439_14_gram71_run : box11439_14_gram69_right.bind (run row11439Orientation.signs 2 0xa076a753) = box11439_14_gram71_run0 :=
  box11439_14_gram71_run0_eq

def box11439_14_gram71 : Tree 12 := .close 2 0xa076a753
private theorem box11439_14_gram71_checked : box11439_14_gram71.checkToFrom row11439Orientation.signs (fun _ => false) box11439_14_gram69_right = true :=
  Tree.checkToFrom_close_eq box11439_14_gram71_run (by decide +kernel)

def box11439_14_gram69 : Tree 12 := .split 0 0x0 3 5 (-51199202940763) box11439_14_gram70 box11439_14_gram71
private theorem box11439_14_gram69_checked : box11439_14_gram69.checkToFrom row11439Orientation.signs (fun _ => false) box11439_14_gram67_right = true :=
  Tree.checkToFrom_split_eq box11439_14_gram69_run box11439_14_gram69_left_eq box11439_14_gram69_right_eq box11439_14_gram70_checked box11439_14_gram71_checked

def box11439_14_gram67 : Tree 12 := .split 0 0x0 3 10 (-186760539307032) box11439_14_gram68 box11439_14_gram69
private theorem box11439_14_gram67_checked : box11439_14_gram67.checkToFrom row11439Orientation.signs (fun _ => false) box11439_14_gram66_left = true :=
  Tree.checkToFrom_split_eq box11439_14_gram67_run box11439_14_gram67_left_eq box11439_14_gram67_right_eq box11439_14_gram68_checked box11439_14_gram69_checked

private def box11439_14_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_14_gram66_right.bind (run row11439Orientation.signs 1 0x7150))).map Grid.toRows)
private def box11439_14_gram72_run0 : Option (Grid 12) := box11439_14_gram72_run0Rows.map Grid.ofRows
private theorem box11439_14_gram72_run0_eq : (box11439_14_gram66_right.bind (run row11439Orientation.signs 1 0x7150)) = box11439_14_gram72_run0 := by decide +kernel

private theorem box11439_14_gram72_run : box11439_14_gram66_right.bind (run row11439Orientation.signs 1 0x7150) = box11439_14_gram72_run0 :=
  box11439_14_gram72_run0_eq

def box11439_14_gram72 : Tree 12 := .close 1 0x7150
private theorem box11439_14_gram72_checked : box11439_14_gram72.checkToFrom row11439Orientation.signs (fun _ => false) box11439_14_gram66_right = true :=
  Tree.checkToFrom_close_eq box11439_14_gram72_run (by decide +kernel)

def box11439_14_gram66 : Tree 12 := .split 0 0x0 0 5 (147052734961861) box11439_14_gram67 box11439_14_gram72
private theorem box11439_14_gram66_checked : box11439_14_gram66.checkToFrom row11439Orientation.signs (fun _ => false) box11439_14_gram64_right = true :=
  Tree.checkToFrom_split_eq box11439_14_gram66_run box11439_14_gram66_left_eq box11439_14_gram66_right_eq box11439_14_gram67_checked box11439_14_gram72_checked

def box11439_14_gram64 : Tree 12 := .split 4 0x5072708387a3a753 3 5 (-71794378605327) box11439_14_gram65 box11439_14_gram66
private theorem box11439_14_gram64_checked : box11439_14_gram64.checkToFrom row11439Orientation.signs (fun _ => false) box11439_14_gram63_left = true :=
  Tree.checkToFrom_split_eq box11439_14_gram64_run box11439_14_gram64_left_eq box11439_14_gram64_right_eq box11439_14_gram65_checked box11439_14_gram66_checked

private def box11439_14_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_14_gram63_right.bind (run row11439Orientation.signs 6 0x403143104031431040314310))).map Grid.toRows)
private def box11439_14_gram73_run0 : Option (Grid 12) := box11439_14_gram73_run0Rows.map Grid.ofRows
private theorem box11439_14_gram73_run0_eq : (box11439_14_gram63_right.bind (run row11439Orientation.signs 6 0x403143104031431040314310)) = box11439_14_gram73_run0 := by decide +kernel

private theorem box11439_14_gram73_run : box11439_14_gram63_right.bind (run row11439Orientation.signs 6 0x403143104031431040314310) = box11439_14_gram73_run0 :=
  box11439_14_gram73_run0_eq

private def box11439_14_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_14_gram73_run0 0 0 3 5 (-71794378605327) false).map Grid.toRows)
private def box11439_14_gram73_left : Option (Grid 12) := box11439_14_gram73_leftRows.map Grid.ofRows
private theorem box11439_14_gram73_left_eq : splitChild? row11439Orientation.signs box11439_14_gram73_run0 0 0 3 5 (-71794378605327) false = box11439_14_gram73_left := by decide +kernel

private def box11439_14_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_14_gram73_run0 0 0 3 5 (-71794378605327) true).map Grid.toRows)
private def box11439_14_gram73_right : Option (Grid 12) := box11439_14_gram73_rightRows.map Grid.ofRows
private theorem box11439_14_gram73_right_eq : splitChild? row11439Orientation.signs box11439_14_gram73_run0 0 0 3 5 (-71794378605327) true = box11439_14_gram73_right := by decide +kernel

private def box11439_14_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_14_gram73_left.bind (run row11439Orientation.signs 3 0x513053a88530))).map Grid.toRows)
private def box11439_14_gram74_run0 : Option (Grid 12) := box11439_14_gram74_run0Rows.map Grid.ofRows
private theorem box11439_14_gram74_run0_eq : (box11439_14_gram73_left.bind (run row11439Orientation.signs 3 0x513053a88530)) = box11439_14_gram74_run0 := by decide +kernel

private theorem box11439_14_gram74_run : box11439_14_gram73_left.bind (run row11439Orientation.signs 3 0x513053a88530) = box11439_14_gram74_run0 :=
  box11439_14_gram74_run0_eq

def box11439_14_gram74 : Tree 12 := .close 3 0x513053a88530
private theorem box11439_14_gram74_checked : box11439_14_gram74.checkToFrom row11439Orientation.signs (fun _ => false) box11439_14_gram73_left = true :=
  Tree.checkToFrom_close_eq box11439_14_gram74_run (by decide +kernel)

private def box11439_14_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_14_gram73_right.bind (run row11439Orientation.signs 2 0x87537053))).map Grid.toRows)
private def box11439_14_gram75_run0 : Option (Grid 12) := box11439_14_gram75_run0Rows.map Grid.ofRows
private theorem box11439_14_gram75_run0_eq : (box11439_14_gram73_right.bind (run row11439Orientation.signs 2 0x87537053)) = box11439_14_gram75_run0 := by decide +kernel

private theorem box11439_14_gram75_run : box11439_14_gram73_right.bind (run row11439Orientation.signs 2 0x87537053) = box11439_14_gram75_run0 :=
  box11439_14_gram75_run0_eq

private def box11439_14_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_14_gram75_run0 0 0 0 5 (156447072769477) false).map Grid.toRows)
private def box11439_14_gram75_left : Option (Grid 12) := box11439_14_gram75_leftRows.map Grid.ofRows
private theorem box11439_14_gram75_left_eq : splitChild? row11439Orientation.signs box11439_14_gram75_run0 0 0 0 5 (156447072769477) false = box11439_14_gram75_left := by decide +kernel

private def box11439_14_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_14_gram75_run0 0 0 0 5 (156447072769477) true).map Grid.toRows)
private def box11439_14_gram75_right : Option (Grid 12) := box11439_14_gram75_rightRows.map Grid.ofRows
private theorem box11439_14_gram75_right_eq : splitChild? row11439Orientation.signs box11439_14_gram75_run0 0 0 0 5 (156447072769477) true = box11439_14_gram75_right := by decide +kernel

private theorem box11439_14_gram76_run : box11439_14_gram75_left.bind (run row11439Orientation.signs 0 0x0) = box11439_14_gram75_left :=
  run_from_zero row11439Orientation.signs 0 box11439_14_gram75_left

private def box11439_14_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_14_gram75_left 0 0 3 10 (-141622774436083) false).map Grid.toRows)
private def box11439_14_gram76_left : Option (Grid 12) := box11439_14_gram76_leftRows.map Grid.ofRows
private theorem box11439_14_gram76_left_eq : splitChild? row11439Orientation.signs box11439_14_gram75_left 0 0 3 10 (-141622774436083) false = box11439_14_gram76_left := by decide +kernel

private def box11439_14_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_14_gram75_left 0 0 3 10 (-141622774436083) true).map Grid.toRows)
private def box11439_14_gram76_right : Option (Grid 12) := box11439_14_gram76_rightRows.map Grid.ofRows
private theorem box11439_14_gram76_right_eq : splitChild? row11439Orientation.signs box11439_14_gram75_left 0 0 3 10 (-141622774436083) true = box11439_14_gram76_right := by decide +kernel

private def box11439_14_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_14_gram76_left.bind (run row11439Orientation.signs 14 0x32404350425040a1a183a073817070838073a052a27676a587a3a753))).map Grid.toRows)
private def box11439_14_gram77_run0 : Option (Grid 12) := box11439_14_gram77_run0Rows.map Grid.ofRows
private theorem box11439_14_gram77_run0_eq : (box11439_14_gram76_left.bind (run row11439Orientation.signs 14 0x32404350425040a1a183a073817070838073a052a27676a587a3a753)) = box11439_14_gram77_run0 := by decide +kernel

private theorem box11439_14_gram77_run : box11439_14_gram76_left.bind (run row11439Orientation.signs 14 0x32404350425040a1a183a073817070838073a052a27676a587a3a753) = box11439_14_gram77_run0 :=
  box11439_14_gram77_run0_eq

private def box11439_14_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_14_gram77_run0 0 0 3 5 (-50286370432019) false).map Grid.toRows)
private def box11439_14_gram77_left : Option (Grid 12) := box11439_14_gram77_leftRows.map Grid.ofRows
private theorem box11439_14_gram77_left_eq : splitChild? row11439Orientation.signs box11439_14_gram77_run0 0 0 3 5 (-50286370432019) false = box11439_14_gram77_left := by decide +kernel

private def box11439_14_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_14_gram77_run0 0 0 3 5 (-50286370432019) true).map Grid.toRows)
private def box11439_14_gram77_right : Option (Grid 12) := box11439_14_gram77_rightRows.map Grid.ofRows
private theorem box11439_14_gram77_right_eq : splitChild? row11439Orientation.signs box11439_14_gram77_run0 0 0 3 5 (-50286370432019) true = box11439_14_gram77_right := by decide +kernel

private def box11439_14_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_14_gram77_left.bind (run row11439Orientation.signs 13 0x80528250824082a585a380738453425370534053435085308230))).map Grid.toRows)
private def box11439_14_gram78_run0 : Option (Grid 12) := box11439_14_gram78_run0Rows.map Grid.ofRows
private theorem box11439_14_gram78_run0_eq : (box11439_14_gram77_left.bind (run row11439Orientation.signs 13 0x80528250824082a585a380738453425370534053435085308230)) = box11439_14_gram78_run0 := by decide +kernel

private theorem box11439_14_gram78_run : box11439_14_gram77_left.bind (run row11439Orientation.signs 13 0x80528250824082a585a380738453425370534053435085308230) = box11439_14_gram78_run0 :=
  box11439_14_gram78_run0_eq

def box11439_14_gram78 : Tree 12 := .close 13 0x80528250824082a585a380738453425370534053435085308230
private theorem box11439_14_gram78_checked : box11439_14_gram78.checkToFrom row11439Orientation.signs (fun _ => false) box11439_14_gram77_left = true :=
  Tree.checkToFrom_close_eq box11439_14_gram78_run (by decide +kernel)

private def box11439_14_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_14_gram77_right.bind (run row11439Orientation.signs 2 0xa076a753))).map Grid.toRows)
private def box11439_14_gram79_run0 : Option (Grid 12) := box11439_14_gram79_run0Rows.map Grid.ofRows
private theorem box11439_14_gram79_run0_eq : (box11439_14_gram77_right.bind (run row11439Orientation.signs 2 0xa076a753)) = box11439_14_gram79_run0 := by decide +kernel

private theorem box11439_14_gram79_run : box11439_14_gram77_right.bind (run row11439Orientation.signs 2 0xa076a753) = box11439_14_gram79_run0 :=
  box11439_14_gram79_run0_eq

def box11439_14_gram79 : Tree 12 := .close 2 0xa076a753
private theorem box11439_14_gram79_checked : box11439_14_gram79.checkToFrom row11439Orientation.signs (fun _ => false) box11439_14_gram77_right = true :=
  Tree.checkToFrom_close_eq box11439_14_gram79_run (by decide +kernel)

def box11439_14_gram77 : Tree 12 := .split 14 0x32404350425040a1a183a073817070838073a052a27676a587a3a753 3 5 (-50286370432019) box11439_14_gram78 box11439_14_gram79
private theorem box11439_14_gram77_checked : box11439_14_gram77.checkToFrom row11439Orientation.signs (fun _ => false) box11439_14_gram76_left = true :=
  Tree.checkToFrom_split_eq box11439_14_gram77_run box11439_14_gram77_left_eq box11439_14_gram77_right_eq box11439_14_gram78_checked box11439_14_gram79_checked

private def box11439_14_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_14_gram76_right.bind (run row11439Orientation.signs 11 0x425040a1a183a07381707083a052a27676a587a3a753))).map Grid.toRows)
private def box11439_14_gram80_run0 : Option (Grid 12) := box11439_14_gram80_run0Rows.map Grid.ofRows
private theorem box11439_14_gram80_run0_eq : (box11439_14_gram76_right.bind (run row11439Orientation.signs 11 0x425040a1a183a07381707083a052a27676a587a3a753)) = box11439_14_gram80_run0 := by decide +kernel

private theorem box11439_14_gram80_run : box11439_14_gram76_right.bind (run row11439Orientation.signs 11 0x425040a1a183a07381707083a052a27676a587a3a753) = box11439_14_gram80_run0 :=
  box11439_14_gram80_run0_eq

private def box11439_14_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_14_gram80_run0 0 0 3 5 (-50286370432019) false).map Grid.toRows)
private def box11439_14_gram80_left : Option (Grid 12) := box11439_14_gram80_leftRows.map Grid.ofRows
private theorem box11439_14_gram80_left_eq : splitChild? row11439Orientation.signs box11439_14_gram80_run0 0 0 3 5 (-50286370432019) false = box11439_14_gram80_left := by decide +kernel

private def box11439_14_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_14_gram80_run0 0 0 3 5 (-50286370432019) true).map Grid.toRows)
private def box11439_14_gram80_right : Option (Grid 12) := box11439_14_gram80_rightRows.map Grid.ofRows
private theorem box11439_14_gram80_right_eq : splitChild? row11439Orientation.signs box11439_14_gram80_run0 0 0 3 5 (-50286370432019) true = box11439_14_gram80_right := by decide +kernel

private def box11439_14_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_14_gram80_left.bind (run row11439Orientation.signs 23 0xa083a05280528250a2408240823082a5508384538053a243a043403142503240431085a342534053403143508530))).map Grid.toRows)
private def box11439_14_gram81_run0 : Option (Grid 12) := box11439_14_gram81_run0Rows.map Grid.ofRows
private theorem box11439_14_gram81_run0_eq : (box11439_14_gram80_left.bind (run row11439Orientation.signs 23 0xa083a05280528250a2408240823082a5508384538053a243a043403142503240431085a342534053403143508530)) = box11439_14_gram81_run0 := by decide +kernel

private theorem box11439_14_gram81_run : box11439_14_gram80_left.bind (run row11439Orientation.signs 23 0xa083a05280528250a2408240823082a5508384538053a243a043403142503240431085a342534053403143508530) = box11439_14_gram81_run0 :=
  box11439_14_gram81_run0_eq

def box11439_14_gram81 : Tree 12 := .close 23 0xa083a05280528250a2408240823082a5508384538053a243a043403142503240431085a342534053403143508530
private theorem box11439_14_gram81_checked : box11439_14_gram81.checkToFrom row11439Orientation.signs (fun _ => false) box11439_14_gram80_left = true :=
  Tree.checkToFrom_close_eq box11439_14_gram81_run (by decide +kernel)

private def box11439_14_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_14_gram80_right.bind (run row11439Orientation.signs 25 0xa421a1302130a4534253a043a15251323241213043204210425340a13241213032a5a183a05232708170a276a073a7537053))).map Grid.toRows)
private def box11439_14_gram82_run0 : Option (Grid 12) := box11439_14_gram82_run0Rows.map Grid.ofRows
private theorem box11439_14_gram82_run0_eq : (box11439_14_gram80_right.bind (run row11439Orientation.signs 25 0xa421a1302130a4534253a043a15251323241213043204210425340a13241213032a5a183a05232708170a276a073a7537053)) = box11439_14_gram82_run0 := by decide +kernel

private theorem box11439_14_gram82_run : box11439_14_gram80_right.bind (run row11439Orientation.signs 25 0xa421a1302130a4534253a043a15251323241213043204210425340a13241213032a5a183a05232708170a276a073a7537053) = box11439_14_gram82_run0 :=
  box11439_14_gram82_run0_eq

def box11439_14_gram82 : Tree 12 := .close 25 0xa421a1302130a4534253a043a15251323241213043204210425340a13241213032a5a183a05232708170a276a073a7537053
private theorem box11439_14_gram82_checked : box11439_14_gram82.checkToFrom row11439Orientation.signs (fun _ => false) box11439_14_gram80_right = true :=
  Tree.checkToFrom_close_eq box11439_14_gram82_run (by decide +kernel)

def box11439_14_gram80 : Tree 12 := .split 11 0x425040a1a183a07381707083a052a27676a587a3a753 3 5 (-50286370432019) box11439_14_gram81 box11439_14_gram82
private theorem box11439_14_gram80_checked : box11439_14_gram80.checkToFrom row11439Orientation.signs (fun _ => false) box11439_14_gram76_right = true :=
  Tree.checkToFrom_split_eq box11439_14_gram80_run box11439_14_gram80_left_eq box11439_14_gram80_right_eq box11439_14_gram81_checked box11439_14_gram82_checked

def box11439_14_gram76 : Tree 12 := .split 0 0x0 3 10 (-141622774436083) box11439_14_gram77 box11439_14_gram80
private theorem box11439_14_gram76_checked : box11439_14_gram76.checkToFrom row11439Orientation.signs (fun _ => false) box11439_14_gram75_left = true :=
  Tree.checkToFrom_split_eq box11439_14_gram76_run box11439_14_gram76_left_eq box11439_14_gram76_right_eq box11439_14_gram77_checked box11439_14_gram80_checked

private def box11439_14_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_14_gram75_right.bind (run row11439Orientation.signs 2 0x53a88530))).map Grid.toRows)
private def box11439_14_gram83_run0 : Option (Grid 12) := box11439_14_gram83_run0Rows.map Grid.ofRows
private theorem box11439_14_gram83_run0_eq : (box11439_14_gram75_right.bind (run row11439Orientation.signs 2 0x53a88530)) = box11439_14_gram83_run0 := by decide +kernel

private theorem box11439_14_gram83_run : box11439_14_gram75_right.bind (run row11439Orientation.signs 2 0x53a88530) = box11439_14_gram83_run0 :=
  box11439_14_gram83_run0_eq

def box11439_14_gram83 : Tree 12 := .close 2 0x53a88530
private theorem box11439_14_gram83_checked : box11439_14_gram83.checkToFrom row11439Orientation.signs (fun _ => false) box11439_14_gram75_right = true :=
  Tree.checkToFrom_close_eq box11439_14_gram83_run (by decide +kernel)

def box11439_14_gram75 : Tree 12 := .split 2 0x87537053 0 5 (156447072769477) box11439_14_gram76 box11439_14_gram83
private theorem box11439_14_gram75_checked : box11439_14_gram75.checkToFrom row11439Orientation.signs (fun _ => false) box11439_14_gram73_right = true :=
  Tree.checkToFrom_split_eq box11439_14_gram75_run box11439_14_gram75_left_eq box11439_14_gram75_right_eq box11439_14_gram76_checked box11439_14_gram83_checked

def box11439_14_gram73 : Tree 12 := .split 6 0x403143104031431040314310 3 5 (-71794378605327) box11439_14_gram74 box11439_14_gram75
private theorem box11439_14_gram73_checked : box11439_14_gram73.checkToFrom row11439Orientation.signs (fun _ => false) box11439_14_gram63_right = true :=
  Tree.checkToFrom_split_eq box11439_14_gram73_run box11439_14_gram73_left_eq box11439_14_gram73_right_eq box11439_14_gram74_checked box11439_14_gram75_checked

def box11439_14_gram63 : Tree 12 := .split 1 0x4053 3 10 (-164191656871557) box11439_14_gram64 box11439_14_gram73
theorem box11439_14_gram63_checked : box11439_14_gram63.checkToFrom row11439Orientation.signs (fun _ => false) box11439_14_gram3_right = true :=
  Tree.checkToFrom_split_eq box11439_14_gram63_run box11439_14_gram63_left_eq box11439_14_gram63_right_eq box11439_14_gram64_checked box11439_14_gram73_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
