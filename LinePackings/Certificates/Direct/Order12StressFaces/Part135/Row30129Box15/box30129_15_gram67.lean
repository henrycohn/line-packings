module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box15.Bounds

/-! # Gram checks for row 30129 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30129_15_gram67_run : box30129_15_gram3_right.bind (run row30129Orientation.signs 0 0x0) = box30129_15_gram3_right :=
  run_from_zero row30129Orientation.signs 0 box30129_15_gram3_right

private def box30129_15_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram3_right 0 0 4 5 (75518390487554) false).map Grid.toRows)
private def box30129_15_gram67_left : Option (Grid 12) := box30129_15_gram67_leftRows.map Grid.ofRows
private theorem box30129_15_gram67_left_eq : splitChild? row30129Orientation.signs box30129_15_gram3_right 0 0 4 5 (75518390487554) false = box30129_15_gram67_left := by decide +kernel

private def box30129_15_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram3_right 0 0 4 5 (75518390487554) true).map Grid.toRows)
private def box30129_15_gram67_right : Option (Grid 12) := box30129_15_gram67_rightRows.map Grid.ofRows
private theorem box30129_15_gram67_right_eq : splitChild? row30129Orientation.signs box30129_15_gram3_right 0 0 4 5 (75518390487554) true = box30129_15_gram67_right := by decide +kernel

private def box30129_15_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram67_left.bind (run row30129Orientation.signs 22 0xb784b7548754549174b9b4877594b784b75487549154549174b9b495b4857594b75491545491b49575949154))).map Grid.toRows)
private def box30129_15_gram68_run0 : Option (Grid 12) := box30129_15_gram68_run0Rows.map Grid.ofRows
private theorem box30129_15_gram68_run0_eq : (box30129_15_gram67_left.bind (run row30129Orientation.signs 22 0xb784b7548754549174b9b4877594b784b75487549154549174b9b495b4857594b75491545491b49575949154)) = box30129_15_gram68_run0 := by decide +kernel

private theorem box30129_15_gram68_run : box30129_15_gram67_left.bind (run row30129Orientation.signs 22 0xb784b7548754549174b9b4877594b784b75487549154549174b9b495b4857594b75491545491b49575949154) = box30129_15_gram68_run0 :=
  box30129_15_gram68_run0_eq

def box30129_15_gram68 : Tree 12 := .close 22 0xb784b7548754549174b9b4877594b784b75487549154549174b9b495b4857594b75491545491b49575949154
private theorem box30129_15_gram68_checked : box30129_15_gram68.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram67_left = true :=
  Tree.checkToFrom_close_eq box30129_15_gram68_run (by decide +kernel)

private theorem box30129_15_gram69_run : box30129_15_gram67_right.bind (run row30129Orientation.signs 0 0x0) = box30129_15_gram67_right :=
  run_from_zero row30129Orientation.signs 0 box30129_15_gram67_right

private def box30129_15_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram67_right 0 0 2 8 (-176082766348873) false).map Grid.toRows)
private def box30129_15_gram69_left : Option (Grid 12) := box30129_15_gram69_leftRows.map Grid.ofRows
private theorem box30129_15_gram69_left_eq : splitChild? row30129Orientation.signs box30129_15_gram67_right 0 0 2 8 (-176082766348873) false = box30129_15_gram69_left := by decide +kernel

private def box30129_15_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram67_right 0 0 2 8 (-176082766348873) true).map Grid.toRows)
private def box30129_15_gram69_right : Option (Grid 12) := box30129_15_gram69_rightRows.map Grid.ofRows
private theorem box30129_15_gram69_right_eq : splitChild? row30129Orientation.signs box30129_15_gram67_right 0 0 2 8 (-176082766348873) true = box30129_15_gram69_right := by decide +kernel

private def box30129_15_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram69_left.bind (run row30129Orientation.signs 3 0x658285628652))).map Grid.toRows)
private def box30129_15_gram70_run0 : Option (Grid 12) := box30129_15_gram70_run0Rows.map Grid.ofRows
private theorem box30129_15_gram70_run0_eq : (box30129_15_gram69_left.bind (run row30129Orientation.signs 3 0x658285628652)) = box30129_15_gram70_run0 := by decide +kernel

private theorem box30129_15_gram70_run : box30129_15_gram69_left.bind (run row30129Orientation.signs 3 0x658285628652) = box30129_15_gram70_run0 :=
  box30129_15_gram70_run0_eq

private def box30129_15_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram70_run0 0 0 4 5 (96400643942885) false).map Grid.toRows)
private def box30129_15_gram70_left : Option (Grid 12) := box30129_15_gram70_leftRows.map Grid.ofRows
private theorem box30129_15_gram70_left_eq : splitChild? row30129Orientation.signs box30129_15_gram70_run0 0 0 4 5 (96400643942885) false = box30129_15_gram70_left := by decide +kernel

private def box30129_15_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram70_run0 0 0 4 5 (96400643942885) true).map Grid.toRows)
private def box30129_15_gram70_right : Option (Grid 12) := box30129_15_gram70_rightRows.map Grid.ofRows
private theorem box30129_15_gram70_right_eq : splitChild? row30129Orientation.signs box30129_15_gram70_run0 0 0 4 5 (96400643942885) true = box30129_15_gram70_right := by decide +kernel

private theorem box30129_15_gram71_run : box30129_15_gram70_left.bind (run row30129Orientation.signs 0 0x0) = box30129_15_gram70_left :=
  run_from_zero row30129Orientation.signs 0 box30129_15_gram70_left

private def box30129_15_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram70_left 0 0 5 8 (-69613404165945) false).map Grid.toRows)
private def box30129_15_gram71_left : Option (Grid 12) := box30129_15_gram71_leftRows.map Grid.ofRows
private theorem box30129_15_gram71_left_eq : splitChild? row30129Orientation.signs box30129_15_gram70_left 0 0 5 8 (-69613404165945) false = box30129_15_gram71_left := by decide +kernel

private def box30129_15_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram70_left 0 0 5 8 (-69613404165945) true).map Grid.toRows)
private def box30129_15_gram71_right : Option (Grid 12) := box30129_15_gram71_rightRows.map Grid.ofRows
private theorem box30129_15_gram71_right_eq : splitChild? row30129Orientation.signs box30129_15_gram70_left 0 0 5 8 (-69613404165945) true = box30129_15_gram71_right := by decide +kernel

private theorem box30129_15_gram72_run : box30129_15_gram71_left.bind (run row30129Orientation.signs 0 0x0) = box30129_15_gram71_left :=
  run_from_zero row30129Orientation.signs 0 box30129_15_gram71_left

private def box30129_15_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram71_left 0 0 2 8 (-192890811999156) false).map Grid.toRows)
private def box30129_15_gram72_left : Option (Grid 12) := box30129_15_gram72_leftRows.map Grid.ofRows
private theorem box30129_15_gram72_left_eq : splitChild? row30129Orientation.signs box30129_15_gram71_left 0 0 2 8 (-192890811999156) false = box30129_15_gram72_left := by decide +kernel

private def box30129_15_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram71_left 0 0 2 8 (-192890811999156) true).map Grid.toRows)
private def box30129_15_gram72_right : Option (Grid 12) := box30129_15_gram72_rightRows.map Grid.ofRows
private theorem box30129_15_gram72_right_eq : splitChild? row30129Orientation.signs box30129_15_gram71_left 0 0 2 8 (-192890811999156) true = box30129_15_gram72_right := by decide +kernel

private def box30129_15_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram72_left.bind (run row30129Orientation.signs 6 0x865265b886b5658285628652))).map Grid.toRows)
private def box30129_15_gram73_run0 : Option (Grid 12) := box30129_15_gram73_run0Rows.map Grid.ofRows
private theorem box30129_15_gram73_run0_eq : (box30129_15_gram72_left.bind (run row30129Orientation.signs 6 0x865265b886b5658285628652)) = box30129_15_gram73_run0 := by decide +kernel

private theorem box30129_15_gram73_run : box30129_15_gram72_left.bind (run row30129Orientation.signs 6 0x865265b886b5658285628652) = box30129_15_gram73_run0 :=
  box30129_15_gram73_run0_eq

def box30129_15_gram73 : Tree 12 := .close 6 0x865265b886b5658285628652
private theorem box30129_15_gram73_checked : box30129_15_gram73.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram72_left = true :=
  Tree.checkToFrom_close_eq box30129_15_gram73_run (by decide +kernel)

private def box30129_15_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram72_right.bind (run row30129Orientation.signs 6 0x865265b88562865286b56582))).map Grid.toRows)
private def box30129_15_gram74_run0 : Option (Grid 12) := box30129_15_gram74_run0Rows.map Grid.ofRows
private theorem box30129_15_gram74_run0_eq : (box30129_15_gram72_right.bind (run row30129Orientation.signs 6 0x865265b88562865286b56582)) = box30129_15_gram74_run0 := by decide +kernel

private theorem box30129_15_gram74_run : box30129_15_gram72_right.bind (run row30129Orientation.signs 6 0x865265b88562865286b56582) = box30129_15_gram74_run0 :=
  box30129_15_gram74_run0_eq

def box30129_15_gram74 : Tree 12 := .close 6 0x865265b88562865286b56582
private theorem box30129_15_gram74_checked : box30129_15_gram74.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram72_right = true :=
  Tree.checkToFrom_close_eq box30129_15_gram74_run (by decide +kernel)

def box30129_15_gram72 : Tree 12 := .split 0 0x0 2 8 (-192890811999156) box30129_15_gram73 box30129_15_gram74
private theorem box30129_15_gram72_checked : box30129_15_gram72.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram71_left = true :=
  Tree.checkToFrom_split_eq box30129_15_gram72_run box30129_15_gram72_left_eq box30129_15_gram72_right_eq box30129_15_gram73_checked box30129_15_gram74_checked

private def box30129_15_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram71_right.bind (run row30129Orientation.signs 3 0x856265b88652))).map Grid.toRows)
private def box30129_15_gram75_run0 : Option (Grid 12) := box30129_15_gram75_run0Rows.map Grid.ofRows
private theorem box30129_15_gram75_run0_eq : (box30129_15_gram71_right.bind (run row30129Orientation.signs 3 0x856265b88652)) = box30129_15_gram75_run0 := by decide +kernel

private theorem box30129_15_gram75_run : box30129_15_gram71_right.bind (run row30129Orientation.signs 3 0x856265b88652) = box30129_15_gram75_run0 :=
  box30129_15_gram75_run0_eq

def box30129_15_gram75 : Tree 12 := .close 3 0x856265b88652
private theorem box30129_15_gram75_checked : box30129_15_gram75.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram71_right = true :=
  Tree.checkToFrom_close_eq box30129_15_gram75_run (by decide +kernel)

def box30129_15_gram71 : Tree 12 := .split 0 0x0 5 8 (-69613404165945) box30129_15_gram72 box30129_15_gram75
private theorem box30129_15_gram71_checked : box30129_15_gram71.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram70_left = true :=
  Tree.checkToFrom_split_eq box30129_15_gram71_run box30129_15_gram71_left_eq box30129_15_gram71_right_eq box30129_15_gram72_checked box30129_15_gram75_checked

private theorem box30129_15_gram76_run : box30129_15_gram70_right.bind (run row30129Orientation.signs 0 0x0) = box30129_15_gram70_right :=
  run_from_zero row30129Orientation.signs 0 box30129_15_gram70_right

private def box30129_15_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram70_right 0 0 5 8 (-69613404165945) false).map Grid.toRows)
private def box30129_15_gram76_left : Option (Grid 12) := box30129_15_gram76_leftRows.map Grid.ofRows
private theorem box30129_15_gram76_left_eq : splitChild? row30129Orientation.signs box30129_15_gram70_right 0 0 5 8 (-69613404165945) false = box30129_15_gram76_left := by decide +kernel

private def box30129_15_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram70_right 0 0 5 8 (-69613404165945) true).map Grid.toRows)
private def box30129_15_gram76_right : Option (Grid 12) := box30129_15_gram76_rightRows.map Grid.ofRows
private theorem box30129_15_gram76_right_eq : splitChild? row30129Orientation.signs box30129_15_gram70_right 0 0 5 8 (-69613404165945) true = box30129_15_gram76_right := by decide +kernel

private theorem box30129_15_gram77_run : box30129_15_gram76_left.bind (run row30129Orientation.signs 0 0x0) = box30129_15_gram76_left :=
  run_from_zero row30129Orientation.signs 0 box30129_15_gram76_left

private def box30129_15_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram76_left 0 0 2 8 (-192890811999156) false).map Grid.toRows)
private def box30129_15_gram77_left : Option (Grid 12) := box30129_15_gram77_leftRows.map Grid.ofRows
private theorem box30129_15_gram77_left_eq : splitChild? row30129Orientation.signs box30129_15_gram76_left 0 0 2 8 (-192890811999156) false = box30129_15_gram77_left := by decide +kernel

private def box30129_15_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram76_left 0 0 2 8 (-192890811999156) true).map Grid.toRows)
private def box30129_15_gram77_right : Option (Grid 12) := box30129_15_gram77_rightRows.map Grid.ofRows
private theorem box30129_15_gram77_right_eq : splitChild? row30129Orientation.signs box30129_15_gram76_left 0 0 2 8 (-192890811999156) true = box30129_15_gram77_right := by decide +kernel

private def box30129_15_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram77_left.bind (run row30129Orientation.signs 6 0x865265b886b5658285628652))).map Grid.toRows)
private def box30129_15_gram78_run0 : Option (Grid 12) := box30129_15_gram78_run0Rows.map Grid.ofRows
private theorem box30129_15_gram78_run0_eq : (box30129_15_gram77_left.bind (run row30129Orientation.signs 6 0x865265b886b5658285628652)) = box30129_15_gram78_run0 := by decide +kernel

private theorem box30129_15_gram78_run : box30129_15_gram77_left.bind (run row30129Orientation.signs 6 0x865265b886b5658285628652) = box30129_15_gram78_run0 :=
  box30129_15_gram78_run0_eq

def box30129_15_gram78 : Tree 12 := .close 6 0x865265b886b5658285628652
private theorem box30129_15_gram78_checked : box30129_15_gram78.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram77_left = true :=
  Tree.checkToFrom_close_eq box30129_15_gram78_run (by decide +kernel)

private def box30129_15_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram77_right.bind (run row30129Orientation.signs 6 0x865265b88562865286b56582))).map Grid.toRows)
private def box30129_15_gram79_run0 : Option (Grid 12) := box30129_15_gram79_run0Rows.map Grid.ofRows
private theorem box30129_15_gram79_run0_eq : (box30129_15_gram77_right.bind (run row30129Orientation.signs 6 0x865265b88562865286b56582)) = box30129_15_gram79_run0 := by decide +kernel

private theorem box30129_15_gram79_run : box30129_15_gram77_right.bind (run row30129Orientation.signs 6 0x865265b88562865286b56582) = box30129_15_gram79_run0 :=
  box30129_15_gram79_run0_eq

def box30129_15_gram79 : Tree 12 := .close 6 0x865265b88562865286b56582
private theorem box30129_15_gram79_checked : box30129_15_gram79.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram77_right = true :=
  Tree.checkToFrom_close_eq box30129_15_gram79_run (by decide +kernel)

def box30129_15_gram77 : Tree 12 := .split 0 0x0 2 8 (-192890811999156) box30129_15_gram78 box30129_15_gram79
private theorem box30129_15_gram77_checked : box30129_15_gram77.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram76_left = true :=
  Tree.checkToFrom_split_eq box30129_15_gram77_run box30129_15_gram77_left_eq box30129_15_gram77_right_eq box30129_15_gram78_checked box30129_15_gram79_checked

private def box30129_15_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram76_right.bind (run row30129Orientation.signs 3 0x856265b88652))).map Grid.toRows)
private def box30129_15_gram80_run0 : Option (Grid 12) := box30129_15_gram80_run0Rows.map Grid.ofRows
private theorem box30129_15_gram80_run0_eq : (box30129_15_gram76_right.bind (run row30129Orientation.signs 3 0x856265b88652)) = box30129_15_gram80_run0 := by decide +kernel

private theorem box30129_15_gram80_run : box30129_15_gram76_right.bind (run row30129Orientation.signs 3 0x856265b88652) = box30129_15_gram80_run0 :=
  box30129_15_gram80_run0_eq

def box30129_15_gram80 : Tree 12 := .close 3 0x856265b88652
private theorem box30129_15_gram80_checked : box30129_15_gram80.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram76_right = true :=
  Tree.checkToFrom_close_eq box30129_15_gram80_run (by decide +kernel)

def box30129_15_gram76 : Tree 12 := .split 0 0x0 5 8 (-69613404165945) box30129_15_gram77 box30129_15_gram80
private theorem box30129_15_gram76_checked : box30129_15_gram76.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram70_right = true :=
  Tree.checkToFrom_split_eq box30129_15_gram76_run box30129_15_gram76_left_eq box30129_15_gram76_right_eq box30129_15_gram77_checked box30129_15_gram80_checked

def box30129_15_gram70 : Tree 12 := .split 3 0x658285628652 4 5 (96400643942885) box30129_15_gram71 box30129_15_gram76
private theorem box30129_15_gram70_checked : box30129_15_gram70.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram69_left = true :=
  Tree.checkToFrom_split_eq box30129_15_gram70_run box30129_15_gram70_left_eq box30129_15_gram70_right_eq box30129_15_gram71_checked box30129_15_gram76_checked

private def box30129_15_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram69_right.bind (run row30129Orientation.signs 2 0x65828652))).map Grid.toRows)
private def box30129_15_gram81_run0 : Option (Grid 12) := box30129_15_gram81_run0Rows.map Grid.ofRows
private theorem box30129_15_gram81_run0_eq : (box30129_15_gram69_right.bind (run row30129Orientation.signs 2 0x65828652)) = box30129_15_gram81_run0 := by decide +kernel

private theorem box30129_15_gram81_run : box30129_15_gram69_right.bind (run row30129Orientation.signs 2 0x65828652) = box30129_15_gram81_run0 :=
  box30129_15_gram81_run0_eq

private def box30129_15_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram81_run0 0 0 5 8 (-58796253506730) false).map Grid.toRows)
private def box30129_15_gram81_left : Option (Grid 12) := box30129_15_gram81_leftRows.map Grid.ofRows
private theorem box30129_15_gram81_left_eq : splitChild? row30129Orientation.signs box30129_15_gram81_run0 0 0 5 8 (-58796253506730) false = box30129_15_gram81_left := by decide +kernel

private def box30129_15_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram81_run0 0 0 5 8 (-58796253506730) true).map Grid.toRows)
private def box30129_15_gram81_right : Option (Grid 12) := box30129_15_gram81_rightRows.map Grid.ofRows
private theorem box30129_15_gram81_right_eq : splitChild? row30129Orientation.signs box30129_15_gram81_run0 0 0 5 8 (-58796253506730) true = box30129_15_gram81_right := by decide +kernel

private def box30129_15_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram81_left.bind (run row30129Orientation.signs 9 0xb194a65242b8ba85b485b285a285b185b265))).map Grid.toRows)
private def box30129_15_gram82_run0 : Option (Grid 12) := box30129_15_gram82_run0Rows.map Grid.ofRows
private theorem box30129_15_gram82_run0_eq : (box30129_15_gram81_left.bind (run row30129Orientation.signs 9 0xb194a65242b8ba85b485b285a285b185b265)) = box30129_15_gram82_run0 := by decide +kernel

private theorem box30129_15_gram82_run : box30129_15_gram81_left.bind (run row30129Orientation.signs 9 0xb194a65242b8ba85b485b285a285b185b265) = box30129_15_gram82_run0 :=
  box30129_15_gram82_run0_eq

private def box30129_15_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram82_run0 0 0 4 5 (96400643942885) false).map Grid.toRows)
private def box30129_15_gram82_left : Option (Grid 12) := box30129_15_gram82_leftRows.map Grid.ofRows
private theorem box30129_15_gram82_left_eq : splitChild? row30129Orientation.signs box30129_15_gram82_run0 0 0 4 5 (96400643942885) false = box30129_15_gram82_left := by decide +kernel

private def box30129_15_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram82_run0 0 0 4 5 (96400643942885) true).map Grid.toRows)
private def box30129_15_gram82_right : Option (Grid 12) := box30129_15_gram82_rightRows.map Grid.ofRows
private theorem box30129_15_gram82_right_eq : splitChild? row30129Orientation.signs box30129_15_gram82_run0 0 0 4 5 (96400643942885) true = box30129_15_gram82_right := by decide +kernel

private def box30129_15_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram82_left.bind (run row30129Orientation.signs 11 0x425186b5219465828652425186b52194915465828652))).map Grid.toRows)
private def box30129_15_gram83_run0 : Option (Grid 12) := box30129_15_gram83_run0Rows.map Grid.ofRows
private theorem box30129_15_gram83_run0_eq : (box30129_15_gram82_left.bind (run row30129Orientation.signs 11 0x425186b5219465828652425186b52194915465828652)) = box30129_15_gram83_run0 := by decide +kernel

private theorem box30129_15_gram83_run : box30129_15_gram82_left.bind (run row30129Orientation.signs 11 0x425186b5219465828652425186b52194915465828652) = box30129_15_gram83_run0 :=
  box30129_15_gram83_run0_eq

private def box30129_15_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram83_run0 0 0 2 8 (-159274720698590) false).map Grid.toRows)
private def box30129_15_gram83_left : Option (Grid 12) := box30129_15_gram83_leftRows.map Grid.ofRows
private theorem box30129_15_gram83_left_eq : splitChild? row30129Orientation.signs box30129_15_gram83_run0 0 0 2 8 (-159274720698590) false = box30129_15_gram83_left := by decide +kernel

private def box30129_15_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram83_run0 0 0 2 8 (-159274720698590) true).map Grid.toRows)
private def box30129_15_gram83_right : Option (Grid 12) := box30129_15_gram83_rightRows.map Grid.ofRows
private theorem box30129_15_gram83_right_eq : splitChild? row30129Orientation.signs box30129_15_gram83_run0 0 0 2 8 (-159274720698590) true = box30129_15_gram83_right := by decide +kernel

private def box30129_15_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram83_left.bind (run row30129Orientation.signs 32 0x6021217071206120721061baa6b821b572a5b1957195ba85a265a16575848764756476546073706365828562865260a1645161ba74b964b8b1a6b586b28686b5b7a5b495b195ba85a685a165b1947684a074b7547654215465828562a062865261526451a6b864b8b58686b5a685a285b46575a46582856286526152645161baa6b8b1a6b58686b5ba85a685a485a465b1942194658285628652615261424251a6b864b886b5a685b48542852194658285628652425186b52194a6826582865242b886b5b28565828652))).map Grid.toRows)
private def box30129_15_gram84_run0 : Option (Grid 12) := box30129_15_gram84_run0Rows.map Grid.ofRows
private theorem box30129_15_gram84_run0_eq : (box30129_15_gram83_left.bind (run row30129Orientation.signs 32 0x6021217071206120721061baa6b821b572a5b1957195ba85a265a16575848764756476546073706365828562865260a1645161ba74b964b8b1a6b586b28686b5b7a5b495b195ba85a685a165b1947684a074b7547654215465828562a062865261526451a6b864b8b58686b5a685a285b46575a46582856286526152645161baa6b8b1a6b58686b5ba85a685a485a465b1942194658285628652615261424251a6b864b886b5a685b48542852194658285628652425186b52194a6826582865242b886b5b28565828652)) = box30129_15_gram84_run0 := by decide +kernel

private def box30129_15_gram84_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram84_run0.bind (run row30129Orientation.signs 32 0x6021217071206120721061baa6b821b572a5b1957195ba85a265a16575848764756476546073706365828562865260a1645161ba74b964b8b1a6b586b28686b5b7a5b495b195ba85a685a165b1947684a074b7547654215465828562a062865261526451a6b864b8b58686b5a685a285b46575a46582856286526152645161baa6b8b1a6b58686b5ba85))).map Grid.toRows)
private def box30129_15_gram84_run32 : Option (Grid 12) := box30129_15_gram84_run32Rows.map Grid.ofRows
private theorem box30129_15_gram84_run32_eq : (box30129_15_gram84_run0.bind (run row30129Orientation.signs 32 0x6021217071206120721061baa6b821b572a5b1957195ba85a265a16575848764756476546073706365828562865260a1645161ba74b964b8b1a6b586b28686b5b7a5b495b195ba85a685a165b1947684a074b7547654215465828562a062865261526451a6b864b8b58686b5a685a285b46575a46582856286526152645161baa6b8b1a6b58686b5ba85)) = box30129_15_gram84_run32 := by decide +kernel

private def box30129_15_gram84_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram84_run32.bind (run row30129Orientation.signs 32 0x6021217071206120721061baa6b821b572a5b1957195ba85a265a16575848764756476546073706365828562865260a1645161ba74b964b8b1a6b586b28686b5b7a5b495b195ba85a685))).map Grid.toRows)
private def box30129_15_gram84_run64 : Option (Grid 12) := box30129_15_gram84_run64Rows.map Grid.ofRows
private theorem box30129_15_gram84_run64_eq : (box30129_15_gram84_run32.bind (run row30129Orientation.signs 32 0x6021217071206120721061baa6b821b572a5b1957195ba85a265a16575848764756476546073706365828562865260a1645161ba74b964b8b1a6b586b28686b5b7a5b495b195ba85a685)) = box30129_15_gram84_run64 := by decide +kernel

private def box30129_15_gram84_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram84_run64.bind (run row30129Orientation.signs 5 0x60212170712061207210))).map Grid.toRows)
private def box30129_15_gram84_run96 : Option (Grid 12) := box30129_15_gram84_run96Rows.map Grid.ofRows
private theorem box30129_15_gram84_run96_eq : (box30129_15_gram84_run64.bind (run row30129Orientation.signs 5 0x60212170712061207210)) = box30129_15_gram84_run96 := by decide +kernel

private theorem box30129_15_gram84_run : box30129_15_gram83_left.bind (run row30129Orientation.signs 101 0x6021217071206120721061baa6b821b572a5b1957195ba85a265a16575848764756476546073706365828562865260a1645161ba74b964b8b1a6b586b28686b5b7a5b495b195ba85a685a165b1947684a074b7547654215465828562a062865261526451a6b864b8b58686b5a685a285b46575a46582856286526152645161baa6b8b1a6b58686b5ba85a685a485a465b1942194658285628652615261424251a6b864b886b5a685b48542852194658285628652425186b52194a6826582865242b886b5b28565828652) = box30129_15_gram84_run96 :=
  run_from_eq row30129Orientation.signs 32 69 0x6021217071206120721061baa6b821b572a5b1957195ba85a265a16575848764756476546073706365828562865260a1645161ba74b964b8b1a6b586b28686b5b7a5b495b195ba85a685a165b1947684a074b7547654215465828562a062865261526451a6b864b8b58686b5a685a285b46575a46582856286526152645161baa6b8b1a6b58686b5ba85a685a485a465b1942194658285628652615261424251a6b864b886b5a685b48542852194658285628652425186b52194a6826582865242b886b5b28565828652 box30129_15_gram84_run0_eq (run_from_eq row30129Orientation.signs 32 37 0x6021217071206120721061baa6b821b572a5b1957195ba85a265a16575848764756476546073706365828562865260a1645161ba74b964b8b1a6b586b28686b5b7a5b495b195ba85a685a165b1947684a074b7547654215465828562a062865261526451a6b864b8b58686b5a685a285b46575a46582856286526152645161baa6b8b1a6b58686b5ba85 box30129_15_gram84_run32_eq (run_from_eq row30129Orientation.signs 32 5 0x6021217071206120721061baa6b821b572a5b1957195ba85a265a16575848764756476546073706365828562865260a1645161ba74b964b8b1a6b586b28686b5b7a5b495b195ba85a685 box30129_15_gram84_run64_eq (box30129_15_gram84_run96_eq)))

def box30129_15_gram84 : Tree 12 := .close 101 0x6021217071206120721061baa6b821b572a5b1957195ba85a265a16575848764756476546073706365828562865260a1645161ba74b964b8b1a6b586b28686b5b7a5b495b195ba85a685a165b1947684a074b7547654215465828562a062865261526451a6b864b8b58686b5a685a285b46575a46582856286526152645161baa6b8b1a6b58686b5ba85a685a485a465b1942194658285628652615261424251a6b864b886b5a685b48542852194658285628652425186b52194a6826582865242b886b5b28565828652
private theorem box30129_15_gram84_checked : box30129_15_gram84.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram83_left = true :=
  Tree.checkToFrom_close_eq box30129_15_gram84_run (by decide +kernel)

private def box30129_15_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram83_right.bind (run row30129Orientation.signs 11 0x86b5a68265828652425186b52194658242b886b56582))).map Grid.toRows)
private def box30129_15_gram85_run0 : Option (Grid 12) := box30129_15_gram85_run0Rows.map Grid.ofRows
private theorem box30129_15_gram85_run0_eq : (box30129_15_gram83_right.bind (run row30129Orientation.signs 11 0x86b5a68265828652425186b52194658242b886b56582)) = box30129_15_gram85_run0 := by decide +kernel

private theorem box30129_15_gram85_run : box30129_15_gram83_right.bind (run row30129Orientation.signs 11 0x86b5a68265828652425186b52194658242b886b56582) = box30129_15_gram85_run0 :=
  box30129_15_gram85_run0_eq

private def box30129_15_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram85_run0 0 0 5 8 (-73256194283294) false).map Grid.toRows)
private def box30129_15_gram85_left : Option (Grid 12) := box30129_15_gram85_leftRows.map Grid.ofRows
private theorem box30129_15_gram85_left_eq : splitChild? row30129Orientation.signs box30129_15_gram85_run0 0 0 5 8 (-73256194283294) false = box30129_15_gram85_left := by decide +kernel

private def box30129_15_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram85_run0 0 0 5 8 (-73256194283294) true).map Grid.toRows)
private def box30129_15_gram85_right : Option (Grid 12) := box30129_15_gram85_rightRows.map Grid.ofRows
private theorem box30129_15_gram85_right_eq : splitChild? row30129Orientation.signs box30129_15_gram85_run0 0 0 5 8 (-73256194283294) true = box30129_15_gram85_right := by decide +kernel

private def box30129_15_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram85_left.bind (run row30129Orientation.signs 32 0x6073604260a1a071407170417120706340626052504164b872a5719575a472a476546154406286526052502164b842b886b5a485b465a46521546582a652645161ba64b8b1a686b5ba85a685b485b285a2854285b26575a465826152))).map Grid.toRows)
private def box30129_15_gram86_run0 : Option (Grid 12) := box30129_15_gram86_run0Rows.map Grid.ofRows
private theorem box30129_15_gram86_run0_eq : (box30129_15_gram85_left.bind (run row30129Orientation.signs 32 0x6073604260a1a071407170417120706340626052504164b872a5719575a472a476546154406286526052502164b842b886b5a485b465a46521546582a652645161ba64b8b1a686b5ba85a685b485b285a2854285b26575a465826152)) = box30129_15_gram86_run0 := by decide +kernel

private def box30129_15_gram86_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram86_run0.bind (run row30129Orientation.signs 14 0x6073604260a1a071407170417120706340626052504164b872a57195))).map Grid.toRows)
private def box30129_15_gram86_run32 : Option (Grid 12) := box30129_15_gram86_run32Rows.map Grid.ofRows
private theorem box30129_15_gram86_run32_eq : (box30129_15_gram86_run0.bind (run row30129Orientation.signs 14 0x6073604260a1a071407170417120706340626052504164b872a57195)) = box30129_15_gram86_run32 := by decide +kernel

private theorem box30129_15_gram86_run : box30129_15_gram85_left.bind (run row30129Orientation.signs 46 0x6073604260a1a071407170417120706340626052504164b872a5719575a472a476546154406286526052502164b842b886b5a485b465a46521546582a652645161ba64b8b1a686b5ba85a685b485b285a2854285b26575a465826152) = box30129_15_gram86_run32 :=
  run_from_eq row30129Orientation.signs 32 14 0x6073604260a1a071407170417120706340626052504164b872a5719575a472a476546154406286526052502164b842b886b5a485b465a46521546582a652645161ba64b8b1a686b5ba85a685b485b285a2854285b26575a465826152 box30129_15_gram86_run0_eq (box30129_15_gram86_run32_eq)

def box30129_15_gram86 : Tree 12 := .close 46 0x6073604260a1a071407170417120706340626052504164b872a5719575a472a476546154406286526052502164b842b886b5a485b465a46521546582a652645161ba64b8b1a686b5ba85a685b485b285a2854285b26575a465826152
private theorem box30129_15_gram86_checked : box30129_15_gram86.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram85_left = true :=
  Tree.checkToFrom_close_eq box30129_15_gram86_run (by decide +kernel)

private def box30129_15_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram85_right.bind (run row30129Orientation.signs 4 0x865265b886b58652))).map Grid.toRows)
private def box30129_15_gram87_run0 : Option (Grid 12) := box30129_15_gram87_run0Rows.map Grid.ofRows
private theorem box30129_15_gram87_run0_eq : (box30129_15_gram85_right.bind (run row30129Orientation.signs 4 0x865265b886b58652)) = box30129_15_gram87_run0 := by decide +kernel

private theorem box30129_15_gram87_run : box30129_15_gram85_right.bind (run row30129Orientation.signs 4 0x865265b886b58652) = box30129_15_gram87_run0 :=
  box30129_15_gram87_run0_eq

def box30129_15_gram87 : Tree 12 := .close 4 0x865265b886b58652
private theorem box30129_15_gram87_checked : box30129_15_gram87.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram85_right = true :=
  Tree.checkToFrom_close_eq box30129_15_gram87_run (by decide +kernel)

def box30129_15_gram85 : Tree 12 := .split 11 0x86b5a68265828652425186b52194658242b886b56582 5 8 (-73256194283294) box30129_15_gram86 box30129_15_gram87
private theorem box30129_15_gram85_checked : box30129_15_gram85.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram83_right = true :=
  Tree.checkToFrom_split_eq box30129_15_gram85_run box30129_15_gram85_left_eq box30129_15_gram85_right_eq box30129_15_gram86_checked box30129_15_gram87_checked

def box30129_15_gram83 : Tree 12 := .split 11 0x425186b5219465828652425186b52194915465828652 2 8 (-159274720698590) box30129_15_gram84 box30129_15_gram85
private theorem box30129_15_gram83_checked : box30129_15_gram83.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram82_left = true :=
  Tree.checkToFrom_split_eq box30129_15_gram83_run box30129_15_gram83_left_eq box30129_15_gram83_right_eq box30129_15_gram84_checked box30129_15_gram85_checked

private def box30129_15_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram82_right.bind (run row30129Orientation.signs 32 0x86b56582865286b56582865286b56582865286b56582865286b5658286b56582865286b5658286b565828652425186b5b194219465828652425142b886b5b485b26521949854915465828652))).map Grid.toRows)
private def box30129_15_gram88_run0 : Option (Grid 12) := box30129_15_gram88_run0Rows.map Grid.ofRows
private theorem box30129_15_gram88_run0_eq : (box30129_15_gram82_right.bind (run row30129Orientation.signs 32 0x86b56582865286b56582865286b56582865286b56582865286b5658286b56582865286b5658286b565828652425186b5b194219465828652425142b886b5b485b26521949854915465828652)) = box30129_15_gram88_run0 := by decide +kernel

private def box30129_15_gram88_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram88_run0.bind (run row30129Orientation.signs 6 0x86b56582865286b565828652))).map Grid.toRows)
private def box30129_15_gram88_run32 : Option (Grid 12) := box30129_15_gram88_run32Rows.map Grid.ofRows
private theorem box30129_15_gram88_run32_eq : (box30129_15_gram88_run0.bind (run row30129Orientation.signs 6 0x86b56582865286b565828652)) = box30129_15_gram88_run32 := by decide +kernel

private theorem box30129_15_gram88_run : box30129_15_gram82_right.bind (run row30129Orientation.signs 38 0x86b56582865286b56582865286b56582865286b56582865286b5658286b56582865286b5658286b565828652425186b5b194219465828652425142b886b5b485b26521949854915465828652) = box30129_15_gram88_run32 :=
  run_from_eq row30129Orientation.signs 32 6 0x86b56582865286b56582865286b56582865286b56582865286b5658286b56582865286b5658286b565828652425186b5b194219465828652425142b886b5b485b26521949854915465828652 box30129_15_gram88_run0_eq (box30129_15_gram88_run32_eq)

private def box30129_15_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram88_run32 0 0 2 8 (-159274720698590) false).map Grid.toRows)
private def box30129_15_gram88_left : Option (Grid 12) := box30129_15_gram88_leftRows.map Grid.ofRows
private theorem box30129_15_gram88_left_eq : splitChild? row30129Orientation.signs box30129_15_gram88_run32 0 0 2 8 (-159274720698590) false = box30129_15_gram88_left := by decide +kernel

private def box30129_15_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram88_run32 0 0 2 8 (-159274720698590) true).map Grid.toRows)
private def box30129_15_gram88_right : Option (Grid 12) := box30129_15_gram88_rightRows.map Grid.ofRows
private theorem box30129_15_gram88_right_eq : splitChild? row30129Orientation.signs box30129_15_gram88_run32 0 0 2 8 (-159274720698590) true = box30129_15_gram88_right := by decide +kernel

private def box30129_15_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram88_left.bind (run row30129Orientation.signs 32 0xb195b165b5949154b4926152425154b942b8b586b486b28686b5b285658285628652645164b8b58686b5658285628652615261bab1a686b5ba85a685658285628652614264b886b52194a682658285628652615242b886b5b28565828652))).map Grid.toRows)
private def box30129_15_gram89_run0 : Option (Grid 12) := box30129_15_gram89_run0Rows.map Grid.ofRows
private theorem box30129_15_gram89_run0_eq : (box30129_15_gram88_left.bind (run row30129Orientation.signs 32 0xb195b165b5949154b4926152425154b942b8b586b486b28686b5b285658285628652645164b8b58686b5658285628652615261bab1a686b5ba85a685658285628652614264b886b52194a682658285628652615242b886b5b28565828652)) = box30129_15_gram89_run0 := by decide +kernel

private def box30129_15_gram89_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram89_run0.bind (run row30129Orientation.signs 15 0xb195b165b5949154b4926152425154b942b8b586b486b28686b5b2856582))).map Grid.toRows)
private def box30129_15_gram89_run32 : Option (Grid 12) := box30129_15_gram89_run32Rows.map Grid.ofRows
private theorem box30129_15_gram89_run32_eq : (box30129_15_gram89_run0.bind (run row30129Orientation.signs 15 0xb195b165b5949154b4926152425154b942b8b586b486b28686b5b2856582)) = box30129_15_gram89_run32 := by decide +kernel

private theorem box30129_15_gram89_run : box30129_15_gram88_left.bind (run row30129Orientation.signs 47 0xb195b165b5949154b4926152425154b942b8b586b486b28686b5b285658285628652645164b8b58686b5658285628652615261bab1a686b5ba85a685658285628652614264b886b52194a682658285628652615242b886b5b28565828652) = box30129_15_gram89_run32 :=
  run_from_eq row30129Orientation.signs 32 15 0xb195b165b5949154b4926152425154b942b8b586b486b28686b5b285658285628652645164b8b58686b5658285628652615261bab1a686b5ba85a685658285628652614264b886b52194a682658285628652615242b886b5b28565828652 box30129_15_gram89_run0_eq (box30129_15_gram89_run32_eq)

def box30129_15_gram89 : Tree 12 := .close 47 0xb195b165b5949154b4926152425154b942b8b586b486b28686b5b285658285628652645164b8b58686b5658285628652615261bab1a686b5ba85a685658285628652614264b886b52194a682658285628652615242b886b5b28565828652
private theorem box30129_15_gram89_checked : box30129_15_gram89.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram88_left = true :=
  Tree.checkToFrom_close_eq box30129_15_gram89_run (by decide +kernel)

private def box30129_15_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram88_right.bind (run row30129Orientation.signs 32 0x6073604240517041718042b87195b265b2948194986487647564965476547063658250828062406280526052506164514051504164b886b5608561546582406261528052605250426451504164b842b886b5b4657654658240628652615260326451321061ba64b886b5a685a68265828652615261423120321064b886b5b26521946582865242b886b5b285b2656582))).map Grid.toRows)
private def box30129_15_gram90_run0 : Option (Grid 12) := box30129_15_gram90_run0Rows.map Grid.ofRows
private theorem box30129_15_gram90_run0_eq : (box30129_15_gram88_right.bind (run row30129Orientation.signs 32 0x6073604240517041718042b87195b265b2948194986487647564965476547063658250828062406280526052506164514051504164b886b5608561546582406261528052605250426451504164b842b886b5b4657654658240628652615260326451321061ba64b886b5a685a68265828652615261423120321064b886b5b26521946582865242b886b5b285b2656582)) = box30129_15_gram90_run0 := by decide +kernel

private def box30129_15_gram90_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram90_run0.bind (run row30129Orientation.signs 32 0x6073604240517041718042b87195b265b2948194986487647564965476547063658250828062406280526052506164514051504164b886b5608561546582406261528052605250426451504164b842b8))).map Grid.toRows)
private def box30129_15_gram90_run32 : Option (Grid 12) := box30129_15_gram90_run32Rows.map Grid.ofRows
private theorem box30129_15_gram90_run32_eq : (box30129_15_gram90_run0.bind (run row30129Orientation.signs 32 0x6073604240517041718042b87195b265b2948194986487647564965476547063658250828062406280526052506164514051504164b886b5608561546582406261528052605250426451504164b842b8)) = box30129_15_gram90_run32 := by decide +kernel

private def box30129_15_gram90_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram90_run32.bind (run row30129Orientation.signs 8 0x6073604240517041718042b87195b265))).map Grid.toRows)
private def box30129_15_gram90_run64 : Option (Grid 12) := box30129_15_gram90_run64Rows.map Grid.ofRows
private theorem box30129_15_gram90_run64_eq : (box30129_15_gram90_run32.bind (run row30129Orientation.signs 8 0x6073604240517041718042b87195b265)) = box30129_15_gram90_run64 := by decide +kernel

private theorem box30129_15_gram90_run : box30129_15_gram88_right.bind (run row30129Orientation.signs 72 0x6073604240517041718042b87195b265b2948194986487647564965476547063658250828062406280526052506164514051504164b886b5608561546582406261528052605250426451504164b842b886b5b4657654658240628652615260326451321061ba64b886b5a685a68265828652615261423120321064b886b5b26521946582865242b886b5b285b2656582) = box30129_15_gram90_run64 :=
  run_from_eq row30129Orientation.signs 32 40 0x6073604240517041718042b87195b265b2948194986487647564965476547063658250828062406280526052506164514051504164b886b5608561546582406261528052605250426451504164b842b886b5b4657654658240628652615260326451321061ba64b886b5a685a68265828652615261423120321064b886b5b26521946582865242b886b5b285b2656582 box30129_15_gram90_run0_eq (run_from_eq row30129Orientation.signs 32 8 0x6073604240517041718042b87195b265b2948194986487647564965476547063658250828062406280526052506164514051504164b886b5608561546582406261528052605250426451504164b842b8 box30129_15_gram90_run32_eq (box30129_15_gram90_run64_eq))

def box30129_15_gram90 : Tree 12 := .close 72 0x6073604240517041718042b87195b265b2948194986487647564965476547063658250828062406280526052506164514051504164b886b5608561546582406261528052605250426451504164b842b886b5b4657654658240628652615260326451321061ba64b886b5a685a68265828652615261423120321064b886b5b26521946582865242b886b5b285b2656582
private theorem box30129_15_gram90_checked : box30129_15_gram90.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram88_right = true :=
  Tree.checkToFrom_close_eq box30129_15_gram90_run (by decide +kernel)

def box30129_15_gram88 : Tree 12 := .split 38 0x86b56582865286b56582865286b56582865286b56582865286b5658286b56582865286b5658286b565828652425186b5b194219465828652425142b886b5b485b26521949854915465828652 2 8 (-159274720698590) box30129_15_gram89 box30129_15_gram90
private theorem box30129_15_gram88_checked : box30129_15_gram88.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram82_right = true :=
  Tree.checkToFrom_split_eq box30129_15_gram88_run box30129_15_gram88_left_eq box30129_15_gram88_right_eq box30129_15_gram89_checked box30129_15_gram90_checked

def box30129_15_gram82 : Tree 12 := .split 9 0xb194a65242b8ba85b485b285a285b185b265 4 5 (96400643942885) box30129_15_gram83 box30129_15_gram88
private theorem box30129_15_gram82_checked : box30129_15_gram82.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram81_left = true :=
  Tree.checkToFrom_split_eq box30129_15_gram82_run box30129_15_gram82_left_eq box30129_15_gram82_right_eq box30129_15_gram83_checked box30129_15_gram88_checked

private def box30129_15_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram81_right.bind (run row30129Orientation.signs 8 0x856265b886b56582865286b565828652))).map Grid.toRows)
private def box30129_15_gram91_run0 : Option (Grid 12) := box30129_15_gram91_run0Rows.map Grid.ofRows
private theorem box30129_15_gram91_run0_eq : (box30129_15_gram81_right.bind (run row30129Orientation.signs 8 0x856265b886b56582865286b565828652)) = box30129_15_gram91_run0 := by decide +kernel

private theorem box30129_15_gram91_run : box30129_15_gram81_right.bind (run row30129Orientation.signs 8 0x856265b886b56582865286b565828652) = box30129_15_gram91_run0 :=
  box30129_15_gram91_run0_eq

def box30129_15_gram91 : Tree 12 := .close 8 0x856265b886b56582865286b565828652
private theorem box30129_15_gram91_checked : box30129_15_gram91.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram81_right = true :=
  Tree.checkToFrom_close_eq box30129_15_gram91_run (by decide +kernel)

def box30129_15_gram81 : Tree 12 := .split 2 0x65828652 5 8 (-58796253506730) box30129_15_gram82 box30129_15_gram91
private theorem box30129_15_gram81_checked : box30129_15_gram81.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram69_right = true :=
  Tree.checkToFrom_split_eq box30129_15_gram81_run box30129_15_gram81_left_eq box30129_15_gram81_right_eq box30129_15_gram82_checked box30129_15_gram91_checked

def box30129_15_gram69 : Tree 12 := .split 0 0x0 2 8 (-176082766348873) box30129_15_gram70 box30129_15_gram81
private theorem box30129_15_gram69_checked : box30129_15_gram69.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram67_right = true :=
  Tree.checkToFrom_split_eq box30129_15_gram69_run box30129_15_gram69_left_eq box30129_15_gram69_right_eq box30129_15_gram70_checked box30129_15_gram81_checked

def box30129_15_gram67 : Tree 12 := .split 0 0x0 4 5 (75518390487554) box30129_15_gram68 box30129_15_gram69
theorem box30129_15_gram67_checked : box30129_15_gram67.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram3_right = true :=
  Tree.checkToFrom_split_eq box30129_15_gram67_run box30129_15_gram67_left_eq box30129_15_gram67_right_eq box30129_15_gram68_checked box30129_15_gram69_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
