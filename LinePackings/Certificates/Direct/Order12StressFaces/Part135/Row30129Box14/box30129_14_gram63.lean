module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box14.Bounds

/-! # Gram checks for row 30129 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30129_14_gram63_run : box30129_14_gram3_right.bind (run row30129Orientation.signs 0 0x0) = box30129_14_gram3_right :=
  run_from_zero row30129Orientation.signs 0 box30129_14_gram3_right

private def box30129_14_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram3_right 0 0 4 5 (74983650737726) false).map Grid.toRows)
private def box30129_14_gram63_left : Option (Grid 12) := box30129_14_gram63_leftRows.map Grid.ofRows
private theorem box30129_14_gram63_left_eq : splitChild? row30129Orientation.signs box30129_14_gram3_right 0 0 4 5 (74983650737726) false = box30129_14_gram63_left := by decide +kernel

private def box30129_14_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram3_right 0 0 4 5 (74983650737726) true).map Grid.toRows)
private def box30129_14_gram63_right : Option (Grid 12) := box30129_14_gram63_rightRows.map Grid.ofRows
private theorem box30129_14_gram63_right_eq : splitChild? row30129Orientation.signs box30129_14_gram3_right 0 0 4 5 (74983650737726) true = box30129_14_gram63_right := by decide +kernel

private def box30129_14_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram63_left.bind (run row30129Orientation.signs 20 0xb784b7548754549174b9b487b784b75487549154549174b9b495b4857594b75491545491b4959154))).map Grid.toRows)
private def box30129_14_gram64_run0 : Option (Grid 12) := box30129_14_gram64_run0Rows.map Grid.ofRows
private theorem box30129_14_gram64_run0_eq : (box30129_14_gram63_left.bind (run row30129Orientation.signs 20 0xb784b7548754549174b9b487b784b75487549154549174b9b495b4857594b75491545491b4959154)) = box30129_14_gram64_run0 := by decide +kernel

private theorem box30129_14_gram64_run : box30129_14_gram63_left.bind (run row30129Orientation.signs 20 0xb784b7548754549174b9b487b784b75487549154549174b9b495b4857594b75491545491b4959154) = box30129_14_gram64_run0 :=
  box30129_14_gram64_run0_eq

def box30129_14_gram64 : Tree 12 := .close 20 0xb784b7548754549174b9b487b784b75487549154549174b9b495b4857594b75491545491b4959154
private theorem box30129_14_gram64_checked : box30129_14_gram64.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram63_left = true :=
  Tree.checkToFrom_close_eq box30129_14_gram64_run (by decide +kernel)

private def box30129_14_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram63_right.bind (run row30129Orientation.signs 1 0x9154))).map Grid.toRows)
private def box30129_14_gram65_run0 : Option (Grid 12) := box30129_14_gram65_run0Rows.map Grid.ofRows
private theorem box30129_14_gram65_run0_eq : (box30129_14_gram63_right.bind (run row30129Orientation.signs 1 0x9154)) = box30129_14_gram65_run0 := by decide +kernel

private theorem box30129_14_gram65_run : box30129_14_gram63_right.bind (run row30129Orientation.signs 1 0x9154) = box30129_14_gram65_run0 :=
  box30129_14_gram65_run0_eq

private def box30129_14_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram65_run0 0 0 2 8 (-175278183727877) false).map Grid.toRows)
private def box30129_14_gram65_left : Option (Grid 12) := box30129_14_gram65_leftRows.map Grid.ofRows
private theorem box30129_14_gram65_left_eq : splitChild? row30129Orientation.signs box30129_14_gram65_run0 0 0 2 8 (-175278183727877) false = box30129_14_gram65_left := by decide +kernel

private def box30129_14_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram65_run0 0 0 2 8 (-175278183727877) true).map Grid.toRows)
private def box30129_14_gram65_right : Option (Grid 12) := box30129_14_gram65_rightRows.map Grid.ofRows
private theorem box30129_14_gram65_right_eq : splitChild? row30129Orientation.signs box30129_14_gram65_run0 0 0 2 8 (-175278183727877) true = box30129_14_gram65_right := by decide +kernel

private def box30129_14_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram65_left.bind (run row30129Orientation.signs 1 0x8562))).map Grid.toRows)
private def box30129_14_gram66_run0 : Option (Grid 12) := box30129_14_gram66_run0Rows.map Grid.ofRows
private theorem box30129_14_gram66_run0_eq : (box30129_14_gram65_left.bind (run row30129Orientation.signs 1 0x8562)) = box30129_14_gram66_run0 := by decide +kernel

private theorem box30129_14_gram66_run : box30129_14_gram65_left.bind (run row30129Orientation.signs 1 0x8562) = box30129_14_gram66_run0 :=
  box30129_14_gram66_run0_eq

private def box30129_14_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram66_run0 0 0 4 5 (96116716691252) false).map Grid.toRows)
private def box30129_14_gram66_left : Option (Grid 12) := box30129_14_gram66_leftRows.map Grid.ofRows
private theorem box30129_14_gram66_left_eq : splitChild? row30129Orientation.signs box30129_14_gram66_run0 0 0 4 5 (96116716691252) false = box30129_14_gram66_left := by decide +kernel

private def box30129_14_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram66_run0 0 0 4 5 (96116716691252) true).map Grid.toRows)
private def box30129_14_gram66_right : Option (Grid 12) := box30129_14_gram66_rightRows.map Grid.ofRows
private theorem box30129_14_gram66_right_eq : splitChild? row30129Orientation.signs box30129_14_gram66_run0 0 0 4 5 (96116716691252) true = box30129_14_gram66_right := by decide +kernel

private theorem box30129_14_gram67_run : box30129_14_gram66_left.bind (run row30129Orientation.signs 0 0x0) = box30129_14_gram66_left :=
  run_from_zero row30129Orientation.signs 0 box30129_14_gram66_left

private def box30129_14_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram66_left 0 0 5 8 (-68683582195074) false).map Grid.toRows)
private def box30129_14_gram67_left : Option (Grid 12) := box30129_14_gram67_leftRows.map Grid.ofRows
private theorem box30129_14_gram67_left_eq : splitChild? row30129Orientation.signs box30129_14_gram66_left 0 0 5 8 (-68683582195074) false = box30129_14_gram67_left := by decide +kernel

private def box30129_14_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram66_left 0 0 5 8 (-68683582195074) true).map Grid.toRows)
private def box30129_14_gram67_right : Option (Grid 12) := box30129_14_gram67_rightRows.map Grid.ofRows
private theorem box30129_14_gram67_right_eq : splitChild? row30129Orientation.signs box30129_14_gram66_left 0 0 5 8 (-68683582195074) true = box30129_14_gram67_right := by decide +kernel

private def box30129_14_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram67_left.bind (run row30129Orientation.signs 5 0x86526582865265828652))).map Grid.toRows)
private def box30129_14_gram68_run0 : Option (Grid 12) := box30129_14_gram68_run0Rows.map Grid.ofRows
private theorem box30129_14_gram68_run0_eq : (box30129_14_gram67_left.bind (run row30129Orientation.signs 5 0x86526582865265828652)) = box30129_14_gram68_run0 := by decide +kernel

private theorem box30129_14_gram68_run : box30129_14_gram67_left.bind (run row30129Orientation.signs 5 0x86526582865265828652) = box30129_14_gram68_run0 :=
  box30129_14_gram68_run0_eq

private def box30129_14_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram68_run0 0 0 2 8 (-192303802735192) false).map Grid.toRows)
private def box30129_14_gram68_left : Option (Grid 12) := box30129_14_gram68_leftRows.map Grid.ofRows
private theorem box30129_14_gram68_left_eq : splitChild? row30129Orientation.signs box30129_14_gram68_run0 0 0 2 8 (-192303802735192) false = box30129_14_gram68_left := by decide +kernel

private def box30129_14_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram68_run0 0 0 2 8 (-192303802735192) true).map Grid.toRows)
private def box30129_14_gram68_right : Option (Grid 12) := box30129_14_gram68_rightRows.map Grid.ofRows
private theorem box30129_14_gram68_right_eq : splitChild? row30129Orientation.signs box30129_14_gram68_run0 0 0 2 8 (-192303802735192) true = box30129_14_gram68_right := by decide +kernel

private def box30129_14_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram68_left.bind (run row30129Orientation.signs 5 0x865265b886b565828652))).map Grid.toRows)
private def box30129_14_gram69_run0 : Option (Grid 12) := box30129_14_gram69_run0Rows.map Grid.ofRows
private theorem box30129_14_gram69_run0_eq : (box30129_14_gram68_left.bind (run row30129Orientation.signs 5 0x865265b886b565828652)) = box30129_14_gram69_run0 := by decide +kernel

private theorem box30129_14_gram69_run : box30129_14_gram68_left.bind (run row30129Orientation.signs 5 0x865265b886b565828652) = box30129_14_gram69_run0 :=
  box30129_14_gram69_run0_eq

def box30129_14_gram69 : Tree 12 := .close 5 0x865265b886b565828652
private theorem box30129_14_gram69_checked : box30129_14_gram69.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram68_left = true :=
  Tree.checkToFrom_close_eq box30129_14_gram69_run (by decide +kernel)

private def box30129_14_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram68_right.bind (run row30129Orientation.signs 4 0x856265b886b56582))).map Grid.toRows)
private def box30129_14_gram70_run0 : Option (Grid 12) := box30129_14_gram70_run0Rows.map Grid.ofRows
private theorem box30129_14_gram70_run0_eq : (box30129_14_gram68_right.bind (run row30129Orientation.signs 4 0x856265b886b56582)) = box30129_14_gram70_run0 := by decide +kernel

private theorem box30129_14_gram70_run : box30129_14_gram68_right.bind (run row30129Orientation.signs 4 0x856265b886b56582) = box30129_14_gram70_run0 :=
  box30129_14_gram70_run0_eq

def box30129_14_gram70 : Tree 12 := .close 4 0x856265b886b56582
private theorem box30129_14_gram70_checked : box30129_14_gram70.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram68_right = true :=
  Tree.checkToFrom_close_eq box30129_14_gram70_run (by decide +kernel)

def box30129_14_gram68 : Tree 12 := .split 5 0x86526582865265828652 2 8 (-192303802735192) box30129_14_gram69 box30129_14_gram70
private theorem box30129_14_gram68_checked : box30129_14_gram68.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram67_left = true :=
  Tree.checkToFrom_split_eq box30129_14_gram68_run box30129_14_gram68_left_eq box30129_14_gram68_right_eq box30129_14_gram69_checked box30129_14_gram70_checked

private def box30129_14_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram67_right.bind (run row30129Orientation.signs 3 0x856265b88652))).map Grid.toRows)
private def box30129_14_gram71_run0 : Option (Grid 12) := box30129_14_gram71_run0Rows.map Grid.ofRows
private theorem box30129_14_gram71_run0_eq : (box30129_14_gram67_right.bind (run row30129Orientation.signs 3 0x856265b88652)) = box30129_14_gram71_run0 := by decide +kernel

private theorem box30129_14_gram71_run : box30129_14_gram67_right.bind (run row30129Orientation.signs 3 0x856265b88652) = box30129_14_gram71_run0 :=
  box30129_14_gram71_run0_eq

def box30129_14_gram71 : Tree 12 := .close 3 0x856265b88652
private theorem box30129_14_gram71_checked : box30129_14_gram71.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram67_right = true :=
  Tree.checkToFrom_close_eq box30129_14_gram71_run (by decide +kernel)

def box30129_14_gram67 : Tree 12 := .split 0 0x0 5 8 (-68683582195074) box30129_14_gram68 box30129_14_gram71
private theorem box30129_14_gram67_checked : box30129_14_gram67.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram66_left = true :=
  Tree.checkToFrom_split_eq box30129_14_gram67_run box30129_14_gram67_left_eq box30129_14_gram67_right_eq box30129_14_gram68_checked box30129_14_gram71_checked

private theorem box30129_14_gram72_run : box30129_14_gram66_right.bind (run row30129Orientation.signs 0 0x0) = box30129_14_gram66_right :=
  run_from_zero row30129Orientation.signs 0 box30129_14_gram66_right

private def box30129_14_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram66_right 0 0 5 8 (-68683582195074) false).map Grid.toRows)
private def box30129_14_gram72_left : Option (Grid 12) := box30129_14_gram72_leftRows.map Grid.ofRows
private theorem box30129_14_gram72_left_eq : splitChild? row30129Orientation.signs box30129_14_gram66_right 0 0 5 8 (-68683582195074) false = box30129_14_gram72_left := by decide +kernel

private def box30129_14_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram66_right 0 0 5 8 (-68683582195074) true).map Grid.toRows)
private def box30129_14_gram72_right : Option (Grid 12) := box30129_14_gram72_rightRows.map Grid.ofRows
private theorem box30129_14_gram72_right_eq : splitChild? row30129Orientation.signs box30129_14_gram66_right 0 0 5 8 (-68683582195074) true = box30129_14_gram72_right := by decide +kernel

private def box30129_14_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram72_left.bind (run row30129Orientation.signs 5 0x86526582865265828652))).map Grid.toRows)
private def box30129_14_gram73_run0 : Option (Grid 12) := box30129_14_gram73_run0Rows.map Grid.ofRows
private theorem box30129_14_gram73_run0_eq : (box30129_14_gram72_left.bind (run row30129Orientation.signs 5 0x86526582865265828652)) = box30129_14_gram73_run0 := by decide +kernel

private theorem box30129_14_gram73_run : box30129_14_gram72_left.bind (run row30129Orientation.signs 5 0x86526582865265828652) = box30129_14_gram73_run0 :=
  box30129_14_gram73_run0_eq

private def box30129_14_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram73_run0 0 0 2 8 (-192303802735192) false).map Grid.toRows)
private def box30129_14_gram73_left : Option (Grid 12) := box30129_14_gram73_leftRows.map Grid.ofRows
private theorem box30129_14_gram73_left_eq : splitChild? row30129Orientation.signs box30129_14_gram73_run0 0 0 2 8 (-192303802735192) false = box30129_14_gram73_left := by decide +kernel

private def box30129_14_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram73_run0 0 0 2 8 (-192303802735192) true).map Grid.toRows)
private def box30129_14_gram73_right : Option (Grid 12) := box30129_14_gram73_rightRows.map Grid.ofRows
private theorem box30129_14_gram73_right_eq : splitChild? row30129Orientation.signs box30129_14_gram73_run0 0 0 2 8 (-192303802735192) true = box30129_14_gram73_right := by decide +kernel

private def box30129_14_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram73_left.bind (run row30129Orientation.signs 5 0x865265b886b565828652))).map Grid.toRows)
private def box30129_14_gram74_run0 : Option (Grid 12) := box30129_14_gram74_run0Rows.map Grid.ofRows
private theorem box30129_14_gram74_run0_eq : (box30129_14_gram73_left.bind (run row30129Orientation.signs 5 0x865265b886b565828652)) = box30129_14_gram74_run0 := by decide +kernel

private theorem box30129_14_gram74_run : box30129_14_gram73_left.bind (run row30129Orientation.signs 5 0x865265b886b565828652) = box30129_14_gram74_run0 :=
  box30129_14_gram74_run0_eq

def box30129_14_gram74 : Tree 12 := .close 5 0x865265b886b565828652
private theorem box30129_14_gram74_checked : box30129_14_gram74.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram73_left = true :=
  Tree.checkToFrom_close_eq box30129_14_gram74_run (by decide +kernel)

private def box30129_14_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram73_right.bind (run row30129Orientation.signs 4 0x856265b886b56582))).map Grid.toRows)
private def box30129_14_gram75_run0 : Option (Grid 12) := box30129_14_gram75_run0Rows.map Grid.ofRows
private theorem box30129_14_gram75_run0_eq : (box30129_14_gram73_right.bind (run row30129Orientation.signs 4 0x856265b886b56582)) = box30129_14_gram75_run0 := by decide +kernel

private theorem box30129_14_gram75_run : box30129_14_gram73_right.bind (run row30129Orientation.signs 4 0x856265b886b56582) = box30129_14_gram75_run0 :=
  box30129_14_gram75_run0_eq

def box30129_14_gram75 : Tree 12 := .close 4 0x856265b886b56582
private theorem box30129_14_gram75_checked : box30129_14_gram75.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram73_right = true :=
  Tree.checkToFrom_close_eq box30129_14_gram75_run (by decide +kernel)

def box30129_14_gram73 : Tree 12 := .split 5 0x86526582865265828652 2 8 (-192303802735192) box30129_14_gram74 box30129_14_gram75
private theorem box30129_14_gram73_checked : box30129_14_gram73.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram72_left = true :=
  Tree.checkToFrom_split_eq box30129_14_gram73_run box30129_14_gram73_left_eq box30129_14_gram73_right_eq box30129_14_gram74_checked box30129_14_gram75_checked

private def box30129_14_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram72_right.bind (run row30129Orientation.signs 3 0x856265b88652))).map Grid.toRows)
private def box30129_14_gram76_run0 : Option (Grid 12) := box30129_14_gram76_run0Rows.map Grid.ofRows
private theorem box30129_14_gram76_run0_eq : (box30129_14_gram72_right.bind (run row30129Orientation.signs 3 0x856265b88652)) = box30129_14_gram76_run0 := by decide +kernel

private theorem box30129_14_gram76_run : box30129_14_gram72_right.bind (run row30129Orientation.signs 3 0x856265b88652) = box30129_14_gram76_run0 :=
  box30129_14_gram76_run0_eq

def box30129_14_gram76 : Tree 12 := .close 3 0x856265b88652
private theorem box30129_14_gram76_checked : box30129_14_gram76.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram72_right = true :=
  Tree.checkToFrom_close_eq box30129_14_gram76_run (by decide +kernel)

def box30129_14_gram72 : Tree 12 := .split 0 0x0 5 8 (-68683582195074) box30129_14_gram73 box30129_14_gram76
private theorem box30129_14_gram72_checked : box30129_14_gram72.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram66_right = true :=
  Tree.checkToFrom_split_eq box30129_14_gram72_run box30129_14_gram72_left_eq box30129_14_gram72_right_eq box30129_14_gram73_checked box30129_14_gram76_checked

def box30129_14_gram66 : Tree 12 := .split 1 0x8562 4 5 (96116716691252) box30129_14_gram67 box30129_14_gram72
private theorem box30129_14_gram66_checked : box30129_14_gram66.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram65_left = true :=
  Tree.checkToFrom_split_eq box30129_14_gram66_run box30129_14_gram66_left_eq box30129_14_gram66_right_eq box30129_14_gram67_checked box30129_14_gram72_checked

private def box30129_14_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram65_right.bind (run row30129Orientation.signs 4 0x6582865265828652))).map Grid.toRows)
private def box30129_14_gram77_run0 : Option (Grid 12) := box30129_14_gram77_run0Rows.map Grid.ofRows
private theorem box30129_14_gram77_run0_eq : (box30129_14_gram65_right.bind (run row30129Orientation.signs 4 0x6582865265828652)) = box30129_14_gram77_run0 := by decide +kernel

private theorem box30129_14_gram77_run : box30129_14_gram65_right.bind (run row30129Orientation.signs 4 0x6582865265828652) = box30129_14_gram77_run0 :=
  box30129_14_gram77_run0_eq

private def box30129_14_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram77_run0 0 0 5 8 (-57961003630782) false).map Grid.toRows)
private def box30129_14_gram77_left : Option (Grid 12) := box30129_14_gram77_leftRows.map Grid.ofRows
private theorem box30129_14_gram77_left_eq : splitChild? row30129Orientation.signs box30129_14_gram77_run0 0 0 5 8 (-57961003630782) false = box30129_14_gram77_left := by decide +kernel

private def box30129_14_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram77_run0 0 0 5 8 (-57961003630782) true).map Grid.toRows)
private def box30129_14_gram77_right : Option (Grid 12) := box30129_14_gram77_rightRows.map Grid.ofRows
private theorem box30129_14_gram77_right_eq : splitChild? row30129Orientation.signs box30129_14_gram77_run0 0 0 5 8 (-57961003630782) true = box30129_14_gram77_right := by decide +kernel

private def box30129_14_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram77_left.bind (run row30129Orientation.signs 7 0xb194a652ba85b485b285a285b185))).map Grid.toRows)
private def box30129_14_gram78_run0 : Option (Grid 12) := box30129_14_gram78_run0Rows.map Grid.ofRows
private theorem box30129_14_gram78_run0_eq : (box30129_14_gram77_left.bind (run row30129Orientation.signs 7 0xb194a652ba85b485b285a285b185)) = box30129_14_gram78_run0 := by decide +kernel

private theorem box30129_14_gram78_run : box30129_14_gram77_left.bind (run row30129Orientation.signs 7 0xb194a652ba85b485b285a285b185) = box30129_14_gram78_run0 :=
  box30129_14_gram78_run0_eq

private def box30129_14_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram78_run0 0 0 4 5 (96116716691252) false).map Grid.toRows)
private def box30129_14_gram78_left : Option (Grid 12) := box30129_14_gram78_leftRows.map Grid.ofRows
private theorem box30129_14_gram78_left_eq : splitChild? row30129Orientation.signs box30129_14_gram78_run0 0 0 4 5 (96116716691252) false = box30129_14_gram78_left := by decide +kernel

private def box30129_14_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram78_run0 0 0 4 5 (96116716691252) true).map Grid.toRows)
private def box30129_14_gram78_right : Option (Grid 12) := box30129_14_gram78_rightRows.map Grid.ofRows
private theorem box30129_14_gram78_right_eq : splitChild? row30129Orientation.signs box30129_14_gram78_run0 0 0 4 5 (96116716691252) true = box30129_14_gram78_right := by decide +kernel

private def box30129_14_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram78_left.bind (run row30129Orientation.signs 17 0x86b5658286b56582865286b56582865286b56582865286b5658286b5915465828652))).map Grid.toRows)
private def box30129_14_gram79_run0 : Option (Grid 12) := box30129_14_gram79_run0Rows.map Grid.ofRows
private theorem box30129_14_gram79_run0_eq : (box30129_14_gram78_left.bind (run row30129Orientation.signs 17 0x86b5658286b56582865286b56582865286b56582865286b5658286b5915465828652)) = box30129_14_gram79_run0 := by decide +kernel

private theorem box30129_14_gram79_run : box30129_14_gram78_left.bind (run row30129Orientation.signs 17 0x86b5658286b56582865286b56582865286b56582865286b5658286b5915465828652) = box30129_14_gram79_run0 :=
  box30129_14_gram79_run0_eq

private def box30129_14_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram79_run0 0 0 2 8 (-158252564720562) false).map Grid.toRows)
private def box30129_14_gram79_left : Option (Grid 12) := box30129_14_gram79_leftRows.map Grid.ofRows
private theorem box30129_14_gram79_left_eq : splitChild? row30129Orientation.signs box30129_14_gram79_run0 0 0 2 8 (-158252564720562) false = box30129_14_gram79_left := by decide +kernel

private def box30129_14_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram79_run0 0 0 2 8 (-158252564720562) true).map Grid.toRows)
private def box30129_14_gram79_right : Option (Grid 12) := box30129_14_gram79_rightRows.map Grid.ofRows
private theorem box30129_14_gram79_right_eq : splitChild? row30129Orientation.signs box30129_14_gram79_run0 0 0 2 8 (-158252564720562) true = box30129_14_gram79_right := by decide +kernel

private def box30129_14_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram79_left.bind (run row30129Orientation.signs 32 0x81b6b1a686b581b561b5b195ba85a685b194658285628652615261ba65b8b1a6b58686b5ba85a685b485658285628652b152615261424251b586b28686b542852194a68265828562865264b842b8b28686b5b28565828652))).map Grid.toRows)
private def box30129_14_gram80_run0 : Option (Grid 12) := box30129_14_gram80_run0Rows.map Grid.ofRows
private theorem box30129_14_gram80_run0_eq : (box30129_14_gram79_left.bind (run row30129Orientation.signs 32 0x81b6b1a686b581b561b5b195ba85a685b194658285628652615261ba65b8b1a6b58686b5ba85a685b485658285628652b152615261424251b586b28686b542852194a68265828562865264b842b8b28686b5b28565828652)) = box30129_14_gram80_run0 := by decide +kernel

private def box30129_14_gram80_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram80_run0.bind (run row30129Orientation.signs 12 0x81b6b1a686b581b561b5b195ba85a685b194658285628652))).map Grid.toRows)
private def box30129_14_gram80_run32 : Option (Grid 12) := box30129_14_gram80_run32Rows.map Grid.ofRows
private theorem box30129_14_gram80_run32_eq : (box30129_14_gram80_run0.bind (run row30129Orientation.signs 12 0x81b6b1a686b581b561b5b195ba85a685b194658285628652)) = box30129_14_gram80_run32 := by decide +kernel

private theorem box30129_14_gram80_run : box30129_14_gram79_left.bind (run row30129Orientation.signs 44 0x81b6b1a686b581b561b5b195ba85a685b194658285628652615261ba65b8b1a6b58686b5ba85a685b485658285628652b152615261424251b586b28686b542852194a68265828562865264b842b8b28686b5b28565828652) = box30129_14_gram80_run32 :=
  run_from_eq row30129Orientation.signs 32 12 0x81b6b1a686b581b561b5b195ba85a685b194658285628652615261ba65b8b1a6b58686b5ba85a685b485658285628652b152615261424251b586b28686b542852194a68265828562865264b842b8b28686b5b28565828652 box30129_14_gram80_run0_eq (box30129_14_gram80_run32_eq)

def box30129_14_gram80 : Tree 12 := .close 44 0x81b6b1a686b581b561b5b195ba85a685b194658285628652615261ba65b8b1a6b58686b5ba85a685b485658285628652b152615261424251b586b28686b542852194a68265828562865264b842b8b28686b5b28565828652
private theorem box30129_14_gram80_checked : box30129_14_gram80.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram79_left = true :=
  Tree.checkToFrom_close_eq box30129_14_gram80_run (by decide +kernel)

private def box30129_14_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram79_right.bind (run row30129Orientation.signs 32 0x50b6508686b5b0856085b0656054607380524051704150417120721070635082b0628062406260525041765472544062605250217264215464b842b87195b46575a4645161ba6487b1a6b286a685a46587647654658286526152614264b886b5648575a4658286b5a685215465828652425186b542852194a682658242b886b5b285b2656582))).map Grid.toRows)
private def box30129_14_gram81_run0 : Option (Grid 12) := box30129_14_gram81_run0Rows.map Grid.ofRows
private theorem box30129_14_gram81_run0_eq : (box30129_14_gram79_right.bind (run row30129Orientation.signs 32 0x50b6508686b5b0856085b0656054607380524051704150417120721070635082b0628062406260525041765472544062605250217264215464b842b87195b46575a4645161ba6487b1a6b286a685a46587647654658286526152614264b886b5648575a4658286b5a685215465828652425186b542852194a682658242b886b5b285b2656582)) = box30129_14_gram81_run0 := by decide +kernel

private def box30129_14_gram81_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram81_run0.bind (run row30129Orientation.signs 32 0x50b6508686b5b0856085b0656054607380524051704150417120721070635082b0628062406260525041765472544062605250217264215464b842b87195b46575a4645161ba))).map Grid.toRows)
private def box30129_14_gram81_run32 : Option (Grid 12) := box30129_14_gram81_run32Rows.map Grid.ofRows
private theorem box30129_14_gram81_run32_eq : (box30129_14_gram81_run0.bind (run row30129Orientation.signs 32 0x50b6508686b5b0856085b0656054607380524051704150417120721070635082b0628062406260525041765472544062605250217264215464b842b87195b46575a4645161ba)) = box30129_14_gram81_run32 := by decide +kernel

private def box30129_14_gram81_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram81_run32.bind (run row30129Orientation.signs 3 0x50b6508686b5))).map Grid.toRows)
private def box30129_14_gram81_run64 : Option (Grid 12) := box30129_14_gram81_run64Rows.map Grid.ofRows
private theorem box30129_14_gram81_run64_eq : (box30129_14_gram81_run32.bind (run row30129Orientation.signs 3 0x50b6508686b5)) = box30129_14_gram81_run64 := by decide +kernel

private theorem box30129_14_gram81_run : box30129_14_gram79_right.bind (run row30129Orientation.signs 67 0x50b6508686b5b0856085b0656054607380524051704150417120721070635082b0628062406260525041765472544062605250217264215464b842b87195b46575a4645161ba6487b1a6b286a685a46587647654658286526152614264b886b5648575a4658286b5a685215465828652425186b542852194a682658242b886b5b285b2656582) = box30129_14_gram81_run64 :=
  run_from_eq row30129Orientation.signs 32 35 0x50b6508686b5b0856085b0656054607380524051704150417120721070635082b0628062406260525041765472544062605250217264215464b842b87195b46575a4645161ba6487b1a6b286a685a46587647654658286526152614264b886b5648575a4658286b5a685215465828652425186b542852194a682658242b886b5b285b2656582 box30129_14_gram81_run0_eq (run_from_eq row30129Orientation.signs 32 3 0x50b6508686b5b0856085b0656054607380524051704150417120721070635082b0628062406260525041765472544062605250217264215464b842b87195b46575a4645161ba box30129_14_gram81_run32_eq (box30129_14_gram81_run64_eq))

def box30129_14_gram81 : Tree 12 := .close 67 0x50b6508686b5b0856085b0656054607380524051704150417120721070635082b0628062406260525041765472544062605250217264215464b842b87195b46575a4645161ba6487b1a6b286a685a46587647654658286526152614264b886b5648575a4658286b5a685215465828652425186b542852194a682658242b886b5b285b2656582
private theorem box30129_14_gram81_checked : box30129_14_gram81.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram79_right = true :=
  Tree.checkToFrom_close_eq box30129_14_gram81_run (by decide +kernel)

def box30129_14_gram79 : Tree 12 := .split 17 0x86b5658286b56582865286b56582865286b56582865286b5658286b5915465828652 2 8 (-158252564720562) box30129_14_gram80 box30129_14_gram81
private theorem box30129_14_gram79_checked : box30129_14_gram79.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram78_left = true :=
  Tree.checkToFrom_split_eq box30129_14_gram79_run box30129_14_gram79_left_eq box30129_14_gram79_right_eq box30129_14_gram80_checked box30129_14_gram81_checked

private def box30129_14_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram78_right.bind (run row30129Orientation.signs 20 0x86b5658286b5658286b56582865286b565828652425186b52194658242b886b5b485b26591546582))).map Grid.toRows)
private def box30129_14_gram82_run0 : Option (Grid 12) := box30129_14_gram82_run0Rows.map Grid.ofRows
private theorem box30129_14_gram82_run0_eq : (box30129_14_gram78_right.bind (run row30129Orientation.signs 20 0x86b5658286b5658286b56582865286b565828652425186b52194658242b886b5b485b26591546582)) = box30129_14_gram82_run0 := by decide +kernel

private theorem box30129_14_gram82_run : box30129_14_gram78_right.bind (run row30129Orientation.signs 20 0x86b5658286b5658286b56582865286b565828652425186b52194658242b886b5b485b26591546582) = box30129_14_gram82_run0 :=
  box30129_14_gram82_run0_eq

private def box30129_14_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram82_run0 0 0 2 8 (-158252564720562) false).map Grid.toRows)
private def box30129_14_gram82_left : Option (Grid 12) := box30129_14_gram82_leftRows.map Grid.ofRows
private theorem box30129_14_gram82_left_eq : splitChild? row30129Orientation.signs box30129_14_gram82_run0 0 0 2 8 (-158252564720562) false = box30129_14_gram82_left := by decide +kernel

private def box30129_14_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram82_run0 0 0 2 8 (-158252564720562) true).map Grid.toRows)
private def box30129_14_gram82_right : Option (Grid 12) := box30129_14_gram82_rightRows.map Grid.ofRows
private theorem box30129_14_gram82_right_eq : splitChild? row30129Orientation.signs box30129_14_gram82_run0 0 0 2 8 (-158252564720562) true = box30129_14_gram82_right := by decide +kernel

private def box30129_14_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram82_left.bind (run row30129Orientation.signs 31 0xb195b165b194915465828562615261ba54b965b8b1a6b58686b5ba85a685b485658285628652614264b8b58686b5658285628652615286b5a68265828652))).map Grid.toRows)
private def box30129_14_gram83_run0 : Option (Grid 12) := box30129_14_gram83_run0Rows.map Grid.ofRows
private theorem box30129_14_gram83_run0_eq : (box30129_14_gram82_left.bind (run row30129Orientation.signs 31 0xb195b165b194915465828562615261ba54b965b8b1a6b58686b5ba85a685b485658285628652614264b8b58686b5658285628652615286b5a68265828652)) = box30129_14_gram83_run0 := by decide +kernel

private theorem box30129_14_gram83_run : box30129_14_gram82_left.bind (run row30129Orientation.signs 31 0xb195b165b194915465828562615261ba54b965b8b1a6b58686b5ba85a685b485658285628652614264b8b58686b5658285628652615286b5a68265828652) = box30129_14_gram83_run0 :=
  box30129_14_gram83_run0_eq

def box30129_14_gram83 : Tree 12 := .close 31 0xb195b165b194915465828562615261ba54b965b8b1a6b58686b5ba85a685b485658285628652614264b8b58686b5658285628652615286b5a68265828652
private theorem box30129_14_gram83_checked : box30129_14_gram83.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram82_left = true :=
  Tree.checkToFrom_close_eq box30129_14_gram83_run (by decide +kernel)

private def box30129_14_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram82_right.bind (run row30129Orientation.signs 28 0x6541612064b860858052504250416582406286b56485608565828062865280526052502164b886b521946582865242b886b5b285b2656582))).map Grid.toRows)
private def box30129_14_gram84_run0 : Option (Grid 12) := box30129_14_gram84_run0Rows.map Grid.ofRows
private theorem box30129_14_gram84_run0_eq : (box30129_14_gram82_right.bind (run row30129Orientation.signs 28 0x6541612064b860858052504250416582406286b56485608565828062865280526052502164b886b521946582865242b886b5b285b2656582)) = box30129_14_gram84_run0 := by decide +kernel

private theorem box30129_14_gram84_run : box30129_14_gram82_right.bind (run row30129Orientation.signs 28 0x6541612064b860858052504250416582406286b56485608565828062865280526052502164b886b521946582865242b886b5b285b2656582) = box30129_14_gram84_run0 :=
  box30129_14_gram84_run0_eq

def box30129_14_gram84 : Tree 12 := .close 28 0x6541612064b860858052504250416582406286b56485608565828062865280526052502164b886b521946582865242b886b5b285b2656582
private theorem box30129_14_gram84_checked : box30129_14_gram84.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram82_right = true :=
  Tree.checkToFrom_close_eq box30129_14_gram84_run (by decide +kernel)

def box30129_14_gram82 : Tree 12 := .split 20 0x86b5658286b5658286b56582865286b565828652425186b52194658242b886b5b485b26591546582 2 8 (-158252564720562) box30129_14_gram83 box30129_14_gram84
private theorem box30129_14_gram82_checked : box30129_14_gram82.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram78_right = true :=
  Tree.checkToFrom_split_eq box30129_14_gram82_run box30129_14_gram82_left_eq box30129_14_gram82_right_eq box30129_14_gram83_checked box30129_14_gram84_checked

def box30129_14_gram78 : Tree 12 := .split 7 0xb194a652ba85b485b285a285b185 4 5 (96116716691252) box30129_14_gram79 box30129_14_gram82
private theorem box30129_14_gram78_checked : box30129_14_gram78.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram77_left = true :=
  Tree.checkToFrom_split_eq box30129_14_gram78_run box30129_14_gram78_left_eq box30129_14_gram78_right_eq box30129_14_gram79_checked box30129_14_gram82_checked

private def box30129_14_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram77_right.bind (run row30129Orientation.signs 5 0x856265b886b565828652))).map Grid.toRows)
private def box30129_14_gram85_run0 : Option (Grid 12) := box30129_14_gram85_run0Rows.map Grid.ofRows
private theorem box30129_14_gram85_run0_eq : (box30129_14_gram77_right.bind (run row30129Orientation.signs 5 0x856265b886b565828652)) = box30129_14_gram85_run0 := by decide +kernel

private theorem box30129_14_gram85_run : box30129_14_gram77_right.bind (run row30129Orientation.signs 5 0x856265b886b565828652) = box30129_14_gram85_run0 :=
  box30129_14_gram85_run0_eq

def box30129_14_gram85 : Tree 12 := .close 5 0x856265b886b565828652
private theorem box30129_14_gram85_checked : box30129_14_gram85.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram77_right = true :=
  Tree.checkToFrom_close_eq box30129_14_gram85_run (by decide +kernel)

def box30129_14_gram77 : Tree 12 := .split 4 0x6582865265828652 5 8 (-57961003630782) box30129_14_gram78 box30129_14_gram85
private theorem box30129_14_gram77_checked : box30129_14_gram77.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram65_right = true :=
  Tree.checkToFrom_split_eq box30129_14_gram77_run box30129_14_gram77_left_eq box30129_14_gram77_right_eq box30129_14_gram78_checked box30129_14_gram85_checked

def box30129_14_gram65 : Tree 12 := .split 1 0x9154 2 8 (-175278183727877) box30129_14_gram66 box30129_14_gram77
private theorem box30129_14_gram65_checked : box30129_14_gram65.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram63_right = true :=
  Tree.checkToFrom_split_eq box30129_14_gram65_run box30129_14_gram65_left_eq box30129_14_gram65_right_eq box30129_14_gram66_checked box30129_14_gram77_checked

def box30129_14_gram63 : Tree 12 := .split 0 0x0 4 5 (74983650737726) box30129_14_gram64 box30129_14_gram65
theorem box30129_14_gram63_checked : box30129_14_gram63.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram3_right = true :=
  Tree.checkToFrom_split_eq box30129_14_gram63_run box30129_14_gram63_left_eq box30129_14_gram63_right_eq box30129_14_gram64_checked box30129_14_gram65_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
