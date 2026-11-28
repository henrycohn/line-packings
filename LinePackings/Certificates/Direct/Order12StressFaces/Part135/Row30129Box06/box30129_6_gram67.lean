module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box06.Bounds

/-! # Gram checks for row 30129 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30129_6_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_6_gram1_right.bind (run row30129Orientation.signs 3 0xb48575a45041))).map Grid.toRows)
private def box30129_6_gram67_run0 : Option (Grid 12) := box30129_6_gram67_run0Rows.map Grid.ofRows
private theorem box30129_6_gram67_run0_eq : (box30129_6_gram1_right.bind (run row30129Orientation.signs 3 0xb48575a45041)) = box30129_6_gram67_run0 := by decide +kernel

private theorem box30129_6_gram67_run : box30129_6_gram1_right.bind (run row30129Orientation.signs 3 0xb48575a45041) = box30129_6_gram67_run0 :=
  box30129_6_gram67_run0_eq

private def box30129_6_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_6_gram67_run0 0 0 2 8 (-131876873571903) false).map Grid.toRows)
private def box30129_6_gram67_left : Option (Grid 12) := box30129_6_gram67_leftRows.map Grid.ofRows
private theorem box30129_6_gram67_left_eq : splitChild? row30129Orientation.signs box30129_6_gram67_run0 0 0 2 8 (-131876873571903) false = box30129_6_gram67_left := by decide +kernel

private def box30129_6_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_6_gram67_run0 0 0 2 8 (-131876873571903) true).map Grid.toRows)
private def box30129_6_gram67_right : Option (Grid 12) := box30129_6_gram67_rightRows.map Grid.ofRows
private theorem box30129_6_gram67_right_eq : splitChild? row30129Orientation.signs box30129_6_gram67_run0 0 0 2 8 (-131876873571903) true = box30129_6_gram67_right := by decide +kernel

private theorem box30129_6_gram68_run : box30129_6_gram67_left.bind (run row30129Orientation.signs 0 0x0) = box30129_6_gram67_left :=
  run_from_zero row30129Orientation.signs 0 box30129_6_gram67_left

private def box30129_6_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_6_gram67_left 0 0 5 8 (-82294194938272) false).map Grid.toRows)
private def box30129_6_gram68_left : Option (Grid 12) := box30129_6_gram68_leftRows.map Grid.ofRows
private theorem box30129_6_gram68_left_eq : splitChild? row30129Orientation.signs box30129_6_gram67_left 0 0 5 8 (-82294194938272) false = box30129_6_gram68_left := by decide +kernel

private def box30129_6_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_6_gram67_left 0 0 5 8 (-82294194938272) true).map Grid.toRows)
private def box30129_6_gram68_right : Option (Grid 12) := box30129_6_gram68_rightRows.map Grid.ofRows
private theorem box30129_6_gram68_right_eq : splitChild? row30129Orientation.signs box30129_6_gram67_left 0 0 5 8 (-82294194938272) true = box30129_6_gram68_right := by decide +kernel

private def box30129_6_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_6_gram68_left.bind (run row30129Orientation.signs 1 0xb485))).map Grid.toRows)
private def box30129_6_gram69_run0 : Option (Grid 12) := box30129_6_gram69_run0Rows.map Grid.ofRows
private theorem box30129_6_gram69_run0_eq : (box30129_6_gram68_left.bind (run row30129Orientation.signs 1 0xb485)) = box30129_6_gram69_run0 := by decide +kernel

private theorem box30129_6_gram69_run : box30129_6_gram68_left.bind (run row30129Orientation.signs 1 0xb485) = box30129_6_gram69_run0 :=
  box30129_6_gram69_run0_eq

private def box30129_6_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_6_gram69_run0 0 0 2 8 (-169125404029473) false).map Grid.toRows)
private def box30129_6_gram69_left : Option (Grid 12) := box30129_6_gram69_leftRows.map Grid.ofRows
private theorem box30129_6_gram69_left_eq : splitChild? row30129Orientation.signs box30129_6_gram69_run0 0 0 2 8 (-169125404029473) false = box30129_6_gram69_left := by decide +kernel

private def box30129_6_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_6_gram69_run0 0 0 2 8 (-169125404029473) true).map Grid.toRows)
private def box30129_6_gram69_right : Option (Grid 12) := box30129_6_gram69_rightRows.map Grid.ofRows
private theorem box30129_6_gram69_right_eq : splitChild? row30129Orientation.signs box30129_6_gram69_run0 0 0 2 8 (-169125404029473) true = box30129_6_gram69_right := by decide +kernel

private theorem box30129_6_gram70_run : box30129_6_gram69_left.bind (run row30129Orientation.signs 0 0x0) = box30129_6_gram69_left :=
  run_from_zero row30129Orientation.signs 0 box30129_6_gram69_left

private def box30129_6_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_6_gram69_left 0 0 4 5 (145694461219489) false).map Grid.toRows)
private def box30129_6_gram70_left : Option (Grid 12) := box30129_6_gram70_leftRows.map Grid.ofRows
private theorem box30129_6_gram70_left_eq : splitChild? row30129Orientation.signs box30129_6_gram69_left 0 0 4 5 (145694461219489) false = box30129_6_gram70_left := by decide +kernel

private def box30129_6_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_6_gram69_left 0 0 4 5 (145694461219489) true).map Grid.toRows)
private def box30129_6_gram70_right : Option (Grid 12) := box30129_6_gram70_rightRows.map Grid.ofRows
private theorem box30129_6_gram70_right_eq : splitChild? row30129Orientation.signs box30129_6_gram69_left 0 0 4 5 (145694461219489) true = box30129_6_gram70_right := by decide +kernel

private def box30129_6_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_6_gram70_left.bind (run row30129Orientation.signs 2 0xb1949154))).map Grid.toRows)
private def box30129_6_gram71_run0 : Option (Grid 12) := box30129_6_gram71_run0Rows.map Grid.ofRows
private theorem box30129_6_gram71_run0_eq : (box30129_6_gram70_left.bind (run row30129Orientation.signs 2 0xb1949154)) = box30129_6_gram71_run0 := by decide +kernel

private theorem box30129_6_gram71_run : box30129_6_gram70_left.bind (run row30129Orientation.signs 2 0xb1949154) = box30129_6_gram71_run0 :=
  box30129_6_gram71_run0_eq

private def box30129_6_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_6_gram71_run0 0 0 5 8 (-109268671061398) false).map Grid.toRows)
private def box30129_6_gram71_left : Option (Grid 12) := box30129_6_gram71_leftRows.map Grid.ofRows
private theorem box30129_6_gram71_left_eq : splitChild? row30129Orientation.signs box30129_6_gram71_run0 0 0 5 8 (-109268671061398) false = box30129_6_gram71_left := by decide +kernel

private def box30129_6_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_6_gram71_run0 0 0 5 8 (-109268671061398) true).map Grid.toRows)
private def box30129_6_gram71_right : Option (Grid 12) := box30129_6_gram71_rightRows.map Grid.ofRows
private theorem box30129_6_gram71_right_eq : splitChild? row30129Orientation.signs box30129_6_gram71_run0 0 0 5 8 (-109268671061398) true = box30129_6_gram71_right := by decide +kernel

private def box30129_6_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_6_gram71_left.bind (run row30129Orientation.signs 1 0x8054))).map Grid.toRows)
private def box30129_6_gram72_run0 : Option (Grid 12) := box30129_6_gram72_run0Rows.map Grid.ofRows
private theorem box30129_6_gram72_run0_eq : (box30129_6_gram71_left.bind (run row30129Orientation.signs 1 0x8054)) = box30129_6_gram72_run0 := by decide +kernel

private theorem box30129_6_gram72_run : box30129_6_gram71_left.bind (run row30129Orientation.signs 1 0x8054) = box30129_6_gram72_run0 :=
  box30129_6_gram72_run0_eq

def box30129_6_gram72 : Tree 12 := .close 1 0x8054
private theorem box30129_6_gram72_checked : box30129_6_gram72.checkToFrom row30129Orientation.signs (fun _ => false) box30129_6_gram71_left = true :=
  Tree.checkToFrom_close_eq box30129_6_gram72_run (by decide +kernel)

private def box30129_6_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_6_gram71_right.bind (run row30129Orientation.signs 18 0x86b56582865286b56582865286b56582865286b565828652a6b586b5ba85a48565828652))).map Grid.toRows)
private def box30129_6_gram73_run0 : Option (Grid 12) := box30129_6_gram73_run0Rows.map Grid.ofRows
private theorem box30129_6_gram73_run0_eq : (box30129_6_gram71_right.bind (run row30129Orientation.signs 18 0x86b56582865286b56582865286b56582865286b565828652a6b586b5ba85a48565828652)) = box30129_6_gram73_run0 := by decide +kernel

private theorem box30129_6_gram73_run : box30129_6_gram71_right.bind (run row30129Orientation.signs 18 0x86b56582865286b56582865286b56582865286b565828652a6b586b5ba85a48565828652) = box30129_6_gram73_run0 :=
  box30129_6_gram73_run0_eq

private def box30129_6_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_6_gram73_run0 0 0 2 8 (-187749669258258) false).map Grid.toRows)
private def box30129_6_gram73_left : Option (Grid 12) := box30129_6_gram73_leftRows.map Grid.ofRows
private theorem box30129_6_gram73_left_eq : splitChild? row30129Orientation.signs box30129_6_gram73_run0 0 0 2 8 (-187749669258258) false = box30129_6_gram73_left := by decide +kernel

private def box30129_6_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_6_gram73_run0 0 0 2 8 (-187749669258258) true).map Grid.toRows)
private def box30129_6_gram73_right : Option (Grid 12) := box30129_6_gram73_rightRows.map Grid.ofRows
private theorem box30129_6_gram73_right_eq : splitChild? row30129Orientation.signs box30129_6_gram73_run0 0 0 2 8 (-187749669258258) true = box30129_6_gram73_right := by decide +kernel

private def box30129_6_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_6_gram73_left.bind (run row30129Orientation.signs 5 0x865265b886b565828652))).map Grid.toRows)
private def box30129_6_gram74_run0 : Option (Grid 12) := box30129_6_gram74_run0Rows.map Grid.ofRows
private theorem box30129_6_gram74_run0_eq : (box30129_6_gram73_left.bind (run row30129Orientation.signs 5 0x865265b886b565828652)) = box30129_6_gram74_run0 := by decide +kernel

private theorem box30129_6_gram74_run : box30129_6_gram73_left.bind (run row30129Orientation.signs 5 0x865265b886b565828652) = box30129_6_gram74_run0 :=
  box30129_6_gram74_run0_eq

def box30129_6_gram74 : Tree 12 := .close 5 0x865265b886b565828652
private theorem box30129_6_gram74_checked : box30129_6_gram74.checkToFrom row30129Orientation.signs (fun _ => false) box30129_6_gram73_left = true :=
  Tree.checkToFrom_close_eq box30129_6_gram74_run (by decide +kernel)

private def box30129_6_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_6_gram73_right.bind (run row30129Orientation.signs 26 0x42b992b8b2a882b5b265a2656584986498549654658285628652a642425121baa6b864b842b886b56485b285a285b26565828652))).map Grid.toRows)
private def box30129_6_gram75_run0 : Option (Grid 12) := box30129_6_gram75_run0Rows.map Grid.ofRows
private theorem box30129_6_gram75_run0_eq : (box30129_6_gram73_right.bind (run row30129Orientation.signs 26 0x42b992b8b2a882b5b265a2656584986498549654658285628652a642425121baa6b864b842b886b56485b285a285b26565828652)) = box30129_6_gram75_run0 := by decide +kernel

private theorem box30129_6_gram75_run : box30129_6_gram73_right.bind (run row30129Orientation.signs 26 0x42b992b8b2a882b5b265a2656584986498549654658285628652a642425121baa6b864b842b886b56485b285a285b26565828652) = box30129_6_gram75_run0 :=
  box30129_6_gram75_run0_eq

def box30129_6_gram75 : Tree 12 := .close 26 0x42b992b8b2a882b5b265a2656584986498549654658285628652a642425121baa6b864b842b886b56485b285a285b26565828652
private theorem box30129_6_gram75_checked : box30129_6_gram75.checkToFrom row30129Orientation.signs (fun _ => false) box30129_6_gram73_right = true :=
  Tree.checkToFrom_close_eq box30129_6_gram75_run (by decide +kernel)

def box30129_6_gram73 : Tree 12 := .split 18 0x86b56582865286b56582865286b56582865286b565828652a6b586b5ba85a48565828652 2 8 (-187749669258258) box30129_6_gram74 box30129_6_gram75
private theorem box30129_6_gram73_checked : box30129_6_gram73.checkToFrom row30129Orientation.signs (fun _ => false) box30129_6_gram71_right = true :=
  Tree.checkToFrom_split_eq box30129_6_gram73_run box30129_6_gram73_left_eq box30129_6_gram73_right_eq box30129_6_gram74_checked box30129_6_gram75_checked

def box30129_6_gram71 : Tree 12 := .split 2 0xb1949154 5 8 (-109268671061398) box30129_6_gram72 box30129_6_gram73
private theorem box30129_6_gram71_checked : box30129_6_gram71.checkToFrom row30129Orientation.signs (fun _ => false) box30129_6_gram70_left = true :=
  Tree.checkToFrom_split_eq box30129_6_gram71_run box30129_6_gram71_left_eq box30129_6_gram71_right_eq box30129_6_gram72_checked box30129_6_gram73_checked

private def box30129_6_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_6_gram70_right.bind (run row30129Orientation.signs 1 0x8054))).map Grid.toRows)
private def box30129_6_gram76_run0 : Option (Grid 12) := box30129_6_gram76_run0Rows.map Grid.ofRows
private theorem box30129_6_gram76_run0_eq : (box30129_6_gram70_right.bind (run row30129Orientation.signs 1 0x8054)) = box30129_6_gram76_run0 := by decide +kernel

private theorem box30129_6_gram76_run : box30129_6_gram70_right.bind (run row30129Orientation.signs 1 0x8054) = box30129_6_gram76_run0 :=
  box30129_6_gram76_run0_eq

def box30129_6_gram76 : Tree 12 := .close 1 0x8054
private theorem box30129_6_gram76_checked : box30129_6_gram76.checkToFrom row30129Orientation.signs (fun _ => false) box30129_6_gram70_right = true :=
  Tree.checkToFrom_close_eq box30129_6_gram76_run (by decide +kernel)

def box30129_6_gram70 : Tree 12 := .split 0 0x0 4 5 (145694461219489) box30129_6_gram71 box30129_6_gram76
private theorem box30129_6_gram70_checked : box30129_6_gram70.checkToFrom row30129Orientation.signs (fun _ => false) box30129_6_gram69_left = true :=
  Tree.checkToFrom_split_eq box30129_6_gram70_run box30129_6_gram70_left_eq box30129_6_gram70_right_eq box30129_6_gram71_checked box30129_6_gram76_checked

private theorem box30129_6_gram77_run : box30129_6_gram69_right.bind (run row30129Orientation.signs 0 0x0) = box30129_6_gram69_right :=
  run_from_zero row30129Orientation.signs 0 box30129_6_gram69_right

private def box30129_6_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_6_gram69_right 0 0 4 5 (145694461219489) false).map Grid.toRows)
private def box30129_6_gram77_left : Option (Grid 12) := box30129_6_gram77_leftRows.map Grid.ofRows
private theorem box30129_6_gram77_left_eq : splitChild? row30129Orientation.signs box30129_6_gram69_right 0 0 4 5 (145694461219489) false = box30129_6_gram77_left := by decide +kernel

private def box30129_6_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_6_gram69_right 0 0 4 5 (145694461219489) true).map Grid.toRows)
private def box30129_6_gram77_right : Option (Grid 12) := box30129_6_gram77_rightRows.map Grid.ofRows
private theorem box30129_6_gram77_right_eq : splitChild? row30129Orientation.signs box30129_6_gram69_right 0 0 4 5 (145694461219489) true = box30129_6_gram77_right := by decide +kernel

private def box30129_6_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_6_gram77_left.bind (run row30129Orientation.signs 2 0xb1949154))).map Grid.toRows)
private def box30129_6_gram78_run0 : Option (Grid 12) := box30129_6_gram78_run0Rows.map Grid.ofRows
private theorem box30129_6_gram78_run0_eq : (box30129_6_gram77_left.bind (run row30129Orientation.signs 2 0xb1949154)) = box30129_6_gram78_run0 := by decide +kernel

private theorem box30129_6_gram78_run : box30129_6_gram77_left.bind (run row30129Orientation.signs 2 0xb1949154) = box30129_6_gram78_run0 :=
  box30129_6_gram78_run0_eq

private def box30129_6_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_6_gram78_run0 0 0 5 8 (-109268671061398) false).map Grid.toRows)
private def box30129_6_gram78_left : Option (Grid 12) := box30129_6_gram78_leftRows.map Grid.ofRows
private theorem box30129_6_gram78_left_eq : splitChild? row30129Orientation.signs box30129_6_gram78_run0 0 0 5 8 (-109268671061398) false = box30129_6_gram78_left := by decide +kernel

private def box30129_6_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_6_gram78_run0 0 0 5 8 (-109268671061398) true).map Grid.toRows)
private def box30129_6_gram78_right : Option (Grid 12) := box30129_6_gram78_rightRows.map Grid.ofRows
private theorem box30129_6_gram78_right_eq : splitChild? row30129Orientation.signs box30129_6_gram78_run0 0 0 5 8 (-109268671061398) true = box30129_6_gram78_right := by decide +kernel

private def box30129_6_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_6_gram78_left.bind (run row30129Orientation.signs 1 0x8054))).map Grid.toRows)
private def box30129_6_gram79_run0 : Option (Grid 12) := box30129_6_gram79_run0Rows.map Grid.ofRows
private theorem box30129_6_gram79_run0_eq : (box30129_6_gram78_left.bind (run row30129Orientation.signs 1 0x8054)) = box30129_6_gram79_run0 := by decide +kernel

private theorem box30129_6_gram79_run : box30129_6_gram78_left.bind (run row30129Orientation.signs 1 0x8054) = box30129_6_gram79_run0 :=
  box30129_6_gram79_run0_eq

def box30129_6_gram79 : Tree 12 := .close 1 0x8054
private theorem box30129_6_gram79_checked : box30129_6_gram79.checkToFrom row30129Orientation.signs (fun _ => false) box30129_6_gram78_left = true :=
  Tree.checkToFrom_close_eq box30129_6_gram79_run (by decide +kernel)

private def box30129_6_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_6_gram78_right.bind (run row30129Orientation.signs 31 0x61526142504221ba64b842b886b5b265b294658286b56582a64264b842b886b5b2946582425121ba42b8a6b586b581b5ba85a485a285b185b26565828652))).map Grid.toRows)
private def box30129_6_gram80_run0 : Option (Grid 12) := box30129_6_gram80_run0Rows.map Grid.ofRows
private theorem box30129_6_gram80_run0_eq : (box30129_6_gram78_right.bind (run row30129Orientation.signs 31 0x61526142504221ba64b842b886b5b265b294658286b56582a64264b842b886b5b2946582425121ba42b8a6b586b581b5ba85a485a285b185b26565828652)) = box30129_6_gram80_run0 := by decide +kernel

private theorem box30129_6_gram80_run : box30129_6_gram78_right.bind (run row30129Orientation.signs 31 0x61526142504221ba64b842b886b5b265b294658286b56582a64264b842b886b5b2946582425121ba42b8a6b586b581b5ba85a485a285b185b26565828652) = box30129_6_gram80_run0 :=
  box30129_6_gram80_run0_eq

private def box30129_6_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_6_gram80_run0 0 0 2 8 (-150501138800688) false).map Grid.toRows)
private def box30129_6_gram80_left : Option (Grid 12) := box30129_6_gram80_leftRows.map Grid.ofRows
private theorem box30129_6_gram80_left_eq : splitChild? row30129Orientation.signs box30129_6_gram80_run0 0 0 2 8 (-150501138800688) false = box30129_6_gram80_left := by decide +kernel

private def box30129_6_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_6_gram80_run0 0 0 2 8 (-150501138800688) true).map Grid.toRows)
private def box30129_6_gram80_right : Option (Grid 12) := box30129_6_gram80_rightRows.map Grid.ofRows
private theorem box30129_6_gram80_right_eq : splitChild? row30129Orientation.signs box30129_6_gram80_run0 0 0 2 8 (-150501138800688) true = box30129_6_gram80_right := by decide +kernel

private def box30129_6_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_6_gram80_left.bind (run row30129Orientation.signs 18 0x81b661b5b16561a4b1a265826152614221baa6b864b886b56485b265a26565828652a6b1))).map Grid.toRows)
private def box30129_6_gram81_run0 : Option (Grid 12) := box30129_6_gram81_run0Rows.map Grid.ofRows
private theorem box30129_6_gram81_run0_eq : (box30129_6_gram80_left.bind (run row30129Orientation.signs 18 0x81b661b5b16561a4b1a265826152614221baa6b864b886b56485b265a26565828652a6b1)) = box30129_6_gram81_run0 := by decide +kernel

private theorem box30129_6_gram81_run : box30129_6_gram80_left.bind (run row30129Orientation.signs 18 0x81b661b5b16561a4b1a265826152614221baa6b864b886b56485b265a26565828652a6b1) = box30129_6_gram81_run0 :=
  box30129_6_gram81_run0_eq

def box30129_6_gram81 : Tree 12 := .close 18 0x81b661b5b16561a4b1a265826152614221baa6b864b886b56485b265a26565828652a6b1
private theorem box30129_6_gram81_checked : box30129_6_gram81.checkToFrom row30129Orientation.signs (fun _ => false) box30129_6_gram80_left = true :=
  Tree.checkToFrom_close_eq box30129_6_gram81_run (by decide +kernel)

private def box30129_6_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_6_gram80_right.bind (run row30129Orientation.signs 17 0x65416420612064b886b521546054658240626052504264b842b886b5b26565824051))).map Grid.toRows)
private def box30129_6_gram82_run0 : Option (Grid 12) := box30129_6_gram82_run0Rows.map Grid.ofRows
private theorem box30129_6_gram82_run0_eq : (box30129_6_gram80_right.bind (run row30129Orientation.signs 17 0x65416420612064b886b521546054658240626052504264b842b886b5b26565824051)) = box30129_6_gram82_run0 := by decide +kernel

private theorem box30129_6_gram82_run : box30129_6_gram80_right.bind (run row30129Orientation.signs 17 0x65416420612064b886b521546054658240626052504264b842b886b5b26565824051) = box30129_6_gram82_run0 :=
  box30129_6_gram82_run0_eq

def box30129_6_gram82 : Tree 12 := .close 17 0x65416420612064b886b521546054658240626052504264b842b886b5b26565824051
private theorem box30129_6_gram82_checked : box30129_6_gram82.checkToFrom row30129Orientation.signs (fun _ => false) box30129_6_gram80_right = true :=
  Tree.checkToFrom_close_eq box30129_6_gram82_run (by decide +kernel)

def box30129_6_gram80 : Tree 12 := .split 31 0x61526142504221ba64b842b886b5b265b294658286b56582a64264b842b886b5b2946582425121ba42b8a6b586b581b5ba85a485a285b185b26565828652 2 8 (-150501138800688) box30129_6_gram81 box30129_6_gram82
private theorem box30129_6_gram80_checked : box30129_6_gram80.checkToFrom row30129Orientation.signs (fun _ => false) box30129_6_gram78_right = true :=
  Tree.checkToFrom_split_eq box30129_6_gram80_run box30129_6_gram80_left_eq box30129_6_gram80_right_eq box30129_6_gram81_checked box30129_6_gram82_checked

def box30129_6_gram78 : Tree 12 := .split 2 0xb1949154 5 8 (-109268671061398) box30129_6_gram79 box30129_6_gram80
private theorem box30129_6_gram78_checked : box30129_6_gram78.checkToFrom row30129Orientation.signs (fun _ => false) box30129_6_gram77_left = true :=
  Tree.checkToFrom_split_eq box30129_6_gram78_run box30129_6_gram78_left_eq box30129_6_gram78_right_eq box30129_6_gram79_checked box30129_6_gram80_checked

private def box30129_6_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_6_gram77_right.bind (run row30129Orientation.signs 1 0x8054))).map Grid.toRows)
private def box30129_6_gram83_run0 : Option (Grid 12) := box30129_6_gram83_run0Rows.map Grid.ofRows
private theorem box30129_6_gram83_run0_eq : (box30129_6_gram77_right.bind (run row30129Orientation.signs 1 0x8054)) = box30129_6_gram83_run0 := by decide +kernel

private theorem box30129_6_gram83_run : box30129_6_gram77_right.bind (run row30129Orientation.signs 1 0x8054) = box30129_6_gram83_run0 :=
  box30129_6_gram83_run0_eq

def box30129_6_gram83 : Tree 12 := .close 1 0x8054
private theorem box30129_6_gram83_checked : box30129_6_gram83.checkToFrom row30129Orientation.signs (fun _ => false) box30129_6_gram77_right = true :=
  Tree.checkToFrom_close_eq box30129_6_gram83_run (by decide +kernel)

def box30129_6_gram77 : Tree 12 := .split 0 0x0 4 5 (145694461219489) box30129_6_gram78 box30129_6_gram83
private theorem box30129_6_gram77_checked : box30129_6_gram77.checkToFrom row30129Orientation.signs (fun _ => false) box30129_6_gram69_right = true :=
  Tree.checkToFrom_split_eq box30129_6_gram77_run box30129_6_gram77_left_eq box30129_6_gram77_right_eq box30129_6_gram78_checked box30129_6_gram83_checked

def box30129_6_gram69 : Tree 12 := .split 1 0xb485 2 8 (-169125404029473) box30129_6_gram70 box30129_6_gram77
private theorem box30129_6_gram69_checked : box30129_6_gram69.checkToFrom row30129Orientation.signs (fun _ => false) box30129_6_gram68_left = true :=
  Tree.checkToFrom_split_eq box30129_6_gram69_run box30129_6_gram69_left_eq box30129_6_gram69_right_eq box30129_6_gram70_checked box30129_6_gram77_checked

private def box30129_6_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_6_gram68_right.bind (run row30129Orientation.signs 1 0x8652))).map Grid.toRows)
private def box30129_6_gram84_run0 : Option (Grid 12) := box30129_6_gram84_run0Rows.map Grid.ofRows
private theorem box30129_6_gram84_run0_eq : (box30129_6_gram68_right.bind (run row30129Orientation.signs 1 0x8652)) = box30129_6_gram84_run0 := by decide +kernel

private theorem box30129_6_gram84_run : box30129_6_gram68_right.bind (run row30129Orientation.signs 1 0x8652) = box30129_6_gram84_run0 :=
  box30129_6_gram84_run0_eq

private def box30129_6_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_6_gram84_run0 0 0 4 5 (160910657686000) false).map Grid.toRows)
private def box30129_6_gram84_left : Option (Grid 12) := box30129_6_gram84_leftRows.map Grid.ofRows
private theorem box30129_6_gram84_left_eq : splitChild? row30129Orientation.signs box30129_6_gram84_run0 0 0 4 5 (160910657686000) false = box30129_6_gram84_left := by decide +kernel

private def box30129_6_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_6_gram84_run0 0 0 4 5 (160910657686000) true).map Grid.toRows)
private def box30129_6_gram84_right : Option (Grid 12) := box30129_6_gram84_rightRows.map Grid.ofRows
private theorem box30129_6_gram84_right_eq : splitChild? row30129Orientation.signs box30129_6_gram84_run0 0 0 4 5 (160910657686000) true = box30129_6_gram84_right := by decide +kernel

private def box30129_6_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_6_gram84_left.bind (run row30129Orientation.signs 1 0x9154))).map Grid.toRows)
private def box30129_6_gram85_run0 : Option (Grid 12) := box30129_6_gram85_run0Rows.map Grid.ofRows
private theorem box30129_6_gram85_run0_eq : (box30129_6_gram84_left.bind (run row30129Orientation.signs 1 0x9154)) = box30129_6_gram85_run0 := by decide +kernel

private theorem box30129_6_gram85_run : box30129_6_gram84_left.bind (run row30129Orientation.signs 1 0x9154) = box30129_6_gram85_run0 :=
  box30129_6_gram85_run0_eq

private def box30129_6_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_6_gram85_run0 0 0 2 8 (-169125404029473) false).map Grid.toRows)
private def box30129_6_gram85_left : Option (Grid 12) := box30129_6_gram85_leftRows.map Grid.ofRows
private theorem box30129_6_gram85_left_eq : splitChild? row30129Orientation.signs box30129_6_gram85_run0 0 0 2 8 (-169125404029473) false = box30129_6_gram85_left := by decide +kernel

private def box30129_6_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_6_gram85_run0 0 0 2 8 (-169125404029473) true).map Grid.toRows)
private def box30129_6_gram85_right : Option (Grid 12) := box30129_6_gram85_rightRows.map Grid.ofRows
private theorem box30129_6_gram85_right_eq : splitChild? row30129Orientation.signs box30129_6_gram85_run0 0 0 2 8 (-169125404029473) true = box30129_6_gram85_right := by decide +kernel

private def box30129_6_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_6_gram85_left.bind (run row30129Orientation.signs 8 0x865265b886b56582856265b885628652))).map Grid.toRows)
private def box30129_6_gram86_run0 : Option (Grid 12) := box30129_6_gram86_run0Rows.map Grid.ofRows
private theorem box30129_6_gram86_run0_eq : (box30129_6_gram85_left.bind (run row30129Orientation.signs 8 0x865265b886b56582856265b885628652)) = box30129_6_gram86_run0 := by decide +kernel

private theorem box30129_6_gram86_run : box30129_6_gram85_left.bind (run row30129Orientation.signs 8 0x865265b886b56582856265b885628652) = box30129_6_gram86_run0 :=
  box30129_6_gram86_run0_eq

def box30129_6_gram86 : Tree 12 := .close 8 0x865265b886b56582856265b885628652
private theorem box30129_6_gram86_checked : box30129_6_gram86.checkToFrom row30129Orientation.signs (fun _ => false) box30129_6_gram85_left = true :=
  Tree.checkToFrom_close_eq box30129_6_gram86_run (by decide +kernel)

private def box30129_6_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_6_gram85_right.bind (run row30129Orientation.signs 32 0x21ba64b8b28686b572a5ba8564856085a2656582856240628652805260524251504121ba64b842b8b28686b5ba85a6856485b285a26565828562806240628652425121ba64b842b8b28686b5ba85a6856485b285a285b1856085a265b1946582856280628652805286b5a685b48565828562865286b565828562865286b565828562865286b5a6826582856286b565828562865286b565828562865286b565828562865286b56582865286b56582))).map Grid.toRows)
private def box30129_6_gram87_run0 : Option (Grid 12) := box30129_6_gram87_run0Rows.map Grid.ofRows
private theorem box30129_6_gram87_run0_eq : (box30129_6_gram85_right.bind (run row30129Orientation.signs 32 0x21ba64b8b28686b572a5ba8564856085a2656582856240628652805260524251504121ba64b842b8b28686b5ba85a6856485b285a26565828562806240628652425121ba64b842b8b28686b5ba85a6856485b285a285b1856085a265b1946582856280628652805286b5a685b48565828562865286b565828562865286b565828562865286b5a6826582856286b565828562865286b565828562865286b565828562865286b56582865286b56582)) = box30129_6_gram87_run0 := by decide +kernel

private def box30129_6_gram87_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_6_gram87_run0.bind (run row30129Orientation.signs 32 0x21ba64b8b28686b572a5ba8564856085a2656582856240628652805260524251504121ba64b842b8b28686b5ba85a6856485b285a26565828562806240628652425121ba64b842b8b28686b5ba85a6856485b285a285b1856085a265b1946582856280628652805286b5a685b485))).map Grid.toRows)
private def box30129_6_gram87_run32 : Option (Grid 12) := box30129_6_gram87_run32Rows.map Grid.ofRows
private theorem box30129_6_gram87_run32_eq : (box30129_6_gram87_run0.bind (run row30129Orientation.signs 32 0x21ba64b8b28686b572a5ba8564856085a2656582856240628652805260524251504121ba64b842b8b28686b5ba85a6856485b285a26565828562806240628652425121ba64b842b8b28686b5ba85a6856485b285a285b1856085a265b1946582856280628652805286b5a685b485)) = box30129_6_gram87_run32 := by decide +kernel

private def box30129_6_gram87_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_6_gram87_run32.bind (run row30129Orientation.signs 23 0x21ba64b8b28686b572a5ba8564856085a2656582856240628652805260524251504121ba64b842b8b28686b5ba85))).map Grid.toRows)
private def box30129_6_gram87_run64 : Option (Grid 12) := box30129_6_gram87_run64Rows.map Grid.ofRows
private theorem box30129_6_gram87_run64_eq : (box30129_6_gram87_run32.bind (run row30129Orientation.signs 23 0x21ba64b8b28686b572a5ba8564856085a2656582856240628652805260524251504121ba64b842b8b28686b5ba85)) = box30129_6_gram87_run64 := by decide +kernel

private theorem box30129_6_gram87_run : box30129_6_gram85_right.bind (run row30129Orientation.signs 87 0x21ba64b8b28686b572a5ba8564856085a2656582856240628652805260524251504121ba64b842b8b28686b5ba85a6856485b285a26565828562806240628652425121ba64b842b8b28686b5ba85a6856485b285a285b1856085a265b1946582856280628652805286b5a685b48565828562865286b565828562865286b565828562865286b5a6826582856286b565828562865286b565828562865286b565828562865286b56582865286b56582) = box30129_6_gram87_run64 :=
  run_from_eq row30129Orientation.signs 32 55 0x21ba64b8b28686b572a5ba8564856085a2656582856240628652805260524251504121ba64b842b8b28686b5ba85a6856485b285a26565828562806240628652425121ba64b842b8b28686b5ba85a6856485b285a285b1856085a265b1946582856280628652805286b5a685b48565828562865286b565828562865286b565828562865286b5a6826582856286b565828562865286b565828562865286b565828562865286b56582865286b56582 box30129_6_gram87_run0_eq (run_from_eq row30129Orientation.signs 32 23 0x21ba64b8b28686b572a5ba8564856085a2656582856240628652805260524251504121ba64b842b8b28686b5ba85a6856485b285a26565828562806240628652425121ba64b842b8b28686b5ba85a6856485b285a285b1856085a265b1946582856280628652805286b5a685b485 box30129_6_gram87_run32_eq (box30129_6_gram87_run64_eq))

private def box30129_6_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_6_gram87_run64 0 0 4 5 (138179019285479) false).map Grid.toRows)
private def box30129_6_gram87_left : Option (Grid 12) := box30129_6_gram87_leftRows.map Grid.ofRows
private theorem box30129_6_gram87_left_eq : splitChild? row30129Orientation.signs box30129_6_gram87_run64 0 0 4 5 (138179019285479) false = box30129_6_gram87_left := by decide +kernel

private def box30129_6_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_6_gram87_run64 0 0 4 5 (138179019285479) true).map Grid.toRows)
private def box30129_6_gram87_right : Option (Grid 12) := box30129_6_gram87_rightRows.map Grid.ofRows
private theorem box30129_6_gram87_right_eq : splitChild? row30129Orientation.signs box30129_6_gram87_run64 0 0 4 5 (138179019285479) true = box30129_6_gram87_right := by decide +kernel

private def box30129_6_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_6_gram87_left.bind (run row30129Orientation.signs 9 0x541050745064706340624052764242515041))).map Grid.toRows)
private def box30129_6_gram88_run0 : Option (Grid 12) := box30129_6_gram88_run0Rows.map Grid.ofRows
private theorem box30129_6_gram88_run0_eq : (box30129_6_gram87_left.bind (run row30129Orientation.signs 9 0x541050745064706340624052764242515041)) = box30129_6_gram88_run0 := by decide +kernel

private theorem box30129_6_gram88_run : box30129_6_gram87_left.bind (run row30129Orientation.signs 9 0x541050745064706340624052764242515041) = box30129_6_gram88_run0 :=
  box30129_6_gram88_run0_eq

def box30129_6_gram88 : Tree 12 := .close 9 0x541050745064706340624052764242515041
private theorem box30129_6_gram88_checked : box30129_6_gram88.checkToFrom row30129Orientation.signs (fun _ => false) box30129_6_gram87_left = true :=
  Tree.checkToFrom_close_eq box30129_6_gram88_run (by decide +kernel)

private def box30129_6_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_6_gram87_right.bind (run row30129Orientation.signs 3 0x865265416120))).map Grid.toRows)
private def box30129_6_gram89_run0 : Option (Grid 12) := box30129_6_gram89_run0Rows.map Grid.ofRows
private theorem box30129_6_gram89_run0_eq : (box30129_6_gram87_right.bind (run row30129Orientation.signs 3 0x865265416120)) = box30129_6_gram89_run0 := by decide +kernel

private theorem box30129_6_gram89_run : box30129_6_gram87_right.bind (run row30129Orientation.signs 3 0x865265416120) = box30129_6_gram89_run0 :=
  box30129_6_gram89_run0_eq

def box30129_6_gram89 : Tree 12 := .close 3 0x865265416120
private theorem box30129_6_gram89_checked : box30129_6_gram89.checkToFrom row30129Orientation.signs (fun _ => false) box30129_6_gram87_right = true :=
  Tree.checkToFrom_close_eq box30129_6_gram89_run (by decide +kernel)

def box30129_6_gram87 : Tree 12 := .split 87 0x21ba64b8b28686b572a5ba8564856085a2656582856240628652805260524251504121ba64b842b8b28686b5ba85a6856485b285a26565828562806240628652425121ba64b842b8b28686b5ba85a6856485b285a285b1856085a265b1946582856280628652805286b5a685b48565828562865286b565828562865286b565828562865286b5a6826582856286b565828562865286b565828562865286b565828562865286b56582865286b56582 4 5 (138179019285479) box30129_6_gram88 box30129_6_gram89
private theorem box30129_6_gram87_checked : box30129_6_gram87.checkToFrom row30129Orientation.signs (fun _ => false) box30129_6_gram85_right = true :=
  Tree.checkToFrom_split_eq box30129_6_gram87_run box30129_6_gram87_left_eq box30129_6_gram87_right_eq box30129_6_gram88_checked box30129_6_gram89_checked

def box30129_6_gram85 : Tree 12 := .split 1 0x9154 2 8 (-169125404029473) box30129_6_gram86 box30129_6_gram87
private theorem box30129_6_gram85_checked : box30129_6_gram85.checkToFrom row30129Orientation.signs (fun _ => false) box30129_6_gram84_left = true :=
  Tree.checkToFrom_split_eq box30129_6_gram85_run box30129_6_gram85_left_eq box30129_6_gram85_right_eq box30129_6_gram86_checked box30129_6_gram87_checked

private theorem box30129_6_gram90_run : box30129_6_gram84_right.bind (run row30129Orientation.signs 0 0x0) = box30129_6_gram84_right :=
  run_from_zero row30129Orientation.signs 0 box30129_6_gram84_right

private def box30129_6_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_6_gram84_right 0 0 2 8 (-169125404029473) false).map Grid.toRows)
private def box30129_6_gram90_left : Option (Grid 12) := box30129_6_gram90_leftRows.map Grid.ofRows
private theorem box30129_6_gram90_left_eq : splitChild? row30129Orientation.signs box30129_6_gram84_right 0 0 2 8 (-169125404029473) false = box30129_6_gram90_left := by decide +kernel

private def box30129_6_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_6_gram84_right 0 0 2 8 (-169125404029473) true).map Grid.toRows)
private def box30129_6_gram90_right : Option (Grid 12) := box30129_6_gram90_rightRows.map Grid.ofRows
private theorem box30129_6_gram90_right_eq : splitChild? row30129Orientation.signs box30129_6_gram84_right 0 0 2 8 (-169125404029473) true = box30129_6_gram90_right := by decide +kernel

private def box30129_6_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_6_gram90_left.bind (run row30129Orientation.signs 2 0x80548562))).map Grid.toRows)
private def box30129_6_gram91_run0 : Option (Grid 12) := box30129_6_gram91_run0Rows.map Grid.ofRows
private theorem box30129_6_gram91_run0_eq : (box30129_6_gram90_left.bind (run row30129Orientation.signs 2 0x80548562)) = box30129_6_gram91_run0 := by decide +kernel

private theorem box30129_6_gram91_run : box30129_6_gram90_left.bind (run row30129Orientation.signs 2 0x80548562) = box30129_6_gram91_run0 :=
  box30129_6_gram91_run0_eq

def box30129_6_gram91 : Tree 12 := .close 2 0x80548562
private theorem box30129_6_gram91_checked : box30129_6_gram91.checkToFrom row30129Orientation.signs (fun _ => false) box30129_6_gram90_left = true :=
  Tree.checkToFrom_close_eq box30129_6_gram91_run (by decide +kernel)

private def box30129_6_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_6_gram90_right.bind (run row30129Orientation.signs 15 0x8054856286b56582856286b565828562865286b5658286b5658286526582))).map Grid.toRows)
private def box30129_6_gram92_run0 : Option (Grid 12) := box30129_6_gram92_run0Rows.map Grid.ofRows
private theorem box30129_6_gram92_run0_eq : (box30129_6_gram90_right.bind (run row30129Orientation.signs 15 0x8054856286b56582856286b565828562865286b5658286b5658286526582)) = box30129_6_gram92_run0 := by decide +kernel

private theorem box30129_6_gram92_run : box30129_6_gram90_right.bind (run row30129Orientation.signs 15 0x8054856286b56582856286b565828562865286b5658286b5658286526582) = box30129_6_gram92_run0 :=
  box30129_6_gram92_run0_eq

def box30129_6_gram92 : Tree 12 := .close 15 0x8054856286b56582856286b565828562865286b5658286b5658286526582
private theorem box30129_6_gram92_checked : box30129_6_gram92.checkToFrom row30129Orientation.signs (fun _ => false) box30129_6_gram90_right = true :=
  Tree.checkToFrom_close_eq box30129_6_gram92_run (by decide +kernel)

def box30129_6_gram90 : Tree 12 := .split 0 0x0 2 8 (-169125404029473) box30129_6_gram91 box30129_6_gram92
private theorem box30129_6_gram90_checked : box30129_6_gram90.checkToFrom row30129Orientation.signs (fun _ => false) box30129_6_gram84_right = true :=
  Tree.checkToFrom_split_eq box30129_6_gram90_run box30129_6_gram90_left_eq box30129_6_gram90_right_eq box30129_6_gram91_checked box30129_6_gram92_checked

def box30129_6_gram84 : Tree 12 := .split 1 0x8652 4 5 (160910657686000) box30129_6_gram85 box30129_6_gram90
private theorem box30129_6_gram84_checked : box30129_6_gram84.checkToFrom row30129Orientation.signs (fun _ => false) box30129_6_gram68_right = true :=
  Tree.checkToFrom_split_eq box30129_6_gram84_run box30129_6_gram84_left_eq box30129_6_gram84_right_eq box30129_6_gram85_checked box30129_6_gram90_checked

def box30129_6_gram68 : Tree 12 := .split 0 0x0 5 8 (-82294194938272) box30129_6_gram69 box30129_6_gram84
private theorem box30129_6_gram68_checked : box30129_6_gram68.checkToFrom row30129Orientation.signs (fun _ => false) box30129_6_gram67_left = true :=
  Tree.checkToFrom_split_eq box30129_6_gram68_run box30129_6_gram68_left_eq box30129_6_gram68_right_eq box30129_6_gram69_checked box30129_6_gram84_checked

private theorem box30129_6_gram93_run : box30129_6_gram67_right.bind (run row30129Orientation.signs 0 0x0) = box30129_6_gram67_right :=
  run_from_zero row30129Orientation.signs 0 box30129_6_gram67_right

private def box30129_6_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_6_gram67_right 0 0 5 8 (-82294194938272) false).map Grid.toRows)
private def box30129_6_gram93_left : Option (Grid 12) := box30129_6_gram93_leftRows.map Grid.ofRows
private theorem box30129_6_gram93_left_eq : splitChild? row30129Orientation.signs box30129_6_gram67_right 0 0 5 8 (-82294194938272) false = box30129_6_gram93_left := by decide +kernel

private def box30129_6_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_6_gram67_right 0 0 5 8 (-82294194938272) true).map Grid.toRows)
private def box30129_6_gram93_right : Option (Grid 12) := box30129_6_gram93_rightRows.map Grid.ofRows
private theorem box30129_6_gram93_right_eq : splitChild? row30129Orientation.signs box30129_6_gram67_right 0 0 5 8 (-82294194938272) true = box30129_6_gram93_right := by decide +kernel

private def box30129_6_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_6_gram93_left.bind (run row30129Orientation.signs 8 0xb2a5a28585ba86b521a5ba85b485a285))).map Grid.toRows)
private def box30129_6_gram94_run0 : Option (Grid 12) := box30129_6_gram94_run0Rows.map Grid.ofRows
private theorem box30129_6_gram94_run0_eq : (box30129_6_gram93_left.bind (run row30129Orientation.signs 8 0xb2a5a28585ba86b521a5ba85b485a285)) = box30129_6_gram94_run0 := by decide +kernel

private theorem box30129_6_gram94_run : box30129_6_gram93_left.bind (run row30129Orientation.signs 8 0xb2a5a28585ba86b521a5ba85b485a285) = box30129_6_gram94_run0 :=
  box30129_6_gram94_run0_eq

private def box30129_6_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_6_gram94_run0 0 0 2 8 (-94628343114333) false).map Grid.toRows)
private def box30129_6_gram94_left : Option (Grid 12) := box30129_6_gram94_leftRows.map Grid.ofRows
private theorem box30129_6_gram94_left_eq : splitChild? row30129Orientation.signs box30129_6_gram94_run0 0 0 2 8 (-94628343114333) false = box30129_6_gram94_left := by decide +kernel

private def box30129_6_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_6_gram94_run0 0 0 2 8 (-94628343114333) true).map Grid.toRows)
private def box30129_6_gram94_right : Option (Grid 12) := box30129_6_gram94_rightRows.map Grid.ofRows
private theorem box30129_6_gram94_right_eq : splitChild? row30129Orientation.signs box30129_6_gram94_run0 0 0 2 8 (-94628343114333) true = box30129_6_gram94_right := by decide +kernel

private def box30129_6_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_6_gram94_left.bind (run row30129Orientation.signs 1 0x42b8))).map Grid.toRows)
private def box30129_6_gram95_run0 : Option (Grid 12) := box30129_6_gram95_run0Rows.map Grid.ofRows
private theorem box30129_6_gram95_run0_eq : (box30129_6_gram94_left.bind (run row30129Orientation.signs 1 0x42b8)) = box30129_6_gram95_run0 := by decide +kernel

private theorem box30129_6_gram95_run : box30129_6_gram94_left.bind (run row30129Orientation.signs 1 0x42b8) = box30129_6_gram95_run0 :=
  box30129_6_gram95_run0_eq

private def box30129_6_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_6_gram95_run0 0 0 4 5 (145694461219489) false).map Grid.toRows)
private def box30129_6_gram95_left : Option (Grid 12) := box30129_6_gram95_leftRows.map Grid.ofRows
private theorem box30129_6_gram95_left_eq : splitChild? row30129Orientation.signs box30129_6_gram95_run0 0 0 4 5 (145694461219489) false = box30129_6_gram95_left := by decide +kernel

private def box30129_6_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_6_gram95_run0 0 0 4 5 (145694461219489) true).map Grid.toRows)
private def box30129_6_gram95_right : Option (Grid 12) := box30129_6_gram95_rightRows.map Grid.ofRows
private theorem box30129_6_gram95_right_eq : splitChild? row30129Orientation.signs box30129_6_gram95_run0 0 0 4 5 (145694461219489) true = box30129_6_gram95_right := by decide +kernel

private def box30129_6_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_6_gram95_left.bind (run row30129Orientation.signs 32 0x70547063406240527642604250b16451619864b572a4b054605486b2b1a2b0926582b562b0624062a452615296426142904250429081405142b864b5a2b581b5ba85a285b265b2842154605486b26582b5628542804250429051405142b864b5b265b28486b2658285425042405164b842b8b265b28486b26582b56242b8b28486b242b8b2a572a5a285b28480529842504285b1425181b5b1942194985491544251))).map Grid.toRows)
private def box30129_6_gram96_run0 : Option (Grid 12) := box30129_6_gram96_run0Rows.map Grid.ofRows
private theorem box30129_6_gram96_run0_eq : (box30129_6_gram95_left.bind (run row30129Orientation.signs 32 0x70547063406240527642604250b16451619864b572a4b054605486b2b1a2b0926582b562b0624062a452615296426142904250429081405142b864b5a2b581b5ba85a285b265b2842154605486b26582b5628542804250429051405142b864b5b265b28486b2658285425042405164b842b8b265b28486b26582b56242b8b28486b242b8b2a572a5a285b28480529842504285b1425181b5b1942194985491544251)) = box30129_6_gram96_run0 := by decide +kernel

private def box30129_6_gram96_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_6_gram96_run0.bind (run row30129Orientation.signs 32 0x70547063406240527642604250b16451619864b572a4b054605486b2b1a2b0926582b562b0624062a452615296426142904250429081405142b864b5a2b581b5ba85a285b265b2842154605486b26582b5628542804250429051405142b864b5b265))).map Grid.toRows)
private def box30129_6_gram96_run32 : Option (Grid 12) := box30129_6_gram96_run32Rows.map Grid.ofRows
private theorem box30129_6_gram96_run32_eq : (box30129_6_gram96_run0.bind (run row30129Orientation.signs 32 0x70547063406240527642604250b16451619864b572a4b054605486b2b1a2b0926582b562b0624062a452615296426142904250429081405142b864b5a2b581b5ba85a285b265b2842154605486b26582b5628542804250429051405142b864b5b265)) = box30129_6_gram96_run32 := by decide +kernel

private def box30129_6_gram96_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_6_gram96_run32.bind (run row30129Orientation.signs 17 0x70547063406240527642604250b16451619864b572a4b054605486b2b1a2b0926582))).map Grid.toRows)
private def box30129_6_gram96_run64 : Option (Grid 12) := box30129_6_gram96_run64Rows.map Grid.ofRows
private theorem box30129_6_gram96_run64_eq : (box30129_6_gram96_run32.bind (run row30129Orientation.signs 17 0x70547063406240527642604250b16451619864b572a4b054605486b2b1a2b0926582)) = box30129_6_gram96_run64 := by decide +kernel

private theorem box30129_6_gram96_run : box30129_6_gram95_left.bind (run row30129Orientation.signs 81 0x70547063406240527642604250b16451619864b572a4b054605486b2b1a2b0926582b562b0624062a452615296426142904250429081405142b864b5a2b581b5ba85a285b265b2842154605486b26582b5628542804250429051405142b864b5b265b28486b2658285425042405164b842b8b265b28486b26582b56242b8b28486b242b8b2a572a5a285b28480529842504285b1425181b5b1942194985491544251) = box30129_6_gram96_run64 :=
  run_from_eq row30129Orientation.signs 32 49 0x70547063406240527642604250b16451619864b572a4b054605486b2b1a2b0926582b562b0624062a452615296426142904250429081405142b864b5a2b581b5ba85a285b265b2842154605486b26582b5628542804250429051405142b864b5b265b28486b2658285425042405164b842b8b265b28486b26582b56242b8b28486b242b8b2a572a5a285b28480529842504285b1425181b5b1942194985491544251 box30129_6_gram96_run0_eq (run_from_eq row30129Orientation.signs 32 17 0x70547063406240527642604250b16451619864b572a4b054605486b2b1a2b0926582b562b0624062a452615296426142904250429081405142b864b5a2b581b5ba85a285b265b2842154605486b26582b5628542804250429051405142b864b5b265 box30129_6_gram96_run32_eq (box30129_6_gram96_run64_eq))

def box30129_6_gram96 : Tree 12 := .close 81 0x70547063406240527642604250b16451619864b572a4b054605486b2b1a2b0926582b562b0624062a452615296426142904250429081405142b864b5a2b581b5ba85a285b265b2842154605486b26582b5628542804250429051405142b864b5b265b28486b2658285425042405164b842b8b265b28486b26582b56242b8b28486b242b8b2a572a5a285b28480529842504285b1425181b5b1942194985491544251
private theorem box30129_6_gram96_checked : box30129_6_gram96.checkToFrom row30129Orientation.signs (fun _ => false) box30129_6_gram95_left = true :=
  Tree.checkToFrom_close_eq box30129_6_gram96_run (by decide +kernel)

private def box30129_6_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_6_gram95_right.bind (run row30129Orientation.signs 1 0x8054))).map Grid.toRows)
private def box30129_6_gram97_run0 : Option (Grid 12) := box30129_6_gram97_run0Rows.map Grid.ofRows
private theorem box30129_6_gram97_run0_eq : (box30129_6_gram95_right.bind (run row30129Orientation.signs 1 0x8054)) = box30129_6_gram97_run0 := by decide +kernel

private theorem box30129_6_gram97_run : box30129_6_gram95_right.bind (run row30129Orientation.signs 1 0x8054) = box30129_6_gram97_run0 :=
  box30129_6_gram97_run0_eq

def box30129_6_gram97 : Tree 12 := .close 1 0x8054
private theorem box30129_6_gram97_checked : box30129_6_gram97.checkToFrom row30129Orientation.signs (fun _ => false) box30129_6_gram95_right = true :=
  Tree.checkToFrom_close_eq box30129_6_gram97_run (by decide +kernel)

def box30129_6_gram95 : Tree 12 := .split 1 0x42b8 4 5 (145694461219489) box30129_6_gram96 box30129_6_gram97
private theorem box30129_6_gram95_checked : box30129_6_gram95.checkToFrom row30129Orientation.signs (fun _ => false) box30129_6_gram94_left = true :=
  Tree.checkToFrom_split_eq box30129_6_gram95_run box30129_6_gram95_left_eq box30129_6_gram95_right_eq box30129_6_gram96_checked box30129_6_gram97_checked

private def box30129_6_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_6_gram94_right.bind (run row30129Orientation.signs 13 0x219442b8b2a59185b284425185ba54b842b8ba8221a5b285a285))).map Grid.toRows)
private def box30129_6_gram98_run0 : Option (Grid 12) := box30129_6_gram98_run0Rows.map Grid.ofRows
private theorem box30129_6_gram98_run0_eq : (box30129_6_gram94_right.bind (run row30129Orientation.signs 13 0x219442b8b2a59185b284425185ba54b842b8ba8221a5b285a285)) = box30129_6_gram98_run0 := by decide +kernel

private theorem box30129_6_gram98_run : box30129_6_gram94_right.bind (run row30129Orientation.signs 13 0x219442b8b2a59185b284425185ba54b842b8ba8221a5b285a285) = box30129_6_gram98_run0 :=
  box30129_6_gram98_run0_eq

private def box30129_6_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_6_gram98_run0 0 0 4 5 (145465410346656) false).map Grid.toRows)
private def box30129_6_gram98_left : Option (Grid 12) := box30129_6_gram98_leftRows.map Grid.ofRows
private theorem box30129_6_gram98_left_eq : splitChild? row30129Orientation.signs box30129_6_gram98_run0 0 0 4 5 (145465410346656) false = box30129_6_gram98_left := by decide +kernel

private def box30129_6_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_6_gram98_run0 0 0 4 5 (145465410346656) true).map Grid.toRows)
private def box30129_6_gram98_right : Option (Grid 12) := box30129_6_gram98_rightRows.map Grid.ofRows
private theorem box30129_6_gram98_right_eq : splitChild? row30129Orientation.signs box30129_6_gram98_run0 0 0 4 5 (145465410346656) true = box30129_6_gram98_right := by decide +kernel

private def box30129_6_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_6_gram98_left.bind (run row30129Orientation.signs 13 0xb842425142b8b498219882b5b285b28491548154984285424251))).map Grid.toRows)
private def box30129_6_gram99_run0 : Option (Grid 12) := box30129_6_gram99_run0Rows.map Grid.ofRows
private theorem box30129_6_gram99_run0_eq : (box30129_6_gram98_left.bind (run row30129Orientation.signs 13 0xb842425142b8b498219882b5b285b28491548154984285424251)) = box30129_6_gram99_run0 := by decide +kernel

private theorem box30129_6_gram99_run : box30129_6_gram98_left.bind (run row30129Orientation.signs 13 0xb842425142b8b498219882b5b285b28491548154984285424251) = box30129_6_gram99_run0 :=
  box30129_6_gram99_run0_eq

def box30129_6_gram99 : Tree 12 := .close 13 0xb842425142b8b498219882b5b285b28491548154984285424251
private theorem box30129_6_gram99_checked : box30129_6_gram99.checkToFrom row30129Orientation.signs (fun _ => false) box30129_6_gram98_left = true :=
  Tree.checkToFrom_close_eq box30129_6_gram99_run (by decide +kernel)

private def box30129_6_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_6_gram98_right.bind (run row30129Orientation.signs 1 0x8054))).map Grid.toRows)
private def box30129_6_gram100_run0 : Option (Grid 12) := box30129_6_gram100_run0Rows.map Grid.ofRows
private theorem box30129_6_gram100_run0_eq : (box30129_6_gram98_right.bind (run row30129Orientation.signs 1 0x8054)) = box30129_6_gram100_run0 := by decide +kernel

private theorem box30129_6_gram100_run : box30129_6_gram98_right.bind (run row30129Orientation.signs 1 0x8054) = box30129_6_gram100_run0 :=
  box30129_6_gram100_run0_eq

def box30129_6_gram100 : Tree 12 := .close 1 0x8054
private theorem box30129_6_gram100_checked : box30129_6_gram100.checkToFrom row30129Orientation.signs (fun _ => false) box30129_6_gram98_right = true :=
  Tree.checkToFrom_close_eq box30129_6_gram100_run (by decide +kernel)

def box30129_6_gram98 : Tree 12 := .split 13 0x219442b8b2a59185b284425185ba54b842b8ba8221a5b285a285 4 5 (145465410346656) box30129_6_gram99 box30129_6_gram100
private theorem box30129_6_gram98_checked : box30129_6_gram98.checkToFrom row30129Orientation.signs (fun _ => false) box30129_6_gram94_right = true :=
  Tree.checkToFrom_split_eq box30129_6_gram98_run box30129_6_gram98_left_eq box30129_6_gram98_right_eq box30129_6_gram99_checked box30129_6_gram100_checked

def box30129_6_gram94 : Tree 12 := .split 8 0xb2a5a28585ba86b521a5ba85b485a285 2 8 (-94628343114333) box30129_6_gram95 box30129_6_gram98
private theorem box30129_6_gram94_checked : box30129_6_gram94.checkToFrom row30129Orientation.signs (fun _ => false) box30129_6_gram93_left = true :=
  Tree.checkToFrom_split_eq box30129_6_gram94_run box30129_6_gram94_left_eq box30129_6_gram94_right_eq box30129_6_gram95_checked box30129_6_gram98_checked

private theorem box30129_6_gram101_run : box30129_6_gram93_right.bind (run row30129Orientation.signs 0 0x0) = box30129_6_gram93_right :=
  run_from_zero row30129Orientation.signs 0 box30129_6_gram93_right

private def box30129_6_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_6_gram93_right 0 0 4 5 (160910657686000) false).map Grid.toRows)
private def box30129_6_gram101_left : Option (Grid 12) := box30129_6_gram101_leftRows.map Grid.ofRows
private theorem box30129_6_gram101_left_eq : splitChild? row30129Orientation.signs box30129_6_gram93_right 0 0 4 5 (160910657686000) false = box30129_6_gram101_left := by decide +kernel

private def box30129_6_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_6_gram93_right 0 0 4 5 (160910657686000) true).map Grid.toRows)
private def box30129_6_gram101_right : Option (Grid 12) := box30129_6_gram101_rightRows.map Grid.ofRows
private theorem box30129_6_gram101_right_eq : splitChild? row30129Orientation.signs box30129_6_gram93_right 0 0 4 5 (160910657686000) true = box30129_6_gram101_right := by decide +kernel

private def box30129_6_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_6_gram101_left.bind (run row30129Orientation.signs 2 0xb1949154))).map Grid.toRows)
private def box30129_6_gram102_run0 : Option (Grid 12) := box30129_6_gram102_run0Rows.map Grid.ofRows
private theorem box30129_6_gram102_run0_eq : (box30129_6_gram101_left.bind (run row30129Orientation.signs 2 0xb1949154)) = box30129_6_gram102_run0 := by decide +kernel

private theorem box30129_6_gram102_run : box30129_6_gram101_left.bind (run row30129Orientation.signs 2 0xb1949154) = box30129_6_gram102_run0 :=
  box30129_6_gram102_run0_eq

private def box30129_6_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_6_gram102_run0 0 0 2 8 (-94628343114333) false).map Grid.toRows)
private def box30129_6_gram102_left : Option (Grid 12) := box30129_6_gram102_leftRows.map Grid.ofRows
private theorem box30129_6_gram102_left_eq : splitChild? row30129Orientation.signs box30129_6_gram102_run0 0 0 2 8 (-94628343114333) false = box30129_6_gram102_left := by decide +kernel

private def box30129_6_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_6_gram102_run0 0 0 2 8 (-94628343114333) true).map Grid.toRows)
private def box30129_6_gram102_right : Option (Grid 12) := box30129_6_gram102_rightRows.map Grid.ofRows
private theorem box30129_6_gram102_right_eq : splitChild? row30129Orientation.signs box30129_6_gram102_run0 0 0 2 8 (-94628343114333) true = box30129_6_gram102_right := by decide +kernel

private def box30129_6_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_6_gram102_left.bind (run row30129Orientation.signs 11 0x86b5658286b5658286b5658286b5658286b565828652))).map Grid.toRows)
private def box30129_6_gram103_run0 : Option (Grid 12) := box30129_6_gram103_run0Rows.map Grid.ofRows
private theorem box30129_6_gram103_run0_eq : (box30129_6_gram102_left.bind (run row30129Orientation.signs 11 0x86b5658286b5658286b5658286b5658286b565828652)) = box30129_6_gram103_run0 := by decide +kernel

private theorem box30129_6_gram103_run : box30129_6_gram102_left.bind (run row30129Orientation.signs 11 0x86b5658286b5658286b5658286b5658286b565828652) = box30129_6_gram103_run0 :=
  box30129_6_gram103_run0_eq

private def box30129_6_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_6_gram103_run0 0 0 5 8 (-51179151512125) false).map Grid.toRows)
private def box30129_6_gram103_left : Option (Grid 12) := box30129_6_gram103_leftRows.map Grid.ofRows
private theorem box30129_6_gram103_left_eq : splitChild? row30129Orientation.signs box30129_6_gram103_run0 0 0 5 8 (-51179151512125) false = box30129_6_gram103_left := by decide +kernel

private def box30129_6_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_6_gram103_run0 0 0 5 8 (-51179151512125) true).map Grid.toRows)
private def box30129_6_gram103_right : Option (Grid 12) := box30129_6_gram103_rightRows.map Grid.ofRows
private theorem box30129_6_gram103_right_eq : splitChild? row30129Orientation.signs box30129_6_gram103_run0 0 0 5 8 (-51179151512125) true = box30129_6_gram103_right := by decide +kernel

private def box30129_6_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_6_gram103_left.bind (run row30129Orientation.signs 28 0x215465828152615264b842b886b5b265b29421546582425186b5658286b521946582425121ba42b886b5ba85b485a285b185b26598546582))).map Grid.toRows)
private def box30129_6_gram104_run0 : Option (Grid 12) := box30129_6_gram104_run0Rows.map Grid.ofRows
private theorem box30129_6_gram104_run0_eq : (box30129_6_gram103_left.bind (run row30129Orientation.signs 28 0x215465828152615264b842b886b5b265b29421546582425186b5658286b521946582425121ba42b886b5ba85b485a285b185b26598546582)) = box30129_6_gram104_run0 := by decide +kernel

private theorem box30129_6_gram104_run : box30129_6_gram103_left.bind (run row30129Orientation.signs 28 0x215465828152615264b842b886b5b265b29421546582425186b5658286b521946582425121ba42b886b5ba85b485a285b185b26598546582) = box30129_6_gram104_run0 :=
  box30129_6_gram104_run0_eq

private def box30129_6_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_6_gram104_run0 0 0 4 5 (138179019285479) false).map Grid.toRows)
private def box30129_6_gram104_left : Option (Grid 12) := box30129_6_gram104_leftRows.map Grid.ofRows
private theorem box30129_6_gram104_left_eq : splitChild? row30129Orientation.signs box30129_6_gram104_run0 0 0 4 5 (138179019285479) false = box30129_6_gram104_left := by decide +kernel

private def box30129_6_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_6_gram104_run0 0 0 4 5 (138179019285479) true).map Grid.toRows)
private def box30129_6_gram104_right : Option (Grid 12) := box30129_6_gram104_rightRows.map Grid.ofRows
private theorem box30129_6_gram104_right_eq : splitChild? row30129Orientation.signs box30129_6_gram104_run0 0 0 4 5 (138179019285479) true = box30129_6_gram104_right := by decide +kernel

private def box30129_6_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_6_gram104_left.bind (run row30129Orientation.signs 18 0xb26464b2645142b8619886b581b5b594b194b28491549682b48264529842964261424251))).map Grid.toRows)
private def box30129_6_gram105_run0 : Option (Grid 12) := box30129_6_gram105_run0Rows.map Grid.ofRows
private theorem box30129_6_gram105_run0_eq : (box30129_6_gram104_left.bind (run row30129Orientation.signs 18 0xb26464b2645142b8619886b581b5b594b194b28491549682b48264529842964261424251)) = box30129_6_gram105_run0 := by decide +kernel

private theorem box30129_6_gram105_run : box30129_6_gram104_left.bind (run row30129Orientation.signs 18 0xb26464b2645142b8619886b581b5b594b194b28491549682b48264529842964261424251) = box30129_6_gram105_run0 :=
  box30129_6_gram105_run0_eq

def box30129_6_gram105 : Tree 12 := .close 18 0xb26464b2645142b8619886b581b5b594b194b28491549682b48264529842964261424251
private theorem box30129_6_gram105_checked : box30129_6_gram105.checkToFrom row30129Orientation.signs (fun _ => false) box30129_6_gram104_left = true :=
  Tree.checkToFrom_close_eq box30129_6_gram105_run (by decide +kernel)

private def box30129_6_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_6_gram104_right.bind (run row30129Orientation.signs 26 0x541050b660b5b0546073b092b06240626052764290427042504242519051405172a575a472a4a25491542154a452645250424251))).map Grid.toRows)
private def box30129_6_gram106_run0 : Option (Grid 12) := box30129_6_gram106_run0Rows.map Grid.ofRows
private theorem box30129_6_gram106_run0_eq : (box30129_6_gram104_right.bind (run row30129Orientation.signs 26 0x541050b660b5b0546073b092b06240626052764290427042504242519051405172a575a472a4a25491542154a452645250424251)) = box30129_6_gram106_run0 := by decide +kernel

private theorem box30129_6_gram106_run : box30129_6_gram104_right.bind (run row30129Orientation.signs 26 0x541050b660b5b0546073b092b06240626052764290427042504242519051405172a575a472a4a25491542154a452645250424251) = box30129_6_gram106_run0 :=
  box30129_6_gram106_run0_eq

def box30129_6_gram106 : Tree 12 := .close 26 0x541050b660b5b0546073b092b06240626052764290427042504242519051405172a575a472a4a25491542154a452645250424251
private theorem box30129_6_gram106_checked : box30129_6_gram106.checkToFrom row30129Orientation.signs (fun _ => false) box30129_6_gram104_right = true :=
  Tree.checkToFrom_close_eq box30129_6_gram106_run (by decide +kernel)

def box30129_6_gram104 : Tree 12 := .split 28 0x215465828152615264b842b886b5b265b29421546582425186b5658286b521946582425121ba42b886b5ba85b485a285b185b26598546582 4 5 (138179019285479) box30129_6_gram105 box30129_6_gram106
private theorem box30129_6_gram104_checked : box30129_6_gram104.checkToFrom row30129Orientation.signs (fun _ => false) box30129_6_gram103_left = true :=
  Tree.checkToFrom_split_eq box30129_6_gram104_run box30129_6_gram104_left_eq box30129_6_gram104_right_eq box30129_6_gram105_checked box30129_6_gram106_checked

private def box30129_6_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_6_gram103_right.bind (run row30129Orientation.signs 15 0x54b9b58686b5b48565828562865265b886b565828562865286b565828652))).map Grid.toRows)
private def box30129_6_gram107_run0 : Option (Grid 12) := box30129_6_gram107_run0Rows.map Grid.ofRows
private theorem box30129_6_gram107_run0_eq : (box30129_6_gram103_right.bind (run row30129Orientation.signs 15 0x54b9b58686b5b48565828562865265b886b565828562865286b565828652)) = box30129_6_gram107_run0 := by decide +kernel

private theorem box30129_6_gram107_run : box30129_6_gram103_right.bind (run row30129Orientation.signs 15 0x54b9b58686b5b48565828562865265b886b565828562865286b565828652) = box30129_6_gram107_run0 :=
  box30129_6_gram107_run0_eq

def box30129_6_gram107 : Tree 12 := .close 15 0x54b9b58686b5b48565828562865265b886b565828562865286b565828652
private theorem box30129_6_gram107_checked : box30129_6_gram107.checkToFrom row30129Orientation.signs (fun _ => false) box30129_6_gram103_right = true :=
  Tree.checkToFrom_close_eq box30129_6_gram107_run (by decide +kernel)

def box30129_6_gram103 : Tree 12 := .split 11 0x86b5658286b5658286b5658286b5658286b565828652 5 8 (-51179151512125) box30129_6_gram104 box30129_6_gram107
private theorem box30129_6_gram103_checked : box30129_6_gram103.checkToFrom row30129Orientation.signs (fun _ => false) box30129_6_gram102_left = true :=
  Tree.checkToFrom_split_eq box30129_6_gram103_run box30129_6_gram103_left_eq box30129_6_gram103_right_eq box30129_6_gram104_checked box30129_6_gram107_checked

private theorem box30129_6_gram108_run : box30129_6_gram102_right.bind (run row30129Orientation.signs 0 0x0) = box30129_6_gram102_right :=
  run_from_zero row30129Orientation.signs 0 box30129_6_gram102_right

private def box30129_6_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_6_gram102_right 0 0 5 8 (-51179151512125) false).map Grid.toRows)
private def box30129_6_gram108_left : Option (Grid 12) := box30129_6_gram108_leftRows.map Grid.ofRows
private theorem box30129_6_gram108_left_eq : splitChild? row30129Orientation.signs box30129_6_gram102_right 0 0 5 8 (-51179151512125) false = box30129_6_gram108_left := by decide +kernel

private def box30129_6_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_6_gram102_right 0 0 5 8 (-51179151512125) true).map Grid.toRows)
private def box30129_6_gram108_right : Option (Grid 12) := box30129_6_gram108_rightRows.map Grid.ofRows
private theorem box30129_6_gram108_right_eq : splitChild? row30129Orientation.signs box30129_6_gram102_right 0 0 5 8 (-51179151512125) true = box30129_6_gram108_right := by decide +kernel

private def box30129_6_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_6_gram108_left.bind (run row30129Orientation.signs 32 0xb842425121ba42b8b498ba85b26598b4b1846582b56281529842425142b8b49886b281a42194b284984242512194425121ba42b8ba85b485a485b285a285b1859852))).map Grid.toRows)
private def box30129_6_gram109_run0 : Option (Grid 12) := box30129_6_gram109_run0Rows.map Grid.ofRows
private theorem box30129_6_gram109_run0_eq : (box30129_6_gram108_left.bind (run row30129Orientation.signs 32 0xb842425121ba42b8b498ba85b26598b4b1846582b56281529842425142b8b49886b281a42194b284984242512194425121ba42b8ba85b485a485b285a285b1859852)) = box30129_6_gram109_run0 := by decide +kernel

private def box30129_6_gram109_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_6_gram109_run0.bind (run row30129Orientation.signs 1 0xb842))).map Grid.toRows)
private def box30129_6_gram109_run32 : Option (Grid 12) := box30129_6_gram109_run32Rows.map Grid.ofRows
private theorem box30129_6_gram109_run32_eq : (box30129_6_gram109_run0.bind (run row30129Orientation.signs 1 0xb842)) = box30129_6_gram109_run32 := by decide +kernel

private theorem box30129_6_gram109_run : box30129_6_gram108_left.bind (run row30129Orientation.signs 33 0xb842425121ba42b8b498ba85b26598b4b1846582b56281529842425142b8b49886b281a42194b284984242512194425121ba42b8ba85b485a485b285a285b1859852) = box30129_6_gram109_run32 :=
  run_from_eq row30129Orientation.signs 32 1 0xb842425121ba42b8b498ba85b26598b4b1846582b56281529842425142b8b49886b281a42194b284984242512194425121ba42b8ba85b485a485b285a285b1859852 box30129_6_gram109_run0_eq (box30129_6_gram109_run32_eq)

def box30129_6_gram109 : Tree 12 := .close 33 0xb842425121ba42b8b498ba85b26598b4b1846582b56281529842425142b8b49886b281a42194b284984242512194425121ba42b8ba85b485a485b285a285b1859852
private theorem box30129_6_gram109_checked : box30129_6_gram109.checkToFrom row30129Orientation.signs (fun _ => false) box30129_6_gram108_left = true :=
  Tree.checkToFrom_close_eq box30129_6_gram109_run (by decide +kernel)

private def box30129_6_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_6_gram108_right.bind (run row30129Orientation.signs 14 0x658264b842b886b5658286b5b265658286b5658286b5b28565828652))).map Grid.toRows)
private def box30129_6_gram110_run0 : Option (Grid 12) := box30129_6_gram110_run0Rows.map Grid.ofRows
private theorem box30129_6_gram110_run0_eq : (box30129_6_gram108_right.bind (run row30129Orientation.signs 14 0x658264b842b886b5658286b5b265658286b5658286b5b28565828652)) = box30129_6_gram110_run0 := by decide +kernel

private theorem box30129_6_gram110_run : box30129_6_gram108_right.bind (run row30129Orientation.signs 14 0x658264b842b886b5658286b5b265658286b5658286b5b28565828652) = box30129_6_gram110_run0 :=
  box30129_6_gram110_run0_eq

private def box30129_6_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_6_gram110_run0 0 0 4 5 (138179019285479) false).map Grid.toRows)
private def box30129_6_gram110_left : Option (Grid 12) := box30129_6_gram110_leftRows.map Grid.ofRows
private theorem box30129_6_gram110_left_eq : splitChild? row30129Orientation.signs box30129_6_gram110_run0 0 0 4 5 (138179019285479) false = box30129_6_gram110_left := by decide +kernel

private def box30129_6_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_6_gram110_run0 0 0 4 5 (138179019285479) true).map Grid.toRows)
private def box30129_6_gram110_right : Option (Grid 12) := box30129_6_gram110_rightRows.map Grid.ofRows
private theorem box30129_6_gram110_right_eq : splitChild? row30129Orientation.signs box30129_6_gram110_run0 0 0 4 5 (138179019285479) true = box30129_6_gram110_right := by decide +kernel

private def box30129_6_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_6_gram110_left.bind (run row30129Orientation.signs 10 0x42b664b56485b465b28464826452425121944251))).map Grid.toRows)
private def box30129_6_gram111_run0 : Option (Grid 12) := box30129_6_gram111_run0Rows.map Grid.ofRows
private theorem box30129_6_gram111_run0_eq : (box30129_6_gram110_left.bind (run row30129Orientation.signs 10 0x42b664b56485b465b28464826452425121944251)) = box30129_6_gram111_run0 := by decide +kernel

private theorem box30129_6_gram111_run : box30129_6_gram110_left.bind (run row30129Orientation.signs 10 0x42b664b56485b465b28464826452425121944251) = box30129_6_gram111_run0 :=
  box30129_6_gram111_run0_eq

def box30129_6_gram111 : Tree 12 := .close 10 0x42b664b56485b465b28464826452425121944251
private theorem box30129_6_gram111_checked : box30129_6_gram111.checkToFrom row30129Orientation.signs (fun _ => false) box30129_6_gram110_left = true :=
  Tree.checkToFrom_close_eq box30129_6_gram111_run (by decide +kernel)

private def box30129_6_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_6_gram110_right.bind (run row30129Orientation.signs 22 0x21b661b5b265b165b594b194b2846154b482648264526152425164b842b8b485218581a421949154a4514251))).map Grid.toRows)
private def box30129_6_gram112_run0 : Option (Grid 12) := box30129_6_gram112_run0Rows.map Grid.ofRows
private theorem box30129_6_gram112_run0_eq : (box30129_6_gram110_right.bind (run row30129Orientation.signs 22 0x21b661b5b265b165b594b194b2846154b482648264526152425164b842b8b485218581a421949154a4514251)) = box30129_6_gram112_run0 := by decide +kernel

private theorem box30129_6_gram112_run : box30129_6_gram110_right.bind (run row30129Orientation.signs 22 0x21b661b5b265b165b594b194b2846154b482648264526152425164b842b8b485218581a421949154a4514251) = box30129_6_gram112_run0 :=
  box30129_6_gram112_run0_eq

def box30129_6_gram112 : Tree 12 := .close 22 0x21b661b5b265b165b594b194b2846154b482648264526152425164b842b8b485218581a421949154a4514251
private theorem box30129_6_gram112_checked : box30129_6_gram112.checkToFrom row30129Orientation.signs (fun _ => false) box30129_6_gram110_right = true :=
  Tree.checkToFrom_close_eq box30129_6_gram112_run (by decide +kernel)

def box30129_6_gram110 : Tree 12 := .split 14 0x658264b842b886b5658286b5b265658286b5658286b5b28565828652 4 5 (138179019285479) box30129_6_gram111 box30129_6_gram112
private theorem box30129_6_gram110_checked : box30129_6_gram110.checkToFrom row30129Orientation.signs (fun _ => false) box30129_6_gram108_right = true :=
  Tree.checkToFrom_split_eq box30129_6_gram110_run box30129_6_gram110_left_eq box30129_6_gram110_right_eq box30129_6_gram111_checked box30129_6_gram112_checked

def box30129_6_gram108 : Tree 12 := .split 0 0x0 5 8 (-51179151512125) box30129_6_gram109 box30129_6_gram110
private theorem box30129_6_gram108_checked : box30129_6_gram108.checkToFrom row30129Orientation.signs (fun _ => false) box30129_6_gram102_right = true :=
  Tree.checkToFrom_split_eq box30129_6_gram108_run box30129_6_gram108_left_eq box30129_6_gram108_right_eq box30129_6_gram109_checked box30129_6_gram110_checked

def box30129_6_gram102 : Tree 12 := .split 2 0xb1949154 2 8 (-94628343114333) box30129_6_gram103 box30129_6_gram108
private theorem box30129_6_gram102_checked : box30129_6_gram102.checkToFrom row30129Orientation.signs (fun _ => false) box30129_6_gram101_left = true :=
  Tree.checkToFrom_split_eq box30129_6_gram102_run box30129_6_gram102_left_eq box30129_6_gram102_right_eq box30129_6_gram103_checked box30129_6_gram108_checked

private def box30129_6_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_6_gram101_right.bind (run row30129Orientation.signs 5 0x2195b48581a49154a451))).map Grid.toRows)
private def box30129_6_gram113_run0 : Option (Grid 12) := box30129_6_gram113_run0Rows.map Grid.ofRows
private theorem box30129_6_gram113_run0_eq : (box30129_6_gram101_right.bind (run row30129Orientation.signs 5 0x2195b48581a49154a451)) = box30129_6_gram113_run0 := by decide +kernel

private theorem box30129_6_gram113_run : box30129_6_gram101_right.bind (run row30129Orientation.signs 5 0x2195b48581a49154a451) = box30129_6_gram113_run0 :=
  box30129_6_gram113_run0_eq

private def box30129_6_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_6_gram113_run0 0 0 2 8 (-94628343114333) false).map Grid.toRows)
private def box30129_6_gram113_left : Option (Grid 12) := box30129_6_gram113_leftRows.map Grid.ofRows
private theorem box30129_6_gram113_left_eq : splitChild? row30129Orientation.signs box30129_6_gram113_run0 0 0 2 8 (-94628343114333) false = box30129_6_gram113_left := by decide +kernel

private def box30129_6_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_6_gram113_run0 0 0 2 8 (-94628343114333) true).map Grid.toRows)
private def box30129_6_gram113_right : Option (Grid 12) := box30129_6_gram113_rightRows.map Grid.ofRows
private theorem box30129_6_gram113_right_eq : splitChild? row30129Orientation.signs box30129_6_gram113_run0 0 0 2 8 (-94628343114333) true = box30129_6_gram113_right := by decide +kernel

private def box30129_6_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_6_gram113_left.bind (run row30129Orientation.signs 11 0x86b5658286b5658286b5658286b5658286b565828652))).map Grid.toRows)
private def box30129_6_gram114_run0 : Option (Grid 12) := box30129_6_gram114_run0Rows.map Grid.ofRows
private theorem box30129_6_gram114_run0_eq : (box30129_6_gram113_left.bind (run row30129Orientation.signs 11 0x86b5658286b5658286b5658286b5658286b565828652)) = box30129_6_gram114_run0 := by decide +kernel

private theorem box30129_6_gram114_run : box30129_6_gram113_left.bind (run row30129Orientation.signs 11 0x86b5658286b5658286b5658286b5658286b565828652) = box30129_6_gram114_run0 :=
  box30129_6_gram114_run0_eq

private def box30129_6_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_6_gram114_run0 0 0 5 8 (-51179151512125) false).map Grid.toRows)
private def box30129_6_gram114_left : Option (Grid 12) := box30129_6_gram114_leftRows.map Grid.ofRows
private theorem box30129_6_gram114_left_eq : splitChild? row30129Orientation.signs box30129_6_gram114_run0 0 0 5 8 (-51179151512125) false = box30129_6_gram114_left := by decide +kernel

private def box30129_6_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_6_gram114_run0 0 0 5 8 (-51179151512125) true).map Grid.toRows)
private def box30129_6_gram114_right : Option (Grid 12) := box30129_6_gram114_rightRows.map Grid.ofRows
private theorem box30129_6_gram114_right_eq : splitChild? row30129Orientation.signs box30129_6_gram114_run0 0 0 5 8 (-51179151512125) true = box30129_6_gram114_right := by decide +kernel

private def box30129_6_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_6_gram114_left.bind (run row30129Orientation.signs 1 0x8054))).map Grid.toRows)
private def box30129_6_gram115_run0 : Option (Grid 12) := box30129_6_gram115_run0Rows.map Grid.ofRows
private theorem box30129_6_gram115_run0_eq : (box30129_6_gram114_left.bind (run row30129Orientation.signs 1 0x8054)) = box30129_6_gram115_run0 := by decide +kernel

private theorem box30129_6_gram115_run : box30129_6_gram114_left.bind (run row30129Orientation.signs 1 0x8054) = box30129_6_gram115_run0 :=
  box30129_6_gram115_run0_eq

def box30129_6_gram115 : Tree 12 := .close 1 0x8054
private theorem box30129_6_gram115_checked : box30129_6_gram115.checkToFrom row30129Orientation.signs (fun _ => false) box30129_6_gram114_left = true :=
  Tree.checkToFrom_close_eq box30129_6_gram115_run (by decide +kernel)

private def box30129_6_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_6_gram114_right.bind (run row30129Orientation.signs 10 0x8054856265b886b565828562865286b565828652))).map Grid.toRows)
private def box30129_6_gram116_run0 : Option (Grid 12) := box30129_6_gram116_run0Rows.map Grid.ofRows
private theorem box30129_6_gram116_run0_eq : (box30129_6_gram114_right.bind (run row30129Orientation.signs 10 0x8054856265b886b565828562865286b565828652)) = box30129_6_gram116_run0 := by decide +kernel

private theorem box30129_6_gram116_run : box30129_6_gram114_right.bind (run row30129Orientation.signs 10 0x8054856265b886b565828562865286b565828652) = box30129_6_gram116_run0 :=
  box30129_6_gram116_run0_eq

def box30129_6_gram116 : Tree 12 := .close 10 0x8054856265b886b565828562865286b565828652
private theorem box30129_6_gram116_checked : box30129_6_gram116.checkToFrom row30129Orientation.signs (fun _ => false) box30129_6_gram114_right = true :=
  Tree.checkToFrom_close_eq box30129_6_gram116_run (by decide +kernel)

def box30129_6_gram114 : Tree 12 := .split 11 0x86b5658286b5658286b5658286b5658286b565828652 5 8 (-51179151512125) box30129_6_gram115 box30129_6_gram116
private theorem box30129_6_gram114_checked : box30129_6_gram114.checkToFrom row30129Orientation.signs (fun _ => false) box30129_6_gram113_left = true :=
  Tree.checkToFrom_split_eq box30129_6_gram114_run box30129_6_gram114_left_eq box30129_6_gram114_right_eq box30129_6_gram115_checked box30129_6_gram116_checked

private theorem box30129_6_gram117_run : box30129_6_gram113_right.bind (run row30129Orientation.signs 0 0x0) = box30129_6_gram113_right :=
  run_from_zero row30129Orientation.signs 0 box30129_6_gram113_right

private def box30129_6_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_6_gram113_right 0 0 5 8 (-51179151512125) false).map Grid.toRows)
private def box30129_6_gram117_left : Option (Grid 12) := box30129_6_gram117_leftRows.map Grid.ofRows
private theorem box30129_6_gram117_left_eq : splitChild? row30129Orientation.signs box30129_6_gram113_right 0 0 5 8 (-51179151512125) false = box30129_6_gram117_left := by decide +kernel

private def box30129_6_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_6_gram113_right 0 0 5 8 (-51179151512125) true).map Grid.toRows)
private def box30129_6_gram117_right : Option (Grid 12) := box30129_6_gram117_rightRows.map Grid.ofRows
private theorem box30129_6_gram117_right_eq : splitChild? row30129Orientation.signs box30129_6_gram113_right 0 0 5 8 (-51179151512125) true = box30129_6_gram117_right := by decide +kernel

private def box30129_6_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_6_gram117_left.bind (run row30129Orientation.signs 1 0x8054))).map Grid.toRows)
private def box30129_6_gram118_run0 : Option (Grid 12) := box30129_6_gram118_run0Rows.map Grid.ofRows
private theorem box30129_6_gram118_run0_eq : (box30129_6_gram117_left.bind (run row30129Orientation.signs 1 0x8054)) = box30129_6_gram118_run0 := by decide +kernel

private theorem box30129_6_gram118_run : box30129_6_gram117_left.bind (run row30129Orientation.signs 1 0x8054) = box30129_6_gram118_run0 :=
  box30129_6_gram118_run0_eq

def box30129_6_gram118 : Tree 12 := .close 1 0x8054
private theorem box30129_6_gram118_checked : box30129_6_gram118.checkToFrom row30129Orientation.signs (fun _ => false) box30129_6_gram117_left = true :=
  Tree.checkToFrom_close_eq box30129_6_gram118_run (by decide +kernel)

private def box30129_6_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_6_gram117_right.bind (run row30129Orientation.signs 17 0x64b886b5658242b886b5b265658286b5658286b5658286b5658286b5b28565828652))).map Grid.toRows)
private def box30129_6_gram119_run0 : Option (Grid 12) := box30129_6_gram119_run0Rows.map Grid.ofRows
private theorem box30129_6_gram119_run0_eq : (box30129_6_gram117_right.bind (run row30129Orientation.signs 17 0x64b886b5658242b886b5b265658286b5658286b5658286b5658286b5b28565828652)) = box30129_6_gram119_run0 := by decide +kernel

private theorem box30129_6_gram119_run : box30129_6_gram117_right.bind (run row30129Orientation.signs 17 0x64b886b5658242b886b5b265658286b5658286b5658286b5658286b5b28565828652) = box30129_6_gram119_run0 :=
  box30129_6_gram119_run0_eq

private def box30129_6_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_6_gram119_run0 0 0 4 5 (183642296086521) false).map Grid.toRows)
private def box30129_6_gram119_left : Option (Grid 12) := box30129_6_gram119_leftRows.map Grid.ofRows
private theorem box30129_6_gram119_left_eq : splitChild? row30129Orientation.signs box30129_6_gram119_run0 0 0 4 5 (183642296086521) false = box30129_6_gram119_left := by decide +kernel

private def box30129_6_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_6_gram119_run0 0 0 4 5 (183642296086521) true).map Grid.toRows)
private def box30129_6_gram119_right : Option (Grid 12) := box30129_6_gram119_rightRows.map Grid.ofRows
private theorem box30129_6_gram119_right_eq : splitChild? row30129Orientation.signs box30129_6_gram119_run0 0 0 4 5 (183642296086521) true = box30129_6_gram119_right := by decide +kernel

private def box30129_6_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_6_gram119_left.bind (run row30129Orientation.signs 24 0x2061602121b661b5b18560858165b284b184618464826452815261528052504242515041218521949154425140515041))).map Grid.toRows)
private def box30129_6_gram120_run0 : Option (Grid 12) := box30129_6_gram120_run0Rows.map Grid.ofRows
private theorem box30129_6_gram120_run0_eq : (box30129_6_gram119_left.bind (run row30129Orientation.signs 24 0x2061602121b661b5b18560858165b284b184618464826452815261528052504242515041218521949154425140515041)) = box30129_6_gram120_run0 := by decide +kernel

private theorem box30129_6_gram120_run : box30129_6_gram119_left.bind (run row30129Orientation.signs 24 0x2061602121b661b5b18560858165b284b184618464826452815261528052504242515041218521949154425140515041) = box30129_6_gram120_run0 :=
  box30129_6_gram120_run0_eq

def box30129_6_gram120 : Tree 12 := .close 24 0x2061602121b661b5b18560858165b284b184618464826452815261528052504242515041218521949154425140515041
private theorem box30129_6_gram120_checked : box30129_6_gram120.checkToFrom row30129Orientation.signs (fun _ => false) box30129_6_gram119_left = true :=
  Tree.checkToFrom_close_eq box30129_6_gram120_run (by decide +kernel)

private def box30129_6_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_6_gram119_right.bind (run row30129Orientation.signs 1 0x8054))).map Grid.toRows)
private def box30129_6_gram121_run0 : Option (Grid 12) := box30129_6_gram121_run0Rows.map Grid.ofRows
private theorem box30129_6_gram121_run0_eq : (box30129_6_gram119_right.bind (run row30129Orientation.signs 1 0x8054)) = box30129_6_gram121_run0 := by decide +kernel

private theorem box30129_6_gram121_run : box30129_6_gram119_right.bind (run row30129Orientation.signs 1 0x8054) = box30129_6_gram121_run0 :=
  box30129_6_gram121_run0_eq

def box30129_6_gram121 : Tree 12 := .close 1 0x8054
private theorem box30129_6_gram121_checked : box30129_6_gram121.checkToFrom row30129Orientation.signs (fun _ => false) box30129_6_gram119_right = true :=
  Tree.checkToFrom_close_eq box30129_6_gram121_run (by decide +kernel)

def box30129_6_gram119 : Tree 12 := .split 17 0x64b886b5658242b886b5b265658286b5658286b5658286b5658286b5b28565828652 4 5 (183642296086521) box30129_6_gram120 box30129_6_gram121
private theorem box30129_6_gram119_checked : box30129_6_gram119.checkToFrom row30129Orientation.signs (fun _ => false) box30129_6_gram117_right = true :=
  Tree.checkToFrom_split_eq box30129_6_gram119_run box30129_6_gram119_left_eq box30129_6_gram119_right_eq box30129_6_gram120_checked box30129_6_gram121_checked

def box30129_6_gram117 : Tree 12 := .split 0 0x0 5 8 (-51179151512125) box30129_6_gram118 box30129_6_gram119
private theorem box30129_6_gram117_checked : box30129_6_gram117.checkToFrom row30129Orientation.signs (fun _ => false) box30129_6_gram113_right = true :=
  Tree.checkToFrom_split_eq box30129_6_gram117_run box30129_6_gram117_left_eq box30129_6_gram117_right_eq box30129_6_gram118_checked box30129_6_gram119_checked

def box30129_6_gram113 : Tree 12 := .split 5 0x2195b48581a49154a451 2 8 (-94628343114333) box30129_6_gram114 box30129_6_gram117
private theorem box30129_6_gram113_checked : box30129_6_gram113.checkToFrom row30129Orientation.signs (fun _ => false) box30129_6_gram101_right = true :=
  Tree.checkToFrom_split_eq box30129_6_gram113_run box30129_6_gram113_left_eq box30129_6_gram113_right_eq box30129_6_gram114_checked box30129_6_gram117_checked

def box30129_6_gram101 : Tree 12 := .split 0 0x0 4 5 (160910657686000) box30129_6_gram102 box30129_6_gram113
private theorem box30129_6_gram101_checked : box30129_6_gram101.checkToFrom row30129Orientation.signs (fun _ => false) box30129_6_gram93_right = true :=
  Tree.checkToFrom_split_eq box30129_6_gram101_run box30129_6_gram101_left_eq box30129_6_gram101_right_eq box30129_6_gram102_checked box30129_6_gram113_checked

def box30129_6_gram93 : Tree 12 := .split 0 0x0 5 8 (-82294194938272) box30129_6_gram94 box30129_6_gram101
private theorem box30129_6_gram93_checked : box30129_6_gram93.checkToFrom row30129Orientation.signs (fun _ => false) box30129_6_gram67_right = true :=
  Tree.checkToFrom_split_eq box30129_6_gram93_run box30129_6_gram93_left_eq box30129_6_gram93_right_eq box30129_6_gram94_checked box30129_6_gram101_checked

def box30129_6_gram67 : Tree 12 := .split 3 0xb48575a45041 2 8 (-131876873571903) box30129_6_gram68 box30129_6_gram93
theorem box30129_6_gram67_checked : box30129_6_gram67.checkToFrom row30129Orientation.signs (fun _ => false) box30129_6_gram1_right = true :=
  Tree.checkToFrom_split_eq box30129_6_gram67_run box30129_6_gram67_left_eq box30129_6_gram67_right_eq box30129_6_gram68_checked box30129_6_gram93_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
