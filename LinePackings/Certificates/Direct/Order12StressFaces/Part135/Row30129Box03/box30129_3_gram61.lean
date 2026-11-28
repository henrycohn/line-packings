module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box03.Bounds

/-! # Gram checks for row 30129 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30129_3_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_3_gram1_right.bind (run row30129Orientation.signs 2 0xb4855041))).map Grid.toRows)
private def box30129_3_gram61_run0 : Option (Grid 12) := box30129_3_gram61_run0Rows.map Grid.ofRows
private theorem box30129_3_gram61_run0_eq : (box30129_3_gram1_right.bind (run row30129Orientation.signs 2 0xb4855041)) = box30129_3_gram61_run0 := by decide +kernel

private theorem box30129_3_gram61_run : box30129_3_gram1_right.bind (run row30129Orientation.signs 2 0xb4855041) = box30129_3_gram61_run0 :=
  box30129_3_gram61_run0_eq

private def box30129_3_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_3_gram61_run0 0 0 2 8 (-128613756509693) false).map Grid.toRows)
private def box30129_3_gram61_left : Option (Grid 12) := box30129_3_gram61_leftRows.map Grid.ofRows
private theorem box30129_3_gram61_left_eq : splitChild? row30129Orientation.signs box30129_3_gram61_run0 0 0 2 8 (-128613756509693) false = box30129_3_gram61_left := by decide +kernel

private def box30129_3_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_3_gram61_run0 0 0 2 8 (-128613756509693) true).map Grid.toRows)
private def box30129_3_gram61_right : Option (Grid 12) := box30129_3_gram61_rightRows.map Grid.ofRows
private theorem box30129_3_gram61_right_eq : splitChild? row30129Orientation.signs box30129_3_gram61_run0 0 0 2 8 (-128613756509693) true = box30129_3_gram61_right := by decide +kernel

private theorem box30129_3_gram62_run : box30129_3_gram61_left.bind (run row30129Orientation.signs 0 0x0) = box30129_3_gram61_left :=
  run_from_zero row30129Orientation.signs 0 box30129_3_gram61_left

private def box30129_3_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_3_gram61_left 0 0 5 8 (-80397301665817) false).map Grid.toRows)
private def box30129_3_gram62_left : Option (Grid 12) := box30129_3_gram62_leftRows.map Grid.ofRows
private theorem box30129_3_gram62_left_eq : splitChild? row30129Orientation.signs box30129_3_gram61_left 0 0 5 8 (-80397301665817) false = box30129_3_gram62_left := by decide +kernel

private def box30129_3_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_3_gram61_left 0 0 5 8 (-80397301665817) true).map Grid.toRows)
private def box30129_3_gram62_right : Option (Grid 12) := box30129_3_gram62_rightRows.map Grid.ofRows
private theorem box30129_3_gram62_right_eq : splitChild? row30129Orientation.signs box30129_3_gram61_left 0 0 5 8 (-80397301665817) true = box30129_3_gram62_right := by decide +kernel

private def box30129_3_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_3_gram62_left.bind (run row30129Orientation.signs 1 0xb485))).map Grid.toRows)
private def box30129_3_gram63_run0 : Option (Grid 12) := box30129_3_gram63_run0Rows.map Grid.ofRows
private theorem box30129_3_gram63_run0_eq : (box30129_3_gram62_left.bind (run row30129Orientation.signs 1 0xb485)) = box30129_3_gram63_run0 := by decide +kernel

private theorem box30129_3_gram63_run : box30129_3_gram62_left.bind (run row30129Orientation.signs 1 0xb485) = box30129_3_gram63_run0 :=
  box30129_3_gram63_run0_eq

private def box30129_3_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_3_gram63_run0 0 0 2 8 (-166939691637969) false).map Grid.toRows)
private def box30129_3_gram63_left : Option (Grid 12) := box30129_3_gram63_leftRows.map Grid.ofRows
private theorem box30129_3_gram63_left_eq : splitChild? row30129Orientation.signs box30129_3_gram63_run0 0 0 2 8 (-166939691637969) false = box30129_3_gram63_left := by decide +kernel

private def box30129_3_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_3_gram63_run0 0 0 2 8 (-166939691637969) true).map Grid.toRows)
private def box30129_3_gram63_right : Option (Grid 12) := box30129_3_gram63_rightRows.map Grid.ofRows
private theorem box30129_3_gram63_right_eq : splitChild? row30129Orientation.signs box30129_3_gram63_run0 0 0 2 8 (-166939691637969) true = box30129_3_gram63_right := by decide +kernel

private theorem box30129_3_gram64_run : box30129_3_gram63_left.bind (run row30129Orientation.signs 0 0x0) = box30129_3_gram63_left :=
  run_from_zero row30129Orientation.signs 0 box30129_3_gram63_left

private def box30129_3_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_3_gram63_left 0 0 4 5 (147605162636563) false).map Grid.toRows)
private def box30129_3_gram64_left : Option (Grid 12) := box30129_3_gram64_leftRows.map Grid.ofRows
private theorem box30129_3_gram64_left_eq : splitChild? row30129Orientation.signs box30129_3_gram63_left 0 0 4 5 (147605162636563) false = box30129_3_gram64_left := by decide +kernel

private def box30129_3_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_3_gram63_left 0 0 4 5 (147605162636563) true).map Grid.toRows)
private def box30129_3_gram64_right : Option (Grid 12) := box30129_3_gram64_rightRows.map Grid.ofRows
private theorem box30129_3_gram64_right_eq : splitChild? row30129Orientation.signs box30129_3_gram63_left 0 0 4 5 (147605162636563) true = box30129_3_gram64_right := by decide +kernel

private theorem box30129_3_gram65_run : box30129_3_gram64_left.bind (run row30129Orientation.signs 0 0x0) = box30129_3_gram64_left :=
  run_from_zero row30129Orientation.signs 0 box30129_3_gram64_left

private def box30129_3_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_3_gram64_left 0 0 5 8 (-109918985863968) false).map Grid.toRows)
private def box30129_3_gram65_left : Option (Grid 12) := box30129_3_gram65_leftRows.map Grid.ofRows
private theorem box30129_3_gram65_left_eq : splitChild? row30129Orientation.signs box30129_3_gram64_left 0 0 5 8 (-109918985863968) false = box30129_3_gram65_left := by decide +kernel

private def box30129_3_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_3_gram64_left 0 0 5 8 (-109918985863968) true).map Grid.toRows)
private def box30129_3_gram65_right : Option (Grid 12) := box30129_3_gram65_rightRows.map Grid.ofRows
private theorem box30129_3_gram65_right_eq : splitChild? row30129Orientation.signs box30129_3_gram64_left 0 0 5 8 (-109918985863968) true = box30129_3_gram65_right := by decide +kernel

private def box30129_3_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_3_gram65_left.bind (run row30129Orientation.signs 1 0x8054))).map Grid.toRows)
private def box30129_3_gram66_run0 : Option (Grid 12) := box30129_3_gram66_run0Rows.map Grid.ofRows
private theorem box30129_3_gram66_run0_eq : (box30129_3_gram65_left.bind (run row30129Orientation.signs 1 0x8054)) = box30129_3_gram66_run0 := by decide +kernel

private theorem box30129_3_gram66_run : box30129_3_gram65_left.bind (run row30129Orientation.signs 1 0x8054) = box30129_3_gram66_run0 :=
  box30129_3_gram66_run0_eq

def box30129_3_gram66 : Tree 12 := .close 1 0x8054
private theorem box30129_3_gram66_checked : box30129_3_gram66.checkToFrom row30129Orientation.signs (fun _ => false) box30129_3_gram65_left = true :=
  Tree.checkToFrom_close_eq box30129_3_gram66_run (by decide +kernel)

private def box30129_3_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_3_gram65_right.bind (run row30129Orientation.signs 16 0x86b56582865286b56582865286b5658286b56582865286b5658286b565828652))).map Grid.toRows)
private def box30129_3_gram67_run0 : Option (Grid 12) := box30129_3_gram67_run0Rows.map Grid.ofRows
private theorem box30129_3_gram67_run0_eq : (box30129_3_gram65_right.bind (run row30129Orientation.signs 16 0x86b56582865286b56582865286b5658286b56582865286b5658286b565828652)) = box30129_3_gram67_run0 := by decide +kernel

private theorem box30129_3_gram67_run : box30129_3_gram65_right.bind (run row30129Orientation.signs 16 0x86b56582865286b56582865286b5658286b56582865286b5658286b565828652) = box30129_3_gram67_run0 :=
  box30129_3_gram67_run0_eq

private def box30129_3_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_3_gram67_run0 0 0 2 8 (-186102659202107) false).map Grid.toRows)
private def box30129_3_gram67_left : Option (Grid 12) := box30129_3_gram67_leftRows.map Grid.ofRows
private theorem box30129_3_gram67_left_eq : splitChild? row30129Orientation.signs box30129_3_gram67_run0 0 0 2 8 (-186102659202107) false = box30129_3_gram67_left := by decide +kernel

private def box30129_3_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_3_gram67_run0 0 0 2 8 (-186102659202107) true).map Grid.toRows)
private def box30129_3_gram67_right : Option (Grid 12) := box30129_3_gram67_rightRows.map Grid.ofRows
private theorem box30129_3_gram67_right_eq : splitChild? row30129Orientation.signs box30129_3_gram67_run0 0 0 2 8 (-186102659202107) true = box30129_3_gram67_right := by decide +kernel

private def box30129_3_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_3_gram67_left.bind (run row30129Orientation.signs 2 0x80548562))).map Grid.toRows)
private def box30129_3_gram68_run0 : Option (Grid 12) := box30129_3_gram68_run0Rows.map Grid.ofRows
private theorem box30129_3_gram68_run0_eq : (box30129_3_gram67_left.bind (run row30129Orientation.signs 2 0x80548562)) = box30129_3_gram68_run0 := by decide +kernel

private theorem box30129_3_gram68_run : box30129_3_gram67_left.bind (run row30129Orientation.signs 2 0x80548562) = box30129_3_gram68_run0 :=
  box30129_3_gram68_run0_eq

def box30129_3_gram68 : Tree 12 := .close 2 0x80548562
private theorem box30129_3_gram68_checked : box30129_3_gram68.checkToFrom row30129Orientation.signs (fun _ => false) box30129_3_gram67_left = true :=
  Tree.checkToFrom_close_eq box30129_3_gram68_run (by decide +kernel)

private def box30129_3_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_3_gram67_right.bind (run row30129Orientation.signs 6 0x86546582856264b886b56582))).map Grid.toRows)
private def box30129_3_gram69_run0 : Option (Grid 12) := box30129_3_gram69_run0Rows.map Grid.ofRows
private theorem box30129_3_gram69_run0_eq : (box30129_3_gram67_right.bind (run row30129Orientation.signs 6 0x86546582856264b886b56582)) = box30129_3_gram69_run0 := by decide +kernel

private theorem box30129_3_gram69_run : box30129_3_gram67_right.bind (run row30129Orientation.signs 6 0x86546582856264b886b56582) = box30129_3_gram69_run0 :=
  box30129_3_gram69_run0_eq

def box30129_3_gram69 : Tree 12 := .close 6 0x86546582856264b886b56582
private theorem box30129_3_gram69_checked : box30129_3_gram69.checkToFrom row30129Orientation.signs (fun _ => false) box30129_3_gram67_right = true :=
  Tree.checkToFrom_close_eq box30129_3_gram69_run (by decide +kernel)

def box30129_3_gram67 : Tree 12 := .split 16 0x86b56582865286b56582865286b5658286b56582865286b5658286b565828652 2 8 (-186102659202107) box30129_3_gram68 box30129_3_gram69
private theorem box30129_3_gram67_checked : box30129_3_gram67.checkToFrom row30129Orientation.signs (fun _ => false) box30129_3_gram65_right = true :=
  Tree.checkToFrom_split_eq box30129_3_gram67_run box30129_3_gram67_left_eq box30129_3_gram67_right_eq box30129_3_gram68_checked box30129_3_gram69_checked

def box30129_3_gram65 : Tree 12 := .split 0 0x0 5 8 (-109918985863968) box30129_3_gram66 box30129_3_gram67
private theorem box30129_3_gram65_checked : box30129_3_gram65.checkToFrom row30129Orientation.signs (fun _ => false) box30129_3_gram64_left = true :=
  Tree.checkToFrom_split_eq box30129_3_gram65_run box30129_3_gram65_left_eq box30129_3_gram65_right_eq box30129_3_gram66_checked box30129_3_gram67_checked

private def box30129_3_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_3_gram64_right.bind (run row30129Orientation.signs 1 0x8054))).map Grid.toRows)
private def box30129_3_gram70_run0 : Option (Grid 12) := box30129_3_gram70_run0Rows.map Grid.ofRows
private theorem box30129_3_gram70_run0_eq : (box30129_3_gram64_right.bind (run row30129Orientation.signs 1 0x8054)) = box30129_3_gram70_run0 := by decide +kernel

private theorem box30129_3_gram70_run : box30129_3_gram64_right.bind (run row30129Orientation.signs 1 0x8054) = box30129_3_gram70_run0 :=
  box30129_3_gram70_run0_eq

def box30129_3_gram70 : Tree 12 := .close 1 0x8054
private theorem box30129_3_gram70_checked : box30129_3_gram70.checkToFrom row30129Orientation.signs (fun _ => false) box30129_3_gram64_right = true :=
  Tree.checkToFrom_close_eq box30129_3_gram70_run (by decide +kernel)

def box30129_3_gram64 : Tree 12 := .split 0 0x0 4 5 (147605162636563) box30129_3_gram65 box30129_3_gram70
private theorem box30129_3_gram64_checked : box30129_3_gram64.checkToFrom row30129Orientation.signs (fun _ => false) box30129_3_gram63_left = true :=
  Tree.checkToFrom_split_eq box30129_3_gram64_run box30129_3_gram64_left_eq box30129_3_gram64_right_eq box30129_3_gram65_checked box30129_3_gram70_checked

private theorem box30129_3_gram71_run : box30129_3_gram63_right.bind (run row30129Orientation.signs 0 0x0) = box30129_3_gram63_right :=
  run_from_zero row30129Orientation.signs 0 box30129_3_gram63_right

private def box30129_3_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_3_gram63_right 0 0 4 5 (147605162636563) false).map Grid.toRows)
private def box30129_3_gram71_left : Option (Grid 12) := box30129_3_gram71_leftRows.map Grid.ofRows
private theorem box30129_3_gram71_left_eq : splitChild? row30129Orientation.signs box30129_3_gram63_right 0 0 4 5 (147605162636563) false = box30129_3_gram71_left := by decide +kernel

private def box30129_3_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_3_gram63_right 0 0 4 5 (147605162636563) true).map Grid.toRows)
private def box30129_3_gram71_right : Option (Grid 12) := box30129_3_gram71_rightRows.map Grid.ofRows
private theorem box30129_3_gram71_right_eq : splitChild? row30129Orientation.signs box30129_3_gram63_right 0 0 4 5 (147605162636563) true = box30129_3_gram71_right := by decide +kernel

private def box30129_3_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_3_gram71_left.bind (run row30129Orientation.signs 2 0xb1949154))).map Grid.toRows)
private def box30129_3_gram72_run0 : Option (Grid 12) := box30129_3_gram72_run0Rows.map Grid.ofRows
private theorem box30129_3_gram72_run0_eq : (box30129_3_gram71_left.bind (run row30129Orientation.signs 2 0xb1949154)) = box30129_3_gram72_run0 := by decide +kernel

private theorem box30129_3_gram72_run : box30129_3_gram71_left.bind (run row30129Orientation.signs 2 0xb1949154) = box30129_3_gram72_run0 :=
  box30129_3_gram72_run0_eq

private def box30129_3_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_3_gram72_run0 0 0 5 8 (-109918985863968) false).map Grid.toRows)
private def box30129_3_gram72_left : Option (Grid 12) := box30129_3_gram72_leftRows.map Grid.ofRows
private theorem box30129_3_gram72_left_eq : splitChild? row30129Orientation.signs box30129_3_gram72_run0 0 0 5 8 (-109918985863968) false = box30129_3_gram72_left := by decide +kernel

private def box30129_3_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_3_gram72_run0 0 0 5 8 (-109918985863968) true).map Grid.toRows)
private def box30129_3_gram72_right : Option (Grid 12) := box30129_3_gram72_rightRows.map Grid.ofRows
private theorem box30129_3_gram72_right_eq : splitChild? row30129Orientation.signs box30129_3_gram72_run0 0 0 5 8 (-109918985863968) true = box30129_3_gram72_right := by decide +kernel

private def box30129_3_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_3_gram72_left.bind (run row30129Orientation.signs 1 0x8054))).map Grid.toRows)
private def box30129_3_gram73_run0 : Option (Grid 12) := box30129_3_gram73_run0Rows.map Grid.ofRows
private theorem box30129_3_gram73_run0_eq : (box30129_3_gram72_left.bind (run row30129Orientation.signs 1 0x8054)) = box30129_3_gram73_run0 := by decide +kernel

private theorem box30129_3_gram73_run : box30129_3_gram72_left.bind (run row30129Orientation.signs 1 0x8054) = box30129_3_gram73_run0 :=
  box30129_3_gram73_run0_eq

def box30129_3_gram73 : Tree 12 := .close 1 0x8054
private theorem box30129_3_gram73_checked : box30129_3_gram73.checkToFrom row30129Orientation.signs (fun _ => false) box30129_3_gram72_left = true :=
  Tree.checkToFrom_close_eq box30129_3_gram73_run (by decide +kernel)

private def box30129_3_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_3_gram72_right.bind (run row30129Orientation.signs 32 0x21ba64b842b886b5b265a265b2946582a6b186b561526582a642614221ba64b842b886b5b265b2946582425121baa6b842b8a6b586b5ba85a485a285b185b26565828652))).map Grid.toRows)
private def box30129_3_gram74_run0 : Option (Grid 12) := box30129_3_gram74_run0Rows.map Grid.ofRows
private theorem box30129_3_gram74_run0_eq : (box30129_3_gram72_right.bind (run row30129Orientation.signs 32 0x21ba64b842b886b5b265a265b2946582a6b186b561526582a642614221ba64b842b886b5b265b2946582425121baa6b842b8a6b586b5ba85a485a285b185b26565828652)) = box30129_3_gram74_run0 := by decide +kernel

private def box30129_3_gram74_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_3_gram74_run0.bind (run row30129Orientation.signs 2 0x21ba64b8))).map Grid.toRows)
private def box30129_3_gram74_run32 : Option (Grid 12) := box30129_3_gram74_run32Rows.map Grid.ofRows
private theorem box30129_3_gram74_run32_eq : (box30129_3_gram74_run0.bind (run row30129Orientation.signs 2 0x21ba64b8)) = box30129_3_gram74_run32 := by decide +kernel

private theorem box30129_3_gram74_run : box30129_3_gram72_right.bind (run row30129Orientation.signs 34 0x21ba64b842b886b5b265a265b2946582a6b186b561526582a642614221ba64b842b886b5b265b2946582425121baa6b842b8a6b586b5ba85a485a285b185b26565828652) = box30129_3_gram74_run32 :=
  run_from_eq row30129Orientation.signs 32 2 0x21ba64b842b886b5b265a265b2946582a6b186b561526582a642614221ba64b842b886b5b265b2946582425121baa6b842b8a6b586b5ba85a485a285b185b26565828652 box30129_3_gram74_run0_eq (box30129_3_gram74_run32_eq)

private def box30129_3_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_3_gram74_run32 0 0 2 8 (-147776724073831) false).map Grid.toRows)
private def box30129_3_gram74_left : Option (Grid 12) := box30129_3_gram74_leftRows.map Grid.ofRows
private theorem box30129_3_gram74_left_eq : splitChild? row30129Orientation.signs box30129_3_gram74_run32 0 0 2 8 (-147776724073831) false = box30129_3_gram74_left := by decide +kernel

private def box30129_3_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_3_gram74_run32 0 0 2 8 (-147776724073831) true).map Grid.toRows)
private def box30129_3_gram74_right : Option (Grid 12) := box30129_3_gram74_rightRows.map Grid.ofRows
private theorem box30129_3_gram74_right_eq : splitChild? row30129Orientation.signs box30129_3_gram74_run32 0 0 2 8 (-147776724073831) true = box30129_3_gram74_right := by decide +kernel

private def box30129_3_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_3_gram74_left.bind (run row30129Orientation.signs 12 0x81b68164615461526142645164b886b56485658286526142))).map Grid.toRows)
private def box30129_3_gram75_run0 : Option (Grid 12) := box30129_3_gram75_run0Rows.map Grid.ofRows
private theorem box30129_3_gram75_run0_eq : (box30129_3_gram74_left.bind (run row30129Orientation.signs 12 0x81b68164615461526142645164b886b56485658286526142)) = box30129_3_gram75_run0 := by decide +kernel

private theorem box30129_3_gram75_run : box30129_3_gram74_left.bind (run row30129Orientation.signs 12 0x81b68164615461526142645164b886b56485658286526142) = box30129_3_gram75_run0 :=
  box30129_3_gram75_run0_eq

def box30129_3_gram75 : Tree 12 := .close 12 0x81b68164615461526142645164b886b56485658286526142
private theorem box30129_3_gram75_checked : box30129_3_gram75.checkToFrom row30129Orientation.signs (fun _ => false) box30129_3_gram74_left = true :=
  Tree.checkToFrom_close_eq box30129_3_gram75_run (by decide +kernel)

private def box30129_3_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_3_gram74_right.bind (run row30129Orientation.signs 18 0x654161bab194b1a2ba82b48261526142a6b121ba64b842b886b5a285b265b28465826152))).map Grid.toRows)
private def box30129_3_gram76_run0 : Option (Grid 12) := box30129_3_gram76_run0Rows.map Grid.ofRows
private theorem box30129_3_gram76_run0_eq : (box30129_3_gram74_right.bind (run row30129Orientation.signs 18 0x654161bab194b1a2ba82b48261526142a6b121ba64b842b886b5a285b265b28465826152)) = box30129_3_gram76_run0 := by decide +kernel

private theorem box30129_3_gram76_run : box30129_3_gram74_right.bind (run row30129Orientation.signs 18 0x654161bab194b1a2ba82b48261526142a6b121ba64b842b886b5a285b265b28465826152) = box30129_3_gram76_run0 :=
  box30129_3_gram76_run0_eq

def box30129_3_gram76 : Tree 12 := .close 18 0x654161bab194b1a2ba82b48261526142a6b121ba64b842b886b5a285b265b28465826152
private theorem box30129_3_gram76_checked : box30129_3_gram76.checkToFrom row30129Orientation.signs (fun _ => false) box30129_3_gram74_right = true :=
  Tree.checkToFrom_close_eq box30129_3_gram76_run (by decide +kernel)

def box30129_3_gram74 : Tree 12 := .split 34 0x21ba64b842b886b5b265a265b2946582a6b186b561526582a642614221ba64b842b886b5b265b2946582425121baa6b842b8a6b586b5ba85a485a285b185b26565828652 2 8 (-147776724073831) box30129_3_gram75 box30129_3_gram76
private theorem box30129_3_gram74_checked : box30129_3_gram74.checkToFrom row30129Orientation.signs (fun _ => false) box30129_3_gram72_right = true :=
  Tree.checkToFrom_split_eq box30129_3_gram74_run box30129_3_gram74_left_eq box30129_3_gram74_right_eq box30129_3_gram75_checked box30129_3_gram76_checked

def box30129_3_gram72 : Tree 12 := .split 2 0xb1949154 5 8 (-109918985863968) box30129_3_gram73 box30129_3_gram74
private theorem box30129_3_gram72_checked : box30129_3_gram72.checkToFrom row30129Orientation.signs (fun _ => false) box30129_3_gram71_left = true :=
  Tree.checkToFrom_split_eq box30129_3_gram72_run box30129_3_gram72_left_eq box30129_3_gram72_right_eq box30129_3_gram73_checked box30129_3_gram74_checked

private def box30129_3_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_3_gram71_right.bind (run row30129Orientation.signs 1 0x8054))).map Grid.toRows)
private def box30129_3_gram77_run0 : Option (Grid 12) := box30129_3_gram77_run0Rows.map Grid.ofRows
private theorem box30129_3_gram77_run0_eq : (box30129_3_gram71_right.bind (run row30129Orientation.signs 1 0x8054)) = box30129_3_gram77_run0 := by decide +kernel

private theorem box30129_3_gram77_run : box30129_3_gram71_right.bind (run row30129Orientation.signs 1 0x8054) = box30129_3_gram77_run0 :=
  box30129_3_gram77_run0_eq

def box30129_3_gram77 : Tree 12 := .close 1 0x8054
private theorem box30129_3_gram77_checked : box30129_3_gram77.checkToFrom row30129Orientation.signs (fun _ => false) box30129_3_gram71_right = true :=
  Tree.checkToFrom_close_eq box30129_3_gram77_run (by decide +kernel)

def box30129_3_gram71 : Tree 12 := .split 0 0x0 4 5 (147605162636563) box30129_3_gram72 box30129_3_gram77
private theorem box30129_3_gram71_checked : box30129_3_gram71.checkToFrom row30129Orientation.signs (fun _ => false) box30129_3_gram63_right = true :=
  Tree.checkToFrom_split_eq box30129_3_gram71_run box30129_3_gram71_left_eq box30129_3_gram71_right_eq box30129_3_gram72_checked box30129_3_gram77_checked

def box30129_3_gram63 : Tree 12 := .split 1 0xb485 2 8 (-166939691637969) box30129_3_gram64 box30129_3_gram71
private theorem box30129_3_gram63_checked : box30129_3_gram63.checkToFrom row30129Orientation.signs (fun _ => false) box30129_3_gram62_left = true :=
  Tree.checkToFrom_split_eq box30129_3_gram63_run box30129_3_gram63_left_eq box30129_3_gram63_right_eq box30129_3_gram64_checked box30129_3_gram71_checked

private def box30129_3_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_3_gram62_right.bind (run row30129Orientation.signs 1 0x8652))).map Grid.toRows)
private def box30129_3_gram78_run0 : Option (Grid 12) := box30129_3_gram78_run0Rows.map Grid.ofRows
private theorem box30129_3_gram78_run0_eq : (box30129_3_gram62_right.bind (run row30129Orientation.signs 1 0x8652)) = box30129_3_gram78_run0 := by decide +kernel

private theorem box30129_3_gram78_run : box30129_3_gram62_right.bind (run row30129Orientation.signs 1 0x8652) = box30129_3_gram78_run0 :=
  box30129_3_gram78_run0_eq

private def box30129_3_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_3_gram78_run0 0 0 4 5 (159321850168625) false).map Grid.toRows)
private def box30129_3_gram78_left : Option (Grid 12) := box30129_3_gram78_leftRows.map Grid.ofRows
private theorem box30129_3_gram78_left_eq : splitChild? row30129Orientation.signs box30129_3_gram78_run0 0 0 4 5 (159321850168625) false = box30129_3_gram78_left := by decide +kernel

private def box30129_3_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_3_gram78_run0 0 0 4 5 (159321850168625) true).map Grid.toRows)
private def box30129_3_gram78_right : Option (Grid 12) := box30129_3_gram78_rightRows.map Grid.ofRows
private theorem box30129_3_gram78_right_eq : splitChild? row30129Orientation.signs box30129_3_gram78_run0 0 0 4 5 (159321850168625) true = box30129_3_gram78_right := by decide +kernel

private theorem box30129_3_gram79_run : box30129_3_gram78_left.bind (run row30129Orientation.signs 0 0x0) = box30129_3_gram78_left :=
  run_from_zero row30129Orientation.signs 0 box30129_3_gram78_left

private def box30129_3_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_3_gram78_left 0 0 2 8 (-166939691637969) false).map Grid.toRows)
private def box30129_3_gram79_left : Option (Grid 12) := box30129_3_gram79_leftRows.map Grid.ofRows
private theorem box30129_3_gram79_left_eq : splitChild? row30129Orientation.signs box30129_3_gram78_left 0 0 2 8 (-166939691637969) false = box30129_3_gram79_left := by decide +kernel

private def box30129_3_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_3_gram78_left 0 0 2 8 (-166939691637969) true).map Grid.toRows)
private def box30129_3_gram79_right : Option (Grid 12) := box30129_3_gram79_rightRows.map Grid.ofRows
private theorem box30129_3_gram79_right_eq : splitChild? row30129Orientation.signs box30129_3_gram78_left 0 0 2 8 (-166939691637969) true = box30129_3_gram79_right := by decide +kernel

private def box30129_3_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_3_gram79_left.bind (run row30129Orientation.signs 4 0x856265b885628652))).map Grid.toRows)
private def box30129_3_gram80_run0 : Option (Grid 12) := box30129_3_gram80_run0Rows.map Grid.ofRows
private theorem box30129_3_gram80_run0_eq : (box30129_3_gram79_left.bind (run row30129Orientation.signs 4 0x856265b885628652)) = box30129_3_gram80_run0 := by decide +kernel

private theorem box30129_3_gram80_run : box30129_3_gram79_left.bind (run row30129Orientation.signs 4 0x856265b885628652) = box30129_3_gram80_run0 :=
  box30129_3_gram80_run0_eq

def box30129_3_gram80 : Tree 12 := .close 4 0x856265b885628652
private theorem box30129_3_gram80_checked : box30129_3_gram80.checkToFrom row30129Orientation.signs (fun _ => false) box30129_3_gram79_left = true :=
  Tree.checkToFrom_close_eq box30129_3_gram80_run (by decide +kernel)

private def box30129_3_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_3_gram79_right.bind (run row30129Orientation.signs 13 0x865265b886b565828562865286b56582856286b5658286b56582))).map Grid.toRows)
private def box30129_3_gram81_run0 : Option (Grid 12) := box30129_3_gram81_run0Rows.map Grid.ofRows
private theorem box30129_3_gram81_run0_eq : (box30129_3_gram79_right.bind (run row30129Orientation.signs 13 0x865265b886b565828562865286b56582856286b5658286b56582)) = box30129_3_gram81_run0 := by decide +kernel

private theorem box30129_3_gram81_run : box30129_3_gram79_right.bind (run row30129Orientation.signs 13 0x865265b886b565828562865286b56582856286b5658286b56582) = box30129_3_gram81_run0 :=
  box30129_3_gram81_run0_eq

def box30129_3_gram81 : Tree 12 := .close 13 0x865265b886b565828562865286b56582856286b5658286b56582
private theorem box30129_3_gram81_checked : box30129_3_gram81.checkToFrom row30129Orientation.signs (fun _ => false) box30129_3_gram79_right = true :=
  Tree.checkToFrom_close_eq box30129_3_gram81_run (by decide +kernel)

def box30129_3_gram79 : Tree 12 := .split 0 0x0 2 8 (-166939691637969) box30129_3_gram80 box30129_3_gram81
private theorem box30129_3_gram79_checked : box30129_3_gram79.checkToFrom row30129Orientation.signs (fun _ => false) box30129_3_gram78_left = true :=
  Tree.checkToFrom_split_eq box30129_3_gram79_run box30129_3_gram79_left_eq box30129_3_gram79_right_eq box30129_3_gram80_checked box30129_3_gram81_checked

private theorem box30129_3_gram82_run : box30129_3_gram78_right.bind (run row30129Orientation.signs 0 0x0) = box30129_3_gram78_right :=
  run_from_zero row30129Orientation.signs 0 box30129_3_gram78_right

private def box30129_3_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_3_gram78_right 0 0 2 8 (-166939691637969) false).map Grid.toRows)
private def box30129_3_gram82_left : Option (Grid 12) := box30129_3_gram82_leftRows.map Grid.ofRows
private theorem box30129_3_gram82_left_eq : splitChild? row30129Orientation.signs box30129_3_gram78_right 0 0 2 8 (-166939691637969) false = box30129_3_gram82_left := by decide +kernel

private def box30129_3_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_3_gram78_right 0 0 2 8 (-166939691637969) true).map Grid.toRows)
private def box30129_3_gram82_right : Option (Grid 12) := box30129_3_gram82_rightRows.map Grid.ofRows
private theorem box30129_3_gram82_right_eq : splitChild? row30129Orientation.signs box30129_3_gram78_right 0 0 2 8 (-166939691637969) true = box30129_3_gram82_right := by decide +kernel

private def box30129_3_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_3_gram82_left.bind (run row30129Orientation.signs 4 0x856265b885628652))).map Grid.toRows)
private def box30129_3_gram83_run0 : Option (Grid 12) := box30129_3_gram83_run0Rows.map Grid.ofRows
private theorem box30129_3_gram83_run0_eq : (box30129_3_gram82_left.bind (run row30129Orientation.signs 4 0x856265b885628652)) = box30129_3_gram83_run0 := by decide +kernel

private theorem box30129_3_gram83_run : box30129_3_gram82_left.bind (run row30129Orientation.signs 4 0x856265b885628652) = box30129_3_gram83_run0 :=
  box30129_3_gram83_run0_eq

def box30129_3_gram83 : Tree 12 := .close 4 0x856265b885628652
private theorem box30129_3_gram83_checked : box30129_3_gram83.checkToFrom row30129Orientation.signs (fun _ => false) box30129_3_gram82_left = true :=
  Tree.checkToFrom_close_eq box30129_3_gram83_run (by decide +kernel)

private def box30129_3_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_3_gram82_right.bind (run row30129Orientation.signs 9 0x8054856286b56582856286b5658286b56582))).map Grid.toRows)
private def box30129_3_gram84_run0 : Option (Grid 12) := box30129_3_gram84_run0Rows.map Grid.ofRows
private theorem box30129_3_gram84_run0_eq : (box30129_3_gram82_right.bind (run row30129Orientation.signs 9 0x8054856286b56582856286b5658286b56582)) = box30129_3_gram84_run0 := by decide +kernel

private theorem box30129_3_gram84_run : box30129_3_gram82_right.bind (run row30129Orientation.signs 9 0x8054856286b56582856286b5658286b56582) = box30129_3_gram84_run0 :=
  box30129_3_gram84_run0_eq

def box30129_3_gram84 : Tree 12 := .close 9 0x8054856286b56582856286b5658286b56582
private theorem box30129_3_gram84_checked : box30129_3_gram84.checkToFrom row30129Orientation.signs (fun _ => false) box30129_3_gram82_right = true :=
  Tree.checkToFrom_close_eq box30129_3_gram84_run (by decide +kernel)

def box30129_3_gram82 : Tree 12 := .split 0 0x0 2 8 (-166939691637969) box30129_3_gram83 box30129_3_gram84
private theorem box30129_3_gram82_checked : box30129_3_gram82.checkToFrom row30129Orientation.signs (fun _ => false) box30129_3_gram78_right = true :=
  Tree.checkToFrom_split_eq box30129_3_gram82_run box30129_3_gram82_left_eq box30129_3_gram82_right_eq box30129_3_gram83_checked box30129_3_gram84_checked

def box30129_3_gram78 : Tree 12 := .split 1 0x8652 4 5 (159321850168625) box30129_3_gram79 box30129_3_gram82
private theorem box30129_3_gram78_checked : box30129_3_gram78.checkToFrom row30129Orientation.signs (fun _ => false) box30129_3_gram62_right = true :=
  Tree.checkToFrom_split_eq box30129_3_gram78_run box30129_3_gram78_left_eq box30129_3_gram78_right_eq box30129_3_gram79_checked box30129_3_gram82_checked

def box30129_3_gram62 : Tree 12 := .split 0 0x0 5 8 (-80397301665817) box30129_3_gram63 box30129_3_gram78
private theorem box30129_3_gram62_checked : box30129_3_gram62.checkToFrom row30129Orientation.signs (fun _ => false) box30129_3_gram61_left = true :=
  Tree.checkToFrom_split_eq box30129_3_gram62_run box30129_3_gram62_left_eq box30129_3_gram62_right_eq box30129_3_gram63_checked box30129_3_gram78_checked

private theorem box30129_3_gram85_run : box30129_3_gram61_right.bind (run row30129Orientation.signs 0 0x0) = box30129_3_gram61_right :=
  run_from_zero row30129Orientation.signs 0 box30129_3_gram61_right

private def box30129_3_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_3_gram61_right 0 0 5 8 (-80397301665817) false).map Grid.toRows)
private def box30129_3_gram85_left : Option (Grid 12) := box30129_3_gram85_leftRows.map Grid.ofRows
private theorem box30129_3_gram85_left_eq : splitChild? row30129Orientation.signs box30129_3_gram61_right 0 0 5 8 (-80397301665817) false = box30129_3_gram85_left := by decide +kernel

private def box30129_3_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_3_gram61_right 0 0 5 8 (-80397301665817) true).map Grid.toRows)
private def box30129_3_gram85_right : Option (Grid 12) := box30129_3_gram85_rightRows.map Grid.ofRows
private theorem box30129_3_gram85_right_eq : splitChild? row30129Orientation.signs box30129_3_gram61_right 0 0 5 8 (-80397301665817) true = box30129_3_gram85_right := by decide +kernel

private def box30129_3_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_3_gram85_left.bind (run row30129Orientation.signs 2 0x86b5b485))).map Grid.toRows)
private def box30129_3_gram86_run0 : Option (Grid 12) := box30129_3_gram86_run0Rows.map Grid.ofRows
private theorem box30129_3_gram86_run0_eq : (box30129_3_gram85_left.bind (run row30129Orientation.signs 2 0x86b5b485)) = box30129_3_gram86_run0 := by decide +kernel

private theorem box30129_3_gram86_run : box30129_3_gram85_left.bind (run row30129Orientation.signs 2 0x86b5b485) = box30129_3_gram86_run0 :=
  box30129_3_gram86_run0_eq

private def box30129_3_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_3_gram86_run0 0 0 2 8 (-90287821381417) false).map Grid.toRows)
private def box30129_3_gram86_left : Option (Grid 12) := box30129_3_gram86_leftRows.map Grid.ofRows
private theorem box30129_3_gram86_left_eq : splitChild? row30129Orientation.signs box30129_3_gram86_run0 0 0 2 8 (-90287821381417) false = box30129_3_gram86_left := by decide +kernel

private def box30129_3_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_3_gram86_run0 0 0 2 8 (-90287821381417) true).map Grid.toRows)
private def box30129_3_gram86_right : Option (Grid 12) := box30129_3_gram86_rightRows.map Grid.ofRows
private theorem box30129_3_gram86_right_eq : splitChild? row30129Orientation.signs box30129_3_gram86_run0 0 0 2 8 (-90287821381417) true = box30129_3_gram86_right := by decide +kernel

private def box30129_3_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_3_gram86_left.bind (run row30129Orientation.signs 6 0x42b8b2a521a5a28585baba85))).map Grid.toRows)
private def box30129_3_gram87_run0 : Option (Grid 12) := box30129_3_gram87_run0Rows.map Grid.ofRows
private theorem box30129_3_gram87_run0_eq : (box30129_3_gram86_left.bind (run row30129Orientation.signs 6 0x42b8b2a521a5a28585baba85)) = box30129_3_gram87_run0 := by decide +kernel

private theorem box30129_3_gram87_run : box30129_3_gram86_left.bind (run row30129Orientation.signs 6 0x42b8b2a521a5a28585baba85) = box30129_3_gram87_run0 :=
  box30129_3_gram87_run0_eq

private def box30129_3_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_3_gram87_run0 0 0 4 5 (147605162636563) false).map Grid.toRows)
private def box30129_3_gram87_left : Option (Grid 12) := box30129_3_gram87_leftRows.map Grid.ofRows
private theorem box30129_3_gram87_left_eq : splitChild? row30129Orientation.signs box30129_3_gram87_run0 0 0 4 5 (147605162636563) false = box30129_3_gram87_left := by decide +kernel

private def box30129_3_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_3_gram87_run0 0 0 4 5 (147605162636563) true).map Grid.toRows)
private def box30129_3_gram87_right : Option (Grid 12) := box30129_3_gram87_rightRows.map Grid.ofRows
private theorem box30129_3_gram87_right_eq : splitChild? row30129Orientation.signs box30129_3_gram87_run0 0 0 4 5 (147605162636563) true = box30129_3_gram87_right := by decide +kernel

private def box30129_3_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_3_gram87_left.bind (run row30129Orientation.signs 32 0x6541612061ba6198a6b596b564b581b560b5ba85b0546582b562b0624062b1526152b052984285425042405164b842b8b265b2842154605486b2658285425042405142b864b5b26586b26582b562504285ba64b8ba85b28486b2b56242b8b2844251b294b1942194985491544251))).map Grid.toRows)
private def box30129_3_gram88_run0 : Option (Grid 12) := box30129_3_gram88_run0Rows.map Grid.ofRows
private theorem box30129_3_gram88_run0_eq : (box30129_3_gram87_left.bind (run row30129Orientation.signs 32 0x6541612061ba6198a6b596b564b581b560b5ba85b0546582b562b0624062b1526152b052984285425042405164b842b8b265b2842154605486b2658285425042405142b864b5b26586b26582b562504285ba64b8ba85b28486b2b56242b8b2844251b294b1942194985491544251)) = box30129_3_gram88_run0 := by decide +kernel

private def box30129_3_gram88_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_3_gram88_run0.bind (run row30129Orientation.signs 23 0x6541612061ba6198a6b596b564b581b560b5ba85b0546582b562b0624062b1526152b052984285425042405164b8))).map Grid.toRows)
private def box30129_3_gram88_run32 : Option (Grid 12) := box30129_3_gram88_run32Rows.map Grid.ofRows
private theorem box30129_3_gram88_run32_eq : (box30129_3_gram88_run0.bind (run row30129Orientation.signs 23 0x6541612061ba6198a6b596b564b581b560b5ba85b0546582b562b0624062b1526152b052984285425042405164b8)) = box30129_3_gram88_run32 := by decide +kernel

private theorem box30129_3_gram88_run : box30129_3_gram87_left.bind (run row30129Orientation.signs 55 0x6541612061ba6198a6b596b564b581b560b5ba85b0546582b562b0624062b1526152b052984285425042405164b842b8b265b2842154605486b2658285425042405142b864b5b26586b26582b562504285ba64b8ba85b28486b2b56242b8b2844251b294b1942194985491544251) = box30129_3_gram88_run32 :=
  run_from_eq row30129Orientation.signs 32 23 0x6541612061ba6198a6b596b564b581b560b5ba85b0546582b562b0624062b1526152b052984285425042405164b842b8b265b2842154605486b2658285425042405142b864b5b26586b26582b562504285ba64b8ba85b28486b2b56242b8b2844251b294b1942194985491544251 box30129_3_gram88_run0_eq (box30129_3_gram88_run32_eq)

def box30129_3_gram88 : Tree 12 := .close 55 0x6541612061ba6198a6b596b564b581b560b5ba85b0546582b562b0624062b1526152b052984285425042405164b842b8b265b2842154605486b2658285425042405142b864b5b26586b26582b562504285ba64b8ba85b28486b2b56242b8b2844251b294b1942194985491544251
private theorem box30129_3_gram88_checked : box30129_3_gram88.checkToFrom row30129Orientation.signs (fun _ => false) box30129_3_gram87_left = true :=
  Tree.checkToFrom_close_eq box30129_3_gram88_run (by decide +kernel)

private def box30129_3_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_3_gram87_right.bind (run row30129Orientation.signs 1 0x8054))).map Grid.toRows)
private def box30129_3_gram89_run0 : Option (Grid 12) := box30129_3_gram89_run0Rows.map Grid.ofRows
private theorem box30129_3_gram89_run0_eq : (box30129_3_gram87_right.bind (run row30129Orientation.signs 1 0x8054)) = box30129_3_gram89_run0 := by decide +kernel

private theorem box30129_3_gram89_run : box30129_3_gram87_right.bind (run row30129Orientation.signs 1 0x8054) = box30129_3_gram89_run0 :=
  box30129_3_gram89_run0_eq

def box30129_3_gram89 : Tree 12 := .close 1 0x8054
private theorem box30129_3_gram89_checked : box30129_3_gram89.checkToFrom row30129Orientation.signs (fun _ => false) box30129_3_gram87_right = true :=
  Tree.checkToFrom_close_eq box30129_3_gram89_run (by decide +kernel)

def box30129_3_gram87 : Tree 12 := .split 6 0x42b8b2a521a5a28585baba85 4 5 (147605162636563) box30129_3_gram88 box30129_3_gram89
private theorem box30129_3_gram87_checked : box30129_3_gram87.checkToFrom row30129Orientation.signs (fun _ => false) box30129_3_gram86_left = true :=
  Tree.checkToFrom_split_eq box30129_3_gram87_run box30129_3_gram87_left_eq box30129_3_gram87_right_eq box30129_3_gram88_checked box30129_3_gram89_checked

private def box30129_3_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_3_gram86_right.bind (run row30129Orientation.signs 4 0x42b8b2a521a5a285))).map Grid.toRows)
private def box30129_3_gram90_run0 : Option (Grid 12) := box30129_3_gram90_run0Rows.map Grid.ofRows
private theorem box30129_3_gram90_run0_eq : (box30129_3_gram86_right.bind (run row30129Orientation.signs 4 0x42b8b2a521a5a285)) = box30129_3_gram90_run0 := by decide +kernel

private theorem box30129_3_gram90_run : box30129_3_gram86_right.bind (run row30129Orientation.signs 4 0x42b8b2a521a5a285) = box30129_3_gram90_run0 :=
  box30129_3_gram90_run0_eq

private def box30129_3_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_3_gram90_run0 0 0 4 5 (147564038470153) false).map Grid.toRows)
private def box30129_3_gram90_left : Option (Grid 12) := box30129_3_gram90_leftRows.map Grid.ofRows
private theorem box30129_3_gram90_left_eq : splitChild? row30129Orientation.signs box30129_3_gram90_run0 0 0 4 5 (147564038470153) false = box30129_3_gram90_left := by decide +kernel

private def box30129_3_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_3_gram90_run0 0 0 4 5 (147564038470153) true).map Grid.toRows)
private def box30129_3_gram90_right : Option (Grid 12) := box30129_3_gram90_rightRows.map Grid.ofRows
private theorem box30129_3_gram90_right_eq : splitChild? row30129Orientation.signs box30129_3_gram90_run0 0 0 4 5 (147564038470153) true = box30129_3_gram90_right := by decide +kernel

private def box30129_3_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_3_gram90_left.bind (run row30129Orientation.signs 11 0xb9849842425142b8b498219882b5b284915498424251))).map Grid.toRows)
private def box30129_3_gram91_run0 : Option (Grid 12) := box30129_3_gram91_run0Rows.map Grid.ofRows
private theorem box30129_3_gram91_run0_eq : (box30129_3_gram90_left.bind (run row30129Orientation.signs 11 0xb9849842425142b8b498219882b5b284915498424251)) = box30129_3_gram91_run0 := by decide +kernel

private theorem box30129_3_gram91_run : box30129_3_gram90_left.bind (run row30129Orientation.signs 11 0xb9849842425142b8b498219882b5b284915498424251) = box30129_3_gram91_run0 :=
  box30129_3_gram91_run0_eq

def box30129_3_gram91 : Tree 12 := .close 11 0xb9849842425142b8b498219882b5b284915498424251
private theorem box30129_3_gram91_checked : box30129_3_gram91.checkToFrom row30129Orientation.signs (fun _ => false) box30129_3_gram90_left = true :=
  Tree.checkToFrom_close_eq box30129_3_gram91_run (by decide +kernel)

private def box30129_3_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_3_gram90_right.bind (run row30129Orientation.signs 1 0x8054))).map Grid.toRows)
private def box30129_3_gram92_run0 : Option (Grid 12) := box30129_3_gram92_run0Rows.map Grid.ofRows
private theorem box30129_3_gram92_run0_eq : (box30129_3_gram90_right.bind (run row30129Orientation.signs 1 0x8054)) = box30129_3_gram92_run0 := by decide +kernel

private theorem box30129_3_gram92_run : box30129_3_gram90_right.bind (run row30129Orientation.signs 1 0x8054) = box30129_3_gram92_run0 :=
  box30129_3_gram92_run0_eq

def box30129_3_gram92 : Tree 12 := .close 1 0x8054
private theorem box30129_3_gram92_checked : box30129_3_gram92.checkToFrom row30129Orientation.signs (fun _ => false) box30129_3_gram90_right = true :=
  Tree.checkToFrom_close_eq box30129_3_gram92_run (by decide +kernel)

def box30129_3_gram90 : Tree 12 := .split 4 0x42b8b2a521a5a285 4 5 (147564038470153) box30129_3_gram91 box30129_3_gram92
private theorem box30129_3_gram90_checked : box30129_3_gram90.checkToFrom row30129Orientation.signs (fun _ => false) box30129_3_gram86_right = true :=
  Tree.checkToFrom_split_eq box30129_3_gram90_run box30129_3_gram90_left_eq box30129_3_gram90_right_eq box30129_3_gram91_checked box30129_3_gram92_checked

def box30129_3_gram86 : Tree 12 := .split 2 0x86b5b485 2 8 (-90287821381417) box30129_3_gram87 box30129_3_gram90
private theorem box30129_3_gram86_checked : box30129_3_gram86.checkToFrom row30129Orientation.signs (fun _ => false) box30129_3_gram85_left = true :=
  Tree.checkToFrom_split_eq box30129_3_gram86_run box30129_3_gram86_left_eq box30129_3_gram86_right_eq box30129_3_gram87_checked box30129_3_gram90_checked

private theorem box30129_3_gram93_run : box30129_3_gram85_right.bind (run row30129Orientation.signs 0 0x0) = box30129_3_gram85_right :=
  run_from_zero row30129Orientation.signs 0 box30129_3_gram85_right

private def box30129_3_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_3_gram85_right 0 0 4 5 (159321850168625) false).map Grid.toRows)
private def box30129_3_gram93_left : Option (Grid 12) := box30129_3_gram93_leftRows.map Grid.ofRows
private theorem box30129_3_gram93_left_eq : splitChild? row30129Orientation.signs box30129_3_gram85_right 0 0 4 5 (159321850168625) false = box30129_3_gram93_left := by decide +kernel

private def box30129_3_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_3_gram85_right 0 0 4 5 (159321850168625) true).map Grid.toRows)
private def box30129_3_gram93_right : Option (Grid 12) := box30129_3_gram93_rightRows.map Grid.ofRows
private theorem box30129_3_gram93_right_eq : splitChild? row30129Orientation.signs box30129_3_gram85_right 0 0 4 5 (159321850168625) true = box30129_3_gram93_right := by decide +kernel

private def box30129_3_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_3_gram93_left.bind (run row30129Orientation.signs 2 0xb1949154))).map Grid.toRows)
private def box30129_3_gram94_run0 : Option (Grid 12) := box30129_3_gram94_run0Rows.map Grid.ofRows
private theorem box30129_3_gram94_run0_eq : (box30129_3_gram93_left.bind (run row30129Orientation.signs 2 0xb1949154)) = box30129_3_gram94_run0 := by decide +kernel

private theorem box30129_3_gram94_run : box30129_3_gram93_left.bind (run row30129Orientation.signs 2 0xb1949154) = box30129_3_gram94_run0 :=
  box30129_3_gram94_run0_eq

private def box30129_3_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_3_gram94_run0 0 0 2 8 (-90287821381417) false).map Grid.toRows)
private def box30129_3_gram94_left : Option (Grid 12) := box30129_3_gram94_leftRows.map Grid.ofRows
private theorem box30129_3_gram94_left_eq : splitChild? row30129Orientation.signs box30129_3_gram94_run0 0 0 2 8 (-90287821381417) false = box30129_3_gram94_left := by decide +kernel

private def box30129_3_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_3_gram94_run0 0 0 2 8 (-90287821381417) true).map Grid.toRows)
private def box30129_3_gram94_right : Option (Grid 12) := box30129_3_gram94_rightRows.map Grid.ofRows
private theorem box30129_3_gram94_right_eq : splitChild? row30129Orientation.signs box30129_3_gram94_run0 0 0 2 8 (-90287821381417) true = box30129_3_gram94_right := by decide +kernel

private def box30129_3_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_3_gram94_left.bind (run row30129Orientation.signs 4 0x658286b565828652))).map Grid.toRows)
private def box30129_3_gram95_run0 : Option (Grid 12) := box30129_3_gram95_run0Rows.map Grid.ofRows
private theorem box30129_3_gram95_run0_eq : (box30129_3_gram94_left.bind (run row30129Orientation.signs 4 0x658286b565828652)) = box30129_3_gram95_run0 := by decide +kernel

private theorem box30129_3_gram95_run : box30129_3_gram94_left.bind (run row30129Orientation.signs 4 0x658286b565828652) = box30129_3_gram95_run0 :=
  box30129_3_gram95_run0_eq

private def box30129_3_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_3_gram95_run0 0 0 5 8 (-48612783411230) false).map Grid.toRows)
private def box30129_3_gram95_left : Option (Grid 12) := box30129_3_gram95_leftRows.map Grid.ofRows
private theorem box30129_3_gram95_left_eq : splitChild? row30129Orientation.signs box30129_3_gram95_run0 0 0 5 8 (-48612783411230) false = box30129_3_gram95_left := by decide +kernel

private def box30129_3_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_3_gram95_run0 0 0 5 8 (-48612783411230) true).map Grid.toRows)
private def box30129_3_gram95_right : Option (Grid 12) := box30129_3_gram95_rightRows.map Grid.ofRows
private theorem box30129_3_gram95_right_eq : splitChild? row30129Orientation.signs box30129_3_gram95_run0 0 0 5 8 (-48612783411230) true = box30129_3_gram95_right := by decide +kernel

private def box30129_3_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_3_gram95_left.bind (run row30129Orientation.signs 32 0x64b8619886b59682b56298429642614264b886b598b481a4b2846582b482b562425142b886b5b265b2842154b56281526152425142b8b265b28421546582425142b886b5b265b294215442512194a6826582425121ba42b886b5ba85b485a485a285b185b2656582))).map Grid.toRows)
private def box30129_3_gram96_run0 : Option (Grid 12) := box30129_3_gram96_run0Rows.map Grid.ofRows
private theorem box30129_3_gram96_run0_eq : (box30129_3_gram95_left.bind (run row30129Orientation.signs 32 0x64b8619886b59682b56298429642614264b886b598b481a4b2846582b482b562425142b886b5b265b2842154b56281526152425142b8b265b28421546582425142b886b5b265b294215442512194a6826582425121ba42b886b5ba85b485a485a285b185b2656582)) = box30129_3_gram96_run0 := by decide +kernel

private def box30129_3_gram96_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_3_gram96_run0.bind (run row30129Orientation.signs 20 0x64b8619886b59682b56298429642614264b886b598b481a4b2846582b482b562425142b886b5b265))).map Grid.toRows)
private def box30129_3_gram96_run32 : Option (Grid 12) := box30129_3_gram96_run32Rows.map Grid.ofRows
private theorem box30129_3_gram96_run32_eq : (box30129_3_gram96_run0.bind (run row30129Orientation.signs 20 0x64b8619886b59682b56298429642614264b886b598b481a4b2846582b482b562425142b886b5b265)) = box30129_3_gram96_run32 := by decide +kernel

private theorem box30129_3_gram96_run : box30129_3_gram95_left.bind (run row30129Orientation.signs 52 0x64b8619886b59682b56298429642614264b886b598b481a4b2846582b482b562425142b886b5b265b2842154b56281526152425142b8b265b28421546582425142b886b5b265b294215442512194a6826582425121ba42b886b5ba85b485a485a285b185b2656582) = box30129_3_gram96_run32 :=
  run_from_eq row30129Orientation.signs 32 20 0x64b8619886b59682b56298429642614264b886b598b481a4b2846582b482b562425142b886b5b265b2842154b56281526152425142b8b265b28421546582425142b886b5b265b294215442512194a6826582425121ba42b886b5ba85b485a485a285b185b2656582 box30129_3_gram96_run0_eq (box30129_3_gram96_run32_eq)

private def box30129_3_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_3_gram96_run32 0 0 4 5 (136349961869815) false).map Grid.toRows)
private def box30129_3_gram96_left : Option (Grid 12) := box30129_3_gram96_leftRows.map Grid.ofRows
private theorem box30129_3_gram96_left_eq : splitChild? row30129Orientation.signs box30129_3_gram96_run32 0 0 4 5 (136349961869815) false = box30129_3_gram96_left := by decide +kernel

private def box30129_3_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_3_gram96_run32 0 0 4 5 (136349961869815) true).map Grid.toRows)
private def box30129_3_gram96_right : Option (Grid 12) := box30129_3_gram96_rightRows.map Grid.ofRows
private theorem box30129_3_gram96_right_eq : splitChild? row30129Orientation.signs box30129_3_gram96_run32 0 0 4 5 (136349961869815) true = box30129_3_gram96_right := by decide +kernel

private def box30129_3_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_3_gram96_left.bind (run row30129Orientation.signs 13 0x65b1654161ba619864b581b5ba85a685b1949154b482b1524251))).map Grid.toRows)
private def box30129_3_gram97_run0 : Option (Grid 12) := box30129_3_gram97_run0Rows.map Grid.ofRows
private theorem box30129_3_gram97_run0_eq : (box30129_3_gram96_left.bind (run row30129Orientation.signs 13 0x65b1654161ba619864b581b5ba85a685b1949154b482b1524251)) = box30129_3_gram97_run0 := by decide +kernel

private theorem box30129_3_gram97_run : box30129_3_gram96_left.bind (run row30129Orientation.signs 13 0x65b1654161ba619864b581b5ba85a685b1949154b482b1524251) = box30129_3_gram97_run0 :=
  box30129_3_gram97_run0_eq

def box30129_3_gram97 : Tree 12 := .close 13 0x65b1654161ba619864b581b5ba85a685b1949154b482b1524251
private theorem box30129_3_gram97_checked : box30129_3_gram97.checkToFrom row30129Orientation.signs (fun _ => false) box30129_3_gram96_left = true :=
  Tree.checkToFrom_close_eq box30129_3_gram97_run (by decide +kernel)

private def box30129_3_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_3_gram96_right.bind (run row30129Orientation.signs 2 0x86526541))).map Grid.toRows)
private def box30129_3_gram98_run0 : Option (Grid 12) := box30129_3_gram98_run0Rows.map Grid.ofRows
private theorem box30129_3_gram98_run0_eq : (box30129_3_gram96_right.bind (run row30129Orientation.signs 2 0x86526541)) = box30129_3_gram98_run0 := by decide +kernel

private theorem box30129_3_gram98_run : box30129_3_gram96_right.bind (run row30129Orientation.signs 2 0x86526541) = box30129_3_gram98_run0 :=
  box30129_3_gram98_run0_eq

def box30129_3_gram98 : Tree 12 := .close 2 0x86526541
private theorem box30129_3_gram98_checked : box30129_3_gram98.checkToFrom row30129Orientation.signs (fun _ => false) box30129_3_gram96_right = true :=
  Tree.checkToFrom_close_eq box30129_3_gram98_run (by decide +kernel)

def box30129_3_gram96 : Tree 12 := .split 52 0x64b8619886b59682b56298429642614264b886b598b481a4b2846582b482b562425142b886b5b265b2842154b56281526152425142b8b265b28421546582425142b886b5b265b294215442512194a6826582425121ba42b886b5ba85b485a485a285b185b2656582 4 5 (136349961869815) box30129_3_gram97 box30129_3_gram98
private theorem box30129_3_gram96_checked : box30129_3_gram96.checkToFrom row30129Orientation.signs (fun _ => false) box30129_3_gram95_left = true :=
  Tree.checkToFrom_split_eq box30129_3_gram96_run box30129_3_gram96_left_eq box30129_3_gram96_right_eq box30129_3_gram97_checked box30129_3_gram98_checked

private def box30129_3_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_3_gram95_right.bind (run row30129Orientation.signs 4 0x865265b886b58652))).map Grid.toRows)
private def box30129_3_gram99_run0 : Option (Grid 12) := box30129_3_gram99_run0Rows.map Grid.ofRows
private theorem box30129_3_gram99_run0_eq : (box30129_3_gram95_right.bind (run row30129Orientation.signs 4 0x865265b886b58652)) = box30129_3_gram99_run0 := by decide +kernel

private theorem box30129_3_gram99_run : box30129_3_gram95_right.bind (run row30129Orientation.signs 4 0x865265b886b58652) = box30129_3_gram99_run0 :=
  box30129_3_gram99_run0_eq

def box30129_3_gram99 : Tree 12 := .close 4 0x865265b886b58652
private theorem box30129_3_gram99_checked : box30129_3_gram99.checkToFrom row30129Orientation.signs (fun _ => false) box30129_3_gram95_right = true :=
  Tree.checkToFrom_close_eq box30129_3_gram99_run (by decide +kernel)

def box30129_3_gram95 : Tree 12 := .split 4 0x658286b565828652 5 8 (-48612783411230) box30129_3_gram96 box30129_3_gram99
private theorem box30129_3_gram95_checked : box30129_3_gram95.checkToFrom row30129Orientation.signs (fun _ => false) box30129_3_gram94_left = true :=
  Tree.checkToFrom_split_eq box30129_3_gram95_run box30129_3_gram95_left_eq box30129_3_gram95_right_eq box30129_3_gram96_checked box30129_3_gram99_checked

private def box30129_3_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_3_gram94_right.bind (run row30129Orientation.signs 10 0x86b5658286b5658286b5658286b5658286b56582))).map Grid.toRows)
private def box30129_3_gram100_run0 : Option (Grid 12) := box30129_3_gram100_run0Rows.map Grid.ofRows
private theorem box30129_3_gram100_run0_eq : (box30129_3_gram94_right.bind (run row30129Orientation.signs 10 0x86b5658286b5658286b5658286b5658286b56582)) = box30129_3_gram100_run0 := by decide +kernel

private theorem box30129_3_gram100_run : box30129_3_gram94_right.bind (run row30129Orientation.signs 10 0x86b5658286b5658286b5658286b5658286b56582) = box30129_3_gram100_run0 :=
  box30129_3_gram100_run0_eq

private def box30129_3_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_3_gram100_run0 0 0 5 8 (-48612783411230) false).map Grid.toRows)
private def box30129_3_gram100_left : Option (Grid 12) := box30129_3_gram100_leftRows.map Grid.ofRows
private theorem box30129_3_gram100_left_eq : splitChild? row30129Orientation.signs box30129_3_gram100_run0 0 0 5 8 (-48612783411230) false = box30129_3_gram100_left := by decide +kernel

private def box30129_3_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_3_gram100_run0 0 0 5 8 (-48612783411230) true).map Grid.toRows)
private def box30129_3_gram100_right : Option (Grid 12) := box30129_3_gram100_rightRows.map Grid.ofRows
private theorem box30129_3_gram100_right_eq : splitChild? row30129Orientation.signs box30129_3_gram100_run0 0 0 5 8 (-48612783411230) true = box30129_3_gram100_right := by decide +kernel

private def box30129_3_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_3_gram100_left.bind (run row30129Orientation.signs 19 0xb842425142b8b498b2652194b28465829842425121ba42b886b5ba85b485a285b185b2656582))).map Grid.toRows)
private def box30129_3_gram101_run0 : Option (Grid 12) := box30129_3_gram101_run0Rows.map Grid.ofRows
private theorem box30129_3_gram101_run0_eq : (box30129_3_gram100_left.bind (run row30129Orientation.signs 19 0xb842425142b8b498b2652194b28465829842425121ba42b886b5ba85b485a285b185b2656582)) = box30129_3_gram101_run0 := by decide +kernel

private theorem box30129_3_gram101_run : box30129_3_gram100_left.bind (run row30129Orientation.signs 19 0xb842425142b8b498b2652194b28465829842425121ba42b886b5ba85b485a285b185b2656582) = box30129_3_gram101_run0 :=
  box30129_3_gram101_run0_eq

def box30129_3_gram101 : Tree 12 := .close 19 0xb842425142b8b498b2652194b28465829842425121ba42b886b5ba85b485a285b185b2656582
private theorem box30129_3_gram101_checked : box30129_3_gram101.checkToFrom row30129Orientation.signs (fun _ => false) box30129_3_gram100_left = true :=
  Tree.checkToFrom_close_eq box30129_3_gram101_run (by decide +kernel)

private def box30129_3_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_3_gram100_right.bind (run row30129Orientation.signs 7 0xb15242b8b265658286b5b2856582))).map Grid.toRows)
private def box30129_3_gram102_run0 : Option (Grid 12) := box30129_3_gram102_run0Rows.map Grid.ofRows
private theorem box30129_3_gram102_run0_eq : (box30129_3_gram100_right.bind (run row30129Orientation.signs 7 0xb15242b8b265658286b5b2856582)) = box30129_3_gram102_run0 := by decide +kernel

private theorem box30129_3_gram102_run : box30129_3_gram100_right.bind (run row30129Orientation.signs 7 0xb15242b8b265658286b5b2856582) = box30129_3_gram102_run0 :=
  box30129_3_gram102_run0_eq

private def box30129_3_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_3_gram102_run0 0 0 4 5 (136349961869815) false).map Grid.toRows)
private def box30129_3_gram102_left : Option (Grid 12) := box30129_3_gram102_leftRows.map Grid.ofRows
private theorem box30129_3_gram102_left_eq : splitChild? row30129Orientation.signs box30129_3_gram102_run0 0 0 4 5 (136349961869815) false = box30129_3_gram102_left := by decide +kernel

private def box30129_3_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_3_gram102_run0 0 0 4 5 (136349961869815) true).map Grid.toRows)
private def box30129_3_gram102_right : Option (Grid 12) := box30129_3_gram102_rightRows.map Grid.ofRows
private theorem box30129_3_gram102_right_eq : splitChild? row30129Orientation.signs box30129_3_gram102_run0 0 0 4 5 (136349961869815) true = box30129_3_gram102_right := by decide +kernel

private def box30129_3_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_3_gram102_left.bind (run row30129Orientation.signs 5 0x425142b8b48521944251))).map Grid.toRows)
private def box30129_3_gram103_run0 : Option (Grid 12) := box30129_3_gram103_run0Rows.map Grid.ofRows
private theorem box30129_3_gram103_run0_eq : (box30129_3_gram102_left.bind (run row30129Orientation.signs 5 0x425142b8b48521944251)) = box30129_3_gram103_run0 := by decide +kernel

private theorem box30129_3_gram103_run : box30129_3_gram102_left.bind (run row30129Orientation.signs 5 0x425142b8b48521944251) = box30129_3_gram103_run0 :=
  box30129_3_gram103_run0_eq

def box30129_3_gram103 : Tree 12 := .close 5 0x425142b8b48521944251
private theorem box30129_3_gram103_checked : box30129_3_gram103.checkToFrom row30129Orientation.signs (fun _ => false) box30129_3_gram102_left = true :=
  Tree.checkToFrom_close_eq box30129_3_gram103_run (by decide +kernel)

private def box30129_3_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_3_gram102_right.bind (run row30129Orientation.signs 12 0xb984b4829842425142b8218581a421949154b451a4514251))).map Grid.toRows)
private def box30129_3_gram104_run0 : Option (Grid 12) := box30129_3_gram104_run0Rows.map Grid.ofRows
private theorem box30129_3_gram104_run0_eq : (box30129_3_gram102_right.bind (run row30129Orientation.signs 12 0xb984b4829842425142b8218581a421949154b451a4514251)) = box30129_3_gram104_run0 := by decide +kernel

private theorem box30129_3_gram104_run : box30129_3_gram102_right.bind (run row30129Orientation.signs 12 0xb984b4829842425142b8218581a421949154b451a4514251) = box30129_3_gram104_run0 :=
  box30129_3_gram104_run0_eq

def box30129_3_gram104 : Tree 12 := .close 12 0xb984b4829842425142b8218581a421949154b451a4514251
private theorem box30129_3_gram104_checked : box30129_3_gram104.checkToFrom row30129Orientation.signs (fun _ => false) box30129_3_gram102_right = true :=
  Tree.checkToFrom_close_eq box30129_3_gram104_run (by decide +kernel)

def box30129_3_gram102 : Tree 12 := .split 7 0xb15242b8b265658286b5b2856582 4 5 (136349961869815) box30129_3_gram103 box30129_3_gram104
private theorem box30129_3_gram102_checked : box30129_3_gram102.checkToFrom row30129Orientation.signs (fun _ => false) box30129_3_gram100_right = true :=
  Tree.checkToFrom_split_eq box30129_3_gram102_run box30129_3_gram102_left_eq box30129_3_gram102_right_eq box30129_3_gram103_checked box30129_3_gram104_checked

def box30129_3_gram100 : Tree 12 := .split 10 0x86b5658286b5658286b5658286b5658286b56582 5 8 (-48612783411230) box30129_3_gram101 box30129_3_gram102
private theorem box30129_3_gram100_checked : box30129_3_gram100.checkToFrom row30129Orientation.signs (fun _ => false) box30129_3_gram94_right = true :=
  Tree.checkToFrom_split_eq box30129_3_gram100_run box30129_3_gram100_left_eq box30129_3_gram100_right_eq box30129_3_gram101_checked box30129_3_gram102_checked

def box30129_3_gram94 : Tree 12 := .split 2 0xb1949154 2 8 (-90287821381417) box30129_3_gram95 box30129_3_gram100
private theorem box30129_3_gram94_checked : box30129_3_gram94.checkToFrom row30129Orientation.signs (fun _ => false) box30129_3_gram93_left = true :=
  Tree.checkToFrom_split_eq box30129_3_gram94_run box30129_3_gram94_left_eq box30129_3_gram94_right_eq box30129_3_gram95_checked box30129_3_gram100_checked

private def box30129_3_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_3_gram93_right.bind (run row30129Orientation.signs 5 0x2195b48581a49154a451))).map Grid.toRows)
private def box30129_3_gram105_run0 : Option (Grid 12) := box30129_3_gram105_run0Rows.map Grid.ofRows
private theorem box30129_3_gram105_run0_eq : (box30129_3_gram93_right.bind (run row30129Orientation.signs 5 0x2195b48581a49154a451)) = box30129_3_gram105_run0 := by decide +kernel

private theorem box30129_3_gram105_run : box30129_3_gram93_right.bind (run row30129Orientation.signs 5 0x2195b48581a49154a451) = box30129_3_gram105_run0 :=
  box30129_3_gram105_run0_eq

private def box30129_3_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_3_gram105_run0 0 0 2 8 (-90287821381417) false).map Grid.toRows)
private def box30129_3_gram105_left : Option (Grid 12) := box30129_3_gram105_leftRows.map Grid.ofRows
private theorem box30129_3_gram105_left_eq : splitChild? row30129Orientation.signs box30129_3_gram105_run0 0 0 2 8 (-90287821381417) false = box30129_3_gram105_left := by decide +kernel

private def box30129_3_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_3_gram105_run0 0 0 2 8 (-90287821381417) true).map Grid.toRows)
private def box30129_3_gram105_right : Option (Grid 12) := box30129_3_gram105_rightRows.map Grid.ofRows
private theorem box30129_3_gram105_right_eq : splitChild? row30129Orientation.signs box30129_3_gram105_run0 0 0 2 8 (-90287821381417) true = box30129_3_gram105_right := by decide +kernel

private def box30129_3_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_3_gram105_left.bind (run row30129Orientation.signs 4 0x86b5658286b56582))).map Grid.toRows)
private def box30129_3_gram106_run0 : Option (Grid 12) := box30129_3_gram106_run0Rows.map Grid.ofRows
private theorem box30129_3_gram106_run0_eq : (box30129_3_gram105_left.bind (run row30129Orientation.signs 4 0x86b5658286b56582)) = box30129_3_gram106_run0 := by decide +kernel

private theorem box30129_3_gram106_run : box30129_3_gram105_left.bind (run row30129Orientation.signs 4 0x86b5658286b56582) = box30129_3_gram106_run0 :=
  box30129_3_gram106_run0_eq

private def box30129_3_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_3_gram106_run0 0 0 5 8 (-48612783411230) false).map Grid.toRows)
private def box30129_3_gram106_left : Option (Grid 12) := box30129_3_gram106_leftRows.map Grid.ofRows
private theorem box30129_3_gram106_left_eq : splitChild? row30129Orientation.signs box30129_3_gram106_run0 0 0 5 8 (-48612783411230) false = box30129_3_gram106_left := by decide +kernel

private def box30129_3_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_3_gram106_run0 0 0 5 8 (-48612783411230) true).map Grid.toRows)
private def box30129_3_gram106_right : Option (Grid 12) := box30129_3_gram106_rightRows.map Grid.ofRows
private theorem box30129_3_gram106_right_eq : splitChild? row30129Orientation.signs box30129_3_gram106_run0 0 0 5 8 (-48612783411230) true = box30129_3_gram106_right := by decide +kernel

private def box30129_3_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_3_gram106_left.bind (run row30129Orientation.signs 1 0x8054))).map Grid.toRows)
private def box30129_3_gram107_run0 : Option (Grid 12) := box30129_3_gram107_run0Rows.map Grid.ofRows
private theorem box30129_3_gram107_run0_eq : (box30129_3_gram106_left.bind (run row30129Orientation.signs 1 0x8054)) = box30129_3_gram107_run0 := by decide +kernel

private theorem box30129_3_gram107_run : box30129_3_gram106_left.bind (run row30129Orientation.signs 1 0x8054) = box30129_3_gram107_run0 :=
  box30129_3_gram107_run0_eq

def box30129_3_gram107 : Tree 12 := .close 1 0x8054
private theorem box30129_3_gram107_checked : box30129_3_gram107.checkToFrom row30129Orientation.signs (fun _ => false) box30129_3_gram106_left = true :=
  Tree.checkToFrom_close_eq box30129_3_gram107_run (by decide +kernel)

private def box30129_3_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_3_gram106_right.bind (run row30129Orientation.signs 5 0x865265b886b565828652))).map Grid.toRows)
private def box30129_3_gram108_run0 : Option (Grid 12) := box30129_3_gram108_run0Rows.map Grid.ofRows
private theorem box30129_3_gram108_run0_eq : (box30129_3_gram106_right.bind (run row30129Orientation.signs 5 0x865265b886b565828652)) = box30129_3_gram108_run0 := by decide +kernel

private theorem box30129_3_gram108_run : box30129_3_gram106_right.bind (run row30129Orientation.signs 5 0x865265b886b565828652) = box30129_3_gram108_run0 :=
  box30129_3_gram108_run0_eq

def box30129_3_gram108 : Tree 12 := .close 5 0x865265b886b565828652
private theorem box30129_3_gram108_checked : box30129_3_gram108.checkToFrom row30129Orientation.signs (fun _ => false) box30129_3_gram106_right = true :=
  Tree.checkToFrom_close_eq box30129_3_gram108_run (by decide +kernel)

def box30129_3_gram106 : Tree 12 := .split 4 0x86b5658286b56582 5 8 (-48612783411230) box30129_3_gram107 box30129_3_gram108
private theorem box30129_3_gram106_checked : box30129_3_gram106.checkToFrom row30129Orientation.signs (fun _ => false) box30129_3_gram105_left = true :=
  Tree.checkToFrom_split_eq box30129_3_gram106_run box30129_3_gram106_left_eq box30129_3_gram106_right_eq box30129_3_gram107_checked box30129_3_gram108_checked

private theorem box30129_3_gram109_run : box30129_3_gram105_right.bind (run row30129Orientation.signs 0 0x0) = box30129_3_gram105_right :=
  run_from_zero row30129Orientation.signs 0 box30129_3_gram105_right

private def box30129_3_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_3_gram105_right 0 0 5 8 (-48612783411230) false).map Grid.toRows)
private def box30129_3_gram109_left : Option (Grid 12) := box30129_3_gram109_leftRows.map Grid.ofRows
private theorem box30129_3_gram109_left_eq : splitChild? row30129Orientation.signs box30129_3_gram105_right 0 0 5 8 (-48612783411230) false = box30129_3_gram109_left := by decide +kernel

private def box30129_3_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_3_gram105_right 0 0 5 8 (-48612783411230) true).map Grid.toRows)
private def box30129_3_gram109_right : Option (Grid 12) := box30129_3_gram109_rightRows.map Grid.ofRows
private theorem box30129_3_gram109_right_eq : splitChild? row30129Orientation.signs box30129_3_gram105_right 0 0 5 8 (-48612783411230) true = box30129_3_gram109_right := by decide +kernel

private def box30129_3_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_3_gram109_left.bind (run row30129Orientation.signs 1 0x8054))).map Grid.toRows)
private def box30129_3_gram110_run0 : Option (Grid 12) := box30129_3_gram110_run0Rows.map Grid.ofRows
private theorem box30129_3_gram110_run0_eq : (box30129_3_gram109_left.bind (run row30129Orientation.signs 1 0x8054)) = box30129_3_gram110_run0 := by decide +kernel

private theorem box30129_3_gram110_run : box30129_3_gram109_left.bind (run row30129Orientation.signs 1 0x8054) = box30129_3_gram110_run0 :=
  box30129_3_gram110_run0_eq

def box30129_3_gram110 : Tree 12 := .close 1 0x8054
private theorem box30129_3_gram110_checked : box30129_3_gram110.checkToFrom row30129Orientation.signs (fun _ => false) box30129_3_gram109_left = true :=
  Tree.checkToFrom_close_eq box30129_3_gram110_run (by decide +kernel)

private def box30129_3_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_3_gram109_right.bind (run row30129Orientation.signs 10 0x658264b842b886b5b265658286b5658286b56582))).map Grid.toRows)
private def box30129_3_gram111_run0 : Option (Grid 12) := box30129_3_gram111_run0Rows.map Grid.ofRows
private theorem box30129_3_gram111_run0_eq : (box30129_3_gram109_right.bind (run row30129Orientation.signs 10 0x658264b842b886b5b265658286b5658286b56582)) = box30129_3_gram111_run0 := by decide +kernel

private theorem box30129_3_gram111_run : box30129_3_gram109_right.bind (run row30129Orientation.signs 10 0x658264b842b886b5b265658286b5658286b56582) = box30129_3_gram111_run0 :=
  box30129_3_gram111_run0_eq

private def box30129_3_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_3_gram111_run0 0 0 4 5 (182293738467435) false).map Grid.toRows)
private def box30129_3_gram111_left : Option (Grid 12) := box30129_3_gram111_leftRows.map Grid.ofRows
private theorem box30129_3_gram111_left_eq : splitChild? row30129Orientation.signs box30129_3_gram111_run0 0 0 4 5 (182293738467435) false = box30129_3_gram111_left := by decide +kernel

private def box30129_3_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_3_gram111_run0 0 0 4 5 (182293738467435) true).map Grid.toRows)
private def box30129_3_gram111_right : Option (Grid 12) := box30129_3_gram111_rightRows.map Grid.ofRows
private theorem box30129_3_gram111_right_eq : splitChild? row30129Orientation.signs box30129_3_gram111_run0 0 0 4 5 (182293738467435) true = box30129_3_gram111_right := by decide +kernel

private def box30129_3_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_3_gram111_left.bind (run row30129Orientation.signs 16 0x21b661b5b165b284b1846184b482648264528152615242512185219491544251))).map Grid.toRows)
private def box30129_3_gram112_run0 : Option (Grid 12) := box30129_3_gram112_run0Rows.map Grid.ofRows
private theorem box30129_3_gram112_run0_eq : (box30129_3_gram111_left.bind (run row30129Orientation.signs 16 0x21b661b5b165b284b1846184b482648264528152615242512185219491544251)) = box30129_3_gram112_run0 := by decide +kernel

private theorem box30129_3_gram112_run : box30129_3_gram111_left.bind (run row30129Orientation.signs 16 0x21b661b5b165b284b1846184b482648264528152615242512185219491544251) = box30129_3_gram112_run0 :=
  box30129_3_gram112_run0_eq

def box30129_3_gram112 : Tree 12 := .close 16 0x21b661b5b165b284b1846184b482648264528152615242512185219491544251
private theorem box30129_3_gram112_checked : box30129_3_gram112.checkToFrom row30129Orientation.signs (fun _ => false) box30129_3_gram111_left = true :=
  Tree.checkToFrom_close_eq box30129_3_gram112_run (by decide +kernel)

private def box30129_3_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_3_gram111_right.bind (run row30129Orientation.signs 1 0x8054))).map Grid.toRows)
private def box30129_3_gram113_run0 : Option (Grid 12) := box30129_3_gram113_run0Rows.map Grid.ofRows
private theorem box30129_3_gram113_run0_eq : (box30129_3_gram111_right.bind (run row30129Orientation.signs 1 0x8054)) = box30129_3_gram113_run0 := by decide +kernel

private theorem box30129_3_gram113_run : box30129_3_gram111_right.bind (run row30129Orientation.signs 1 0x8054) = box30129_3_gram113_run0 :=
  box30129_3_gram113_run0_eq

def box30129_3_gram113 : Tree 12 := .close 1 0x8054
private theorem box30129_3_gram113_checked : box30129_3_gram113.checkToFrom row30129Orientation.signs (fun _ => false) box30129_3_gram111_right = true :=
  Tree.checkToFrom_close_eq box30129_3_gram113_run (by decide +kernel)

def box30129_3_gram111 : Tree 12 := .split 10 0x658264b842b886b5b265658286b5658286b56582 4 5 (182293738467435) box30129_3_gram112 box30129_3_gram113
private theorem box30129_3_gram111_checked : box30129_3_gram111.checkToFrom row30129Orientation.signs (fun _ => false) box30129_3_gram109_right = true :=
  Tree.checkToFrom_split_eq box30129_3_gram111_run box30129_3_gram111_left_eq box30129_3_gram111_right_eq box30129_3_gram112_checked box30129_3_gram113_checked

def box30129_3_gram109 : Tree 12 := .split 0 0x0 5 8 (-48612783411230) box30129_3_gram110 box30129_3_gram111
private theorem box30129_3_gram109_checked : box30129_3_gram109.checkToFrom row30129Orientation.signs (fun _ => false) box30129_3_gram105_right = true :=
  Tree.checkToFrom_split_eq box30129_3_gram109_run box30129_3_gram109_left_eq box30129_3_gram109_right_eq box30129_3_gram110_checked box30129_3_gram111_checked

def box30129_3_gram105 : Tree 12 := .split 5 0x2195b48581a49154a451 2 8 (-90287821381417) box30129_3_gram106 box30129_3_gram109
private theorem box30129_3_gram105_checked : box30129_3_gram105.checkToFrom row30129Orientation.signs (fun _ => false) box30129_3_gram93_right = true :=
  Tree.checkToFrom_split_eq box30129_3_gram105_run box30129_3_gram105_left_eq box30129_3_gram105_right_eq box30129_3_gram106_checked box30129_3_gram109_checked

def box30129_3_gram93 : Tree 12 := .split 0 0x0 4 5 (159321850168625) box30129_3_gram94 box30129_3_gram105
private theorem box30129_3_gram93_checked : box30129_3_gram93.checkToFrom row30129Orientation.signs (fun _ => false) box30129_3_gram85_right = true :=
  Tree.checkToFrom_split_eq box30129_3_gram93_run box30129_3_gram93_left_eq box30129_3_gram93_right_eq box30129_3_gram94_checked box30129_3_gram105_checked

def box30129_3_gram85 : Tree 12 := .split 0 0x0 5 8 (-80397301665817) box30129_3_gram86 box30129_3_gram93
private theorem box30129_3_gram85_checked : box30129_3_gram85.checkToFrom row30129Orientation.signs (fun _ => false) box30129_3_gram61_right = true :=
  Tree.checkToFrom_split_eq box30129_3_gram85_run box30129_3_gram85_left_eq box30129_3_gram85_right_eq box30129_3_gram86_checked box30129_3_gram93_checked

def box30129_3_gram61 : Tree 12 := .split 2 0xb4855041 2 8 (-128613756509693) box30129_3_gram62 box30129_3_gram85
theorem box30129_3_gram61_checked : box30129_3_gram61.checkToFrom row30129Orientation.signs (fun _ => false) box30129_3_gram1_right = true :=
  Tree.checkToFrom_split_eq box30129_3_gram61_run box30129_3_gram61_left_eq box30129_3_gram61_right_eq box30129_3_gram62_checked box30129_3_gram85_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
