module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box02.Bounds

/-! # Gram checks for row 30129 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30129_2_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_2_gram1_right.bind (run row30129Orientation.signs 2 0xb4855041))).map Grid.toRows)
private def box30129_2_gram59_run0 : Option (Grid 12) := box30129_2_gram59_run0Rows.map Grid.ofRows
private theorem box30129_2_gram59_run0_eq : (box30129_2_gram1_right.bind (run row30129Orientation.signs 2 0xb4855041)) = box30129_2_gram59_run0 := by decide +kernel

private theorem box30129_2_gram59_run : box30129_2_gram1_right.bind (run row30129Orientation.signs 2 0xb4855041) = box30129_2_gram59_run0 :=
  box30129_2_gram59_run0_eq

private def box30129_2_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_2_gram59_run0 0 0 2 8 (-127553589530170) false).map Grid.toRows)
private def box30129_2_gram59_left : Option (Grid 12) := box30129_2_gram59_leftRows.map Grid.ofRows
private theorem box30129_2_gram59_left_eq : splitChild? row30129Orientation.signs box30129_2_gram59_run0 0 0 2 8 (-127553589530170) false = box30129_2_gram59_left := by decide +kernel

private def box30129_2_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_2_gram59_run0 0 0 2 8 (-127553589530170) true).map Grid.toRows)
private def box30129_2_gram59_right : Option (Grid 12) := box30129_2_gram59_rightRows.map Grid.ofRows
private theorem box30129_2_gram59_right_eq : splitChild? row30129Orientation.signs box30129_2_gram59_run0 0 0 2 8 (-127553589530170) true = box30129_2_gram59_right := by decide +kernel

private theorem box30129_2_gram60_run : box30129_2_gram59_left.bind (run row30129Orientation.signs 0 0x0) = box30129_2_gram59_left :=
  run_from_zero row30129Orientation.signs 0 box30129_2_gram59_left

private def box30129_2_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_2_gram59_left 0 0 5 8 (-79768569778822) false).map Grid.toRows)
private def box30129_2_gram60_left : Option (Grid 12) := box30129_2_gram60_leftRows.map Grid.ofRows
private theorem box30129_2_gram60_left_eq : splitChild? row30129Orientation.signs box30129_2_gram59_left 0 0 5 8 (-79768569778822) false = box30129_2_gram60_left := by decide +kernel

private def box30129_2_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_2_gram59_left 0 0 5 8 (-79768569778822) true).map Grid.toRows)
private def box30129_2_gram60_right : Option (Grid 12) := box30129_2_gram60_rightRows.map Grid.ofRows
private theorem box30129_2_gram60_right_eq : splitChild? row30129Orientation.signs box30129_2_gram59_left 0 0 5 8 (-79768569778822) true = box30129_2_gram60_right := by decide +kernel

private def box30129_2_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_2_gram60_left.bind (run row30129Orientation.signs 1 0xb485))).map Grid.toRows)
private def box30129_2_gram61_run0 : Option (Grid 12) := box30129_2_gram61_run0Rows.map Grid.ofRows
private theorem box30129_2_gram61_run0_eq : (box30129_2_gram60_left.bind (run row30129Orientation.signs 1 0xb485)) = box30129_2_gram61_run0 := by decide +kernel

private theorem box30129_2_gram61_run : box30129_2_gram60_left.bind (run row30129Orientation.signs 1 0xb485) = box30129_2_gram61_run0 :=
  box30129_2_gram61_run0_eq

private def box30129_2_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_2_gram61_run0 0 0 2 8 (-166224890194741) false).map Grid.toRows)
private def box30129_2_gram61_left : Option (Grid 12) := box30129_2_gram61_leftRows.map Grid.ofRows
private theorem box30129_2_gram61_left_eq : splitChild? row30129Orientation.signs box30129_2_gram61_run0 0 0 2 8 (-166224890194741) false = box30129_2_gram61_left := by decide +kernel

private def box30129_2_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_2_gram61_run0 0 0 2 8 (-166224890194741) true).map Grid.toRows)
private def box30129_2_gram61_right : Option (Grid 12) := box30129_2_gram61_rightRows.map Grid.ofRows
private theorem box30129_2_gram61_right_eq : splitChild? row30129Orientation.signs box30129_2_gram61_run0 0 0 2 8 (-166224890194741) true = box30129_2_gram61_right := by decide +kernel

private theorem box30129_2_gram62_run : box30129_2_gram61_left.bind (run row30129Orientation.signs 0 0x0) = box30129_2_gram61_left :=
  run_from_zero row30129Orientation.signs 0 box30129_2_gram61_left

private def box30129_2_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_2_gram61_left 0 0 4 5 (147925280971455) false).map Grid.toRows)
private def box30129_2_gram62_left : Option (Grid 12) := box30129_2_gram62_leftRows.map Grid.ofRows
private theorem box30129_2_gram62_left_eq : splitChild? row30129Orientation.signs box30129_2_gram61_left 0 0 4 5 (147925280971455) false = box30129_2_gram62_left := by decide +kernel

private def box30129_2_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_2_gram61_left 0 0 4 5 (147925280971455) true).map Grid.toRows)
private def box30129_2_gram62_right : Option (Grid 12) := box30129_2_gram62_rightRows.map Grid.ofRows
private theorem box30129_2_gram62_right_eq : splitChild? row30129Orientation.signs box30129_2_gram61_left 0 0 4 5 (147925280971455) true = box30129_2_gram62_right := by decide +kernel

private theorem box30129_2_gram63_run : box30129_2_gram62_left.bind (run row30129Orientation.signs 0 0x0) = box30129_2_gram62_left :=
  run_from_zero row30129Orientation.signs 0 box30129_2_gram62_left

private def box30129_2_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_2_gram62_left 0 0 5 8 (-109520149020720) false).map Grid.toRows)
private def box30129_2_gram63_left : Option (Grid 12) := box30129_2_gram63_leftRows.map Grid.ofRows
private theorem box30129_2_gram63_left_eq : splitChild? row30129Orientation.signs box30129_2_gram62_left 0 0 5 8 (-109520149020720) false = box30129_2_gram63_left := by decide +kernel

private def box30129_2_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_2_gram62_left 0 0 5 8 (-109520149020720) true).map Grid.toRows)
private def box30129_2_gram63_right : Option (Grid 12) := box30129_2_gram63_rightRows.map Grid.ofRows
private theorem box30129_2_gram63_right_eq : splitChild? row30129Orientation.signs box30129_2_gram62_left 0 0 5 8 (-109520149020720) true = box30129_2_gram63_right := by decide +kernel

private def box30129_2_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_2_gram63_left.bind (run row30129Orientation.signs 1 0x8054))).map Grid.toRows)
private def box30129_2_gram64_run0 : Option (Grid 12) := box30129_2_gram64_run0Rows.map Grid.ofRows
private theorem box30129_2_gram64_run0_eq : (box30129_2_gram63_left.bind (run row30129Orientation.signs 1 0x8054)) = box30129_2_gram64_run0 := by decide +kernel

private theorem box30129_2_gram64_run : box30129_2_gram63_left.bind (run row30129Orientation.signs 1 0x8054) = box30129_2_gram64_run0 :=
  box30129_2_gram64_run0_eq

def box30129_2_gram64 : Tree 12 := .close 1 0x8054
private theorem box30129_2_gram64_checked : box30129_2_gram64.checkToFrom row30129Orientation.signs (fun _ => false) box30129_2_gram63_left = true :=
  Tree.checkToFrom_close_eq box30129_2_gram64_run (by decide +kernel)

private def box30129_2_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_2_gram63_right.bind (run row30129Orientation.signs 13 0x65b886b56582865286b56582865286b56582865286b565828652))).map Grid.toRows)
private def box30129_2_gram65_run0 : Option (Grid 12) := box30129_2_gram65_run0Rows.map Grid.ofRows
private theorem box30129_2_gram65_run0_eq : (box30129_2_gram63_right.bind (run row30129Orientation.signs 13 0x65b886b56582865286b56582865286b56582865286b565828652)) = box30129_2_gram65_run0 := by decide +kernel

private theorem box30129_2_gram65_run : box30129_2_gram63_right.bind (run row30129Orientation.signs 13 0x65b886b56582865286b56582865286b56582865286b565828652) = box30129_2_gram65_run0 :=
  box30129_2_gram65_run0_eq

private def box30129_2_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_2_gram65_run0 0 0 2 8 (-185560540527027) false).map Grid.toRows)
private def box30129_2_gram65_left : Option (Grid 12) := box30129_2_gram65_leftRows.map Grid.ofRows
private theorem box30129_2_gram65_left_eq : splitChild? row30129Orientation.signs box30129_2_gram65_run0 0 0 2 8 (-185560540527027) false = box30129_2_gram65_left := by decide +kernel

private def box30129_2_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_2_gram65_run0 0 0 2 8 (-185560540527027) true).map Grid.toRows)
private def box30129_2_gram65_right : Option (Grid 12) := box30129_2_gram65_rightRows.map Grid.ofRows
private theorem box30129_2_gram65_right_eq : splitChild? row30129Orientation.signs box30129_2_gram65_run0 0 0 2 8 (-185560540527027) true = box30129_2_gram65_right := by decide +kernel

private def box30129_2_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_2_gram65_left.bind (run row30129Orientation.signs 2 0x80548562))).map Grid.toRows)
private def box30129_2_gram66_run0 : Option (Grid 12) := box30129_2_gram66_run0Rows.map Grid.ofRows
private theorem box30129_2_gram66_run0_eq : (box30129_2_gram65_left.bind (run row30129Orientation.signs 2 0x80548562)) = box30129_2_gram66_run0 := by decide +kernel

private theorem box30129_2_gram66_run : box30129_2_gram65_left.bind (run row30129Orientation.signs 2 0x80548562) = box30129_2_gram66_run0 :=
  box30129_2_gram66_run0_eq

def box30129_2_gram66 : Tree 12 := .close 2 0x80548562
private theorem box30129_2_gram66_checked : box30129_2_gram66.checkToFrom row30129Orientation.signs (fun _ => false) box30129_2_gram65_left = true :=
  Tree.checkToFrom_close_eq box30129_2_gram66_run (by decide +kernel)

private def box30129_2_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_2_gram65_right.bind (run row30129Orientation.signs 5 0x54b9b58686b565828652))).map Grid.toRows)
private def box30129_2_gram67_run0 : Option (Grid 12) := box30129_2_gram67_run0Rows.map Grid.ofRows
private theorem box30129_2_gram67_run0_eq : (box30129_2_gram65_right.bind (run row30129Orientation.signs 5 0x54b9b58686b565828652)) = box30129_2_gram67_run0 := by decide +kernel

private theorem box30129_2_gram67_run : box30129_2_gram65_right.bind (run row30129Orientation.signs 5 0x54b9b58686b565828652) = box30129_2_gram67_run0 :=
  box30129_2_gram67_run0_eq

def box30129_2_gram67 : Tree 12 := .close 5 0x54b9b58686b565828652
private theorem box30129_2_gram67_checked : box30129_2_gram67.checkToFrom row30129Orientation.signs (fun _ => false) box30129_2_gram65_right = true :=
  Tree.checkToFrom_close_eq box30129_2_gram67_run (by decide +kernel)

def box30129_2_gram65 : Tree 12 := .split 13 0x65b886b56582865286b56582865286b56582865286b565828652 2 8 (-185560540527027) box30129_2_gram66 box30129_2_gram67
private theorem box30129_2_gram65_checked : box30129_2_gram65.checkToFrom row30129Orientation.signs (fun _ => false) box30129_2_gram63_right = true :=
  Tree.checkToFrom_split_eq box30129_2_gram65_run box30129_2_gram65_left_eq box30129_2_gram65_right_eq box30129_2_gram66_checked box30129_2_gram67_checked

def box30129_2_gram63 : Tree 12 := .split 0 0x0 5 8 (-109520149020720) box30129_2_gram64 box30129_2_gram65
private theorem box30129_2_gram63_checked : box30129_2_gram63.checkToFrom row30129Orientation.signs (fun _ => false) box30129_2_gram62_left = true :=
  Tree.checkToFrom_split_eq box30129_2_gram63_run box30129_2_gram63_left_eq box30129_2_gram63_right_eq box30129_2_gram64_checked box30129_2_gram65_checked

private def box30129_2_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_2_gram62_right.bind (run row30129Orientation.signs 1 0x8054))).map Grid.toRows)
private def box30129_2_gram68_run0 : Option (Grid 12) := box30129_2_gram68_run0Rows.map Grid.ofRows
private theorem box30129_2_gram68_run0_eq : (box30129_2_gram62_right.bind (run row30129Orientation.signs 1 0x8054)) = box30129_2_gram68_run0 := by decide +kernel

private theorem box30129_2_gram68_run : box30129_2_gram62_right.bind (run row30129Orientation.signs 1 0x8054) = box30129_2_gram68_run0 :=
  box30129_2_gram68_run0_eq

def box30129_2_gram68 : Tree 12 := .close 1 0x8054
private theorem box30129_2_gram68_checked : box30129_2_gram68.checkToFrom row30129Orientation.signs (fun _ => false) box30129_2_gram62_right = true :=
  Tree.checkToFrom_close_eq box30129_2_gram68_run (by decide +kernel)

def box30129_2_gram62 : Tree 12 := .split 0 0x0 4 5 (147925280971455) box30129_2_gram63 box30129_2_gram68
private theorem box30129_2_gram62_checked : box30129_2_gram62.checkToFrom row30129Orientation.signs (fun _ => false) box30129_2_gram61_left = true :=
  Tree.checkToFrom_split_eq box30129_2_gram62_run box30129_2_gram62_left_eq box30129_2_gram62_right_eq box30129_2_gram63_checked box30129_2_gram68_checked

private theorem box30129_2_gram69_run : box30129_2_gram61_right.bind (run row30129Orientation.signs 0 0x0) = box30129_2_gram61_right :=
  run_from_zero row30129Orientation.signs 0 box30129_2_gram61_right

private def box30129_2_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_2_gram61_right 0 0 4 5 (147925280971455) false).map Grid.toRows)
private def box30129_2_gram69_left : Option (Grid 12) := box30129_2_gram69_leftRows.map Grid.ofRows
private theorem box30129_2_gram69_left_eq : splitChild? row30129Orientation.signs box30129_2_gram61_right 0 0 4 5 (147925280971455) false = box30129_2_gram69_left := by decide +kernel

private def box30129_2_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_2_gram61_right 0 0 4 5 (147925280971455) true).map Grid.toRows)
private def box30129_2_gram69_right : Option (Grid 12) := box30129_2_gram69_rightRows.map Grid.ofRows
private theorem box30129_2_gram69_right_eq : splitChild? row30129Orientation.signs box30129_2_gram61_right 0 0 4 5 (147925280971455) true = box30129_2_gram69_right := by decide +kernel

private def box30129_2_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_2_gram69_left.bind (run row30129Orientation.signs 2 0xb1949154))).map Grid.toRows)
private def box30129_2_gram70_run0 : Option (Grid 12) := box30129_2_gram70_run0Rows.map Grid.ofRows
private theorem box30129_2_gram70_run0_eq : (box30129_2_gram69_left.bind (run row30129Orientation.signs 2 0xb1949154)) = box30129_2_gram70_run0 := by decide +kernel

private theorem box30129_2_gram70_run : box30129_2_gram69_left.bind (run row30129Orientation.signs 2 0xb1949154) = box30129_2_gram70_run0 :=
  box30129_2_gram70_run0_eq

private def box30129_2_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_2_gram70_run0 0 0 5 8 (-109520149020720) false).map Grid.toRows)
private def box30129_2_gram70_left : Option (Grid 12) := box30129_2_gram70_leftRows.map Grid.ofRows
private theorem box30129_2_gram70_left_eq : splitChild? row30129Orientation.signs box30129_2_gram70_run0 0 0 5 8 (-109520149020720) false = box30129_2_gram70_left := by decide +kernel

private def box30129_2_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_2_gram70_run0 0 0 5 8 (-109520149020720) true).map Grid.toRows)
private def box30129_2_gram70_right : Option (Grid 12) := box30129_2_gram70_rightRows.map Grid.ofRows
private theorem box30129_2_gram70_right_eq : splitChild? row30129Orientation.signs box30129_2_gram70_run0 0 0 5 8 (-109520149020720) true = box30129_2_gram70_right := by decide +kernel

private def box30129_2_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_2_gram70_left.bind (run row30129Orientation.signs 1 0x8054))).map Grid.toRows)
private def box30129_2_gram71_run0 : Option (Grid 12) := box30129_2_gram71_run0Rows.map Grid.ofRows
private theorem box30129_2_gram71_run0_eq : (box30129_2_gram70_left.bind (run row30129Orientation.signs 1 0x8054)) = box30129_2_gram71_run0 := by decide +kernel

private theorem box30129_2_gram71_run : box30129_2_gram70_left.bind (run row30129Orientation.signs 1 0x8054) = box30129_2_gram71_run0 :=
  box30129_2_gram71_run0_eq

def box30129_2_gram71 : Tree 12 := .close 1 0x8054
private theorem box30129_2_gram71_checked : box30129_2_gram71.checkToFrom row30129Orientation.signs (fun _ => false) box30129_2_gram70_left = true :=
  Tree.checkToFrom_close_eq box30129_2_gram71_run (by decide +kernel)

private def box30129_2_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_2_gram70_right.bind (run row30129Orientation.signs 32 0x5461645165416450612021ba60b5b265a265b294b0546582b0624062b05260525042a6b140515041406261526142504264b842b886b56485b265b29421546054b1a26582405164b886b5a6856582504242b886b5b265b294a6826582425121ba42b886b5ba85a285b26565828652))).map Grid.toRows)
private def box30129_2_gram72_run0 : Option (Grid 12) := box30129_2_gram72_run0Rows.map Grid.ofRows
private theorem box30129_2_gram72_run0_eq : (box30129_2_gram70_right.bind (run row30129Orientation.signs 32 0x5461645165416450612021ba60b5b265a265b294b0546582b0624062b05260525042a6b140515041406261526142504264b842b886b56485b265b29421546054b1a26582405164b886b5a6856582504242b886b5b265b294a6826582425121ba42b886b5ba85a285b26565828652)) = box30129_2_gram72_run0 := by decide +kernel

private def box30129_2_gram72_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_2_gram72_run0.bind (run row30129Orientation.signs 23 0x5461645165416450612021ba60b5b265a265b294b0546582b0624062b05260525042a6b140515041406261526142))).map Grid.toRows)
private def box30129_2_gram72_run32 : Option (Grid 12) := box30129_2_gram72_run32Rows.map Grid.ofRows
private theorem box30129_2_gram72_run32_eq : (box30129_2_gram72_run0.bind (run row30129Orientation.signs 23 0x5461645165416450612021ba60b5b265a265b294b0546582b0624062b05260525042a6b140515041406261526142)) = box30129_2_gram72_run32 := by decide +kernel

private theorem box30129_2_gram72_run : box30129_2_gram70_right.bind (run row30129Orientation.signs 55 0x5461645165416450612021ba60b5b265a265b294b0546582b0624062b05260525042a6b140515041406261526142504264b842b886b56485b265b29421546054b1a26582405164b886b5a6856582504242b886b5b265b294a6826582425121ba42b886b5ba85a285b26565828652) = box30129_2_gram72_run32 :=
  run_from_eq row30129Orientation.signs 32 23 0x5461645165416450612021ba60b5b265a265b294b0546582b0624062b05260525042a6b140515041406261526142504264b842b886b56485b265b29421546054b1a26582405164b886b5a6856582504242b886b5b265b294a6826582425121ba42b886b5ba85a285b26565828652 box30129_2_gram72_run0_eq (box30129_2_gram72_run32_eq)

def box30129_2_gram72 : Tree 12 := .close 55 0x5461645165416450612021ba60b5b265a265b294b0546582b0624062b05260525042a6b140515041406261526142504264b842b886b56485b265b29421546054b1a26582405164b886b5a6856582504242b886b5b265b294a6826582425121ba42b886b5ba85a285b26565828652
private theorem box30129_2_gram72_checked : box30129_2_gram72.checkToFrom row30129Orientation.signs (fun _ => false) box30129_2_gram70_right = true :=
  Tree.checkToFrom_close_eq box30129_2_gram72_run (by decide +kernel)

def box30129_2_gram70 : Tree 12 := .split 2 0xb1949154 5 8 (-109520149020720) box30129_2_gram71 box30129_2_gram72
private theorem box30129_2_gram70_checked : box30129_2_gram70.checkToFrom row30129Orientation.signs (fun _ => false) box30129_2_gram69_left = true :=
  Tree.checkToFrom_split_eq box30129_2_gram70_run box30129_2_gram70_left_eq box30129_2_gram70_right_eq box30129_2_gram71_checked box30129_2_gram72_checked

private def box30129_2_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_2_gram69_right.bind (run row30129Orientation.signs 1 0x8054))).map Grid.toRows)
private def box30129_2_gram73_run0 : Option (Grid 12) := box30129_2_gram73_run0Rows.map Grid.ofRows
private theorem box30129_2_gram73_run0_eq : (box30129_2_gram69_right.bind (run row30129Orientation.signs 1 0x8054)) = box30129_2_gram73_run0 := by decide +kernel

private theorem box30129_2_gram73_run : box30129_2_gram69_right.bind (run row30129Orientation.signs 1 0x8054) = box30129_2_gram73_run0 :=
  box30129_2_gram73_run0_eq

def box30129_2_gram73 : Tree 12 := .close 1 0x8054
private theorem box30129_2_gram73_checked : box30129_2_gram73.checkToFrom row30129Orientation.signs (fun _ => false) box30129_2_gram69_right = true :=
  Tree.checkToFrom_close_eq box30129_2_gram73_run (by decide +kernel)

def box30129_2_gram69 : Tree 12 := .split 0 0x0 4 5 (147925280971455) box30129_2_gram70 box30129_2_gram73
private theorem box30129_2_gram69_checked : box30129_2_gram69.checkToFrom row30129Orientation.signs (fun _ => false) box30129_2_gram61_right = true :=
  Tree.checkToFrom_split_eq box30129_2_gram69_run box30129_2_gram69_left_eq box30129_2_gram69_right_eq box30129_2_gram70_checked box30129_2_gram73_checked

def box30129_2_gram61 : Tree 12 := .split 1 0xb485 2 8 (-166224890194741) box30129_2_gram62 box30129_2_gram69
private theorem box30129_2_gram61_checked : box30129_2_gram61.checkToFrom row30129Orientation.signs (fun _ => false) box30129_2_gram60_left = true :=
  Tree.checkToFrom_split_eq box30129_2_gram61_run box30129_2_gram61_left_eq box30129_2_gram61_right_eq box30129_2_gram62_checked box30129_2_gram69_checked

private def box30129_2_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_2_gram60_right.bind (run row30129Orientation.signs 1 0x8652))).map Grid.toRows)
private def box30129_2_gram74_run0 : Option (Grid 12) := box30129_2_gram74_run0Rows.map Grid.ofRows
private theorem box30129_2_gram74_run0_eq : (box30129_2_gram60_right.bind (run row30129Orientation.signs 1 0x8652)) = box30129_2_gram74_run0 := by decide +kernel

private theorem box30129_2_gram74_run : box30129_2_gram60_right.bind (run row30129Orientation.signs 1 0x8652) = box30129_2_gram74_run0 :=
  box30129_2_gram74_run0_eq

private def box30129_2_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_2_gram74_run0 0 0 4 5 (158793572483719) false).map Grid.toRows)
private def box30129_2_gram74_left : Option (Grid 12) := box30129_2_gram74_leftRows.map Grid.ofRows
private theorem box30129_2_gram74_left_eq : splitChild? row30129Orientation.signs box30129_2_gram74_run0 0 0 4 5 (158793572483719) false = box30129_2_gram74_left := by decide +kernel

private def box30129_2_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_2_gram74_run0 0 0 4 5 (158793572483719) true).map Grid.toRows)
private def box30129_2_gram74_right : Option (Grid 12) := box30129_2_gram74_rightRows.map Grid.ofRows
private theorem box30129_2_gram74_right_eq : splitChild? row30129Orientation.signs box30129_2_gram74_run0 0 0 4 5 (158793572483719) true = box30129_2_gram74_right := by decide +kernel

private theorem box30129_2_gram75_run : box30129_2_gram74_left.bind (run row30129Orientation.signs 0 0x0) = box30129_2_gram74_left :=
  run_from_zero row30129Orientation.signs 0 box30129_2_gram74_left

private def box30129_2_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_2_gram74_left 0 0 2 8 (-166224890194741) false).map Grid.toRows)
private def box30129_2_gram75_left : Option (Grid 12) := box30129_2_gram75_leftRows.map Grid.ofRows
private theorem box30129_2_gram75_left_eq : splitChild? row30129Orientation.signs box30129_2_gram74_left 0 0 2 8 (-166224890194741) false = box30129_2_gram75_left := by decide +kernel

private def box30129_2_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_2_gram74_left 0 0 2 8 (-166224890194741) true).map Grid.toRows)
private def box30129_2_gram75_right : Option (Grid 12) := box30129_2_gram75_rightRows.map Grid.ofRows
private theorem box30129_2_gram75_right_eq : splitChild? row30129Orientation.signs box30129_2_gram74_left 0 0 2 8 (-166224890194741) true = box30129_2_gram75_right := by decide +kernel

private def box30129_2_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_2_gram75_left.bind (run row30129Orientation.signs 4 0x856265b885628652))).map Grid.toRows)
private def box30129_2_gram76_run0 : Option (Grid 12) := box30129_2_gram76_run0Rows.map Grid.ofRows
private theorem box30129_2_gram76_run0_eq : (box30129_2_gram75_left.bind (run row30129Orientation.signs 4 0x856265b885628652)) = box30129_2_gram76_run0 := by decide +kernel

private theorem box30129_2_gram76_run : box30129_2_gram75_left.bind (run row30129Orientation.signs 4 0x856265b885628652) = box30129_2_gram76_run0 :=
  box30129_2_gram76_run0_eq

def box30129_2_gram76 : Tree 12 := .close 4 0x856265b885628652
private theorem box30129_2_gram76_checked : box30129_2_gram76.checkToFrom row30129Orientation.signs (fun _ => false) box30129_2_gram75_left = true :=
  Tree.checkToFrom_close_eq box30129_2_gram76_run (by decide +kernel)

private def box30129_2_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_2_gram75_right.bind (run row30129Orientation.signs 11 0x865265b886b565828562865286b56582856286b56582))).map Grid.toRows)
private def box30129_2_gram77_run0 : Option (Grid 12) := box30129_2_gram77_run0Rows.map Grid.ofRows
private theorem box30129_2_gram77_run0_eq : (box30129_2_gram75_right.bind (run row30129Orientation.signs 11 0x865265b886b565828562865286b56582856286b56582)) = box30129_2_gram77_run0 := by decide +kernel

private theorem box30129_2_gram77_run : box30129_2_gram75_right.bind (run row30129Orientation.signs 11 0x865265b886b565828562865286b56582856286b56582) = box30129_2_gram77_run0 :=
  box30129_2_gram77_run0_eq

def box30129_2_gram77 : Tree 12 := .close 11 0x865265b886b565828562865286b56582856286b56582
private theorem box30129_2_gram77_checked : box30129_2_gram77.checkToFrom row30129Orientation.signs (fun _ => false) box30129_2_gram75_right = true :=
  Tree.checkToFrom_close_eq box30129_2_gram77_run (by decide +kernel)

def box30129_2_gram75 : Tree 12 := .split 0 0x0 2 8 (-166224890194741) box30129_2_gram76 box30129_2_gram77
private theorem box30129_2_gram75_checked : box30129_2_gram75.checkToFrom row30129Orientation.signs (fun _ => false) box30129_2_gram74_left = true :=
  Tree.checkToFrom_split_eq box30129_2_gram75_run box30129_2_gram75_left_eq box30129_2_gram75_right_eq box30129_2_gram76_checked box30129_2_gram77_checked

private theorem box30129_2_gram78_run : box30129_2_gram74_right.bind (run row30129Orientation.signs 0 0x0) = box30129_2_gram74_right :=
  run_from_zero row30129Orientation.signs 0 box30129_2_gram74_right

private def box30129_2_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_2_gram74_right 0 0 2 8 (-166224890194741) false).map Grid.toRows)
private def box30129_2_gram78_left : Option (Grid 12) := box30129_2_gram78_leftRows.map Grid.ofRows
private theorem box30129_2_gram78_left_eq : splitChild? row30129Orientation.signs box30129_2_gram74_right 0 0 2 8 (-166224890194741) false = box30129_2_gram78_left := by decide +kernel

private def box30129_2_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_2_gram74_right 0 0 2 8 (-166224890194741) true).map Grid.toRows)
private def box30129_2_gram78_right : Option (Grid 12) := box30129_2_gram78_rightRows.map Grid.ofRows
private theorem box30129_2_gram78_right_eq : splitChild? row30129Orientation.signs box30129_2_gram74_right 0 0 2 8 (-166224890194741) true = box30129_2_gram78_right := by decide +kernel

private def box30129_2_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_2_gram78_left.bind (run row30129Orientation.signs 4 0x856265b885628652))).map Grid.toRows)
private def box30129_2_gram79_run0 : Option (Grid 12) := box30129_2_gram79_run0Rows.map Grid.ofRows
private theorem box30129_2_gram79_run0_eq : (box30129_2_gram78_left.bind (run row30129Orientation.signs 4 0x856265b885628652)) = box30129_2_gram79_run0 := by decide +kernel

private theorem box30129_2_gram79_run : box30129_2_gram78_left.bind (run row30129Orientation.signs 4 0x856265b885628652) = box30129_2_gram79_run0 :=
  box30129_2_gram79_run0_eq

def box30129_2_gram79 : Tree 12 := .close 4 0x856265b885628652
private theorem box30129_2_gram79_checked : box30129_2_gram79.checkToFrom row30129Orientation.signs (fun _ => false) box30129_2_gram78_left = true :=
  Tree.checkToFrom_close_eq box30129_2_gram79_run (by decide +kernel)

private def box30129_2_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_2_gram78_right.bind (run row30129Orientation.signs 11 0x865265b886b565828562865286b56582856286b56582))).map Grid.toRows)
private def box30129_2_gram80_run0 : Option (Grid 12) := box30129_2_gram80_run0Rows.map Grid.ofRows
private theorem box30129_2_gram80_run0_eq : (box30129_2_gram78_right.bind (run row30129Orientation.signs 11 0x865265b886b565828562865286b56582856286b56582)) = box30129_2_gram80_run0 := by decide +kernel

private theorem box30129_2_gram80_run : box30129_2_gram78_right.bind (run row30129Orientation.signs 11 0x865265b886b565828562865286b56582856286b56582) = box30129_2_gram80_run0 :=
  box30129_2_gram80_run0_eq

def box30129_2_gram80 : Tree 12 := .close 11 0x865265b886b565828562865286b56582856286b56582
private theorem box30129_2_gram80_checked : box30129_2_gram80.checkToFrom row30129Orientation.signs (fun _ => false) box30129_2_gram78_right = true :=
  Tree.checkToFrom_close_eq box30129_2_gram80_run (by decide +kernel)

def box30129_2_gram78 : Tree 12 := .split 0 0x0 2 8 (-166224890194741) box30129_2_gram79 box30129_2_gram80
private theorem box30129_2_gram78_checked : box30129_2_gram78.checkToFrom row30129Orientation.signs (fun _ => false) box30129_2_gram74_right = true :=
  Tree.checkToFrom_split_eq box30129_2_gram78_run box30129_2_gram78_left_eq box30129_2_gram78_right_eq box30129_2_gram79_checked box30129_2_gram80_checked

def box30129_2_gram74 : Tree 12 := .split 1 0x8652 4 5 (158793572483719) box30129_2_gram75 box30129_2_gram78
private theorem box30129_2_gram74_checked : box30129_2_gram74.checkToFrom row30129Orientation.signs (fun _ => false) box30129_2_gram60_right = true :=
  Tree.checkToFrom_split_eq box30129_2_gram74_run box30129_2_gram74_left_eq box30129_2_gram74_right_eq box30129_2_gram75_checked box30129_2_gram78_checked

def box30129_2_gram60 : Tree 12 := .split 0 0x0 5 8 (-79768569778822) box30129_2_gram61 box30129_2_gram74
private theorem box30129_2_gram60_checked : box30129_2_gram60.checkToFrom row30129Orientation.signs (fun _ => false) box30129_2_gram59_left = true :=
  Tree.checkToFrom_split_eq box30129_2_gram60_run box30129_2_gram60_left_eq box30129_2_gram60_right_eq box30129_2_gram61_checked box30129_2_gram74_checked

private theorem box30129_2_gram81_run : box30129_2_gram59_right.bind (run row30129Orientation.signs 0 0x0) = box30129_2_gram59_right :=
  run_from_zero row30129Orientation.signs 0 box30129_2_gram59_right

private def box30129_2_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_2_gram59_right 0 0 5 8 (-79768569778822) false).map Grid.toRows)
private def box30129_2_gram81_left : Option (Grid 12) := box30129_2_gram81_leftRows.map Grid.ofRows
private theorem box30129_2_gram81_left_eq : splitChild? row30129Orientation.signs box30129_2_gram59_right 0 0 5 8 (-79768569778822) false = box30129_2_gram81_left := by decide +kernel

private def box30129_2_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_2_gram59_right 0 0 5 8 (-79768569778822) true).map Grid.toRows)
private def box30129_2_gram81_right : Option (Grid 12) := box30129_2_gram81_rightRows.map Grid.ofRows
private theorem box30129_2_gram81_right_eq : splitChild? row30129Orientation.signs box30129_2_gram59_right 0 0 5 8 (-79768569778822) true = box30129_2_gram81_right := by decide +kernel

private def box30129_2_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_2_gram81_left.bind (run row30129Orientation.signs 8 0xb2a5a28585ba86b521a5ba85b485a285))).map Grid.toRows)
private def box30129_2_gram82_run0 : Option (Grid 12) := box30129_2_gram82_run0Rows.map Grid.ofRows
private theorem box30129_2_gram82_run0_eq : (box30129_2_gram81_left.bind (run row30129Orientation.signs 8 0xb2a5a28585ba86b521a5ba85b485a285)) = box30129_2_gram82_run0 := by decide +kernel

private theorem box30129_2_gram82_run : box30129_2_gram81_left.bind (run row30129Orientation.signs 8 0xb2a5a28585ba86b521a5ba85b485a285) = box30129_2_gram82_run0 :=
  box30129_2_gram82_run0_eq

private def box30129_2_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_2_gram82_run0 0 0 2 8 (-88882288865599) false).map Grid.toRows)
private def box30129_2_gram82_left : Option (Grid 12) := box30129_2_gram82_leftRows.map Grid.ofRows
private theorem box30129_2_gram82_left_eq : splitChild? row30129Orientation.signs box30129_2_gram82_run0 0 0 2 8 (-88882288865599) false = box30129_2_gram82_left := by decide +kernel

private def box30129_2_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_2_gram82_run0 0 0 2 8 (-88882288865599) true).map Grid.toRows)
private def box30129_2_gram82_right : Option (Grid 12) := box30129_2_gram82_rightRows.map Grid.ofRows
private theorem box30129_2_gram82_right_eq : splitChild? row30129Orientation.signs box30129_2_gram82_run0 0 0 2 8 (-88882288865599) true = box30129_2_gram82_right := by decide +kernel

private def box30129_2_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_2_gram82_left.bind (run row30129Orientation.signs 1 0x42b8))).map Grid.toRows)
private def box30129_2_gram83_run0 : Option (Grid 12) := box30129_2_gram83_run0Rows.map Grid.ofRows
private theorem box30129_2_gram83_run0_eq : (box30129_2_gram82_left.bind (run row30129Orientation.signs 1 0x42b8)) = box30129_2_gram83_run0 := by decide +kernel

private theorem box30129_2_gram83_run : box30129_2_gram82_left.bind (run row30129Orientation.signs 1 0x42b8) = box30129_2_gram83_run0 :=
  box30129_2_gram83_run0_eq

private def box30129_2_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_2_gram83_run0 0 0 4 5 (147925280971455) false).map Grid.toRows)
private def box30129_2_gram83_left : Option (Grid 12) := box30129_2_gram83_leftRows.map Grid.ofRows
private theorem box30129_2_gram83_left_eq : splitChild? row30129Orientation.signs box30129_2_gram83_run0 0 0 4 5 (147925280971455) false = box30129_2_gram83_left := by decide +kernel

private def box30129_2_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_2_gram83_run0 0 0 4 5 (147925280971455) true).map Grid.toRows)
private def box30129_2_gram83_right : Option (Grid 12) := box30129_2_gram83_rightRows.map Grid.ofRows
private theorem box30129_2_gram83_right_eq : splitChild? row30129Orientation.signs box30129_2_gram83_run0 0 0 4 5 (147925280971455) true = box30129_2_gram83_right := by decide +kernel

private def box30129_2_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_2_gram83_left.bind (run row30129Orientation.signs 32 0x621061b560b5b16550b4b1946154b05450b26582b562b462b0624062605286428542654250b16451405164b942b8b498619896b564b581b5b265b194b28486b296826582b482b062b1526152b05260529842854261425042405142b864b5b265b284215486b26582b56285ba64b842b8ba85b265b28486b265b2b56242b8b28450424251b2942194985491544251))).map Grid.toRows)
private def box30129_2_gram84_run0 : Option (Grid 12) := box30129_2_gram84_run0Rows.map Grid.ofRows
private theorem box30129_2_gram84_run0_eq : (box30129_2_gram83_left.bind (run row30129Orientation.signs 32 0x621061b560b5b16550b4b1946154b05450b26582b562b462b0624062605286428542654250b16451405164b942b8b498619896b564b581b5b265b194b28486b296826582b482b062b1526152b05260529842854261425042405142b864b5b265b284215486b26582b56285ba64b842b8ba85b265b28486b265b2b56242b8b28450424251b2942194985491544251)) = box30129_2_gram84_run0 := by decide +kernel

private def box30129_2_gram84_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_2_gram84_run0.bind (run row30129Orientation.signs 32 0x621061b560b5b16550b4b1946154b05450b26582b562b462b0624062605286428542654250b16451405164b942b8b498619896b564b581b5b265b194b28486b296826582b482b062b1526152b052))).map Grid.toRows)
private def box30129_2_gram84_run32 : Option (Grid 12) := box30129_2_gram84_run32Rows.map Grid.ofRows
private theorem box30129_2_gram84_run32_eq : (box30129_2_gram84_run0.bind (run row30129Orientation.signs 32 0x621061b560b5b16550b4b1946154b05450b26582b562b462b0624062605286428542654250b16451405164b942b8b498619896b564b581b5b265b194b28486b296826582b482b062b1526152b052)) = box30129_2_gram84_run32 := by decide +kernel

private def box30129_2_gram84_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_2_gram84_run32.bind (run row30129Orientation.signs 7 0x621061b560b5b16550b4b1946154))).map Grid.toRows)
private def box30129_2_gram84_run64 : Option (Grid 12) := box30129_2_gram84_run64Rows.map Grid.ofRows
private theorem box30129_2_gram84_run64_eq : (box30129_2_gram84_run32.bind (run row30129Orientation.signs 7 0x621061b560b5b16550b4b1946154)) = box30129_2_gram84_run64 := by decide +kernel

private theorem box30129_2_gram84_run : box30129_2_gram83_left.bind (run row30129Orientation.signs 71 0x621061b560b5b16550b4b1946154b05450b26582b562b462b0624062605286428542654250b16451405164b942b8b498619896b564b581b5b265b194b28486b296826582b482b062b1526152b05260529842854261425042405142b864b5b265b284215486b26582b56285ba64b842b8ba85b265b28486b265b2b56242b8b28450424251b2942194985491544251) = box30129_2_gram84_run64 :=
  run_from_eq row30129Orientation.signs 32 39 0x621061b560b5b16550b4b1946154b05450b26582b562b462b0624062605286428542654250b16451405164b942b8b498619896b564b581b5b265b194b28486b296826582b482b062b1526152b05260529842854261425042405142b864b5b265b284215486b26582b56285ba64b842b8ba85b265b28486b265b2b56242b8b28450424251b2942194985491544251 box30129_2_gram84_run0_eq (run_from_eq row30129Orientation.signs 32 7 0x621061b560b5b16550b4b1946154b05450b26582b562b462b0624062605286428542654250b16451405164b942b8b498619896b564b581b5b265b194b28486b296826582b482b062b1526152b052 box30129_2_gram84_run32_eq (box30129_2_gram84_run64_eq))

def box30129_2_gram84 : Tree 12 := .close 71 0x621061b560b5b16550b4b1946154b05450b26582b562b462b0624062605286428542654250b16451405164b942b8b498619896b564b581b5b265b194b28486b296826582b482b062b1526152b05260529842854261425042405142b864b5b265b284215486b26582b56285ba64b842b8ba85b265b28486b265b2b56242b8b28450424251b2942194985491544251
private theorem box30129_2_gram84_checked : box30129_2_gram84.checkToFrom row30129Orientation.signs (fun _ => false) box30129_2_gram83_left = true :=
  Tree.checkToFrom_close_eq box30129_2_gram84_run (by decide +kernel)

private def box30129_2_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_2_gram83_right.bind (run row30129Orientation.signs 1 0x8054))).map Grid.toRows)
private def box30129_2_gram85_run0 : Option (Grid 12) := box30129_2_gram85_run0Rows.map Grid.ofRows
private theorem box30129_2_gram85_run0_eq : (box30129_2_gram83_right.bind (run row30129Orientation.signs 1 0x8054)) = box30129_2_gram85_run0 := by decide +kernel

private theorem box30129_2_gram85_run : box30129_2_gram83_right.bind (run row30129Orientation.signs 1 0x8054) = box30129_2_gram85_run0 :=
  box30129_2_gram85_run0_eq

def box30129_2_gram85 : Tree 12 := .close 1 0x8054
private theorem box30129_2_gram85_checked : box30129_2_gram85.checkToFrom row30129Orientation.signs (fun _ => false) box30129_2_gram83_right = true :=
  Tree.checkToFrom_close_eq box30129_2_gram85_run (by decide +kernel)

def box30129_2_gram83 : Tree 12 := .split 1 0x42b8 4 5 (147925280971455) box30129_2_gram84 box30129_2_gram85
private theorem box30129_2_gram83_checked : box30129_2_gram83.checkToFrom row30129Orientation.signs (fun _ => false) box30129_2_gram82_left = true :=
  Tree.checkToFrom_split_eq box30129_2_gram83_run box30129_2_gram83_left_eq box30129_2_gram83_right_eq box30129_2_gram84_checked box30129_2_gram85_checked

private def box30129_2_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_2_gram82_right.bind (run row30129Orientation.signs 3 0x21a5a2854285))).map Grid.toRows)
private def box30129_2_gram86_run0 : Option (Grid 12) := box30129_2_gram86_run0Rows.map Grid.ofRows
private theorem box30129_2_gram86_run0_eq : (box30129_2_gram82_right.bind (run row30129Orientation.signs 3 0x21a5a2854285)) = box30129_2_gram86_run0 := by decide +kernel

private theorem box30129_2_gram86_run : box30129_2_gram82_right.bind (run row30129Orientation.signs 3 0x21a5a2854285) = box30129_2_gram86_run0 :=
  box30129_2_gram86_run0_eq

private def box30129_2_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_2_gram86_run0 0 0 4 5 (147925280971455) false).map Grid.toRows)
private def box30129_2_gram86_left : Option (Grid 12) := box30129_2_gram86_leftRows.map Grid.ofRows
private theorem box30129_2_gram86_left_eq : splitChild? row30129Orientation.signs box30129_2_gram86_run0 0 0 4 5 (147925280971455) false = box30129_2_gram86_left := by decide +kernel

private def box30129_2_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_2_gram86_run0 0 0 4 5 (147925280971455) true).map Grid.toRows)
private def box30129_2_gram86_right : Option (Grid 12) := box30129_2_gram86_rightRows.map Grid.ofRows
private theorem box30129_2_gram86_right_eq : splitChild? row30129Orientation.signs box30129_2_gram86_run0 0 0 4 5 (147925280971455) true = box30129_2_gram86_right := by decide +kernel

private def box30129_2_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_2_gram86_left.bind (run row30129Orientation.signs 11 0xb9849842425142b882b5b2852194b284915485424251))).map Grid.toRows)
private def box30129_2_gram87_run0 : Option (Grid 12) := box30129_2_gram87_run0Rows.map Grid.ofRows
private theorem box30129_2_gram87_run0_eq : (box30129_2_gram86_left.bind (run row30129Orientation.signs 11 0xb9849842425142b882b5b2852194b284915485424251)) = box30129_2_gram87_run0 := by decide +kernel

private theorem box30129_2_gram87_run : box30129_2_gram86_left.bind (run row30129Orientation.signs 11 0xb9849842425142b882b5b2852194b284915485424251) = box30129_2_gram87_run0 :=
  box30129_2_gram87_run0_eq

def box30129_2_gram87 : Tree 12 := .close 11 0xb9849842425142b882b5b2852194b284915485424251
private theorem box30129_2_gram87_checked : box30129_2_gram87.checkToFrom row30129Orientation.signs (fun _ => false) box30129_2_gram86_left = true :=
  Tree.checkToFrom_close_eq box30129_2_gram87_run (by decide +kernel)

private def box30129_2_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_2_gram86_right.bind (run row30129Orientation.signs 1 0x8054))).map Grid.toRows)
private def box30129_2_gram88_run0 : Option (Grid 12) := box30129_2_gram88_run0Rows.map Grid.ofRows
private theorem box30129_2_gram88_run0_eq : (box30129_2_gram86_right.bind (run row30129Orientation.signs 1 0x8054)) = box30129_2_gram88_run0 := by decide +kernel

private theorem box30129_2_gram88_run : box30129_2_gram86_right.bind (run row30129Orientation.signs 1 0x8054) = box30129_2_gram88_run0 :=
  box30129_2_gram88_run0_eq

def box30129_2_gram88 : Tree 12 := .close 1 0x8054
private theorem box30129_2_gram88_checked : box30129_2_gram88.checkToFrom row30129Orientation.signs (fun _ => false) box30129_2_gram86_right = true :=
  Tree.checkToFrom_close_eq box30129_2_gram88_run (by decide +kernel)

def box30129_2_gram86 : Tree 12 := .split 3 0x21a5a2854285 4 5 (147925280971455) box30129_2_gram87 box30129_2_gram88
private theorem box30129_2_gram86_checked : box30129_2_gram86.checkToFrom row30129Orientation.signs (fun _ => false) box30129_2_gram82_right = true :=
  Tree.checkToFrom_split_eq box30129_2_gram86_run box30129_2_gram86_left_eq box30129_2_gram86_right_eq box30129_2_gram87_checked box30129_2_gram88_checked

def box30129_2_gram82 : Tree 12 := .split 8 0xb2a5a28585ba86b521a5ba85b485a285 2 8 (-88882288865599) box30129_2_gram83 box30129_2_gram86
private theorem box30129_2_gram82_checked : box30129_2_gram82.checkToFrom row30129Orientation.signs (fun _ => false) box30129_2_gram81_left = true :=
  Tree.checkToFrom_split_eq box30129_2_gram82_run box30129_2_gram82_left_eq box30129_2_gram82_right_eq box30129_2_gram83_checked box30129_2_gram86_checked

private theorem box30129_2_gram89_run : box30129_2_gram81_right.bind (run row30129Orientation.signs 0 0x0) = box30129_2_gram81_right :=
  run_from_zero row30129Orientation.signs 0 box30129_2_gram81_right

private def box30129_2_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_2_gram81_right 0 0 4 5 (158793572483719) false).map Grid.toRows)
private def box30129_2_gram89_left : Option (Grid 12) := box30129_2_gram89_leftRows.map Grid.ofRows
private theorem box30129_2_gram89_left_eq : splitChild? row30129Orientation.signs box30129_2_gram81_right 0 0 4 5 (158793572483719) false = box30129_2_gram89_left := by decide +kernel

private def box30129_2_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_2_gram81_right 0 0 4 5 (158793572483719) true).map Grid.toRows)
private def box30129_2_gram89_right : Option (Grid 12) := box30129_2_gram89_rightRows.map Grid.ofRows
private theorem box30129_2_gram89_right_eq : splitChild? row30129Orientation.signs box30129_2_gram81_right 0 0 4 5 (158793572483719) true = box30129_2_gram89_right := by decide +kernel

private def box30129_2_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_2_gram89_left.bind (run row30129Orientation.signs 2 0xb1949154))).map Grid.toRows)
private def box30129_2_gram90_run0 : Option (Grid 12) := box30129_2_gram90_run0Rows.map Grid.ofRows
private theorem box30129_2_gram90_run0_eq : (box30129_2_gram89_left.bind (run row30129Orientation.signs 2 0xb1949154)) = box30129_2_gram90_run0 := by decide +kernel

private theorem box30129_2_gram90_run : box30129_2_gram89_left.bind (run row30129Orientation.signs 2 0xb1949154) = box30129_2_gram90_run0 :=
  box30129_2_gram90_run0_eq

private def box30129_2_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_2_gram90_run0 0 0 2 8 (-88882288865599) false).map Grid.toRows)
private def box30129_2_gram90_left : Option (Grid 12) := box30129_2_gram90_leftRows.map Grid.ofRows
private theorem box30129_2_gram90_left_eq : splitChild? row30129Orientation.signs box30129_2_gram90_run0 0 0 2 8 (-88882288865599) false = box30129_2_gram90_left := by decide +kernel

private def box30129_2_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_2_gram90_run0 0 0 2 8 (-88882288865599) true).map Grid.toRows)
private def box30129_2_gram90_right : Option (Grid 12) := box30129_2_gram90_rightRows.map Grid.ofRows
private theorem box30129_2_gram90_right_eq : splitChild? row30129Orientation.signs box30129_2_gram90_run0 0 0 2 8 (-88882288865599) true = box30129_2_gram90_right := by decide +kernel

private def box30129_2_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_2_gram90_left.bind (run row30129Orientation.signs 5 0x86b5658286b565828652))).map Grid.toRows)
private def box30129_2_gram91_run0 : Option (Grid 12) := box30129_2_gram91_run0Rows.map Grid.ofRows
private theorem box30129_2_gram91_run0_eq : (box30129_2_gram90_left.bind (run row30129Orientation.signs 5 0x86b5658286b565828652)) = box30129_2_gram91_run0 := by decide +kernel

private theorem box30129_2_gram91_run : box30129_2_gram90_left.bind (run row30129Orientation.signs 5 0x86b5658286b565828652) = box30129_2_gram91_run0 :=
  box30129_2_gram91_run0_eq

private def box30129_2_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_2_gram91_run0 0 0 5 8 (-47761049851354) false).map Grid.toRows)
private def box30129_2_gram91_left : Option (Grid 12) := box30129_2_gram91_leftRows.map Grid.ofRows
private theorem box30129_2_gram91_left_eq : splitChild? row30129Orientation.signs box30129_2_gram91_run0 0 0 5 8 (-47761049851354) false = box30129_2_gram91_left := by decide +kernel

private def box30129_2_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_2_gram91_run0 0 0 5 8 (-47761049851354) true).map Grid.toRows)
private def box30129_2_gram91_right : Option (Grid 12) := box30129_2_gram91_rightRows.map Grid.ofRows
private theorem box30129_2_gram91_right_eq : splitChild? row30129Orientation.signs box30129_2_gram91_run0 0 0 5 8 (-47761049851354) true = box30129_2_gram91_right := by decide +kernel

private def box30129_2_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_2_gram91_left.bind (run row30129Orientation.signs 32 0x645254616451654164b8619886b5b482b562964264b842b886b581a4b28496826582a482b562815261529842425142b886b5b2842154425142b8b265b29421946582a452425121ba42b886b5ba85b485a285b185b26598546582))).map Grid.toRows)
private def box30129_2_gram92_run0 : Option (Grid 12) := box30129_2_gram92_run0Rows.map Grid.ofRows
private theorem box30129_2_gram92_run0_eq : (box30129_2_gram91_left.bind (run row30129Orientation.signs 32 0x645254616451654164b8619886b5b482b562964264b842b886b581a4b28496826582a482b562815261529842425142b886b5b2842154425142b8b265b29421946582a452425121ba42b886b5ba85b485a285b185b26598546582)) = box30129_2_gram92_run0 := by decide +kernel

private def box30129_2_gram92_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_2_gram92_run0.bind (run row30129Orientation.signs 13 0x645254616451654164b8619886b5b482b562964264b842b886b5))).map Grid.toRows)
private def box30129_2_gram92_run32 : Option (Grid 12) := box30129_2_gram92_run32Rows.map Grid.ofRows
private theorem box30129_2_gram92_run32_eq : (box30129_2_gram92_run0.bind (run row30129Orientation.signs 13 0x645254616451654164b8619886b5b482b562964264b842b886b5)) = box30129_2_gram92_run32 := by decide +kernel

private theorem box30129_2_gram92_run : box30129_2_gram91_left.bind (run row30129Orientation.signs 45 0x645254616451654164b8619886b5b482b562964264b842b886b581a4b28496826582a482b562815261529842425142b886b5b2842154425142b8b265b29421946582a452425121ba42b886b5ba85b485a285b185b26598546582) = box30129_2_gram92_run32 :=
  run_from_eq row30129Orientation.signs 32 13 0x645254616451654164b8619886b5b482b562964264b842b886b581a4b28496826582a482b562815261529842425142b886b5b2842154425142b8b265b29421946582a452425121ba42b886b5ba85b485a285b185b26598546582 box30129_2_gram92_run0_eq (box30129_2_gram92_run32_eq)

def box30129_2_gram92 : Tree 12 := .close 45 0x645254616451654164b8619886b5b482b562964264b842b886b581a4b28496826582a482b562815261529842425142b886b5b2842154425142b8b265b29421946582a452425121ba42b886b5ba85b485a285b185b26598546582
private theorem box30129_2_gram92_checked : box30129_2_gram92.checkToFrom row30129Orientation.signs (fun _ => false) box30129_2_gram91_left = true :=
  Tree.checkToFrom_close_eq box30129_2_gram92_run (by decide +kernel)

private def box30129_2_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_2_gram91_right.bind (run row30129Orientation.signs 4 0x865265b886b58652))).map Grid.toRows)
private def box30129_2_gram93_run0 : Option (Grid 12) := box30129_2_gram93_run0Rows.map Grid.ofRows
private theorem box30129_2_gram93_run0_eq : (box30129_2_gram91_right.bind (run row30129Orientation.signs 4 0x865265b886b58652)) = box30129_2_gram93_run0 := by decide +kernel

private theorem box30129_2_gram93_run : box30129_2_gram91_right.bind (run row30129Orientation.signs 4 0x865265b886b58652) = box30129_2_gram93_run0 :=
  box30129_2_gram93_run0_eq

def box30129_2_gram93 : Tree 12 := .close 4 0x865265b886b58652
private theorem box30129_2_gram93_checked : box30129_2_gram93.checkToFrom row30129Orientation.signs (fun _ => false) box30129_2_gram91_right = true :=
  Tree.checkToFrom_close_eq box30129_2_gram93_run (by decide +kernel)

def box30129_2_gram91 : Tree 12 := .split 5 0x86b5658286b565828652 5 8 (-47761049851354) box30129_2_gram92 box30129_2_gram93
private theorem box30129_2_gram91_checked : box30129_2_gram91.checkToFrom row30129Orientation.signs (fun _ => false) box30129_2_gram90_left = true :=
  Tree.checkToFrom_split_eq box30129_2_gram91_run box30129_2_gram91_left_eq box30129_2_gram91_right_eq box30129_2_gram92_checked box30129_2_gram93_checked

private def box30129_2_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_2_gram90_right.bind (run row30129Orientation.signs 8 0x86b5658286b5658286b5658286b56582))).map Grid.toRows)
private def box30129_2_gram94_run0 : Option (Grid 12) := box30129_2_gram94_run0Rows.map Grid.ofRows
private theorem box30129_2_gram94_run0_eq : (box30129_2_gram90_right.bind (run row30129Orientation.signs 8 0x86b5658286b5658286b5658286b56582)) = box30129_2_gram94_run0 := by decide +kernel

private theorem box30129_2_gram94_run : box30129_2_gram90_right.bind (run row30129Orientation.signs 8 0x86b5658286b5658286b5658286b56582) = box30129_2_gram94_run0 :=
  box30129_2_gram94_run0_eq

private def box30129_2_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_2_gram94_run0 0 0 5 8 (-47761049851354) false).map Grid.toRows)
private def box30129_2_gram94_left : Option (Grid 12) := box30129_2_gram94_leftRows.map Grid.ofRows
private theorem box30129_2_gram94_left_eq : splitChild? row30129Orientation.signs box30129_2_gram94_run0 0 0 5 8 (-47761049851354) false = box30129_2_gram94_left := by decide +kernel

private def box30129_2_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_2_gram94_run0 0 0 5 8 (-47761049851354) true).map Grid.toRows)
private def box30129_2_gram94_right : Option (Grid 12) := box30129_2_gram94_rightRows.map Grid.ofRows
private theorem box30129_2_gram94_right_eq : splitChild? row30129Orientation.signs box30129_2_gram94_run0 0 0 5 8 (-47761049851354) true = box30129_2_gram94_right := by decide +kernel

private def box30129_2_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_2_gram94_left.bind (run row30129Orientation.signs 18 0xb84242b8b498b265b28465829842425121ba42b886b5ba85b485b285a285b185b2656582))).map Grid.toRows)
private def box30129_2_gram95_run0 : Option (Grid 12) := box30129_2_gram95_run0Rows.map Grid.ofRows
private theorem box30129_2_gram95_run0_eq : (box30129_2_gram94_left.bind (run row30129Orientation.signs 18 0xb84242b8b498b265b28465829842425121ba42b886b5ba85b485b285a285b185b2656582)) = box30129_2_gram95_run0 := by decide +kernel

private theorem box30129_2_gram95_run : box30129_2_gram94_left.bind (run row30129Orientation.signs 18 0xb84242b8b498b265b28465829842425121ba42b886b5ba85b485b285a285b185b2656582) = box30129_2_gram95_run0 :=
  box30129_2_gram95_run0_eq

def box30129_2_gram95 : Tree 12 := .close 18 0xb84242b8b498b265b28465829842425121ba42b886b5ba85b485b285a285b185b2656582
private theorem box30129_2_gram95_checked : box30129_2_gram95.checkToFrom row30129Orientation.signs (fun _ => false) box30129_2_gram94_left = true :=
  Tree.checkToFrom_close_eq box30129_2_gram95_run (by decide +kernel)

private def box30129_2_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_2_gram94_right.bind (run row30129Orientation.signs 8 0xb15242b8b265658286b5b28565828652))).map Grid.toRows)
private def box30129_2_gram96_run0 : Option (Grid 12) := box30129_2_gram96_run0Rows.map Grid.ofRows
private theorem box30129_2_gram96_run0_eq : (box30129_2_gram94_right.bind (run row30129Orientation.signs 8 0xb15242b8b265658286b5b28565828652)) = box30129_2_gram96_run0 := by decide +kernel

private theorem box30129_2_gram96_run : box30129_2_gram94_right.bind (run row30129Orientation.signs 8 0xb15242b8b265658286b5b28565828652) = box30129_2_gram96_run0 :=
  box30129_2_gram96_run0_eq

private def box30129_2_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_2_gram96_run0 0 0 4 5 (135742263295922) false).map Grid.toRows)
private def box30129_2_gram96_left : Option (Grid 12) := box30129_2_gram96_leftRows.map Grid.ofRows
private theorem box30129_2_gram96_left_eq : splitChild? row30129Orientation.signs box30129_2_gram96_run0 0 0 4 5 (135742263295922) false = box30129_2_gram96_left := by decide +kernel

private def box30129_2_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_2_gram96_run0 0 0 4 5 (135742263295922) true).map Grid.toRows)
private def box30129_2_gram96_right : Option (Grid 12) := box30129_2_gram96_rightRows.map Grid.ofRows
private theorem box30129_2_gram96_right_eq : splitChild? row30129Orientation.signs box30129_2_gram96_run0 0 0 4 5 (135742263295922) true = box30129_2_gram96_right := by decide +kernel

private def box30129_2_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_2_gram96_left.bind (run row30129Orientation.signs 5 0x425142b8b48521944251))).map Grid.toRows)
private def box30129_2_gram97_run0 : Option (Grid 12) := box30129_2_gram97_run0Rows.map Grid.ofRows
private theorem box30129_2_gram97_run0_eq : (box30129_2_gram96_left.bind (run row30129Orientation.signs 5 0x425142b8b48521944251)) = box30129_2_gram97_run0 := by decide +kernel

private theorem box30129_2_gram97_run : box30129_2_gram96_left.bind (run row30129Orientation.signs 5 0x425142b8b48521944251) = box30129_2_gram97_run0 :=
  box30129_2_gram97_run0_eq

def box30129_2_gram97 : Tree 12 := .close 5 0x425142b8b48521944251
private theorem box30129_2_gram97_checked : box30129_2_gram97.checkToFrom row30129Orientation.signs (fun _ => false) box30129_2_gram96_left = true :=
  Tree.checkToFrom_close_eq box30129_2_gram97_run (by decide +kernel)

private def box30129_2_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_2_gram96_right.bind (run row30129Orientation.signs 11 0xb284b482425142b8218581a421949154b451a4514251))).map Grid.toRows)
private def box30129_2_gram98_run0 : Option (Grid 12) := box30129_2_gram98_run0Rows.map Grid.ofRows
private theorem box30129_2_gram98_run0_eq : (box30129_2_gram96_right.bind (run row30129Orientation.signs 11 0xb284b482425142b8218581a421949154b451a4514251)) = box30129_2_gram98_run0 := by decide +kernel

private theorem box30129_2_gram98_run : box30129_2_gram96_right.bind (run row30129Orientation.signs 11 0xb284b482425142b8218581a421949154b451a4514251) = box30129_2_gram98_run0 :=
  box30129_2_gram98_run0_eq

def box30129_2_gram98 : Tree 12 := .close 11 0xb284b482425142b8218581a421949154b451a4514251
private theorem box30129_2_gram98_checked : box30129_2_gram98.checkToFrom row30129Orientation.signs (fun _ => false) box30129_2_gram96_right = true :=
  Tree.checkToFrom_close_eq box30129_2_gram98_run (by decide +kernel)

def box30129_2_gram96 : Tree 12 := .split 8 0xb15242b8b265658286b5b28565828652 4 5 (135742263295922) box30129_2_gram97 box30129_2_gram98
private theorem box30129_2_gram96_checked : box30129_2_gram96.checkToFrom row30129Orientation.signs (fun _ => false) box30129_2_gram94_right = true :=
  Tree.checkToFrom_split_eq box30129_2_gram96_run box30129_2_gram96_left_eq box30129_2_gram96_right_eq box30129_2_gram97_checked box30129_2_gram98_checked

def box30129_2_gram94 : Tree 12 := .split 8 0x86b5658286b5658286b5658286b56582 5 8 (-47761049851354) box30129_2_gram95 box30129_2_gram96
private theorem box30129_2_gram94_checked : box30129_2_gram94.checkToFrom row30129Orientation.signs (fun _ => false) box30129_2_gram90_right = true :=
  Tree.checkToFrom_split_eq box30129_2_gram94_run box30129_2_gram94_left_eq box30129_2_gram94_right_eq box30129_2_gram95_checked box30129_2_gram96_checked

def box30129_2_gram90 : Tree 12 := .split 2 0xb1949154 2 8 (-88882288865599) box30129_2_gram91 box30129_2_gram94
private theorem box30129_2_gram90_checked : box30129_2_gram90.checkToFrom row30129Orientation.signs (fun _ => false) box30129_2_gram89_left = true :=
  Tree.checkToFrom_split_eq box30129_2_gram90_run box30129_2_gram90_left_eq box30129_2_gram90_right_eq box30129_2_gram91_checked box30129_2_gram94_checked

private def box30129_2_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_2_gram89_right.bind (run row30129Orientation.signs 5 0x2195b48581a49154a451))).map Grid.toRows)
private def box30129_2_gram99_run0 : Option (Grid 12) := box30129_2_gram99_run0Rows.map Grid.ofRows
private theorem box30129_2_gram99_run0_eq : (box30129_2_gram89_right.bind (run row30129Orientation.signs 5 0x2195b48581a49154a451)) = box30129_2_gram99_run0 := by decide +kernel

private theorem box30129_2_gram99_run : box30129_2_gram89_right.bind (run row30129Orientation.signs 5 0x2195b48581a49154a451) = box30129_2_gram99_run0 :=
  box30129_2_gram99_run0_eq

private def box30129_2_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_2_gram99_run0 0 0 2 8 (-88882288865599) false).map Grid.toRows)
private def box30129_2_gram99_left : Option (Grid 12) := box30129_2_gram99_leftRows.map Grid.ofRows
private theorem box30129_2_gram99_left_eq : splitChild? row30129Orientation.signs box30129_2_gram99_run0 0 0 2 8 (-88882288865599) false = box30129_2_gram99_left := by decide +kernel

private def box30129_2_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_2_gram99_run0 0 0 2 8 (-88882288865599) true).map Grid.toRows)
private def box30129_2_gram99_right : Option (Grid 12) := box30129_2_gram99_rightRows.map Grid.ofRows
private theorem box30129_2_gram99_right_eq : splitChild? row30129Orientation.signs box30129_2_gram99_run0 0 0 2 8 (-88882288865599) true = box30129_2_gram99_right := by decide +kernel

private def box30129_2_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_2_gram99_left.bind (run row30129Orientation.signs 3 0x658286b56582))).map Grid.toRows)
private def box30129_2_gram100_run0 : Option (Grid 12) := box30129_2_gram100_run0Rows.map Grid.ofRows
private theorem box30129_2_gram100_run0_eq : (box30129_2_gram99_left.bind (run row30129Orientation.signs 3 0x658286b56582)) = box30129_2_gram100_run0 := by decide +kernel

private theorem box30129_2_gram100_run : box30129_2_gram99_left.bind (run row30129Orientation.signs 3 0x658286b56582) = box30129_2_gram100_run0 :=
  box30129_2_gram100_run0_eq

private def box30129_2_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_2_gram100_run0 0 0 5 8 (-47761049851354) false).map Grid.toRows)
private def box30129_2_gram100_left : Option (Grid 12) := box30129_2_gram100_leftRows.map Grid.ofRows
private theorem box30129_2_gram100_left_eq : splitChild? row30129Orientation.signs box30129_2_gram100_run0 0 0 5 8 (-47761049851354) false = box30129_2_gram100_left := by decide +kernel

private def box30129_2_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_2_gram100_run0 0 0 5 8 (-47761049851354) true).map Grid.toRows)
private def box30129_2_gram100_right : Option (Grid 12) := box30129_2_gram100_rightRows.map Grid.ofRows
private theorem box30129_2_gram100_right_eq : splitChild? row30129Orientation.signs box30129_2_gram100_run0 0 0 5 8 (-47761049851354) true = box30129_2_gram100_right := by decide +kernel

private def box30129_2_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_2_gram100_left.bind (run row30129Orientation.signs 1 0x8054))).map Grid.toRows)
private def box30129_2_gram101_run0 : Option (Grid 12) := box30129_2_gram101_run0Rows.map Grid.ofRows
private theorem box30129_2_gram101_run0_eq : (box30129_2_gram100_left.bind (run row30129Orientation.signs 1 0x8054)) = box30129_2_gram101_run0 := by decide +kernel

private theorem box30129_2_gram101_run : box30129_2_gram100_left.bind (run row30129Orientation.signs 1 0x8054) = box30129_2_gram101_run0 :=
  box30129_2_gram101_run0_eq

def box30129_2_gram101 : Tree 12 := .close 1 0x8054
private theorem box30129_2_gram101_checked : box30129_2_gram101.checkToFrom row30129Orientation.signs (fun _ => false) box30129_2_gram100_left = true :=
  Tree.checkToFrom_close_eq box30129_2_gram101_run (by decide +kernel)

private def box30129_2_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_2_gram100_right.bind (run row30129Orientation.signs 5 0x865265b886b565828652))).map Grid.toRows)
private def box30129_2_gram102_run0 : Option (Grid 12) := box30129_2_gram102_run0Rows.map Grid.ofRows
private theorem box30129_2_gram102_run0_eq : (box30129_2_gram100_right.bind (run row30129Orientation.signs 5 0x865265b886b565828652)) = box30129_2_gram102_run0 := by decide +kernel

private theorem box30129_2_gram102_run : box30129_2_gram100_right.bind (run row30129Orientation.signs 5 0x865265b886b565828652) = box30129_2_gram102_run0 :=
  box30129_2_gram102_run0_eq

def box30129_2_gram102 : Tree 12 := .close 5 0x865265b886b565828652
private theorem box30129_2_gram102_checked : box30129_2_gram102.checkToFrom row30129Orientation.signs (fun _ => false) box30129_2_gram100_right = true :=
  Tree.checkToFrom_close_eq box30129_2_gram102_run (by decide +kernel)

def box30129_2_gram100 : Tree 12 := .split 3 0x658286b56582 5 8 (-47761049851354) box30129_2_gram101 box30129_2_gram102
private theorem box30129_2_gram100_checked : box30129_2_gram100.checkToFrom row30129Orientation.signs (fun _ => false) box30129_2_gram99_left = true :=
  Tree.checkToFrom_split_eq box30129_2_gram100_run box30129_2_gram100_left_eq box30129_2_gram100_right_eq box30129_2_gram101_checked box30129_2_gram102_checked

private theorem box30129_2_gram103_run : box30129_2_gram99_right.bind (run row30129Orientation.signs 0 0x0) = box30129_2_gram99_right :=
  run_from_zero row30129Orientation.signs 0 box30129_2_gram99_right

private def box30129_2_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_2_gram99_right 0 0 5 8 (-47761049851354) false).map Grid.toRows)
private def box30129_2_gram103_left : Option (Grid 12) := box30129_2_gram103_leftRows.map Grid.ofRows
private theorem box30129_2_gram103_left_eq : splitChild? row30129Orientation.signs box30129_2_gram99_right 0 0 5 8 (-47761049851354) false = box30129_2_gram103_left := by decide +kernel

private def box30129_2_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_2_gram99_right 0 0 5 8 (-47761049851354) true).map Grid.toRows)
private def box30129_2_gram103_right : Option (Grid 12) := box30129_2_gram103_rightRows.map Grid.ofRows
private theorem box30129_2_gram103_right_eq : splitChild? row30129Orientation.signs box30129_2_gram99_right 0 0 5 8 (-47761049851354) true = box30129_2_gram103_right := by decide +kernel

private def box30129_2_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_2_gram103_left.bind (run row30129Orientation.signs 1 0x8054))).map Grid.toRows)
private def box30129_2_gram104_run0 : Option (Grid 12) := box30129_2_gram104_run0Rows.map Grid.ofRows
private theorem box30129_2_gram104_run0_eq : (box30129_2_gram103_left.bind (run row30129Orientation.signs 1 0x8054)) = box30129_2_gram104_run0 := by decide +kernel

private theorem box30129_2_gram104_run : box30129_2_gram103_left.bind (run row30129Orientation.signs 1 0x8054) = box30129_2_gram104_run0 :=
  box30129_2_gram104_run0_eq

def box30129_2_gram104 : Tree 12 := .close 1 0x8054
private theorem box30129_2_gram104_checked : box30129_2_gram104.checkToFrom row30129Orientation.signs (fun _ => false) box30129_2_gram103_left = true :=
  Tree.checkToFrom_close_eq box30129_2_gram104_run (by decide +kernel)

private def box30129_2_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_2_gram103_right.bind (run row30129Orientation.signs 10 0x658264b842b886b5b265658286b5658286b56582))).map Grid.toRows)
private def box30129_2_gram105_run0 : Option (Grid 12) := box30129_2_gram105_run0Rows.map Grid.ofRows
private theorem box30129_2_gram105_run0_eq : (box30129_2_gram103_right.bind (run row30129Orientation.signs 10 0x658264b842b886b5b265658286b5658286b56582)) = box30129_2_gram105_run0 := by decide +kernel

private theorem box30129_2_gram105_run : box30129_2_gram103_right.bind (run row30129Orientation.signs 10 0x658264b842b886b5b265658286b5658286b56582) = box30129_2_gram105_run0 :=
  box30129_2_gram105_run0_eq

private def box30129_2_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_2_gram105_run0 0 0 4 5 (181844881671515) false).map Grid.toRows)
private def box30129_2_gram105_left : Option (Grid 12) := box30129_2_gram105_leftRows.map Grid.ofRows
private theorem box30129_2_gram105_left_eq : splitChild? row30129Orientation.signs box30129_2_gram105_run0 0 0 4 5 (181844881671515) false = box30129_2_gram105_left := by decide +kernel

private def box30129_2_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_2_gram105_run0 0 0 4 5 (181844881671515) true).map Grid.toRows)
private def box30129_2_gram105_right : Option (Grid 12) := box30129_2_gram105_rightRows.map Grid.ofRows
private theorem box30129_2_gram105_right_eq : splitChild? row30129Orientation.signs box30129_2_gram105_run0 0 0 4 5 (181844881671515) true = box30129_2_gram105_right := by decide +kernel

private def box30129_2_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_2_gram105_left.bind (run row30129Orientation.signs 12 0xb165b1846184b48264528152615242512185219491544251))).map Grid.toRows)
private def box30129_2_gram106_run0 : Option (Grid 12) := box30129_2_gram106_run0Rows.map Grid.ofRows
private theorem box30129_2_gram106_run0_eq : (box30129_2_gram105_left.bind (run row30129Orientation.signs 12 0xb165b1846184b48264528152615242512185219491544251)) = box30129_2_gram106_run0 := by decide +kernel

private theorem box30129_2_gram106_run : box30129_2_gram105_left.bind (run row30129Orientation.signs 12 0xb165b1846184b48264528152615242512185219491544251) = box30129_2_gram106_run0 :=
  box30129_2_gram106_run0_eq

def box30129_2_gram106 : Tree 12 := .close 12 0xb165b1846184b48264528152615242512185219491544251
private theorem box30129_2_gram106_checked : box30129_2_gram106.checkToFrom row30129Orientation.signs (fun _ => false) box30129_2_gram105_left = true :=
  Tree.checkToFrom_close_eq box30129_2_gram106_run (by decide +kernel)

private def box30129_2_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_2_gram105_right.bind (run row30129Orientation.signs 1 0x8054))).map Grid.toRows)
private def box30129_2_gram107_run0 : Option (Grid 12) := box30129_2_gram107_run0Rows.map Grid.ofRows
private theorem box30129_2_gram107_run0_eq : (box30129_2_gram105_right.bind (run row30129Orientation.signs 1 0x8054)) = box30129_2_gram107_run0 := by decide +kernel

private theorem box30129_2_gram107_run : box30129_2_gram105_right.bind (run row30129Orientation.signs 1 0x8054) = box30129_2_gram107_run0 :=
  box30129_2_gram107_run0_eq

def box30129_2_gram107 : Tree 12 := .close 1 0x8054
private theorem box30129_2_gram107_checked : box30129_2_gram107.checkToFrom row30129Orientation.signs (fun _ => false) box30129_2_gram105_right = true :=
  Tree.checkToFrom_close_eq box30129_2_gram107_run (by decide +kernel)

def box30129_2_gram105 : Tree 12 := .split 10 0x658264b842b886b5b265658286b5658286b56582 4 5 (181844881671515) box30129_2_gram106 box30129_2_gram107
private theorem box30129_2_gram105_checked : box30129_2_gram105.checkToFrom row30129Orientation.signs (fun _ => false) box30129_2_gram103_right = true :=
  Tree.checkToFrom_split_eq box30129_2_gram105_run box30129_2_gram105_left_eq box30129_2_gram105_right_eq box30129_2_gram106_checked box30129_2_gram107_checked

def box30129_2_gram103 : Tree 12 := .split 0 0x0 5 8 (-47761049851354) box30129_2_gram104 box30129_2_gram105
private theorem box30129_2_gram103_checked : box30129_2_gram103.checkToFrom row30129Orientation.signs (fun _ => false) box30129_2_gram99_right = true :=
  Tree.checkToFrom_split_eq box30129_2_gram103_run box30129_2_gram103_left_eq box30129_2_gram103_right_eq box30129_2_gram104_checked box30129_2_gram105_checked

def box30129_2_gram99 : Tree 12 := .split 5 0x2195b48581a49154a451 2 8 (-88882288865599) box30129_2_gram100 box30129_2_gram103
private theorem box30129_2_gram99_checked : box30129_2_gram99.checkToFrom row30129Orientation.signs (fun _ => false) box30129_2_gram89_right = true :=
  Tree.checkToFrom_split_eq box30129_2_gram99_run box30129_2_gram99_left_eq box30129_2_gram99_right_eq box30129_2_gram100_checked box30129_2_gram103_checked

def box30129_2_gram89 : Tree 12 := .split 0 0x0 4 5 (158793572483719) box30129_2_gram90 box30129_2_gram99
private theorem box30129_2_gram89_checked : box30129_2_gram89.checkToFrom row30129Orientation.signs (fun _ => false) box30129_2_gram81_right = true :=
  Tree.checkToFrom_split_eq box30129_2_gram89_run box30129_2_gram89_left_eq box30129_2_gram89_right_eq box30129_2_gram90_checked box30129_2_gram99_checked

def box30129_2_gram81 : Tree 12 := .split 0 0x0 5 8 (-79768569778822) box30129_2_gram82 box30129_2_gram89
private theorem box30129_2_gram81_checked : box30129_2_gram81.checkToFrom row30129Orientation.signs (fun _ => false) box30129_2_gram59_right = true :=
  Tree.checkToFrom_split_eq box30129_2_gram81_run box30129_2_gram81_left_eq box30129_2_gram81_right_eq box30129_2_gram82_checked box30129_2_gram89_checked

def box30129_2_gram59 : Tree 12 := .split 2 0xb4855041 2 8 (-127553589530170) box30129_2_gram60 box30129_2_gram81
theorem box30129_2_gram59_checked : box30129_2_gram59.checkToFrom row30129Orientation.signs (fun _ => false) box30129_2_gram1_right = true :=
  Tree.checkToFrom_split_eq box30129_2_gram59_run box30129_2_gram59_left_eq box30129_2_gram59_right_eq box30129_2_gram60_checked box30129_2_gram81_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
