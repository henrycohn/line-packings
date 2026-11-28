module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box05.Bounds

/-! # Gram checks for row 30129 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30129_5_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_5_gram1_right.bind (run row30129Orientation.signs 2 0xb4855041))).map Grid.toRows)
private def box30129_5_gram69_run0 : Option (Grid 12) := box30129_5_gram69_run0Rows.map Grid.ofRows
private theorem box30129_5_gram69_run0_eq : (box30129_5_gram1_right.bind (run row30129Orientation.signs 2 0xb4855041)) = box30129_5_gram69_run0 := by decide +kernel

private theorem box30129_5_gram69_run : box30129_5_gram1_right.bind (run row30129Orientation.signs 2 0xb4855041) = box30129_5_gram69_run0 :=
  box30129_5_gram69_run0_eq

private def box30129_5_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_5_gram69_run0 0 0 2 8 (-130775167587075) false).map Grid.toRows)
private def box30129_5_gram69_left : Option (Grid 12) := box30129_5_gram69_leftRows.map Grid.ofRows
private theorem box30129_5_gram69_left_eq : splitChild? row30129Orientation.signs box30129_5_gram69_run0 0 0 2 8 (-130775167587075) false = box30129_5_gram69_left := by decide +kernel

private def box30129_5_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_5_gram69_run0 0 0 2 8 (-130775167587075) true).map Grid.toRows)
private def box30129_5_gram69_right : Option (Grid 12) := box30129_5_gram69_rightRows.map Grid.ofRows
private theorem box30129_5_gram69_right_eq : splitChild? row30129Orientation.signs box30129_5_gram69_run0 0 0 2 8 (-130775167587075) true = box30129_5_gram69_right := by decide +kernel

private theorem box30129_5_gram70_run : box30129_5_gram69_left.bind (run row30129Orientation.signs 0 0x0) = box30129_5_gram69_left :=
  run_from_zero row30129Orientation.signs 0 box30129_5_gram69_left

private def box30129_5_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_5_gram69_left 0 0 5 8 (-81660115695471) false).map Grid.toRows)
private def box30129_5_gram70_left : Option (Grid 12) := box30129_5_gram70_leftRows.map Grid.ofRows
private theorem box30129_5_gram70_left_eq : splitChild? row30129Orientation.signs box30129_5_gram69_left 0 0 5 8 (-81660115695471) false = box30129_5_gram70_left := by decide +kernel

private def box30129_5_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_5_gram69_left 0 0 5 8 (-81660115695471) true).map Grid.toRows)
private def box30129_5_gram70_right : Option (Grid 12) := box30129_5_gram70_rightRows.map Grid.ofRows
private theorem box30129_5_gram70_right_eq : splitChild? row30129Orientation.signs box30129_5_gram69_left 0 0 5 8 (-81660115695471) true = box30129_5_gram70_right := by decide +kernel

private def box30129_5_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_5_gram70_left.bind (run row30129Orientation.signs 1 0xb485))).map Grid.toRows)
private def box30129_5_gram71_run0 : Option (Grid 12) := box30129_5_gram71_run0Rows.map Grid.ofRows
private theorem box30129_5_gram71_run0_eq : (box30129_5_gram70_left.bind (run row30129Orientation.signs 1 0xb485)) = box30129_5_gram71_run0 := by decide +kernel

private theorem box30129_5_gram71_run : box30129_5_gram70_left.bind (run row30129Orientation.signs 1 0xb485) = box30129_5_gram71_run0 :=
  box30129_5_gram71_run0_eq

private def box30129_5_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_5_gram71_run0 0 0 2 8 (-168389833083593) false).map Grid.toRows)
private def box30129_5_gram71_left : Option (Grid 12) := box30129_5_gram71_leftRows.map Grid.ofRows
private theorem box30129_5_gram71_left_eq : splitChild? row30129Orientation.signs box30129_5_gram71_run0 0 0 2 8 (-168389833083593) false = box30129_5_gram71_left := by decide +kernel

private def box30129_5_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_5_gram71_run0 0 0 2 8 (-168389833083593) true).map Grid.toRows)
private def box30129_5_gram71_right : Option (Grid 12) := box30129_5_gram71_rightRows.map Grid.ofRows
private theorem box30129_5_gram71_right_eq : splitChild? row30129Orientation.signs box30129_5_gram71_run0 0 0 2 8 (-168389833083593) true = box30129_5_gram71_right := by decide +kernel

private theorem box30129_5_gram72_run : box30129_5_gram71_left.bind (run row30129Orientation.signs 0 0x0) = box30129_5_gram71_left :=
  run_from_zero row30129Orientation.signs 0 box30129_5_gram71_left

private def box30129_5_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_5_gram71_left 0 0 4 5 (146529804283458) false).map Grid.toRows)
private def box30129_5_gram72_left : Option (Grid 12) := box30129_5_gram72_leftRows.map Grid.ofRows
private theorem box30129_5_gram72_left_eq : splitChild? row30129Orientation.signs box30129_5_gram71_left 0 0 4 5 (146529804283458) false = box30129_5_gram72_left := by decide +kernel

private def box30129_5_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_5_gram71_left 0 0 4 5 (146529804283458) true).map Grid.toRows)
private def box30129_5_gram72_right : Option (Grid 12) := box30129_5_gram72_rightRows.map Grid.ofRows
private theorem box30129_5_gram72_right_eq : splitChild? row30129Orientation.signs box30129_5_gram71_left 0 0 4 5 (146529804283458) true = box30129_5_gram72_right := by decide +kernel

private theorem box30129_5_gram73_run : box30129_5_gram72_left.bind (run row30129Orientation.signs 0 0x0) = box30129_5_gram72_left :=
  run_from_zero row30129Orientation.signs 0 box30129_5_gram72_left

private def box30129_5_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_5_gram72_left 0 0 5 8 (-110340373392100) false).map Grid.toRows)
private def box30129_5_gram73_left : Option (Grid 12) := box30129_5_gram73_leftRows.map Grid.ofRows
private theorem box30129_5_gram73_left_eq : splitChild? row30129Orientation.signs box30129_5_gram72_left 0 0 5 8 (-110340373392100) false = box30129_5_gram73_left := by decide +kernel

private def box30129_5_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_5_gram72_left 0 0 5 8 (-110340373392100) true).map Grid.toRows)
private def box30129_5_gram73_right : Option (Grid 12) := box30129_5_gram73_rightRows.map Grid.ofRows
private theorem box30129_5_gram73_right_eq : splitChild? row30129Orientation.signs box30129_5_gram72_left 0 0 5 8 (-110340373392100) true = box30129_5_gram73_right := by decide +kernel

private def box30129_5_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_5_gram73_left.bind (run row30129Orientation.signs 1 0x8054))).map Grid.toRows)
private def box30129_5_gram74_run0 : Option (Grid 12) := box30129_5_gram74_run0Rows.map Grid.ofRows
private theorem box30129_5_gram74_run0_eq : (box30129_5_gram73_left.bind (run row30129Orientation.signs 1 0x8054)) = box30129_5_gram74_run0 := by decide +kernel

private theorem box30129_5_gram74_run : box30129_5_gram73_left.bind (run row30129Orientation.signs 1 0x8054) = box30129_5_gram74_run0 :=
  box30129_5_gram74_run0_eq

def box30129_5_gram74 : Tree 12 := .close 1 0x8054
private theorem box30129_5_gram74_checked : box30129_5_gram74.checkToFrom row30129Orientation.signs (fun _ => false) box30129_5_gram73_left = true :=
  Tree.checkToFrom_close_eq box30129_5_gram74_run (by decide +kernel)

private def box30129_5_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_5_gram73_right.bind (run row30129Orientation.signs 11 0x86b56582865286b56582865286b5658286b565828652))).map Grid.toRows)
private def box30129_5_gram75_run0 : Option (Grid 12) := box30129_5_gram75_run0Rows.map Grid.ofRows
private theorem box30129_5_gram75_run0_eq : (box30129_5_gram73_right.bind (run row30129Orientation.signs 11 0x86b56582865286b56582865286b5658286b565828652)) = box30129_5_gram75_run0 := by decide +kernel

private theorem box30129_5_gram75_run : box30129_5_gram73_right.bind (run row30129Orientation.signs 11 0x86b56582865286b56582865286b5658286b565828652) = box30129_5_gram75_run0 :=
  box30129_5_gram75_run0_eq

private def box30129_5_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_5_gram75_run0 0 0 2 8 (-187197165831852) false).map Grid.toRows)
private def box30129_5_gram75_left : Option (Grid 12) := box30129_5_gram75_leftRows.map Grid.ofRows
private theorem box30129_5_gram75_left_eq : splitChild? row30129Orientation.signs box30129_5_gram75_run0 0 0 2 8 (-187197165831852) false = box30129_5_gram75_left := by decide +kernel

private def box30129_5_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_5_gram75_run0 0 0 2 8 (-187197165831852) true).map Grid.toRows)
private def box30129_5_gram75_right : Option (Grid 12) := box30129_5_gram75_rightRows.map Grid.ofRows
private theorem box30129_5_gram75_right_eq : splitChild? row30129Orientation.signs box30129_5_gram75_run0 0 0 2 8 (-187197165831852) true = box30129_5_gram75_right := by decide +kernel

private def box30129_5_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_5_gram75_left.bind (run row30129Orientation.signs 5 0x865265b886b565828652))).map Grid.toRows)
private def box30129_5_gram76_run0 : Option (Grid 12) := box30129_5_gram76_run0Rows.map Grid.ofRows
private theorem box30129_5_gram76_run0_eq : (box30129_5_gram75_left.bind (run row30129Orientation.signs 5 0x865265b886b565828652)) = box30129_5_gram76_run0 := by decide +kernel

private theorem box30129_5_gram76_run : box30129_5_gram75_left.bind (run row30129Orientation.signs 5 0x865265b886b565828652) = box30129_5_gram76_run0 :=
  box30129_5_gram76_run0_eq

def box30129_5_gram76 : Tree 12 := .close 5 0x865265b886b565828652
private theorem box30129_5_gram76_checked : box30129_5_gram76.checkToFrom row30129Orientation.signs (fun _ => false) box30129_5_gram75_left = true :=
  Tree.checkToFrom_close_eq box30129_5_gram76_run (by decide +kernel)

private def box30129_5_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_5_gram75_right.bind (run row30129Orientation.signs 11 0x82b5b2658265658465828562865264b886b565828652))).map Grid.toRows)
private def box30129_5_gram77_run0 : Option (Grid 12) := box30129_5_gram77_run0Rows.map Grid.ofRows
private theorem box30129_5_gram77_run0_eq : (box30129_5_gram75_right.bind (run row30129Orientation.signs 11 0x82b5b2658265658465828562865264b886b565828652)) = box30129_5_gram77_run0 := by decide +kernel

private theorem box30129_5_gram77_run : box30129_5_gram75_right.bind (run row30129Orientation.signs 11 0x82b5b2658265658465828562865264b886b565828652) = box30129_5_gram77_run0 :=
  box30129_5_gram77_run0_eq

def box30129_5_gram77 : Tree 12 := .close 11 0x82b5b2658265658465828562865264b886b565828652
private theorem box30129_5_gram77_checked : box30129_5_gram77.checkToFrom row30129Orientation.signs (fun _ => false) box30129_5_gram75_right = true :=
  Tree.checkToFrom_close_eq box30129_5_gram77_run (by decide +kernel)

def box30129_5_gram75 : Tree 12 := .split 11 0x86b56582865286b56582865286b5658286b565828652 2 8 (-187197165831852) box30129_5_gram76 box30129_5_gram77
private theorem box30129_5_gram75_checked : box30129_5_gram75.checkToFrom row30129Orientation.signs (fun _ => false) box30129_5_gram73_right = true :=
  Tree.checkToFrom_split_eq box30129_5_gram75_run box30129_5_gram75_left_eq box30129_5_gram75_right_eq box30129_5_gram76_checked box30129_5_gram77_checked

def box30129_5_gram73 : Tree 12 := .split 0 0x0 5 8 (-110340373392100) box30129_5_gram74 box30129_5_gram75
private theorem box30129_5_gram73_checked : box30129_5_gram73.checkToFrom row30129Orientation.signs (fun _ => false) box30129_5_gram72_left = true :=
  Tree.checkToFrom_split_eq box30129_5_gram73_run box30129_5_gram73_left_eq box30129_5_gram73_right_eq box30129_5_gram74_checked box30129_5_gram75_checked

private def box30129_5_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_5_gram72_right.bind (run row30129Orientation.signs 1 0x8054))).map Grid.toRows)
private def box30129_5_gram78_run0 : Option (Grid 12) := box30129_5_gram78_run0Rows.map Grid.ofRows
private theorem box30129_5_gram78_run0_eq : (box30129_5_gram72_right.bind (run row30129Orientation.signs 1 0x8054)) = box30129_5_gram78_run0 := by decide +kernel

private theorem box30129_5_gram78_run : box30129_5_gram72_right.bind (run row30129Orientation.signs 1 0x8054) = box30129_5_gram78_run0 :=
  box30129_5_gram78_run0_eq

def box30129_5_gram78 : Tree 12 := .close 1 0x8054
private theorem box30129_5_gram78_checked : box30129_5_gram78.checkToFrom row30129Orientation.signs (fun _ => false) box30129_5_gram72_right = true :=
  Tree.checkToFrom_close_eq box30129_5_gram78_run (by decide +kernel)

def box30129_5_gram72 : Tree 12 := .split 0 0x0 4 5 (146529804283458) box30129_5_gram73 box30129_5_gram78
private theorem box30129_5_gram72_checked : box30129_5_gram72.checkToFrom row30129Orientation.signs (fun _ => false) box30129_5_gram71_left = true :=
  Tree.checkToFrom_split_eq box30129_5_gram72_run box30129_5_gram72_left_eq box30129_5_gram72_right_eq box30129_5_gram73_checked box30129_5_gram78_checked

private theorem box30129_5_gram79_run : box30129_5_gram71_right.bind (run row30129Orientation.signs 0 0x0) = box30129_5_gram71_right :=
  run_from_zero row30129Orientation.signs 0 box30129_5_gram71_right

private def box30129_5_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_5_gram71_right 0 0 4 5 (146529804283458) false).map Grid.toRows)
private def box30129_5_gram79_left : Option (Grid 12) := box30129_5_gram79_leftRows.map Grid.ofRows
private theorem box30129_5_gram79_left_eq : splitChild? row30129Orientation.signs box30129_5_gram71_right 0 0 4 5 (146529804283458) false = box30129_5_gram79_left := by decide +kernel

private def box30129_5_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_5_gram71_right 0 0 4 5 (146529804283458) true).map Grid.toRows)
private def box30129_5_gram79_right : Option (Grid 12) := box30129_5_gram79_rightRows.map Grid.ofRows
private theorem box30129_5_gram79_right_eq : splitChild? row30129Orientation.signs box30129_5_gram71_right 0 0 4 5 (146529804283458) true = box30129_5_gram79_right := by decide +kernel

private def box30129_5_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_5_gram79_left.bind (run row30129Orientation.signs 2 0xb1949154))).map Grid.toRows)
private def box30129_5_gram80_run0 : Option (Grid 12) := box30129_5_gram80_run0Rows.map Grid.ofRows
private theorem box30129_5_gram80_run0_eq : (box30129_5_gram79_left.bind (run row30129Orientation.signs 2 0xb1949154)) = box30129_5_gram80_run0 := by decide +kernel

private theorem box30129_5_gram80_run : box30129_5_gram79_left.bind (run row30129Orientation.signs 2 0xb1949154) = box30129_5_gram80_run0 :=
  box30129_5_gram80_run0_eq

private def box30129_5_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_5_gram80_run0 0 0 5 8 (-110340373392100) false).map Grid.toRows)
private def box30129_5_gram80_left : Option (Grid 12) := box30129_5_gram80_leftRows.map Grid.ofRows
private theorem box30129_5_gram80_left_eq : splitChild? row30129Orientation.signs box30129_5_gram80_run0 0 0 5 8 (-110340373392100) false = box30129_5_gram80_left := by decide +kernel

private def box30129_5_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_5_gram80_run0 0 0 5 8 (-110340373392100) true).map Grid.toRows)
private def box30129_5_gram80_right : Option (Grid 12) := box30129_5_gram80_rightRows.map Grid.ofRows
private theorem box30129_5_gram80_right_eq : splitChild? row30129Orientation.signs box30129_5_gram80_run0 0 0 5 8 (-110340373392100) true = box30129_5_gram80_right := by decide +kernel

private def box30129_5_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_5_gram80_left.bind (run row30129Orientation.signs 1 0x8054))).map Grid.toRows)
private def box30129_5_gram81_run0 : Option (Grid 12) := box30129_5_gram81_run0Rows.map Grid.ofRows
private theorem box30129_5_gram81_run0_eq : (box30129_5_gram80_left.bind (run row30129Orientation.signs 1 0x8054)) = box30129_5_gram81_run0 := by decide +kernel

private theorem box30129_5_gram81_run : box30129_5_gram80_left.bind (run row30129Orientation.signs 1 0x8054) = box30129_5_gram81_run0 :=
  box30129_5_gram81_run0_eq

def box30129_5_gram81 : Tree 12 := .close 1 0x8054
private theorem box30129_5_gram81_checked : box30129_5_gram81.checkToFrom row30129Orientation.signs (fun _ => false) box30129_5_gram80_left = true :=
  Tree.checkToFrom_close_eq box30129_5_gram81_run (by decide +kernel)

private def box30129_5_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_5_gram80_right.bind (run row30129Orientation.signs 32 0x86b5615265826142504242b886b5a685b265b29421546582a64264b842b886b56485b265b294658242b886b56582425121baa6b586b581b5ba85a485a285b185b26565828652))).map Grid.toRows)
private def box30129_5_gram82_run0 : Option (Grid 12) := box30129_5_gram82_run0Rows.map Grid.ofRows
private theorem box30129_5_gram82_run0_eq : (box30129_5_gram80_right.bind (run row30129Orientation.signs 32 0x86b5615265826142504242b886b5a685b265b29421546582a64264b842b886b56485b265b294658242b886b56582425121baa6b586b581b5ba85a485a285b185b26565828652)) = box30129_5_gram82_run0 := by decide +kernel

private def box30129_5_gram82_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_5_gram82_run0.bind (run row30129Orientation.signs 3 0x86b561526582))).map Grid.toRows)
private def box30129_5_gram82_run32 : Option (Grid 12) := box30129_5_gram82_run32Rows.map Grid.ofRows
private theorem box30129_5_gram82_run32_eq : (box30129_5_gram82_run0.bind (run row30129Orientation.signs 3 0x86b561526582)) = box30129_5_gram82_run32 := by decide +kernel

private theorem box30129_5_gram82_run : box30129_5_gram80_right.bind (run row30129Orientation.signs 35 0x86b5615265826142504242b886b5a685b265b29421546582a64264b842b886b56485b265b294658242b886b56582425121baa6b586b581b5ba85a485a285b185b26565828652) = box30129_5_gram82_run32 :=
  run_from_eq row30129Orientation.signs 32 3 0x86b5615265826142504242b886b5a685b265b29421546582a64264b842b886b56485b265b294658242b886b56582425121baa6b586b581b5ba85a485a285b185b26565828652 box30129_5_gram82_run0_eq (box30129_5_gram82_run32_eq)

private def box30129_5_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_5_gram82_run32 0 0 2 8 (-149582500335334) false).map Grid.toRows)
private def box30129_5_gram82_left : Option (Grid 12) := box30129_5_gram82_leftRows.map Grid.ofRows
private theorem box30129_5_gram82_left_eq : splitChild? row30129Orientation.signs box30129_5_gram82_run32 0 0 2 8 (-149582500335334) false = box30129_5_gram82_left := by decide +kernel

private def box30129_5_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_5_gram82_run32 0 0 2 8 (-149582500335334) true).map Grid.toRows)
private def box30129_5_gram82_right : Option (Grid 12) := box30129_5_gram82_rightRows.map Grid.ofRows
private theorem box30129_5_gram82_right_eq : splitChild? row30129Orientation.signs box30129_5_gram82_run32 0 0 2 8 (-149582500335334) true = box30129_5_gram82_right := by decide +kernel

private def box30129_5_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_5_gram82_left.bind (run row30129Orientation.signs 21 0x81b661b5b16561a4b1a26582a452614221baa6b864b842b886b56485a285b265a265b29465828652a6b1))).map Grid.toRows)
private def box30129_5_gram83_run0 : Option (Grid 12) := box30129_5_gram83_run0Rows.map Grid.ofRows
private theorem box30129_5_gram83_run0_eq : (box30129_5_gram82_left.bind (run row30129Orientation.signs 21 0x81b661b5b16561a4b1a26582a452614221baa6b864b842b886b56485a285b265a265b29465828652a6b1)) = box30129_5_gram83_run0 := by decide +kernel

private theorem box30129_5_gram83_run : box30129_5_gram82_left.bind (run row30129Orientation.signs 21 0x81b661b5b16561a4b1a26582a452614221baa6b864b842b886b56485a285b265a265b29465828652a6b1) = box30129_5_gram83_run0 :=
  box30129_5_gram83_run0_eq

def box30129_5_gram83 : Tree 12 := .close 21 0x81b661b5b16561a4b1a26582a452614221baa6b864b842b886b56485a285b265a265b29465828652a6b1
private theorem box30129_5_gram83_checked : box30129_5_gram83.checkToFrom row30129Orientation.signs (fun _ => false) box30129_5_gram82_left = true :=
  Tree.checkToFrom_close_eq box30129_5_gram83_run (by decide +kernel)

private def box30129_5_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_5_gram82_right.bind (run row30129Orientation.signs 15 0x65416420612021546054658240626052504264b842b886b5b26565824051))).map Grid.toRows)
private def box30129_5_gram84_run0 : Option (Grid 12) := box30129_5_gram84_run0Rows.map Grid.ofRows
private theorem box30129_5_gram84_run0_eq : (box30129_5_gram82_right.bind (run row30129Orientation.signs 15 0x65416420612021546054658240626052504264b842b886b5b26565824051)) = box30129_5_gram84_run0 := by decide +kernel

private theorem box30129_5_gram84_run : box30129_5_gram82_right.bind (run row30129Orientation.signs 15 0x65416420612021546054658240626052504264b842b886b5b26565824051) = box30129_5_gram84_run0 :=
  box30129_5_gram84_run0_eq

def box30129_5_gram84 : Tree 12 := .close 15 0x65416420612021546054658240626052504264b842b886b5b26565824051
private theorem box30129_5_gram84_checked : box30129_5_gram84.checkToFrom row30129Orientation.signs (fun _ => false) box30129_5_gram82_right = true :=
  Tree.checkToFrom_close_eq box30129_5_gram84_run (by decide +kernel)

def box30129_5_gram82 : Tree 12 := .split 35 0x86b5615265826142504242b886b5a685b265b29421546582a64264b842b886b56485b265b294658242b886b56582425121baa6b586b581b5ba85a485a285b185b26565828652 2 8 (-149582500335334) box30129_5_gram83 box30129_5_gram84
private theorem box30129_5_gram82_checked : box30129_5_gram82.checkToFrom row30129Orientation.signs (fun _ => false) box30129_5_gram80_right = true :=
  Tree.checkToFrom_split_eq box30129_5_gram82_run box30129_5_gram82_left_eq box30129_5_gram82_right_eq box30129_5_gram83_checked box30129_5_gram84_checked

def box30129_5_gram80 : Tree 12 := .split 2 0xb1949154 5 8 (-110340373392100) box30129_5_gram81 box30129_5_gram82
private theorem box30129_5_gram80_checked : box30129_5_gram80.checkToFrom row30129Orientation.signs (fun _ => false) box30129_5_gram79_left = true :=
  Tree.checkToFrom_split_eq box30129_5_gram80_run box30129_5_gram80_left_eq box30129_5_gram80_right_eq box30129_5_gram81_checked box30129_5_gram82_checked

private def box30129_5_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_5_gram79_right.bind (run row30129Orientation.signs 1 0x8054))).map Grid.toRows)
private def box30129_5_gram85_run0 : Option (Grid 12) := box30129_5_gram85_run0Rows.map Grid.ofRows
private theorem box30129_5_gram85_run0_eq : (box30129_5_gram79_right.bind (run row30129Orientation.signs 1 0x8054)) = box30129_5_gram85_run0 := by decide +kernel

private theorem box30129_5_gram85_run : box30129_5_gram79_right.bind (run row30129Orientation.signs 1 0x8054) = box30129_5_gram85_run0 :=
  box30129_5_gram85_run0_eq

def box30129_5_gram85 : Tree 12 := .close 1 0x8054
private theorem box30129_5_gram85_checked : box30129_5_gram85.checkToFrom row30129Orientation.signs (fun _ => false) box30129_5_gram79_right = true :=
  Tree.checkToFrom_close_eq box30129_5_gram85_run (by decide +kernel)

def box30129_5_gram79 : Tree 12 := .split 0 0x0 4 5 (146529804283458) box30129_5_gram80 box30129_5_gram85
private theorem box30129_5_gram79_checked : box30129_5_gram79.checkToFrom row30129Orientation.signs (fun _ => false) box30129_5_gram71_right = true :=
  Tree.checkToFrom_split_eq box30129_5_gram79_run box30129_5_gram79_left_eq box30129_5_gram79_right_eq box30129_5_gram80_checked box30129_5_gram85_checked

def box30129_5_gram71 : Tree 12 := .split 1 0xb485 2 8 (-168389833083593) box30129_5_gram72 box30129_5_gram79
private theorem box30129_5_gram71_checked : box30129_5_gram71.checkToFrom row30129Orientation.signs (fun _ => false) box30129_5_gram70_left = true :=
  Tree.checkToFrom_split_eq box30129_5_gram71_run box30129_5_gram71_left_eq box30129_5_gram71_right_eq box30129_5_gram72_checked box30129_5_gram79_checked

private def box30129_5_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_5_gram70_right.bind (run row30129Orientation.signs 1 0x8652))).map Grid.toRows)
private def box30129_5_gram86_run0 : Option (Grid 12) := box30129_5_gram86_run0Rows.map Grid.ofRows
private theorem box30129_5_gram86_run0_eq : (box30129_5_gram70_right.bind (run row30129Orientation.signs 1 0x8652)) = box30129_5_gram86_run0 := by decide +kernel

private theorem box30129_5_gram86_run : box30129_5_gram70_right.bind (run row30129Orientation.signs 1 0x8652) = box30129_5_gram86_run0 :=
  box30129_5_gram86_run0_eq

private def box30129_5_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_5_gram86_run0 0 0 4 5 (160380393783412) false).map Grid.toRows)
private def box30129_5_gram86_left : Option (Grid 12) := box30129_5_gram86_leftRows.map Grid.ofRows
private theorem box30129_5_gram86_left_eq : splitChild? row30129Orientation.signs box30129_5_gram86_run0 0 0 4 5 (160380393783412) false = box30129_5_gram86_left := by decide +kernel

private def box30129_5_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_5_gram86_run0 0 0 4 5 (160380393783412) true).map Grid.toRows)
private def box30129_5_gram86_right : Option (Grid 12) := box30129_5_gram86_rightRows.map Grid.ofRows
private theorem box30129_5_gram86_right_eq : splitChild? row30129Orientation.signs box30129_5_gram86_run0 0 0 4 5 (160380393783412) true = box30129_5_gram86_right := by decide +kernel

private theorem box30129_5_gram87_run : box30129_5_gram86_left.bind (run row30129Orientation.signs 0 0x0) = box30129_5_gram86_left :=
  run_from_zero row30129Orientation.signs 0 box30129_5_gram86_left

private def box30129_5_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_5_gram86_left 0 0 2 8 (-168389833083593) false).map Grid.toRows)
private def box30129_5_gram87_left : Option (Grid 12) := box30129_5_gram87_leftRows.map Grid.ofRows
private theorem box30129_5_gram87_left_eq : splitChild? row30129Orientation.signs box30129_5_gram86_left 0 0 2 8 (-168389833083593) false = box30129_5_gram87_left := by decide +kernel

private def box30129_5_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_5_gram86_left 0 0 2 8 (-168389833083593) true).map Grid.toRows)
private def box30129_5_gram87_right : Option (Grid 12) := box30129_5_gram87_rightRows.map Grid.ofRows
private theorem box30129_5_gram87_right_eq : splitChild? row30129Orientation.signs box30129_5_gram86_left 0 0 2 8 (-168389833083593) true = box30129_5_gram87_right := by decide +kernel

private def box30129_5_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_5_gram87_left.bind (run row30129Orientation.signs 11 0x54b9b58686b5b48565828562865265b8658285628652))).map Grid.toRows)
private def box30129_5_gram88_run0 : Option (Grid 12) := box30129_5_gram88_run0Rows.map Grid.ofRows
private theorem box30129_5_gram88_run0_eq : (box30129_5_gram87_left.bind (run row30129Orientation.signs 11 0x54b9b58686b5b48565828562865265b8658285628652)) = box30129_5_gram88_run0 := by decide +kernel

private theorem box30129_5_gram88_run : box30129_5_gram87_left.bind (run row30129Orientation.signs 11 0x54b9b58686b5b48565828562865265b8658285628652) = box30129_5_gram88_run0 :=
  box30129_5_gram88_run0_eq

def box30129_5_gram88 : Tree 12 := .close 11 0x54b9b58686b5b48565828562865265b8658285628652
private theorem box30129_5_gram88_checked : box30129_5_gram88.checkToFrom row30129Orientation.signs (fun _ => false) box30129_5_gram87_left = true :=
  Tree.checkToFrom_close_eq box30129_5_gram88_run (by decide +kernel)

private def box30129_5_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_5_gram87_right.bind (run row30129Orientation.signs 28 0x54b9b58665828562865265b88562865286b5b48565828562865286b56582856286b565828562865286b56582856286b56582865286b56582))).map Grid.toRows)
private def box30129_5_gram89_run0 : Option (Grid 12) := box30129_5_gram89_run0Rows.map Grid.ofRows
private theorem box30129_5_gram89_run0_eq : (box30129_5_gram87_right.bind (run row30129Orientation.signs 28 0x54b9b58665828562865265b88562865286b5b48565828562865286b56582856286b565828562865286b56582856286b56582865286b56582)) = box30129_5_gram89_run0 := by decide +kernel

private theorem box30129_5_gram89_run : box30129_5_gram87_right.bind (run row30129Orientation.signs 28 0x54b9b58665828562865265b88562865286b5b48565828562865286b56582856286b565828562865286b56582856286b56582865286b56582) = box30129_5_gram89_run0 :=
  box30129_5_gram89_run0_eq

def box30129_5_gram89 : Tree 12 := .close 28 0x54b9b58665828562865265b88562865286b5b48565828562865286b56582856286b565828562865286b56582856286b56582865286b56582
private theorem box30129_5_gram89_checked : box30129_5_gram89.checkToFrom row30129Orientation.signs (fun _ => false) box30129_5_gram87_right = true :=
  Tree.checkToFrom_close_eq box30129_5_gram89_run (by decide +kernel)

def box30129_5_gram87 : Tree 12 := .split 0 0x0 2 8 (-168389833083593) box30129_5_gram88 box30129_5_gram89
private theorem box30129_5_gram87_checked : box30129_5_gram87.checkToFrom row30129Orientation.signs (fun _ => false) box30129_5_gram86_left = true :=
  Tree.checkToFrom_split_eq box30129_5_gram87_run box30129_5_gram87_left_eq box30129_5_gram87_right_eq box30129_5_gram88_checked box30129_5_gram89_checked

private theorem box30129_5_gram90_run : box30129_5_gram86_right.bind (run row30129Orientation.signs 0 0x0) = box30129_5_gram86_right :=
  run_from_zero row30129Orientation.signs 0 box30129_5_gram86_right

private def box30129_5_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_5_gram86_right 0 0 2 8 (-168389833083593) false).map Grid.toRows)
private def box30129_5_gram90_left : Option (Grid 12) := box30129_5_gram90_leftRows.map Grid.ofRows
private theorem box30129_5_gram90_left_eq : splitChild? row30129Orientation.signs box30129_5_gram86_right 0 0 2 8 (-168389833083593) false = box30129_5_gram90_left := by decide +kernel

private def box30129_5_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_5_gram86_right 0 0 2 8 (-168389833083593) true).map Grid.toRows)
private def box30129_5_gram90_right : Option (Grid 12) := box30129_5_gram90_rightRows.map Grid.ofRows
private theorem box30129_5_gram90_right_eq : splitChild? row30129Orientation.signs box30129_5_gram86_right 0 0 2 8 (-168389833083593) true = box30129_5_gram90_right := by decide +kernel

private def box30129_5_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_5_gram90_left.bind (run row30129Orientation.signs 5 0x8054856265b885628652))).map Grid.toRows)
private def box30129_5_gram91_run0 : Option (Grid 12) := box30129_5_gram91_run0Rows.map Grid.ofRows
private theorem box30129_5_gram91_run0_eq : (box30129_5_gram90_left.bind (run row30129Orientation.signs 5 0x8054856265b885628652)) = box30129_5_gram91_run0 := by decide +kernel

private theorem box30129_5_gram91_run : box30129_5_gram90_left.bind (run row30129Orientation.signs 5 0x8054856265b885628652) = box30129_5_gram91_run0 :=
  box30129_5_gram91_run0_eq

def box30129_5_gram91 : Tree 12 := .close 5 0x8054856265b885628652
private theorem box30129_5_gram91_checked : box30129_5_gram91.checkToFrom row30129Orientation.signs (fun _ => false) box30129_5_gram90_left = true :=
  Tree.checkToFrom_close_eq box30129_5_gram91_run (by decide +kernel)

private def box30129_5_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_5_gram90_right.bind (run row30129Orientation.signs 12 0x8054856286b56582856286b5658286b56582865286b56582))).map Grid.toRows)
private def box30129_5_gram92_run0 : Option (Grid 12) := box30129_5_gram92_run0Rows.map Grid.ofRows
private theorem box30129_5_gram92_run0_eq : (box30129_5_gram90_right.bind (run row30129Orientation.signs 12 0x8054856286b56582856286b5658286b56582865286b56582)) = box30129_5_gram92_run0 := by decide +kernel

private theorem box30129_5_gram92_run : box30129_5_gram90_right.bind (run row30129Orientation.signs 12 0x8054856286b56582856286b5658286b56582865286b56582) = box30129_5_gram92_run0 :=
  box30129_5_gram92_run0_eq

def box30129_5_gram92 : Tree 12 := .close 12 0x8054856286b56582856286b5658286b56582865286b56582
private theorem box30129_5_gram92_checked : box30129_5_gram92.checkToFrom row30129Orientation.signs (fun _ => false) box30129_5_gram90_right = true :=
  Tree.checkToFrom_close_eq box30129_5_gram92_run (by decide +kernel)

def box30129_5_gram90 : Tree 12 := .split 0 0x0 2 8 (-168389833083593) box30129_5_gram91 box30129_5_gram92
private theorem box30129_5_gram90_checked : box30129_5_gram90.checkToFrom row30129Orientation.signs (fun _ => false) box30129_5_gram86_right = true :=
  Tree.checkToFrom_split_eq box30129_5_gram90_run box30129_5_gram90_left_eq box30129_5_gram90_right_eq box30129_5_gram91_checked box30129_5_gram92_checked

def box30129_5_gram86 : Tree 12 := .split 1 0x8652 4 5 (160380393783412) box30129_5_gram87 box30129_5_gram90
private theorem box30129_5_gram86_checked : box30129_5_gram86.checkToFrom row30129Orientation.signs (fun _ => false) box30129_5_gram70_right = true :=
  Tree.checkToFrom_split_eq box30129_5_gram86_run box30129_5_gram86_left_eq box30129_5_gram86_right_eq box30129_5_gram87_checked box30129_5_gram90_checked

def box30129_5_gram70 : Tree 12 := .split 0 0x0 5 8 (-81660115695471) box30129_5_gram71 box30129_5_gram86
private theorem box30129_5_gram70_checked : box30129_5_gram70.checkToFrom row30129Orientation.signs (fun _ => false) box30129_5_gram69_left = true :=
  Tree.checkToFrom_split_eq box30129_5_gram70_run box30129_5_gram70_left_eq box30129_5_gram70_right_eq box30129_5_gram71_checked box30129_5_gram86_checked

private theorem box30129_5_gram93_run : box30129_5_gram69_right.bind (run row30129Orientation.signs 0 0x0) = box30129_5_gram69_right :=
  run_from_zero row30129Orientation.signs 0 box30129_5_gram69_right

private def box30129_5_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_5_gram69_right 0 0 5 8 (-81660115695471) false).map Grid.toRows)
private def box30129_5_gram93_left : Option (Grid 12) := box30129_5_gram93_leftRows.map Grid.ofRows
private theorem box30129_5_gram93_left_eq : splitChild? row30129Orientation.signs box30129_5_gram69_right 0 0 5 8 (-81660115695471) false = box30129_5_gram93_left := by decide +kernel

private def box30129_5_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_5_gram69_right 0 0 5 8 (-81660115695471) true).map Grid.toRows)
private def box30129_5_gram93_right : Option (Grid 12) := box30129_5_gram93_rightRows.map Grid.ofRows
private theorem box30129_5_gram93_right_eq : splitChild? row30129Orientation.signs box30129_5_gram69_right 0 0 5 8 (-81660115695471) true = box30129_5_gram93_right := by decide +kernel

private def box30129_5_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_5_gram93_left.bind (run row30129Orientation.signs 5 0x86b5b2a521a5b485a285))).map Grid.toRows)
private def box30129_5_gram94_run0 : Option (Grid 12) := box30129_5_gram94_run0Rows.map Grid.ofRows
private theorem box30129_5_gram94_run0_eq : (box30129_5_gram93_left.bind (run row30129Orientation.signs 5 0x86b5b2a521a5b485a285)) = box30129_5_gram94_run0 := by decide +kernel

private theorem box30129_5_gram94_run : box30129_5_gram93_left.bind (run row30129Orientation.signs 5 0x86b5b2a521a5b485a285) = box30129_5_gram94_run0 :=
  box30129_5_gram94_run0_eq

private def box30129_5_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_5_gram94_run0 0 0 2 8 (-93160502090558) false).map Grid.toRows)
private def box30129_5_gram94_left : Option (Grid 12) := box30129_5_gram94_leftRows.map Grid.ofRows
private theorem box30129_5_gram94_left_eq : splitChild? row30129Orientation.signs box30129_5_gram94_run0 0 0 2 8 (-93160502090558) false = box30129_5_gram94_left := by decide +kernel

private def box30129_5_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_5_gram94_run0 0 0 2 8 (-93160502090558) true).map Grid.toRows)
private def box30129_5_gram94_right : Option (Grid 12) := box30129_5_gram94_rightRows.map Grid.ofRows
private theorem box30129_5_gram94_right_eq : splitChild? row30129Orientation.signs box30129_5_gram94_run0 0 0 2 8 (-93160502090558) true = box30129_5_gram94_right := by decide +kernel

private def box30129_5_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_5_gram94_left.bind (run row30129Orientation.signs 1 0x42b8))).map Grid.toRows)
private def box30129_5_gram95_run0 : Option (Grid 12) := box30129_5_gram95_run0Rows.map Grid.ofRows
private theorem box30129_5_gram95_run0_eq : (box30129_5_gram94_left.bind (run row30129Orientation.signs 1 0x42b8)) = box30129_5_gram95_run0 := by decide +kernel

private theorem box30129_5_gram95_run : box30129_5_gram94_left.bind (run row30129Orientation.signs 1 0x42b8) = box30129_5_gram95_run0 :=
  box30129_5_gram95_run0_eq

private def box30129_5_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_5_gram95_run0 0 0 4 5 (146529804283458) false).map Grid.toRows)
private def box30129_5_gram95_left : Option (Grid 12) := box30129_5_gram95_leftRows.map Grid.ofRows
private theorem box30129_5_gram95_left_eq : splitChild? row30129Orientation.signs box30129_5_gram95_run0 0 0 4 5 (146529804283458) false = box30129_5_gram95_left := by decide +kernel

private def box30129_5_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_5_gram95_run0 0 0 4 5 (146529804283458) true).map Grid.toRows)
private def box30129_5_gram95_right : Option (Grid 12) := box30129_5_gram95_rightRows.map Grid.ofRows
private theorem box30129_5_gram95_right_eq : splitChild? row30129Orientation.signs box30129_5_gram95_run0 0 0 4 5 (146529804283458) true = box30129_5_gram95_right := by decide +kernel

private def box30129_5_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_5_gram95_left.bind (run row30129Orientation.signs 32 0x6541612061ba6198a6b564b560b5ba85b05486b26582b562b0624062b1526152b0529842a642964285425042405142b8a6b564b5ba85b265b2842154605486b296826582b562a45285425042405142b864b5b265b28486b265828542504264b842b8b26586b26582b562b28486b242b8b2a5a285b28485b1425181b5b294b1942194985491544251))).map Grid.toRows)
private def box30129_5_gram96_run0 : Option (Grid 12) := box30129_5_gram96_run0Rows.map Grid.ofRows
private theorem box30129_5_gram96_run0_eq : (box30129_5_gram95_left.bind (run row30129Orientation.signs 32 0x6541612061ba6198a6b564b560b5ba85b05486b26582b562b0624062b1526152b0529842a642964285425042405142b8a6b564b5ba85b265b2842154605486b296826582b562a45285425042405142b864b5b265b28486b265828542504264b842b8b26586b26582b562b28486b242b8b2a5a285b28485b1425181b5b294b1942194985491544251)) = box30129_5_gram96_run0 := by decide +kernel

private def box30129_5_gram96_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_5_gram96_run0.bind (run row30129Orientation.signs 32 0x6541612061ba6198a6b564b560b5ba85b05486b26582b562b0624062b1526152b0529842a642964285425042405142b8a6b564b5ba85b265b2842154605486b296826582b562a452))).map Grid.toRows)
private def box30129_5_gram96_run32 : Option (Grid 12) := box30129_5_gram96_run32Rows.map Grid.ofRows
private theorem box30129_5_gram96_run32_eq : (box30129_5_gram96_run0.bind (run row30129Orientation.signs 32 0x6541612061ba6198a6b564b560b5ba85b05486b26582b562b0624062b1526152b0529842a642964285425042405142b8a6b564b5ba85b265b2842154605486b296826582b562a452)) = box30129_5_gram96_run32 := by decide +kernel

private def box30129_5_gram96_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_5_gram96_run32.bind (run row30129Orientation.signs 4 0x6541612061ba6198))).map Grid.toRows)
private def box30129_5_gram96_run64 : Option (Grid 12) := box30129_5_gram96_run64Rows.map Grid.ofRows
private theorem box30129_5_gram96_run64_eq : (box30129_5_gram96_run32.bind (run row30129Orientation.signs 4 0x6541612061ba6198)) = box30129_5_gram96_run64 := by decide +kernel

private theorem box30129_5_gram96_run : box30129_5_gram95_left.bind (run row30129Orientation.signs 68 0x6541612061ba6198a6b564b560b5ba85b05486b26582b562b0624062b1526152b0529842a642964285425042405142b8a6b564b5ba85b265b2842154605486b296826582b562a45285425042405142b864b5b265b28486b265828542504264b842b8b26586b26582b562b28486b242b8b2a5a285b28485b1425181b5b294b1942194985491544251) = box30129_5_gram96_run64 :=
  run_from_eq row30129Orientation.signs 32 36 0x6541612061ba6198a6b564b560b5ba85b05486b26582b562b0624062b1526152b0529842a642964285425042405142b8a6b564b5ba85b265b2842154605486b296826582b562a45285425042405142b864b5b265b28486b265828542504264b842b8b26586b26582b562b28486b242b8b2a5a285b28485b1425181b5b294b1942194985491544251 box30129_5_gram96_run0_eq (run_from_eq row30129Orientation.signs 32 4 0x6541612061ba6198a6b564b560b5ba85b05486b26582b562b0624062b1526152b0529842a642964285425042405142b8a6b564b5ba85b265b2842154605486b296826582b562a452 box30129_5_gram96_run32_eq (box30129_5_gram96_run64_eq))

def box30129_5_gram96 : Tree 12 := .close 68 0x6541612061ba6198a6b564b560b5ba85b05486b26582b562b0624062b1526152b0529842a642964285425042405142b8a6b564b5ba85b265b2842154605486b296826582b562a45285425042405142b864b5b265b28486b265828542504264b842b8b26586b26582b562b28486b242b8b2a5a285b28485b1425181b5b294b1942194985491544251
private theorem box30129_5_gram96_checked : box30129_5_gram96.checkToFrom row30129Orientation.signs (fun _ => false) box30129_5_gram95_left = true :=
  Tree.checkToFrom_close_eq box30129_5_gram96_run (by decide +kernel)

private def box30129_5_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_5_gram95_right.bind (run row30129Orientation.signs 1 0x8054))).map Grid.toRows)
private def box30129_5_gram97_run0 : Option (Grid 12) := box30129_5_gram97_run0Rows.map Grid.ofRows
private theorem box30129_5_gram97_run0_eq : (box30129_5_gram95_right.bind (run row30129Orientation.signs 1 0x8054)) = box30129_5_gram97_run0 := by decide +kernel

private theorem box30129_5_gram97_run : box30129_5_gram95_right.bind (run row30129Orientation.signs 1 0x8054) = box30129_5_gram97_run0 :=
  box30129_5_gram97_run0_eq

def box30129_5_gram97 : Tree 12 := .close 1 0x8054
private theorem box30129_5_gram97_checked : box30129_5_gram97.checkToFrom row30129Orientation.signs (fun _ => false) box30129_5_gram95_right = true :=
  Tree.checkToFrom_close_eq box30129_5_gram97_run (by decide +kernel)

def box30129_5_gram95 : Tree 12 := .split 1 0x42b8 4 5 (146529804283458) box30129_5_gram96 box30129_5_gram97
private theorem box30129_5_gram95_checked : box30129_5_gram95.checkToFrom row30129Orientation.signs (fun _ => false) box30129_5_gram94_left = true :=
  Tree.checkToFrom_split_eq box30129_5_gram95_run box30129_5_gram95_left_eq box30129_5_gram95_right_eq box30129_5_gram96_checked box30129_5_gram97_checked

private def box30129_5_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_5_gram94_right.bind (run row30129Orientation.signs 11 0x42b8b2a5a285b294425185ba54b842b821a5a285ba82))).map Grid.toRows)
private def box30129_5_gram98_run0 : Option (Grid 12) := box30129_5_gram98_run0Rows.map Grid.ofRows
private theorem box30129_5_gram98_run0_eq : (box30129_5_gram94_right.bind (run row30129Orientation.signs 11 0x42b8b2a5a285b294425185ba54b842b821a5a285ba82)) = box30129_5_gram98_run0 := by decide +kernel

private theorem box30129_5_gram98_run : box30129_5_gram94_right.bind (run row30129Orientation.signs 11 0x42b8b2a5a285b294425185ba54b842b821a5a285ba82) = box30129_5_gram98_run0 :=
  box30129_5_gram98_run0_eq

private def box30129_5_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_5_gram98_run0 0 0 4 5 (146360667479839) false).map Grid.toRows)
private def box30129_5_gram98_left : Option (Grid 12) := box30129_5_gram98_leftRows.map Grid.ofRows
private theorem box30129_5_gram98_left_eq : splitChild? row30129Orientation.signs box30129_5_gram98_run0 0 0 4 5 (146360667479839) false = box30129_5_gram98_left := by decide +kernel

private def box30129_5_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_5_gram98_run0 0 0 4 5 (146360667479839) true).map Grid.toRows)
private def box30129_5_gram98_right : Option (Grid 12) := box30129_5_gram98_rightRows.map Grid.ofRows
private theorem box30129_5_gram98_right_eq : splitChild? row30129Orientation.signs box30129_5_gram98_run0 0 0 4 5 (146360667479839) true = box30129_5_gram98_right := by decide +kernel

private def box30129_5_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_5_gram98_left.bind (run row30129Orientation.signs 12 0xb984b4829842425142b882b5b2852194b284915485424251))).map Grid.toRows)
private def box30129_5_gram99_run0 : Option (Grid 12) := box30129_5_gram99_run0Rows.map Grid.ofRows
private theorem box30129_5_gram99_run0_eq : (box30129_5_gram98_left.bind (run row30129Orientation.signs 12 0xb984b4829842425142b882b5b2852194b284915485424251)) = box30129_5_gram99_run0 := by decide +kernel

private theorem box30129_5_gram99_run : box30129_5_gram98_left.bind (run row30129Orientation.signs 12 0xb984b4829842425142b882b5b2852194b284915485424251) = box30129_5_gram99_run0 :=
  box30129_5_gram99_run0_eq

def box30129_5_gram99 : Tree 12 := .close 12 0xb984b4829842425142b882b5b2852194b284915485424251
private theorem box30129_5_gram99_checked : box30129_5_gram99.checkToFrom row30129Orientation.signs (fun _ => false) box30129_5_gram98_left = true :=
  Tree.checkToFrom_close_eq box30129_5_gram99_run (by decide +kernel)

private def box30129_5_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_5_gram98_right.bind (run row30129Orientation.signs 1 0x8054))).map Grid.toRows)
private def box30129_5_gram100_run0 : Option (Grid 12) := box30129_5_gram100_run0Rows.map Grid.ofRows
private theorem box30129_5_gram100_run0_eq : (box30129_5_gram98_right.bind (run row30129Orientation.signs 1 0x8054)) = box30129_5_gram100_run0 := by decide +kernel

private theorem box30129_5_gram100_run : box30129_5_gram98_right.bind (run row30129Orientation.signs 1 0x8054) = box30129_5_gram100_run0 :=
  box30129_5_gram100_run0_eq

def box30129_5_gram100 : Tree 12 := .close 1 0x8054
private theorem box30129_5_gram100_checked : box30129_5_gram100.checkToFrom row30129Orientation.signs (fun _ => false) box30129_5_gram98_right = true :=
  Tree.checkToFrom_close_eq box30129_5_gram100_run (by decide +kernel)

def box30129_5_gram98 : Tree 12 := .split 11 0x42b8b2a5a285b294425185ba54b842b821a5a285ba82 4 5 (146360667479839) box30129_5_gram99 box30129_5_gram100
private theorem box30129_5_gram98_checked : box30129_5_gram98.checkToFrom row30129Orientation.signs (fun _ => false) box30129_5_gram94_right = true :=
  Tree.checkToFrom_split_eq box30129_5_gram98_run box30129_5_gram98_left_eq box30129_5_gram98_right_eq box30129_5_gram99_checked box30129_5_gram100_checked

def box30129_5_gram94 : Tree 12 := .split 5 0x86b5b2a521a5b485a285 2 8 (-93160502090558) box30129_5_gram95 box30129_5_gram98
private theorem box30129_5_gram94_checked : box30129_5_gram94.checkToFrom row30129Orientation.signs (fun _ => false) box30129_5_gram93_left = true :=
  Tree.checkToFrom_split_eq box30129_5_gram94_run box30129_5_gram94_left_eq box30129_5_gram94_right_eq box30129_5_gram95_checked box30129_5_gram98_checked

private theorem box30129_5_gram101_run : box30129_5_gram93_right.bind (run row30129Orientation.signs 0 0x0) = box30129_5_gram93_right :=
  run_from_zero row30129Orientation.signs 0 box30129_5_gram93_right

private def box30129_5_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_5_gram93_right 0 0 4 5 (160380393783412) false).map Grid.toRows)
private def box30129_5_gram101_left : Option (Grid 12) := box30129_5_gram101_leftRows.map Grid.ofRows
private theorem box30129_5_gram101_left_eq : splitChild? row30129Orientation.signs box30129_5_gram93_right 0 0 4 5 (160380393783412) false = box30129_5_gram101_left := by decide +kernel

private def box30129_5_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_5_gram93_right 0 0 4 5 (160380393783412) true).map Grid.toRows)
private def box30129_5_gram101_right : Option (Grid 12) := box30129_5_gram101_rightRows.map Grid.ofRows
private theorem box30129_5_gram101_right_eq : splitChild? row30129Orientation.signs box30129_5_gram93_right 0 0 4 5 (160380393783412) true = box30129_5_gram101_right := by decide +kernel

private def box30129_5_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_5_gram101_left.bind (run row30129Orientation.signs 2 0xb1949154))).map Grid.toRows)
private def box30129_5_gram102_run0 : Option (Grid 12) := box30129_5_gram102_run0Rows.map Grid.ofRows
private theorem box30129_5_gram102_run0_eq : (box30129_5_gram101_left.bind (run row30129Orientation.signs 2 0xb1949154)) = box30129_5_gram102_run0 := by decide +kernel

private theorem box30129_5_gram102_run : box30129_5_gram101_left.bind (run row30129Orientation.signs 2 0xb1949154) = box30129_5_gram102_run0 :=
  box30129_5_gram102_run0_eq

private def box30129_5_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_5_gram102_run0 0 0 2 8 (-93160502090558) false).map Grid.toRows)
private def box30129_5_gram102_left : Option (Grid 12) := box30129_5_gram102_leftRows.map Grid.ofRows
private theorem box30129_5_gram102_left_eq : splitChild? row30129Orientation.signs box30129_5_gram102_run0 0 0 2 8 (-93160502090558) false = box30129_5_gram102_left := by decide +kernel

private def box30129_5_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_5_gram102_run0 0 0 2 8 (-93160502090558) true).map Grid.toRows)
private def box30129_5_gram102_right : Option (Grid 12) := box30129_5_gram102_rightRows.map Grid.ofRows
private theorem box30129_5_gram102_right_eq : splitChild? row30129Orientation.signs box30129_5_gram102_run0 0 0 2 8 (-93160502090558) true = box30129_5_gram102_right := by decide +kernel

private def box30129_5_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_5_gram102_left.bind (run row30129Orientation.signs 5 0x86b5658286b565828652))).map Grid.toRows)
private def box30129_5_gram103_run0 : Option (Grid 12) := box30129_5_gram103_run0Rows.map Grid.ofRows
private theorem box30129_5_gram103_run0_eq : (box30129_5_gram102_left.bind (run row30129Orientation.signs 5 0x86b5658286b565828652)) = box30129_5_gram103_run0 := by decide +kernel

private theorem box30129_5_gram103_run : box30129_5_gram102_left.bind (run row30129Orientation.signs 5 0x86b5658286b565828652) = box30129_5_gram103_run0 :=
  box30129_5_gram103_run0_eq

private def box30129_5_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_5_gram103_run0 0 0 5 8 (-50321834966579) false).map Grid.toRows)
private def box30129_5_gram103_left : Option (Grid 12) := box30129_5_gram103_leftRows.map Grid.ofRows
private theorem box30129_5_gram103_left_eq : splitChild? row30129Orientation.signs box30129_5_gram103_run0 0 0 5 8 (-50321834966579) false = box30129_5_gram103_left := by decide +kernel

private def box30129_5_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_5_gram103_run0 0 0 5 8 (-50321834966579) true).map Grid.toRows)
private def box30129_5_gram103_right : Option (Grid 12) := box30129_5_gram103_rightRows.map Grid.ofRows
private theorem box30129_5_gram103_right_eq : splitChild? row30129Orientation.signs box30129_5_gram103_run0 0 0 5 8 (-50321834966579) true = box30129_5_gram103_right := by decide +kernel

private def box30129_5_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_5_gram103_left.bind (run row30129Orientation.signs 23 0xb265b2942154658264b842b886b56582425186b5b265b29421946582425121ba42b886b5ba85b485a285b2656582))).map Grid.toRows)
private def box30129_5_gram104_run0 : Option (Grid 12) := box30129_5_gram104_run0Rows.map Grid.ofRows
private theorem box30129_5_gram104_run0_eq : (box30129_5_gram103_left.bind (run row30129Orientation.signs 23 0xb265b2942154658264b842b886b56582425186b5b265b29421946582425121ba42b886b5ba85b485a285b2656582)) = box30129_5_gram104_run0 := by decide +kernel

private theorem box30129_5_gram104_run : box30129_5_gram103_left.bind (run row30129Orientation.signs 23 0xb265b2942154658264b842b886b56582425186b5b265b29421946582425121ba42b886b5ba85b485a285b2656582) = box30129_5_gram104_run0 :=
  box30129_5_gram104_run0_eq

private def box30129_5_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_5_gram104_run0 0 0 4 5 (137568341385063) false).map Grid.toRows)
private def box30129_5_gram104_left : Option (Grid 12) := box30129_5_gram104_leftRows.map Grid.ofRows
private theorem box30129_5_gram104_left_eq : splitChild? row30129Orientation.signs box30129_5_gram104_run0 0 0 4 5 (137568341385063) false = box30129_5_gram104_left := by decide +kernel

private def box30129_5_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_5_gram104_run0 0 0 4 5 (137568341385063) true).map Grid.toRows)
private def box30129_5_gram104_right : Option (Grid 12) := box30129_5_gram104_rightRows.map Grid.ofRows
private theorem box30129_5_gram104_right_eq : splitChild? row30129Orientation.signs box30129_5_gram104_run0 0 0 4 5 (137568341385063) true = box30129_5_gram104_right := by decide +kernel

private def box30129_5_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_5_gram104_left.bind (run row30129Orientation.signs 4 0xb842b284b4824251))).map Grid.toRows)
private def box30129_5_gram105_run0 : Option (Grid 12) := box30129_5_gram105_run0Rows.map Grid.ofRows
private theorem box30129_5_gram105_run0_eq : (box30129_5_gram104_left.bind (run row30129Orientation.signs 4 0xb842b284b4824251)) = box30129_5_gram105_run0 := by decide +kernel

private theorem box30129_5_gram105_run : box30129_5_gram104_left.bind (run row30129Orientation.signs 4 0xb842b284b4824251) = box30129_5_gram105_run0 :=
  box30129_5_gram105_run0_eq

def box30129_5_gram105 : Tree 12 := .close 4 0xb842b284b4824251
private theorem box30129_5_gram105_checked : box30129_5_gram105.checkToFrom row30129Orientation.signs (fun _ => false) box30129_5_gram104_left = true :=
  Tree.checkToFrom_close_eq box30129_5_gram105_run (by decide +kernel)

private def box30129_5_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_5_gram104_right.bind (run row30129Orientation.signs 21 0x506460734062645260527642704250424251405142b872a575a472a4b284a2542154a452645250424251))).map Grid.toRows)
private def box30129_5_gram106_run0 : Option (Grid 12) := box30129_5_gram106_run0Rows.map Grid.ofRows
private theorem box30129_5_gram106_run0_eq : (box30129_5_gram104_right.bind (run row30129Orientation.signs 21 0x506460734062645260527642704250424251405142b872a575a472a4b284a2542154a452645250424251)) = box30129_5_gram106_run0 := by decide +kernel

private theorem box30129_5_gram106_run : box30129_5_gram104_right.bind (run row30129Orientation.signs 21 0x506460734062645260527642704250424251405142b872a575a472a4b284a2542154a452645250424251) = box30129_5_gram106_run0 :=
  box30129_5_gram106_run0_eq

def box30129_5_gram106 : Tree 12 := .close 21 0x506460734062645260527642704250424251405142b872a575a472a4b284a2542154a452645250424251
private theorem box30129_5_gram106_checked : box30129_5_gram106.checkToFrom row30129Orientation.signs (fun _ => false) box30129_5_gram104_right = true :=
  Tree.checkToFrom_close_eq box30129_5_gram106_run (by decide +kernel)

def box30129_5_gram104 : Tree 12 := .split 23 0xb265b2942154658264b842b886b56582425186b5b265b29421946582425121ba42b886b5ba85b485a285b2656582 4 5 (137568341385063) box30129_5_gram105 box30129_5_gram106
private theorem box30129_5_gram104_checked : box30129_5_gram104.checkToFrom row30129Orientation.signs (fun _ => false) box30129_5_gram103_left = true :=
  Tree.checkToFrom_split_eq box30129_5_gram104_run box30129_5_gram104_left_eq box30129_5_gram104_right_eq box30129_5_gram105_checked box30129_5_gram106_checked

private def box30129_5_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_5_gram103_right.bind (run row30129Orientation.signs 7 0x865265b88562865286b565828652))).map Grid.toRows)
private def box30129_5_gram107_run0 : Option (Grid 12) := box30129_5_gram107_run0Rows.map Grid.ofRows
private theorem box30129_5_gram107_run0_eq : (box30129_5_gram103_right.bind (run row30129Orientation.signs 7 0x865265b88562865286b565828652)) = box30129_5_gram107_run0 := by decide +kernel

private theorem box30129_5_gram107_run : box30129_5_gram103_right.bind (run row30129Orientation.signs 7 0x865265b88562865286b565828652) = box30129_5_gram107_run0 :=
  box30129_5_gram107_run0_eq

def box30129_5_gram107 : Tree 12 := .close 7 0x865265b88562865286b565828652
private theorem box30129_5_gram107_checked : box30129_5_gram107.checkToFrom row30129Orientation.signs (fun _ => false) box30129_5_gram103_right = true :=
  Tree.checkToFrom_close_eq box30129_5_gram107_run (by decide +kernel)

def box30129_5_gram103 : Tree 12 := .split 5 0x86b5658286b565828652 5 8 (-50321834966579) box30129_5_gram104 box30129_5_gram107
private theorem box30129_5_gram103_checked : box30129_5_gram103.checkToFrom row30129Orientation.signs (fun _ => false) box30129_5_gram102_left = true :=
  Tree.checkToFrom_split_eq box30129_5_gram103_run box30129_5_gram103_left_eq box30129_5_gram103_right_eq box30129_5_gram104_checked box30129_5_gram107_checked

private theorem box30129_5_gram108_run : box30129_5_gram102_right.bind (run row30129Orientation.signs 0 0x0) = box30129_5_gram102_right :=
  run_from_zero row30129Orientation.signs 0 box30129_5_gram102_right

private def box30129_5_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_5_gram102_right 0 0 5 8 (-50321834966579) false).map Grid.toRows)
private def box30129_5_gram108_left : Option (Grid 12) := box30129_5_gram108_leftRows.map Grid.ofRows
private theorem box30129_5_gram108_left_eq : splitChild? row30129Orientation.signs box30129_5_gram102_right 0 0 5 8 (-50321834966579) false = box30129_5_gram108_left := by decide +kernel

private def box30129_5_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_5_gram102_right 0 0 5 8 (-50321834966579) true).map Grid.toRows)
private def box30129_5_gram108_right : Option (Grid 12) := box30129_5_gram108_rightRows.map Grid.ofRows
private theorem box30129_5_gram108_right_eq : splitChild? row30129Orientation.signs box30129_5_gram102_right 0 0 5 8 (-50321834966579) true = box30129_5_gram108_right := by decide +kernel

private def box30129_5_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_5_gram108_left.bind (run row30129Orientation.signs 17 0xb84242b8b498b2656582b56286b2b284984242512194425142b821a5b485b285a285))).map Grid.toRows)
private def box30129_5_gram109_run0 : Option (Grid 12) := box30129_5_gram109_run0Rows.map Grid.ofRows
private theorem box30129_5_gram109_run0_eq : (box30129_5_gram108_left.bind (run row30129Orientation.signs 17 0xb84242b8b498b2656582b56286b2b284984242512194425142b821a5b485b285a285)) = box30129_5_gram109_run0 := by decide +kernel

private theorem box30129_5_gram109_run : box30129_5_gram108_left.bind (run row30129Orientation.signs 17 0xb84242b8b498b2656582b56286b2b284984242512194425142b821a5b485b285a285) = box30129_5_gram109_run0 :=
  box30129_5_gram109_run0_eq

def box30129_5_gram109 : Tree 12 := .close 17 0xb84242b8b498b2656582b56286b2b284984242512194425142b821a5b485b285a285
private theorem box30129_5_gram109_checked : box30129_5_gram109.checkToFrom row30129Orientation.signs (fun _ => false) box30129_5_gram108_left = true :=
  Tree.checkToFrom_close_eq box30129_5_gram109_run (by decide +kernel)

private def box30129_5_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_5_gram108_right.bind (run row30129Orientation.signs 11 0x658242b886b5b265658286b5658286b5b28565828652))).map Grid.toRows)
private def box30129_5_gram110_run0 : Option (Grid 12) := box30129_5_gram110_run0Rows.map Grid.ofRows
private theorem box30129_5_gram110_run0_eq : (box30129_5_gram108_right.bind (run row30129Orientation.signs 11 0x658242b886b5b265658286b5658286b5b28565828652)) = box30129_5_gram110_run0 := by decide +kernel

private theorem box30129_5_gram110_run : box30129_5_gram108_right.bind (run row30129Orientation.signs 11 0x658242b886b5b265658286b5658286b5b28565828652) = box30129_5_gram110_run0 :=
  box30129_5_gram110_run0_eq

private def box30129_5_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_5_gram110_run0 0 0 4 5 (137568341385063) false).map Grid.toRows)
private def box30129_5_gram110_left : Option (Grid 12) := box30129_5_gram110_leftRows.map Grid.ofRows
private theorem box30129_5_gram110_left_eq : splitChild? row30129Orientation.signs box30129_5_gram110_run0 0 0 4 5 (137568341385063) false = box30129_5_gram110_left := by decide +kernel

private def box30129_5_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_5_gram110_run0 0 0 4 5 (137568341385063) true).map Grid.toRows)
private def box30129_5_gram110_right : Option (Grid 12) := box30129_5_gram110_rightRows.map Grid.ofRows
private theorem box30129_5_gram110_right_eq : splitChild? row30129Orientation.signs box30129_5_gram110_run0 0 0 4 5 (137568341385063) true = box30129_5_gram110_right := by decide +kernel

private def box30129_5_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_5_gram110_left.bind (run row30129Orientation.signs 5 0xb9849842425121944251))).map Grid.toRows)
private def box30129_5_gram111_run0 : Option (Grid 12) := box30129_5_gram111_run0Rows.map Grid.ofRows
private theorem box30129_5_gram111_run0_eq : (box30129_5_gram110_left.bind (run row30129Orientation.signs 5 0xb9849842425121944251)) = box30129_5_gram111_run0 := by decide +kernel

private theorem box30129_5_gram111_run : box30129_5_gram110_left.bind (run row30129Orientation.signs 5 0xb9849842425121944251) = box30129_5_gram111_run0 :=
  box30129_5_gram111_run0_eq

def box30129_5_gram111 : Tree 12 := .close 5 0xb9849842425121944251
private theorem box30129_5_gram111_checked : box30129_5_gram111.checkToFrom row30129Orientation.signs (fun _ => false) box30129_5_gram110_left = true :=
  Tree.checkToFrom_close_eq box30129_5_gram111_run (by decide +kernel)

private def box30129_5_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_5_gram110_right.bind (run row30129Orientation.signs 20 0x21b661b5b165b594b194b2846154b482648264526152425164b8b485218581a421949154a4514251))).map Grid.toRows)
private def box30129_5_gram112_run0 : Option (Grid 12) := box30129_5_gram112_run0Rows.map Grid.ofRows
private theorem box30129_5_gram112_run0_eq : (box30129_5_gram110_right.bind (run row30129Orientation.signs 20 0x21b661b5b165b594b194b2846154b482648264526152425164b8b485218581a421949154a4514251)) = box30129_5_gram112_run0 := by decide +kernel

private theorem box30129_5_gram112_run : box30129_5_gram110_right.bind (run row30129Orientation.signs 20 0x21b661b5b165b594b194b2846154b482648264526152425164b8b485218581a421949154a4514251) = box30129_5_gram112_run0 :=
  box30129_5_gram112_run0_eq

def box30129_5_gram112 : Tree 12 := .close 20 0x21b661b5b165b594b194b2846154b482648264526152425164b8b485218581a421949154a4514251
private theorem box30129_5_gram112_checked : box30129_5_gram112.checkToFrom row30129Orientation.signs (fun _ => false) box30129_5_gram110_right = true :=
  Tree.checkToFrom_close_eq box30129_5_gram112_run (by decide +kernel)

def box30129_5_gram110 : Tree 12 := .split 11 0x658242b886b5b265658286b5658286b5b28565828652 4 5 (137568341385063) box30129_5_gram111 box30129_5_gram112
private theorem box30129_5_gram110_checked : box30129_5_gram110.checkToFrom row30129Orientation.signs (fun _ => false) box30129_5_gram108_right = true :=
  Tree.checkToFrom_split_eq box30129_5_gram110_run box30129_5_gram110_left_eq box30129_5_gram110_right_eq box30129_5_gram111_checked box30129_5_gram112_checked

def box30129_5_gram108 : Tree 12 := .split 0 0x0 5 8 (-50321834966579) box30129_5_gram109 box30129_5_gram110
private theorem box30129_5_gram108_checked : box30129_5_gram108.checkToFrom row30129Orientation.signs (fun _ => false) box30129_5_gram102_right = true :=
  Tree.checkToFrom_split_eq box30129_5_gram108_run box30129_5_gram108_left_eq box30129_5_gram108_right_eq box30129_5_gram109_checked box30129_5_gram110_checked

def box30129_5_gram102 : Tree 12 := .split 2 0xb1949154 2 8 (-93160502090558) box30129_5_gram103 box30129_5_gram108
private theorem box30129_5_gram102_checked : box30129_5_gram102.checkToFrom row30129Orientation.signs (fun _ => false) box30129_5_gram101_left = true :=
  Tree.checkToFrom_split_eq box30129_5_gram102_run box30129_5_gram102_left_eq box30129_5_gram102_right_eq box30129_5_gram103_checked box30129_5_gram108_checked

private def box30129_5_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_5_gram101_right.bind (run row30129Orientation.signs 8 0x5041215040515041b48581a4a4514051))).map Grid.toRows)
private def box30129_5_gram113_run0 : Option (Grid 12) := box30129_5_gram113_run0Rows.map Grid.ofRows
private theorem box30129_5_gram113_run0_eq : (box30129_5_gram101_right.bind (run row30129Orientation.signs 8 0x5041215040515041b48581a4a4514051)) = box30129_5_gram113_run0 := by decide +kernel

private theorem box30129_5_gram113_run : box30129_5_gram101_right.bind (run row30129Orientation.signs 8 0x5041215040515041b48581a4a4514051) = box30129_5_gram113_run0 :=
  box30129_5_gram113_run0_eq

private def box30129_5_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_5_gram113_run0 0 0 2 8 (-93160502090558) false).map Grid.toRows)
private def box30129_5_gram113_left : Option (Grid 12) := box30129_5_gram113_leftRows.map Grid.ofRows
private theorem box30129_5_gram113_left_eq : splitChild? row30129Orientation.signs box30129_5_gram113_run0 0 0 2 8 (-93160502090558) false = box30129_5_gram113_left := by decide +kernel

private def box30129_5_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_5_gram113_run0 0 0 2 8 (-93160502090558) true).map Grid.toRows)
private def box30129_5_gram113_right : Option (Grid 12) := box30129_5_gram113_rightRows.map Grid.ofRows
private theorem box30129_5_gram113_right_eq : splitChild? row30129Orientation.signs box30129_5_gram113_run0 0 0 2 8 (-93160502090558) true = box30129_5_gram113_right := by decide +kernel

private def box30129_5_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_5_gram113_left.bind (run row30129Orientation.signs 10 0x658286b5658286b5658286b5658286b565828652))).map Grid.toRows)
private def box30129_5_gram114_run0 : Option (Grid 12) := box30129_5_gram114_run0Rows.map Grid.ofRows
private theorem box30129_5_gram114_run0_eq : (box30129_5_gram113_left.bind (run row30129Orientation.signs 10 0x658286b5658286b5658286b5658286b565828652)) = box30129_5_gram114_run0 := by decide +kernel

private theorem box30129_5_gram114_run : box30129_5_gram113_left.bind (run row30129Orientation.signs 10 0x658286b5658286b5658286b5658286b565828652) = box30129_5_gram114_run0 :=
  box30129_5_gram114_run0_eq

private def box30129_5_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_5_gram114_run0 0 0 5 8 (-50321834966579) false).map Grid.toRows)
private def box30129_5_gram114_left : Option (Grid 12) := box30129_5_gram114_leftRows.map Grid.ofRows
private theorem box30129_5_gram114_left_eq : splitChild? row30129Orientation.signs box30129_5_gram114_run0 0 0 5 8 (-50321834966579) false = box30129_5_gram114_left := by decide +kernel

private def box30129_5_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_5_gram114_run0 0 0 5 8 (-50321834966579) true).map Grid.toRows)
private def box30129_5_gram114_right : Option (Grid 12) := box30129_5_gram114_rightRows.map Grid.ofRows
private theorem box30129_5_gram114_right_eq : splitChild? row30129Orientation.signs box30129_5_gram114_run0 0 0 5 8 (-50321834966579) true = box30129_5_gram114_right := by decide +kernel

private def box30129_5_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_5_gram114_left.bind (run row30129Orientation.signs 1 0x8054))).map Grid.toRows)
private def box30129_5_gram115_run0 : Option (Grid 12) := box30129_5_gram115_run0Rows.map Grid.ofRows
private theorem box30129_5_gram115_run0_eq : (box30129_5_gram114_left.bind (run row30129Orientation.signs 1 0x8054)) = box30129_5_gram115_run0 := by decide +kernel

private theorem box30129_5_gram115_run : box30129_5_gram114_left.bind (run row30129Orientation.signs 1 0x8054) = box30129_5_gram115_run0 :=
  box30129_5_gram115_run0_eq

def box30129_5_gram115 : Tree 12 := .close 1 0x8054
private theorem box30129_5_gram115_checked : box30129_5_gram115.checkToFrom row30129Orientation.signs (fun _ => false) box30129_5_gram114_left = true :=
  Tree.checkToFrom_close_eq box30129_5_gram115_run (by decide +kernel)

private def box30129_5_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_5_gram114_right.bind (run row30129Orientation.signs 32 0x604264a14051a641504154b964b842b840b861a8b5865486b286a6b586b5ba85b485a4856485b285b085658250828562b0628062a65286526152b05265b8b586b28686b5b285a28560856582806286528052))).map Grid.toRows)
private def box30129_5_gram116_run0 : Option (Grid 12) := box30129_5_gram116_run0Rows.map Grid.ofRows
private theorem box30129_5_gram116_run0_eq : (box30129_5_gram114_right.bind (run row30129Orientation.signs 32 0x604264a14051a641504154b964b842b840b861a8b5865486b286a6b586b5ba85b485a4856485b285b085658250828562b0628062a65286526152b05265b8b586b28686b5b285a28560856582806286528052)) = box30129_5_gram116_run0 := by decide +kernel

private def box30129_5_gram116_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_5_gram116_run0.bind (run row30129Orientation.signs 9 0x604264a14051a641504154b964b842b840b8))).map Grid.toRows)
private def box30129_5_gram116_run32 : Option (Grid 12) := box30129_5_gram116_run32Rows.map Grid.ofRows
private theorem box30129_5_gram116_run32_eq : (box30129_5_gram116_run0.bind (run row30129Orientation.signs 9 0x604264a14051a641504154b964b842b840b8)) = box30129_5_gram116_run32 := by decide +kernel

private theorem box30129_5_gram116_run : box30129_5_gram114_right.bind (run row30129Orientation.signs 41 0x604264a14051a641504154b964b842b840b861a8b5865486b286a6b586b5ba85b485a4856485b285b085658250828562b0628062a65286526152b05265b8b586b28686b5b285a28560856582806286528052) = box30129_5_gram116_run32 :=
  run_from_eq row30129Orientation.signs 32 9 0x604264a14051a641504154b964b842b840b861a8b5865486b286a6b586b5ba85b485a4856485b285b085658250828562b0628062a65286526152b05265b8b586b28686b5b285a28560856582806286528052 box30129_5_gram116_run0_eq (box30129_5_gram116_run32_eq)

def box30129_5_gram116 : Tree 12 := .close 41 0x604264a14051a641504154b964b842b840b861a8b5865486b286a6b586b5ba85b485a4856485b285b085658250828562b0628062a65286526152b05265b8b586b28686b5b285a28560856582806286528052
private theorem box30129_5_gram116_checked : box30129_5_gram116.checkToFrom row30129Orientation.signs (fun _ => false) box30129_5_gram114_right = true :=
  Tree.checkToFrom_close_eq box30129_5_gram116_run (by decide +kernel)

def box30129_5_gram114 : Tree 12 := .split 10 0x658286b5658286b5658286b5658286b565828652 5 8 (-50321834966579) box30129_5_gram115 box30129_5_gram116
private theorem box30129_5_gram114_checked : box30129_5_gram114.checkToFrom row30129Orientation.signs (fun _ => false) box30129_5_gram113_left = true :=
  Tree.checkToFrom_split_eq box30129_5_gram114_run box30129_5_gram114_left_eq box30129_5_gram114_right_eq box30129_5_gram115_checked box30129_5_gram116_checked

private theorem box30129_5_gram117_run : box30129_5_gram113_right.bind (run row30129Orientation.signs 0 0x0) = box30129_5_gram113_right :=
  run_from_zero row30129Orientation.signs 0 box30129_5_gram113_right

private def box30129_5_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_5_gram113_right 0 0 5 8 (-50321834966579) false).map Grid.toRows)
private def box30129_5_gram117_left : Option (Grid 12) := box30129_5_gram117_leftRows.map Grid.ofRows
private theorem box30129_5_gram117_left_eq : splitChild? row30129Orientation.signs box30129_5_gram113_right 0 0 5 8 (-50321834966579) false = box30129_5_gram117_left := by decide +kernel

private def box30129_5_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_5_gram113_right 0 0 5 8 (-50321834966579) true).map Grid.toRows)
private def box30129_5_gram117_right : Option (Grid 12) := box30129_5_gram117_rightRows.map Grid.ofRows
private theorem box30129_5_gram117_right_eq : splitChild? row30129Orientation.signs box30129_5_gram113_right 0 0 5 8 (-50321834966579) true = box30129_5_gram117_right := by decide +kernel

private def box30129_5_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_5_gram117_left.bind (run row30129Orientation.signs 1 0x8054))).map Grid.toRows)
private def box30129_5_gram118_run0 : Option (Grid 12) := box30129_5_gram118_run0Rows.map Grid.ofRows
private theorem box30129_5_gram118_run0_eq : (box30129_5_gram117_left.bind (run row30129Orientation.signs 1 0x8054)) = box30129_5_gram118_run0 := by decide +kernel

private theorem box30129_5_gram118_run : box30129_5_gram117_left.bind (run row30129Orientation.signs 1 0x8054) = box30129_5_gram118_run0 :=
  box30129_5_gram118_run0_eq

def box30129_5_gram118 : Tree 12 := .close 1 0x8054
private theorem box30129_5_gram118_checked : box30129_5_gram118.checkToFrom row30129Orientation.signs (fun _ => false) box30129_5_gram117_left = true :=
  Tree.checkToFrom_close_eq box30129_5_gram118_run (by decide +kernel)

private def box30129_5_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_5_gram117_right.bind (run row30129Orientation.signs 13 0xb265658264b842b886b5b265658286b5658286b5b28565828652))).map Grid.toRows)
private def box30129_5_gram119_run0 : Option (Grid 12) := box30129_5_gram119_run0Rows.map Grid.ofRows
private theorem box30129_5_gram119_run0_eq : (box30129_5_gram117_right.bind (run row30129Orientation.signs 13 0xb265658264b842b886b5b265658286b5658286b5b28565828652)) = box30129_5_gram119_run0 := by decide +kernel

private theorem box30129_5_gram119_run : box30129_5_gram117_right.bind (run row30129Orientation.signs 13 0xb265658264b842b886b5b265658286b5658286b5b28565828652) = box30129_5_gram119_run0 :=
  box30129_5_gram119_run0_eq

private def box30129_5_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_5_gram119_run0 0 0 4 5 (183192446181761) false).map Grid.toRows)
private def box30129_5_gram119_left : Option (Grid 12) := box30129_5_gram119_leftRows.map Grid.ofRows
private theorem box30129_5_gram119_left_eq : splitChild? row30129Orientation.signs box30129_5_gram119_run0 0 0 4 5 (183192446181761) false = box30129_5_gram119_left := by decide +kernel

private def box30129_5_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_5_gram119_run0 0 0 4 5 (183192446181761) true).map Grid.toRows)
private def box30129_5_gram119_right : Option (Grid 12) := box30129_5_gram119_rightRows.map Grid.ofRows
private theorem box30129_5_gram119_right_eq : splitChild? row30129Orientation.signs box30129_5_gram119_run0 0 0 4 5 (183192446181761) true = box30129_5_gram119_right := by decide +kernel

private def box30129_5_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_5_gram119_left.bind (run row30129Orientation.signs 19 0x602121b661b56085b165b284b1846184b4826482645281526152805242512185219491544251))).map Grid.toRows)
private def box30129_5_gram120_run0 : Option (Grid 12) := box30129_5_gram120_run0Rows.map Grid.ofRows
private theorem box30129_5_gram120_run0_eq : (box30129_5_gram119_left.bind (run row30129Orientation.signs 19 0x602121b661b56085b165b284b1846184b4826482645281526152805242512185219491544251)) = box30129_5_gram120_run0 := by decide +kernel

private theorem box30129_5_gram120_run : box30129_5_gram119_left.bind (run row30129Orientation.signs 19 0x602121b661b56085b165b284b1846184b4826482645281526152805242512185219491544251) = box30129_5_gram120_run0 :=
  box30129_5_gram120_run0_eq

def box30129_5_gram120 : Tree 12 := .close 19 0x602121b661b56085b165b284b1846184b4826482645281526152805242512185219491544251
private theorem box30129_5_gram120_checked : box30129_5_gram120.checkToFrom row30129Orientation.signs (fun _ => false) box30129_5_gram119_left = true :=
  Tree.checkToFrom_close_eq box30129_5_gram120_run (by decide +kernel)

private def box30129_5_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_5_gram119_right.bind (run row30129Orientation.signs 1 0x8054))).map Grid.toRows)
private def box30129_5_gram121_run0 : Option (Grid 12) := box30129_5_gram121_run0Rows.map Grid.ofRows
private theorem box30129_5_gram121_run0_eq : (box30129_5_gram119_right.bind (run row30129Orientation.signs 1 0x8054)) = box30129_5_gram121_run0 := by decide +kernel

private theorem box30129_5_gram121_run : box30129_5_gram119_right.bind (run row30129Orientation.signs 1 0x8054) = box30129_5_gram121_run0 :=
  box30129_5_gram121_run0_eq

def box30129_5_gram121 : Tree 12 := .close 1 0x8054
private theorem box30129_5_gram121_checked : box30129_5_gram121.checkToFrom row30129Orientation.signs (fun _ => false) box30129_5_gram119_right = true :=
  Tree.checkToFrom_close_eq box30129_5_gram121_run (by decide +kernel)

def box30129_5_gram119 : Tree 12 := .split 13 0xb265658264b842b886b5b265658286b5658286b5b28565828652 4 5 (183192446181761) box30129_5_gram120 box30129_5_gram121
private theorem box30129_5_gram119_checked : box30129_5_gram119.checkToFrom row30129Orientation.signs (fun _ => false) box30129_5_gram117_right = true :=
  Tree.checkToFrom_split_eq box30129_5_gram119_run box30129_5_gram119_left_eq box30129_5_gram119_right_eq box30129_5_gram120_checked box30129_5_gram121_checked

def box30129_5_gram117 : Tree 12 := .split 0 0x0 5 8 (-50321834966579) box30129_5_gram118 box30129_5_gram119
private theorem box30129_5_gram117_checked : box30129_5_gram117.checkToFrom row30129Orientation.signs (fun _ => false) box30129_5_gram113_right = true :=
  Tree.checkToFrom_split_eq box30129_5_gram117_run box30129_5_gram117_left_eq box30129_5_gram117_right_eq box30129_5_gram118_checked box30129_5_gram119_checked

def box30129_5_gram113 : Tree 12 := .split 8 0x5041215040515041b48581a4a4514051 2 8 (-93160502090558) box30129_5_gram114 box30129_5_gram117
private theorem box30129_5_gram113_checked : box30129_5_gram113.checkToFrom row30129Orientation.signs (fun _ => false) box30129_5_gram101_right = true :=
  Tree.checkToFrom_split_eq box30129_5_gram113_run box30129_5_gram113_left_eq box30129_5_gram113_right_eq box30129_5_gram114_checked box30129_5_gram117_checked

def box30129_5_gram101 : Tree 12 := .split 0 0x0 4 5 (160380393783412) box30129_5_gram102 box30129_5_gram113
private theorem box30129_5_gram101_checked : box30129_5_gram101.checkToFrom row30129Orientation.signs (fun _ => false) box30129_5_gram93_right = true :=
  Tree.checkToFrom_split_eq box30129_5_gram101_run box30129_5_gram101_left_eq box30129_5_gram101_right_eq box30129_5_gram102_checked box30129_5_gram113_checked

def box30129_5_gram93 : Tree 12 := .split 0 0x0 5 8 (-81660115695471) box30129_5_gram94 box30129_5_gram101
private theorem box30129_5_gram93_checked : box30129_5_gram93.checkToFrom row30129Orientation.signs (fun _ => false) box30129_5_gram69_right = true :=
  Tree.checkToFrom_split_eq box30129_5_gram93_run box30129_5_gram93_left_eq box30129_5_gram93_right_eq box30129_5_gram94_checked box30129_5_gram101_checked

def box30129_5_gram69 : Tree 12 := .split 2 0xb4855041 2 8 (-130775167587075) box30129_5_gram70 box30129_5_gram93
theorem box30129_5_gram69_checked : box30129_5_gram69.checkToFrom row30129Orientation.signs (fun _ => false) box30129_5_gram1_right = true :=
  Tree.checkToFrom_split_eq box30129_5_gram69_run box30129_5_gram69_left_eq box30129_5_gram69_right_eq box30129_5_gram70_checked box30129_5_gram93_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
