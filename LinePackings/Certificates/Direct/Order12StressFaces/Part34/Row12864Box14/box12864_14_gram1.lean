module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12864Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12864Box14.Bounds

/-! # Gram checks for row 12864 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12864_14_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_14_gram0_left.bind (run row12864Orientation.signs 32 0x42ba74a5ba7561b475a465a4b1a2b264ba42a67142ba74a5ba7561b475a4b264b1a2ba4242ba74a5ba75b264b46363b475a4b463ba42213042ba74a5ba7563b475a4324074a5403174b643b64296))).map Grid.toRows)
private def box12864_14_gram1_run0 : Option (Grid 12) := box12864_14_gram1_run0Rows.map Grid.ofRows
private theorem box12864_14_gram1_run0_eq : (box12864_14_gram0_left.bind (run row12864Orientation.signs 32 0x42ba74a5ba7561b475a465a4b1a2b264ba42a67142ba74a5ba7561b475a4b264b1a2ba4242ba74a5ba75b264b46363b475a4b463ba42213042ba74a5ba7563b475a4324074a5403174b643b64296)) = box12864_14_gram1_run0 := by decide +kernel

private def box12864_14_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_14_gram1_run0.bind (run row12864Orientation.signs 7 0x42ba74a5ba7561b475a465a4b1a2))).map Grid.toRows)
private def box12864_14_gram1_run32 : Option (Grid 12) := box12864_14_gram1_run32Rows.map Grid.ofRows
private theorem box12864_14_gram1_run32_eq : (box12864_14_gram1_run0.bind (run row12864Orientation.signs 7 0x42ba74a5ba7561b475a465a4b1a2)) = box12864_14_gram1_run32 := by decide +kernel

private theorem box12864_14_gram1_run : box12864_14_gram0_left.bind (run row12864Orientation.signs 39 0x42ba74a5ba7561b475a465a4b1a2b264ba42a67142ba74a5ba7561b475a4b264b1a2ba4242ba74a5ba75b264b46363b475a4b463ba42213042ba74a5ba7563b475a4324074a5403174b643b64296) = box12864_14_gram1_run32 :=
  run_from_eq row12864Orientation.signs 32 7 0x42ba74a5ba7561b475a465a4b1a2b264ba42a67142ba74a5ba7561b475a4b264b1a2ba4242ba74a5ba75b264b46363b475a4b463ba42213042ba74a5ba7563b475a4324074a5403174b643b64296 box12864_14_gram1_run0_eq (box12864_14_gram1_run32_eq)

private def box12864_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_14_gram1_run32 0 0 5 6 (74615039751145) false).map Grid.toRows)
private def box12864_14_gram1_left : Option (Grid 12) := box12864_14_gram1_leftRows.map Grid.ofRows
private theorem box12864_14_gram1_left_eq : splitChild? row12864Orientation.signs box12864_14_gram1_run32 0 0 5 6 (74615039751145) false = box12864_14_gram1_left := by decide +kernel

private def box12864_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_14_gram1_run32 0 0 5 6 (74615039751145) true).map Grid.toRows)
private def box12864_14_gram1_right : Option (Grid 12) := box12864_14_gram1_rightRows.map Grid.ofRows
private theorem box12864_14_gram1_right_eq : splitChild? row12864Orientation.signs box12864_14_gram1_run32 0 0 5 6 (74615039751145) true = box12864_14_gram1_right := by decide +kernel

private def box12864_14_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_14_gram1_left.bind (run row12864Orientation.signs 16 0x312021a9a2b53265a9645364a65465b264b25362ba423240b265426565b2b265))).map Grid.toRows)
private def box12864_14_gram2_run0 : Option (Grid 12) := box12864_14_gram2_run0Rows.map Grid.ofRows
private theorem box12864_14_gram2_run0_eq : (box12864_14_gram1_left.bind (run row12864Orientation.signs 16 0x312021a9a2b53265a9645364a65465b264b25362ba423240b265426565b2b265)) = box12864_14_gram2_run0 := by decide +kernel

private theorem box12864_14_gram2_run : box12864_14_gram1_left.bind (run row12864Orientation.signs 16 0x312021a9a2b53265a9645364a65465b264b25362ba423240b265426565b2b265) = box12864_14_gram2_run0 :=
  box12864_14_gram2_run0_eq

def box12864_14_gram2 : Tree 12 := .close 16 0x312021a9a2b53265a9645364a65465b264b25362ba423240b265426565b2b265
private theorem box12864_14_gram2_checked : box12864_14_gram2.checkToFrom row12864Orientation.signs (fun _ => false) box12864_14_gram1_left = true :=
  Tree.checkToFrom_close_eq box12864_14_gram2_run (by decide +kernel)

private def box12864_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_14_gram1_right.bind (run row12864Orientation.signs 12 0x3241213042baba75326565a47564536453626452ba42a671))).map Grid.toRows)
private def box12864_14_gram3_run0 : Option (Grid 12) := box12864_14_gram3_run0Rows.map Grid.ofRows
private theorem box12864_14_gram3_run0_eq : (box12864_14_gram1_right.bind (run row12864Orientation.signs 12 0x3241213042baba75326565a47564536453626452ba42a671)) = box12864_14_gram3_run0 := by decide +kernel

private theorem box12864_14_gram3_run : box12864_14_gram1_right.bind (run row12864Orientation.signs 12 0x3241213042baba75326565a47564536453626452ba42a671) = box12864_14_gram3_run0 :=
  box12864_14_gram3_run0_eq

def box12864_14_gram3 : Tree 12 := .close 12 0x3241213042baba75326565a47564536453626452ba42a671
private theorem box12864_14_gram3_checked : box12864_14_gram3.checkToFrom row12864Orientation.signs (fun _ => false) box12864_14_gram1_right = true :=
  Tree.checkToFrom_close_eq box12864_14_gram3_run (by decide +kernel)

def box12864_14_gram1 : Tree 12 := .split 39 0x42ba74a5ba7561b475a465a4b1a2b264ba42a67142ba74a5ba7561b475a4b264b1a2ba4242ba74a5ba75b264b46363b475a4b463ba42213042ba74a5ba7563b475a4324074a5403174b643b64296 5 6 (74615039751145) box12864_14_gram2 box12864_14_gram3
theorem box12864_14_gram1_checked : box12864_14_gram1.checkToFrom row12864Orientation.signs (fun _ => false) box12864_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box12864_14_gram1_run box12864_14_gram1_left_eq box12864_14_gram1_right_eq box12864_14_gram2_checked box12864_14_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
