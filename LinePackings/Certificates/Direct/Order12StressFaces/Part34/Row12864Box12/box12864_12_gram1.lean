module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12864Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12864Box12.Bounds

/-! # Gram checks for row 12864 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12864_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_12_gram0_left.bind (run row12864Orientation.signs 7 0x42ba403143b6429663b465a4b264))).map Grid.toRows)
private def box12864_12_gram1_run0 : Option (Grid 12) := box12864_12_gram1_run0Rows.map Grid.ofRows
private theorem box12864_12_gram1_run0_eq : (box12864_12_gram0_left.bind (run row12864Orientation.signs 7 0x42ba403143b6429663b465a4b264)) = box12864_12_gram1_run0 := by decide +kernel

private theorem box12864_12_gram1_run : box12864_12_gram0_left.bind (run row12864Orientation.signs 7 0x42ba403143b6429663b465a4b264) = box12864_12_gram1_run0 :=
  box12864_12_gram1_run0_eq

private def box12864_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_12_gram1_run0 0 0 5 6 (75698943113072) false).map Grid.toRows)
private def box12864_12_gram1_left : Option (Grid 12) := box12864_12_gram1_leftRows.map Grid.ofRows
private theorem box12864_12_gram1_left_eq : splitChild? row12864Orientation.signs box12864_12_gram1_run0 0 0 5 6 (75698943113072) false = box12864_12_gram1_left := by decide +kernel

private def box12864_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_12_gram1_run0 0 0 5 6 (75698943113072) true).map Grid.toRows)
private def box12864_12_gram1_right : Option (Grid 12) := box12864_12_gram1_rightRows.map Grid.ofRows
private theorem box12864_12_gram1_right_eq : splitChild? row12864Orientation.signs box12864_12_gram1_run0 0 0 5 6 (75698943113072) true = box12864_12_gram1_right := by decide +kernel

private def box12864_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_12_gram1_left.bind (run row12864Orientation.signs 32 0x40b88496b4a5ba7586b475a48694645365b25362ba42b0424031432184b02130321042ba84b7b4a574a5ba757465b265426563b475a42194536465b264b291a2ba42a942b0424031213042ba43b7a2b5b4a574a5ba757465b265426575a4a964a6b265b264b2ba4232407465b265426565b2b265))).map Grid.toRows)
private def box12864_12_gram2_run0 : Option (Grid 12) := box12864_12_gram2_run0Rows.map Grid.ofRows
private theorem box12864_12_gram2_run0_eq : (box12864_12_gram1_left.bind (run row12864Orientation.signs 32 0x40b88496b4a5ba7586b475a48694645365b25362ba42b0424031432184b02130321042ba84b7b4a574a5ba757465b265426563b475a42194536465b264b291a2ba42a942b0424031213042ba43b7a2b5b4a574a5ba757465b265426575a4a964a6b265b264b2ba4232407465b265426565b2b265)) = box12864_12_gram2_run0 := by decide +kernel

private def box12864_12_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_12_gram2_run0.bind (run row12864Orientation.signs 26 0x40b88496b4a5ba7586b475a48694645365b25362ba42b0424031432184b02130321042ba84b7b4a574a5ba757465b265426563b4))).map Grid.toRows)
private def box12864_12_gram2_run32 : Option (Grid 12) := box12864_12_gram2_run32Rows.map Grid.ofRows
private theorem box12864_12_gram2_run32_eq : (box12864_12_gram2_run0.bind (run row12864Orientation.signs 26 0x40b88496b4a5ba7586b475a48694645365b25362ba42b0424031432184b02130321042ba84b7b4a574a5ba757465b265426563b4)) = box12864_12_gram2_run32 := by decide +kernel

private theorem box12864_12_gram2_run : box12864_12_gram1_left.bind (run row12864Orientation.signs 58 0x40b88496b4a5ba7586b475a48694645365b25362ba42b0424031432184b02130321042ba84b7b4a574a5ba757465b265426563b475a42194536465b264b291a2ba42a942b0424031213042ba43b7a2b5b4a574a5ba757465b265426575a4a964a6b265b264b2ba4232407465b265426565b2b265) = box12864_12_gram2_run32 :=
  run_from_eq row12864Orientation.signs 32 26 0x40b88496b4a5ba7586b475a48694645365b25362ba42b0424031432184b02130321042ba84b7b4a574a5ba757465b265426563b475a42194536465b264b291a2ba42a942b0424031213042ba43b7a2b5b4a574a5ba757465b265426575a4a964a6b265b264b2ba4232407465b265426565b2b265 box12864_12_gram2_run0_eq (box12864_12_gram2_run32_eq)

def box12864_12_gram2 : Tree 12 := .close 58 0x40b88496b4a5ba7586b475a48694645365b25362ba42b0424031432184b02130321042ba84b7b4a574a5ba757465b265426563b475a42194536465b264b291a2ba42a942b0424031213042ba43b7a2b5b4a574a5ba757465b265426575a4a964a6b265b264b2ba4232407465b265426565b2b265
private theorem box12864_12_gram2_checked : box12864_12_gram2.checkToFrom row12864Orientation.signs (fun _ => false) box12864_12_gram1_left = true :=
  Tree.checkToFrom_close_eq box12864_12_gram2_run (by decide +kernel)

private def box12864_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_12_gram1_right.bind (run row12864Orientation.signs 17 0x326553646354645365435362324042ba43b7ba757465426565a4756453646452ba42))).map Grid.toRows)
private def box12864_12_gram3_run0 : Option (Grid 12) := box12864_12_gram3_run0Rows.map Grid.ofRows
private theorem box12864_12_gram3_run0_eq : (box12864_12_gram1_right.bind (run row12864Orientation.signs 17 0x326553646354645365435362324042ba43b7ba757465426565a4756453646452ba42)) = box12864_12_gram3_run0 := by decide +kernel

private theorem box12864_12_gram3_run : box12864_12_gram1_right.bind (run row12864Orientation.signs 17 0x326553646354645365435362324042ba43b7ba757465426565a4756453646452ba42) = box12864_12_gram3_run0 :=
  box12864_12_gram3_run0_eq

def box12864_12_gram3 : Tree 12 := .close 17 0x326553646354645365435362324042ba43b7ba757465426565a4756453646452ba42
private theorem box12864_12_gram3_checked : box12864_12_gram3.checkToFrom row12864Orientation.signs (fun _ => false) box12864_12_gram1_right = true :=
  Tree.checkToFrom_close_eq box12864_12_gram3_run (by decide +kernel)

def box12864_12_gram1 : Tree 12 := .split 7 0x42ba403143b6429663b465a4b264 5 6 (75698943113072) box12864_12_gram2 box12864_12_gram3
theorem box12864_12_gram1_checked : box12864_12_gram1.checkToFrom row12864Orientation.signs (fun _ => false) box12864_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box12864_12_gram1_run box12864_12_gram1_left_eq box12864_12_gram1_right_eq box12864_12_gram2_checked box12864_12_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
