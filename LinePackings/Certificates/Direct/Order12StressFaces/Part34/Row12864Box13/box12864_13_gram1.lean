module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12864Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12864Box13.Bounds

/-! # Gram checks for row 12864 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12864_13_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_13_gram0_left.bind (run row12864Orientation.signs 6 0x42ba403143b6429663b465a4))).map Grid.toRows)
private def box12864_13_gram1_run0 : Option (Grid 12) := box12864_13_gram1_run0Rows.map Grid.ofRows
private theorem box12864_13_gram1_run0_eq : (box12864_13_gram0_left.bind (run row12864Orientation.signs 6 0x42ba403143b6429663b465a4)) = box12864_13_gram1_run0 := by decide +kernel

private theorem box12864_13_gram1_run : box12864_13_gram0_left.bind (run row12864Orientation.signs 6 0x42ba403143b6429663b465a4) = box12864_13_gram1_run0 :=
  box12864_13_gram1_run0_eq

private def box12864_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_13_gram1_run0 0 0 5 6 (75523603526425) false).map Grid.toRows)
private def box12864_13_gram1_left : Option (Grid 12) := box12864_13_gram1_leftRows.map Grid.ofRows
private theorem box12864_13_gram1_left_eq : splitChild? row12864Orientation.signs box12864_13_gram1_run0 0 0 5 6 (75523603526425) false = box12864_13_gram1_left := by decide +kernel

private def box12864_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_13_gram1_run0 0 0 5 6 (75523603526425) true).map Grid.toRows)
private def box12864_13_gram1_right : Option (Grid 12) := box12864_13_gram1_rightRows.map Grid.ofRows
private theorem box12864_13_gram1_right_eq : splitChild? row12864Orientation.signs box12864_13_gram1_run0 0 0 5 6 (75523603526425) true = box12864_13_gram1_right := by decide +kernel

private def box12864_13_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_13_gram1_left.bind (run row12864Orientation.signs 32 0x3120326563b421945364645365b291a25362a942b342324042ba43b7a2b5b4a5ba757465b265426575a4a9645364a6b265b264b2ba427465b265426565b2b265))).map Grid.toRows)
private def box12864_13_gram2_run0 : Option (Grid 12) := box12864_13_gram2_run0Rows.map Grid.ofRows
private theorem box12864_13_gram2_run0_eq : (box12864_13_gram1_left.bind (run row12864Orientation.signs 32 0x3120326563b421945364645365b291a25362a942b342324042ba43b7a2b5b4a5ba757465b265426575a4a9645364a6b265b264b2ba427465b265426565b2b265)) = box12864_13_gram2_run0 := by decide +kernel

private theorem box12864_13_gram2_run : box12864_13_gram1_left.bind (run row12864Orientation.signs 32 0x3120326563b421945364645365b291a25362a942b342324042ba43b7a2b5b4a5ba757465b265426575a4a9645364a6b265b264b2ba427465b265426565b2b265) = box12864_13_gram2_run0 :=
  box12864_13_gram2_run0_eq

def box12864_13_gram2 : Tree 12 := .close 32 0x3120326563b421945364645365b291a25362a942b342324042ba43b7a2b5b4a5ba757465b265426575a4a9645364a6b265b264b2ba427465b265426565b2b265
private theorem box12864_13_gram2_checked : box12864_13_gram2.checkToFrom row12864Orientation.signs (fun _ => false) box12864_13_gram1_left = true :=
  Tree.checkToFrom_close_eq box12864_13_gram2_run (by decide +kernel)

private def box12864_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_13_gram1_right.bind (run row12864Orientation.signs 10 0x6352324043b763757465426565a4756453646452))).map Grid.toRows)
private def box12864_13_gram3_run0 : Option (Grid 12) := box12864_13_gram3_run0Rows.map Grid.ofRows
private theorem box12864_13_gram3_run0_eq : (box12864_13_gram1_right.bind (run row12864Orientation.signs 10 0x6352324043b763757465426565a4756453646452)) = box12864_13_gram3_run0 := by decide +kernel

private theorem box12864_13_gram3_run : box12864_13_gram1_right.bind (run row12864Orientation.signs 10 0x6352324043b763757465426565a4756453646452) = box12864_13_gram3_run0 :=
  box12864_13_gram3_run0_eq

def box12864_13_gram3 : Tree 12 := .close 10 0x6352324043b763757465426565a4756453646452
private theorem box12864_13_gram3_checked : box12864_13_gram3.checkToFrom row12864Orientation.signs (fun _ => false) box12864_13_gram1_right = true :=
  Tree.checkToFrom_close_eq box12864_13_gram3_run (by decide +kernel)

def box12864_13_gram1 : Tree 12 := .split 6 0x42ba403143b6429663b465a4 5 6 (75523603526425) box12864_13_gram2 box12864_13_gram3
theorem box12864_13_gram1_checked : box12864_13_gram1.checkToFrom row12864Orientation.signs (fun _ => false) box12864_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box12864_13_gram1_run box12864_13_gram1_left_eq box12864_13_gram1_right_eq box12864_13_gram2_checked box12864_13_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
