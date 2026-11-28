module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box07.Bounds

/-! # Gram checks for row 12133 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12133_7_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram2_right.bind (run row12133Orientation.signs 32 0xb420421042b6b276b084b05272b14081b271b731803121b0b54084b964b954b8b498509864a781b4b184b084908474b1408184b9b49881b484b9b4989041b731403184b9b498b19891844381))).map Grid.toRows)
private def box12133_7_gram74_run0 : Option (Grid 12) := box12133_7_gram74_run0Rows.map Grid.ofRows
private theorem box12133_7_gram74_run0_eq : (box12133_7_gram2_right.bind (run row12133Orientation.signs 32 0xb420421042b6b276b084b05272b14081b271b731803121b0b54084b964b954b8b498509864a781b4b184b084908474b1408184b9b49881b484b9b4989041b731403184b9b498b19891844381)) = box12133_7_gram74_run0 := by decide +kernel

private def box12133_7_gram74_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram74_run0.bind (run row12133Orientation.signs 6 0xb420421042b6b276b084b052))).map Grid.toRows)
private def box12133_7_gram74_run32 : Option (Grid 12) := box12133_7_gram74_run32Rows.map Grid.ofRows
private theorem box12133_7_gram74_run32_eq : (box12133_7_gram74_run0.bind (run row12133Orientation.signs 6 0xb420421042b6b276b084b052)) = box12133_7_gram74_run32 := by decide +kernel

private theorem box12133_7_gram74_run : box12133_7_gram2_right.bind (run row12133Orientation.signs 38 0xb420421042b6b276b084b05272b14081b271b731803121b0b54084b964b954b8b498509864a781b4b184b084908474b1408184b9b49881b484b9b4989041b731403184b9b498b19891844381) = box12133_7_gram74_run32 :=
  run_from_eq row12133Orientation.signs 32 6 0xb420421042b6b276b084b05272b14081b271b731803121b0b54084b964b954b8b498509864a781b4b184b084908474b1408184b9b49881b484b9b4989041b731403184b9b498b19891844381 box12133_7_gram74_run0_eq (box12133_7_gram74_run32_eq)

def box12133_7_gram74 : Tree 12 := .close 38 0xb420421042b6b276b084b05272b14081b271b731803121b0b54084b964b954b8b498509864a781b4b184b084908474b1408184b9b49881b484b9b4989041b731403184b9b498b19891844381
theorem box12133_7_gram74_checked : box12133_7_gram74.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram2_right = true :=
  Tree.checkToFrom_close_eq box12133_7_gram74_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
