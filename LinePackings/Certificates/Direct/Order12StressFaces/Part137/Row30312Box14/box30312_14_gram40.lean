module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Box14.Bounds

/-! # Gram checks for row 30312 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30312_14_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_14_gram10_right.bind (run row30312Orientation.signs 2 0x95b797b5))).map Grid.toRows)
private def box30312_14_gram40_run0 : Option (Grid 12) := box30312_14_gram40_run0Rows.map Grid.ofRows
private theorem box30312_14_gram40_run0_eq : (box30312_14_gram10_right.bind (run row30312Orientation.signs 2 0x95b797b5)) = box30312_14_gram40_run0 := by decide +kernel

private theorem box30312_14_gram40_run : box30312_14_gram10_right.bind (run row30312Orientation.signs 2 0x95b797b5) = box30312_14_gram40_run0 :=
  box30312_14_gram40_run0_eq

def box30312_14_gram40 : Tree 12 := .close 2 0x95b797b5
theorem box30312_14_gram40_checked : box30312_14_gram40.checkToFrom row30312Orientation.signs (fun _ => false) box30312_14_gram10_right = true :=
  Tree.checkToFrom_close_eq box30312_14_gram40_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
