module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11133Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11133Box14.Bounds

/-! # Gram checks for row 11133 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box11133_14_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_14_gram1_right.bind (run row11133Orientation.signs 1 0x3041))).map Grid.toRows)
private def box11133_14_gram57_run0 : Option (Grid 12) := box11133_14_gram57_run0Rows.map Grid.ofRows
private theorem box11133_14_gram57_run0_eq : (box11133_14_gram1_right.bind (run row11133Orientation.signs 1 0x3041)) = box11133_14_gram57_run0 := by decide +kernel

private theorem box11133_14_gram57_run : box11133_14_gram1_right.bind (run row11133Orientation.signs 1 0x3041) = box11133_14_gram57_run0 :=
  box11133_14_gram57_run0_eq

def box11133_14_gram57 : Tree 12 := .close 1 0x3041
theorem box11133_14_gram57_checked : box11133_14_gram57.checkToFrom row11133Orientation.signs (fun _ => false) box11133_14_gram1_right = true :=
  Tree.checkToFrom_close_eq box11133_14_gram57_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
