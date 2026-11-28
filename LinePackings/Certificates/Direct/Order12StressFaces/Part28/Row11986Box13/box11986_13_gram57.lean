module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11986Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11986Box13.Bounds

/-! # Gram checks for row 11986 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box11986_13_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_13_gram37_right.bind (run row11986Orientation.signs 1 0x5130))).map Grid.toRows)
private def box11986_13_gram57_run0 : Option (Grid 12) := box11986_13_gram57_run0Rows.map Grid.ofRows
private theorem box11986_13_gram57_run0_eq : (box11986_13_gram37_right.bind (run row11986Orientation.signs 1 0x5130)) = box11986_13_gram57_run0 := by decide +kernel

private theorem box11986_13_gram57_run : box11986_13_gram37_right.bind (run row11986Orientation.signs 1 0x5130) = box11986_13_gram57_run0 :=
  box11986_13_gram57_run0_eq

def box11986_13_gram57 : Tree 12 := .close 1 0x5130
theorem box11986_13_gram57_checked : box11986_13_gram57.checkToFrom row11986Orientation.signs (fun _ => false) box11986_13_gram37_right = true :=
  Tree.checkToFrom_close_eq box11986_13_gram57_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
