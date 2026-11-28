module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Box14.Bounds

/-! # Gram checks for row 11104 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box11104_14_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_14_gram1_right.bind (run row11104Orientation.signs 1 0x3041))).map Grid.toRows)
private def box11104_14_gram113_run0 : Option (Grid 12) := box11104_14_gram113_run0Rows.map Grid.ofRows
private theorem box11104_14_gram113_run0_eq : (box11104_14_gram1_right.bind (run row11104Orientation.signs 1 0x3041)) = box11104_14_gram113_run0 := by decide +kernel

private theorem box11104_14_gram113_run : box11104_14_gram1_right.bind (run row11104Orientation.signs 1 0x3041) = box11104_14_gram113_run0 :=
  box11104_14_gram113_run0_eq

def box11104_14_gram113 : Tree 12 := .close 1 0x3041
theorem box11104_14_gram113_checked : box11104_14_gram113.checkToFrom row11104Orientation.signs (fun _ => false) box11104_14_gram1_right = true :=
  Tree.checkToFrom_close_eq box11104_14_gram113_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
