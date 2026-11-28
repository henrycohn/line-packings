module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11156Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11156Box10.Bounds

/-! # Gram checks for row 11156 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box11156_10_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_10_gram1_right.bind (run row11156Orientation.signs 1 0x3041))).map Grid.toRows)
private def box11156_10_gram49_run0 : Option (Grid 12) := box11156_10_gram49_run0Rows.map Grid.ofRows
private theorem box11156_10_gram49_run0_eq : (box11156_10_gram1_right.bind (run row11156Orientation.signs 1 0x3041)) = box11156_10_gram49_run0 := by decide +kernel

private theorem box11156_10_gram49_run : box11156_10_gram1_right.bind (run row11156Orientation.signs 1 0x3041) = box11156_10_gram49_run0 :=
  box11156_10_gram49_run0_eq

def box11156_10_gram49 : Tree 12 := .close 1 0x3041
theorem box11156_10_gram49_checked : box11156_10_gram49.checkToFrom row11156Orientation.signs (fun _ => false) box11156_10_gram1_right = true :=
  Tree.checkToFrom_close_eq box11156_10_gram49_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
