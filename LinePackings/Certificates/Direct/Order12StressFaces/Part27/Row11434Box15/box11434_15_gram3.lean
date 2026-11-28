module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11434Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11434Box15.Bounds

/-! # Gram checks for row 11434 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box11434_15_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_15_gram2_left.bind (run row11434Orientation.signs 2 0xa652a265))).map Grid.toRows)
private def box11434_15_gram3_run0 : Option (Grid 12) := box11434_15_gram3_run0Rows.map Grid.ofRows
private theorem box11434_15_gram3_run0_eq : (box11434_15_gram2_left.bind (run row11434Orientation.signs 2 0xa652a265)) = box11434_15_gram3_run0 := by decide +kernel

private theorem box11434_15_gram3_run : box11434_15_gram2_left.bind (run row11434Orientation.signs 2 0xa652a265) = box11434_15_gram3_run0 :=
  box11434_15_gram3_run0_eq

def box11434_15_gram3 : Tree 12 := .close 2 0xa652a265
theorem box11434_15_gram3_checked : box11434_15_gram3.checkToFrom row11434Orientation.signs (fun _ => false) box11434_15_gram2_left = true :=
  Tree.checkToFrom_close_eq box11434_15_gram3_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
