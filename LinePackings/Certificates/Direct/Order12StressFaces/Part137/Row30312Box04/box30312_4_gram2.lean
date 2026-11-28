module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Box04.Bounds

/-! # Gram checks for row 30312 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30312_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_4_gram1_left.bind (run row30312Orientation.signs 15 0xb1a5ba95a975a9b1b5a1ba5191b797b5a1b5b195b5a1b1a9b1a5b195ba75))).map Grid.toRows)
private def box30312_4_gram2_run0 : Option (Grid 12) := box30312_4_gram2_run0Rows.map Grid.ofRows
private theorem box30312_4_gram2_run0_eq : (box30312_4_gram1_left.bind (run row30312Orientation.signs 15 0xb1a5ba95a975a9b1b5a1ba5191b797b5a1b5b195b5a1b1a9b1a5b195ba75)) = box30312_4_gram2_run0 := by decide +kernel

private theorem box30312_4_gram2_run : box30312_4_gram1_left.bind (run row30312Orientation.signs 15 0xb1a5ba95a975a9b1b5a1ba5191b797b5a1b5b195b5a1b1a9b1a5b195ba75) = box30312_4_gram2_run0 :=
  box30312_4_gram2_run0_eq

def box30312_4_gram2 : Tree 12 := .close 15 0xb1a5ba95a975a9b1b5a1ba5191b797b5a1b5b195b5a1b1a9b1a5b195ba75
theorem box30312_4_gram2_checked : box30312_4_gram2.checkToFrom row30312Orientation.signs (fun _ => false) box30312_4_gram1_left = true :=
  Tree.checkToFrom_close_eq box30312_4_gram2_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
