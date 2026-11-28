module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Box12.Bounds

/-! # Gram checks for row 30312 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30312_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_12_gram1_left.bind (run row30312Orientation.signs 12 0xa1b9a1b5b195a975a7b1b5a1ba51b1a991b7b1a5b195ba75))).map Grid.toRows)
private def box30312_12_gram2_run0 : Option (Grid 12) := box30312_12_gram2_run0Rows.map Grid.ofRows
private theorem box30312_12_gram2_run0_eq : (box30312_12_gram1_left.bind (run row30312Orientation.signs 12 0xa1b9a1b5b195a975a7b1b5a1ba51b1a991b7b1a5b195ba75)) = box30312_12_gram2_run0 := by decide +kernel

private theorem box30312_12_gram2_run : box30312_12_gram1_left.bind (run row30312Orientation.signs 12 0xa1b9a1b5b195a975a7b1b5a1ba51b1a991b7b1a5b195ba75) = box30312_12_gram2_run0 :=
  box30312_12_gram2_run0_eq

def box30312_12_gram2 : Tree 12 := .close 12 0xa1b9a1b5b195a975a7b1b5a1ba51b1a991b7b1a5b195ba75
theorem box30312_12_gram2_checked : box30312_12_gram2.checkToFrom row30312Orientation.signs (fun _ => false) box30312_12_gram1_left = true :=
  Tree.checkToFrom_close_eq box30312_12_gram2_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
