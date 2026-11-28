module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30664Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30664Box11.Bounds

/-! # Gram checks for row 30664 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30664_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_11_gram2_left.bind (run row30664Orientation.signs 9 0xb27676b2b27676b2b27676b2b27676b2b276))).map Grid.toRows)
private def box30664_11_gram3_run0 : Option (Grid 12) := box30664_11_gram3_run0Rows.map Grid.ofRows
private theorem box30664_11_gram3_run0_eq : (box30664_11_gram2_left.bind (run row30664Orientation.signs 9 0xb27676b2b27676b2b27676b2b27676b2b276)) = box30664_11_gram3_run0 := by decide +kernel

private theorem box30664_11_gram3_run : box30664_11_gram2_left.bind (run row30664Orientation.signs 9 0xb27676b2b27676b2b27676b2b27676b2b276) = box30664_11_gram3_run0 :=
  box30664_11_gram3_run0_eq

def box30664_11_gram3 : Tree 12 := .close 9 0xb27676b2b27676b2b27676b2b27676b2b276
theorem box30664_11_gram3_checked : box30664_11_gram3.checkToFrom row30664Orientation.signs (fun _ => false) box30664_11_gram2_left = true :=
  Tree.checkToFrom_close_eq box30664_11_gram3_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
