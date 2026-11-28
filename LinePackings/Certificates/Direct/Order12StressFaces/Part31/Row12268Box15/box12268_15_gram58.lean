module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12268Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12268Box15.Bounds

/-! # Gram checks for row 12268 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12268_15_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_15_gram24_right.bind (run row12268Orientation.signs 2 0xa6b7a7b6))).map Grid.toRows)
private def box12268_15_gram58_run0 : Option (Grid 12) := box12268_15_gram58_run0Rows.map Grid.ofRows
private theorem box12268_15_gram58_run0_eq : (box12268_15_gram24_right.bind (run row12268Orientation.signs 2 0xa6b7a7b6)) = box12268_15_gram58_run0 := by decide +kernel

private theorem box12268_15_gram58_run : box12268_15_gram24_right.bind (run row12268Orientation.signs 2 0xa6b7a7b6) = box12268_15_gram58_run0 :=
  box12268_15_gram58_run0_eq

def box12268_15_gram58 : Tree 12 := .close 2 0xa6b7a7b6
theorem box12268_15_gram58_checked : box12268_15_gram58.checkToFrom row12268Orientation.signs (fun _ => false) box12268_15_gram24_right = true :=
  Tree.checkToFrom_close_eq box12268_15_gram58_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
