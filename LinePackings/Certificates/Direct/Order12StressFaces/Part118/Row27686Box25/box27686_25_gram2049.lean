module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box25.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box25.Bounds

/-! # Gram checks for row 27686 on coherence interval 25

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_25_gram2049_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2048_left.bind (run row27686Orientation.signs 9 0xa17575a1753171a5a17575a1753171a57531))).map Grid.toRows)
private def box27686_25_gram2049_run0 : Option (Grid 12) := box27686_25_gram2049_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2049_run0_eq : (box27686_25_gram2048_left.bind (run row27686Orientation.signs 9 0xa17575a1753171a5a17575a1753171a57531)) = box27686_25_gram2049_run0 := by decide +kernel

private theorem box27686_25_gram2049_run : box27686_25_gram2048_left.bind (run row27686Orientation.signs 9 0xa17575a1753171a5a17575a1753171a57531) = box27686_25_gram2049_run0 :=
  box27686_25_gram2049_run0_eq

def box27686_25_gram2049 : Tree 12 := .close 9 0xa17575a1753171a5a17575a1753171a57531
theorem box27686_25_gram2049_checked : box27686_25_gram2049.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2048_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram2049_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
