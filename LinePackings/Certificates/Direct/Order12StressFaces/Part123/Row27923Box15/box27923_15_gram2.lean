module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27923Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27923Box15.Bounds

/-! # Gram checks for row 27923 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27923_15_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_15_gram1_left.bind (run row27923Orientation.signs 3 0x312032b88271))).map Grid.toRows)
private def box27923_15_gram2_run0 : Option (Grid 12) := box27923_15_gram2_run0Rows.map Grid.ofRows
private theorem box27923_15_gram2_run0_eq : (box27923_15_gram1_left.bind (run row27923Orientation.signs 3 0x312032b88271)) = box27923_15_gram2_run0 := by decide +kernel

private theorem box27923_15_gram2_run : box27923_15_gram1_left.bind (run row27923Orientation.signs 3 0x312032b88271) = box27923_15_gram2_run0 :=
  box27923_15_gram2_run0_eq

def box27923_15_gram2 : Tree 12 := .close 3 0x312032b88271
theorem box27923_15_gram2_checked : box27923_15_gram2.checkToFrom row27923Orientation.signs (fun _ => false) box27923_15_gram1_left = true :=
  Tree.checkToFrom_close_eq box27923_15_gram2_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
