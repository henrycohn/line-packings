module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Box10.Bounds

/-! # Gram checks for row 27924 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27924_10_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_10_gram15_right.bind (run row27924Orientation.signs 4 0x5174547171545471))).map Grid.toRows)
private def box27924_10_gram57_run0 : Option (Grid 12) := box27924_10_gram57_run0Rows.map Grid.ofRows
private theorem box27924_10_gram57_run0_eq : (box27924_10_gram15_right.bind (run row27924Orientation.signs 4 0x5174547171545471)) = box27924_10_gram57_run0 := by decide +kernel

private theorem box27924_10_gram57_run : box27924_10_gram15_right.bind (run row27924Orientation.signs 4 0x5174547171545471) = box27924_10_gram57_run0 :=
  box27924_10_gram57_run0_eq

def box27924_10_gram57 : Tree 12 := .close 4 0x5174547171545471
theorem box27924_10_gram57_checked : box27924_10_gram57.checkToFrom row27924Orientation.signs (fun _ => false) box27924_10_gram15_right = true :=
  Tree.checkToFrom_close_eq box27924_10_gram57_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
