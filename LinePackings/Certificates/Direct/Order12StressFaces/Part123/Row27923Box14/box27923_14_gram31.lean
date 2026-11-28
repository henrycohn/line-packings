module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27923Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27923Box14.Bounds

/-! # Gram checks for row 27923 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27923_14_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_14_gram9_right.bind (run row27923Orientation.signs 2 0x51745471))).map Grid.toRows)
private def box27923_14_gram31_run0 : Option (Grid 12) := box27923_14_gram31_run0Rows.map Grid.ofRows
private theorem box27923_14_gram31_run0_eq : (box27923_14_gram9_right.bind (run row27923Orientation.signs 2 0x51745471)) = box27923_14_gram31_run0 := by decide +kernel

private theorem box27923_14_gram31_run : box27923_14_gram9_right.bind (run row27923Orientation.signs 2 0x51745471) = box27923_14_gram31_run0 :=
  box27923_14_gram31_run0_eq

def box27923_14_gram31 : Tree 12 := .close 2 0x51745471
theorem box27923_14_gram31_checked : box27923_14_gram31.checkToFrom row27923Orientation.signs (fun _ => false) box27923_14_gram9_right = true :=
  Tree.checkToFrom_close_eq box27923_14_gram31_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
