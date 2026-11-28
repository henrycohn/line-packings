module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Box11.Bounds

/-! # Gram checks for row 27688 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27688_11_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_11_gram16_right.bind (run row27688Orientation.signs 10 0x328732858275527475a352a37583827373a8a387))).map Grid.toRows)
private def box27688_11_gram84_run0 : Option (Grid 12) := box27688_11_gram84_run0Rows.map Grid.ofRows
private theorem box27688_11_gram84_run0_eq : (box27688_11_gram16_right.bind (run row27688Orientation.signs 10 0x328732858275527475a352a37583827373a8a387)) = box27688_11_gram84_run0 := by decide +kernel

private theorem box27688_11_gram84_run : box27688_11_gram16_right.bind (run row27688Orientation.signs 10 0x328732858275527475a352a37583827373a8a387) = box27688_11_gram84_run0 :=
  box27688_11_gram84_run0_eq

def box27688_11_gram84 : Tree 12 := .close 10 0x328732858275527475a352a37583827373a8a387
theorem box27688_11_gram84_checked : box27688_11_gram84.checkToFrom row27688Orientation.signs (fun _ => false) box27688_11_gram16_right = true :=
  Tree.checkToFrom_close_eq box27688_11_gram84_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
