module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box15.Bounds

/-! # Gram checks for row 27919 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27919_15_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_15_gram135_right.bind (run row27919Orientation.signs 2 0x51745471))).map Grid.toRows)
private def box27919_15_gram181_run0 : Option (Grid 12) := box27919_15_gram181_run0Rows.map Grid.ofRows
private theorem box27919_15_gram181_run0_eq : (box27919_15_gram135_right.bind (run row27919Orientation.signs 2 0x51745471)) = box27919_15_gram181_run0 := by decide +kernel

private theorem box27919_15_gram181_run : box27919_15_gram135_right.bind (run row27919Orientation.signs 2 0x51745471) = box27919_15_gram181_run0 :=
  box27919_15_gram181_run0_eq

def box27919_15_gram181 : Tree 12 := .close 2 0x51745471
theorem box27919_15_gram181_checked : box27919_15_gram181.checkToFrom row27919Orientation.signs (fun _ => false) box27919_15_gram135_right = true :=
  Tree.checkToFrom_close_eq box27919_15_gram181_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
