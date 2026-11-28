module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box09.Bounds

/-! # Gram checks for row 27919 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27919_9_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram85_right.bind (run row27919Orientation.signs 11 0x54717154547171545471715454717154547171545471))).map Grid.toRows)
private def box27919_9_gram143_run0 : Option (Grid 12) := box27919_9_gram143_run0Rows.map Grid.ofRows
private theorem box27919_9_gram143_run0_eq : (box27919_9_gram85_right.bind (run row27919Orientation.signs 11 0x54717154547171545471715454717154547171545471)) = box27919_9_gram143_run0 := by decide +kernel

private theorem box27919_9_gram143_run : box27919_9_gram85_right.bind (run row27919Orientation.signs 11 0x54717154547171545471715454717154547171545471) = box27919_9_gram143_run0 :=
  box27919_9_gram143_run0_eq

def box27919_9_gram143 : Tree 12 := .close 11 0x54717154547171545471715454717154547171545471
theorem box27919_9_gram143_checked : box27919_9_gram143.checkToFrom row27919Orientation.signs (fun _ => false) box27919_9_gram85_right = true :=
  Tree.checkToFrom_close_eq box27919_9_gram143_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
