module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27696Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27696Box13.Bounds

/-! # Gram checks for row 27696 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27696_13_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_13_gram13_right.bind (run row27696Orientation.signs 2 0xb7a8a8b7))).map Grid.toRows)
private def box27696_13_gram81_run0 : Option (Grid 12) := box27696_13_gram81_run0Rows.map Grid.ofRows
private theorem box27696_13_gram81_run0_eq : (box27696_13_gram13_right.bind (run row27696Orientation.signs 2 0xb7a8a8b7)) = box27696_13_gram81_run0 := by decide +kernel

private theorem box27696_13_gram81_run : box27696_13_gram13_right.bind (run row27696Orientation.signs 2 0xb7a8a8b7) = box27696_13_gram81_run0 :=
  box27696_13_gram81_run0_eq

def box27696_13_gram81 : Tree 12 := .close 2 0xb7a8a8b7
theorem box27696_13_gram81_checked : box27696_13_gram81.checkToFrom row27696Orientation.signs (fun _ => false) box27696_13_gram13_right = true :=
  Tree.checkToFrom_close_eq box27696_13_gram81_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
