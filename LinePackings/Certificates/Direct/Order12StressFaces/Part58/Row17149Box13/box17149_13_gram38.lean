module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17149Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17149Box13.Bounds

/-! # Gram checks for row 17149 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17149_13_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_13_gram0_right.bind (run row17149Orientation.signs 7 0xb264b25454626542659042b55042))).map Grid.toRows)
private def box17149_13_gram38_run0 : Option (Grid 12) := box17149_13_gram38_run0Rows.map Grid.ofRows
private theorem box17149_13_gram38_run0_eq : (box17149_13_gram0_right.bind (run row17149Orientation.signs 7 0xb264b25454626542659042b55042)) = box17149_13_gram38_run0 := by decide +kernel

private theorem box17149_13_gram38_run : box17149_13_gram0_right.bind (run row17149Orientation.signs 7 0xb264b25454626542659042b55042) = box17149_13_gram38_run0 :=
  box17149_13_gram38_run0_eq

def box17149_13_gram38 : Tree 12 := .close 7 0xb264b25454626542659042b55042
theorem box17149_13_gram38_checked : box17149_13_gram38.checkToFrom row17149Orientation.signs (fun _ => false) box17149_13_gram0_right = true :=
  Tree.checkToFrom_close_eq box17149_13_gram38_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
