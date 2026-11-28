module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Box15.Bounds

/-! # Gram checks for row 27141 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27141_15_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_15_gram38_right.bind (run row27141Orientation.signs 1 0x6041))).map Grid.toRows)
private def box27141_15_gram112_run0 : Option (Grid 12) := box27141_15_gram112_run0Rows.map Grid.ofRows
private theorem box27141_15_gram112_run0_eq : (box27141_15_gram38_right.bind (run row27141Orientation.signs 1 0x6041)) = box27141_15_gram112_run0 := by decide +kernel

private theorem box27141_15_gram112_run : box27141_15_gram38_right.bind (run row27141Orientation.signs 1 0x6041) = box27141_15_gram112_run0 :=
  box27141_15_gram112_run0_eq

def box27141_15_gram112 : Tree 12 := .close 1 0x6041
theorem box27141_15_gram112_checked : box27141_15_gram112.checkToFrom row27141Orientation.signs (fun _ => false) box27141_15_gram38_right = true :=
  Tree.checkToFrom_close_eq box27141_15_gram112_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
