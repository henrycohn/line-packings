module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Box13.Bounds

/-! # Gram checks for row 27141 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27141_13_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_13_gram28_left.bind (run row27141Orientation.signs 1 0xa164))).map Grid.toRows)
private def box27141_13_gram29_run0 : Option (Grid 12) := box27141_13_gram29_run0Rows.map Grid.ofRows
private theorem box27141_13_gram29_run0_eq : (box27141_13_gram28_left.bind (run row27141Orientation.signs 1 0xa164)) = box27141_13_gram29_run0 := by decide +kernel

private theorem box27141_13_gram29_run : box27141_13_gram28_left.bind (run row27141Orientation.signs 1 0xa164) = box27141_13_gram29_run0 :=
  box27141_13_gram29_run0_eq

def box27141_13_gram29 : Tree 12 := .close 1 0xa164
theorem box27141_13_gram29_checked : box27141_13_gram29.checkToFrom row27141Orientation.signs (fun _ => false) box27141_13_gram28_left = true :=
  Tree.checkToFrom_close_eq box27141_13_gram29_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
