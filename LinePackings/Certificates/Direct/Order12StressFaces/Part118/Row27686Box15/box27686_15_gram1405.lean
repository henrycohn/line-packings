module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box15.Bounds

/-! # Gram checks for row 27686 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_15_gram1405_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1343_right.bind (run row27686Orientation.signs 1 0x7043))).map Grid.toRows)
private def box27686_15_gram1405_run0 : Option (Grid 12) := box27686_15_gram1405_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1405_run0_eq : (box27686_15_gram1343_right.bind (run row27686Orientation.signs 1 0x7043)) = box27686_15_gram1405_run0 := by decide +kernel

private theorem box27686_15_gram1405_run : box27686_15_gram1343_right.bind (run row27686Orientation.signs 1 0x7043) = box27686_15_gram1405_run0 :=
  box27686_15_gram1405_run0_eq

def box27686_15_gram1405 : Tree 12 := .close 1 0x7043
theorem box27686_15_gram1405_checked : box27686_15_gram1405.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1343_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1405_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
