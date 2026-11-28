module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box30.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box30.Bounds

/-! # Gram checks for row 27686 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_30_gram3194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3156_right.bind (run row27686Orientation.signs 5 0x70434390409190319173))).map Grid.toRows)
private def box27686_30_gram3194_run0 : Option (Grid 12) := box27686_30_gram3194_run0Rows.map Grid.ofRows
private theorem box27686_30_gram3194_run0_eq : (box27686_30_gram3156_right.bind (run row27686Orientation.signs 5 0x70434390409190319173)) = box27686_30_gram3194_run0 := by decide +kernel

private theorem box27686_30_gram3194_run : box27686_30_gram3156_right.bind (run row27686Orientation.signs 5 0x70434390409190319173) = box27686_30_gram3194_run0 :=
  box27686_30_gram3194_run0_eq

def box27686_30_gram3194 : Tree 12 := .close 5 0x70434390409190319173
theorem box27686_30_gram3194_checked : box27686_30_gram3194.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram3156_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram3194_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
