module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box29.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box29.Bounds

/-! # Gram checks for row 27686 on coherence interval 29

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_29_gram3052_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram3008_right.bind (run row27686Orientation.signs 9 0x704343904093437190317130709391737031))).map Grid.toRows)
private def box27686_29_gram3052_run0 : Option (Grid 12) := box27686_29_gram3052_run0Rows.map Grid.ofRows
private theorem box27686_29_gram3052_run0_eq : (box27686_29_gram3008_right.bind (run row27686Orientation.signs 9 0x704343904093437190317130709391737031)) = box27686_29_gram3052_run0 := by decide +kernel

private theorem box27686_29_gram3052_run : box27686_29_gram3008_right.bind (run row27686Orientation.signs 9 0x704343904093437190317130709391737031) = box27686_29_gram3052_run0 :=
  box27686_29_gram3052_run0_eq

def box27686_29_gram3052 : Tree 12 := .close 9 0x704343904093437190317130709391737031
theorem box27686_29_gram3052_checked : box27686_29_gram3052.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram3008_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram3052_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
