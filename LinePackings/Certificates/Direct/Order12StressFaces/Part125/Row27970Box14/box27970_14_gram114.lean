module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box14.Bounds

/-! # Gram checks for row 27970 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27970_14_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_14_gram46_right.bind (run row27970Orientation.signs 3 0xb154b481b451))).map Grid.toRows)
private def box27970_14_gram114_run0 : Option (Grid 12) := box27970_14_gram114_run0Rows.map Grid.ofRows
private theorem box27970_14_gram114_run0_eq : (box27970_14_gram46_right.bind (run row27970Orientation.signs 3 0xb154b481b451)) = box27970_14_gram114_run0 := by decide +kernel

private theorem box27970_14_gram114_run : box27970_14_gram46_right.bind (run row27970Orientation.signs 3 0xb154b481b451) = box27970_14_gram114_run0 :=
  box27970_14_gram114_run0_eq

def box27970_14_gram114 : Tree 12 := .close 3 0xb154b481b451
theorem box27970_14_gram114_checked : box27970_14_gram114.checkToFrom row27970Orientation.signs (fun _ => false) box27970_14_gram46_right = true :=
  Tree.checkToFrom_close_eq box27970_14_gram114_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
