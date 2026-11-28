module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box15.Bounds

/-! # Gram checks for row 22706 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box22706_15_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_15_gram1_left.bind (run row22706Orientation.signs 2 0xa541a154))).map Grid.toRows)
private def box22706_15_gram2_run0 : Option (Grid 12) := box22706_15_gram2_run0Rows.map Grid.ofRows
private theorem box22706_15_gram2_run0_eq : (box22706_15_gram1_left.bind (run row22706Orientation.signs 2 0xa541a154)) = box22706_15_gram2_run0 := by decide +kernel

private theorem box22706_15_gram2_run : box22706_15_gram1_left.bind (run row22706Orientation.signs 2 0xa541a154) = box22706_15_gram2_run0 :=
  box22706_15_gram2_run0_eq

def box22706_15_gram2 : Tree 12 := .close 2 0xa541a154
theorem box22706_15_gram2_checked : box22706_15_gram2.checkToFrom row22706Orientation.signs (fun _ => false) box22706_15_gram1_left = true :=
  Tree.checkToFrom_close_eq box22706_15_gram2_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
