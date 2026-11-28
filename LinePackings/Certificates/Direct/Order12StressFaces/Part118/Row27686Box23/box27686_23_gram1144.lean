module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box23.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box23.Bounds

/-! # Gram checks for row 27686 on coherence interval 23

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_23_gram1144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1143_left.bind (run row27686Orientation.signs 27 0xa871873171848174817387a184a1a481849084a781938173807387a14081849084a791749783918098308173807387a1a47187317031))).map Grid.toRows)
private def box27686_23_gram1144_run0 : Option (Grid 12) := box27686_23_gram1144_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1144_run0_eq : (box27686_23_gram1143_left.bind (run row27686Orientation.signs 27 0xa871873171848174817387a184a1a481849084a781938173807387a14081849084a791749783918098308173807387a1a47187317031)) = box27686_23_gram1144_run0 := by decide +kernel

private theorem box27686_23_gram1144_run : box27686_23_gram1143_left.bind (run row27686Orientation.signs 27 0xa871873171848174817387a184a1a481849084a781938173807387a14081849084a791749783918098308173807387a1a47187317031) = box27686_23_gram1144_run0 :=
  box27686_23_gram1144_run0_eq

def box27686_23_gram1144 : Tree 12 := .close 27 0xa871873171848174817387a184a1a481849084a781938173807387a14081849084a791749783918098308173807387a1a47187317031
theorem box27686_23_gram1144_checked : box27686_23_gram1144.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1143_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1144_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
