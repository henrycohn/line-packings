module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box15.Bounds

/-! # Gram checks for row 18909 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box18909_15_gram396_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram378_right.bind (run row18909Orientation.signs 6 0x719491529251213032102195))).map Grid.toRows)
private def box18909_15_gram396_run0 : Option (Grid 12) := box18909_15_gram396_run0Rows.map Grid.ofRows
private theorem box18909_15_gram396_run0_eq : (box18909_15_gram378_right.bind (run row18909Orientation.signs 6 0x719491529251213032102195)) = box18909_15_gram396_run0 := by decide +kernel

private theorem box18909_15_gram396_run : box18909_15_gram378_right.bind (run row18909Orientation.signs 6 0x719491529251213032102195) = box18909_15_gram396_run0 :=
  box18909_15_gram396_run0_eq

def box18909_15_gram396 : Tree 12 := .close 6 0x719491529251213032102195
theorem box18909_15_gram396_checked : box18909_15_gram396.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram378_right = true :=
  Tree.checkToFrom_close_eq box18909_15_gram396_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
