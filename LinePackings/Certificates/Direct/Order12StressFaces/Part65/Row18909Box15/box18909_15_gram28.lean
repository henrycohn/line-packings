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
private def box18909_15_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram2_right.bind (run row18909Orientation.signs 1 0x9531))).map Grid.toRows)
private def box18909_15_gram28_run0 : Option (Grid 12) := box18909_15_gram28_run0Rows.map Grid.ofRows
private theorem box18909_15_gram28_run0_eq : (box18909_15_gram2_right.bind (run row18909Orientation.signs 1 0x9531)) = box18909_15_gram28_run0 := by decide +kernel

private theorem box18909_15_gram28_run : box18909_15_gram2_right.bind (run row18909Orientation.signs 1 0x9531) = box18909_15_gram28_run0 :=
  box18909_15_gram28_run0_eq

def box18909_15_gram28 : Tree 12 := .close 1 0x9531
theorem box18909_15_gram28_checked : box18909_15_gram28.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram2_right = true :=
  Tree.checkToFrom_close_eq box18909_15_gram28_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
