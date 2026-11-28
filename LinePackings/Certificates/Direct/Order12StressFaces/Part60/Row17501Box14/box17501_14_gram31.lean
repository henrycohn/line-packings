module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17501Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17501Box14.Bounds

/-! # Gram checks for row 17501 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17501_14_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_14_gram1_right.bind (run row17501Orientation.signs 3 0x324143212130))).map Grid.toRows)
private def box17501_14_gram31_run0 : Option (Grid 12) := box17501_14_gram31_run0Rows.map Grid.ofRows
private theorem box17501_14_gram31_run0_eq : (box17501_14_gram1_right.bind (run row17501Orientation.signs 3 0x324143212130)) = box17501_14_gram31_run0 := by decide +kernel

private theorem box17501_14_gram31_run : box17501_14_gram1_right.bind (run row17501Orientation.signs 3 0x324143212130) = box17501_14_gram31_run0 :=
  box17501_14_gram31_run0_eq

def box17501_14_gram31 : Tree 12 := .close 3 0x324143212130
theorem box17501_14_gram31_checked : box17501_14_gram31.checkToFrom row17501Orientation.signs (fun _ => false) box17501_14_gram1_right = true :=
  Tree.checkToFrom_close_eq box17501_14_gram31_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
