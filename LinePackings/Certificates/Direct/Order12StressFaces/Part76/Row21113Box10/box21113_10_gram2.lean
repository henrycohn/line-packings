module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part76.Row21113Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part76.Row21113Box10.Bounds

/-! # Gram checks for row 21113 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21113_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21113_10_gram1_left.bind (run row21113Orientation.signs 2 0x10323251))).map Grid.toRows)
private def box21113_10_gram2_run0 : Option (Grid 12) := box21113_10_gram2_run0Rows.map Grid.ofRows
private theorem box21113_10_gram2_run0_eq : (box21113_10_gram1_left.bind (run row21113Orientation.signs 2 0x10323251)) = box21113_10_gram2_run0 := by decide +kernel

private theorem box21113_10_gram2_run : box21113_10_gram1_left.bind (run row21113Orientation.signs 2 0x10323251) = box21113_10_gram2_run0 :=
  box21113_10_gram2_run0_eq

def box21113_10_gram2 : Tree 12 := .close 2 0x10323251
theorem box21113_10_gram2_checked : box21113_10_gram2.checkToFrom row21113Orientation.signs (fun _ => false) box21113_10_gram1_left = true :=
  Tree.checkToFrom_close_eq box21113_10_gram2_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
