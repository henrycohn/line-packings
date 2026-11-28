module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box15.Bounds

/-! # Gram checks for row 21932 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21932_15_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_15_gram14_right.bind (run row21932Orientation.signs 1 0x7642))).map Grid.toRows)
private def box21932_15_gram66_run0 : Option (Grid 12) := box21932_15_gram66_run0Rows.map Grid.ofRows
private theorem box21932_15_gram66_run0_eq : (box21932_15_gram14_right.bind (run row21932Orientation.signs 1 0x7642)) = box21932_15_gram66_run0 := by decide +kernel

private theorem box21932_15_gram66_run : box21932_15_gram14_right.bind (run row21932Orientation.signs 1 0x7642) = box21932_15_gram66_run0 :=
  box21932_15_gram66_run0_eq

def box21932_15_gram66 : Tree 12 := .close 1 0x7642
theorem box21932_15_gram66_checked : box21932_15_gram66.checkToFrom row21932Orientation.signs (fun _ => false) box21932_15_gram14_right = true :=
  Tree.checkToFrom_close_eq box21932_15_gram66_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
