module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box21.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box21.Bounds

/-! # Gram checks for row 27686 on coherence interval 21

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_21_gram1808_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1807_left.bind (run row27686Orientation.signs 3 0x321021733271))).map Grid.toRows)
private def box27686_21_gram1808_run0 : Option (Grid 12) := box27686_21_gram1808_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1808_run0_eq : (box27686_21_gram1807_left.bind (run row27686Orientation.signs 3 0x321021733271)) = box27686_21_gram1808_run0 := by decide +kernel

private theorem box27686_21_gram1808_run : box27686_21_gram1807_left.bind (run row27686Orientation.signs 3 0x321021733271) = box27686_21_gram1808_run0 :=
  box27686_21_gram1808_run0_eq

def box27686_21_gram1808 : Tree 12 := .close 3 0x321021733271
theorem box27686_21_gram1808_checked : box27686_21_gram1808.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1807_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1808_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
