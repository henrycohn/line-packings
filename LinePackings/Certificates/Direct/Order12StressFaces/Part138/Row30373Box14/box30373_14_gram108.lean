module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Box14.Bounds

/-! # Gram checks for row 30373 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30373_14_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_14_gram62_right.bind (run row30373Orientation.signs 1 0x5130))).map Grid.toRows)
private def box30373_14_gram108_run0 : Option (Grid 12) := box30373_14_gram108_run0Rows.map Grid.ofRows
private theorem box30373_14_gram108_run0_eq : (box30373_14_gram62_right.bind (run row30373Orientation.signs 1 0x5130)) = box30373_14_gram108_run0 := by decide +kernel

private theorem box30373_14_gram108_run : box30373_14_gram62_right.bind (run row30373Orientation.signs 1 0x5130) = box30373_14_gram108_run0 :=
  box30373_14_gram108_run0_eq

def box30373_14_gram108 : Tree 12 := .close 1 0x5130
theorem box30373_14_gram108_checked : box30373_14_gram108.checkToFrom row30373Orientation.signs (fun _ => false) box30373_14_gram62_right = true :=
  Tree.checkToFrom_close_eq box30373_14_gram108_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
