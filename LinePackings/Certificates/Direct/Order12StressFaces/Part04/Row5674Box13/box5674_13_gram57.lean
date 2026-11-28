module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box13.Bounds

/-! # Gram checks for row 5674 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box5674_13_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram56_left.bind (run row5674Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5674_13_gram57_run0 : Option (Grid 12) := box5674_13_gram57_run0Rows.map Grid.ofRows
private theorem box5674_13_gram57_run0_eq : (box5674_13_gram56_left.bind (run row5674Orientation.signs 1 0x9031)) = box5674_13_gram57_run0 := by decide +kernel

private theorem box5674_13_gram57_run : box5674_13_gram56_left.bind (run row5674Orientation.signs 1 0x9031) = box5674_13_gram57_run0 :=
  box5674_13_gram57_run0_eq

def box5674_13_gram57 : Tree 12 := .close 1 0x9031
theorem box5674_13_gram57_checked : box5674_13_gram57.checkToFrom row5674Orientation.signs (fun _ => false) box5674_13_gram56_left = true :=
  Tree.checkToFrom_close_eq box5674_13_gram57_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
