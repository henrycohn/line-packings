module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box08.Bounds

/-! # Gram checks for row 27686 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_8_gram1033_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram981_right.bind (run row27686Orientation.signs 18 0xa382a37282a17391a281a271827171302130321082a77093827391732173327187317031))).map Grid.toRows)
private def box27686_8_gram1033_run0 : Option (Grid 12) := box27686_8_gram1033_run0Rows.map Grid.ofRows
private theorem box27686_8_gram1033_run0_eq : (box27686_8_gram981_right.bind (run row27686Orientation.signs 18 0xa382a37282a17391a281a271827171302130321082a77093827391732173327187317031)) = box27686_8_gram1033_run0 := by decide +kernel

private theorem box27686_8_gram1033_run : box27686_8_gram981_right.bind (run row27686Orientation.signs 18 0xa382a37282a17391a281a271827171302130321082a77093827391732173327187317031) = box27686_8_gram1033_run0 :=
  box27686_8_gram1033_run0_eq

def box27686_8_gram1033 : Tree 12 := .close 18 0xa382a37282a17391a281a271827171302130321082a77093827391732173327187317031
theorem box27686_8_gram1033_checked : box27686_8_gram1033.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram981_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram1033_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
