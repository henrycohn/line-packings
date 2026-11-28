module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box11.Bounds

/-! # Gram checks for row 12133 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12133_11_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram83_right.bind (run row12133Orientation.signs 10 0x84b9b49884b9b49884b9b49884b9b49884b9b498))).map Grid.toRows)
private def box12133_11_gram245_run0 : Option (Grid 12) := box12133_11_gram245_run0Rows.map Grid.ofRows
private theorem box12133_11_gram245_run0_eq : (box12133_11_gram83_right.bind (run row12133Orientation.signs 10 0x84b9b49884b9b49884b9b49884b9b49884b9b498)) = box12133_11_gram245_run0 := by decide +kernel

private theorem box12133_11_gram245_run : box12133_11_gram83_right.bind (run row12133Orientation.signs 10 0x84b9b49884b9b49884b9b49884b9b49884b9b498) = box12133_11_gram245_run0 :=
  box12133_11_gram245_run0_eq

def box12133_11_gram245 : Tree 12 := .close 10 0x84b9b49884b9b49884b9b49884b9b49884b9b498
theorem box12133_11_gram245_checked : box12133_11_gram245.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram83_right = true :=
  Tree.checkToFrom_close_eq box12133_11_gram245_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
