module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box26.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box26.Bounds

/-! # Gram checks for row 19941 on coherence interval 26

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_26_gram376_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram268_right.bind (run row19941Orientation.signs 10 0xb251b2312130321021b3b3212130321021b5b253))).map Grid.toRows)
private def box19941_26_gram376_run0 : Option (Grid 12) := box19941_26_gram376_run0Rows.map Grid.ofRows
private theorem box19941_26_gram376_run0_eq : (box19941_26_gram268_right.bind (run row19941Orientation.signs 10 0xb251b2312130321021b3b3212130321021b5b253)) = box19941_26_gram376_run0 := by decide +kernel

private theorem box19941_26_gram376_run : box19941_26_gram268_right.bind (run row19941Orientation.signs 10 0xb251b2312130321021b3b3212130321021b5b253) = box19941_26_gram376_run0 :=
  box19941_26_gram376_run0_eq

def box19941_26_gram376 : Tree 12 := .close 10 0xb251b2312130321021b3b3212130321021b5b253
theorem box19941_26_gram376_checked : box19941_26_gram376.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram268_right = true :=
  Tree.checkToFrom_close_eq box19941_26_gram376_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
