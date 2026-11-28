module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box29.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box29.Bounds

/-! # Gram checks for row 19941 on coherence interval 29

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_29_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram4_left.bind (run row19941Orientation.signs 7 0x312021b3b253b352321021b3b253))).map Grid.toRows)
private def box19941_29_gram5_run0 : Option (Grid 12) := box19941_29_gram5_run0Rows.map Grid.ofRows
private theorem box19941_29_gram5_run0_eq : (box19941_29_gram4_left.bind (run row19941Orientation.signs 7 0x312021b3b253b352321021b3b253)) = box19941_29_gram5_run0 := by decide +kernel

private theorem box19941_29_gram5_run : box19941_29_gram4_left.bind (run row19941Orientation.signs 7 0x312021b3b253b352321021b3b253) = box19941_29_gram5_run0 :=
  box19941_29_gram5_run0_eq

def box19941_29_gram5 : Tree 12 := .close 7 0x312021b3b253b352321021b3b253
theorem box19941_29_gram5_checked : box19941_29_gram5.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram4_left = true :=
  Tree.checkToFrom_close_eq box19941_29_gram5_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
