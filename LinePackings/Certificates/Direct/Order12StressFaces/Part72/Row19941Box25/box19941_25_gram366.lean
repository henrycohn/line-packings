module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box25.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box25.Bounds

/-! # Gram checks for row 19941 on coherence interval 25

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_25_gram366_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram270_right.bind (run row19941Orientation.signs 6 0xb152b2312130321021b5b253))).map Grid.toRows)
private def box19941_25_gram366_run0 : Option (Grid 12) := box19941_25_gram366_run0Rows.map Grid.ofRows
private theorem box19941_25_gram366_run0_eq : (box19941_25_gram270_right.bind (run row19941Orientation.signs 6 0xb152b2312130321021b5b253)) = box19941_25_gram366_run0 := by decide +kernel

private theorem box19941_25_gram366_run : box19941_25_gram270_right.bind (run row19941Orientation.signs 6 0xb152b2312130321021b5b253) = box19941_25_gram366_run0 :=
  box19941_25_gram366_run0_eq

def box19941_25_gram366 : Tree 12 := .close 6 0xb152b2312130321021b5b253
theorem box19941_25_gram366_checked : box19941_25_gram366.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram270_right = true :=
  Tree.checkToFrom_close_eq box19941_25_gram366_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
