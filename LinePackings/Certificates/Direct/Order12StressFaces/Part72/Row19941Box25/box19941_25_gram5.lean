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
private def box19941_25_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram4_left.bind (run row19941Orientation.signs 28 0x53625321213032102153536221303210215353623210215353622130321021535362321021536532213063203210215321303210215353b1))).map Grid.toRows)
private def box19941_25_gram5_run0 : Option (Grid 12) := box19941_25_gram5_run0Rows.map Grid.ofRows
private theorem box19941_25_gram5_run0_eq : (box19941_25_gram4_left.bind (run row19941Orientation.signs 28 0x53625321213032102153536221303210215353623210215353622130321021535362321021536532213063203210215321303210215353b1)) = box19941_25_gram5_run0 := by decide +kernel

private theorem box19941_25_gram5_run : box19941_25_gram4_left.bind (run row19941Orientation.signs 28 0x53625321213032102153536221303210215353623210215353622130321021535362321021536532213063203210215321303210215353b1) = box19941_25_gram5_run0 :=
  box19941_25_gram5_run0_eq

def box19941_25_gram5 : Tree 12 := .close 28 0x53625321213032102153536221303210215353623210215353622130321021535362321021536532213063203210215321303210215353b1
theorem box19941_25_gram5_checked : box19941_25_gram5.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram4_left = true :=
  Tree.checkToFrom_close_eq box19941_25_gram5_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
