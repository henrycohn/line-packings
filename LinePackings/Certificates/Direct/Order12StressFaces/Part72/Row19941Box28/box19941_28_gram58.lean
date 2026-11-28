module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box28.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box28.Bounds

/-! # Gram checks for row 19941 on coherence interval 28

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_28_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram57_left.bind (run row19941Orientation.signs 32 0x5362532121303210215353622130321021535362213032102153536221303210215353622130321021536532213063203210215321303210215365b253b1b671b731b231))).map Grid.toRows)
private def box19941_28_gram58_run0 : Option (Grid 12) := box19941_28_gram58_run0Rows.map Grid.ofRows
private theorem box19941_28_gram58_run0_eq : (box19941_28_gram57_left.bind (run row19941Orientation.signs 32 0x5362532121303210215353622130321021535362213032102153536221303210215353622130321021536532213063203210215321303210215365b253b1b671b731b231)) = box19941_28_gram58_run0 := by decide +kernel

private def box19941_28_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram58_run0.bind (run row19941Orientation.signs 2 0x53625321))).map Grid.toRows)
private def box19941_28_gram58_run32 : Option (Grid 12) := box19941_28_gram58_run32Rows.map Grid.ofRows
private theorem box19941_28_gram58_run32_eq : (box19941_28_gram58_run0.bind (run row19941Orientation.signs 2 0x53625321)) = box19941_28_gram58_run32 := by decide +kernel

private theorem box19941_28_gram58_run : box19941_28_gram57_left.bind (run row19941Orientation.signs 34 0x5362532121303210215353622130321021535362213032102153536221303210215353622130321021536532213063203210215321303210215365b253b1b671b731b231) = box19941_28_gram58_run32 :=
  run_from_eq row19941Orientation.signs 32 2 0x5362532121303210215353622130321021535362213032102153536221303210215353622130321021536532213063203210215321303210215365b253b1b671b731b231 box19941_28_gram58_run0_eq (box19941_28_gram58_run32_eq)

def box19941_28_gram58 : Tree 12 := .close 34 0x5362532121303210215353622130321021535362213032102153536221303210215353622130321021536532213063203210215321303210215365b253b1b671b731b231
theorem box19941_28_gram58_checked : box19941_28_gram58.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram57_left = true :=
  Tree.checkToFrom_close_eq box19941_28_gram58_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
