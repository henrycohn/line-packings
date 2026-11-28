module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box16.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box16.Bounds

/-! # Gram checks for row 19941 on coherence interval 16

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_16_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram182_right.bind (run row19941Orientation.signs 3 0xb253b352b231))).map Grid.toRows)
private def box19941_16_gram228_run0 : Option (Grid 12) := box19941_16_gram228_run0Rows.map Grid.ofRows
private theorem box19941_16_gram228_run0_eq : (box19941_16_gram182_right.bind (run row19941Orientation.signs 3 0xb253b352b231)) = box19941_16_gram228_run0 := by decide +kernel

private theorem box19941_16_gram228_run : box19941_16_gram182_right.bind (run row19941Orientation.signs 3 0xb253b352b231) = box19941_16_gram228_run0 :=
  box19941_16_gram228_run0_eq

def box19941_16_gram228 : Tree 12 := .close 3 0xb253b352b231
theorem box19941_16_gram228_checked : box19941_16_gram228.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram182_right = true :=
  Tree.checkToFrom_close_eq box19941_16_gram228_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
