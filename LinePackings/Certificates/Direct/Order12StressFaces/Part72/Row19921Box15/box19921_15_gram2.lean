module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19921Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19921Box15.Bounds

/-! # Gram checks for row 19921 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19921_15_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_15_gram1_left.bind (run row19921Orientation.signs 31 0x103232b1b231b32121303210b3a721b5b2656532213063203210a3b763a721b5b2656052653276b1b32150212130321063a761b521b5b26565b276b1b251))).map Grid.toRows)
private def box19921_15_gram2_run0 : Option (Grid 12) := box19921_15_gram2_run0Rows.map Grid.ofRows
private theorem box19921_15_gram2_run0_eq : (box19921_15_gram1_left.bind (run row19921Orientation.signs 31 0x103232b1b231b32121303210b3a721b5b2656532213063203210a3b763a721b5b2656052653276b1b32150212130321063a761b521b5b26565b276b1b251)) = box19921_15_gram2_run0 := by decide +kernel

private theorem box19921_15_gram2_run : box19921_15_gram1_left.bind (run row19921Orientation.signs 31 0x103232b1b231b32121303210b3a721b5b2656532213063203210a3b763a721b5b2656052653276b1b32150212130321063a761b521b5b26565b276b1b251) = box19921_15_gram2_run0 :=
  box19921_15_gram2_run0_eq

def box19921_15_gram2 : Tree 12 := .close 31 0x103232b1b231b32121303210b3a721b5b2656532213063203210a3b763a721b5b2656052653276b1b32150212130321063a761b521b5b26565b276b1b251
theorem box19921_15_gram2_checked : box19921_15_gram2.checkToFrom row19921Orientation.signs (fun _ => false) box19921_15_gram1_left = true :=
  Tree.checkToFrom_close_eq box19921_15_gram2_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
