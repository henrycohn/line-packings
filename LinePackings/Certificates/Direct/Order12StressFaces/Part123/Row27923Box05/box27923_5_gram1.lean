module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27923Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27923Box05.Bounds

/-! # Gram checks for row 27923 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27923_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_5_gram0_left.bind (run row27923Orientation.signs 19 0x32b8b2313210b152b23121303210b17521b332b121303210b28771b521b5b175b78182713271))).map Grid.toRows)
private def box27923_5_gram1_run0 : Option (Grid 12) := box27923_5_gram1_run0Rows.map Grid.ofRows
private theorem box27923_5_gram1_run0_eq : (box27923_5_gram0_left.bind (run row27923Orientation.signs 19 0x32b8b2313210b152b23121303210b17521b332b121303210b28771b521b5b175b78182713271)) = box27923_5_gram1_run0 := by decide +kernel

private theorem box27923_5_gram1_run : box27923_5_gram0_left.bind (run row27923Orientation.signs 19 0x32b8b2313210b152b23121303210b17521b332b121303210b28771b521b5b175b78182713271) = box27923_5_gram1_run0 :=
  box27923_5_gram1_run0_eq

def box27923_5_gram1 : Tree 12 := .close 19 0x32b8b2313210b152b23121303210b17521b332b121303210b28771b521b5b175b78182713271
theorem box27923_5_gram1_checked : box27923_5_gram1.checkToFrom row27923Orientation.signs (fun _ => false) box27923_5_gram0_left = true :=
  Tree.checkToFrom_close_eq box27923_5_gram1_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
