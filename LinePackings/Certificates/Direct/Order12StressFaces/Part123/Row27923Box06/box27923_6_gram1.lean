module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27923Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27923Box06.Bounds

/-! # Gram checks for row 27923 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27923_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_6_gram0_left.bind (run row27923Orientation.signs 24 0xb182b13282b1b281b2312130321032b821b3b283b152b2313210b17521b32130321032b8b28771b521b5b175b7818271))).map Grid.toRows)
private def box27923_6_gram1_run0 : Option (Grid 12) := box27923_6_gram1_run0Rows.map Grid.ofRows
private theorem box27923_6_gram1_run0_eq : (box27923_6_gram0_left.bind (run row27923Orientation.signs 24 0xb182b13282b1b281b2312130321032b821b3b283b152b2313210b17521b32130321032b8b28771b521b5b175b7818271)) = box27923_6_gram1_run0 := by decide +kernel

private theorem box27923_6_gram1_run : box27923_6_gram0_left.bind (run row27923Orientation.signs 24 0xb182b13282b1b281b2312130321032b821b3b283b152b2313210b17521b32130321032b8b28771b521b5b175b7818271) = box27923_6_gram1_run0 :=
  box27923_6_gram1_run0_eq

def box27923_6_gram1 : Tree 12 := .close 24 0xb182b13282b1b281b2312130321032b821b3b283b152b2313210b17521b32130321032b8b28771b521b5b175b7818271
theorem box27923_6_gram1_checked : box27923_6_gram1.checkToFrom row27923Orientation.signs (fun _ => false) box27923_6_gram0_left = true :=
  Tree.checkToFrom_close_eq box27923_6_gram1_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
