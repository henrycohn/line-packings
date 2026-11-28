module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29675Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29675Box15.Bounds

/-! # Gram checks for row 29675 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box29675_15_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_15_gram0_left.bind (run row29675Orientation.signs 21 0xb17471b2b472b76242b1b781b481b851b45187317310b29881b521b5b1857184b7929782b89192818721))).map Grid.toRows)
private def box29675_15_gram1_run0 : Option (Grid 12) := box29675_15_gram1_run0Rows.map Grid.ofRows
private theorem box29675_15_gram1_run0_eq : (box29675_15_gram0_left.bind (run row29675Orientation.signs 21 0xb17471b2b472b76242b1b781b481b851b45187317310b29881b521b5b1857184b7929782b89192818721)) = box29675_15_gram1_run0 := by decide +kernel

private theorem box29675_15_gram1_run : box29675_15_gram0_left.bind (run row29675Orientation.signs 21 0xb17471b2b472b76242b1b781b481b851b45187317310b29881b521b5b1857184b7929782b89192818721) = box29675_15_gram1_run0 :=
  box29675_15_gram1_run0_eq

def box29675_15_gram1 : Tree 12 := .close 21 0xb17471b2b472b76242b1b781b481b851b45187317310b29881b521b5b1857184b7929782b89192818721
theorem box29675_15_gram1_checked : box29675_15_gram1.checkToFrom row29675Orientation.signs (fun _ => false) box29675_15_gram0_left = true :=
  Tree.checkToFrom_close_eq box29675_15_gram1_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
