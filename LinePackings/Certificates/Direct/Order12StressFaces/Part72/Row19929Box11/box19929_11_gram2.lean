module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19929Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19929Box11.Bounds

/-! # Gram checks for row 19929 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19929_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_11_gram1_left.bind (run row19929Orientation.signs 14 0xa08770a3a073a8b0a387b08770a3a870b7a880a7a387a87070a3a073))).map Grid.toRows)
private def box19929_11_gram2_run0 : Option (Grid 12) := box19929_11_gram2_run0Rows.map Grid.ofRows
private theorem box19929_11_gram2_run0_eq : (box19929_11_gram1_left.bind (run row19929Orientation.signs 14 0xa08770a3a073a8b0a387b08770a3a870b7a880a7a387a87070a3a073)) = box19929_11_gram2_run0 := by decide +kernel

private theorem box19929_11_gram2_run : box19929_11_gram1_left.bind (run row19929Orientation.signs 14 0xa08770a3a073a8b0a387b08770a3a870b7a880a7a387a87070a3a073) = box19929_11_gram2_run0 :=
  box19929_11_gram2_run0_eq

def box19929_11_gram2 : Tree 12 := .close 14 0xa08770a3a073a8b0a387b08770a3a870b7a880a7a387a87070a3a073
theorem box19929_11_gram2_checked : box19929_11_gram2.checkToFrom row19929Orientation.signs (fun _ => false) box19929_11_gram1_left = true :=
  Tree.checkToFrom_close_eq box19929_11_gram2_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
