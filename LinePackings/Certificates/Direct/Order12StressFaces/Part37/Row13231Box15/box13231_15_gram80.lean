module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box15.Bounds

/-! # Gram checks for row 13231 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box13231_15_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_15_gram20_right.bind (run row13231Orientation.signs 1 0x3041))).map Grid.toRows)
private def box13231_15_gram80_run0 : Option (Grid 12) := box13231_15_gram80_run0Rows.map Grid.ofRows
private theorem box13231_15_gram80_run0_eq : (box13231_15_gram20_right.bind (run row13231Orientation.signs 1 0x3041)) = box13231_15_gram80_run0 := by decide +kernel

private theorem box13231_15_gram80_run : box13231_15_gram20_right.bind (run row13231Orientation.signs 1 0x3041) = box13231_15_gram80_run0 :=
  box13231_15_gram80_run0_eq

def box13231_15_gram80 : Tree 12 := .close 1 0x3041
theorem box13231_15_gram80_checked : box13231_15_gram80.checkToFrom row13231Orientation.signs (fun _ => false) box13231_15_gram20_right = true :=
  Tree.checkToFrom_close_eq box13231_15_gram80_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
