module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part62.Row30768Box250.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part62.Row30768Box250.Bounds

/-! # Motion replay on coherence interval 250
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box250_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box250_gram113_right.bind (run (encodedSigns sides) 1 0x9853))).map Grid.toRows)
private def box250_gram143_run0 : Option (Grid 12) := box250_gram143_run0Rows.map Grid.ofRows
private theorem box250_gram143_run0_eq : (box250_gram113_right.bind (run (encodedSigns sides) 1 0x9853)) = box250_gram143_run0 := by decide +kernel

private theorem box250_gram143_run : box250_gram113_right.bind (run (encodedSigns sides) 1 0x9853) = box250_gram143_run0 :=
  box250_gram143_run0_eq

def box250_gram143 : Tree 12 := .close 1 0x9853
theorem box250_gram143_checked : box250_gram143.checkToFrom (encodedSigns sides) (finish box250Bounds) box250_gram113_right = true :=
  Tree.checkToFrom_close_eq box250_gram143_run (by decide +kernel)

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
