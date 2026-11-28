module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part62.Row30768Box251.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part62.Row30768Box251.Bounds

/-! # Motion replay on coherence interval 251
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box251_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box251_gram113_right.bind (run (encodedSigns sides) 1 0x9853))).map Grid.toRows)
private def box251_gram143_run0 : Option (Grid 12) := box251_gram143_run0Rows.map Grid.ofRows
private theorem box251_gram143_run0_eq : (box251_gram113_right.bind (run (encodedSigns sides) 1 0x9853)) = box251_gram143_run0 := by decide +kernel

private theorem box251_gram143_run : box251_gram113_right.bind (run (encodedSigns sides) 1 0x9853) = box251_gram143_run0 :=
  box251_gram143_run0_eq

def box251_gram143 : Tree 12 := .close 1 0x9853
theorem box251_gram143_checked : box251_gram143.checkToFrom (encodedSigns sides) (finish box251Bounds) box251_gram113_right = true :=
  Tree.checkToFrom_close_eq box251_gram143_run (by decide +kernel)

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
