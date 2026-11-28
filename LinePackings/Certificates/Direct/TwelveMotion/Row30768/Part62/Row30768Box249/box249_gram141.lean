module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part62.Row30768Box249.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part62.Row30768Box249.Bounds

/-! # Motion replay on coherence interval 249
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box249_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box249_gram111_right.bind (run (encodedSigns sides) 1 0x9853))).map Grid.toRows)
private def box249_gram141_run0 : Option (Grid 12) := box249_gram141_run0Rows.map Grid.ofRows
private theorem box249_gram141_run0_eq : (box249_gram111_right.bind (run (encodedSigns sides) 1 0x9853)) = box249_gram141_run0 := by decide +kernel

private theorem box249_gram141_run : box249_gram111_right.bind (run (encodedSigns sides) 1 0x9853) = box249_gram141_run0 :=
  box249_gram141_run0_eq

def box249_gram141 : Tree 12 := .close 1 0x9853
theorem box249_gram141_checked : box249_gram141.checkToFrom (encodedSigns sides) (finish box249Bounds) box249_gram111_right = true :=
  Tree.checkToFrom_close_eq box249_gram141_run (by decide +kernel)

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
