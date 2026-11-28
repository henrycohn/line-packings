module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part51.Row30768Box207.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part51.Row30768Box207.Bounds

/-! # Motion replay on coherence interval 207
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box207_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box207_gram43_right.bind (run (encodedSigns sides) 3 0x985353989853))).map Grid.toRows)
private def box207_gram81_run0 : Option (Grid 12) := box207_gram81_run0Rows.map Grid.ofRows
private theorem box207_gram81_run0_eq : (box207_gram43_right.bind (run (encodedSigns sides) 3 0x985353989853)) = box207_gram81_run0 := by decide +kernel

private theorem box207_gram81_run : box207_gram43_right.bind (run (encodedSigns sides) 3 0x985353989853) = box207_gram81_run0 :=
  box207_gram81_run0_eq

def box207_gram81 : Tree 12 := .close 3 0x985353989853
theorem box207_gram81_checked : box207_gram81.checkToFrom (encodedSigns sides) (finish box207Bounds) box207_gram43_right = true :=
  Tree.checkToFrom_close_eq box207_gram81_run (by decide +kernel)

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
