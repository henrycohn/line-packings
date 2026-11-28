module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part52.Row30768Box209.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part52.Row30768Box209.Bounds

/-! # Motion replay on coherence interval 209
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box209_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box209_gram45_right.bind (run (encodedSigns sides) 3 0x985353989853))).map Grid.toRows)
private def box209_gram85_run0 : Option (Grid 12) := box209_gram85_run0Rows.map Grid.ofRows
private theorem box209_gram85_run0_eq : (box209_gram45_right.bind (run (encodedSigns sides) 3 0x985353989853)) = box209_gram85_run0 := by decide +kernel

private theorem box209_gram85_run : box209_gram45_right.bind (run (encodedSigns sides) 3 0x985353989853) = box209_gram85_run0 :=
  box209_gram85_run0_eq

def box209_gram85 : Tree 12 := .close 3 0x985353989853
theorem box209_gram85_checked : box209_gram85.checkToFrom (encodedSigns sides) (finish box209Bounds) box209_gram45_right = true :=
  Tree.checkToFrom_close_eq box209_gram85_run (by decide +kernel)

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
