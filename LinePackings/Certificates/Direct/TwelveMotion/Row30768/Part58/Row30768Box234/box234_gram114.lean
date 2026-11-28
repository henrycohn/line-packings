module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part58.Row30768Box234.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part58.Row30768Box234.Bounds

/-! # Motion replay on coherence interval 234
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box234_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box234_gram56_right.bind (run (encodedSigns sides) 4 0x6210602121303281))).map Grid.toRows)
private def box234_gram114_run0 : Option (Grid 12) := box234_gram114_run0Rows.map Grid.ofRows
private theorem box234_gram114_run0_eq : (box234_gram56_right.bind (run (encodedSigns sides) 4 0x6210602121303281)) = box234_gram114_run0 := by decide +kernel

private theorem box234_gram114_run : box234_gram56_right.bind (run (encodedSigns sides) 4 0x6210602121303281) = box234_gram114_run0 :=
  box234_gram114_run0_eq

def box234_gram114 : Tree 12 := .close 4 0x6210602121303281
theorem box234_gram114_checked : box234_gram114.checkToFrom (encodedSigns sides) (finish box234Bounds) box234_gram56_right = true :=
  Tree.checkToFrom_close_eq box234_gram114_run (by decide +kernel)

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
