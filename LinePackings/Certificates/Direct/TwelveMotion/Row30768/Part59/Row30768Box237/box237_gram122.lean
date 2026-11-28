module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part59.Row30768Box237.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part59.Row30768Box237.Bounds

/-! # Motion replay on coherence interval 237
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box237_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box237_gram60_right.bind (run (encodedSigns sides) 4 0x6210602121303281))).map Grid.toRows)
private def box237_gram122_run0 : Option (Grid 12) := box237_gram122_run0Rows.map Grid.ofRows
private theorem box237_gram122_run0_eq : (box237_gram60_right.bind (run (encodedSigns sides) 4 0x6210602121303281)) = box237_gram122_run0 := by decide +kernel

private theorem box237_gram122_run : box237_gram60_right.bind (run (encodedSigns sides) 4 0x6210602121303281) = box237_gram122_run0 :=
  box237_gram122_run0_eq

def box237_gram122 : Tree 12 := .close 4 0x6210602121303281
theorem box237_gram122_checked : box237_gram122.checkToFrom (encodedSigns sides) (finish box237Bounds) box237_gram60_right = true :=
  Tree.checkToFrom_close_eq box237_gram122_run (by decide +kernel)

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
