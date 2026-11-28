module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part57.Row30768Box228.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part57.Row30768Box228.Bounds

/-! # Motion replay on coherence interval 228
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box228_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box228_gram56_right.bind (run (encodedSigns sides) 4 0x6210602121303281))).map Grid.toRows)
private def box228_gram110_run0 : Option (Grid 12) := box228_gram110_run0Rows.map Grid.ofRows
private theorem box228_gram110_run0_eq : (box228_gram56_right.bind (run (encodedSigns sides) 4 0x6210602121303281)) = box228_gram110_run0 := by decide +kernel

private theorem box228_gram110_run : box228_gram56_right.bind (run (encodedSigns sides) 4 0x6210602121303281) = box228_gram110_run0 :=
  box228_gram110_run0_eq

def box228_gram110 : Tree 12 := .close 4 0x6210602121303281
theorem box228_gram110_checked : box228_gram110.checkToFrom (encodedSigns sides) (finish box228Bounds) box228_gram56_right = true :=
  Tree.checkToFrom_close_eq box228_gram110_run (by decide +kernel)

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
