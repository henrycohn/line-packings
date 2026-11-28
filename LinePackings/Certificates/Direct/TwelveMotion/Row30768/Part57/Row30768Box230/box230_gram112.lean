module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part57.Row30768Box230.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part57.Row30768Box230.Bounds

/-! # Motion replay on coherence interval 230
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box230_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box230_gram56_right.bind (run (encodedSigns sides) 4 0x6210602121303281))).map Grid.toRows)
private def box230_gram112_run0 : Option (Grid 12) := box230_gram112_run0Rows.map Grid.ofRows
private theorem box230_gram112_run0_eq : (box230_gram56_right.bind (run (encodedSigns sides) 4 0x6210602121303281)) = box230_gram112_run0 := by decide +kernel

private theorem box230_gram112_run : box230_gram56_right.bind (run (encodedSigns sides) 4 0x6210602121303281) = box230_gram112_run0 :=
  box230_gram112_run0_eq

def box230_gram112 : Tree 12 := .close 4 0x6210602121303281
theorem box230_gram112_checked : box230_gram112.checkToFrom (encodedSigns sides) (finish box230Bounds) box230_gram56_right = true :=
  Tree.checkToFrom_close_eq box230_gram112_run (by decide +kernel)

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
