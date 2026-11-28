module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part58.Row30768Box233.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part58.Row30768Box233.Bounds

/-! # Motion replay on coherence interval 233
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box233_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box233_gram56_right.bind (run (encodedSigns sides) 4 0x6210602121303281))).map Grid.toRows)
private def box233_gram112_run0 : Option (Grid 12) := box233_gram112_run0Rows.map Grid.ofRows
private theorem box233_gram112_run0_eq : (box233_gram56_right.bind (run (encodedSigns sides) 4 0x6210602121303281)) = box233_gram112_run0 := by decide +kernel

private theorem box233_gram112_run : box233_gram56_right.bind (run (encodedSigns sides) 4 0x6210602121303281) = box233_gram112_run0 :=
  box233_gram112_run0_eq

def box233_gram112 : Tree 12 := .close 4 0x6210602121303281
theorem box233_gram112_checked : box233_gram112.checkToFrom (encodedSigns sides) (finish box233Bounds) box233_gram56_right = true :=
  Tree.checkToFrom_close_eq box233_gram112_run (by decide +kernel)

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
