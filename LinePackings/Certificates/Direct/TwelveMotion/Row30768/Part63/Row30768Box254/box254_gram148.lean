module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part63.Row30768Box254.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part63.Row30768Box254.Bounds

/-! # Motion replay on coherence interval 254
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box254_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box254_gram0_right.bind (run (encodedSigns sides) 4 0x6210602121303281))).map Grid.toRows)
private def box254_gram148_run0 : Option (Grid 12) := box254_gram148_run0Rows.map Grid.ofRows
private theorem box254_gram148_run0_eq : (box254_gram0_right.bind (run (encodedSigns sides) 4 0x6210602121303281)) = box254_gram148_run0 := by decide +kernel

private theorem box254_gram148_run : box254_gram0_right.bind (run (encodedSigns sides) 4 0x6210602121303281) = box254_gram148_run0 :=
  box254_gram148_run0_eq

def box254_gram148 : Tree 12 := .close 4 0x6210602121303281
theorem box254_gram148_checked : box254_gram148.checkToFrom (encodedSigns sides) (finish box254Bounds) box254_gram0_right = true :=
  Tree.checkToFrom_close_eq box254_gram148_run (by decide +kernel)

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
