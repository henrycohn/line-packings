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

private def box249_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box249_gram0_right.bind (run (encodedSigns sides) 4 0x6210602121303281))).map Grid.toRows)
private def box249_gram142_run0 : Option (Grid 12) := box249_gram142_run0Rows.map Grid.ofRows
private theorem box249_gram142_run0_eq : (box249_gram0_right.bind (run (encodedSigns sides) 4 0x6210602121303281)) = box249_gram142_run0 := by decide +kernel

private theorem box249_gram142_run : box249_gram0_right.bind (run (encodedSigns sides) 4 0x6210602121303281) = box249_gram142_run0 :=
  box249_gram142_run0_eq

def box249_gram142 : Tree 12 := .close 4 0x6210602121303281
theorem box249_gram142_checked : box249_gram142.checkToFrom (encodedSigns sides) (finish box249Bounds) box249_gram0_right = true :=
  Tree.checkToFrom_close_eq box249_gram142_run (by decide +kernel)

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
