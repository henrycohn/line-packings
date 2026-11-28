module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part63.Row30768Box255.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part63.Row30768Box255.Bounds

/-! # Motion replay on coherence interval 255
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box255_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box255_gram0_right.bind (run (encodedSigns sides) 4 0x6210602121303281))).map Grid.toRows)
private def box255_gram150_run0 : Option (Grid 12) := box255_gram150_run0Rows.map Grid.ofRows
private theorem box255_gram150_run0_eq : (box255_gram0_right.bind (run (encodedSigns sides) 4 0x6210602121303281)) = box255_gram150_run0 := by decide +kernel

private theorem box255_gram150_run : box255_gram0_right.bind (run (encodedSigns sides) 4 0x6210602121303281) = box255_gram150_run0 :=
  box255_gram150_run0_eq

def box255_gram150 : Tree 12 := .close 4 0x6210602121303281
theorem box255_gram150_checked : box255_gram150.checkToFrom (encodedSigns sides) (finish box255Bounds) box255_gram0_right = true :=
  Tree.checkToFrom_close_eq box255_gram150_run (by decide +kernel)

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
