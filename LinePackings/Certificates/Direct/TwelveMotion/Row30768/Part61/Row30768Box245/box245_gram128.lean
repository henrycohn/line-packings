module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part61.Row30768Box245.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part61.Row30768Box245.Bounds

/-! # Motion replay on coherence interval 245
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box245_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box245_gram64_right.bind (run (encodedSigns sides) 4 0x6210602121303281))).map Grid.toRows)
private def box245_gram128_run0 : Option (Grid 12) := box245_gram128_run0Rows.map Grid.ofRows
private theorem box245_gram128_run0_eq : (box245_gram64_right.bind (run (encodedSigns sides) 4 0x6210602121303281)) = box245_gram128_run0 := by decide +kernel

private theorem box245_gram128_run : box245_gram64_right.bind (run (encodedSigns sides) 4 0x6210602121303281) = box245_gram128_run0 :=
  box245_gram128_run0_eq

def box245_gram128 : Tree 12 := .close 4 0x6210602121303281
theorem box245_gram128_checked : box245_gram128.checkToFrom (encodedSigns sides) (finish box245Bounds) box245_gram64_right = true :=
  Tree.checkToFrom_close_eq box245_gram128_run (by decide +kernel)

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
