module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part56.Row30768Box225.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part56.Row30768Box225.Bounds

/-! # Motion replay on coherence interval 225
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box225_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box225_gram11_left.bind (run (encodedSigns sides) 13 0xb1868195b1a3b89391838672b3a1b871b3717631a13071307310))).map Grid.toRows)
private def box225_gram12_run0 : Option (Grid 12) := box225_gram12_run0Rows.map Grid.ofRows
private theorem box225_gram12_run0_eq : (box225_gram11_left.bind (run (encodedSigns sides) 13 0xb1868195b1a3b89391838672b3a1b871b3717631a13071307310)) = box225_gram12_run0 := by decide +kernel

private theorem box225_gram12_run : box225_gram11_left.bind (run (encodedSigns sides) 13 0xb1868195b1a3b89391838672b3a1b871b3717631a13071307310) = box225_gram12_run0 :=
  box225_gram12_run0_eq

def box225_gram12 : Tree 12 := .close 13 0xb1868195b1a3b89391838672b3a1b871b3717631a13071307310
theorem box225_gram12_checked : box225_gram12.checkToFrom (encodedSigns sides) (finish box225Bounds) box225_gram11_left = true :=
  Tree.checkToFrom_close_eq box225_gram12_run (by decide +kernel)

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
