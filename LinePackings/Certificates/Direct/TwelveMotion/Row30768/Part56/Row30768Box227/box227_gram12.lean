module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part56.Row30768Box227.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part56.Row30768Box227.Bounds

/-! # Motion replay on coherence interval 227
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box227_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box227_gram11_left.bind (run (encodedSigns sides) 12 0x81b68195b1a3b89391838672b3a1b3717631a13071307310))).map Grid.toRows)
private def box227_gram12_run0 : Option (Grid 12) := box227_gram12_run0Rows.map Grid.ofRows
private theorem box227_gram12_run0_eq : (box227_gram11_left.bind (run (encodedSigns sides) 12 0x81b68195b1a3b89391838672b3a1b3717631a13071307310)) = box227_gram12_run0 := by decide +kernel

private theorem box227_gram12_run : box227_gram11_left.bind (run (encodedSigns sides) 12 0x81b68195b1a3b89391838672b3a1b3717631a13071307310) = box227_gram12_run0 :=
  box227_gram12_run0_eq

def box227_gram12 : Tree 12 := .close 12 0x81b68195b1a3b89391838672b3a1b3717631a13071307310
theorem box227_gram12_checked : box227_gram12.checkToFrom (encodedSigns sides) (finish box227Bounds) box227_gram11_left = true :=
  Tree.checkToFrom_close_eq box227_gram12_run (by decide +kernel)

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
