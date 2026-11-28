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

private def box245_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box245_gram18_left.bind (run (encodedSigns sides) 13 0xa1b7b186a743a14371438672b871437143518731763171307310))).map Grid.toRows)
private def box245_gram19_run0 : Option (Grid 12) := box245_gram19_run0Rows.map Grid.ofRows
private theorem box245_gram19_run0_eq : (box245_gram18_left.bind (run (encodedSigns sides) 13 0xa1b7b186a743a14371438672b871437143518731763171307310)) = box245_gram19_run0 := by decide +kernel

private theorem box245_gram19_run : box245_gram18_left.bind (run (encodedSigns sides) 13 0xa1b7b186a743a14371438672b871437143518731763171307310) = box245_gram19_run0 :=
  box245_gram19_run0_eq

def box245_gram19 : Tree 12 := .close 13 0xa1b7b186a743a14371438672b871437143518731763171307310
theorem box245_gram19_checked : box245_gram19.checkToFrom (encodedSigns sides) (finish box245Bounds) box245_gram18_left = true :=
  Tree.checkToFrom_close_eq box245_gram19_run (by decide +kernel)

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
