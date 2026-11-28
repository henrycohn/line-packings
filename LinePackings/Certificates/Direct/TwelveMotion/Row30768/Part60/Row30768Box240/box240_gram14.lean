module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part60.Row30768Box240.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part60.Row30768Box240.Bounds

/-! # Motion replay on coherence interval 240
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box240_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box240_gram13_left.bind (run (encodedSigns sides) 18 0x83718731317071307310819571a491837062a7b173818731763170316031a13071307310))).map Grid.toRows)
private def box240_gram14_run0 : Option (Grid 12) := box240_gram14_run0Rows.map Grid.ofRows
private theorem box240_gram14_run0_eq : (box240_gram13_left.bind (run (encodedSigns sides) 18 0x83718731317071307310819571a491837062a7b173818731763170316031a13071307310)) = box240_gram14_run0 := by decide +kernel

private theorem box240_gram14_run : box240_gram13_left.bind (run (encodedSigns sides) 18 0x83718731317071307310819571a491837062a7b173818731763170316031a13071307310) = box240_gram14_run0 :=
  box240_gram14_run0_eq

def box240_gram14 : Tree 12 := .close 18 0x83718731317071307310819571a491837062a7b173818731763170316031a13071307310
theorem box240_gram14_checked : box240_gram14.checkToFrom (encodedSigns sides) (finish box240Bounds) box240_gram13_left = true :=
  Tree.checkToFrom_close_eq box240_gram14_run (by decide +kernel)

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
