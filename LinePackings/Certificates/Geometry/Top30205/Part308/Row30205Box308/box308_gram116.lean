module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part308.Row30205Box308.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part308.Row30205Box308.Bounds

/-! # Gram and frame checks on coherence interval 308
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box308_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box308_gram114_right.bind (run signs 17 0x6052502121b9b265b165216561a4918465b361b360b364536582b091543131208210))).map Grid.toRows)
private def box308_gram116_run0 : Option (Grid 12) := box308_gram116_run0Rows.map Grid.ofRows
private theorem box308_gram116_run0_eq : (box308_gram114_right.bind (run signs 17 0x6052502121b9b265b165216561a4918465b361b360b364536582b091543131208210)) = box308_gram116_run0 := by decide +kernel

private theorem box308_gram116_run : box308_gram114_right.bind (run signs 17 0x6052502121b9b265b165216561a4918465b361b360b364536582b091543131208210) = box308_gram116_run0 :=
  box308_gram116_run0_eq

def box308_gram116 : Tree 12 := .close 17 0x6052502121b9b265b165216561a4918465b361b360b364536582b091543131208210
theorem box308_gram116_checked : box308_gram116.checkToFrom signs ((TwelveFrame.finish placements) bounds308) box308_gram114_right = true :=
  Tree.checkToFrom_close_eq box308_gram116_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
