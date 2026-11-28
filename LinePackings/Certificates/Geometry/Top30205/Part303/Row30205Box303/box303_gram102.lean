module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part303.Row30205Box303.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part303.Row30205Box303.Bounds

/-! # Gram and frame checks on coherence interval 303
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box303_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box303_gram100_right.bind (run signs 13 0x6052502121b9b265b165216561a4918465b361b360b36582b091))).map Grid.toRows)
private def box303_gram102_run0 : Option (Grid 12) := box303_gram102_run0Rows.map Grid.ofRows
private theorem box303_gram102_run0_eq : (box303_gram100_right.bind (run signs 13 0x6052502121b9b265b165216561a4918465b361b360b36582b091)) = box303_gram102_run0 := by decide +kernel

private theorem box303_gram102_run : box303_gram100_right.bind (run signs 13 0x6052502121b9b265b165216561a4918465b361b360b36582b091) = box303_gram102_run0 :=
  box303_gram102_run0_eq

def box303_gram102 : Tree 12 := .close 13 0x6052502121b9b265b165216561a4918465b361b360b36582b091
theorem box303_gram102_checked : box303_gram102.checkToFrom signs ((TwelveFrame.finish placements) bounds303) box303_gram100_right = true :=
  Tree.checkToFrom_close_eq box303_gram102_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
