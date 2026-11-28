module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part251.Row30205Box251.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part251.Row30205Box251.Bounds

/-! # Gram and frame checks on coherence interval 251
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box251_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box251_gram13_left.bind (run signs 8 0x842042b940b882b6b496b296b0966453))).map Grid.toRows)
private def box251_gram14_run0 : Option (Grid 12) := box251_gram14_run0Rows.map Grid.ofRows
private theorem box251_gram14_run0_eq : (box251_gram13_left.bind (run signs 8 0x842042b940b882b6b496b296b0966453)) = box251_gram14_run0 := by decide +kernel

private theorem box251_gram14_run : box251_gram13_left.bind (run signs 8 0x842042b940b882b6b496b296b0966453) = box251_gram14_run0 :=
  box251_gram14_run0_eq

def box251_gram14 : Tree 12 := .close 8 0x842042b940b882b6b496b296b0966453
theorem box251_gram14_checked : box251_gram14.checkToFrom signs ((TwelveFrame.finish placements) bounds251) box251_gram13_left = true :=
  Tree.checkToFrom_close_eq box251_gram14_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
