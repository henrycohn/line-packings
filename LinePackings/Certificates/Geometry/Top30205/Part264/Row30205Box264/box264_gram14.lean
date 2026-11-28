module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part264.Row30205Box264.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part264.Row30205Box264.Bounds

/-! # Gram and frame checks on coherence interval 264
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box264_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box264_gram13_left.bind (run signs 8 0x842042b940b882b6b496b296b0966453))).map Grid.toRows)
private def box264_gram14_run0 : Option (Grid 12) := box264_gram14_run0Rows.map Grid.ofRows
private theorem box264_gram14_run0_eq : (box264_gram13_left.bind (run signs 8 0x842042b940b882b6b496b296b0966453)) = box264_gram14_run0 := by decide +kernel

private theorem box264_gram14_run : box264_gram13_left.bind (run signs 8 0x842042b940b882b6b496b296b0966453) = box264_gram14_run0 :=
  box264_gram14_run0_eq

def box264_gram14 : Tree 12 := .close 8 0x842042b940b882b6b496b296b0966453
theorem box264_gram14_checked : box264_gram14.checkToFrom signs ((TwelveFrame.finish placements) bounds264) box264_gram13_left = true :=
  Tree.checkToFrom_close_eq box264_gram14_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
