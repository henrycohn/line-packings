module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part304.Row30205Box304.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part304.Row30205Box304.Bounds

/-! # Gram and frame checks on coherence interval 304
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box304_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box304_gram49_left.bind (run signs 9 0xa062a2b0ba7060b990b6b296b0969052a051))).map Grid.toRows)
private def box304_gram50_run0 : Option (Grid 12) := box304_gram50_run0Rows.map Grid.ofRows
private theorem box304_gram50_run0_eq : (box304_gram49_left.bind (run signs 9 0xa062a2b0ba7060b990b6b296b0969052a051)) = box304_gram50_run0 := by decide +kernel

private theorem box304_gram50_run : box304_gram49_left.bind (run signs 9 0xa062a2b0ba7060b990b6b296b0969052a051) = box304_gram50_run0 :=
  box304_gram50_run0_eq

def box304_gram50 : Tree 12 := .close 9 0xa062a2b0ba7060b990b6b296b0969052a051
theorem box304_gram50_checked : box304_gram50.checkToFrom signs ((TwelveFrame.finish placements) bounds304) box304_gram49_left = true :=
  Tree.checkToFrom_close_eq box304_gram50_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
