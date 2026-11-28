module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part244.Row30205Box244.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part244.Row30205Box244.Bounds

/-! # Gram and frame checks on coherence interval 244
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box244_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box244_gram49_left.bind (run signs 4 0xb296b265926565b3))).map Grid.toRows)
private def box244_gram50_run0 : Option (Grid 12) := box244_gram50_run0Rows.map Grid.ofRows
private theorem box244_gram50_run0_eq : (box244_gram49_left.bind (run signs 4 0xb296b265926565b3)) = box244_gram50_run0 := by decide +kernel

private theorem box244_gram50_run : box244_gram49_left.bind (run signs 4 0xb296b265926565b3) = box244_gram50_run0 :=
  box244_gram50_run0_eq

def box244_gram50 : Tree 12 := .close 4 0xb296b265926565b3
theorem box244_gram50_checked : box244_gram50.checkToFrom signs ((TwelveFrame.finish placements) bounds244) box244_gram49_left = true :=
  Tree.checkToFrom_close_eq box244_gram50_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
