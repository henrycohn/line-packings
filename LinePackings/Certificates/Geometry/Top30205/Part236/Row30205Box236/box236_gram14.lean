module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part236.Row30205Box236.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part236.Row30205Box236.Bounds

/-! # Gram and frame checks on coherence interval 236
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box236_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box236_gram13_left.bind (run signs 3 0xb92090b6b296))).map Grid.toRows)
private def box236_gram14_run0 : Option (Grid 12) := box236_gram14_run0Rows.map Grid.ofRows
private theorem box236_gram14_run0_eq : (box236_gram13_left.bind (run signs 3 0xb92090b6b296)) = box236_gram14_run0 := by decide +kernel

private theorem box236_gram14_run : box236_gram13_left.bind (run signs 3 0xb92090b6b296) = box236_gram14_run0 :=
  box236_gram14_run0_eq

def box236_gram14 : Tree 12 := .close 3 0xb92090b6b296
theorem box236_gram14_checked : box236_gram14.checkToFrom signs ((TwelveFrame.finish placements) bounds236) box236_gram13_left = true :=
  Tree.checkToFrom_close_eq box236_gram14_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
