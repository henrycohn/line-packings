module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part284.Row30205Box284.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part284.Row30205Box284.Bounds

/-! # Gram and frame checks on coherence interval 284
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box284_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box284_gram13_left.bind (run signs 12 0x432042b932b840b882b6b496b296b096b286645390528230))).map Grid.toRows)
private def box284_gram14_run0 : Option (Grid 12) := box284_gram14_run0Rows.map Grid.ofRows
private theorem box284_gram14_run0_eq : (box284_gram13_left.bind (run signs 12 0x432042b932b840b882b6b496b296b096b286645390528230)) = box284_gram14_run0 := by decide +kernel

private theorem box284_gram14_run : box284_gram13_left.bind (run signs 12 0x432042b932b840b882b6b496b296b096b286645390528230) = box284_gram14_run0 :=
  box284_gram14_run0_eq

def box284_gram14 : Tree 12 := .close 12 0x432042b932b840b882b6b496b296b096b286645390528230
theorem box284_gram14_checked : box284_gram14.checkToFrom signs ((TwelveFrame.finish placements) bounds284) box284_gram13_left = true :=
  Tree.checkToFrom_close_eq box284_gram14_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
