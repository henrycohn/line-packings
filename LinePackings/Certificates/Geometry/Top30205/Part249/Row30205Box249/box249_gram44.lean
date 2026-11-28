module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part249.Row30205Box249.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part249.Row30205Box249.Bounds

/-! # Gram and frame checks on coherence interval 249
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box249_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box249_gram38_right.bind (run signs 15 0x521021b992b6b286b265b165918465b361b3865381536153658282303120))).map Grid.toRows)
private def box249_gram44_run0 : Option (Grid 12) := box249_gram44_run0Rows.map Grid.ofRows
private theorem box249_gram44_run0_eq : (box249_gram38_right.bind (run signs 15 0x521021b992b6b286b265b165918465b361b3865381536153658282303120)) = box249_gram44_run0 := by decide +kernel

private theorem box249_gram44_run : box249_gram38_right.bind (run signs 15 0x521021b992b6b286b265b165918465b361b3865381536153658282303120) = box249_gram44_run0 :=
  box249_gram44_run0_eq

def box249_gram44 : Tree 12 := .close 15 0x521021b992b6b286b265b165918465b361b3865381536153658282303120
theorem box249_gram44_checked : box249_gram44.checkToFrom signs ((TwelveFrame.finish placements) bounds249) box249_gram38_right = true :=
  Tree.checkToFrom_close_eq box249_gram44_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
