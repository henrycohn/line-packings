module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part260.Row30205Box260.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part260.Row30205Box260.Bounds

/-! # Gram and frame checks on coherence interval 260
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box260_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box260_gram48_right.bind (run signs 15 0x521021b992b6b286b265b165918465b361b3865381536153658282303120))).map Grid.toRows)
private def box260_gram58_run0 : Option (Grid 12) := box260_gram58_run0Rows.map Grid.ofRows
private theorem box260_gram58_run0_eq : (box260_gram48_right.bind (run signs 15 0x521021b992b6b286b265b165918465b361b3865381536153658282303120)) = box260_gram58_run0 := by decide +kernel

private theorem box260_gram58_run : box260_gram48_right.bind (run signs 15 0x521021b992b6b286b265b165918465b361b3865381536153658282303120) = box260_gram58_run0 :=
  box260_gram58_run0_eq

def box260_gram58 : Tree 12 := .close 15 0x521021b992b6b286b265b165918465b361b3865381536153658282303120
theorem box260_gram58_checked : box260_gram58.checkToFrom signs ((TwelveFrame.finish placements) bounds260) box260_gram48_right = true :=
  Tree.checkToFrom_close_eq box260_gram58_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
