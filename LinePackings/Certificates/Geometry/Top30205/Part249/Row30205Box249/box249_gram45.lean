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

private def box249_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box249_gram35_right.bind (run signs 15 0x521021b992b6b286b265b16565b361b38653615391436582319082303120))).map Grid.toRows)
private def box249_gram45_run0 : Option (Grid 12) := box249_gram45_run0Rows.map Grid.ofRows
private theorem box249_gram45_run0_eq : (box249_gram35_right.bind (run signs 15 0x521021b992b6b286b265b16565b361b38653615391436582319082303120)) = box249_gram45_run0 := by decide +kernel

private theorem box249_gram45_run : box249_gram35_right.bind (run signs 15 0x521021b992b6b286b265b16565b361b38653615391436582319082303120) = box249_gram45_run0 :=
  box249_gram45_run0_eq

def box249_gram45 : Tree 12 := .close 15 0x521021b992b6b286b265b16565b361b38653615391436582319082303120
theorem box249_gram45_checked : box249_gram45.checkToFrom signs ((TwelveFrame.finish placements) bounds249) box249_gram35_right = true :=
  Tree.checkToFrom_close_eq box249_gram45_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
