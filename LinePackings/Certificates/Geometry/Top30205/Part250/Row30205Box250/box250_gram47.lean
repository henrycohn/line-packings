module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part250.Row30205Box250.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part250.Row30205Box250.Bounds

/-! # Gram and frame checks on coherence interval 250
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box250_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box250_gram35_right.bind (run signs 15 0x521021b992b6b286b265b16565b361b38653615391436582319082303120))).map Grid.toRows)
private def box250_gram47_run0 : Option (Grid 12) := box250_gram47_run0Rows.map Grid.ofRows
private theorem box250_gram47_run0_eq : (box250_gram35_right.bind (run signs 15 0x521021b992b6b286b265b16565b361b38653615391436582319082303120)) = box250_gram47_run0 := by decide +kernel

private theorem box250_gram47_run : box250_gram35_right.bind (run signs 15 0x521021b992b6b286b265b16565b361b38653615391436582319082303120) = box250_gram47_run0 :=
  box250_gram47_run0_eq

def box250_gram47 : Tree 12 := .close 15 0x521021b992b6b286b265b16565b361b38653615391436582319082303120
theorem box250_gram47_checked : box250_gram47.checkToFrom signs ((TwelveFrame.finish placements) bounds250) box250_gram35_right = true :=
  Tree.checkToFrom_close_eq box250_gram47_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
