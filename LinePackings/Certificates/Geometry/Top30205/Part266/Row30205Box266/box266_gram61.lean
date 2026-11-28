module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part266.Row30205Box266.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part266.Row30205Box266.Bounds

/-! # Gram and frame checks on coherence interval 266
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box266_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box266_gram47_right.bind (run signs 15 0x521021b992b6b286b265b16565b361b38653615391436582319082303120))).map Grid.toRows)
private def box266_gram61_run0 : Option (Grid 12) := box266_gram61_run0Rows.map Grid.ofRows
private theorem box266_gram61_run0_eq : (box266_gram47_right.bind (run signs 15 0x521021b992b6b286b265b16565b361b38653615391436582319082303120)) = box266_gram61_run0 := by decide +kernel

private theorem box266_gram61_run : box266_gram47_right.bind (run signs 15 0x521021b992b6b286b265b16565b361b38653615391436582319082303120) = box266_gram61_run0 :=
  box266_gram61_run0_eq

def box266_gram61 : Tree 12 := .close 15 0x521021b992b6b286b265b16565b361b38653615391436582319082303120
theorem box266_gram61_checked : box266_gram61.checkToFrom signs ((TwelveFrame.finish placements) bounds266) box266_gram47_right = true :=
  Tree.checkToFrom_close_eq box266_gram61_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
