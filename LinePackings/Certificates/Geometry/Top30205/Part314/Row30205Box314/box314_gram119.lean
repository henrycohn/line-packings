module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part314.Row30205Box314.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part314.Row30205Box314.Bounds

/-! # Gram and frame checks on coherence interval 314
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box314_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box314_gram99_right.bind (run signs 17 0x821021b992b6b286b2658265b165918465b361b38653815361536582319082303120))).map Grid.toRows)
private def box314_gram119_run0 : Option (Grid 12) := box314_gram119_run0Rows.map Grid.ofRows
private theorem box314_gram119_run0_eq : (box314_gram99_right.bind (run signs 17 0x821021b992b6b286b2658265b165918465b361b38653815361536582319082303120)) = box314_gram119_run0 := by decide +kernel

private theorem box314_gram119_run : box314_gram99_right.bind (run signs 17 0x821021b992b6b286b2658265b165918465b361b38653815361536582319082303120) = box314_gram119_run0 :=
  box314_gram119_run0_eq

def box314_gram119 : Tree 12 := .close 17 0x821021b992b6b286b2658265b165918465b361b38653815361536582319082303120
theorem box314_gram119_checked : box314_gram119.checkToFrom signs ((TwelveFrame.finish placements) bounds314) box314_gram99_right = true :=
  Tree.checkToFrom_close_eq box314_gram119_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
