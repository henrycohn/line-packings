module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part256.Row30205Box256.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part256.Row30205Box256.Bounds

/-! # Gram and frame checks on coherence interval 256
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box256_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box256_gram49_right.bind (run signs 20 0x642121b042b961b992b6b286b265b16561a4918465b3b4536453815361536582b091543182303120))).map Grid.toRows)
private def box256_gram55_run0 : Option (Grid 12) := box256_gram55_run0Rows.map Grid.ofRows
private theorem box256_gram55_run0_eq : (box256_gram49_right.bind (run signs 20 0x642121b042b961b992b6b286b265b16561a4918465b3b4536453815361536582b091543182303120)) = box256_gram55_run0 := by decide +kernel

private theorem box256_gram55_run : box256_gram49_right.bind (run signs 20 0x642121b042b961b992b6b286b265b16561a4918465b3b4536453815361536582b091543182303120) = box256_gram55_run0 :=
  box256_gram55_run0_eq

def box256_gram55 : Tree 12 := .close 20 0x642121b042b961b992b6b286b265b16561a4918465b3b4536453815361536582b091543182303120
theorem box256_gram55_checked : box256_gram55.checkToFrom signs ((TwelveFrame.finish placements) bounds256) box256_gram49_right = true :=
  Tree.checkToFrom_close_eq box256_gram55_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
